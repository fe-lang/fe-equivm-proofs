import Fe.Sonatina.Steps.NatMap
import Fe.Sonatina.Syntax

/-!
# Spill plans and the instrumented machine IR

The data of Sonatina's memory spills that the instrumented model (`Spill.lean`) and the checker
(`Check.lean`) share: a `SpillPlan` gives, per function, each spilled value, its word and the
points the bytes may reload it at; `Func.instrument` adds the stores the bytes make, as
`evm_mstore` statements; `Func.reloadLive` finds the spilled values reload-live at each point;
`SpillPlan.guard` is what each statement must leave as it was.  `Spill.lean` explains them.
-/

namespace Fe.Sonatina

/-! ## Spill plans -/

/-- A spilled value of a function's plan: the value, its word, and the points the bytes may
    reload it at.  A point is a block and a position in the block's statements in the
    instrumented function (`Func.instrument`): `(b, k)` is before statement `k` of block `b`,
    or before its terminator for `k` the number of statements. -/
structure Spill where
  value : Nat
  word : Nat
  reloads : List (Nat × Nat)
  deriving Repr, BEq, Inhabited

/-- The spilled values of a function. -/
abbrev FuncPlan := List Spill

/-- The spill plan of a section: the plan of each function that spills. -/
abbrev SpillPlan := List (String × FuncPlan)

/-- Each spilled value of the plan and its word. -/
def FuncPlan.words (p : FuncPlan) : List (Nat × Nat) := p.map fun sp => (sp.value, sp.word)

/-- The memory spills of a function in the lowering record: each value and its word. -/
def FuncHint.spillWords (h : FuncHint) : List (Nat × Nat) :=
  h.spills.filterMap fun sp => match sp.location with
    | .memory w => some (sp.value, w)
    | _ => none

/-! ## The instrumented machine IR -/

/-- The store of an operand at word `w`, as a statement of the machine IR. -/
def spillStore (w : Nat) (o : Operand) : Stmt := ⟨[], .evm .mstore [.imm 256 w, o]⟩

/-- Function `f` with the stores of its spilled values at their `words`: after the statement
    that defines each, of each parameter at the start of the entry block, and at the end of a
    block that jumps to another, of each spilled phi of that block with its operand from the
    block, unless the operand is the phi itself. -/
def Func.instrument (words : List (Nat × Nat)) (f : Func) : Func :=
  let store := fun (id : Nat) => (words.lookup id).map (spillStore · (.var id))
  let entry := f.blocks.head?.map (·.id)
  { f with blocks := f.blocks.map fun b =>
    let params := if entry == some b.id then f.params.filterMap (store ·.1) else []
    let body := b.body.flatMap fun s => s :: s.dsts.filterMap (store ·.1)
    let edge := match b.term with
      | .jump d => match f.block? d with
        | some sb => sb.phis.filterMap fun phi =>
          match words.lookup phi.dst, phi.incoming.find? (·.2 == b.id) with
          | some w, some (.var v, _) => if v == phi.dst then none else some (spillStore w (.var v))
          | some w, some (.imm bits k, _) => some (spillStore w (.imm bits k))
          | _, _ => none
        | none => []
      | _ => []
    { b with body := params ++ body ++ edge } }

/-- The module with the stores of each function the plan names (`Func.instrument`). -/
def Module.instrument (plan : SpillPlan) (m : Module) : Module :=
  if plan.isEmpty then m else
  { m with funcs := m.funcs.map fun f => match plan.lookup f.name with
    | some p => f.instrument p.words
    | none => f }

/-! ## Reload-liveness -/

/-- The values a statement of an instrumented function ends the reload-liveness of: those it
    defines, and a spilled value it stores at its own word. -/
def Stmt.kills (words : List (Nat × Nat)) (s : Stmt) : List Nat :=
  s.dsts.map (·.1) ++ match s.inst with
    | .evm .mstore [.imm _ w, .var v] => if words.contains (v, w) then [v] else []
    | _ => []

/-- The values the plan reloads at point `k` of block `b`. -/
def FuncPlan.reloadsAt (p : FuncPlan) (b k : Nat) : List Nat :=
  p.filterMap fun sp => if sp.reloads.contains (b, k) then some sp.value else none

/-- Sets of values at the points of a function: for each block, one per point, before each
    statement and before the terminator. -/
abbrev Live := List (Nat × List (List Nat))

/-- The set at point `k` of block `b`, empty if there is none. -/
def Live.at (L : Live) (b k : Nat) : List Nat := ((L.lookup b).bind (·[k]?)).getD []

/-- `x` inserted in an ascending list, once. -/
def normInsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: normInsert x ys

/-- A set of values, in order and without repeats: an insertion sort, which the kernel evaluates
    (`List.mergeSort` is by well-founded recursion, which it does not). -/
def normSet (xs : List Nat) : List Nat := xs.foldr normInsert []

/-- The phi takes on the edge from `pred` another value than itself: a new value, which the edge
    stores at its word.  A phi whose operand is itself keeps its word as it is. -/
def Phi.movedFrom (phi : Phi) (pred : Nat) : Bool :=
  !((phi.incoming.find? (·.2 == pred)).any (·.1 == .var phi.dst))

/-- One round of reload-liveness for block `b` of `f`: its sets, from those of its successors'
    entries in `L`.  Before the terminator: the values reloaded there and those live at a
    successor's entry other than its phis that take a new value on the edge from `b`; before a
    statement: those reloaded there and those live after it that it does not kill. -/
def blockLive (f : Func) (p : FuncPlan) (L : Live) (b : Block) : List (List Nat) :=
  let out := b.term.succs.flatMap fun S => match f.block? S with
    | some sb => (L.at S 0).filter fun v => !sb.phis.any (fun phi => phi.dst == v && phi.movedFrom b.id)
    | none => []
  b.body.zipIdx.foldr (fun (s, k) acc =>
      normSet (p.reloadsAt b.id k ++ (acc.headD []).filter (!(s.kills p.words).contains ·))
        :: acc)
    [normSet (p.reloadsAt b.id b.body.length ++ out)]

/-- Fast O(1) lookup table mapping `(blockId ↦ (stmtIdx ↦ reloaded values))` for a `FuncPlan`. -/
def FuncPlan.reloadMap (p : FuncPlan) : Steps.NatMap (Steps.NatMap (List Nat)) :=
  p.foldr (fun sp bm =>
    sp.reloads.foldl (fun bm (b, k) =>
      let km := (bm.find? b).getD .empty
      let vs := (km.find? k).getD []
      if vs.contains sp.value then bm else bm.insert b (km.insert k (sp.value :: vs))) bm) .empty

/-- Values reloaded at `(b, k)` read from a precomputed `reloadMap`. -/
def reloadsAtM (rm : Steps.NatMap (Steps.NatMap (List Nat))) (b k : Nat) : List Nat :=
  ((rm.find? b).bind (·.find? k)).getD []

/-- Values killed by `s`, checking spill-store pairs against a precomputed `NatMap` `wm` (`v ↦ word`). -/
def killsM (wm : Steps.NatMap Nat) (s : Stmt) : List Nat :=
  s.dsts.map (·.1) ++ match s.inst with
    | .evm .mstore [.imm _ w, .var v] => if wm.find? v == some w then [v] else []
    | _ => []

/-- Precomputed block summary `(genEntry, killAll)` for reload-liveness:
    `genEntry` is the values reloaded in `b` not killed earlier in `b`, and `killAll` is the set of
    values killed by any statement in `b`. -/
private def blockSummary (rm : Steps.NatMap (Steps.NatMap (List Nat))) (wm : Steps.NatMap Nat)
    (b : Block) : List Nat × Steps.NatMap Unit :=
  let (gen, kill) := b.body.zipIdx.foldr (fun (s, k) (live, km) =>
    let ks := killsM wm s
    let km' := ks.foldl (fun m v => m.insert v ()) km
    let live' := normSet (reloadsAtM rm b.id k ++ live.filter fun v => !ks.contains v)
    (live', km')) (normSet (reloadsAtM rm b.id b.body.length), .empty)
  (gen, kill)

/-- Expand block `b`'s per-point reload-liveness lists once from converged successor entry sets. -/
private def expandBlockLive (bmap : Steps.NatMap Block) (rm : Steps.NatMap (Steps.NatMap (List Nat)))
    (wm : Steps.NatMap Nat) (entryM : Steps.NatMap (List Nat)) (b : Block) : List (List Nat) :=
  let out := b.term.succs.flatMap fun S => match bmap.find? S with
    | some sb => ((entryM.find? S).getD []).filter fun v =>
        !sb.phis.any (fun phi => phi.dst == v && phi.movedFrom b.id)
    | none => []
  b.body.zipIdx.foldr (fun (s, k) acc =>
      let ks := killsM wm s
      normSet (reloadsAtM rm b.id k ++ (acc.headD []).filter (!ks.contains ·)) :: acc)
    [normSet (reloadsAtM rm b.id b.body.length ++ out)]

/-- The values of `f` reload-live under `p` at each point: some reload of the value is
    reachable from the point before the value is defined or stored again.  Rounds of
    `blockLive` from nothing, until they change nothing, at most one more than `f` has
    blocks; `Func.liveClosed` tests the result. -/
def Func.reloadLive (f : Func) (p : FuncPlan) : Live :=
  if p.isEmpty then f.blocks.map fun b => (b.id, List.replicate (b.body.length + 1) [])
  else
    let bmap := Steps.NatMap.ofList (f.blocks.map fun b => (b.id, b))
    let rm := p.reloadMap
    let wm := Steps.NatMap.ofList p.words
    let summaries := f.blocks.map fun b => (b, blockSummary rm wm b)
    let revSums := summaries.reverse
    let step (E : Steps.NatMap (List Nat)) : Steps.NatMap (List Nat) × Bool :=
      revSums.foldl (fun (acc : Steps.NatMap (List Nat) × Bool) (b, (gen, killAll)) =>
        let out := b.term.succs.flatMap fun S => match bmap.find? S with
          | some sb => ((acc.1.find? S).getD []).filter fun v =>
              !sb.phis.any (fun phi => phi.dst == v && phi.movedFrom b.id)
          | none => []
        let nxt := normSet (gen ++ out.filter fun v => (killAll.find? v).isNone)
        let prev := (acc.1.find? b.id).getD []
        if nxt == prev then acc else (acc.1.insert b.id nxt, true)) (E, false)
    let initE := summaries.foldl (fun m (b, (gen, _)) => m.insert b.id gen) .empty
    let finalE := go step (f.blocks.length + 1) initE
    f.blocks.map fun b => (b.id, expandBlockLive bmap rm wm finalE b)
where
  go (step : Steps.NatMap (List Nat) → Steps.NatMap (List Nat) × Bool) :
      Nat → Steps.NatMap (List Nat) → Steps.NatMap (List Nat)
    | 0, E => E
    | n + 1, E => let (E', chg) := step E; if !chg then E else go step n E'

/-- The sets `L` satisfy the equations of reload-liveness of `f` under `p`: at each point of
    each block, the values reloaded there; before each statement, the values live after it it
    does not kill; before the terminator, the values live at a successor's entry other than its
    phis that take a new value on the edge. -/
def Func.liveClosed (f : Func) (p : FuncPlan) (L : Live) : Bool :=
  f.blocks.all fun b =>
    (List.range (b.body.length + 1)).all
      (fun k => (p.reloadsAt b.id k).all (L.at b.id k).contains) &&
    b.body.zipIdx.all (fun (s, k) => (L.at b.id (k + 1)).all fun v =>
      (s.kills p.words).contains v || (L.at b.id k).contains v) &&
    b.term.succs.all fun S => match f.block? S with
      | some sb => (L.at S 0).all fun v =>
        sb.phis.any (fun phi => phi.dst == v && phi.movedFrom b.id) ||
          (L.at b.id b.body.length).contains v
      | none => true

/-- Single-pass tail check of statement reload-liveness equations for one block. -/
private def liveClosedBody (ws : List (Nat × Nat)) : List Stmt → List (List Nat) → Bool
  | [], _ => true
  | s :: ss, ls =>
    let cur := ls.headD []
    let nxt := ls.tail.headD []
    let ks := s.kills ws
    nxt.all (fun v => ks.contains v || cur.contains v) && liveClosedBody ws ss ls.tail

private theorem liveClosedBody_eq (ws : List (Nat × Nat)) :
    ∀ (body : List Stmt) (bLive : List (List Nat)) (k : Nat),
      liveClosedBody ws body (bLive.drop k) =
        (body.zipIdx k).all fun (s, j) =>
          (bLive[j + 1]?.getD []).all fun v => (s.kills ws).contains v || (bLive[j]?.getD []).contains v
  | [], _, _ => rfl
  | s :: ss, bLive, k => by
    unfold liveClosedBody
    simp only [List.zipIdx_cons, List.all_cons]
    have h0 : (bLive.drop k).headD [] = bLive[k]?.getD [] := by
      clear ss s
      induction bLive generalizing k with
      | nil => cases k <;> rfl
      | cons x xs ih =>
        cases k with
        | zero => rfl
        | succ k => exact ih k
    have h1 : (bLive.drop k).tail = bLive.drop (k + 1) := by
      clear ss s h0
      induction bLive generalizing k with
      | nil => cases k <;> rfl
      | cons x xs ih =>
        cases k with
        | zero => rfl
        | succ k => exact ih k
    have h2 : (bLive.drop (k + 1)).headD [] = bLive[k + 1]?.getD [] := by
      clear ss s h0 h1
      induction bLive generalizing k with
      | nil => rfl
      | cons x xs ih =>
        cases k with
        | zero => cases xs <;> rfl
        | succ k => exact ih k
    rw [h1, h0, h2, liveClosedBody_eq ws ss bLive (k + 1)]

/-- Fast O(N) `Func.liveClosed` using precomputed `NatMap` block/live tables and tail cursors (`Func.liveClosedM_eq`). -/
def Func.liveClosedM (f : Func) (p : FuncPlan) (L : Live) : Bool :=
  let bmap := Steps.NatMap.ofList (f.blocks.map fun b => (b.id, b))
  let lmap := Steps.NatMap.ofList L
  let ws := p.words
  f.blocks.all fun b =>
    let bLive := (lmap.find? b.id).getD []
    let endLive := bLive[b.body.length]?.getD []
    p.all (fun sp => sp.reloads.all fun (rb, rk) =>
      if rb == b.id && rk ≤ b.body.length then (bLive[rk]?.getD []).contains sp.value else true) &&
    liveClosedBody ws b.body bLive &&
    b.term.succs.all fun S => match bmap.find? S with
      | some sb => (((lmap.find? S).getD []).headD []).all fun v =>
        sb.phis.any (fun phi => phi.dst == v && phi.movedFrom b.id) || endLive.contains v
      | none => true

private theorem lookup_block_eq (f : Func) (S : Nat) :
    (Steps.NatMap.ofList (f.blocks.map fun b => (b.id, b))).find? S = f.block? S := by
  rw [Steps.NatMap.find?_ofList]
  unfold Func.block?
  induction f.blocks with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, List.lookup, List.find?]
    by_cases h : S = b.id
    · subst h; simp
    · have h1 : (S == b.id) = false := beq_false_of_ne h
      have h2 : (b.id == S) = false := beq_false_of_ne (Ne.symm h)
      simp [h1, h2, ih]

private theorem live_at_eq (L : Live) (b k : Nat) :
    ((Steps.NatMap.ofList L).find? b |>.getD [])[k]?.getD [] = L.at b k := by
  unfold Live.at
  rw [Steps.NatMap.find?_ofList]
  cases L.lookup b with
  | none => cases k <;> rfl
  | some xs => rfl

private theorem all_eq_of {α : Type} {f g : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x (List.mem_cons_self ..), all_eq_of xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem reloads_check_eq (p : FuncPlan) (b : Block) (bLive : List (List Nat)) :
    (p.all fun sp => sp.reloads.all fun (rb, rk) =>
      if rb == b.id && rk ≤ b.body.length then (bLive[rk]?.getD []).contains sp.value else true) =
    (List.range (b.body.length + 1)).all (fun k => (p.reloadsAt b.id k).all (bLive[k]?.getD []).contains) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, FuncPlan.reloadsAt, List.mem_filterMap,
    List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h k hk v ⟨sp, hsp, hv⟩
    split at hv
    · next hmem =>
      have hv' : sp.value = v := Option.some.inj hv
      subst hv'
      have h1 := h sp hsp (b.id, k) hmem
      have hle : k ≤ b.body.length := Nat.le_of_lt_succ hk
      simp [hle] at h1
      exact h1
    · cases hv
  · intro h sp hsp q hq
    rcases q with ⟨rb, rk⟩
    by_cases hc : rb = b.id ∧ rk ≤ b.body.length
    · rcases hc with ⟨rfl, hle⟩
      simp only [hle, and_self, ↓reduceIte]
      have hlt : rk < b.body.length + 1 := Nat.lt_succ_of_le hle
      exact List.contains_iff_mem.mpr (h rk hlt sp.value ⟨sp, hsp, by simp [hq]⟩)
    · simp [hc]

theorem Func.liveClosedM_eq (f : Func) (p : FuncPlan) (L : Live) :
    f.liveClosedM p L = f.liveClosed p L := by
  unfold Func.liveClosedM Func.liveClosed
  apply all_eq_of
  intro b _
  dsimp only
  have hL : ∀ k, (((Steps.NatMap.ofList L).find? b.id).getD [])[k]?.getD [] = L.at b.id k :=
    fun k => live_at_eq L b.id k
  have hbody := liveClosedBody_eq p.words b.body (((Steps.NatMap.ofList L).find? b.id).getD []) 0
  simp only [List.drop_zero, hL] at hbody
  have hrel := reloads_check_eq p b (((Steps.NatMap.ofList L).find? b.id).getD [])
  simp only [hL] at hrel
  have hedge : (b.term.succs.all fun S => match (Steps.NatMap.ofList (f.blocks.map fun b => (b.id, b))).find? S with
      | some sb => ((((Steps.NatMap.ofList L).find? S).getD []).headD []).all fun v =>
        sb.phis.any (fun phi => phi.dst == v && phi.movedFrom b.id) || ((((Steps.NatMap.ofList L).find? b.id).getD [])[b.body.length]?.getD []).contains v
      | none => true) =
    (b.term.succs.all fun S => match f.block? S with
      | some sb => (L.at S 0).all fun v =>
        sb.phis.any (fun phi => phi.dst == v && phi.movedFrom b.id) || (L.at b.id b.body.length).contains v
      | none => true) := by
    apply all_eq_of
    intro S _
    rw [lookup_block_eq, hL]
    cases f.block? S with
    | none => rfl
    | some sb =>
      have h0 : (((Steps.NatMap.ofList L).find? S).getD []).headD [] = L.at S 0 := by
        have := live_at_eq L S 0
        cases hxs : ((Steps.NatMap.ofList L).find? S).getD [] <;> rw [hxs] at this <;> simpa using this
      rw [h0]
  have hrel' : (p.all fun sp => sp.reloads.all fun (rb, rk) =>
      if rb == b.id && rk ≤ b.body.length then ((((Steps.NatMap.ofList L).find? b.id).getD [])[rk]?.getD []).contains sp.value else true) =
    (List.range (b.body.length + 1)).all (fun k => (p.reloadsAt b.id k).all (L.at b.id k).contains) := by
    simpa only [hL] using hrel
  rw [hrel', hbody, hedge]

/-! ## The instrumented model -/

/-- Fast O(N) per-statement guard words for one block, walking statements alongside post-statement live sets. -/
def guardBody (ws : List (Nat × Nat)) (wm : Steps.NatMap Nat) :
    List Stmt → List (List Nat) → List (List Nat)
  | [], _ => []
  | s :: ss, ls =>
    ((ls.headD []).filter (!(s.kills ws).contains ·)).filterMap wm.find? :: guardBody ws wm ss ls.tail

theorem guardBody_mem {ws : List (Nat × Nat)} {wm : Steps.NatMap Nat}
    (hw : ∀ v w, wm.find? v = some w → ws.lookup v = some w) :
    ∀ (body : List Stmt) (ls : List (List Nat)) (i q : Nat),
      q ∈ (guardBody ws wm body ls).getD i [] → ∃ v, ws.lookup v = some q
  | [], _, i, q, hq => by cases i <;> simp [guardBody] at hq
  | s :: ss, ls, 0, q, hq => by
    simp only [guardBody, List.getD_cons_zero, List.mem_filterMap] at hq
    obtain ⟨v, -, hv⟩ := hq
    exact ⟨v, hw v q hv⟩
  | s :: ss, ls, i + 1, q, hq =>
    guardBody_mem hw ss ls.tail i q (by simpa [guardBody] using hq)

/-- The words a plan protects across each statement of each block of the instrumented function
    `f`: those of the values reload-live after the statement that it does not kill. -/
def FuncPlan.guardOf (p : FuncPlan) (f : Func) : List (Nat × List (List Nat)) :=
  let L := f.reloadLive p
  let lm := Steps.NatMap.ofList L
  let ws := p.words
  let wm := Steps.NatMap.ofList ws
  f.blocks.map fun b =>
    (b.id, guardBody ws wm b.body (((lm.find? b.id).getD []).drop 1))

/-- The guard of a plan over the instrumented module `m`: `FuncPlan.guardOf` of each function
    the plan names, nothing for the others. -/
def SpillPlan.guard (plan : SpillPlan) (m : Module) : Guard :=
  plan.filterMap fun (name, p) => (m.func? name).map fun f => (name, p.guardOf f)

/-- The module to run under a plan and the guard to run it under. -/
def SpillPlan.prepare (plan : SpillPlan) (m : Module) : Module × Guard :=
  let m' := m.instrument plan
  (m', plan.guard m')

/-- The value a statement of instrumented block `b` stores at its word, if it is a spill
    store: of a spilled value, or of a spilled phi of the block `b` jumps to. -/
def storedValue (f : Func) (words : List (Nat × Nat)) (b : Block) (s : Stmt) :
    Option (Nat × Nat) :=
  match s.inst with
  | .evm .mstore [.imm _ w, o] =>
    (match o with
      | .var v => if words.contains (v, w) then some v else phiAt w o
      | _ => phiAt w o).map (w, ·)
  | _ => none
where
  phiAt (w : Nat) (o : Operand) : Option Nat :=
    match b.term with
    | .jump d => (f.block? d).bind fun sb => (sb.phis.find? fun phi =>
        words.contains (phi.dst, w) &&
          (phi.incoming.find? (·.2 == b.id)).any (·.1 == o)).map (·.dst)
    | _ => none

end Fe.Sonatina
