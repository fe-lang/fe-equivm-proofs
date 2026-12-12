import Fe.Sonatina.Link2.Call
import Fe.Sonatina.Link2.Ops
import Fe.Sonatina.Link2.Entry
import Fe.Sonatina.Link2.Blocks

/-!
# `funcSim`: one U function simulates one normalized body (`s4/link2/POC-PLAN.md` §3.1, tips T2c, T4c7)

The per-function checker `checkFn P U fns r` (a `Bool`; `shapeOf` computes what it accepts), the records `fns` those
of the functions `r`'s calls name, and `checkFns P U fs`, every record of `fs` accepted with `fs`.  Its soundness
`checkFn_sound`, through `funcSim`, proved by mutual induction on H's derivations (`ExecFunc.rec`): a callee's run is a
part of its caller's, so the induction gives the callee's simulation at each call (C1), whatever calls whom among the
records, recursion included; a run that does not end has no derivation and nothing to simulate.

What `checkFn` accepts (slice S1's shapes, then tips T4c's; later tips add cases):
- `r` names a U function of `U` and a body of `P` (`r.func?`), whose entry is A7's (`entryOk`);
- U's first block is the prologue: no phi, no instruction but dead objects (`deadObjs`: `obj.alloc`s whose results
  are no parameter and no operand reads; the entry block's base binds them, `proAbs`), a `jump` to the U block that
  carries the body's entry block; no slot object in the plan (`r.prologue`), no helper block, no U phi, no edge or side
  block;
- the N blocks the checker reads from the entry (`blocksOf`, C11a, `Link2/Blocks.lean`), each carried by one U block
  (`r.blocks`) with no phi, of no parameter, whose terminator emits no instruction (`r.terms`): the plan's ranges cut
  the U block's instructions, in order, into one range of at most one instruction per statement it carries
  (`segsOf`, `carried`), and each statement with its range is a template's (`stmtOk`: A1–A5 and folds, `tmplOk`; C3's
  comparisons and C7's aggregates, `opOk`; C1's calls of bodies, `callOk`, the callee's record in `fns`; the slot
  templates, `slotOk`), from the block's base (`mkBlock`);
- the entry block's base is weaker than the entry's checker state (`entryAbs`), and each block's terminator is checked
  against its U block's, every edge with it (`blkTermOk`, `edgeOk`).  The bases are the finder's (`blocksOf`), which
  nothing trusts.

`funcSim`: every H run of the function, on U values `ArgsRel` relates to a spec call's arguments, from a state `StRel`
relates to the spec's, is matched by the spec: a return by the call's return (`ReturnsTo`) of a related value with
`StRel` kept, in a ghost world as large and cells that keep the caller's (`CellsKeep`), a halt by an exit of the call
(`ExitsWith`) it matches (`OutMatches`: never `ub`, never `exhausted`).  The caller's frames `rest` are any: the call's
steps run above them; a halt asks them to be quiet (`Quiet`), as `ReturnWord`'s unwind through them needs.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp IRes TRes
  ExecBody ExecBlocks ExecFunc BOut FOut)

/-! ## The checker -/

/-- The body of a function, if it has one. -/
def _root_.Fe.IR.Func.body? (func : Func) : Option Body :=
  match func.kind with
  | .body _ _ _ _ b => some b
  | .intrinsic .. => none

theorem body?_some {func : Func} {b : Body} (h : func.body? = some b) :
    ∃ owner proj dimpl res, func.kind = .body owner proj dimpl res b := by
  unfold Func.body? at h
  split at h
  · next owner proj dimpl res b' hk => cases h; exact ⟨owner, proj, dimpl, res, hk⟩
  · cases h

/-- The block a terminator jumps to, if it is a `jump`. -/
def jump? : HTerm → Option Nat
  | .base (.jump d) => some d
  | _ => none

theorem jump?_some {t : HTerm} {d : Nat} (h : jump? t = some d) : t = .base (.jump d) := by
  unfold jump? at h
  split at h
  · cases h; rfl
  · cases h

/-- The statements of an N block from position `pos` of the U block `bu`'s instructions `body` on, each with the U
    instructions its one range carries (at most one), the ranges in order and to the end of `body`. -/
def segsOf (r : FnRec) (bu : Nat) (body : List HStmt) : List Statement → Nat → Option (List (Statement × List HStmt))
  | [], pos => if pos = body.length then some [] else none
  | st :: sts, pos =>
    match r.stmts.lookup st.id with
    | some [⟨b', a, z⟩] =>
      if b' = bu ∧ a = pos ∧ pos ≤ z ∧ z ≤ pos + 1 then
        (segsOf r bu body sts z).map ((st, (body.drop pos).take (z - pos)) :: ·)
      else none
    | _ => none

/-- The checker's statement kinds: the statement `st` against the U instructions `seg` that carry it, from the checker's
    state `a` before it: the state after it, if a template accepts the pair (A1–A5 and folds, then the templates of one
    pure instruction, then C1's calls, whose callees' records `fns` holds, then the slot templates). -/
def stmtOk (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs) (st : Statement) (seg : List HStmt) :
    Option Abs :=
  match tmplOk P b r a st seg with
  | some a' => some a'
  | none =>
    match opOk P b r a st seg with
    | some a' => some a'
    | none =>
      match callOk P fns b r a st seg with
      | some a' => some a'
      | none => slotOk P b r a st seg

/-- The statements with their ranges, each a template's, from the checker's state `a`: the state after them. -/
def segsOk (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) : Abs → List (Statement × List HStmt) → Option Abs
  | a, [] => some a
  | a, (st, seg) :: rest =>
    match stmtOk P fns b r a st seg with
    | some a' => segsOk P fns b r a' rest
    | none => none

/-! ## Blocks -/

/-- The checker's reading of the N block `n` from the state `base`: the one U block that carries it (`r.blocks`),
    its phis and parameters matching `r.phis` and `base` (`blockPhisOk`), no instruction of its terminator in the plan
    (`r.terms`), its statements with their ranges (`segsOf`, `carried`), each a template's from `base` on (`segsOk`),
    the state after them. -/
def mkBlock (P : Program) (f : HFunc) (fns : List FnRec) (body : Body) (r : FnRec) (n : BlockId) (base : Abs) :
    Option BlockSh :=
  match r.blocks.lookup n with
  | some [u] =>
    (f.block? u).bind fun bU =>
    (body.blocks[n]?).bind fun blkN =>
    if blockPhisOk body r n u blkN bU base = true ∧ (r.terms.lookup n).all List.isEmpty = true then
      (segsOf r u bU.body (carried blkN bU.term) 0).bind fun segs =>
      (segsOk P fns body r base segs).map fun exit => ⟨n, u, blkN, bU, base, segs, exit⟩
    else none
  | _ => none

/-- What `mkBlock` checks of a block, as propositions. -/
structure BlockFacts (P : Program) (f : HFunc) (fns : List FnRec) (body : Body) (r : FnRec) (bs : BlockSh) :
    Prop where
  bU : f.block? bs.u = some bs.bU
  blkN : body.blocks[bs.n]? = some bs.blkN
  phisOk : blockPhisOk body r bs.n bs.u bs.blkN bs.bU bs.base = true
  segs : segsOf r bs.u bs.bU.body (carried bs.blkN bs.bU.term) 0 = some bs.segs
  segsOk : segsOk P fns body r bs.base bs.segs = some bs.exit

theorem mkBlock_facts {P : Program} {f : HFunc} {fns : List FnRec} {body : Body} {r : FnRec} {n : BlockId}
    {base : Abs} {bs : BlockSh} (h : mkBlock P f fns body r n base = some bs) : BlockFacts P f fns body r bs := by
  unfold mkBlock at h
  split at h
  · next u hl =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨bU, hbU, blkN, hblkN, h⟩ := h
    split at h
    · next hc =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨segs, hsegs, exit, hexit, rfl⟩ := h
      exact ⟨hbU, hblkN, hc.1, hsegs, hexit⟩
    · cases h
  · cases h

/-! ## The finder (untrusted) -/

/-- The N blocks the checker reads, depth first from `n` (at most `fuel` deep) after those of `acc` (the blocks seen,
    the blocks finished): each before the blocks it leads to, but along a back edge (reverse postorder). -/
def order (next : BlockId → List BlockId) : Nat → BlockId → List BlockId × List BlockId → List BlockId × List BlockId
  | 0, _, acc => acc
  | fuel + 1, n, (seen, post) =>
    if seen.contains n then (seen, post)
    else
      let acc := (next n).foldl (fun acc m => order next fuel m acc) (n :: seen, post)
      (acc.1, n :: acc.2)

/-- The blocks the N block `n` leads to, by its terminator against its U block's. -/
def nextOf (f : HFunc) (body : Body) (r : FnRec) (n : BlockId) : List BlockId :=
  match r.blocks.lookup n, body.blocks[n]? with
  | some [u], some blkN => ((f.block? u).map fun bU => termSuccs blkN.terminator bU.term).getD []
  | _, _ => []

/-- The meet of two checker states: the values both define with the same class, the U values both bind, and the
    slots both keep alike. -/
def Abs.meet (a a' : Abs) : Abs :=
  ⟨a.dN.filter fun p => a.cls p.1 == some p.2 && a'.cls p.1 == some p.2, a.dU.filter a'.dU.contains,
    SlotAbs.meet a.slots a'.slots⟩

/-- The base of the N block `n`: the meet of `init` and the exits of the blocks of `blks` that lead to it. -/
def baseOf (blks : List BlockSh) (n : BlockId) (init : Option Abs) : Abs :=
  ((blks.filter fun bs => (termSuccs bs.blkN.terminator bs.bU.term).contains n).foldl
    (fun acc bs => some ((acc.map (·.meet bs.exit)).getD bs.exit)) init).getD default

/-- The post-phi base of N block `n` from `blks` and `init` (untrusted finder). -/
def phiBaseOf (P : Program) (f : HFunc) (body : Body) (r : FnRec) (blks : List BlockSh) (n : BlockId)
    (init : Option Abs) : Abs :=
  let pre := baseOf blks n init
  match r.blocks.lookup n, body.blocks[n]? with
  | some [u], some blkN =>
    match f.block? u with
    | some bU =>
      if bU.phis.isEmpty && blkN.params.isEmpty then pre
      else
        let preds := blks.filter fun bs => (termSuccs bs.blkN.terminator bs.bU.term).contains n
        let edgesTo (bs : BlockSh) : List Successor :=
          match bs.blkN.terminator, bs.bU.term with
          | .goto t, _ => if t.block == n then [t] else []
          | .branch _ t e, .base (.br (.imm _ x) _ _) =>
            let s := if x != 0 then t else e
            if s.block == n then [s] else []
          | .branch _ t e, _ => (if t.block == n then [t] else []) ++ (if e.block == n then [e] else [])
          | _, _ => []
        let inEdges := preds.flatMap fun bs => (edgesTo bs).map (bs, ·)
        let ps := blkN.params.toList
        let dsts := phiDsts bU
        let sroots := phiSlotRoots r bU
        let dN0 := pre.dN.filter fun p => !ps.contains p.1
        let dU0 := pre.dU.filter fun k => !dsts.contains k
        let slots0 := pre.slots.slots.filter fun e => !sroots.contains e.1
        let paramCls (v : ValueId) (j : Nat) : Option Class :=
          if (r.val v).isNone then some .erased
          else (inEdges.findSome? fun (bs, t) =>
            (t.args[j]?).bind fun arg => bs.exit.cls arg.value) <|> valClass P body v
        let dN1 := (ps.zipIdx).foldl (fun acc (v, j) =>
          match paramCls v j with
          | some c => (v, c) :: acc
          | none => acc) dN0
        let dU1 := dsts ++ dU0
        let slotCls (root : RootId) : Option Class :=
          preds.findSome? fun bs => (bs.exit.slots.slots.lookup root).map (·.2)
        let slots1 := (bU.phis.zipIdx).foldl (fun acc (phi, idx) =>
          match r.phis.lookup (u, idx) with
          | some (.slot root) =>
            match slotCls root with
            | some c => (root, .var phi.dst, c) :: acc.filter (·.1 != root)
            | none => acc
          | _ => acc) slots0
        ⟨dN1, dU1, ⟨slots1⟩⟩
    | none => pre
  | _, _ => pre

private def refineStep (P : Program) (f : HFunc) (fns : List FnRec) (body : Body) (r : FnRec) (a0 : Abs)
    (blks : List BlockSh) : Option (List BlockSh × Bool) :=
  (blks.map (·.n)).foldlM (fun (cur, changed) n =>
    let init := if n = body.entry then some a0 else none
    let base' := phiBaseOf P f body r cur n init
    match cur.find? (·.n == n) with
    | some bs =>
      if base' == bs.base then some (cur, changed)
      else (mkBlock P f fns body r n base').map fun bs' =>
        (cur.map (fun x => if x.n == n then bs' else x), true)
    | none => none) (blks, false)

private def refineBlocks (P : Program) (f : HFunc) (fns : List FnRec) (body : Body) (r : FnRec) (a0 : Abs) :
    Nat → List BlockSh → Option (List BlockSh)
  | 0, blks => some blks
  | fuel + 1, blks => do
    let (blks', changed) ← refineStep P f fns body r a0 blks
    if changed then refineBlocks P f fns body r a0 fuel blks' else some blks'

/-- The blocks the checker reads from the entry, each from its base, `a0` the entry's state: the finder's, which nothing
    trusts (`edgeOk` checks every edge). -/
def blocksOf (P : Program) (f : HFunc) (fns : List FnRec) (body : Body) (r : FnRec) (a0 : Abs) :
    Option (List BlockSh) := do
  let ns := (order (nextOf f body r) (body.blocks.size + 1) body.entry ([], [])).2
  let blks ← ns.foldlM
    (fun blks n => (mkBlock P f fns body r n (phiBaseOf P f body r blks n (if n = body.entry then some a0 else none))).map
      (blks ++ [·])) []
  refineBlocks P f fns body r a0 (blks.length + 2) blks

private theorem refineStep_facts {P : Program} {f : HFunc} {fns : List FnRec} {body : Body} {r : FnRec} {a0 : Abs} :
    ∀ {blks cur' : List BlockSh} {changed : Bool},
    (∀ bs ∈ blks, BlockFacts P f fns body r bs) →
    refineStep P f fns body r a0 blks = some (cur', changed) →
    ∀ bs ∈ cur', BlockFacts P f fns body r bs := by
  intro blks cur' changed hblks h
  unfold refineStep at h
  suffices H : ∀ (ns : List BlockId) (cur : List BlockSh) (ch : Bool),
      (∀ bs ∈ cur, BlockFacts P f fns body r bs) →
      ns.foldlM (fun (cur, changed) n =>
        let init := if n = body.entry then some a0 else none
        let base' := phiBaseOf P f body r cur n init
        match cur.find? (·.n == n) with
        | some bs =>
          if base' == bs.base then some (cur, changed)
          else (mkBlock P f fns body r n base').map fun bs' =>
            (cur.map (fun x => if x.n == n then bs' else x), true)
        | none => none) (cur, ch) = some (cur', changed) →
      ∀ bs ∈ cur', BlockFacts P f fns body r bs from
    H (blks.map (·.n)) blks false hblks h
  intro ns
  induction ns with
  | nil =>
    intro cur ch hcur h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hcur
  | cons n ns ih =>
    intro cur ch hcur h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨cur₁, ch₁⟩, hstep, hrest⟩ := h
    apply ih cur₁ ch₁ _ hrest
    cases hfind : cur.find? (·.n == n) with
    | none => simp [hfind] at hstep
    | some bs =>
      simp only [hfind] at hstep
      by_cases hbe : phiBaseOf P f body r cur n (if n = body.entry then some a0 else none) == bs.base
      · simp only [hbe, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        exact hcur
      · simp only [hbe, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hstep
        obtain ⟨bs', hbs', hpair⟩ := hstep
        cases hpair
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        split
        · exact mkBlock_facts hbs'
        · exact hcur y hy

private theorem refineBlocks_facts {P : Program} {f : HFunc} {fns : List FnRec} {body : Body} {r : FnRec} {a0 : Abs} :
    ∀ (fuel : Nat) {blks blks' : List BlockSh},
    (∀ bs ∈ blks, BlockFacts P f fns body r bs) →
    refineBlocks P f fns body r a0 fuel blks = some blks' →
    ∀ bs ∈ blks', BlockFacts P f fns body r bs
  | 0, blks, blks', hblks, h => by
    simp only [refineBlocks, Option.some.injEq] at h
    exact h ▸ hblks
  | fuel + 1, blks, blks', hblks, h => by
    simp only [refineBlocks, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨cur', changed⟩, hstep, hrest⟩ := h
    have hcur' := refineStep_facts hblks hstep
    split at hrest
    · exact refineBlocks_facts fuel hcur' hrest
    · cases hrest; exact hcur'

theorem blocksOf_facts {P : Program} {f : HFunc} {fns : List FnRec} {body : Body} {r : FnRec} {a0 : Abs}
    {blks : List BlockSh} (h : blocksOf P f fns body r a0 = some blks) : ∀ bs ∈ blks, BlockFacts P f fns body r bs := by
  unfold blocksOf at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨blks0, hinit, href⟩ := h
  refine refineBlocks_facts (blks0.length + 2) ?_ href
  generalize (order (nextOf f body r) (body.blocks.size + 1) body.entry ([], [])).2 = ns at hinit
  suffices H : ∀ (ns : List BlockId) (acc : List BlockSh), (∀ bs ∈ acc, BlockFacts P f fns body r bs) →
      ns.foldlM (fun blks n => (mkBlock P f fns body r n (phiBaseOf P f body r blks n
        (if n = body.entry then some a0 else none))).map (blks ++ [·])) acc = some blks0 →
      ∀ bs ∈ blks0, BlockFacts P f fns body r bs from
    H ns [] (fun _ h => absurd h List.not_mem_nil) hinit
  intro ns
  induction ns with
  | nil =>
    intro acc hacc h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    exact h ▸ hacc
  | cons n ns ih =>
    intro acc hacc h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨acc', ⟨bs, hbs, rfl⟩, h⟩ := h
    refine ih _ (fun bs' hm => ?_) h
    rcases List.mem_append.mp hm with hm | hm
    · exact hacc bs' hm
    · rw [List.mem_singleton.mp hm]
      exact mkBlock_facts hbs

/-! ## The prologue -/

/-- An operand of `f` (a phi's, an instruction's, a terminator's) reads the U value `z`. -/
def reads (f : HFunc) (z : Nat) : Bool :=
  f.blocks.any fun blk =>
    blk.phis.any (·.incoming.any (·.1 == .var z)) || blk.body.any (·.inst.args.contains (.var z)) ||
      blk.term.skel.args.contains (.var z)

/-- The prologue's instructions, each an `obj.alloc` of one result that is no U parameter and that no operand of `f`
    reads: their results. -/
def deadObjs (f : HFunc) : List HStmt → Option (List Nat)
  | [] => some []
  | ⟨[(z, _)], .objAlloc _⟩ :: is =>
    if z ∉ f.params.map (·.1) ∧ reads f z = false then (deadObjs f is).map (z :: ·) else none
  | _ => none

/-- The checker's state at the start of the body's entry block: `entryAbs`, the dead objects' results bound too, so
    that no template binds them again. -/
def proAbs (P : Program) (b : Body) (r : FnRec) (f : HFunc) (zs : List Nat) : Abs :=
  ⟨(entryAbs P b r f.params).dN, zs ++ (entryAbs P b r f.params).dU, (entryAbs P b r f.params).slots⟩

/-- What `deadObjs` accepts of a nonempty prologue, as propositions. -/
theorem deadObjs_cons {f : HFunc} {i : HStmt} {is : List HStmt} {zs : List Nat}
    (h : deadObjs f (i :: is) = some zs) :
    ∃ z t ty zs', i = ⟨[(z, t)], .objAlloc ty⟩ ∧ z ∉ f.params.map (·.1) ∧ deadObjs f is = some zs' ∧
      zs = z :: zs' := by
  obtain ⟨dsts, inst⟩ := i
  rcases dsts with _ | ⟨⟨z, t⟩, _ | ⟨_, _⟩⟩
  · rw [deadObjs.eq_def] at h
    simp at h
  · cases inst
    case objAlloc ty =>
      simp only [deadObjs] at h
      split at h
      · next hc =>
        obtain ⟨zs', hzs, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨z, t, ty, zs', rfl, hc.1, hzs, rfl⟩
      · cases h
    all_goals
      rw [deadObjs.eq_def] at h
      simp at h
  · rw [deadObjs.eq_def] at h
    simp at h

/-- The prologue's dead objects' results are no U parameters. -/
theorem deadObjs_params {f : HFunc} :
    ∀ {body : List HStmt} {zs : List Nat}, deadObjs f body = some zs → ∀ k ∈ f.params.map (·.1), k ∉ zs
  | [], zs, h, k, _ => by
    simp only [deadObjs, Option.some.injEq] at h
    subst h
    simp
  | _ :: _, _, h, k, hk => by
    obtain ⟨z, t, ty, zs', -, hz, hd', rfl⟩ := deadObjs_cons h
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hz hk
    · exact deadObjs_params hd' k hk hm

/-- A run of the prologue's dead objects: it goes on, the environment the same but at their results, the world and
    the heap requests the same. -/
theorem deadObjs_run {S : HSection} {I : ExecutionEnv} {f : HFunc} :
    ∀ {body : List HStmt} {zs : List Nat} {env : HEnv} {hs : Fe.Sonatina.H.State} {out : BOut},
    deadObjs f body = some zs → ExecBody S I env body hs out →
    ∃ env' hs', out = .cont env' hs' ∧ (∀ k, k ∉ zs → env'[k]? = env[k]?) ∧ hs'.world = hs.world ∧
      hs'.heapReq = hs.heapReq
  | [], _, _, _, _, _, hb => by
    cases hb
    exact ⟨_, _, rfl, fun _ _ => rfl, rfl, rfl⟩
  | _ :: _, _, env, hs, _, hd, hb => by
    obtain ⟨z, t, ty, zs', rfl, -, hd', rfl⟩ := deadObjs_cons hd
    cases hb with
    | objAlloc hsi hn ha hf hbv hr =>
      obtain ⟨env'', hs'', rfl, hag, hw, hh⟩ := deadObjs_run hd' hr
      have henv := bindVals_one hbv
      subst henv
      refine ⟨env'', hs'', rfl, fun k hk => ?_, hw, hh⟩
      rw [hag k (fun h => hk (List.mem_cons_of_mem _ h))]
      exact insert_ne fun he => hk (by subst he; exact List.mem_cons_self)
    | step hi => simp [stepInst] at hi
    | exit hi => simp [stepInst] at hi
    | ub hi => simp [stepInst] at hi
    | alloca hsi => cases hsi
    | malloc hsi => cases hsi
    | exhausted hsi => cases hsi
    | call hsi => cases hsi
    | callHalt hsi => cases hsi

/-- `Inv` under an environment that agrees with `env` on the U values bound, more U values bound (`zs`: the prologue's
    dead objects). -/
theorem Inv.bindDead {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env env' : HEnv} {a : Abs} {zs : List Nat} (h : Inv G s base P b r fr env a)
    (hag : ∀ k ∈ a.dU, env'[k]? = env[k]?) : Inv G s base P b r fr env' ⟨a.dN, zs ++ a.dU, a.slots⟩ :=
  ⟨h.work, h.pending, h.borrows, h.sessions,
    fun v c hv => (h.vals v c hv).imp fun _ hx => ⟨hx.1, by rw [bind_evalOp_agree (h.rho v c hv) hag]; exact hx.2⟩,
    fun v c hv k hk => List.mem_append_right _ (h.rho v c hv k hk), h.roots.agree fun j hj => hag j (h.varsIn j hj),
    fun j hj => List.mem_append_right _ (h.varsIn j hj), h.body, h.flags, h.envSize, h.baseLe⟩

/-! ## The function -/

/-- What the checker reads off a function it accepts. -/
structure Shape where
  f : HFunc
  fid : FuncId
  body : Body
  pro : HBlock
  zs : List Nat
  blks : List BlockSh

/-- The checker's reading of the plan `r` of a U function of `U` against the program `P`, the records of its callees in
    `fns` (see the header). -/
def shapeOf (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Option Shape :=
  (U.func? r.symbol).bind fun f =>
  r.func?.bind fun fid =>
  (P.funcs[fid]?).bind fun func =>
  func.body?.bind fun body =>
  f.blocks.head?.bind fun pro =>
  (deadObjs f pro.body).bind fun zs =>
  (jump? pro.term).bind fun u0 =>
  (blocksOf P f fns body r (proAbs P body r f zs)).bind fun blks =>
  (blks.find? (·.n == body.entry)).bind fun b0 =>
  if entryOk P body r f.params = true ∧ pro.phis = [] ∧ r.prologue = [] ∧
      r.helpers = [] ∧ r.edges = [] ∧ r.sides = [] ∧ b0.u = u0 ∧
      b0.bU.phis.isEmpty = true ∧ b0.blkN.params.isEmpty = true ∧
      Abs.le r (headAbs b0) (proAbs P body r f zs) = true ∧ blks.all (blkTermOk P U r blks) = true then
    some ⟨f, fid, body, pro, zs, blks⟩
  else none

/-- The per-function checker: the plan `r` of a U function of `U` against the program `P`, the records of its callees
    in `fns`. -/
def checkFn (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Bool := (shapeOf P U fns r).isSome

/-- The checker over a set of records: each accepted, its callees' records in the set. -/
def checkFns (P : Program) (U : HModule) (fs : List FnRec) : Bool := fs.all (checkFn P U fs)

/-- The U functions the function `g` of `U` calls. -/
def callsOf (U : HModule) (g : String) : List String :=
  match U.func? g with
  | some f => f.blocks.flatMap fun blk => blk.body.filterMap fun st => match st.inst with
    | .base (.call h _) => some h
    | _ => none
  | none => []

/-- The records of `fns` reachable from the U functions `todo` through U's calls, after those of `acc`, layer by layer,
    in at most the given number of layers. -/
def recsReach (U : HModule) (fns : List FnRec) : Nat → List String → List FnRec → List FnRec
  | 0, _, acc => acc
  | n + 1, todo, acc =>
    let new := (todo.filterMap (recOf fns)).filter fun r => !acc.any (·.symbol == r.symbol)
    if new.isEmpty then acc else recsReach U fns n (new.flatMap fun r => callsOf U r.symbol) (acc ++ new)

/-- The records the checker reads with `r`: `r`, then the records of `fns` its calls reach. -/
def closure (U : HModule) (fns : List FnRec) (r : FnRec) : List FnRec :=
  recsReach U fns (fns.length + 1) (callsOf U r.symbol) [r]

theorem mem_recsReach {U : HModule} {fns : List FnRec} {r : FnRec} :
    ∀ {n : Nat} {todo : List String} {acc : List FnRec}, r ∈ acc → r ∈ recsReach U fns n todo acc
  | 0, _, _, h => h
  | n + 1, todo, acc, h => by
    simp only [recsReach]
    split
    · exact h
    · exact mem_recsReach (List.mem_append_left _ h)

theorem mem_closure (U : HModule) (fns : List FnRec) (r : FnRec) : r ∈ closure U fns r :=
  mem_recsReach List.mem_cons_self

/-- What `shapeOf` checks, as propositions. -/
structure ShapeFacts (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) (sh : Shape) : Prop where
  func : U.func? r.symbol = some sh.f
  fid : r.func? = some sh.fid
  body : ∃ func, P.funcs[sh.fid]? = some func ∧ func.body? = some sh.body
  entry : entryOk P sh.body r sh.f.params = true
  pro : sh.f.blocks.head? = some sh.pro
  proPhis : sh.pro.phis = []
  proBody : deadObjs sh.f sh.pro.body = some sh.zs
  b0 : ∃ b0 ∈ sh.blks, b0.n = sh.body.entry ∧ sh.pro.term = .base (.jump b0.u) ∧
    b0.bU.phis = [] ∧ b0.blkN.params = #[] ∧
    Abs.le r (headAbs b0) (proAbs P sh.body r sh.f sh.zs) = true
  blks : ∀ bs ∈ sh.blks, BlockFacts P sh.f fns sh.body r bs
  terms : ∀ bs ∈ sh.blks, blkTermOk P U r sh.blks bs = true

theorem shapeFacts {P : Program} {U : HModule} {fns : List FnRec} {r : FnRec} {sh : Shape}
    (h : shapeOf P U fns r = some sh) : ShapeFacts P U fns r sh := by
  simp only [shapeOf, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, fid, hfid, func, hfunc, body, hbody, pro, hpro, zs, hzs, u0, hj, blks, hblks, b0, hb0, h⟩ := h
  split at h
  · next hc =>
    cases h
    obtain ⟨he, hpp, -, -, -, -, hu, hb0p, hb0a, hle, ht⟩ := hc
    have hn : b0.n = body.entry := by simpa using List.find?_some hb0
    exact ⟨hf, hfid, ⟨func, hfunc, hbody⟩, he, hpro, hpp, hzs,
      ⟨b0, List.mem_of_find?_eq_some hb0, hn, by rw [jump?_some hj, hu],
        List.isEmpty_iff.mp hb0p, Array.isEmpty_iff.mp hb0a, hle⟩,
      blocksOf_facts hblks, List.all_eq_true.mp ht⟩
  · cases h

/-! ## Facts of the checker's pieces -/

theorem segsOf_spec {r : FnRec} {bu : Nat} {body : List HStmt} :
    ∀ {sts : List Statement} {pos : Nat} {segs : List (Statement × List HStmt)},
    segsOf r bu body sts pos = some segs →
    segs.map (·.1) = sts ∧ (∀ x ∈ segs, x.2.length ≤ 1) ∧ body.drop pos = segs.flatMap (·.2)
  | [], pos, segs, h => by
    simp only [segsOf] at h
    split at h
    · next hp => cases h; subst hp; simp
    · cases h
  | st :: sts, pos, segs, h => by
    simp only [segsOf] at h
    split at h
    · next b' a z hl =>
      split at h
      · next hc =>
        obtain ⟨-, -, hpz, hz⟩ := hc
        cases hs : segsOf r bu body sts z with
        | none => rw [hs] at h; cases h
        | some segs' =>
          rw [hs] at h
          cases h
          obtain ⟨h1, h2, h3⟩ := segsOf_spec hs
          refine ⟨by simp [h1], ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · simp only [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
            · exact h2 x hx
          · simp only [List.flatMap_cons, ← h3]
            have hd : body.drop z = (body.drop pos).drop (z - pos) := by
              rw [List.drop_drop]
              congr 1
              omega
            rw [hd, List.take_append_drop]
      · cases h
    · cases h

theorem segsOk_append {P : Program} {fns : List FnRec} {b : Body} {r : FnRec} :
    ∀ {pre : List (Statement × List HStmt)} {x : Statement × List HStmt} {post : List (Statement × List HStmt)}
      {a a' : Abs},
    segsOk P fns b r a (pre ++ x :: post) = some a' →
    ∃ a₁ a₂, segsOk P fns b r a pre = some a₁ ∧ stmtOk P fns b r a₁ x.1 x.2 = some a₂ ∧
      segsOk P fns b r a₂ post = some a'
  | [], ⟨st, seg⟩, post, a, a', h => by
    simp only [List.nil_append, segsOk] at h
    split at h
    · next a₂ hp => exact ⟨a, a₂, rfl, hp, h⟩
    · cases h
  | ⟨st, seg⟩ :: pre, x, post, a, a', h => by
    simp only [List.cons_append, segsOk] at h
    split at h
    · next a₀ hp =>
      obtain ⟨a₁, a₂, h1, h2, h3⟩ := segsOk_append h
      exact ⟨a₁, a₂, by simp only [segsOk, hp]; exact h1, h2, h3⟩
    · cases h

/-- The first U instruction of the ranges, and the statements with no instruction before it. -/
theorem segs_split : ∀ {segs : List (Statement × List HStmt)} {i : HStmt} {rest : List HStmt},
    i :: rest = segs.flatMap (·.2) → (∀ x ∈ segs, x.2.length ≤ 1) →
    ∃ pre st post, segs = pre ++ (st, [i]) :: post ∧ (∀ x ∈ pre, x.2 = []) ∧ rest = post.flatMap (·.2)
  | [], _, _, h, _ => by simp at h
  | ⟨st, seg⟩ :: segs, i, rest, h, hl => by
    cases seg with
    | nil =>
      simp only [List.flatMap_cons, List.nil_append] at h
      obtain ⟨pre, st', post, rfl, hpre, hr⟩ := segs_split h (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      refine ⟨(st, []) :: pre, st', post, rfl, ?_, hr⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hpre x hx
    | cons j seg' =>
      have hlen := hl _ List.mem_cons_self
      cases seg' with
      | nil =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], st, segs, rfl, by simp, rfl⟩
      | cons => simp at hlen

theorem segs_nil : ∀ {segs : List (Statement × List HStmt)}, [] = segs.flatMap (·.2) → ∀ x ∈ segs, x.2 = []
  | [], _ => by simp
  | ⟨st, seg⟩ :: segs, h => by
    simp only [List.flatMap_cons] at h
    have h' := List.append_eq_nil_iff.mp h.symm
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h'.1
    · exact segs_nil h'.2.symm x hx

/-! ## The statement kinds' soundness -/

section Stmt

variable {P : Program} {fns : List FnRec} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame}
  {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}

/-- A statement no U instruction carries: `Sim`. -/
theorem stmt0_sound {host : Fe.Host.Host Env World} {I : ExecutionEnv} (hok : stmtOk P fns b r a st [] = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st) (hrel : StRel G s w hs) :
    Sim P host I base b r rest G s w fr a' 1 (.cont env hs) := by
  unfold stmtOk at hok
  split at hok
  · next a₁ ht => cases hok; exact tmpl0_sound ht hinv hat hrel
  · rw [opOk_nil, callOk_nil] at hok
    exact slot0_sound hok hinv hat hrel

/-- A statement one U instruction carries, other than a call: `Sim` of the instruction's run. -/
theorem stmt1_sound {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection}
    {i : HStmt} {o : BOut} (hok : stmtOk P fns b r a st [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk st) (hrel : StRel G s w hs) (hrun : InstRun S I env hs i o) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 o := by
  unfold stmtOk at hok
  split at hok
  · next a₁ ht => cases hok; exact tmpl1_sound ht hinv hat hrel hrun
  · split at hok
    · next a₁ ho => cases hok; exact op1_sound ho hinv hat hrel hrun
    · split at hok
      · next a₁ hc =>
        obtain ⟨i', g, ops, -, -, -, -, -, hseg, hinst, -⟩ := callOk_cases hc
        cases hseg
        exact absurd hinst (hrun.noCall g ops)
      · exact slot1_sound hok hinv hat hrel hrun

/-- A statement one U instruction carries, a call: C1's. -/
theorem stmt1_call {i : HStmt} {g : String} {ops : List Fe.Sonatina.Operand}
    (hok : stmtOk P fns b r a st [i] = some a') (hsi : i.inst = .base (.call g ops)) :
    callOk P fns b r a st [i] = some a' := by
  unfold stmtOk at hok
  split at hok
  · next a₁ ht => exact absurd hsi (tmpl1_noCall ht g ops)
  · split at hok
    · next a₁ ho => exact absurd hsi (op1_noCall ho g ops)
    · split at hok
      · next a₁ hc => cases hok; exact hc
      · exact absurd hsi (slot1_noCall hok g ops)

end Stmt

/-! ## Runs of statements -/

variable {P : Program} {fns : List FnRec} {regionLen : Nat} {creations : List (String × ByteArray)}
  {I : ExecutionEnv}

/-- Statements of the block `blk` from the frame's on: `segs`'s, in order. -/
def Aligned (blk : Block) (fr : Frame) (segs : List (Statement × List HStmt)) : Prop :=
  ∀ (j : Nat) (st : Statement), (segs.map (·.1))[j]? = some st → blk.statements[fr.stmt + j]? = some st

/-- The statements no U instruction carries: `Sim`. -/
theorem segs0_run {base : Nat} {b : Body} {r : FnRec} {blk : Block} {env : HEnv} {rest : List Frame}
    {hs : Fe.Sonatina.H.State} {host : Fe.Host.Host Env World} :
    ∀ {segs : List (Statement × List HStmt)} {a a' : Abs} {G : W} {s : InterpState} {w : World} {fr : Frame},
    (∀ x ∈ segs, x.2 = []) → segsOk P fns b r a segs = some a' → Aligned blk fr segs →
    b.blocks[fr.block]? = some blk → Inv G s base P b r fr env a → StRel G s w hs →
    Sim P host I base b r rest G s w fr a' segs.length (.cont env hs)
  | [], a, a', G, s, w, fr, _, h, _, _, hinv, hrel => by
    simp only [segsOk, Option.some.injEq] at h
    subst h
    exact Sim.refl hinv hrel
  | ⟨st, seg⟩ :: segs, a, a', G, s, w, fr, h0, h, hal, hb, hinv, hrel => by
    have hseg : seg = [] := h0 _ List.mem_cons_self
    subst hseg
    simp only [segsOk] at h
    split at h
    · next a₁ hp =>
      have hat : AtStmt fr blk st := hinv.atStmt hb (by simpa using hal 0 st (by simp))
      rw [List.length_cons, Nat.add_comm]
      refine Sim.bind (stmt0_sound hp hinv hat hrel) ?_
      intro G₁ s₁ w₁ fr₁ _ _ hb₁ hst₁ hinv₁ hrel₁
      have hal₁ : Aligned blk fr₁ segs := by
        intro j st' hj
        have := hal (j + 1) st' (by simpa using hj)
        rw [hst₁, show fr.stmt + 1 + j = fr.stmt + (j + 1) by omega]
        exact this
      exact segs0_run (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) h hal₁ (hb₁ ▸ hb) hinv₁ hrel₁
    · cases h

/-- The statements before, at and after the first U instruction, aligned with the block. -/
theorem aligned_split {blk : Block} {fr : Frame} {pre post : List (Statement × List HStmt)} {st : Statement}
    {seg : List HStmt} (h : Aligned blk fr (pre ++ (st, seg) :: post)) :
    Aligned blk fr pre ∧ blk.statements[fr.stmt + pre.length]? = some st ∧
      ∀ fr' : Frame, fr'.stmt = fr.stmt + pre.length + 1 → Aligned blk fr' post := by
  refine ⟨fun j st' hj => h j st' ?_, h pre.length st (by simp), fun fr' hst j st' hj => ?_⟩
  · simp only [List.map_append, List.map_cons]
    rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
    exact hj
  · have hlen : (pre.map (·.1)).length = pre.length := by simp
    have := h (pre.length + 1 + j) st' (by
      simp only [List.map_append, List.map_cons]
      rw [List.getElem?_append_right (by omega), hlen,
        show pre.length + 1 + j - pre.length = j + 1 by omega, List.getElem?_cons_succ]
      exact hj)
    rw [hst, show fr.stmt + pre.length + 1 + j = fr.stmt + (pre.length + 1 + j) by omega]
    exact this

/-- What a run of statements of an accepted block gives the spec: the motive of `ExecBody` in `funcSim`. -/
def BodyMotive (P : Program) (fns : List FnRec) (regionLen : Nat) (creations : List (String × ByteArray))
    (I : ExecutionEnv) (env : HEnv) (stmts : List HStmt) (hs : Fe.Sonatina.H.State) (o : BOut) : Prop :=
  ∀ (b : Body) (r : FnRec) (blk : Block) (segs : List (Statement × List HStmt)) (a a' : Abs) (base : Nat) (G : W)
    (s : InterpState) (w : World) (fr : Frame) (rest : List Frame),
    stmts = segs.flatMap (·.2) → (∀ x ∈ segs, x.2.length ≤ 1) → segsOk P fns b r a segs = some a' →
    Aligned blk fr segs → b.blocks[fr.block]? = some blk → Inv G s base P b r fr env a → StRel G s w hs →
    (∀ out, o = .halt out → Quiet rest) → Sim P (specHost regionLen creations) I base b r rest G s w fr a' segs.length o

/-- The run of an accepted statement list whose first U instruction `i` runs to `oi`: the statements no instruction
    carries, then `i`'s statement (`h1`), then, if `i` goes on, the rest (`h2`). -/
theorem split_sim {base : Nat} {b : Body} {r : FnRec} {blk : Block} {env : HEnv} {rest : List Frame}
    {hs : Fe.Sonatina.H.State} {segs : List (Statement × List HStmt)} {a a' : Abs} {G : W} {s : InterpState}
    {w : World} {fr : Frame} {i : HStmt} {is : List HStmt} {o oi : BOut}
    (hst : i :: is = segs.flatMap (·.2)) (hl : ∀ x ∈ segs, x.2.length ≤ 1)
    (hok : segsOk P fns b r a segs = some a') (hal : Aligned blk fr segs) (hb : b.blocks[fr.block]? = some blk)
    (hinv : Inv G s base P b r fr env a) (hrel : StRel G s w hs)
    (h1 : ∀ {a₁ a₂ : Abs} {st : Statement} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtOk P fns b r a₁ st [i] = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st →
      StRel G₁ s₁ w₁ hs → Sim P (specHost regionLen creations) I base b r rest G₁ s₁ w₁ fr₁ a₂ 1 oi)
    (h2 : ∀ env' hs', oi = .cont env' hs' → BodyMotive P fns regionLen creations I env' is hs' o)
    (h3 : ∀ out, oi = .halt out → o = .halt out) (hq : ∀ out, o = .halt out → Quiet rest) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' segs.length o := by
  obtain ⟨pre, st, post, rfl, hpre, his⟩ := segs_split hst hl
  obtain ⟨a₁, a₂, hp1, hp2, hp3⟩ := segsOk_append hok
  obtain ⟨halp, hstm, halq⟩ := aligned_split hal
  have hlen : (pre ++ (st, [i]) :: post).length = pre.length + (1 + post.length) := by
    simp only [List.length_append, List.length_cons]
    omega
  rw [hlen]
  refine Sim.bind (segs0_run hpre hp1 halp hb hinv hrel) ?_
  intro G₁ s₁ w₁ fr₁ _ _ hb₁ hn₁ hinv₁ hrel₁
  have hsim := h1 hp2 hinv₁ (hinv₁.atStmt (hb₁ ▸ hb) (hn₁ ▸ hstm)) hrel₁
  cases oi with
  | cont env' hs' =>
    refine Sim.bind hsim ?_
    intro G₂ s₂ w₂ fr₂ _ _ hb₂ hn₂ hinv₂ hrel₂
    exact h2 env' hs' rfl b r blk post a₂ a' base G₂ s₂ w₂ fr₂ rest his (fun x hx => hl x (by simp [hx])) hp3
      (halq fr₂ (by rw [hn₂, hn₁])) (by rw [hb₂, hb₁]; exact hb) hinv₂ hrel₂ hq
  | halt out =>
    rw [h3 out rfl]
    exact Sim.halt (n := 1) hsim

/-- The frame of `Inv` past the statements of the block `bs` reads, all of them carried: at its terminator. -/
theorem atTerm_of {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a : Abs}
    {bs : BlockSh} (hinv : Inv G s base P b r fr env a) (hbl : b.blocks[fr.block]? = some bs.blkN)
    (hseg : bs.segs.map (·.1) = bs.blkN.statements.toList) (hst : fr.stmt = bs.segs.length) : AtTerm fr bs.blkN :=
  ⟨hinv.body ▸ hinv.flags, hinv.body ▸ hbl, by rw [hst, ← List.length_map (f := (·.1)), hseg]; simp, hinv.work⟩

/-- The run of a block's U instructions from the start of the N block it carries: `Sim` of its statements. -/
theorem block_sim {f : HFunc} {b : Body} {r : FnRec} {bs : BlockSh} {env : HEnv} {hs : Fe.Sonatina.H.State} {o : BOut}
    {base : Nat} {G : W} {s : InterpState} {w : World} {fr : Frame} {rest : List Frame}
    (B : BlockFacts P f fns b r bs) (ihb : BodyMotive P fns regionLen creations I env bs.bU.body hs o)
    (hblk : fr.block = bs.n) (hst0 : fr.stmt = 0) (hinv : Inv G s base P b r fr env (headAbs bs))
    (hrel : StRel G s w hs) (hq : ∀ out, o = .halt out → Quiet rest) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr bs.exit bs.segs.length o := by
  obtain ⟨hmap, hlen, hflat⟩ := segsOf_spec B.segs
  have hal : Aligned bs.blkN fr bs.segs := by
    intro j st hj
    rw [hst0, Nat.zero_add]
    rw [hmap] at hj
    exact carried_get hj
  exact ihb b r bs.blkN bs.segs (headAbs bs) bs.exit base G s w fr rest (by simpa using hflat) hlen B.segsOk hal
    (by rw [hblk]; exact B.blkN) hinv hrel hq

/-- What a run of an accepted function from its prologue or from one of its blocks gives the spec: the motive of
    `ExecBlocks`.  For the prologue, the frame at the start of the body's entry block, `Inv` relating it to the
    environment under the entry's state; for a block, the frame at the start of the N block `bs` reads, `Inv` relating
    it, under `bs`'s state at its start, to every environment that entering its U block from `prev` makes.  A halt
    under quiet caller frames (`Quiet`). -/
def BlocksMotive (P : Program) (S : HSection) (fns : List FnRec) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (f : HFunc) (env : HEnv) (prev : Option Nat) (id : Nat)
    (hs : Fe.Sonatina.H.State) (o : FOut) : Prop :=
  ∀ (r : FnRec) (sh : Shape) (base : Nat) (G : W) (s : InterpState) (w : World) (fr : Frame) (rest : List Frame),
    shapeOf P S.module fns r = some sh → f = sh.f → fr.stmt = 0 →
    ((id = sh.pro.id ∧ fr.block = sh.body.entry ∧ Inv G s base P sh.body r fr env (entryAbs P sh.body r sh.f.params)) ∨
      ∃ bs ∈ sh.blks, id = bs.u ∧ fr.block = bs.n ∧
        ∀ env₁, Fe.Sonatina.H.enter S.module.structs env prev bs.bU = some env₁ →
          Inv G s base P sh.body r fr env₁ (headAbs bs)) →
    StRel G s w hs →
    (∀ vals hs', o = .ret vals hs' → ∃ v G' s' w' fr', G ≤ G' ∧ CellsKeep base s s' ∧
        Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧ AtReturn fr' v ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → Quiet rest → ∃ e, (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
        m s' w' ∧ StepExits P (specHost regionLen creations) I m s' w' e) ∧ OutMatches out e)

/-- What a run of an accepted function gives the spec: the motive of `ExecFunc`. -/
def FuncMotive (P : Program) (S : HSection) (fns : List FnRec) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (g : String) (vs : List Fe.Sonatina.H.Val)
    (hs : Fe.Sonatina.H.State) (o : FOut) : Prop :=
  ∀ (r : FnRec) (sh : Shape) (G : W) (s : InterpState) (w : World) (args : Array Value) (effects : Array (Nat × Ref))
    (rest : List Frame),
    shapeOf P S.module fns r = some sh → g = r.symbol → ArgsRel G s r args effects vs → StRel G s w hs →
    (∀ vals hs', o = .ret vals hs' → ∃ G' v s' w', G ≤ G' ∧ CellsKeep s.cells.size s s' ∧
        ReturnsTo P (specHost regionLen creations) I sh.fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → Quiet rest → ∃ e, ExitsWith P (specHost regionLen creations) I sh.fid args effects rest s w e ∧
        OutMatches out e)

theorem enter_noPhis {structs : List (String × List Fe.Sonatina.Ty)} {env : HEnv} {prev : Option Nat} {b : HBlock}
    (hp : b.phis = []) : Fe.Sonatina.H.enter structs env prev b = some env := by
  simp [Fe.Sonatina.H.enter, hp, bindVals]

theorem block?_head {f : HFunc} {e : HBlock} (h : f.blocks.head? = some e) : f.block? e.id = some e := by
  obtain ⟨name, params, rets, blocks⟩ := f
  cases blocks with
  | nil => cases h
  | cons e' bs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [HFunc.block?]

/-- A callee's return, by the induction's hypothesis for its run: what C1's soundness needs (`CalleeRet`). -/
theorem calleeRet {S : HSection} {g : String} {vs vals : List Fe.Sonatina.H.Val} {hs hs' : Fe.Sonatina.H.State}
    {G : W} {s : InterpState} {w : World} (hall : checkFns P S.module fns = true)
    (ih : FuncMotive P S fns regionLen creations I g vs hs (.ret vals hs')) (hrel : StRel G s w hs) :
    CalleeRet P (specHost regionLen creations) I fns g vs G s w vals hs' := by
  intro r' hrec
  obtain ⟨sh, hsh⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall r' (recOf_mem hrec))
  have F := shapeFacts hsh
  obtain ⟨func, hfunc, hbody⟩ := F.body
  obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hbody
  exact ⟨sh.fid, func, owner, proj, dimpl, res, sh.body, F.fid, hfunc, hk, fun argv rest hargs =>
    (ih r' sh G s w argv #[] rest hsh (recOf_symbol hrec).symm hargs hrel).1 vals hs' rfl⟩

/-- A callee's halt, by the induction's hypothesis for its run (`CalleeHalt`). -/
theorem calleeHalt {S : HSection} {g : String} {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State}
    {o : Fe.Sonatina.H.Outcome} {G : W} {s : InterpState} {w : World} (hall : checkFns P S.module fns = true)
    (ih : FuncMotive P S fns regionLen creations I g vs hs (.halt o)) (hrel : StRel G s w hs) :
    CalleeHalt P (specHost regionLen creations) I fns g vs G s w o := by
  intro r' hrec
  obtain ⟨sh, hsh⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall r' (recOf_mem hrec))
  have F := shapeFacts hsh
  obtain ⟨func, hfunc, hbody⟩ := F.body
  obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hbody
  exact ⟨sh.fid, func, owner, proj, dimpl, res, sh.body, F.fid, hfunc, hk, fun argv rest hargs hq =>
    (ih r' sh G s w argv #[] rest hsh (recOf_symbol hrec).symm hargs hrel).2 o rfl hq⟩

/-- **`funcSim`, by mutual induction on H's derivations**: a run of a function `checkFn` accepts, a run of its blocks
    from its prologue or its one block, and a run of that block's statements from a statement boundary, each give the
    spec's steps (`FuncMotive`, `BlocksMotive`, `BodyMotive`), every record of `fns` accepted with `fns` (`checkFns`).
    A call's callee runs in a part of the caller's derivation, so its hypothesis is the induction's, whatever calls
    whom among `fns`. -/
theorem funcSim_all {P : Program} {fns : List FnRec} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {S : HSection} {g : String} {vs : List Fe.Sonatina.H.Val} {st : Fe.Sonatina.H.State}
    {out : FOut} (hall : checkFns P S.module fns = true) (h : ExecFunc S I g vs st out) :
    FuncMotive P S fns regionLen creations I g vs st out := by
  refine ExecFunc.rec
    (motive_1 := fun env stmts hs o _ => BodyMotive P fns regionLen creations I env stmts hs o)
    (motive_2 := fun f env prev id hs o _ => BlocksMotive P S fns regionLen creations I f env prev id hs o)
    (motive_3 := fun g vs hs o _ => FuncMotive P S fns regionLen creations I g vs hs o)
    ?nil ?step ?exit ?ub ?alloca ?objAlloc ?malloc ?exhausted ?call ?callHalt ?goto ?ret ?halt ?bodyHalt ?mk h
  case nil =>
    intro env hs b r blk segs a a' base G s w fr rest hst hl hok hal hb hinv hrel _
    exact segs0_run (segs_nil hst) hok hal hb hinv hrel
  case step =>
    intro env env' i is hs hs' vals o hi hbv _ ih b r blk segs a a' base G s w fr rest hst hl hok hal hb hinv hrel hq
    exact split_sim hst hl hok hal hb hinv hrel (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁
      (.step hi hbv)) (fun _ _ he => by cases he; exact ih) (fun _ he => by cases he) hq
  case exit =>
    intro env i is hs e hi b r blk segs a a' base G s w fr rest hst hl hok hal hb hinv hrel hq
    exact split_sim (is := is) (oi := .halt (.ends (.error e))) hst hl hok hal hb hinv hrel
      (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁ (.exit hi)) (fun _ _ he => by cases he)
      (fun _ he => by cases he; rfl) hq
  case ub =>
    intro env i is hs hi b r blk segs a a' base G s w fr rest hst hl hok hal hb hinv hrel hq
    exact split_sim (is := is) (oi := .halt .ub) hst hl hok hal hb hinv hrel
      (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁ (.ub hi)) (fun _ _ he => by cases he)
      (fun _ he => by cases he; rfl) hq
  case alloca =>
    intro env env' i is hs ty n addr fresh o hsi hn ha hf hbv _ ih b r blk segs a a' base G s w fr rest hst hl hok
      hal hb hinv hrel hq
    exact split_sim hst hl hok hal hb hinv hrel (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁
      (.alloca hsi hn ha hf hbv)) (fun _ _ he => by cases he; exact ih) (fun _ he => by cases he) hq
  case objAlloc =>
    intro env env' i is hs ty n addr fresh o hsi hn ha hf hbv _ ih b r blk segs a a' base G s w fr rest hst hl hok
      hal hb hinv hrel hq
    exact split_sim hst hl hok hal hb hinv hrel (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁
      (.objAlloc hsi hn ha hf hbv)) (fun _ _ he => by cases he; exact ih) (fun _ he => by cases he) hq
  case malloc =>
    intro env env' i is hs op v addr fresh o hsi hv hsc hbud ha hf hbv _ ih b r blk segs a a' base G s w fr rest hst
      hl hok hal hb hinv hrel hq
    exact split_sim hst hl hok hal hb hinv hrel (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁
      (.malloc hsi hv hsc hbud ha hf hbv)) (fun _ _ he => by cases he; exact ih) (fun _ he => by cases he) hq
  case exhausted =>
    intro env i is hs op v hsi hv hsc hbud b r blk segs a a' base G s w fr rest hst hl hok hal hb hinv hrel hq
    exact split_sim (is := is) (oi := .halt .exhausted) hst hl hok hal hb hinv hrel
      (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁ (InstRun.exhausted (S := S) hsi hv hsc hbud))
      (fun _ _ he => by cases he) (fun _ he => by cases he; rfl) hq
  case call =>
    intro env env' i is hs hs' callee args vs vals o hsi ha _ hbv _ ihc ih b r blk segs a a' base G s w fr rest hst
      hl hok hal hb hinv hrel hq
    exact split_sim (oi := .cont env' hs') hst hl hok hal hb hinv hrel
      (fun h1 hinv₁ hat hrel₁ => call_sound (stmt1_call h1 hsi) hinv₁ hat hsi ha (calleeRet hall ihc hrel₁) hbv)
      (fun _ _ he => by cases he; exact ih) (fun _ he => by cases he) hq
  case callHalt =>
    intro env i is hs callee args vs o hsi ha _ ihc b r blk segs a a' base G s w fr rest hst hl hok hal hb hinv hrel
      hq
    exact split_sim (is := is) (oi := .halt o) hst hl hok hal hb hinv hrel
      (fun h1 hinv₁ hat hrel₁ => callHalt_sound (stmt1_call h1 hsi) hinv₁ hat hsi ha (calleeHalt hall ihc hrel₁)
        (hq _ rfl))
      (fun _ _ he => by cases he) (fun _ he => by cases he; rfl) hq
  case goto =>
    intro f env env₁ env₂ prev id dest hs hs₂ blk o hb he hbody ht hr ihb ihr r sh base G s w fr rest hsh hf hst0 hpre
      hrel
    have F := shapeFacts hsh
    subst hf
    rcases hpre with ⟨rfl, hentry, hinv⟩ | ⟨bs, hbs, rfl, hblk, hinv⟩
    · rw [block?_head F.pro] at hb
      cases hb
      rw [enter_noPhis F.proPhis] at he
      cases he
      obtain ⟨env', hs', hout, hag, hw, hh⟩ := deadObjs_run F.proBody hbody
      cases hout
      obtain ⟨b0, hb0, hn0, hterm, hb0p, -, hle⟩ := F.b0
      rw [hterm] at ht
      simp only [stepTerm, TRes.goto.injEq] at ht
      subst ht
      have hrel' : StRel G s w hs₂ := by
        unfold StRel WorldRel at hrel ⊢
        rw [hw, hh]
        exact hrel
      exact ihr r sh base G s w fr rest hsh rfl hst0
        (.inr ⟨b0, hb0, rfl, hentry.trans hn0.symm, fun env₁ he₁ => by
          rw [enter_noPhis hb0p] at he₁
          cases he₁
          exact (hinv.bindDead fun k hk => hag k (deadObjs_params F.proBody k hk)).weaken hle⟩) hrel'
    · have B := F.blks bs hbs
      rw [B.bU] at hb
      cases hb
      obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst', hinv', hrel'⟩ :=
        block_sim (rest := rest) B ihb hblk hst0 (hinv env₁ he) hrel (fun _ h => by cases h)
      obtain ⟨h1, h2, h3⟩ := stepTerm_goto ht
      obtain ⟨hmap, -, -⟩ := segsOf_spec B.segs
      have hat : AtTerm fr' bs.blkN := atTerm_of hinv' (by rw [hb', hblk]; exact B.blkN)
        (by rw [hmap, carried_eq h1 h2 h3]) (by rw [hst', hst0, Nat.zero_add])
      obtain ⟨bt, hbt, fr'', hd, hblk', hst', hstep, hinvT⟩ :=
        term_goto (host := specHost regionLen creations) (rest := rest) (w := w')
          (F.terms bs hbs) (fun bt hbt => ⟨(F.blks bt hbt).blkN, (F.blks bt hbt).phisOk⟩) hat hinv' ht
      subst hd
      obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr'' rest hsh rfl hst'
        (.inr ⟨bt, hbt, rfl, hblk', hinvT S.module.structs⟩) hrel'
      refine ⟨fun vals hs' heq => ?_, fun out heq hq => ?_⟩
      · obtain ⟨v, G'', s'', w'', fr'', hG', hk', hsteps', hatr, hv, hrel''⟩ := hret vals hs' heq
        exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hk.trans hk', hsteps.trans (.step hstep hsteps'), hatr, hv,
          hrel''⟩
      · obtain ⟨e, ⟨m, s'', w'', hst'', hx⟩, hm⟩ := hhalt out heq hq
        exact ⟨e, ⟨m, s'', w'', hsteps.trans (.step hstep hst''), hx⟩, hm⟩
  case ret =>
    intro f env env₁ env₂ prev id hs hs₂ blk vals hb he hbody ht ihb r sh base G s w fr rest hsh hf hst0 hpre hrel
    have F := shapeFacts hsh
    subst hf
    refine ⟨fun vals' hs' heq => ?_, fun out heq _ => (by cases heq)⟩
    cases heq
    rcases hpre with ⟨rfl, -, -⟩ | ⟨bs, hbs, rfl, hblk, hinv⟩
    · rw [block?_head F.pro] at hb
      cases hb
      obtain ⟨b0, -, -, hterm, -⟩ := F.b0
      rw [hterm] at ht
      simp [stepTerm] at ht
    · have B := F.blks bs hbs
      rw [B.bU] at hb
      cases hb
      obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst', hinv', hrel'⟩ :=
        block_sim (rest := rest) B ihb hblk hst0 (hinv env₁ he) hrel (fun _ h => by cases h)
      obtain ⟨ops, hU⟩ := stepTerm_ret ht
      obtain ⟨hmap, -, -⟩ := segsOf_spec B.segs
      have hat : AtTerm fr' bs.blkN := atTerm_of hinv' (by rw [hb', hblk]; exact B.blkN)
        (by rw [hmap, carried_eq (by rw [hU]; intro _ _ h; cases h) (by rw [hU]; intro _ _ h; cases h)
          (by rw [hU]; intro _ h; cases h)])
        (by rw [hst', hst0, Nat.zero_add])
      obtain ⟨v, hret, hv⟩ := term_sound (term_ret (F.terms bs hbs) ht) hinv' (by rw [hb', hblk]; exact B.blkN)
        hat.stmt ht
      exact ⟨v, G', s', w', fr', hG, hk, hsteps, hret, hv, hrel'⟩
  case halt =>
    intro f env env₁ env₂ prev id hs hs₂ blk o hb he hbody ht ihb r sh base G s w fr rest hsh hf hst0 hpre hrel
    have F := shapeFacts hsh
    subst hf
    refine ⟨fun vals hs' heq => (by cases heq), fun out heq hq => ?_⟩
    cases heq
    rcases hpre with ⟨rfl, -, -⟩ | ⟨bs, hbs, rfl, hblk, hinv⟩
    · rw [block?_head F.pro] at hb
      cases hb
      obtain ⟨b0, -, -, hterm, -⟩ := F.b0
      rw [hterm] at ht
      simp [stepTerm] at ht
    · have B := F.blks bs hbs
      rw [B.bU] at hb
      cases hb
      obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst', hinv', hrel'⟩ :=
        block_sim (rest := rest) B ihb hblk hst0 (hinv env₁ he) hrel (fun _ h => by cases h)
      obtain ⟨hmap, -, -⟩ := segsOf_spec B.segs
      obtain ⟨e, ⟨m, s'', w'', hst'', hx⟩, hm⟩ := term_halt (host := specHost regionLen creations) (rest := rest)
        (w := w') (F.terms bs hbs) hbody ht hinv' (by rw [hb', hblk]; exact B.blkN) hmap
        (by rw [hst', hst0, Nat.zero_add]) hq hrel'
      exact ⟨e, ⟨m, s'', w'', hsteps.trans hst'', hx⟩, hm⟩
  case bodyHalt =>
    intro f env env₁ prev id hs blk o hb he hbody ihb r sh base G s w fr rest hsh hf hst0 hpre hrel
    have F := shapeFacts hsh
    subst hf
    refine ⟨fun vals hs' heq => (by cases heq), fun out heq hq => ?_⟩
    cases heq
    rcases hpre with ⟨rfl, -, -⟩ | ⟨bs, hbs, rfl, hblk, hinv⟩
    · rw [block?_head F.pro] at hb
      cases hb
      rw [enter_noPhis F.proPhis] at he
      cases he
      obtain ⟨_, _, hout, -⟩ := deadObjs_run F.proBody hbody
      cases hout
    · have B := F.blks bs hbs
      rw [B.bU] at hb
      cases hb
      exact block_sim B ihb hblk hst0 (hinv env₁ he) hrel fun _ _ => hq
  case mk =>
    intro name vs hs f e env o hf he hp hr ihr r sh G s w args effects rest hsh hg ha hrel
    have F := shapeFacts hsh
    subst hg
    rw [F.func] at hf
    cases hf
    rw [F.pro] at he
    cases he
    obtain ⟨func, hfunc, hbody⟩ := F.body
    obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hbody
    obtain ⟨fr₀, G₀, s₀, w₀, hent, hG₀, hk₀, hblk, hst0, hinv, hrel₀⟩ :=
      enter_sound (host := specHost regionLen creations) (I := I) hfunc hk F.entry ha hp hrel
    obtain ⟨hret, hhalt⟩ := ihr r sh s.cells.size G₀ s₀ w₀ fr₀ rest hsh rfl hst0 (.inl ⟨rfl, hblk, hinv⟩) hrel₀
    refine ⟨fun vals hs' heq => ?_, fun out heq hq => ?_⟩
    · obtain ⟨v, G', s', w', fr', hG, hk', hsteps, hatr, hv, hrel'⟩ := hret vals hs' heq
      exact ⟨G', v, s', w', W.le_trans hG₀ hG, hk₀.trans hk', ⟨fr₀, s₀, w₀, fr', hent, hsteps, hatr⟩, hv, hrel'⟩
    · obtain ⟨e, ⟨m, s', w', hsteps, hx⟩, hm⟩ := hhalt out heq hq
      exact ⟨e, .inr ⟨fr₀, s₀, w₀, m, s', w', hent, hsteps, hx⟩, hm⟩

/-! ## The statements -/

/-- One U function simulates one normalized body (§3.1): every run of the function `r.symbol` of any section whose
    module is `U`, on U values related to a spec call's arguments, from related states, is matched by fe-spec's call of
    the body `f` on the EVM host, under any caller frames `rest`: a return by the call's return of a related value, in a
    ghost world as large, the cells there were before the call kept, the states related after; a halt, under quiet
    caller frames (`Quiet`), by an exit of the call it matches (never `ub`, never `exhausted`). -/
def FuncSim (P : Program) (U : HModule) (r : FnRec) : Prop :=
  ∀ (S : HSection), S.module = U → ∀ (f : FuncId), r.func? = some f →
  ∀ (regionLen : Nat) (creations : List (String × ByteArray)) (I : ExecutionEnv) (vs : List Fe.Sonatina.H.Val)
    (st : Fe.Sonatina.H.State) (out : FOut), ExecFunc S I r.symbol vs st out →
  ∀ (W : W) (s : InterpState) (w : World) (args : Array Value) (effects : Array (Nat × Ref)) (rest : List Frame),
    ArgsRel W s r args effects vs → StRel W s w st →
    (∀ vals st', out = .ret vals st' → ∃ W' v s' w', W ≤ W' ∧ CellsKeep s.cells.size s s' ∧
        ReturnsTo P (specHost regionLen creations) I f args effects rest s w v s' w' ∧
        ValRel W' s' r.ret v vals.head? ∧ StRel W' s' w' st') ∧
    (∀ o, out = .halt o → Quiet rest → ∃ e, ExitsWith P (specHost regionLen creations) I f args effects rest s w e ∧
        OutMatches o e)

/-- **`funcSim`**: the function a plan `checkFn` accepts simulates its body, every record of `fns` accepted with
    `fns`. -/
theorem funcSim {P : Program} {S : HSection} {fns : List FnRec} {r : FnRec} {f : FuncId}
    (hall : checkFns P S.module fns = true) (hc : checkFn P S.module fns r = true) (hf : r.func? = some f)
    {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {vs : List Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {out : FOut} (h : ExecFunc S I r.symbol vs st out) {G : W} {s : InterpState}
    {w : World} {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (ha : ArgsRel G s r args effects vs) (hs : StRel G s w st) :
    (∀ vals st', out = .ret vals st' → ∃ G' v s' w', G ≤ G' ∧ CellsKeep s.cells.size s s' ∧
        ReturnsTo P (specHost regionLen creations) I f args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' st') ∧
    (∀ o, out = .halt o → Quiet rest → ∃ e, ExitsWith P (specHost regionLen creations) I f args effects rest s w e ∧
        OutMatches o e) := by
  obtain ⟨sh, hsh⟩ := Option.isSome_iff_exists.mp hc
  have hfid : f = sh.fid := by
    rw [(shapeFacts hsh).fid] at hf
    exact (Option.some.inj hf).symm
  subst hfid
  exact funcSim_all hall h r sh G s w args effects rest hsh rfl ha hs

/-- **The checker's soundness**: each plan of a set `checkFns` accepts is a simulation (`FuncSim`). -/
theorem checkFn_sound {P : Program} {U : HModule} {fs : List FnRec} {r : FnRec} (hc : checkFns P U fs = true)
    (hr : r ∈ fs) : FuncSim P U r := by
  intro S hS f hf regionLen creations I vs st out h W s w args effects rest ha hs
  subst hS
  exact funcSim hc (List.all_eq_true.mp hc r hr) hf h ha hs

end Fe.Link2
