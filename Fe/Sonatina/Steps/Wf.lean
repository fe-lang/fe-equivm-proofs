import Fe.Sonatina.Steps.Dom
import Fe.Sonatina.Steps.Eq
import Fe.Sonatina.Steps.Record

/-!
# Well-formed machine IR and strict SSA (design §4.1, review C-6, H-1, M-1)

`Func.wf sig syms f`: the structural rules every snapshot of the machine stage keeps.  Blocks,
the entry first, with distinct ids; the entry has no phis and no slot targets it; every target
is a block; each phi has one operand from each predecessor and none from elsewhere.  Every type
is `i256`, every immediate an `i256` below `2 ^ 256`; every `sym_addr`/`sym_size` names a
symbol of `syms`, and every `get_function_ptr %f` the symbol `%f`; every `call` names a function
of the module (`sig`) with as many parameters as arguments and as many results as the statement
binds; every `return` returns as many values as the function's results; every `br_table` has a
default and distinct immediate keys; no `evm_malloc`, `alloca`, `insert_value`, `extract_value`
or `evm_msize`.  `FuncSnap.wf` adds the instruction ids: one per line, distinct in the function.

`VFunc` is a snapshot with its maps: blocks by id, each block's instruction ids, the block and
line of each instruction id, the definition of each value (`Def`).

`ssa f T` (strict SSA on the reachable set of a dominator tree `T` that `DomTree.valid`
accepts): every value is defined once, over the parameters, phis and statement results; a use
before statement `k` of a reachable block `b` (its terminator for `k` the statement count) is a
parameter, a phi of `b`, a result of a statement of `b` before `k`, or defined in a strict tree
ancestor of `b` (`DomAt`, `useOk_sound`); a phi's operand from a reachable predecessor `p` is a
parameter or defined in an ancestor-or-self of `p` (`phiUseOk_sound`).  Uses in unreachable
blocks, and phi operands from unreachable predecessors, are not checked: they never run.
-/

namespace Fe.Sonatina.Steps

/-! ## Distinct naturals -/

def distinctAux : NatMap Unit → List Nat → Bool
  | _, [] => true
  | seen, x :: xs => match seen.insertNew x () with
    | some seen' => distinctAux seen' xs
    | none => false

/-- The list has no element twice. -/
def distinct (l : List Nat) : Bool := distinctAux .empty l

theorem distinctAux_sound : ∀ (seen : NatMap Unit) (l : List Nat), distinctAux seen l = true →
    l.Nodup ∧ ∀ x ∈ l, seen.find? x = none
  | _, [], _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | seen, x :: xs, h => by
    simp only [distinctAux, NatMap.insertNew_spec] at h
    cases hnone : (seen.find? x).isNone with
    | true =>
      simp only [hnone, ↓reduceIte] at h
      have hnone' : seen.find? x = none := Option.isNone_iff_eq_none.mp hnone
      obtain ⟨hx, hxs⟩ := distinctAux_sound _ xs h
      refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_, hx⟩, fun y hy => ?_⟩
      · have := hxs x hm; simp at this
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hnone'
        · have := hxs y hy
          rw [NatMap.find?_insert] at this
          split at this
          · cases this
          · exact this
    | false => simp only [hnone, Bool.false_eq_true, ↓reduceIte] at h

theorem distinct_nodup {l : List Nat} (h : distinct l = true) : l.Nodup :=
  (distinctAux_sound _ _ h).1

/-! ## Well-formed functions -/

/-- `i256`, the machine IR's one type. -/
def _root_.Fe.Sonatina.Ty.word (t : Ty) : Bool := decide (t = .int 256)

/-- An operand of the machine IR: a value, or an `i256` immediate below `2 ^ 256`. -/
def _root_.Fe.Sonatina.Operand.wf : Operand → Bool
  | .var _ => true
  | .imm bits v => bits == 256 && decide (v < 2 ^ 256)

/-- An immediate's value. -/
def _root_.Fe.Sonatina.Operand.immVal? : Operand → Option Nat
  | .imm _ v => some v
  | _ => none

/-- The parameter and result counts of each function of a module. -/
abbrev Sigs := String → Option (Nat × Nat)

def _root_.Fe.Sonatina.Module.sig (M : Module) : Sigs :=
  fun n => (M.func? n).map fun g => (g.params.length, g.rets.length)

/-- An instruction that binds `n` values: of the machine IR, its operands well formed, its
    symbol one of `syms`, its callee a function of `sig` with as many parameters as arguments
    and `n` results, its memory type `i256`; not `evm_msize`, which the semantics leaves
    stuck. -/
def _root_.Fe.Sonatina.Inst.wf (sig : Sigs) (syms : List String) (n : Nat) (i : Inst) : Bool :=
  i.machine && i.args.all Operand.wf && match i with
    | .symAddr s | .symSize s => syms.contains s
    | .funcPtr f => syms.contains s!"%{f}"
    | .evm .msize _ => false
    | .call callee args => sig callee == some (args.length, n)
    | .mload _ ty | .mstore _ _ ty => ty.word
    | _ => true

/-- A terminator of a function with `n` results: its operands well formed; a `return` of `n`
    values; a `br_table` with a default and distinct immediate keys (review C-6). -/
def _root_.Fe.Sonatina.Term.wf (n : Nat) (t : Term) : Bool :=
  t.args.all Operand.wf && match t with
    | .ret vs => vs.length == n
    | .brTable _ d cases => d.isSome && cases.all (·.1.immVal?.isSome) &&
        distinct (cases.filterMap (·.1.immVal?))
    | _ => true

/-- The predecessors of each block. -/
def predMap (f : Func) : NatMap (List Nat) :=
  f.blocks.foldl (fun m b => b.term.succs.foldl (fun m s => m.insert s (b.id :: (m.find? s).getD [])) m)
    .empty

/-- The control flow of `f`: an entry, with no phis; distinct block ids; every target a block,
    and none the entry; each phi with one operand from each predecessor, and none from
    elsewhere. -/
def _root_.Fe.Sonatina.Func.cfgOk (f : Func) : Bool :=
  match f.blocks.head? with
  | none => false
  | some e =>
    let B := NatMap.ofListBy (·.id) f.blocks
    let P := predMap f
    e.phis.isEmpty && distinct (f.blocks.map (·.id)) && f.blocks.all fun b =>
      b.term.succs.all (fun t => t != e.id && (B.find? t).isSome) &&
      b.phis.all fun phi =>
        let ins := phi.incoming.map (·.2)
        let ps := (P.find? b.id).getD []
        distinct ins && ins.all ps.contains && ps.all ins.contains

/-- Control-flow check reusing a precomputed unique block-id set `B`, skipping `predMap`
    when no block has phis (`cfgOkWithB_eq`). -/
def cfgOkWithB (B : NatMap Unit) (f : Func) : Bool :=
  match f.blocks.head? with
  | none => false
  | some e =>
    let hasPhis := f.blocks.any fun b => !b.phis.isEmpty
    let P := if hasPhis then predMap f else .empty
    e.phis.isEmpty && f.blocks.all fun b =>
      b.term.succs.all (fun t => t != e.id && (B.find? t).isSome) &&
      b.phis.all fun phi =>
        let ins := phi.incoming.map (·.2)
        let ps := (P.find? b.id).getD []
        distinct ins && ins.all ps.contains && ps.all ins.contains

private theorem blockIdSet_isSome_eq_distinctAux : ∀ (m : NatMap Unit) (bs : List Block),
    (blockIdSet m bs).isSome = distinctAux m (bs.map (·.id))
  | _, [] => rfl
  | m, b :: rest => by
    simp only [blockIdSet, List.map_cons, distinctAux]
    cases m.insertNew b.id () with
    | none => rfl
    | some m' => exact blockIdSet_isSome_eq_distinctAux m' rest

private theorem find?_isSome_eq_any (bs : List Block) (t : Nat) :
    (bs.find? (·.id == t)).isSome = bs.any (·.id == t) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.find?_cons, List.any_cons]
    cases (b.id == t) with
    | true => rfl
    | false => exact ih

private theorem any_true_of_mem {α : Type} {p : α → Bool} :
    ∀ {l : List α} {a : α}, a ∈ l → p a = true → l.any p = true
  | [], _, h, _ => nomatch h
  | x :: xs, a, h, hp => by
    simp only [List.any_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · rw [hp]; rfl
    · rw [any_true_of_mem hrest hp, Bool.or_true]

private theorem wf_list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.all_cons, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem cfgOkWithB_eq (f : Func) :
    (match blockIdSet .empty f.blocks with
      | some B => cfgOkWithB B f
      | none => false) = f.cfgOk := by
  have hdist := blockIdSet_isSome_eq_distinctAux .empty f.blocks
  cases hB : blockIdSet .empty f.blocks with
  | none =>
    rw [hB] at hdist
    have hd : distinct (f.blocks.map (·.id)) = false := hdist.symm
    unfold Func.cfgOk
    cases f.blocks.head? with
    | none => rfl
    | some e => simp only [hd, Bool.and_false, Bool.false_and]
  | some B =>
    rw [hB] at hdist
    have hd : distinct (f.blocks.map (·.id)) = true := hdist.symm
    obtain ⟨_, _, hfind⟩ := blockIdSet_spec .empty f.blocks B hB
    have hBeq : ∀ t, (B.find? t).isSome = ((NatMap.ofListBy (·.id) f.blocks).find? t).isSome := by
      intro t
      rw [hfind t, NatMap.find?_empty, Option.isSome_none, Bool.false_or,
        NatMap.find?_ofListBy, find?_isSome_eq_any]
    unfold cfgOkWithB Func.cfgOk
    cases f.blocks.head? with
    | none => rfl
    | some e =>
      simp only [hd, Bool.and_true]
      congr 1
      refine wf_list_all_congr fun b hb => ?_
      congr 1
      · refine wf_list_all_congr fun t _ => ?_
        rw [hBeq t]
      · cases hphis : b.phis with
        | nil => rfl
        | cons φ rest =>
          have hany : (f.blocks.any fun blk => !blk.phis.isEmpty) = true :=
            any_true_of_mem hb (by simp only [hphis, List.isEmpty_cons, Bool.not_false])
          simp only [hany, ↓reduceIte]

/-- Every type of `f` is `i256`: parameters, results, phis, statement results. -/
def _root_.Fe.Sonatina.Func.wordTyped (f : Func) : Bool :=
  f.params.all (·.2.word) && f.rets.all Ty.word && f.blocks.all fun b =>
    b.phis.all (·.ty.word) && b.body.all fun s => s.dsts.all (·.2.word)

/-- A well-formed function of the machine IR, in a module of signatures `sig` and a section of
    symbols `syms`. -/
def _root_.Fe.Sonatina.Func.wf (sig : Sigs) (syms : List String) (f : Func) : Bool :=
  f.machine && f.wordTyped && f.cfgOk && f.blocks.all fun b =>
    b.phis.all (·.incoming.all (·.1.wf)) && b.body.all (fun s => s.inst.wf sig syms s.dsts.length) &&
      b.term.wf f.rets.length

/-- Every function of the module is well formed in it. -/
def _root_.Fe.Sonatina.Module.wf (syms : List String) (M : Module) : Bool :=
  M.funcs.all (Func.wf M.sig syms)

/-- The instruction ids of a snapshot: one per line of each block (its phis, statements and
    terminator), all distinct. -/
def FuncSnap.idsOk (s : FuncSnap) : Bool :=
  s.insts.length == s.func.blocks.length &&
    (s.insts.zip s.func.blocks).all (fun ib => ib.1.length == ib.2.phis.length + ib.2.body.length + 1) &&
    distinct s.insts.flatten

def FuncSnap.wf (sig : Sigs) (syms : List String) (s : FuncSnap) : Bool :=
  s.func.wf sig syms && s.idsOk

theorem _root_.Fe.Sonatina.Func.wf_machine {sig : Sigs} {syms : List String} {f : Func}
    (h : f.wf sig syms = true) : f.machine = true := by
  unfold Func.wf at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem _root_.Fe.Sonatina.Func.wf_words {sig : Sigs} {syms : List String} {f : Func}
    (h : f.wf sig syms = true) :
    (∀ p ∈ f.params, p.2 = .int 256) ∧ ∀ b ∈ f.blocks, (∀ phi ∈ b.phis, phi.ty = .int 256) ∧
      ∀ s ∈ b.body, ∀ d ∈ s.dsts, d.2 = .int 256 := by
  unfold Func.wf Func.wordTyped at h
  simp only [Bool.and_eq_true, List.all_eq_true, Ty.word, decide_eq_true_eq] at h
  exact ⟨h.1.1.2.1.1, fun b hb => ⟨(h.1.1.2.2 b hb).1, (h.1.1.2.2 b hb).2⟩⟩

theorem _root_.Fe.Sonatina.Func.wf_ids {sig : Sigs} {syms : List String} {f : Func}
    (h : f.wf sig syms = true) : (f.blocks.map (·.id)).Nodup := by
  unfold Func.wf at h
  simp only [Bool.and_eq_true] at h
  have hc := h.1.2
  unfold Func.cfgOk at hc
  split at hc
  · cases hc
  · simp only [Bool.and_eq_true] at hc
    exact distinct_nodup hc.1.2

theorem _root_.Fe.Sonatina.Func.wf_operands {sig : Sigs} {syms : List String} {f : Func}
    (h : f.wf sig syms = true) {b : Block} (hb : b ∈ f.blocks) :
    (∀ phi ∈ b.phis, ∀ p ∈ phi.incoming, p.1.wf = true) ∧
      (∀ s ∈ b.body, ∀ o ∈ s.inst.args, o.wf = true) ∧ ∀ o ∈ b.term.args, o.wf = true := by
  unfold Func.wf at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hph, hbody⟩, hterm⟩ := h.2 b hb
  refine ⟨hph, fun s hs => ?_, ?_⟩
  · have := hbody s hs
    unfold Inst.wf at this
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    exact this.1.2
  · unfold Term.wf at hterm
    simp only [Bool.and_eq_true, List.all_eq_true] at hterm
    exact hterm.1

theorem _root_.Fe.Sonatina.Module.wf_machine {syms : List String} {M : Module}
    (h : M.wf syms = true) : M.machine = true :=
  List.all_eq_true.mpr fun f hf => Func.wf_machine (List.all_eq_true.mp h f hf)

theorem _root_.Fe.Sonatina.Module.wf_func {syms : List String} {M : Module} (h : M.wf syms = true)
    {name : String} {f : Func} (hf : M.func? name = some f) : f.wf M.sig syms = true :=
  List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)

/-! ## Functions with their maps -/

/-- Where a value is defined: a parameter, a phi of a block, a result of a block's statement
    (its index). -/
inductive Def where
  | param
  | phi (block : Nat)
  | stmt (block index : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- The definitions of `f`, in order: its parameters, then each block's phis and statement
    results. -/
def defList (f : Func) : List (Nat × Def) :=
  f.params.map (fun p => (p.1, .param)) ++ f.blocks.flatMap fun b =>
    b.phis.map (fun phi => (phi.dst, .phi b.id)) ++
      b.body.zipIdx.flatMap fun sk => sk.1.dsts.map fun d => (d.1, .stmt b.id sk.2)

def defsOf (f : Func) : NatMap Def := .ofList (defList f)

/-- A line of a block: a phi, a statement, the terminator. -/
inductive Line where
  | phi (p : Phi)
  | stmt (s : Stmt)
  | term (t : Term)
  deriving Repr

/-- A function with its maps (design §4.1): blocks by id, each block's instruction ids (its
    phis, statements and terminator), the block and line of each instruction id, the
    definition of each value. -/
structure VFunc where
  func : Func
  blocks : NatMap Block
  ids : NatMap (List Nat)
  lines : NatMap (Nat × Nat)
  defs : NatMap Def

def VFunc.of (s : FuncSnap) : VFunc where
  func := s.func
  blocks := .ofListBy (·.id) s.func.blocks
  ids := .ofList ((s.func.blocks.zip s.insts).map fun bi => (bi.1.id, bi.2))
  lines := .ofList ((s.func.blocks.zip s.insts).flatMap fun bi =>
    bi.2.zipIdx.map fun ik => (ik.1, (bi.1.id, ik.2)))
  defs := defsOf s.func

/-- The line at index `k` of a block: its phis first, then its statements, then its
    terminator. -/
def _root_.Fe.Sonatina.Block.line? (b : Block) (k : Nat) : Option Line :=
  match b.phis[k]? with
  | some p => some (.phi p)
  | none => match b.body[k - b.phis.length]? with
    | some s => some (.stmt s)
    | none => if k = b.phis.length + b.body.length then some (.term b.term) else none

/-- The instruction of id `i`: its block and its line. -/
def VFunc.inst? (V : VFunc) (i : Nat) : Option (Nat × Line) :=
  (V.lines.find? i).bind fun bk => (V.blocks.find? bk.1).bind fun blk =>
    (blk.line? bk.2).map (bk.1, ·)

/-! ## Strict SSA -/

/-- A use of the operand before statement `k` of block `b` (its terminator for `k` the
    statement count): a parameter, a phi of `b`, a result of a statement of `b` before `k`, or
    defined in a strict ancestor of `b`. -/
def useOk (D : NatMap Def) (T : DomTree) (b k : Nat) : Operand → Bool
  | .var v => match D.find? v with
    | some .param => true
    | some (.phi d) => if d == b then true else T.anc d b
    | some (.stmt d j) => if d == b then Nat.blt j k else T.anc d b
    | none => false
  | _ => true

/-- Same as `useOk`, using O(1) Euler-tour dominance `T.ancE` (sound under `T.valid f = true`). -/
def useOkE (D : NatMap Def) (T : DomTree) (b k : Nat) : Operand → Bool
  | .var v => match D.find? v with
    | some .param => true
    | some (.phi d) => if d == b then true else T.ancE d b
    | some (.stmt d j) => if d == b then Nat.blt j k else T.ancE d b
    | none => false
  | _ => true

/-- A use of the operand by a phi, from predecessor `p`: a parameter, or defined in an
    ancestor-or-self of `p`. -/
def phiUseOk (D : NatMap Def) (T : DomTree) (p : Nat) : Operand → Bool
  | .var v => match D.find? v with
    | some .param => true
    | some (.phi d) => T.anc d p
    | some (.stmt d _) => T.anc d p
    | none => false
  | _ => true

/-- Same as `phiUseOk`, using O(1) Euler-tour dominance `T.ancE` (sound under `T.eulerCheck = true`). -/
def phiUseOkE (D : NatMap Def) (T : DomTree) (p : Nat) : Operand → Bool
  | .var v => match D.find? v with
    | some .param => true
    | some (.phi d) => T.ancE d p
    | some (.stmt d _) => T.ancE d p
    | none => false
  | _ => true

/-- Build a `NatMap Def` from `l` while checking that all keys are distinct in a single traversal. -/
def defsOfDistinctAux : List (Nat × Def) → NatMap Def → Option (NatMap Def)
  | [], m => some m
  | (k, d) :: xs, m => match m.insertNew k d with
    | some m' => defsOfDistinctAux xs m'
    | none => none

/-- Single-pass `defsOf` and duplicate-id check for `f` (`defsOfDistinct_eq`). -/
def defsOfDistinct (f : Func) : Option (NatMap Def) :=
  defsOfDistinctAux (defList f) .empty

/-- Check all statement operand uses in a block without allocating `b.body.zipIdx`. -/
def bodyUsesOkE (D : NatMap Def) (T : DomTree) (bid : Nat) : Nat → List Stmt → Bool
  | _, [] => true
  | k, s :: rest => s.inst.args.all (useOkE D T bid k) && bodyUsesOkE D T bid (k + 1) rest

/-- Strict SSA on the blocks `T` claims reachable (uses O(1) `ancE` when `T.euler` is present). -/
def ssa (f : Func) (T : DomTree) : Bool :=
  match defsOfDistinct f with
  | none => false
  | some D =>
    T.eulerCheck && f.blocks.all fun b => (T.reach.find? b.id).isNone ||
      (b.phis.all fun phi => phi.incoming.all fun op =>
        (T.reach.find? op.2).isNone || phiUseOkE D T op.2 op.1) &&
      bodyUsesOkE D T b.id 0 b.body &&
      b.term.args.all (useOkE D T b.id b.body.length)

private theorem distinctAux_of_nodup : ∀ (seen : NatMap Unit) (l : List Nat),
    l.Nodup → (∀ x ∈ l, seen.find? x = none) → distinctAux seen l = true
  | _, [], _, _ => rfl
  | seen, x :: xs, hnd, hnone => by
    rw [List.nodup_cons] at hnd
    simp only [distinctAux, NatMap.insertNew_spec, hnone x (List.mem_cons_self ..), Option.isNone_none, ↓reduceIte]
    refine distinctAux_of_nodup _ xs hnd.2 fun y hy => ?_
    rw [NatMap.find?_insert]
    have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
    simp only [hne, ↓reduceIte]
    exact hnone y (List.mem_cons_of_mem x hy)

private theorem lookup_none_of_not_mem_fst : ∀ {l : List (Nat × Def)} {k : Nat},
    k ∉ l.map (·.1) → l.lookup k = none
  | [], _, _ => rfl
  | (a, b) :: xs, k, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup_cons, beq_false_of_ne h.1]
    exact lookup_none_of_not_mem_fst h.2

private theorem defsOfDistinctAux_some :
    ∀ {l : List (Nat × Def)} {m D : NatMap Def},
      defsOfDistinctAux l m = some D →
      (l.map (·.1)).Nodup ∧
      (∀ p ∈ l, m.find? p.1 = none) ∧
      (∀ x, D.find? x = match l.lookup x with | some d => some d | none => m.find? x)
  | [], m, D, h => by
    simp only [defsOfDistinctAux, Option.some.injEq] at h
    subst h
    exact ⟨List.nodup_nil, (fun _ hm => nomatch hm), fun _ => rfl⟩
  | (k, d) :: xs, m, D, h => by
    simp only [defsOfDistinctAux, NatMap.insertNew_spec] at h
    cases hnone : (m.find? k).isNone with
    | true =>
      simp only [hnone, ↓reduceIte] at h
      have hnone' : m.find? k = none := Option.isNone_iff_eq_none.mp hnone
      obtain ⟨hnd, hxs_none, hfind⟩ := defsOfDistinctAux_some h
      have hnotmem : k ∉ xs.map (·.1) := by
        intro hm
        obtain ⟨p, hpm, hpk⟩ := List.mem_map.mp hm
        have := hxs_none p hpm
        rw [NatMap.find?_insert, hpk, ite_eq_left rfl] at this
        cases this
      refine ⟨List.nodup_cons.mpr ⟨hnotmem, hnd⟩, ⟨fun p hp => ?_, fun x => ?_⟩⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hnone'
        · have := hxs_none p hp
          rw [NatMap.find?_insert] at this
          split at this
          · cases this
          · exact this
      · rw [hfind x]
        simp only [List.lookup_cons]
        exact if hx : x = k then by
          subst hx
          rw [lookup_none_of_not_mem_fst hnotmem]
          simp only [show (x == x) = true from Nat.beq_refl x, NatMap.find?_insert, ↓reduceIte]
        else by
          have hbx : (x == k) = false := beq_false_of_ne hx
          simp only [hbx, NatMap.find?_insert, hx, ↓reduceIte]
    | false => simp only [hnone, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem defsOfDistinctAux_of_nodup :
    ∀ {l : List (Nat × Def)} {m : NatMap Def},
      (l.map (·.1)).Nodup → (∀ p ∈ l, m.find? p.1 = none) →
      ∃ D, defsOfDistinctAux l m = some D
  | [], m, _, _ => ⟨m, rfl⟩
  | (k, d) :: xs, m, hnd, hnone => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [defsOfDistinctAux, NatMap.insertNew_spec, hnone (k, d) (List.mem_cons_self ..), Option.isNone_none, ↓reduceIte]
    refine defsOfDistinctAux_of_nodup hnd.2 fun p hp => ?_
    rw [NatMap.find?_insert]
    have hne : p.1 ≠ k := fun h => by
      have hpm : p.1 ∈ xs.map (·.1) := List.mem_map_of_mem hp
      exact hnd.1 (h ▸ hpm)
    simp only [hne, ↓reduceIte]
    exact hnone p (List.mem_cons_of_mem _ hp)

private theorem bodyUsesOkE_eq_zipIdx (D : NatMap Def) (T : DomTree) (bid : Nat) :
    ∀ (k : Nat) (l : List Stmt),
      bodyUsesOkE D T bid k l = (l.zipIdx k).all fun sk => sk.1.inst.args.all (useOkE D T bid sk.2)
  | _, [] => rfl
  | k, s :: rest => by
    simp only [bodyUsesOkE, List.zipIdx_cons, List.all_cons, bodyUsesOkE_eq_zipIdx D T bid (k + 1) rest]

private theorem useOkE_congr {D₁ D₂ : NatMap Def} (hD : ∀ x, D₁.find? x = D₂.find? x)
    (T : DomTree) (b k : Nat) (o : Operand) : useOkE D₁ T b k o = useOkE D₂ T b k o := by
  cases o with
  | imm _ _ => rfl
  | var v => simp only [useOkE, hD v]

private theorem phiUseOkE_congr {D₁ D₂ : NatMap Def} (hD : ∀ x, D₁.find? x = D₂.find? x)
    (T : DomTree) (p : Nat) (o : Operand) : phiUseOkE D₁ T p o = phiUseOkE D₂ T p o := by
  cases o with
  | imm _ _ => rfl
  | var v => simp only [phiUseOkE, hD v]

/-- `ssa` agrees identically with the two-pass `distinct`/`defsOf` formulation. -/
theorem ssa_eq_old (f : Func) (T : DomTree) :
    ssa f T =
      (let D := defsOf f
       distinct ((defList f).map (·.1)) && T.eulerCheck && f.blocks.all fun b => (T.reach.find? b.id).isNone ||
         (b.phis.all fun phi => phi.incoming.all fun op =>
           (T.reach.find? op.2).isNone || phiUseOkE D T op.2 op.1) &&
         (b.body.zipIdx.all fun sk => sk.1.inst.args.all (useOkE D T b.id sk.2)) &&
         b.term.args.all (useOkE D T b.id b.body.length)) := by
  unfold ssa defsOfDistinct
  cases hdd : defsOfDistinctAux (defList f) .empty with
  | none =>
    cases hdist : distinct ((defList f).map (·.1)) with
    | false => rfl
    | true =>
      obtain ⟨D, hD⟩ := defsOfDistinctAux_of_nodup (m := .empty) (distinct_nodup hdist) (fun _ _ => rfl)
      rw [hD] at hdd; cases hdd
  | some D =>
    obtain ⟨hnd, _, hfind⟩ := defsOfDistinctAux_some hdd
    have hdist : distinct ((defList f).map (·.1)) = true :=
      distinctAux_of_nodup .empty _ hnd (fun _ _ => rfl)
    have hDeq : ∀ x, D.find? x = (defsOf f).find? x := fun x => by
      rw [hfind x, defsOf, NatMap.find?_ofList]
      cases (defList f).lookup x <;> rfl
    have huse : ∀ b k, useOkE D T b k = useOkE (defsOf f) T b k :=
      fun b k => funext fun o => useOkE_congr hDeq T b k o
    have hphi : ∀ p, phiUseOkE D T p = phiUseOkE (defsOf f) T p :=
      fun p => funext fun o => phiUseOkE_congr hDeq T p o
    simp only [hdist, Bool.true_and, bodyUsesOkE_eq_zipIdx, huse, hphi]

/-! ## What the checks give -/

/-- `v` is a phi or a statement result of block `d`, the block `Func.block?` finds. -/
def DefinedIn (f : Func) (d v : Nat) : Prop :=
  ∃ blk, f.block? d = some blk ∧
    (v ∈ blk.phis.map (·.dst) ∨ ∃ s ∈ blk.body, v ∈ s.dsts.map (·.1))

/-- `v`'s definition dominates the point before statement `k` of block `b` (its terminator for
    `k` the statement count): a parameter, a phi of `b`, a result of a statement of `b` before
    `k`, or a definition in a strict tree ancestor of `b`. -/
def DomAt (f : Func) (T : DomTree) (b k v : Nat) : Prop :=
  v ∈ f.params.map (·.1) ∨
  (∃ blk, f.block? b = some blk ∧ (v ∈ blk.phis.map (·.dst) ∨
    ∃ j < k, ∃ s, blk.body[j]? = some s ∧ v ∈ s.dsts.map (·.1))) ∨
  ∃ d, d ≠ b ∧ T.Anc d b ∧ DefinedIn f d v

theorem find_id_of_mem : ∀ {l : List Block}, (l.map (·.id)).Nodup → ∀ {b : Block}, b ∈ l →
    l.find? (·.id == b.id) = some b
  | [], _, _, hb => nomatch hb
  | a :: l, hn, b, hb => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.find?_cons]
    by_cases ha : a.id = b.id
    · have hab : a = b := by
        rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact absurd (by rw [ha]; exact List.mem_map_of_mem hb) hn.1
      subst hab; simp
    · have hb' : b ∈ l := by
        rcases List.mem_cons.mp hb with rfl | hb
        · exact absurd rfl ha
        · exact hb
      simp only [show (a.id == b.id) = false by simpa using ha]
      exact find_id_of_mem hn.2 hb'

/-- With distinct ids, `Func.block?` finds each block by its id. -/
theorem block?_of_mem {f : Func} (hn : (f.blocks.map (·.id)).Nodup) {b : Block}
    (hb : b ∈ f.blocks) : f.block? b.id = some b := find_id_of_mem hn hb

theorem mem_of_lookup {α : Type} : ∀ {l : List (Nat × α)} {k : Nat} {a : α},
    l.lookup k = some a → (k, a) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (k', a') :: l, k, a, h => by
    simp only [List.lookup] at h
    split at h
    · next he =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at he
      subst he
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem mem_defList {f : Func} {v : Nat} {d : Def} (h : (v, d) ∈ defList f) :
    (d = .param ∧ v ∈ f.params.map (·.1)) ∨
    (∃ b ∈ f.blocks, ∃ phi ∈ b.phis, d = .phi b.id ∧ v = phi.dst) ∨
    (∃ b ∈ f.blocks, ∃ k s, b.body[k]? = some s ∧ d = .stmt b.id k ∧ v ∈ s.dsts.map (·.1)) := by
  simp only [defList, List.mem_append, List.mem_map, List.mem_flatMap, Prod.mk.injEq] at h
  rcases h with ⟨p, hp, rfl, rfl⟩ | ⟨b, hb, ⟨phi, hphi, rfl, rfl⟩ | ⟨sk, hsk, dd, hdd, rfl, rfl⟩⟩
  · exact Or.inl ⟨rfl, List.mem_map_of_mem hp⟩
  · exact Or.inr (Or.inl ⟨b, hb, phi, hphi, rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨b, hb, sk.2, sk.1, List.mem_zipIdx_iff_getElem?.mp hsk, rfl,
      List.mem_map_of_mem hdd⟩)

theorem defsOf_mem {f : Func} {v : Nat} {d : Def} (h : (defsOf f).find? v = some d) :
    (v, d) ∈ defList f := by
  rw [defsOf, NatMap.find?_ofList] at h
  exact mem_of_lookup h

/-- A use `useOk` accepts is dominated by its definition. -/
theorem useOk_sound {f : Func} (hn : (f.blocks.map (·.id)).Nodup) {T : DomTree} {b k v : Nat}
    (h : useOk (defsOf f) T b k (.var v) = true) : DomAt f T b k v := by
  rcases hD : (defsOf f).find? v with _ | d <;> simp only [useOk, hD, Bool.false_eq_true] at h
  rcases mem_defList (defsOf_mem hD) with ⟨rfl, hp⟩ | ⟨bb, hbb, phi, hphi, rfl, rfl⟩ |
    ⟨bb, hbb, j, s, hs, rfl, hv⟩
  · exact Or.inl hp
  · have hblk := block?_of_mem hn hbb
    exact if hdb : bb.id = b then by
      subst hdb
      exact Or.inr (Or.inl ⟨bb, hblk, Or.inl (List.mem_map_of_mem hphi)⟩)
    else by
      simp only [beq_false_of_ne hdb, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr (Or.inr ⟨bb.id, hdb, DomTree.anc_sound h,
        ⟨bb, hblk, Or.inl (List.mem_map_of_mem hphi)⟩⟩)
  · have hblk := block?_of_mem hn hbb
    exact if hdb : bb.id = b then by
      subst hdb
      simp only [show (bb.id == bb.id) = true from Nat.beq_refl bb.id, ↓reduceIte, Nat.blt_eq] at h
      exact Or.inr (Or.inl ⟨bb, hblk, Or.inr ⟨j, h, s, hs, hv⟩⟩)
    else by
      simp only [beq_false_of_ne hdb, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr (Or.inr ⟨bb.id, hdb, DomTree.anc_sound h,
        ⟨bb, hblk, Or.inr ⟨s, List.mem_of_getElem? hs, hv⟩⟩⟩)

/-- A use `useOkE` accepts in a tree whose Euler trace checks is dominated by its definition. -/
theorem useOkE_sound_of_check {f : Func} (hn : (f.blocks.map (·.id)).Nodup) {T : DomTree}
    (he : T.eulerCheck = true) {b k v : Nat} (h : useOkE (defsOf f) T b k (.var v) = true) :
    DomAt f T b k v := by
  rcases hD : (defsOf f).find? v with _ | d <;> simp only [useOkE, hD, Bool.false_eq_true] at h
  rcases mem_defList (defsOf_mem hD) with ⟨rfl, hp⟩ | ⟨bb, hbb, phi, hphi, rfl, rfl⟩ |
    ⟨bb, hbb, j, s, hs, rfl, hv'⟩
  · exact Or.inl hp
  · have hblk := block?_of_mem hn hbb
    exact if hdb : bb.id = b then by
      subst hdb
      exact Or.inr (Or.inl ⟨bb, hblk, Or.inl (List.mem_map_of_mem hphi)⟩)
    else by
      simp only [beq_false_of_ne hdb, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr (Or.inr ⟨bb.id, hdb, DomTree.ancE_sound_of_check he h,
        ⟨bb, hblk, Or.inl (List.mem_map_of_mem hphi)⟩⟩)
  · have hblk := block?_of_mem hn hbb
    exact if hdb : bb.id = b then by
      subst hdb
      simp only [show (bb.id == bb.id) = true from Nat.beq_refl bb.id, ↓reduceIte, Nat.blt_eq] at h
      exact Or.inr (Or.inl ⟨bb, hblk, Or.inr ⟨j, h, s, hs, hv'⟩⟩)
    else by
      simp only [beq_false_of_ne hdb, Bool.false_eq_true, ↓reduceIte] at h
      exact Or.inr (Or.inr ⟨bb.id, hdb, DomTree.ancE_sound_of_check he h,
        ⟨bb, hblk, Or.inr ⟨s, List.mem_of_getElem? hs, hv'⟩⟩⟩)

/-- A use `useOkE` accepts in a valid dominator tree is dominated by its definition. -/
theorem useOkE_sound {f : Func} (hn : (f.blocks.map (·.id)).Nodup) {T : DomTree}
    (hv : T.valid f = true) {b k v : Nat} (h : useOkE (defsOf f) T b k (.var v) = true) :
    DomAt f T b k v :=
  useOkE_sound_of_check hn (DomTree.valid_eulerCheck hv) h

/-- A phi's use `phiUseOkE` accepts is a parameter or defined in an ancestor-or-self of `p`. -/
theorem phiUseOkE_sound_of_check {f : Func} (hn : (f.blocks.map (·.id)).Nodup) {T : DomTree}
    (he : T.eulerCheck = true) {p v : Nat} (h : phiUseOkE (defsOf f) T p (.var v) = true) :
    v ∈ f.params.map (·.1) ∨ ∃ d, T.Anc d p ∧ DefinedIn f d v := by
  rcases hD : (defsOf f).find? v with _ | d <;> simp only [phiUseOkE, hD, Bool.false_eq_true] at h
  rcases mem_defList (defsOf_mem hD) with ⟨rfl, hp⟩ | ⟨bb, hbb, phi, hphi, rfl, rfl⟩ |
    ⟨bb, hbb, j, s, hs, rfl, hv⟩
  · exact Or.inl hp
  · exact Or.inr ⟨bb.id, DomTree.ancE_sound_of_check he h,
      ⟨bb, block?_of_mem hn hbb, Or.inl (List.mem_map_of_mem hphi)⟩⟩
  · exact Or.inr ⟨bb.id, DomTree.ancE_sound_of_check he h,
      ⟨bb, block?_of_mem hn hbb, Or.inr ⟨s, List.mem_of_getElem? hs, hv⟩⟩⟩

/-- A phi's use `phiUseOk` accepts, from `p`, is a parameter or defined in an ancestor-or-self
    of `p`. -/
theorem phiUseOk_sound {f : Func} (hn : (f.blocks.map (·.id)).Nodup) {T : DomTree} {p v : Nat}
    (h : phiUseOk (defsOf f) T p (.var v) = true) :
    v ∈ f.params.map (·.1) ∨ ∃ d, T.Anc d p ∧ DefinedIn f d v := by
  rcases hD : (defsOf f).find? v with _ | d <;> simp only [phiUseOk, hD, Bool.false_eq_true] at h
  rcases mem_defList (defsOf_mem hD) with ⟨rfl, hp⟩ | ⟨bb, hbb, phi, hphi, rfl, rfl⟩ |
    ⟨bb, hbb, j, s, hs, rfl, hv⟩
  · exact Or.inl hp
  · exact Or.inr ⟨bb.id, DomTree.anc_sound h,
      ⟨bb, block?_of_mem hn hbb, Or.inl (List.mem_map_of_mem hphi)⟩⟩
  · exact Or.inr ⟨bb.id, DomTree.anc_sound h,
      ⟨bb, block?_of_mem hn hbb, Or.inr ⟨s, List.mem_of_getElem? hs, hv⟩⟩⟩

/-- `ssa` checks `T.eulerCheck`. -/
theorem ssa_euler {f : Func} {T : DomTree} (hs : ssa f T = true) : T.eulerCheck = true := by
  rw [ssa_eq_old] at hs
  simp only [Bool.and_eq_true] at hs
  exact hs.1.2

/-- What `ssa` checks of a reachable block of `f`. -/
theorem ssa_block {f : Func} {T : DomTree} (hs : ssa f T = true) {b : Block} (hb : b ∈ f.blocks)
    (hr : (T.reach.find? b.id).isSome = true) :
    (∀ phi ∈ b.phis, ∀ op ∈ phi.incoming, (T.reach.find? op.2).isSome = true →
      phiUseOkE (defsOf f) T op.2 op.1 = true) ∧
    (∀ k s, b.body[k]? = some s → ∀ o ∈ s.inst.args, useOkE (defsOf f) T b.id k o = true) ∧
    ∀ o ∈ b.term.args, useOkE (defsOf f) T b.id b.body.length o = true := by
  rw [ssa_eq_old] at hs
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hs
  rcases hs.2 b hb with h | ⟨⟨hph, hbody⟩, hterm⟩
  · simp only [Option.isNone_iff_eq_none] at h; rw [h] at hr; cases hr
  refine ⟨fun phi hphi op hop hr' => ?_, fun k s hks o ho => ?_, hterm⟩
  · rcases hph phi hphi op hop with h | h
    · simp only [Option.isNone_iff_eq_none] at h; rw [h] at hr'; cases hr'
    · exact h
  · exact hbody (s, k) (List.mem_zipIdx_iff_getElem?.mpr hks) o ho

/-- A phi's first operand from block `p`, the one `enter` takes. -/
def inc (φ : Phi) (p : Nat) : Option Operand := (φ.incoming.find? (·.2 == p)).map (·.1)

/-- An optional target of the output against the input's, related by `P`. -/
def optRel (P : Nat → Nat → Bool) : Option Nat → Option Nat → Bool
  | some t', some t => P t' t
  | none, none => true
  | _, _ => false

/-- The output's terminator against the input's, slot by slot: the same kind and operands, each
    output target related by `P` to the input's in the same slot; a `br`, or a `br_table` with a
    default, may become a `jump` to a target every slot relates to. -/
def termRel (P : Nat → Nat → Bool) : Term → Term → Bool
  | .jump d', .jump d => P d' d
  | .jump d', .br _ nz z => P d' nz && P d' z
  | .jump d', .brTable _ d cs => d.any (P d') && cs.all (P d' ·.2)
  | .br c' nz' z', .br c nz z => decide (c' = c) && P nz' nz && P z' z
  | .brTable s' d' cs', .brTable s d cs =>
    decide (s' = s) && optRel P d' d && cs'.length == cs.length &&
      (cs'.zip cs).all fun (c', c) => decide (c'.1 = c.1) && P c'.2 c.2
  | .ret vs', .ret vs => decide (vs' = vs)
  | .evmReturn a' l', .evmReturn a l => decide (a' = a ∧ l' = l)
  | .evmRevert a' l', .evmRevert a l => decide (a' = a ∧ l' = l)
  | .evmSelfDestruct a', .evmSelfDestruct a => decide (a' = a)
  | .evmStop, .evmStop | .evmInvalid, .evmInvalid | .unreachable, .unreachable => true
  | _, _ => false

end Fe.Sonatina.Steps
