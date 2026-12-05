import Fe.Sonatina.Stage3.Steps.Licm
import Fe.Sonatina.Stage3.Steps.AliasGenV
import Fe.Sonatina.Cfg.PtrAgree

/-!
# `gvn_rewrite`: the state-free classes (`s3/gvn`, stage G1) and the pure instructions (stage G2)

Sonatina's `gvn_rewrite` replaces each value `v` of an equivalence class by the class's representative `r` (a value in scope where `v` is
defined) and removes the definition of `v`.  Most of the 3,157 statements it removes in the corpus are `gep`s of a variable base with
immediate indices, and a few are `sym_addr`s: their value is a function of the environment alone (`LicmHoist.hoistVal`), so replacing
`v` by `r` needs no fact about the state.  A pure instruction of one value merged into an identical one is stage G2 (below).
`Gvn.checkFunc structs globals syms f f'` checks a pair `f`, `f'` of a function before and after the step when it removes only
statements of those classes and changes nothing else: the same blocks, phis and terminators, the operands that read a removed value read
its representative.  Everything is inferred from the pair; the compiler's record of the classes (`facts.gvn`) is not read.  Every other
step (a value replaced by an immediate or by another instruction's value, a phi inserted or removed, a terminator or a phi operand changed
other than by the aliases, a block removed) is refused, and `whyFunc` names the cause.  (`gvn_prune` runs before `gvn_rewrite` in the
pass; the branches it decides are not this step's.)

**The inference** (`aliasesOf`).  A value is *lost* when `f` defines it by a statement and `f'` defines it nowhere.  The entries `v ↦ o`:
1. `useEntries`: the blocks of `f` and `f'` are walked in parallel (the same ids in the same order), the phis by destination, the
   statements by destination (a statement of `f` that `f'` lacks is skipped, one without a result is aligned by order), the terminators
   by block.  At an aligned pair of operand lists, where `f` reads a lost `v` and `f'` reads `o`, the entry is `v ↦ o`.
2. `propagate`: a lost `w` that has an entry `w ↦ r` and whose statement reads a lost `x` is the same instruction as the statement of
   `r`, so `x` gets the operand of that statement in the same place (a chain: `v₂ = gep v₁ …` merged into `r₂ = gep r₁ …`, where `v₁` is
   itself merged and has no use left in `f'`).  The statements are visited from the last to the first, so a chain of any length is followed.
The first entry of a value is the one `aliasOp` reads (`firstEntries`).  Nothing depends on this inference being right: every entry is
checked, and a wrong one makes the pair refused.

**Stage G2: the pure instructions.**  An arithmetic, comparison, `is_zero`, cast or other pure statement of one value (`pureOne`: the
instructions of `HInst.Pure` that give one value and do not read the execution environment) is merged into a representative `r` of the
same instruction, read through the aliases.  Its value is a function of its operands' values and of the WORDS of those that are
pointers (`H.binVal`, `H.castVal`), so the fact needs the state: the word of a pointer into a block of the state does not change along a
run (`State.Ext`), and every pointer of an environment of a run is into such a block (`EnvValid`, `Cfg/PtrValid.lean`).  `pureSpec` is the
`DefFacts.DefSpec` of these statements: its value at a state is `stepInst`'s (`pureVal`), stable at a later state where the environment
is valid (`stab`, from `H.stepInst_pure_agree`).  The client (`client`) is a `ClientV` at `SimInv.eqSubV`, which hands it `EnvValid` and
`State.Ext` at every statement; it carries both definition facts, G1's (`hoistSpec`, at every state) and G2's (`pureSpec`, at the run's
state).

**The check.**  `lostOk` (the scope: no phi is lost, every lost statement has one result and is of the classes of `LicmHoist.classOk` or
`pureOne`), `aliasesOkSt f L` (hop A: `f` is in strict SSA form, and each entry `v ↦ var r` is well formed for the classes of G1
(`LicmHoist.entryOk`) or for `pureOne` (`LicmHoist.entryOkBy pureOne`): the statements `s_v`, `s_r` that define `v` and `r` are of the
class, at one type, `s_r` is `s_v` with its operands read through `L`, and `r` is in scope at `s_v`), and
`AdceH.checkFuncS structs globals syms (mapFunc L f) f'` (hop B: `f'` is `mapFunc L f` with its dead statements removed; the removed
`sym_addr`s are of the symbols `syms` the section declares).  Hop B is the whole of the "output is the input with the aliases
substituted and the lost statements removed" check, including the terminators and the operands of the phis: an extra change, an operand
replaced by another value, or two replacements of one value make `f'` differ from `mapFunc L f` and the pair is refused; so no
`dropDefs` is built.  A lost statement no entry names is removed by hop B only if it is dead there, which `AdceH` checks.

**The proof** (`checkFunc_sound`): `f' ⊑ mapFunc L f` (`AdceH.checkFuncS_sound`, lifted to `Rel.eqSubV` by `FuncSim.ofEqSub`) and
`mapFunc L f ⊑ f` at `Rel.eqSubV` (`aliasSimV`, `AliasGen.aliasSimV_gen` with `client`), composed by `FuncSimV.trans`; the section by
`secRefinesIfH_of_funcSimV` with no condition (`H.SecRefines.ofIfTrue`).  No hypothesis on the calldata or the code: the step is
unconditional (`checkUpdate_sound`).
-/

namespace Fe.Sonatina.Stage3.Place.Gvn

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (NatMap)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.LicmHoist (classOk locate entryOk entryOkBy EntryWf EntryWfBy hoistSpec)
open Fe.Sonatina.Stage3.Place.SccpAlias (orderOf declsNodup_of_hPre)
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.AliasGen (AliasPoint same_stmt mem_of_idx completes_of_idx)

/-! ## The inference -/

/-- The values `f` declares: its parameters, and the results of its phis and statements. -/
def defMap (f : HFunc) : NatMap Unit := .ofList ((Cfg.declsOf f).map fun d => (d.1, ()))

/-- The values the statements of `f` define that `f'` does not define at all. -/
def lostOf (f f' : HFunc) : NatMap Unit :=
  let D := defMap f'
  .ofList (f.blocks.flatMap fun b => b.body.flatMap fun s =>
    s.dsts.filterMap fun d => if (D.find? d.1).isNone then some (d.1, ()) else none)

/-- The entries of one aligned pair of operand lists: `v ↦ o'` where the first reads a lost `v` and the second reads another operand
    `o'`. -/
def pairEntries (lost : NatMap Unit) (ops ops' : List Operand) : List (Nat × Operand) :=
  (ops.zip ops').filterMap fun p => match p.1 with
    | .var v => if (lost.find? v).isSome && p.1 != p.2 then some (v, p.2) else none
    | .imm .. => none

/-- The statements of `f` and `f'` that align, in order: a statement of `f` that is not the next of `f'` (same results, none for the
    statements without) is one `f'` lacks. -/
def stmtPairs : List HStmt → List HStmt → List (HStmt × HStmt)
  | s :: ss, s' :: ss' =>
    if s.dsts.map (·.1) = s'.dsts.map (·.1) then (s, s') :: stmtPairs ss ss' else stmtPairs ss (s' :: ss')
  | _, _ => []

/-- The entries from the operands that `f'` replaced: the phis by destination, the statements by `stmtPairs`, the terminators. -/
def useEntries (f f' : HFunc) : List (Nat × Operand) :=
  let lost := lostOf f f'
  (f.blocks.zip f'.blocks).flatMap fun p =>
    p.1.phis.flatMap (fun φ => match p.2.phis.find? (·.dst == φ.dst) with
      | some φ' => pairEntries lost (φ.incoming.map (·.1)) (φ'.incoming.map (·.1))
      | none => []) ++
    (stmtPairs p.1.body p.2.body).flatMap (fun q => pairEntries lost q.1.inst.ops q.2.inst.ops) ++
    pairEntries lost p.1.term.ops p.2.term.ops

/-- The entries for the lost operands of the lost statements: a statement `s_w` of `f` that has an entry `w ↦ r` is the instruction of
    the statement `s_r` that defines `r`, so each lost operand of `s_w` is read in `s_r` as the operand there.  The statements are
    visited from the last to the first, the blocks from the last of the reverse postorder, so an entry added for an operand is used for
    the statement that defines it. -/
def propagate (f : HFunc) (lost : NatMap Unit) (L : List (Nat × Operand)) : List (Nat × Operand) :=
  let S := Licm.stmtsOf f
  (orderOf f).reverse.foldl (fun L b => b.body.reverse.foldl (fun L sw => match sw.dsts with
    | [(w, _)] => match L.lookup w with
      | some (.var r) => match S.find? r with
        | some (_, sv) => L ++ pairEntries lost sw.inst.ops sv.inst.ops
        | none => L
      | _ => L
    | _ => L) L) L

/-- The first entry of each value. -/
def firstEntries (L : List (Nat × Operand)) : List (Nat × Operand) :=
  (L.foldl (fun (acc : NatMap Unit × List (Nat × Operand)) p =>
    if (acc.1.find? p.1).isSome then acc else (acc.1.insert p.1 (), p :: acc.2)) (.empty, [])).2.reverse

/-- The aliases of a pair: each lost value of `f` that `f'` reads in its place (or that a lost statement reads), with the operand. -/
def aliasesOf (f f' : HFunc) : List (Nat × Operand) :=
  firstEntries (propagate f (lostOf f f') (useEntries f f'))

/-! ## The check -/

/-! ## The pure instructions (G2) -/

/-- The instructions of `HInst.Pure` that give one value and do not read the execution environment (not `clz`/`ctz`, which read
    the fork, nor `ovf` and the overflowing divisions, which give two values). -/
def pureOne : HInst → Bool
  | .base (.bin ..) | .base (.cmp ..) | .base (.isZero _) | .base (.not _) | .base (.neg _) | .base (.sat ..)
  | .base (.cast ..) | .base (.select ..) | .base (.blackBox _) | .truncNuw .. | .bswap _ => true
  | _ => false

theorem pureOne_pure {i : HInst} (h : pureOne i = true) : i.Pure := by
  cases i with
  | base i => cases i <;> simp [pureOne] at h <;> exact trivial
  | truncNuw _ _ | bswap _ => exact trivial
  | _ => simp [pureOne] at h

/-- `stepInst` of a `pureOne` instruction does not read the execution environment. -/
theorem stepInst_pureOne_env {c : H.Ctx} {I I' : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst}
    (h : pureOne i = true) : H.stepInst c I e st i = H.stepInst c I' e st i := by
  cases i with
  | base i => cases i <;> simp [pureOne] at h <;> rfl
  | truncNuw _ _ | bswap _ => rfl
  | _ => simp [pureOne] at h

/-- A `pureOne` instruction that goes on gives one value and keeps the state. -/
theorem stepInst_pureOne_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {i : HInst} {vals : List H.Val}
    (h : pureOne i = true) (hi : H.stepInst c I e st i = .ok vals st') : ∃ w, vals = [w] ∧ st' = st := by
  cases i with
  | base i =>
    cases i <;> simp [pureOne] at h <;> simp only [H.stepInst] at hi <;> (repeat' split at hi) <;>
      first | (cases hi; exact ⟨_, rfl, rfl⟩) | cases hi
  | truncNuw _ _ | bswap _ =>
    simp only [H.stepInst] at hi
    (repeat' split at hi) <;> first | (cases hi; exact ⟨_, rfl, rfl⟩) | cases hi
  | _ => simp [pureOne] at h

/-- The value a `pureOne` instruction gives at an environment and a state (`stepInst`'s, whatever the execution environment:
    `stepInst_pureOne_env`). -/
def pureVal (c : H.Ctx) (e : HEnv) (st : H.State) (i : HInst) : Option H.Val :=
  match H.stepInst c default e st i with
  | .ok [w] _ => some w
  | _ => none

/-- The statements of `pureSpec`: one result, a `pureOne` instruction. -/
def pureSupp (s : HStmt) : Bool :=
  match s.dsts with
  | [_] => pureOne s.inst
  | _ => false

theorem pureSupp_spec {s : HStmt} (h : pureSupp s = true) : (∃ t ty, s.dsts = [(t, ty)]) ∧ pureOne s.inst = true := by
  unfold pureSupp at h
  split at h
  · next d hd =>
    obtain ⟨t, ty⟩ := d
    exact ⟨⟨t, ty, hd⟩, h⟩
  · cases h

/-- The definitions of the `pureOne` statements: the value at a state is `stepInst`'s, and it is the same at a later state of a run
    where the environment is valid (`H.stepInst_pure_agree`: the word of a pointer into an existing block does not change). -/
def pureSpec (c : H.Ctx) : DefSpec c where
  supp := pureSupp
  val s e st := pureVal c e st s.inst
  Q _ := True
  single h := (pureSupp_spec h).1
  run {I e st st' s vals} h _ hs := by
    have hp := (pureSupp_spec h).2
    cases hs with
    | ok hi =>
      obtain ⟨w, hw, -⟩ := stepInst_pureOne_ok hp hi
      subst hw
      refine ⟨w, ?_, rfl⟩
      show pureVal c e st s.inst = some w
      unfold pureVal
      rw [stepInst_pureOne_env (I' := I) hp, hi]
    | alloca hs' => rw [hs'] at hp; simp [pureOne] at hp
    | objAlloc hs' => rw [hs'] at hp; simp [pureOne] at hp
    | malloc hs' => rw [hs'] at hp; simp [pureOne] at hp
  agree {s e e' st} _ hn := by
    have h := Cfg.stepInst_mapOps c default st (fun o => o) (e₁ := e') (e₂ := e) s.inst fun o ho => by
      cases o with
      | imm _ _ => rfl
      | var x => exact hn (.var x) ho x (by simp [Operand.ids])
    rw [Cfg.hinst_mapOps_id] at h
    show pureVal c e' st s.inst = pureVal c e st s.inst
    unfold pureVal
    rw [h]
  stab {s e st st₁} h hV hext := by
    show pureVal c e st₁ s.inst = pureVal c e st s.inst
    unfold pureVal
    rw [H.stepInst_pure_agree hext (pureOne_pure (pureSupp_spec h).2) (fun _ _ _ hv => evalOp_valid hV hv)
      (fun _ _ => rfl)]
    rcases H.stepInst c default e st s.inst with ⟨_ | ⟨_, _ | ⟨_, _⟩⟩, _⟩ | _ | _ | _ <;> rfl

theorem pureSpec_not_call {c : H.Ctx} {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    (h : (pureSpec c).supp s = true) : False := by
  have := (pureSupp_spec h).2
  rw [hsi] at this
  simp [pureOne] at this

/-! ## The entries -/

/-- The aliases `L` of `f`: `f` is in strict SSA form and each entry is `v ↦ var r`, well formed for the classes of G1
    (`LicmHoist.entryOk`) or for the `pureOne` instructions (`LicmHoist.entryOkBy pureOne`). -/
def aliasesOkSt (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  hPre f && L.all fun p => match p.2 with
    | .var r => entryOk f L p.1 r || entryOkBy pureOne f L p.1 r
    | .imm .. => false

/-- What `aliasesOkSt` says of each entry. -/
def GvnWf (f : HFunc) (L : List (Nat × Operand)) : Prop :=
  ∀ w o, L.lookup w = some o → ∃ r, o = .var r ∧ (EntryWf f L w r ∨ EntryWfBy pureOne f L w r)

theorem gvnWf_of_aliasesOkSt {f : HFunc} {L : List (Nat × Operand)} (h : aliasesOkSt f L = true) :
    hPre f = true ∧ GvnWf f L := by
  simp only [aliasesOkSt, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨h.1, fun w o hl => ?_⟩
  have hw := h.2 (w, o) (Steps.mem_of_lookup hl)
  cases o with
  | imm bits n => cases hw
  | var r =>
    rcases Bool.or_eq_true_iff.mp hw with h1 | h2
    · exact ⟨r, rfl, .inl (LicmHoist.entryWf_of_entryOk h.1 h1)⟩
    · exact ⟨r, rfl, .inr (LicmHoist.entryWfBy_of_entryOkBy h.1 h2)⟩

theorem GvnWf.locatedDef {f : HFunc} {L : List (Nat × Operand)} (hW : GvnWf f L) : AliasGen.LocatedDef f L :=
  fun w o hl => by
    obtain ⟨r, rfl, hE | hE⟩ := hW w o hl
    · exact LicmHoist.EntryWfBy.defLocated hE
    · exact LicmHoist.EntryWfBy.defLocated hE

/-! ## The aliases, a client of `AliasGen` at `Rel.eqSubV` -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}

/-- A statement that gives values and defines `w`, of an entry `w ↦ var r` well formed for `pureOne`, gives `r`'s value: `r` is in
    scope there and holds `pureVal` of its statement at the run's state (`DefPoint` of `pureSpec`), which is that of `w`'s statement
    with its operands read through the aliases, which read as the operands do (`AliasGen.stmt_agree`). -/
theorem hid_same (hP : hPre f = true) (hC : AliasGen.Covered f L) {w r : Nat} (hE : EntryWfBy pureOne f L w r) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} (hα : AliasPoint f L b k e)
    (hd : DefPoint (pureSpec c) f b k e st) (hst : HStep c I e st s (.ok vals st')) {j : Nat}
    (hj : (s.dsts[j]?).map (·.1) = some w) : ∃ x, vals[j]? = some x ∧ H.evalOp e (.var r) = some x := by
  obtain ⟨bw, kw, blkw, sw, bv, kv, blkv, sv, ty, hbw, hsw, hdw, hcw, hdom, hbv, hsv, hdv, hiv, hcv⟩ := hE
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbw hsw (by simp [hdw]) hb hs (mem_of_idx hj)
  obtain rfl : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => simp [hdw] at hj
  have hsuppv : (pureSpec c).supp sv = true := by simp [pureSpec, pureSupp, hdv, hcv]
  have hsuppw : (pureSpec c).supp s = true := by simp [pureSpec, pureSupp, hdw, hcw]
  obtain ⟨-, wv, hev, hval⟩ := hd bv kv blkv sv hbv hsv hsuppv r (by simp [hdv]) hdom
  obtain ⟨w', hw', hvals⟩ := (pureSpec c).run hsuppw trivial hst
  have hag := AliasGen.stmt_agree hP hC hb hr hs hα
  have hv : pureVal c e st sv.inst = pureVal c e st s.inst := by
    rw [hiv]
    unfold pureVal
    rw [Cfg.stepInst_mapOps c default st (aliasOp L) s.inst hag]
  have hval' : pureVal c e st sv.inst = some wv := hval
  have hw'' : pureVal c e st s.inst = some w' := hw'
  rw [hv, hw''] at hval'
  have hwe : w' = wv := Option.some.inj hval'
  exact ⟨wv, by simp [hvals, hwe], hev⟩

/-- A call defines no aliased id. -/
theorem hid_call (hP : hPre f = true) (hW : GvnWf f L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {v : Nat} {o : Operand} (hl : L.lookup v = some o)
    (hvm : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨r, rfl, hE | hE⟩ := hW v o hl <;>
  · obtain ⟨bw, kw, blkw, sw, -, -, -, -, _, hbw, hsw, hdw, hcw, -⟩ := hE
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbw hsw (by simp [hdw]) hb hs hvm
    rw [hsi] at hcw
    simp [classOk, pureOne] at hcw

/-- The definitions of G1's statements (at every state: `hoistVal` reads none), the declared types, and the definitions of the
    `pureOne` statements at the run's state, along a run: the client of the aliases at `SimInv.eqSubV`.  Through a statement or a
    call, the pure facts move to the new state first (`DefFacts.defPoint_stab`, with `EnvValid` of the environment before it), then
    past the statement. -/
def client (hP : hPre f = true) (hW : GvnWf f L) : AliasGen.ClientV f L c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := (∀ st, DefPoint (hoistSpec c f) f b k e st) ∧ EnvFits c.structs f e ∧ DefPoint (pureSpec c) f b k e st
  stepOk hb hr hs _ hV hd hst hbv _ hadv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
        let ⟨w, hw, hv⟩ := (hoistSpec c f).run hsupp hd.2.1 hst; ⟨w, hw, hv⟩,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2 hV.1 hadv) hbv fun hsupp => by
        obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
        exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩⟩
  stepCall hb hr hs _ hV hd hsi hbv _ hadv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
        (LicmHoist.hoistSpec_not_call hsi hsupp).elim,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.1 hbv,
      DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hd.2.2 hV.1 hadv) hbv fun hsupp =>
        (pureSpec_not_call hsi hsupp).elim⟩
  hidStep hb hr hs hα _ hd hst hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun w o hl _ hj => by
      obtain ⟨r, rfl, hE | hE⟩ := hW w o hl
      · exact LicmHoist.hid_entry hP (hW.locatedDef.covered hP) hE hb hr hs hα (hd.1 _) hd.2.1 hst hj
      · exact hid_same hP (hW.locatedDef.covered hP) hE hb hr hs hα hd.2.2 hst hj
  hidCall hb hr hs _ _ _ hsi hbv := completes_of_idx hP hW.locatedDef.mix hb hr hs hbv
    fun _ _ hl _ hj => (hid_call hP hW hb hs hsi hl (mem_of_idx hj)).elim
  Pb e st prev _ := (∀ st, DefBlk (hoistSpec c f) f e st prev) ∧ EnvFits c.structs f e ∧ DefBlk (pureSpec c) f e st prev
  zero hb hi _ _ hpb he :=
    ⟨fun _ => DefFacts.defPoint_zero hP hb hi (hpb.1 _) he,
      EnvFits.enter (declsNodup_of_hPre hP) (List.mem_of_find?_eq_some hb) hpb.2.1 (by rw [← enter_eq c I]; exact he),
      DefFacts.defPoint_zero hP hb hi hpb.2.2 he⟩
  edge hb _ _ _ hd _ := ⟨fun _ => DefFacts.defPoint_edge hb (hd.1 _), hd.2.1, DefFacts.defPoint_edge hb hd.2.2⟩
  init _ hbv _ := ⟨(fun _ _ hp => by cases hp), EnvFits.entry (I := I) (declsNodup_of_hPre hP) hbv, (fun _ hp => by cases hp)⟩

/-- Hop A: the uses of each aliased value replaced by its alias, at `Rel.eqSubV`. -/
theorem aliasSimV (hP : hPre f = true) (hW : GvnWf f L) (c : H.Ctx) (I : ExecutionEnv) : FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (client hP hW)

end sim

/-! ## The check -/

/-- The scope of the check: no phi of `f` is lost, and each statement of `f` that `f'` lacks has one result and is of the classes
    `LicmHoist.classOk` names (a `gep` of a variable base with immediate indices, a `sym_addr`, an `is_zero` of a variable declared
    narrower than 256 bits) or a `pureOne` instruction.  Nothing else is removed here. -/
def lostOk (f f' : HFunc) : Bool :=
  let D := defMap f'
  let decls := Cfg.declsOf f
  f.blocks.all fun b => b.phis.all (fun φ => (D.find? φ.dst).isSome) &&
    b.body.all fun s => s.dsts.all (fun d => (D.find? d.1).isSome) ||
      match s.dsts with
      | [_] => classOk decls s.inst || pureOne s.inst
      | _ => false

/-- The check of a pair: the lost statements are of the classes, the entries `aliasesOf` infers are well formed in `f` (hop A, with `f`
    in strict SSA form), and `f'` is `f` with the entries substituted and its dead statements removed (hop B, with the symbols `syms`
    the section declares). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (f f' : HFunc) : Bool :=
  let L := aliasesOf f f'
  lostOk f f' && aliasesOkSt f L && AdceH.checkFuncS structs globals syms (mapFunc L f) f'

/-- A pair `checkFunc` accepts is a refinement at `Rel.eqSubV`: the output refines the input, in every context that has the section's
    structs and globals and declares the symbols, for the calls that keep pointers valid. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {syms : List String} {f f' : HFunc}
    (h : checkFunc structs globals syms f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) (hsyms : AdceH.SymsDeclared c syms) : FuncSimV c I f' f := by
  unfold checkFunc at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hP, hW⟩ := gvnWf_of_aliasesOkSt h.1.2
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncS_sound h.2 c I hc hg hsyms)) (aliasSimV hP hW c I)

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts, with the symbols the
    section declares (`HSection.declared`). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals S'.declared f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' := by
  refine H.SecRefines.ofIfTrue (secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g f' hg => ?_)
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I _ => FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I _ => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl (AdceH.declared_symbols S')

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them.  Unconditional: no fact about the calldata or the code. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused

For the tests and the corpus counts; nothing is proved about it (the tests check that it agrees with the check). -/

/-- The kind of an instruction, for a reason. -/
def instKind : HInst → String
  | .gep _ (.var _) idxs => if idxs.all LicmHoist.isImm then "a gep" else "a gep with a variable index"
  | .gep .. => "a gep of an immediate"
  | .base (.symAddr _) => "a sym_addr"
  | .base (.isZero _) => "an is_zero"
  | .base (.bin ..) => "an arithmetic instruction"
  | .base (.cmp ..) => "a comparison"
  | .base (.cast ..) => "a cast"
  | .base (.mload ..) => "an mload"
  | .base (.call ..) => "a call"
  | .base (.select ..) => "a select"
  | .base (.not _) | .base (.neg _) => "a not or neg"
  | .base (.evm ..) => "an evm instruction"
  | _ => "another instruction"


/-- Why the entry `w ↦ o` of `L` is not well formed in `f` (`aliasesOkSt`), as a short reason. -/
def whyEntry (f : HFunc) (L : List (Nat × Operand)) (p : Nat × Operand) : Option String :=
  let D := Cfg.declsOf f
  match p.2 with
  | .imm .. => some s!"v{p.1} is replaced by an immediate"
  | .var v =>
    match locate f p.1 with
    | none => some s!"v{p.1}, replaced by v{v}, is defined by no statement"
    | some (b, k, sw) =>
      match sw.dsts with
      | [(_, ty)] =>
        if !(classOk D sw.inst || pureOne sw.inst) then
          some s!"v{p.1}, replaced by v{v}, is {instKind sw.inst}, not a gep of a variable base with immediate indices, a sym_addr, an is_zero of a variable declared narrower than 256 bits, or a pure instruction of one value"
        else if !f.blocks.any (fun b' => b'.body.any fun sv =>
            decide (sv.dsts = [(v, ty)]) && decide (sv.inst = sw.inst.mapOps (aliasOp L)) &&
              (classOk D sw.inst && classOk D sv.inst || pureOne sw.inst && pureOne sv.inst)) then
          some s!"v{v} is not the same instruction as v{p.1} (another operand, index, symbol or type), so it cannot replace it"
        else if !Steps.useOk (Steps.defsOf f.skel) f.dom b k (.var v) then
          some s!"v{v} is not in scope where v{p.1} is defined (it does not dominate it, or comes after it)"
        else none
      | _ => some s!"v{p.1}, replaced by v{v}, has not exactly one result"

/-- Why `checkFunc structs globals syms f f'` refuses the pair, as a short reason. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (f f' : HFunc) : Option String :=
  let L := aliasesOf f f'
  let D := defMap f'
  let D₀ := defMap f
  if !hPre f then some "the input is not in strict SSA form"
  else if f'.blocks.map (·.id) != f.blocks.map (·.id) then some "the blocks differ (a block is added, removed or reordered)"
  else if f.blocks.any (fun b => b.phis.any fun φ => (D.find? φ.dst).isNone) then some "a phi is removed"
  else if f'.blocks.any (fun b => b.phis.any fun φ => (D₀.find? φ.dst).isNone) then some "a phi is inserted"
  else if f'.blocks.any (fun b => b.body.any fun s => s.dsts.any fun d => (D₀.find? d.1).isNone) then
    some "a statement is inserted (it defines a value the input lacks)"
  else
    (f.blocks.findSome? fun b => b.body.findSome? fun s =>
      if s.dsts.all (fun d => (D.find? d.1).isSome) then none else
      match s.dsts with
      | [(w, _)] => if classOk (Cfg.declsOf f) s.inst || pureOne s.inst then none else
        some s!"v{w} is removed and is {instKind s.inst}, not a gep of a variable base with immediate indices, a sym_addr, an is_zero of a variable declared narrower than 256 bits, or a pure instruction of one value"
      | _ => some "a removed statement has not exactly one result") <|>
    L.findSome? (whyEntry f L) <|>
    (AdceH.whyFuncS structs globals syms (mapFunc L f) f').map fun r =>
      s!"the output is not the input with the aliases substituted and the lost statements removed (AdceH): {r}"

/-- Why `secCheckUpdate S' pre` fails: the first function of `pre` that `S'` lacks, or whose pair `whyFunc` refuses, as the function's
    name and the reason. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else (whyFunc S'.module.structs S'.module.globals S'.declared f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map fun d => ("init", d)) <|> ((whySec h'.runtime runtime).map fun d => ("runtime", d))

end Fe.Sonatina.Stage3.Place.Gvn
