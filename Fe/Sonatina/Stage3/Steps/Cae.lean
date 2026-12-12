import Fe.Sonatina.Cfg.AddArith
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Stage3.Steps.CaeZext
import Fe.Sonatina.Stage3.Steps.KbAlias
import Fe.Sonatina.Stage3.Steps.MapFuncPre

/-!
# The checker of `checked_arith_elim` (`s4/passes`, DESIGN-DATA §3)

The module pass `checked_arith_elim` replaces each checked operation `(v, o) = op a b` whose overflow flag its range analysis
excludes by the plain operation: the flag `o` becomes `0.i1`, the value `v`, if it has users, the result `v'` of a plain statement
`v' = plainOf op a b` the pass inserts before it, and the checked statement goes.  The compiler's record of the step lists each
changed function as it stood before; nothing else is read (the step's facts are empty, DESIGN-DATA D1).

`checkFunc structs globals f f'` accepts the pair when `f'` is `f` with, in four hops (each output refines its input, `FuncSimV`):

1. the twins added (`f₁ = (plan f f').mid`): each eliminated statement whose value is used is preceded by its twin, a fresh
   `bin` statement (`AddFresh.addOkWithB AddFresh.arithInst`);
2. the values renamed (`f₂ = mapFunc Lv f₁`, `Lv = [v ↦ v']`): an alias hop of `AliasGen` whose client carries the definitions of
   the pure statements (`DefPoint pureSpec`): the twin, in scope at the checked statement, holds the value of its plain operation,
   which is the checked statement's first result (`stepInst_checked`; `TwinAt`, `twinsB`);
3. the flags made `0.i1` (`mapFunc Lo f₂`, `Lo = [o ↦ 0.i1]`): an alias hop whose client carries the integer claims of the range
   library by a transfer `T` (`TySound`; the checker's is `zextT`, with the `zext` rule of `CaeZext.lean`), the claims about the
   words, the claims about the words with the `zext` rule (`wordZT`), the guards of the dominating blocks (`GuardPoint`), the fit of the environment
   (`BoundFit`), the definitions and the declared types (`EnvFits`); the flag of each eliminated statement is false
   (`flagFalse_sound`; `FlagAt`, `flagsB`).  The claims are derived on `f₂`, where each use of an eliminated value is its twin, so a
   claim flows through the plain operations as it does in the output;
4. the checked statements removed (`AdceH.checkFunc`, at `Rel.eqSub`; an `ovf` and an overflowing division are removable).

The functions between the hops are built from the pair (`plan`, untrusted).  The soundness is under `CalldataFits` (a rule of the
integer claims), so a step is checked as `range_branch_simplify`'s is (`checkUpdate_soundIf`, `Group.SubCheck.ofUpdateIf`).
-/

namespace Fe.Sonatina.Stage3.Place.Cae

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt)
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedDef AliasPoint same_stmt mem_of_idx completes_of_idx stmt_dsts_nodup)
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem stmtAt_of_hblock uniqueDefs_of)
open Fe.Sonatina.Stage3.Place.DefFacts (DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.Gvn (pureSpec pureSupp pureOne pureVal pureSpec_not_call)
open Fe.Sonatina.Stage3.Place.KbAlias (RBlkT RBlkG holds_enterT)
open Fe.Sonatina.Stage3.Place.RangeClientV (RBlkW holds_enter_w wentry_holds)
open Fe.Sonatina.Stage3.Place.SccpAlias (declsNodup_of_hPre)

/-! ## The plan (untrusted) -/

/-- The output's statement `t` is the plain operation `p` (the same binary operation; its operands are renamed in the output). -/
def twinOp (t p : HInst) : Bool :=
  match t, p with
  | .base (.bin op _ _), .base (.bin op' _ _) => op == op'
  | _, _ => false

/-- One block: the input's statements `ss` against the output's `ts`.  A checked statement whose flag the output does not name is
    eliminated: if the output has the plain operation in its place, a twin with the output's result and the input's operands is put
    before it, and its value is renamed to the twin's.  The statements, the renamings of values, and the flags. -/
def planBody (ids ids' : Steps.NatMap Unit) : List HStmt → List HStmt → List HStmt × List (Nat × Operand) × List Nat
  | [], _ => ([], [], [])
  | s :: ss, ts =>
    match s.dsts, plainOf s.inst with
    | [(v, _), (o, _)], some p =>
      if (ids'.find? o).isSome then
        let r := planBody ids ids' ss ts.tail
        (s :: r.1, r.2)
      else
        match ts with
        | t :: ts' =>
          match t.dsts with
          | [(v', τ)] =>
            if twinOp t.inst p && (ids.find? v').isNone then
              let r := planBody ids ids' ss ts'
              (⟨[(v', τ)], p⟩ :: s :: r.1, (v, .var v') :: r.2.1, o :: r.2.2)
            else
              let r := planBody ids ids' ss ts
              (s :: r.1, r.2.1, o :: r.2.2)
          | _ =>
            let r := planBody ids ids' ss ts
            (s :: r.1, r.2.1, o :: r.2.2)
        | [] =>
          let r := planBody ids ids' ss ts
          (s :: r.1, r.2.1, o :: r.2.2)
    | _, _ =>
      let r := planBody ids ids' ss ts.tail
      (s :: r.1, r.2)

/-- The functions between the hops: the input with the twins (`mid`), the values renamed to their twins (`vals`), the flags made
    `0.i1` (`flags`). -/
structure Plan where
  mid : HFunc
  vals : List (Nat × Operand)
  flags : List (Nat × Operand)

/-- The plan of a pair, block by block (blocks in the same order). -/
def plan (f f' : HFunc) : Plan :=
  let ids : Steps.NatMap Unit := .ofList (f.ids.map (·, ()))
  let ids' : Steps.NatMap Unit := .ofList (f'.ids.map (·, ()))
  let rs := (f.blocks.zip f'.blocks).map fun q => (q.1, planBody ids ids' q.1.body q.2.body)
  ⟨{ f with blocks := rs.map fun r => { r.1 with body := r.2.1 } }, rs.flatMap (·.2.2.1),
    rs.flatMap fun r => r.2.2.2.map fun o => (o, .imm 1 0)⟩

/-! ## The twins -/

/-- `v ↦ t` renames the value of a checked statement with a plain operation, statement `k + 1` of block `b`, to the result of its twin,
    statement `k`: that plain operation of the same operands. -/
def TwinAt (f : HFunc) (v : Nat) (t : Operand) : Prop :=
  ∃ b k blk s s' v' τ' p, f.block? b = some blk ∧ blk.body[k + 1]? = some s ∧ (∃ ty o τ, s.dsts = [(v, ty), (o, τ)]) ∧
    plainOf s.inst = some p ∧ blk.body[k]? = some s' ∧ s'.dsts = [(v', τ')] ∧ s'.inst = p ∧ t = .var v'

theorem twinOk_spec {s s' : HStmt} {v : Nat} {t : Operand} (h : twinOk s s' v t = true) :
    ∃ ty o τ p v' τ', s.dsts = [(v, ty), (o, τ)] ∧ plainOf s.inst = some p ∧ s'.dsts = [(v', τ')] ∧ s'.inst = p ∧
      t = .var v' := by
  unfold twinOk at h
  rcases hsd : s.dsts with _ | ⟨⟨v₀, ty⟩, _ | ⟨⟨o, τ⟩, _ | _⟩⟩ <;> rw [hsd] at h <;> try cases h
  rcases hp : plainOf s.inst with _ | p <;> rw [hp] at h
  · cases h
  rcases hsd' : s'.dsts with _ | ⟨⟨v', τ'⟩, _ | _⟩ <;> rw [hsd'] at h <;> try cases h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨rfl, rfl⟩, hi⟩ := h
  exact ⟨ty, o, τ, p, v', τ', rfl, rfl, rfl, hi, rfl⟩

theorem twinsBM_sound {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)}
    (h : twinsBM f.blockMap f.defMap L = true) : ∀ v t, L.lookup v = some t → TwinAt f v t := by
  intro v t hl
  have he := List.all_eq_true.mp h (v, t) (Steps.mem_of_lookup hl)
  cases hdm : f.defMap.find? v with
  | none => simp [hdm] at he
  | some p =>
    obtain ⟨bId, k, s⟩ := p
    cases k with
    | zero => simp [hdm] at he
    | succ k' =>
      simp only [hdm] at he
      cases hbm : f.blockMap.find? bId with
      | none => simp [hbm] at he
      | some blk =>
        simp only [hbm] at he
        cases hs' : blk.body[k']? with
        | none => simp [hs'] at he
        | some s' =>
          simp only [hs'] at he
          obtain ⟨ty, o, τ, p', v', τ', hsd, hp, hsd', hi, ht⟩ := twinOk_spec he
          obtain ⟨blk', hbm', hbId, hs, -⟩ := HFunc.defMap_mem hdm
          have hfb' : f.block? bId = some blk' := hbId ▸ hblock?_of_mem hP hbm'
          have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
          have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
          rw [hbk] at hs
          exact ⟨bId, k', blk, s, s', v', τ', p', hfb, hs, ⟨ty, o, τ, hsd⟩, hp, hs', hsd', hi, ht⟩

/-- `TwinAt` of each entry, as a check. -/
def twinsB (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  L.all fun q => f.blocks.any fun b => b.body.zipIdx.any fun r =>
    match b.body[r.2 + 1]? with
    | some s => twinOk s r.1 q.1 q.2
    | none => false

theorem twinsB_sound {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)} (h : twinsB f L = true) :
    ∀ v t, L.lookup v = some t → TwinAt f v t := by
  intro v t hl
  have hm := Steps.mem_of_lookup hl
  obtain ⟨b, hbm, hb⟩ := List.any_eq_true.mp (List.all_eq_true.mp h (v, t) hm)
  obtain ⟨⟨s', k⟩, hsk, hk⟩ := List.any_eq_true.mp hb
  have hs' : b.body[k]? = some s' := List.mem_zipIdx_iff_getElem?.mp hsk
  cases hs : b.body[k + 1]? with
  | none => simp [hs] at hk
  | some s =>
    simp only [hs] at hk
    obtain ⟨ty, o, τ, p, v', τ', hsd, hp, hsd', hi, ht⟩ := twinOk_spec hk
    exact ⟨b.id, k, b, s, s', v', τ', p, hblock?_of_mem hP hbm, hs, ⟨ty, o, τ, hsd⟩, hp, hs', hsd', hi, ht⟩

theorem TwinAt.locatedDef {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)}
    (hW : ∀ v t, L.lookup v = some t → TwinAt f v t) : LocatedDef f L := fun v t hl => by
  obtain ⟨b, k, blk, s, s', v', τ', p, hb, hs, ⟨ty, o, τ, hsd⟩, -, hs', hsd', -, rfl⟩ := hW v t hl
  refine ⟨b, k + 1, blk, s, hb, hs, by simp [hsd], fun x hx => ?_⟩
  obtain rfl := Operand.var.inj hx
  exact (domAt_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hb hs' (by simp [hsd']))).mpr (.inl ⟨rfl, Nat.lt_succ_self k⟩)

/-- The statement of `f` that defines `v` is the checked one `TwinAt` names. -/
theorem TwinAt.stmt {f : HFunc} (hP : hPre f = true) {v : Nat} {t : Operand} (h : TwinAt f v t) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hv : v ∈ s.dsts.map (·.1)) :
    ∃ k' s' v' τ' p ty o τ, k = k' + 1 ∧ s.dsts = [(v, ty), (o, τ)] ∧ plainOf s.inst = some p ∧ blk.body[k']? = some s' ∧
      s'.dsts = [(v', τ')] ∧ s'.inst = p ∧ t = .var v' := by
  obtain ⟨b₀, k₀, blk₀, s₀, s', v', τ', p, hb₀, hs₀, ⟨ty, o, τ, hsd⟩, hp, hs', hsd', hi, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb₀ hs₀ (by simp [hsd]) hb hs hv
  exact ⟨k₀, s', v', τ', p, ty, o, τ, rfl, hsd, hp, hs', hsd', hi, rfl⟩

/-! ## The flags -/

/-- `o ↦ t` makes the flag of a checked statement with a plain operation, statement `k` of block `b`, the immediate `0.i1`; its flag is
    false (`flagFalse`, by the claims `R` of the transfer `T` and `RW`). -/
def FlagAt (f : HFunc) (T : Transfer) (R RW RZ : Hint) (o : Nat) (t : Operand) : Prop :=
  ∃ b k blk s p, f.block? b = some blk ∧ blk.body[k]? = some s ∧ (∃ v ty, s.dsts = [(v, ty), (o, .int 1)]) ∧
    plainOf s.inst = some p ∧ flagFalse f T R RW (wordZT f) RZ blk k s = true ∧ t = .imm 1 0

/-- `FlagAt` of each entry, using precomputed maps (`flagFalseM`). -/
def flagsBM (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (TD : Steps.DomTree)
    (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) (T : Transfer) (R RW : Hint)
    (TZ : Transfer) (RZ : Hint) (L : List (Nat × Operand)) : Bool :=
  L.all fun q => q.2 == .imm 1 0 && match dm.find? q.1 with
    | some (bId, k, s) => match bm.find? bId with
      | some blk =>
        (match s.dsts with
          | [_, (o, .int 1)] => o == q.1
          | _ => false) && (plainOf s.inst).isSome && flagFalseM f bm D TD tys dm T R RW TZ RZ blk k s
      | none => false
    | none => false

theorem flagsBM_sound {f : HFunc} (hP : hPre f = true) {T : Transfer} {R RW RZ : Hint} {L : List (Nat × Operand)}
    (h : flagsBM f f.blockMap (Steps.defsOf f.skel) f.dom f.tyMap f.defMap T R RW (wordZT f) RZ L = true) :
    ∀ o t, L.lookup o = some t → FlagAt f T R RW RZ o t := by
  intro o t hl
  have hm := Steps.mem_of_lookup hl
  have h1 := List.all_eq_true.mp h (o, t) hm
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨rfl, hd⟩ := h1
  cases hdm : f.defMap.find? o with
  | none => simp [hdm] at hd
  | some p =>
    obtain ⟨bId, k, s⟩ := p
    simp only [hdm] at hd
    cases hbm : f.blockMap.find? bId with
    | none => simp [hbm] at hd
    | some blk =>
      simp only [hbm, Bool.and_eq_true] at hd
      obtain ⟨⟨hdst, hp⟩, hf⟩ := hd
      obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp hp
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ hblock?_of_mem hP hbm'
      have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
      rw [hbk] at hs'
      rw [flagFalseM_eq] at hf
      refine ⟨bId, k, blk, s, p', hfb, hs', ?_, hp', hf, rfl⟩
      split at hdst
      · rename_i d o' hsd
        simp only [beq_iff_eq] at hdst
        subst hdst
        exact ⟨d.1, d.2, hsd⟩
      · cases hdst

/-- `FlagAt` of each entry, as a check (`flagFalse` is computed at the statement that defines the flag only). -/
def flagsB (f : HFunc) (T : Transfer) (R RW RZ : Hint) (L : List (Nat × Operand)) : Bool :=
  let S := DomScope.of f
  let tys := f.tyMap
  flagsBM f f.blockMap S.defs S.dom tys f.defMap T R RW ⟨wzStep tys, wentry⟩ RZ L

theorem flagsB_sound {f : HFunc} (hP : hPre f = true) {T : Transfer} {R RW RZ : Hint} {L : List (Nat × Operand)}
    (h : flagsB f T R RW RZ L = true) : ∀ o t, L.lookup o = some t → FlagAt f T R RW RZ o t :=
  flagsBM_sound hP h

theorem FlagAt.locatedDef {f : HFunc} {T : Transfer} {R RW RZ : Hint} {L : List (Nat × Operand)}
    (hW : ∀ o t, L.lookup o = some t → FlagAt f T R RW RZ o t) : LocatedDef f L := fun o t hl => by
  obtain ⟨b, k, blk, s, p, hb, hs, ⟨v, ty, hsd⟩, -, -, rfl⟩ := hW o t hl
  exact ⟨b, k, blk, s, hb, hs, by simp [hsd], fun x hx => by cases hx⟩

/-! ## The run -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}

/-- A call defines no value `TwinAt` or `FlagAt` names: the defining statement is a checked one. -/
theorem checked_not_call (hP : hPre f = true) {v : Nat} {b k b' k' : Nat} {blk blk' : HBlock} {s s' : HStmt} {p : HInst}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hv : v ∈ s.dsts.map (·.1)) (hp : plainOf s.inst = some p)
    (hb' : f.block? b' = some blk') (hs' : blk'.body[k']? = some s') {g : String} {as : List Operand}
    (hsi : s'.inst = .base (.call g as)) (hv' : v ∈ s'.dsts.map (·.1)) : False := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs hv hb' hs' hv'
  rw [hsi] at hp
  simp [plainOf] at hp

/-- A checked statement that gives values ran `stepInst`. -/
theorem stepInst_of_checked {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val} {p : HInst}
    (hp : plainOf s.inst = some p) (h : HStep c I e st s (.ok vals st')) : H.stepInst c I e st s.inst = .ok vals st' := by
  cases h with
  | ok hi => exact hi
  | alloca hs => rw [hs] at hp; simp [plainOf] at hp
  | objAlloc hs => rw [hs] at hp; simp [plainOf] at hp
  | malloc hs => rw [hs] at hp; simp [plainOf] at hp

/-- The value of a checked statement is its twin's, at a point where the definitions hold: the entries `TwinAt` it is the location
    of. -/
theorem twin_hid (hP : hPre f = true) (hW : ∀ v t, L.lookup v = some t → TwinAt f v t) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State}
    {vals : List H.Val} (hd : DefPoint (pureSpec c) f b k e st) (hst : HStep c I e st s (.ok vals st')) :
    ∀ v t, L.lookup v = some t → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e t = some w := by
  intro v t hl j hj
  obtain ⟨k', s', v', τ', p, ty, o, τ, rfl, hsd, hp, hs', hsd', hi, rfl⟩ := (hW v t hl).stmt hP hb hs (mem_of_idx hj)
  have hnd := stmt_dsts_nodup hP hb hs
  rw [hsd] at hnd hj
  obtain rfl : j = 0 := by
    rcases j with _ | _ | j
    · rfl
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hj
      subst hj
      simp at hnd
    · simp at hj
  obtain ⟨_, _, _, _, w, _, _, _, _, hw, hvals, _⟩ := stepInst_checked hp (stepInst_of_checked hp hst)
  have hdom : DomAt f.skel f.dom b (k' + 1) v' :=
    (domAt_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hb hs' (by simp [hsd']))).mpr (.inl ⟨rfl, Nat.lt_succ_self k'⟩)
  have hsupp : pureSupp s' = true := by
    simp only [pureSupp, hsd', hi]
    simp only [plainOf] at hp
    split at hp <;> cases hp <;> rfl
  obtain ⟨-, W, hW', hv⟩ := hd b k' blk s' hb hs' hsupp v' (by simp [hsd']) hdom
  change pureVal c e st s'.inst = some W at hv
  rw [hi] at hv
  have : W = w := Option.some.inj (hv.symm.trans hw)
  subst this
  exact ⟨W, by rw [hvals]; rfl, hW'⟩

/-- The renaming of the values to their twins: the client of the aliases at `SimInv.eqSubV`, which carries the definitions of the pure
    statements. -/
def twinClient (hP : hPre f = true) (hW : ∀ v t, L.lookup v = some t → TwinAt f v t) :
    AliasGen.ClientV f L c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := DefPoint (pureSpec c) f b k e st
  stepOk hb hr hs _ hV hF hst hbv _ hadv :=
    DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hF hV.1 hadv) hbv fun hsupp => by
      obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
      exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩
  stepCall hb hr hs _ hV hF hsi hbv _ hadv _ :=
    DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hF hV.1 hadv) hbv fun hsupp =>
      (pureSpec_not_call hsi hsupp).elim
  hidStep hb hr hs _ _ hF hst hbv :=
    completes_of_idx hP (TwinAt.locatedDef hP hW).mix hb hr hs hbv (twin_hid hP hW hb hs hF hst)
  hidCall hb hr hs _ _ _ hsi hbv := completes_of_idx hP (TwinAt.locatedDef hP hW).mix hb hr hs hbv
    fun v t hl _ hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, -, -, -, p, hb₀, hs₀, ⟨ty, o, τ, hsd⟩, hp, -⟩ := hW v t hl
      exact (checked_not_call hP hb₀ hs₀ (by simp [hsd]) hp hb hs hsi (mem_of_idx hj)).elim
  Pb env st prev _ := DefBlk (pureSpec c) f env st prev
  zero hb hi _ _ hR he := DefFacts.defPoint_zero hP hb hi hR he
  edge hb _ _ _ hF _ := DefFacts.defPoint_edge hb hF
  init _ _ _ := fun _ hp => by cases hp

/-- The values renamed to their twins: the same behaviour at `Rel.eqSubV`. -/
theorem twinSim (hP : hPre f = true) (hW : ∀ v t, L.lookup v = some t → TwinAt f v t) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_gen hP (TwinAt.locatedDef hP hW).located ((TwinAt.locatedDef hP hW).covered hP) (twinClient hP hW)

variable {T : Transfer} {R RW RZ : Hint}

/-- The claims before statement `k` of `blk`, in `e` at `st`: the integer claims of the transfer `T`, the claims about the words, and
    the claims about the words with the `zext` rule (`wordZT`). -/
def ClaimsAt (T : Transfer) (f : HFunc) (R RW RZ : Hint) (blk : HBlock) (k : Nat) (e : HEnv) (st : H.State) : Prop :=
  (factsTakeT T R blk k).Holds e ∧ (factsTakeW RW blk k).WHolds st e ∧ (factsTakeT (wordZT f) RZ blk k).WHolds st e

/-- The flag of a checked statement is `0`, at a point where the claims, the definitions and the types hold: the entries `FlagAt` it is
    the location of. -/
theorem flag_hid (hP : hPre f = true) (hW : ∀ o t, L.lookup o = some t → FlagAt f T R RW RZ o t) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} (hF : ClaimsAt T f R RW RZ blk k e st)
    (hG : GuardPoint f RW b e st) (hd : DefPoint (pureSpec c) f b k e st) (hT : EnvFits c.structs f e)
    (hst : HStep c I e st s (.ok vals st')) :
    ∀ o t, L.lookup o = some t → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some o →
      ∃ w, vals[j]? = some w ∧ H.evalOp e t = some w := by
  intro o t hl j hj
  obtain ⟨b₀, k₀, blk₀, s₀, p, hb₀, hs₀, ⟨v, ty, hsd⟩, hp, hff, rfl⟩ := hW o t hl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb₀ hs₀ (by simp [hsd]) hb hs (mem_of_idx hj)
  have hnd := stmt_dsts_nodup hP hb hs
  rw [hsd] at hnd hj
  obtain rfl : j = 1 := by
    rcases j with _ | _ | j
    · simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hj
      subst hj
      simp at hnd
    · rfl
    · simp at hj
  obtain ⟨w, -, hvals⟩ :=
    flagFalse_sound hP hb hr hs hF.1 hF.2.1 hF.2.2 hG hd hT hp (stepInst_of_checked hp hst) hff
  exact ⟨.int 1 0, by rw [hvals]; rfl, rfl⟩

/-- What a checker proves of its entries `L` at the claims of CAE: a statement that gives values completes the entries it is the location
    of, at a point where the claims (`ClaimsAt`), the guards of the dominating blocks, the fit of the environment, the definitions of the
    pure statements and the declared types hold; a call that returns completes the entries it is the location of. -/
structure ClaimsHid (f : HFunc) (T : Transfer) (R RW RZ : Hint) (L : List (Nat × Operand)) (c : H.Ctx) (I : ExecutionEnv) where
  /-- A statement that gives values. -/
  step : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val},
    f.block? b = some blk → (f.dom.reach.find? b).isSome = true → blk.body[k]? = some s → ClaimsAt T f R RW RZ blk k e st →
    GuardPoint f RW b e st → BoundFit e → DefPoint (pureSpec c) f b k e st → EnvFits c.structs f e →
    HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e₁ → AliasGen.Completes f L b k s e₁
  /-- A call that returns, whatever it returns. -/
  call : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {g : String} {as : List Operand} {vals : List H.Val},
    f.block? b = some blk → (f.dom.reach.find? b).isSome = true → blk.body[k]? = some s → s.inst = .base (.call g as) →
    H.bindVals c.structs e s.dsts vals = some e₁ → AliasGen.Completes f L b k s e₁

/-- The claims along the statements of a block, the environment fits and holds values of their declared types, and the definitions:
    the client at `SimInv.eqSubV` of the entries `ClaimsHid` completes, where the calldata fits and the transfer `T` keeps its
    claims. -/
def claimsBody (hP : hPre f = true) (hH : ClaimsHid f T R RW RZ L c I) (hcf : CalldataFits I) (hT : TySound T f I) :
    AliasGen.BodyClientV f L c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := (∀ blk, f.block? b = some blk → ClaimsAt T f R RW RZ blk k e st) ∧ BoundFit e ∧
    DefPoint (pureSpec c) f b k e st ∧ EnvFits c.structs f e ∧ GuardPoint f RW b e st
  stepOk hb hr hs _ hV hF hst hbv _ hadv := ⟨fun _ hb' => (by
      obtain rfl := Option.some.inj (hb.symm.trans hb')
      obtain ⟨hFi, hFw, hFz⟩ := hF.1 _ hb
      rw [ClaimsAt, factsTakeT_succ hs, factsTakeW_succ hs, factsTakeT_succ (T := wordZT f) hs]
      exact ⟨hT.step hFi hF.2.2.2.1 hst hbv, wstep_wholds hcf hV.1 hFw hst hbv,
        wzStep_wholds hcf hV.1 hFz hF.2.2.2.1 hst hbv⟩),
    hF.2.1.bindVals hbv,
    DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hF.2.2.1 hV.1 hadv) hbv fun hsupp => by
      obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
      exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩,
    EnvFits.bindVals (declsNodup_of_hPre hP)
      (fun _ hd => Cfg.declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd) hF.2.2.2.1 hbv,
    guardPoint_stmt hP hb hr hs hF.2.2.2.2 hV.1 hadv hbv⟩
  stepCall hb hr hs _ hV hF hsi hbv _ hadv _ := ⟨fun _ hb' => (by
      obtain rfl := Option.some.inj (hb.symm.trans hb')
      obtain ⟨hFi, hFw, hFz⟩ := hF.1 _ hb
      rw [ClaimsAt, factsTakeT_succ hs, factsTakeW_succ hs, factsTakeT_succ (T := wordZT f) hs]
      exact ⟨hT.call hFi hsi hbv, wstep_wholds_call hV.1 hadv hFw hsi hbv, wzStep_call hV.1 hadv hFz hsi hbv⟩),
    hF.2.1.bindVals hbv,
    DefFacts.defPoint_succ hP hb hr hs (DefFacts.defPoint_stab hF.2.2.1 hV.1 hadv) hbv fun hsupp =>
      (pureSpec_not_call hsi hsupp).elim,
    EnvFits.bindVals (declsNodup_of_hPre hP)
      (fun _ hd => Cfg.declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd) hF.2.2.2.1 hbv,
    guardPoint_stmt hP hb hr hs hF.2.2.2.2 hV.1 hadv hbv⟩
  hidStep hb hr hs _ _ hF hst hbv := hH.step hb hr hs (hF.1 _ hb) hF.2.2.2.2 hF.2.1 hF.2.2.1 hF.2.2.2.1 hst hbv
  hidCall hb hr hs _ _ _ hsi hbv := hH.call hb hr hs hsi hbv

/-- The claims along a run: the client at `SimInv.eqSubV` of the entries `ClaimsHid` completes, where the integer claims of the transfer
    `T` and the claims about the words are inductive, the calldata fits and `T` keeps its claims. -/
def claimsClient (hP : hPre f = true) (hH : ClaimsHid f T R RW RZ L c I) (hok : hintOkT T f R = true)
    (hokW : hintOkW f RW = true) (hokZ : hintOkT (wordZT f) f RZ = true) (hcf : CalldataFits I) (hT : TySound T f I) :
    AliasGen.ClientV f L c I (AliasGen.SimInv.eqSubV c I) where
  toBodyClientV := claimsBody hP hH hcf hT
  Pb env st prev b := RBlkT T f R env prev b ∧ RBlkW f RW env st prev b ∧ RBlkG f RW env st b ∧ BoundFit env ∧
    DefBlk (pureSpec c) f env st prev ∧ EnvFits c.structs f env ∧ RBlkTW (wordZT f) f RZ env st prev b ∧
    GuardBlk f RW env st prev
  zero hb hi _ _ hR he := ⟨fun _ hb' => by
      obtain rfl := Option.some.inj (hb.symm.trans hb')
      exact ⟨holds_enterT hok hb hi hR.1 he, holds_enter_w hokW hb hi hR.2.1 he,
        holds_enter_tw hokZ hb hi hR.2.2.2.2.2.2.1 he⟩,
    hR.2.2.2.1.enter he, DefFacts.defPoint_zero hP hb hi hR.2.2.2.2.1 he,
    EnvFits.enter (declsNodup_of_hPre hP) (List.mem_of_find?_eq_some hb) hR.2.2.2.2.2.1 (by rw [← enter_eq c I]; exact he),
    guardPoint_zero hP hb hi hR.2.2.2.2.2.2.2 (hR.2.2.1 _ hb) he⟩
  edge hb _ _ _ hF ht := ⟨⟨(fun h => by cases h), fun p pb hp hpb => by
      obtain rfl := Option.some.inj hp
      obtain rfl := Option.some.inj (hb.symm.trans hpb)
      exact edgeFacts_holds (hF.1 _ hb).1 ht⟩, ⟨(fun h => by cases h), fun p pb hp hpb => by
      obtain rfl := Option.some.inj hp
      obtain rfl := Option.some.inj (hb.symm.trans hpb)
      exact edgeFacts_wholds (hF.1 _ hb).2.1 ht⟩, fun _ hd => guard_edge hb (hF.1 _ hb).2.1 ht hd, hF.2.1,
    DefFacts.defPoint_edge hb hF.2.2.1, hF.2.2.2.1, ⟨(fun h => by cases h), fun p pb hp hpb => by
      obtain rfl := Option.some.inj hp
      obtain rfl := Option.some.inj (hb.symm.trans hpb)
      exact edgeFacts_wholds (hF.1 _ hb).2.2 ht⟩, fun p hp => by
      obtain rfl := Option.some.inj hp
      exact hF.2.2.2.2⟩
  init hb hp _ := ⟨⟨fun _ => hintOkT_entry_nil hT.entry hok hb, fun _ _ hp => by cases hp⟩,
    ⟨fun _ => Facts.wholds_mono (wentry_holds _ hp) (hintOkW_entry hokW hb), fun _ _ hp => by cases hp⟩,
    fun blk' hblk => by
      have hid := List.find?_some hblk
      simp only [beq_iff_eq] at hid
      rw [guardOf_head (by rw [hb, Option.map_some, hid])]
      exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h⟩,
    BoundFit.empty.bindVals hp, (fun _ hp => by cases hp), EnvFits.entry (I := I) (declsNodup_of_hPre hP) hp,
    ⟨fun _ => Facts.wholds_mono (wentry_holds _ hp) (hintOkT_entry hokZ hb), fun _ _ hp => by cases hp⟩,
    fun _ hp => by cases hp⟩

/-- The entries `FlagAt` are completed by their checked statements: a flag is `0`. -/
theorem flagHid (hP : hPre f = true) (hW : ∀ o t, L.lookup o = some t → FlagAt f T R RW RZ o t) : ClaimsHid f T R RW RZ L c I where
  step hb hr hs hF hG _ hd hT hst hbv :=
    completes_of_idx hP (FlagAt.locatedDef hW).mix hb hr hs hbv (flag_hid hP hW hb hr hs hF hG hd hT hst)
  call hb hr hs hsi hbv := completes_of_idx hP (FlagAt.locatedDef hW).mix hb hr hs hbv fun o t hl _ hj => by
    obtain ⟨b₀, k₀, blk₀, s₀, p, hb₀, hs₀, ⟨v, ty, hsd⟩, hp, -⟩ := hW o t hl
    exact (checked_not_call hP hb₀ hs₀ (by simp [hsd]) hp hb hs hsi (mem_of_idx hj)).elim

/-- The flags made `0.i1`: the same behaviour at `Rel.eqSubV`, where the calldata fits and the transfer keeps its claims. -/
theorem flagSim (hP : hPre f = true) (hW : ∀ o t, L.lookup o = some t → FlagAt f T R RW RZ o t)
    (hok : hintOkT T f R = true) (hokW : hintOkW f RW = true) (hokZ : hintOkT (wordZT f) f RZ = true) (c : H.Ctx)
    (I : ExecutionEnv) (hcf : CalldataFits I) (hT : TySound T f I) : FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_gen hP (FlagAt.locatedDef hW).located ((FlagAt.locatedDef hW).covered hP)
    (claimsClient hP (flagHid hP hW) hok hokW hokZ hcf hT)

end sim

/-! ## The check -/

/-- The function after the renaming of the values, and its claims: the integer claims with the `zext` rule (`zextT`), the claims about
    the words, and the claims about the words with the rule (`zHint`). -/
structure Claims where
  f₂ : HFunc
  R : Hint
  RW : Hint
  RZ : Hint

def claimsOf (P : Plan) : Claims :=
  let f₂ := mapFunc P.vals P.mid
  let pre := hintPre f₂
  ⟨f₂, deriveHintT (zextT f₂) f₂ pre [], wordHint f₂ pre [], zHint f₂ pre⟩

/-- Single-pass per-block walker for `flagsFast`, stepping map-backed `(FM, FWM, FZM)` once per statement
    up to `maxK`. -/
private theorem flagsWalk_sound {f : HFunc} {R RW RZ : Hint} {blk : HBlock}
    {atK : Steps.NatMap (List (Nat × Operand))} {maxK : Nat} :
    ∀ {k : Nat} {ss : List HStmt} {FM FWM FZM : RangeH.FactsM},
      blk.body.drop k = ss →
      FM.Equiv none (factsTakeT (zextT f) R blk k) →
      FWM.Equiv none (factsTakeW RW blk k) →
      FZM.Equiv none (factsTakeT (wordZT f) RZ blk k) →
      flagsWalk f f.blockMap (Steps.defsOf f.skel) f.dom f.tyMap f.defMap RW blk atK maxK k ss FM FWM FZM = true →
      ∀ {k' : Nat} {s : HStmt} {qs : List (Nat × Operand)} {q : Nat × Operand},
        k ≤ k' → k' ≤ maxK → blk.body[k']? = some s → atK.find? k' = some qs → q ∈ qs →
        (q.2 == .imm 1 0 &&
          (match s.dsts with | [_, (o, .int 1)] => o == q.1 | _ => false) &&
          (plainOf s.inst).isSome &&
          flagFalse f (zextT f) R RW (wordZT f) RZ blk k' s) = true
  | k, [], FM, FWM, FZM, hdrop, _, _, _, _, k', s, _, _, hk, _, hget, _, _ => by
    have hle : blk.body.length ≤ k := List.drop_eq_nil_iff.mp hdrop
    have hlt : k' < blk.body.length := (List.getElem?_eq_some_iff.mp hget).1
    omega
  | k, s₀ :: ss, FM, FWM, FZM, hdrop, h1, h2, h3, hw, k', s, qs, q, hk, hmax, hget, hat, hq => by
    have hnot : ¬ (maxK < k) := by omega
    unfold flagsWalk at hw
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at hw
    obtain ⟨hhere, hrest⟩ := hw
    have hk0 : blk.body[k]? = some s₀ := by
      have h1' := List.getElem?_drop (xs := blk.body) (i := k) (j := 0)
      rw [hdrop, Nat.add_zero] at h1'
      simpa using h1'.symm
    by_cases heq : k' = k
    · rw [heq] at hget hat
      rw [hk0] at hget
      obtain rfl := Option.some.inj hget
      rw [hat] at hhere
      have hq' := List.all_eq_true.mp hhere q hq
      rw [heq]
      rwa [flagFalseFM_eq f (zextT f) R RW (wordZT f) RZ blk k s₀ h1 h2 h3] at hq'
    · have hdrop' : blk.body.drop (k + 1) = ss := by
        have hlt := (List.getElem?_eq_some_iff.mp hk0).1
        have := List.drop_eq_getElem_cons hlt
        have hs0 : blk.body[k]'hlt = s₀ := by
          have h := List.getElem?_eq_getElem hlt
          rw [hk0] at h
          exact Option.some.inj h.symm
        rw [hs0, hdrop] at this
        exact (List.cons.inj this).2.symm
      have h1' : (zextStepM f.tyMap none FM s₀).Equiv none (factsTakeT (zextT f) R blk (k + 1)) := by
        rw [factsTakeT_succ hk0]
        exact zextStepM_sound f.tyMap none FM _ s₀ h1
      have h2' : (wstepM none FWM s₀).Equiv none (factsTakeW RW blk (k + 1)) := by
        rw [factsTakeW_succ hk0]
        exact wstepM_sound none FWM _ s₀ h2
      have h3' : (wzStepM f.tyMap none FZM s₀).Equiv none (factsTakeT (wordZT f) RZ blk (k + 1)) := by
        rw [factsTakeT_succ hk0]
        exact wzStepM_sound f.tyMap none FZM _ s₀ h3
      exact flagsWalk_sound hdrop' h1' h2' h3' hrest (by omega) hmax hget hat hq

theorem groupFlags_mem {dm : Steps.NatMap (Nat × Nat × HStmt)} :
    ∀ (L : List (Nat × Operand)) {bIds₀ bIds : List Nat}
      {acc₀ acc : Steps.NatMap (Nat × Steps.NatMap (List (Nat × Operand)))},
      (∀ bId mx atK, acc₀.find? bId = some (mx, atK) → bId ∈ bIds₀) →
      L.foldlM (fun (bIds, acc) q =>
        match dm.find? q.1 with
        | none => none
        | some (bId, k, _) =>
          match acc.find? bId with
          | none =>
            some (bId :: bIds, acc.insert bId (k, (Steps.NatMap.empty).insert k [q]))
          | some (mx, atK) =>
            let qs := (atK.find? k).getD []
            some (bIds, acc.insert bId (max mx k, atK.insert k (q :: qs)))) (bIds₀, acc₀) = some (bIds, acc) →
      (∀ bId mx atK, acc.find? bId = some (mx, atK) → bId ∈ bIds) ∧
      (∀ bId mx₀ atK₀, acc₀.find? bId = some (mx₀, atK₀) →
        ∃ mx atK, acc.find? bId = some (mx, atK) ∧ mx₀ ≤ mx ∧
          ∀ k qs₀, atK₀.find? k = some qs₀ → ∃ qs, atK.find? k = some qs ∧ ∀ q ∈ qs₀, q ∈ qs) ∧
      (∀ q ∈ L, ∃ bId k s mx atK qs,
        dm.find? q.1 = some (bId, k, s) ∧ acc.find? bId = some (mx, atK) ∧ k ≤ mx ∧
        atK.find? k = some qs ∧ q ∈ qs)
  | [], bIds₀, bIds, acc₀, acc, hdom, h => by
    simp only [List.foldlM_nil, pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hdom, fun _ mx₀ atK₀ hf => ⟨mx₀, atK₀, hf, Nat.le_refl _, fun _ qs₀ hq => ⟨qs₀, hq, fun _ hm => hm⟩⟩,
      fun _ hm => by cases hm⟩
  | q :: L, bIds₀, bIds, acc₀, acc, hdom, h => by
    simp only [List.foldlM_cons, Bind.bind, Option.bind_eq_bind] at h
    cases hdm : dm.find? q.1 with
    | none => rw [hdm] at h; cases h
    | some d =>
      obtain ⟨bId, k, s⟩ := d
      rw [hdm] at h
      dsimp only at h
      cases hfind : acc₀.find? bId with
      | none =>
        rw [hfind] at h
        simp only [Option.bind_some] at h
        have hdom1 : ∀ b' mx' atK', (acc₀.insert bId (k, Steps.NatMap.empty.insert k [q])).find? b' = some (mx', atK') →
            b' ∈ bId :: bIds₀ := by
          intro b' mx' atK' hf
          rw [Steps.NatMap.find?_insert] at hf
          by_cases hb : b' = bId
          · subst hb; exact List.mem_cons_self ..
          · simp only [hb, ↓reduceIte] at hf; exact List.mem_cons_of_mem _ (hdom b' mx' atK' hf)
        obtain ⟨hdom', hmono, hrest⟩ := groupFlags_mem L hdom1 h
        have hqIn : (acc₀.insert bId (k, Steps.NatMap.empty.insert k [q])).find? bId =
            some (k, Steps.NatMap.empty.insert k [q]) := by simp [Steps.NatMap.find?_insert]
        refine ⟨hdom', fun b' mx₀ atK₀ hf => ?_, fun q' hq' => ?_⟩
        · have hne : b' ≠ bId := fun heq => by subst heq; rw [hfind] at hf; cases hf
          exact hmono b' mx₀ atK₀ (by rw [Steps.NatMap.find?_insert, ite_eq_right (fun h => hne h)]; exact hf)
        · rcases List.mem_cons.mp hq' with hqq | hq'
          · rw [hqq]
            obtain ⟨mx, atK, haf, hle, hat⟩ := hmono bId k _ hqIn
            obtain ⟨qs, hqs, hsub⟩ := hat k [q] (by simp [Steps.NatMap.find?_insert])
            exact ⟨bId, k, s, mx, atK, qs, hdm, haf, hle, hqs, hsub q (List.mem_cons_self ..)⟩
          · exact hrest q' hq'
      | some p =>
        obtain ⟨mx₀, atK₀⟩ := p
        rw [hfind] at h
        simp only [Option.bind_some] at h
        let atK₁ := atK₀.insert k (q :: (atK₀.find? k).getD [])
        have hdom1 : ∀ b' mx' atK', (acc₀.insert bId (max mx₀ k, atK₁)).find? b' = some (mx', atK') → b' ∈ bIds₀ := by
          intro b' mx' atK' hf
          rw [Steps.NatMap.find?_insert] at hf
          by_cases hb : b' = bId
          · rw [hb]; exact hdom bId mx₀ atK₀ hfind
          · simp only [hb, ↓reduceIte] at hf; exact hdom b' mx' atK' hf
        obtain ⟨hdom', hmono, hrest⟩ := groupFlags_mem L hdom1 h
        have hqIn : (acc₀.insert bId (max mx₀ k, atK₁)).find? bId = some (max mx₀ k, atK₁) := by
          simp [Steps.NatMap.find?_insert]
        refine ⟨hdom', fun b' mx₁ atK' hf => ?_, fun q' hq' => ?_⟩
        · by_cases hb : b' = bId
          · rw [hb] at hf ⊢
            rw [hfind] at hf
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf)
            obtain ⟨mx, atK, haf, hle, hat⟩ := hmono bId (max mx₀ k) atK₁ hqIn
            refine ⟨mx, atK, haf, Nat.le_trans (Nat.le_max_left _ _) hle, fun k' qs₀ hq0 => ?_⟩
            by_cases hk : k' = k
            · rw [hk] at hq0 ⊢
              obtain ⟨qs, hqs, hsub⟩ := hat k (q :: (atK₀.find? k).getD []) (by simp [atK₁, Steps.NatMap.find?_insert])
              exact ⟨qs, hqs, fun x hx => hsub x (List.mem_cons_of_mem _ (by simpa [hq0] using hx))⟩
            · exact hat k' qs₀ (by simp [atK₁, Steps.NatMap.find?_insert, hk, hq0])
          · exact hmono b' mx₁ atK' (by rw [Steps.NatMap.find?_insert, ite_eq_right (fun h => hb h)]; exact hf)
        · rcases List.mem_cons.mp hq' with hqq | hq'
          · rw [hqq]
            obtain ⟨mx, atK, haf, hle, hat⟩ := hmono bId (max mx₀ k) atK₁ hqIn
            obtain ⟨qs, hqs, hsub⟩ := hat k (q :: (atK₀.find? k).getD []) (by simp [atK₁, Steps.NatMap.find?_insert])
            exact ⟨bId, k, s, mx, atK, qs, hdm, haf, Nat.le_trans (Nat.le_max_right _ _) hle, hqs,
              hsub q (List.mem_cons_self ..)⟩
          · exact hrest q' hq'

theorem flagsBM_of_flagsFast {f : HFunc} (hP : hPre f = true) {R RW RZ : Hint} {L : List (Nat × Operand)}
    (h : flagsFast f f.blockMap (Steps.defsOf f.skel) f.dom f.tyMap f.defMap R RW RZ L = true) :
    flagsBM f f.blockMap (Steps.defsOf f.skel) f.dom f.tyMap f.defMap (zextT f) R RW (wordZT f) RZ L = true := by
  unfold flagsFast at h
  cases hg : groupFlags f.defMap L with
  | none => rw [hg] at h; cases h
  | some p =>
    obtain ⟨bIds, byBlk⟩ := p
    rw [hg] at h
    dsimp only at h
    obtain ⟨hdom, -, hmem⟩ := groupFlags_mem L (fun _ _ _ hf => by simp at hf) hg
    refine List.all_eq_true.mpr fun q hq => ?_
    obtain ⟨bId, k, s, mx, atK, qs, hdm, hby, hle, hat, hqin⟩ := hmem q hq
    have hbIn := hdom bId mx atK hby
    have hblk := List.all_eq_true.mp h bId hbIn
    rw [hby] at hblk
    cases hbm : f.blockMap.find? bId with
    | none => rw [hbm] at hblk; cases hblk
    | some blk =>
      rw [hbm] at hblk
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ hblock?_of_mem hP hbm'
      have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
      rw [hbk] at hs' hbId
      have h1 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList R).find? bId).getD [])).Equiv none
          (factsTakeT (zextT f) R blk 0) := by
        rw [Steps.NatMap.find?_ofList, ← hbId]
        exact RangeH.FactsM.ofList_equiv none (R.get blk.id)
      have h2 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList RW).find? bId).getD [])).Equiv none
          (factsTakeW RW blk 0) := by
        rw [Steps.NatMap.find?_ofList, ← hbId]
        exact RangeH.FactsM.ofList_equiv none (RW.get blk.id)
      have h3 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList RZ).find? bId).getD [])).Equiv none
          (factsTakeT (wordZT f) RZ blk 0) := by
        rw [Steps.NatMap.find?_ofList, ← hbId]
        exact RangeH.FactsM.ofList_equiv none (RZ.get blk.id)
      have hw := flagsWalk_sound (blk := blk) (List.drop_zero) h1 h2 h3 hblk (Nat.zero_le k) hle hs' hat hqin
      simp only [hdm, hbm, flagFalseM_eq, Bool.and_eq_true] at hw ⊢
      exact ⟨hw.1.1.1, ⟨hw.1.1.2, hw.1.2⟩, hw.2⟩

/-- Check `FlagAt` for all entries `L` with lazy hint escalation: empty hints first, then integer claims `R`, then word claims `RW`,
    then `zext` word claims `RZ`, reusing precomputed maps (`flagsCheck_sound`). -/
def flagsCheck (f₂ : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (TD : Steps.DomTree)
    (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) (L : List (Nat × Operand)) : Bool :=
  let okNil := f₂.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)
  if !okNil then false
  else if L.isEmpty then true
  else
    let T : Transfer := ⟨zextStep tys, fun _ => []⟩
    let smT := zextStepM tys
    if flagsFast f₂ bm D TD tys dm [] [] [] L then true
    else
      let pre := hintPreWith f₂ bm TD.reach
      let R := deriveHintTM smT T f₂ pre []
      if !hintOkWithM smT T f₂ TD.reach pre.preds R then false
      else if flagsFast f₂ bm D TD tys dm R [] [] L then true
      else
        let RW := wordHintWith f₂ pre []
        if flagsFast f₂ bm D TD tys dm R RW [] L then true
        else
          let RZ := zHintWith f₂ tys pre
          flagsFast f₂ bm D TD tys dm R RW RZ L

theorem flagsCheck_sound {f₂ : HFunc} (hP : hPre f₂ = true) {L : List (Nat × Operand)}
    (h : flagsCheck f₂ f₂.blockMap (Steps.defsOf f₂.skel) f₂.dom f₂.tyMap f₂.defMap L = true) :
    ∃ R RW RZ, hintOkT (zextT f₂) f₂ R = true ∧ hintOkW f₂ RW = true ∧ hintOkT (wordZT f₂) f₂ RZ = true ∧
      ∀ o t, L.lookup o = some t → FlagAt f₂ (zextT f₂) R RW RZ o t := by
  unfold flagsCheck at h
  dsimp only at h
  split at h; · cases h
  rename_i hnil
  have hokNil : (f₂.blocks.all fun blk => decide ((blk.phis.map (·.dst)).Nodup)) = true := by simpa using hnil
  split at h
  · rename_i hemp
    have hL : L = [] := List.isEmpty_iff.mp hemp
    exact ⟨[], [], [], hintOkT_of_phis_nodup hokNil, hintOkT_of_phis_nodup hokNil, hintOkT_of_phis_nodup hokNil,
      fun _ _ hl => by rw [hL] at hl; cases hl⟩
  split at h
  · rename_i hf0
    exact ⟨[], [], [], hintOkT_of_phis_nodup hokNil, hintOkT_of_phis_nodup hokNil, hintOkT_of_phis_nodup hokNil,
      flagsBM_sound hP (flagsBM_of_flagsFast hP hf0)⟩
  split at h; · cases h
  rename_i hokR
  have hokR0 : hintOkWithM (zextStepM f₂.tyMap) (zextT f₂) f₂ f₂.dom.reach (predMap f₂)
      (deriveHintTM (zextStepM f₂.tyMap) ⟨zextStep f₂.tyMap, fun _ => []⟩ f₂
        (hintPreWith f₂ f₂.blockMap f₂.dom.reach) []) = true := by
    have h1 : hintOkWithM (zextStepM f₂.tyMap) ⟨zextStep f₂.tyMap, fun _ => []⟩ f₂ f₂.dom.reach
        (hintPreWith f₂ f₂.blockMap f₂.dom.reach).preds
        (deriveHintTM (zextStepM f₂.tyMap) ⟨zextStep f₂.tyMap, fun _ => []⟩ f₂
          (hintPreWith f₂ f₂.blockMap f₂.dom.reach) []) = true := by
      simpa only [Bool.not_eq_true', Bool.not_eq_false] using hokR
    exact h1
  have hokR' : hintOkT (zextT f₂) f₂
      (deriveHintTM (zextStepM f₂.tyMap) ⟨zextStep f₂.tyMap, fun _ => []⟩ f₂
        (hintPreWith f₂ f₂.blockMap f₂.dom.reach) []) = true :=
    hintOkT_of_hintOkWithM_hPre (zextStepM_sound f₂.tyMap) hP hokR0
  split at h
  · rename_i hf1
    exact ⟨_, [], [], hokR', hintOkT_nil hokR', hintOkT_nil hokR', flagsBM_sound hP (flagsBM_of_flagsFast hP hf1)⟩
  split at h
  · rename_i hf2
    exact ⟨_, _, [], hokR', wordHintWith_ok hP rfl rfl hokR', hintOkT_nil hokR',
      flagsBM_sound hP (flagsBM_of_flagsFast hP hf2)⟩
  · exact ⟨_, _, _, hokR', wordHintWith_ok hP rfl rfl hokR', zHintWith_ok hP rfl rfl hokR',
      flagsBM_sound hP (flagsBM_of_flagsFast hP h)⟩

/-- `f'` is `f` with each checked statement whose flag is false (`flagFalse`) replaced by its plain operation: the twins added, the
    values renamed to them, the flags made `0.i1`, the checked statements removed. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  let P := plan f f'
  let f₂ := ImmFold.mapFuncM P.vals P.mid
  AddFresh.addOkWithB AddFresh.arithInst f P.mid &&
    (if P.vals.isEmpty then true else twinsBM P.mid.blockMap P.mid.defMap P.vals) &&
    let S₁ := DomScope.of P.mid
    hPreWith S₁.skel S₁.dom &&
      AdceH.checkFuncWithDom structs globals S₁.dom (ImmFold.mapFuncM P.flags f₂) f' &&
      let S₂ := DomScope.ofWithDom f₂ S₁.dom
      hPreWith S₂.skel S₂.dom &&
        flagsCheck f₂ f₂.blockMap S₂.defs S₂.dom f₂.tyMap f₂.defMap P.flags

/-- An accepted pair is a refinement at `Rel.eqSubV`, where the calldata fits. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) (hcf : CalldataFits I) : FuncSimV c I f' f := by
  unfold checkFunc at h
  generalize plan f f' = P at h
  simp only [ImmFold.mapFuncM_eq, DomScope.of, DomScope.ofWithDom, Bool.and_eq_true] at h
  obtain ⟨⟨hadd, htw⟩, ⟨hP₁, hA⟩, hP₂, hfl⟩ := h
  have hdom₂ : (mapFunc P.vals P.mid).dom = Steps.domTree P.mid.skel := ImmFold.dom_mapFunc P.vals P.mid
  have hdom₃ : (mapFunc P.flags (mapFunc P.vals P.mid)).dom = Steps.domTree P.mid.skel :=
    (ImmFold.dom_mapFunc P.flags _).trans hdom₂
  rw [AdceH.checkFuncWithDom_eq hdom₃.symm] at hA
  rw [← hdom₂] at hP₂ hfl
  have hP₂' : hPre (mapFunc P.vals P.mid) = true := hP₂
  have htw' : ∀ v t, P.vals.lookup v = some t → TwinAt P.mid v t := by
    split at htw
    · rename_i hemp
      have hnil : P.vals = [] := List.isEmpty_iff.mp hemp
      intro v t hl; rw [hnil] at hl; cases hl
    · exact twinsBM_sound hP₁ htw
  obtain ⟨R, RW, RZ, hok, hokW, hokZ, hflag⟩ := flagsCheck_sound hP₂' hfl
  have hsim : FuncSimV c I (mapFunc P.flags (mapFunc P.vals P.mid)) (mapFunc P.vals P.mid) :=
    flagSim hP₂' hflag hok hokW hokZ c I hcf (zextT_sound hcf _)
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFunc_sound hA c I hc hg))
    (FuncSimV.trans hsim
      (FuncSimV.trans (twinSim hP₁ htw' c I)
        (FuncSim.ofEqSub (AddFresh.addFresh_sim
          (AddFresh.addOkWithB_sound (fun _ hs => AddFresh.pure_of_arithInst hs) hadd)))))

/-- Soundness of `Cae.checkWitness`. -/
theorem checkWitness_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' mid : HFunc} {vals flags : List (Nat × Operand)} {R RW RZ : Hint}
    (h : checkWitness structs globals f f' mid vals flags R RW RZ = true) (c : H.Ctx)
    (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) :
    FuncSimV c I f' f := by
  unfold checkWitness at h
  simp only [ImmFold.mapFuncM_eq, DomScope.of, DomScope.ofWithDom, Bool.and_eq_true] at h
  obtain ⟨⟨hadd, htw⟩, ⟨hP₁, hA⟩, ⟨⟨hokR, hokW⟩, hokZ⟩, hfl⟩ := h
  have hdom₂ : (mapFunc vals mid).dom = Steps.domTree mid.skel := ImmFold.dom_mapFunc vals mid
  rw [← hdom₂] at hokR hokW hokZ hfl
  have htw' : ∀ v t, vals.lookup v = some t → TwinAt mid v t := by
    split at htw
    · rename_i hemp
      have hnil : vals = [] := List.isEmpty_iff.mp hemp
      intro v t hl; rw [hnil] at hl; cases hl
    · exact twinsBM_sound hP₁ htw
  have hP₂' : hPre (mapFunc vals mid) = true := by
    show hPreWith (mapFunc vals mid).skel (mapFunc vals mid).dom = true
    rw [hdom₂]
    refine MapFuncPre.hPreWith_mapFunc_sameBlock hP₁ fun v o hlk => ?_
    obtain ⟨b, k, blk, s, s', v', τ', p, hb, hs, ⟨ty, o', τ, hsd⟩, -, hs', hsd', -, rfl⟩ := htw' v o hlk
    exact ⟨b, k, MapFuncPre.defsOf_find?_stmt_of_hPreW hP₁ hb hs (by simp [hsd]),
      MapFuncPre.defsOf_find?_stmt_of_hPreW hP₁ hb hs' (by simp [hsd'])⟩
  have hfl_sound := flagsBM_sound hP₂' (flagsBM_of_flagsFast hP₂' hfl)
  have hCovFlags : AliasGen.CoveredW (mapFunc vals mid) (mapFunc vals mid).dom flags := by
    intro v x hlk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h0⟩ := hfl_sound v (.var x) hlk
    cases h0
  have hP₃' := MapFuncPre.hPreWith_mapFunc hP₂' hCovFlags
  have hsim : FuncSimV c I (mapFunc flags (mapFunc vals mid)) (mapFunc vals mid) :=
    flagSim hP₂' hfl_sound
      (hintOkT_of_hintOkWithM_hPre (zextStepM_sound (mapFunc vals mid).tyMap) hP₂' hokR)
      (hintOkT_of_hintOkWithM_hPre wstepM_sound hP₂' hokW)
      (hintOkT_of_hintOkWithM_hPre (wzStepM_sound (mapFunc vals mid).tyMap) hP₂' hokZ)
      c I hcf (zextT_sound hcf _)
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncNoPre_sound hP₃' hA c I hc hg))
    (FuncSimV.trans hsim
      (FuncSimV.trans (twinSim hP₁ htw' c I)
        (FuncSim.ofEqSub (AddFresh.addFresh_sim
          (AddFresh.addOkWithB_sound (fun _ hs => AddFresh.pure_of_arithInst hs) hadd)))))

/-- Witness-parameterized `twinsBM_sound`. -/
theorem twinsBM_soundW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {L : List (Nat × Operand)} (h : twinsBM f.blockMap f.defMap L = true) : ∀ v t, L.lookup v = some t → TwinAt f v t := by
  intro v t hl
  have he := List.all_eq_true.mp h (v, t) (Steps.mem_of_lookup hl)
  cases hdm : f.defMap.find? v with
  | none => simp [hdm] at he
  | some p =>
    obtain ⟨bId, k, s⟩ := p
    cases k with
    | zero => simp [hdm] at he
    | succ k' =>
      simp only [hdm] at he
      cases hbm : f.blockMap.find? bId with
      | none => simp [hbm] at he
      | some blk =>
        simp only [hbm] at he
        cases hs' : blk.body[k']? with
        | none => simp [hs'] at he
        | some s' =>
          simp only [hs'] at he
          obtain ⟨ty, o, τ, p', v', τ', hsd, hp, hsd', hi, ht⟩ := twinOk_spec he
          obtain ⟨blk', hbm', hbId, hs, -⟩ := HFunc.defMap_mem hdm
          have hfb' : f.block? bId = some blk' := hbId ▸ MemLeg.hblock?_of_memW hP hbm'
          have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
          have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
          rw [hbk] at hs
          exact ⟨bId, k', blk, s, s', v', τ', p', hfb, hs, ⟨ty, o, τ, hsd⟩, hp, hs', hsd', hi, ht⟩

/-- Witness-parameterized `TwinAt.locatedDef`. -/
theorem TwinAt.locatedDefW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {L : List (Nat × Operand)} (hW : ∀ v t, L.lookup v = some t → TwinAt f v t) : AliasGen.LocatedDefW f TD L :=
  fun v t hl => by
  obtain ⟨b, k, blk, s, s', v', τ', p, hb, hs, ⟨ty, o, τ, hsd⟩, -, hs', hsd', -, rfl⟩ := hW v t hl
  refine ⟨b, k + 1, blk, s, hb, hs, by simp [hsd], fun _ x hx => ?_⟩
  obtain rfl := Operand.var.inj hx
  exact (domAt_stmt (MemLeg.uniqueDefs_ofW hP) (stmtAt_of_hblock hb hs' (by simp [hsd']))).mpr (.inl ⟨rfl, Nat.lt_succ_self k⟩)

/-- Witness-parameterized `TwinAt.stmt`. -/
theorem TwinAt.stmtW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {v : Nat} {t : Operand} (h : TwinAt f v t) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hv : v ∈ s.dsts.map (·.1)) :
    ∃ k' s' v' τ' p ty o τ, k = k' + 1 ∧ s.dsts = [(v, ty), (o, τ)] ∧ plainOf s.inst = some p ∧ blk.body[k']? = some s' ∧
      s'.dsts = [(v', τ')] ∧ s'.inst = p ∧ t = .var v' := by
  obtain ⟨b₀, k₀, blk₀, s₀, s', v', τ', p, hb₀, hs₀, ⟨ty, o, τ, hsd⟩, hp, hs', hsd', hi, rfl⟩ := h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hb₀ hs₀ (by simp [hsd]) hb hs hv
  exact ⟨k₀, s', v', τ', p, ty, o, τ, rfl, hsd, hp, hs', hsd', hi, rfl⟩

/-- Witness-parameterized `checked_not_call`. -/
theorem checked_not_callW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {v : Nat} {b k b' k' : Nat} {blk blk' : HBlock} {s s' : HStmt} {p : HInst}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hv : v ∈ s.dsts.map (·.1)) (hp : plainOf s.inst = some p)
    (hb' : f.block? b' = some blk') (hs' : blk'.body[k']? = some s') {g : String} {as : List Operand}
    (hsi : s'.inst = .base (.call g as)) (hv' : v ∈ s'.dsts.map (·.1)) : False := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hb hs hv hb' hs' hv'
  rw [hsi] at hp
  simp [plainOf] at hp

/-- Witness-parameterized `twin_hid`. -/
theorem twin_hidW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hW : ∀ v t, L.lookup v = some t → TwinAt f v t) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State}
    {vals : List H.Val} (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) (hst : HStep c I e st s (.ok vals st')) :
    ∀ v t, L.lookup v = some t → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e t = some w := by
  intro v t hl j hj
  obtain ⟨k', s', v', τ', p, ty, o, τ, rfl, hsd, hp, hs', hsd', hi, rfl⟩ := (hW v t hl).stmtW hP hb hs (mem_of_idx hj)
  have hnd := AliasGen.stmt_dsts_nodupW hP hb hs
  rw [hsd] at hnd hj
  obtain rfl : j = 0 := by
    rcases j with _ | _ | j
    · rfl
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hj
      subst hj
      simp at hnd
    · simp at hj
  obtain ⟨_, _, _, _, w, _, _, _, _, hw, hvals, _⟩ := stepInst_checked hp (stepInst_of_checked hp hst)
  have hdom : DomAt f.skel TD b (k' + 1) v' :=
    (domAt_stmt (MemLeg.uniqueDefs_ofW hP) (stmtAt_of_hblock hb hs' (by simp [hsd']))).mpr (.inl ⟨rfl, Nat.lt_succ_self k'⟩)
  have hsupp : pureSupp s' = true := by
    simp only [pureSupp, hsd', hi]
    simp only [plainOf] at hp
    split at hp <;> cases hp <;> rfl
  obtain ⟨-, W, hW', hv⟩ := hd b k' blk s' hb hs' hsupp v' (by simp [hsd']) hdom
  change pureVal c e st s'.inst = some W at hv
  rw [hi] at hv
  have : W = w := Option.some.inj (hv.symm.trans hw)
  subst this
  exact ⟨W, by rw [hvals]; rfl, hW'⟩

/-- Witness-parameterized `twinClient`. -/
def twinClientW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hW : ∀ v t, L.lookup v = some t → TwinAt f v t) :
    AliasGen.ClientVW f TD L c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := DefFacts.DefPointW (pureSpec c) f TD b k e st
  stepOk hb hr hs _ hV hF hst hbv _ hadv :=
    DefFacts.defPointW_succ hP hb hr hs (DefFacts.defPointW_stab hF hV.1 hadv) hbv fun hsupp => by
      obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
      exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩
  stepCall hb hr hs _ hV hF hsi hbv _ hadv _ :=
    DefFacts.defPointW_succ hP hb hr hs (DefFacts.defPointW_stab hF hV.1 hadv) hbv fun hsupp =>
      (pureSpec_not_call hsi hsupp).elim
  hidStep hb hr hs _ _ hF hst hbv :=
    AliasGen.completes_of_idxW hP (TwinAt.locatedDefW hP hW).mix hb hr hs hbv (twin_hidW hP hW hb hs hF hst)
  hidCall hb hr hs _ _ _ hsi hbv := AliasGen.completes_of_idxW hP (TwinAt.locatedDefW hP hW).mix hb hr hs hbv
    fun v t hl _ hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, -, -, -, p, hb₀, hs₀, ⟨ty, o, τ, hsd⟩, hp, -⟩ := hW v t hl
      exact (checked_not_callW hP hb₀ hs₀ (by simp [hsd]) hp hb hs hsi (mem_of_idx hj)).elim
  Pb env st prev _ := DefFacts.DefBlkW (pureSpec c) f TD env st prev
  zero hb hi _ _ hR he := DefFacts.defPointW_zero hP hb hi hR he
  edge hb _ _ _ hF _ := DefFacts.defPointW_edge hb hF
  init _ _ _ := fun _ hp => by cases hp

/-- Witness-parameterized `twinSim`. -/
theorem twinSimW {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hW : ∀ v t, L.lookup v = some t → TwinAt f v t) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_genW hP (TwinAt.locatedDefW hP hW).located ((TwinAt.locatedDefW hP hW).covered hP) (twinClientW hP hW)

/-- Witness-parameterized `FlagAt` using `flagFalseM` at an explicit dominator tree `TD`. -/
def FlagAtW (f : HFunc) (TD : Steps.DomTree) (T : Transfer) (R RW RZ : Hint) (o : Nat) (t : Operand) : Prop :=
  ∃ b k blk s p, f.block? b = some blk ∧ blk.body[k]? = some s ∧ (∃ v ty, s.dsts = [(v, ty), (o, .int 1)]) ∧
    plainOf s.inst = some p ∧
    flagFalseM f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap T R RW (wordZT f) RZ blk k s = true ∧
    t = .imm 1 0

/-- Witness-parameterized `FlagAt.locatedDef`. -/
theorem FlagAtW.locatedDefW {f : HFunc} {TD : Steps.DomTree} {T : Transfer} {R RW RZ : Hint}
    {L : List (Nat × Operand)} (hW : ∀ o t, L.lookup o = some t → FlagAtW f TD T R RW RZ o t) :
    AliasGen.LocatedDefW f TD L := fun o t hl => by
  obtain ⟨b, k, blk, s, p, hb, hs, ⟨v, ty, hsd⟩, -, -, rfl⟩ := hW o t hl
  exact ⟨b, k, blk, s, hb, hs, by simp [hsd], fun _ x hx => by cases hx⟩

/-- Witness-parameterized `flag_hid`. -/
theorem flag_hidW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {T : Transfer}
    {R RW RZ : Hint} {L : List (Nat × Operand)} (hP : hPreWith f.skel TD = true)
    (hW : ∀ o t, L.lookup o = some t → FlagAtW f TD T R RW RZ o t) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} (hF : ClaimsAt T f R RW RZ blk k e st)
    (hG : GuardPointW f TD RW b e st) (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st) (hT : EnvFits c.structs f e)
    (hst : HStep c I e st s (.ok vals st')) :
    ∀ o t, L.lookup o = some t → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some o →
      ∃ w, vals[j]? = some w ∧ H.evalOp e t = some w := by
  intro o t hl j hj
  obtain ⟨b₀, k₀, blk₀, s₀, p, hb₀, hs₀, ⟨v, ty, hsd⟩, hp, hff, rfl⟩ := hW o t hl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hb₀ hs₀ (by simp [hsd]) hb hs (mem_of_idx hj)
  have hnd := AliasGen.stmt_dsts_nodupW hP hb hs
  rw [hsd] at hnd hj
  obtain rfl : j = 1 := by
    rcases j with _ | _ | j
    · simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hj
      subst hj
      simp at hnd
    · rfl
    · simp at hj
  obtain ⟨w, -, hvals⟩ :=
    flagFalseM_soundW hP hb hr hs hF.1 hF.2.1 hF.2.2 hG hd hT hp (stepInst_of_checked hp hst) hff
  exact ⟨.int 1 0, by rw [hvals]; rfl, rfl⟩

/-- Witness-parameterized `ClaimsHid`. -/
structure ClaimsHidW (f : HFunc) (TD : Steps.DomTree) (T : Transfer) (R RW RZ : Hint) (L : List (Nat × Operand))
    (c : H.Ctx) (I : ExecutionEnv) where
  step : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val},
    f.block? b = some blk → (TD.reach.find? b).isSome = true → blk.body[k]? = some s → ClaimsAt T f R RW RZ blk k e st →
    GuardPointW f TD RW b e st → BoundFit e → DefFacts.DefPointW (pureSpec c) f TD b k e st → EnvFits c.structs f e →
    HStep c I e st s (.ok vals st') → H.bindVals c.structs e s.dsts vals = some e₁ → AliasGen.CompletesW f TD L b k s e₁
  call : ∀ {b k : Nat} {blk : HBlock} {s : HStmt} {e e₁ : HEnv} {g : String} {as : List Operand} {vals : List H.Val},
    f.block? b = some blk → (TD.reach.find? b).isSome = true → blk.body[k]? = some s → s.inst = .base (.call g as) →
    H.bindVals c.structs e s.dsts vals = some e₁ → AliasGen.CompletesW f TD L b k s e₁

/-- Witness-parameterized `claimsBody`. -/
def claimsBodyW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {T : Transfer}
    {R RW RZ : Hint} {L : List (Nat × Operand)} (hP : hPreWith f.skel TD = true)
    (hH : ClaimsHidW f TD T R RW RZ L c I) (hcf : CalldataFits I) (hT : TySound T f I) :
    AliasGen.BodyClientVW f TD L c I (AliasGen.SimInv.eqSubV c I) where
  P b k e st := (∀ blk, f.block? b = some blk → ClaimsAt T f R RW RZ blk k e st) ∧ BoundFit e ∧
    DefFacts.DefPointW (pureSpec c) f TD b k e st ∧ EnvFits c.structs f e ∧ GuardPointW f TD RW b e st
  stepOk hb hr hs _ hV hF hst hbv _ hadv := ⟨fun _ hb' => (by
      obtain rfl := Option.some.inj (hb.symm.trans hb')
      obtain ⟨hFi, hFw, hFz⟩ := hF.1 _ hb
      rw [ClaimsAt, factsTakeT_succ hs, factsTakeW_succ hs, factsTakeT_succ (T := wordZT f) hs]
      exact ⟨hT.step hFi hF.2.2.2.1 hst hbv, wstep_wholds hcf hV.1 hFw hst hbv,
        wzStep_wholds hcf hV.1 hFz hF.2.2.2.1 hst hbv⟩),
    hF.2.1.bindVals hbv,
    DefFacts.defPointW_succ hP hb hr hs (DefFacts.defPointW_stab hF.2.2.1 hV.1 hadv) hbv fun hsupp => by
      obtain ⟨w, hw, hv⟩ := (pureSpec c).run hsupp trivial hst
      exact ⟨w, by rw [(pureSpec c).stab hsupp hV.1 hadv]; exact hw, hv⟩,
    EnvFits.bindVals (SccpAlias.declsNodup_of_hPreWith hP)
      (fun _ hd => Cfg.declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd) hF.2.2.2.1 hbv,
    guardPointW_stmt hP hb hr hs hF.2.2.2.2 hV.1 hadv hbv⟩
  stepCall hb hr hs _ hV hF hsi hbv _ hadv _ := ⟨fun _ hb' => (by
      obtain rfl := Option.some.inj (hb.symm.trans hb')
      obtain ⟨hFi, hFw, hFz⟩ := hF.1 _ hb
      rw [ClaimsAt, factsTakeT_succ hs, factsTakeW_succ hs, factsTakeT_succ (T := wordZT f) hs]
      exact ⟨hT.call hFi hsi hbv, wstep_wholds_call hV.1 hadv hFw hsi hbv, wzStep_call hV.1 hadv hFz hsi hbv⟩),
    hF.2.1.bindVals hbv,
    DefFacts.defPointW_succ hP hb hr hs (DefFacts.defPointW_stab hF.2.2.1 hV.1 hadv) hbv fun hsupp =>
      (pureSpec_not_call hsi hsupp).elim,
    EnvFits.bindVals (SccpAlias.declsNodup_of_hPreWith hP)
      (fun _ hd => Cfg.declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd) hF.2.2.2.1 hbv,
    guardPointW_stmt hP hb hr hs hF.2.2.2.2 hV.1 hadv hbv⟩
  hidStep hb hr hs _ _ hF hst hbv := hH.step hb hr hs (hF.1 _ hb) hF.2.2.2.2 hF.2.1 hF.2.2.1 hF.2.2.2.1 hst hbv
  hidCall hb hr hs _ _ _ hsi hbv := hH.call hb hr hs hsi hbv

/-- Witness-parameterized `claimsClient`. -/
def claimsClientW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {T : Transfer}
    {R RW RZ : Hint} {L : List (Nat × Operand)} (hP : hPreWith f.skel TD = true)
    (hH : ClaimsHidW f TD T R RW RZ L c I) (hok : hintOkTW T f TD.reach R = true)
    (hokW : hintOkTW .word f TD.reach RW = true) (hokZ : hintOkTW (wordZT f) f TD.reach RZ = true)
    (hcf : CalldataFits I) (hT : TySound T f I) :
    AliasGen.ClientVW f TD L c I (AliasGen.SimInv.eqSubV c I) where
  toBodyClientVW := claimsBodyW hP hH hcf hT
  Pb env st prev b := RBlkT T f R env prev b ∧ RBlkW f RW env st prev b ∧ RBlkG f RW env st b ∧ BoundFit env ∧
    DefFacts.DefBlkW (pureSpec c) f TD env st prev ∧ EnvFits c.structs f env ∧ RBlkTW (wordZT f) f RZ env st prev b ∧
    GuardBlkW f TD RW env st prev
  zero hb hi _ _ hR he := ⟨fun _ hb' => by
      obtain rfl := Option.some.inj (hb.symm.trans hb')
      exact ⟨KbAlias.holds_enterTW hok hb hi hR.1 he, RangeClientV.holds_enter_wW hokW hb hi hR.2.1 he,
        holds_enter_twW hokZ hb hi hR.2.2.2.2.2.2.1 he⟩,
    hR.2.2.2.1.enter he, DefFacts.defPointW_zero hP hb hi hR.2.2.2.2.1 he,
    EnvFits.enter (SccpAlias.declsNodup_of_hPreWith hP) (List.mem_of_find?_eq_some hb) hR.2.2.2.2.2.1 (by rw [← enter_eq c I]; exact he),
    guardPointW_zero hP hb hi hR.2.2.2.2.2.2.2 (hR.2.2.1 _ hb) he⟩
  edge hb _ _ _ hF ht := ⟨⟨(fun h => by cases h), fun p pb hp hpb => by
      obtain rfl := Option.some.inj hp
      obtain rfl := Option.some.inj (hb.symm.trans hpb)
      exact edgeFacts_holds (hF.1 _ hb).1 ht⟩, ⟨(fun h => by cases h), fun p pb hp hpb => by
      obtain rfl := Option.some.inj hp
      obtain rfl := Option.some.inj (hb.symm.trans hpb)
      exact edgeFacts_wholds (hF.1 _ hb).2.1 ht⟩, fun _ hd => guard_edge hb (hF.1 _ hb).2.1 ht hd, hF.2.1,
    DefFacts.defPointW_edge hb hF.2.2.1, hF.2.2.2.1, ⟨(fun h => by cases h), fun p pb hp hpb => by
      obtain rfl := Option.some.inj hp
      obtain rfl := Option.some.inj (hb.symm.trans hpb)
      exact edgeFacts_wholds (hF.1 _ hb).2.2 ht⟩, fun p hp => by
      obtain rfl := Option.some.inj hp
      exact hF.2.2.2.2⟩
  init hb hp _ := ⟨⟨fun _ => hintOkTW_entry_nil hT.entry hok hb, fun _ _ hp => by cases hp⟩,
    ⟨fun _ => Facts.wholds_mono (wentry_holds _ hp) (hintOkTW_entry hokW hb), fun _ _ hp => by cases hp⟩,
    fun blk' hblk => by
      have hid := List.find?_some hblk
      simp only [beq_iff_eq] at hid
      rw [guardOf_head (by rw [hb, Option.map_some, hid])]
      exact ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h⟩,
    BoundFit.empty.bindVals hp, (fun _ hp => by cases hp), EnvFits.entry (I := I) (SccpAlias.declsNodup_of_hPreWith hP) hp,
    ⟨fun _ => Facts.wholds_mono (wentry_holds _ hp) (hintOkTW_entry hokZ hb), fun _ _ hp => by cases hp⟩,
    fun _ hp => by cases hp⟩

/-- Witness-parameterized `flagHid`. -/
theorem flagHidW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {T : Transfer}
    {R RW RZ : Hint} {L : List (Nat × Operand)} (hP : hPreWith f.skel TD = true)
    (hW : ∀ o t, L.lookup o = some t → FlagAtW f TD T R RW RZ o t) : ClaimsHidW f TD T R RW RZ L c I where
  step hb hr hs hF hG _ hd hT hst hbv :=
    AliasGen.completes_of_idxW hP (FlagAtW.locatedDefW hW).mix hb hr hs hbv (flag_hidW hP hW hb hr hs hF hG hd hT hst)
  call hb hr hs hsi hbv := AliasGen.completes_of_idxW hP (FlagAtW.locatedDefW hW).mix hb hr hs hbv fun o t hl _ hj => by
    obtain ⟨b₀, k₀, blk₀, s₀, p, hb₀, hs₀, ⟨v, ty, hsd⟩, hp, -⟩ := hW o t hl
    exact (checked_not_callW hP hb₀ hs₀ (by simp [hsd]) hp hb hs hsi (mem_of_idx hj)).elim

/-- Witness-parameterized `flagSim`. -/
theorem flagSimW {f : HFunc} {TD : Steps.DomTree} {T : Transfer} {R RW RZ : Hint} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hW : ∀ o t, L.lookup o = some t → FlagAtW f TD T R RW RZ o t)
    (hok : hintOkTW T f TD.reach R = true) (hokW : hintOkTW .word f TD.reach RW = true)
    (hokZ : hintOkTW (wordZT f) f TD.reach RZ = true) (c : H.Ctx)
    (I : ExecutionEnv) (hcf : CalldataFits I) (hT : TySound T f I) : FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_genW hP (FlagAtW.locatedDefW hW).located ((FlagAtW.locatedDefW hW).covered hP)
    (claimsClientW hP (flagHidW hP hW) hok hokW hokZ hcf hT)

/-- Witness-parameterized `flagsWalk_sound`. -/
private theorem flagsWalkW_sound {f : HFunc} {TD : Steps.DomTree} {R RW RZ : Hint} {blk : HBlock}
    {atK : Steps.NatMap (List (Nat × Operand))} {maxK : Nat} :
    ∀ {k : Nat} {ss : List HStmt} {FM FWM FZM : RangeH.FactsM},
      blk.body.drop k = ss →
      FM.Equiv none (factsTakeT (zextT f) R blk k) →
      FWM.Equiv none (factsTakeW RW blk k) →
      FZM.Equiv none (factsTakeT (wordZT f) RZ blk k) →
      flagsWalk f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap RW blk atK maxK k ss FM FWM FZM = true →
      ∀ {k' : Nat} {s : HStmt} {qs : List (Nat × Operand)} {q : Nat × Operand},
        k ≤ k' → k' ≤ maxK → blk.body[k']? = some s → atK.find? k' = some qs → q ∈ qs →
        (q.2 == .imm 1 0 &&
          (match s.dsts with | [_, (o, .int 1)] => o == q.1 | _ => false) &&
          (plainOf s.inst).isSome &&
          flagFalseM f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap (zextT f) R RW (wordZT f) RZ blk k' s) = true
  | k, [], FM, FWM, FZM, hdrop, _, _, _, _, k', s, _, _, hk, _, hget, _, _ => by
    have hle : blk.body.length ≤ k := List.drop_eq_nil_iff.mp hdrop
    have hlt : k' < blk.body.length := (List.getElem?_eq_some_iff.mp hget).1
    omega
  | k, s₀ :: ss, FM, FWM, FZM, hdrop, h1, h2, h3, hw, k', s, qs, q, hk, hmax, hget, hat, hq => by
    have hnot : ¬ (maxK < k) := by omega
    unfold flagsWalk at hw
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at hw
    obtain ⟨hhere, hrest⟩ := hw
    have hk0 : blk.body[k]? = some s₀ := by
      have h1' := List.getElem?_drop (xs := blk.body) (i := k) (j := 0)
      rw [hdrop, Nat.add_zero] at h1'
      simpa using h1'.symm
    by_cases heq : k' = k
    · rw [heq] at hget hat
      rw [hk0] at hget
      obtain rfl := Option.some.inj hget
      rw [hat] at hhere
      have hq' := List.all_eq_true.mp hhere q hq
      rw [heq]
      rwa [flagFalseFM_eq_M f (zextT f) R RW (wordZT f) RZ blk k s₀ h1 h2 h3] at hq'
    · have hdrop' : blk.body.drop (k + 1) = ss := by
        have hlt := (List.getElem?_eq_some_iff.mp hk0).1
        have := List.drop_eq_getElem_cons hlt
        have hs0 : blk.body[k]'hlt = s₀ := by
          have h := List.getElem?_eq_getElem hlt
          rw [hk0] at h
          exact Option.some.inj h.symm
        rw [hs0, hdrop] at this
        exact (List.cons.inj this).2.symm
      have h1' : (zextStepM f.tyMap none FM s₀).Equiv none (factsTakeT (zextT f) R blk (k + 1)) := by
        rw [factsTakeT_succ hk0]
        exact zextStepM_sound f.tyMap none FM _ s₀ h1
      have h2' : (wstepM none FWM s₀).Equiv none (factsTakeW RW blk (k + 1)) := by
        rw [factsTakeW_succ hk0]
        exact wstepM_sound none FWM _ s₀ h2
      have h3' : (wzStepM f.tyMap none FZM s₀).Equiv none (factsTakeT (wordZT f) RZ blk (k + 1)) := by
        rw [factsTakeT_succ hk0]
        exact wzStepM_sound f.tyMap none FZM _ s₀ h3
      exact flagsWalkW_sound hdrop' h1' h2' h3' hrest (by omega) hmax hget hat hq

/-- Witness-parameterized `flagsBM_sound`. -/
theorem flagsBM_soundW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {T : Transfer} {R RW RZ : Hint} {L : List (Nat × Operand)}
    (h : flagsBM f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap T R RW (wordZT f) RZ L = true) :
    ∀ o t, L.lookup o = some t → FlagAtW f TD T R RW RZ o t := by
  intro o t hl
  have hm := Steps.mem_of_lookup hl
  have h1 := List.all_eq_true.mp h (o, t) hm
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  obtain ⟨rfl, hd⟩ := h1
  cases hdm : f.defMap.find? o with
  | none => simp [hdm] at hd
  | some p =>
    obtain ⟨bId, k, s⟩ := p
    simp only [hdm] at hd
    cases hbm : f.blockMap.find? bId with
    | none => simp [hbm] at hd
    | some blk =>
      simp only [hbm, Bool.and_eq_true] at hd
      obtain ⟨⟨hdst, hp⟩, hf⟩ := hd
      obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp hp
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ MemLeg.hblock?_of_memW hP hbm'
      have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
      rw [hbk] at hs'
      refine ⟨bId, k, blk, s, p', hfb, hs', ?_, hp', hf, rfl⟩
      split at hdst
      · rename_i d o' hsd
        simp only [beq_iff_eq] at hdst
        subst hdst
        exact ⟨d.1, d.2, hsd⟩
      · cases hdst

/-- Witness-parameterized `flagsBM_of_flagsFast`. -/
theorem flagsBM_of_flagsFastW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {R RW RZ : Hint} {L : List (Nat × Operand)}
    (h : flagsFast f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap R RW RZ L = true) :
    flagsBM f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap (zextT f) R RW (wordZT f) RZ L = true := by
  unfold flagsFast at h
  cases hg : groupFlags f.defMap L with
  | none => rw [hg] at h; cases h
  | some p =>
    obtain ⟨bIds, byBlk⟩ := p
    rw [hg] at h
    dsimp only at h
    obtain ⟨hdom, -, hmem⟩ := groupFlags_mem L (fun _ _ _ hf => by simp at hf) hg
    refine List.all_eq_true.mpr fun q hq => ?_
    obtain ⟨bId, k, s, mx, atK, qs, hdm, hby, hle, hat, hqin⟩ := hmem q hq
    have hbIn := hdom bId mx atK hby
    have hblk := List.all_eq_true.mp h bId hbIn
    rw [hby] at hblk
    cases hbm : f.blockMap.find? bId with
    | none => rw [hbm] at hblk; cases hblk
    | some blk =>
      rw [hbm] at hblk
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ MemLeg.hblock?_of_memW hP hbm'
      have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
      rw [hbk] at hs' hbId
      have h1 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList R).find? bId).getD [])).Equiv none
          (factsTakeT (zextT f) R blk 0) := by
        rw [Steps.NatMap.find?_ofList, ← hbId]
        exact RangeH.FactsM.ofList_equiv none (R.get blk.id)
      have h2 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList RW).find? bId).getD [])).Equiv none
          (factsTakeW RW blk 0) := by
        rw [Steps.NatMap.find?_ofList, ← hbId]
        exact RangeH.FactsM.ofList_equiv none (RW.get blk.id)
      have h3 : (RangeH.FactsM.ofList (((Steps.NatMap.ofList RZ).find? bId).getD [])).Equiv none
          (factsTakeT (wordZT f) RZ blk 0) := by
        rw [Steps.NatMap.find?_ofList, ← hbId]
        exact RangeH.FactsM.ofList_equiv none (RZ.get blk.id)
      have hw := flagsWalkW_sound (blk := blk) (List.drop_zero) h1 h2 h3 hblk (Nat.zero_le k) hle hs' hat hqin
      simp only [hdm, hbm, Bool.and_eq_true] at hw ⊢
      exact ⟨hw.1.1.1, ⟨hw.1.1.2, hw.1.2⟩, hw.2⟩

/-- Soundness of `Cae.checkWitnessWithDom`. -/
theorem checkWitnessWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {TD : Steps.DomTree} {f f' mid : HFunc} {vals flags : List (Nat × Operand)} {R RW RZ : Hint}
    (h : checkWitnessWithDom structs globals TD f f' mid vals flags R RW RZ = true) (c : H.Ctx)
    (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) (hcf : CalldataFits I) :
    FuncSimV c I f' f := by
  unfold checkWitnessWithDom at h
  simp only [ImmFold.mapFuncM_eq, DomScope.ofWithDom, Bool.and_eq_true] at h
  obtain ⟨⟨hadd, htw⟩, ⟨hP₁, hA⟩, ⟨⟨hokR, hokW⟩, hokZ⟩, hfl⟩ := h
  have htw' : ∀ v t, vals.lookup v = some t → TwinAt mid v t := by
    split at htw
    · rename_i hemp
      have hnil : vals = [] := List.isEmpty_iff.mp hemp
      intro v t hl; rw [hnil] at hl; cases hl
    · exact twinsBM_soundW hP₁ htw
  have hP₂' : hPreWith (mapFunc vals mid).skel TD = true := by
    refine MapFuncPre.hPreWith_mapFunc_sameBlock hP₁ fun v o hlk => ?_
    obtain ⟨b, k, blk, s, s', v', τ', p, hb, hs, ⟨ty, o', τ, hsd⟩, -, hs', hsd', -, rfl⟩ := htw' v o hlk
    exact ⟨b, k, MapFuncPre.defsOf_find?_stmt_of_hPreW hP₁ hb hs (by simp [hsd]),
      MapFuncPre.defsOf_find?_stmt_of_hPreW hP₁ hb hs' (by simp [hsd'])⟩
  have hfl_sound := flagsBM_soundW hP₂' (flagsBM_of_flagsFastW hP₂' hfl)
  have hCovFlags : AliasGen.CoveredW (mapFunc vals mid) TD flags := by
    intro v x hlk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h0⟩ := hfl_sound v (.var x) hlk
    cases h0
  have hP₃' := MapFuncPre.hPreWith_mapFunc hP₂' hCovFlags
  have hsim : FuncSimV c I (mapFunc flags (mapFunc vals mid)) (mapFunc vals mid) :=
    flagSimW hP₂' hfl_sound
      (hintOkTW_of_hintOkWithM_hPreWith (zextStepM_sound (mapFunc vals mid).tyMap) hP₂' hokR)
      (hintOkTW_of_hintOkWithM_hPreWith wstepM_sound hP₂' hokW)
      (hintOkTW_of_hintOkWithM_hPreWith (wzStepM_sound (mapFunc vals mid).tyMap) hP₂' hokZ)
      c I hcf (zextT_sound hcf _)
  exact FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncNoPre_sound hP₃' hA c I hc hg))
    (FuncSimV.trans hsim
      (FuncSimV.trans (twinSimW hP₁ htw' c I)
        (FuncSim.ofEqSub (AddFresh.addFresh_sim
          (AddFresh.addOkWithB_sound (fun _ hs => AddFresh.pure_of_arithInst hs) hadd)))))

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals f f'

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

/-- The section `S'`, with the functions `pre` put back, is refined by `S'` for the calls whose execution environment satisfies `Q`,
    when the calldata of those calls fits and `secCheckUpdate` accepts `pre`. -/
theorem secCheckUpdate_soundIf {Q : ExecutionEnv → Prop} (hQ : ∀ I, Q I → CalldataFits I) {S' : HSection}
    {pre : List HFunc} (h : secCheckUpdate S' pre = true) : H.SecRefinesIf Q (S'.update pre) S' := by
  refine secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g f' hg => ?_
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
    refine ⟨f, hup, fun I hQI => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl (hQ I hQI)

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'` under the conditions of the
    frame, when `checkUpdate` accepts them. -/
theorem checkUpdate_soundIf (rc ic : ByteArray) {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefinesQ rc ic ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact (ObjRefinesIf.of_secs (secCheckUpdate_soundIf (fun _ hI => hI.1) he.1)
    (secCheckUpdate_soundIf (fun _ hI => hI.1) he.2)).toQ

/-! ## Why a pair is refused (a diagnostic) -/

/-- The first flag `flagFalse` does not decide, as the statement's text. -/
def whyFlag (f : HFunc) (T : Transfer) (R RW RZ : Hint) (L : List (Nat × Operand)) : Option String :=
  L.findSome? fun q => f.blocks.findSome? fun b => b.body.zipIdx.findSome? fun r =>
    match r.1.dsts with
    | [(v, _), (o, .int 1)] =>
      if o == q.1 && !flagFalse f T R RW (wordZT f) RZ b r.2 r.1 then
        some s!"the flag v{o} of the statement of v{v} in block {b.id} is not decided false by the bounds of its operands (by their definitions, the integer claims and the claims about the words), by their signed bounds (`saddo`) nor by a guard: {repr (opsOf r.1.inst)}, {repr ((opsOf r.1.inst).map fun ab => (ivAt f T R RW (wordZT f) RZ b r.2 ab.1, ivAt f T R RW (wordZT f) RZ b r.2 ab.2))}"
      else none
    | _ => none

/-- Why `checkFunc` refuses the pair, as a short reason (nothing is proved about it). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  let P := plan f f'
  let C := claimsOf P
  if !AddFresh.addOkWithB AddFresh.arithInst f P.mid then
    some "the output's plain operations are not fresh statements put before checked statements whose flag it lacks (the blocks differ, or another change)"
  else if !hPre P.mid then some "the input with the plain operations is not in strict SSA form"
  else if !twinsB P.mid P.vals then some "a plain operation is not the checked statement's after it, of the same operands"
  else if !hPre C.f₂ then some "the input with the values renamed to their plain operations is not in strict SSA form"
  else if !hintOkT (zextT C.f₂) C.f₂ C.R then some "the range claims are not inductive"
  else if !flagsB C.f₂ (zextT C.f₂) C.R C.RW C.RZ P.flags then
    (whyFlag C.f₂ (zextT C.f₂) C.R C.RW C.RZ P.flags).getD "a flag the output drops is not of a checked statement with a plain operation"
  else (AdceH.whyFunc structs globals (mapFunc P.flags C.f₂) f').map fun w => s!"checked statements: {w}"

/-- Why `secCheckUpdate` refuses: the first function of `pre` that `S'` lacks or whose pair `whyFunc` refuses, with the reason. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the step"
    | some f' =>
      if decide (f' = f) then none else (whyFunc S'.module.structs S'.module.globals f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate` refuses: the section and the reason. -/
def whyUpdate (h : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h.init init).map ("init", ·)) <|> ((whySec h.runtime runtime).map ("runtime", ·))

end Fe.Sonatina.Stage3.Place.Cae
