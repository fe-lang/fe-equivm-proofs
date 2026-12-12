import Fe.Sonatina.Stage3.Steps.BranchPrune
import Fe.Sonatina.Stage3.Steps.Cae
import Fe.Sonatina.Stage3.Steps.RangeRel

/-!
# The claims of CAE decide a branch (`range_branch_simplify`)

The second way `BranchPrune.checkFuncR` justifies the conditions `BranchPrune.decideOf` reads off a pair, where the integer claims of
the `.int` transfer do not: the claims of `checked_arith_elim` (`Cae.ClaimsAt`: the integer claims of the transfer with the `zext` rule
`Cae.zextT`, seeded by the compiler's record, the claims about the words, and the claims about the words with the `zext` rule), the
guards of the dominating blocks, the definitions of the pure statements and the declared types, carried by `Cae.claimsClient`.  An
entry `v ↦ t` (`WfZ`) is

- a comparison or `is_zero` that the intervals of its operands' words decide (`Cae.ivAt`: the claims and the definitions, `Cae.bnd`),
  an unsigned comparison, `eq` or `ne` (`Iv.decideU`);
- a comparison of a value with itself plus an immediate where these claims exclude the wrap (`RangeRel.decidedRel`);
- a comparison of a value with itself (`selfOf`);
- or the flag of a checked statement that `Cae.flagFalse` says is false (`Cae.FlagAt`), `t = 0.i1`.

`t` is the value.  A call completes no entry, and the claims cross a call as CAE's do: nothing reads a parameter's attributes or a
callee's effects.
-/

namespace Fe.Sonatina.Stage3.Place.BranchPrune

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedDef same_stmt mem_of_idx completes_of_idx)
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem)
open Fe.Sonatina.Stage3.Place.RangeRel (decidedRel decidedRel_sound decidedRel_dsts decidedRel_ne_call)
open Fe.Sonatina.Stage3.Place.DefFacts (DefPoint)
open Fe.Sonatina.Stage3.Place.Gvn (pureSpec)
open Fe.Sonatina.Stage3.Place.Cae (ClaimsAt ClaimsHid FlagAt GuardPoint zextT wordZT ivAt)

/-! ## The entries -/

theorem ivDecided_spec {iv : Operand → Option Iv} {s : HStmt} {v : Nat} {bb : Bool} (h : ivDecided iv s v = some bb) :
    ∃ ty, s.dsts = [(v, ty)] ∧
      ((∃ op a b ia ib, s.inst = .base (.cmp op a b) ∧ iv a = some ia ∧ iv b = some ib ∧ Iv.decideU op ia ib = some bb) ∨
        ∃ a ia, s.inst = .base (.isZero a) ∧ iv a = some ia ∧ Iv.decideU .eq ia (Iv.point 0) = some bb) := by
  rcases s with ⟨ds, i⟩
  unfold ivDecided at h
  simp only at h ⊢
  split at h
  · rename_i v' ty op a b
    split at h
    · rename_i hv
      subst hv
      obtain ⟨ia, hia, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ib, hib, h⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨ty, rfl, .inl ⟨op, a, b, ia, ib, rfl, hia, hib, h⟩⟩
    · cases h
  · rename_i v' ty a
    split at h
    · rename_i hv
      subst hv
      obtain ⟨ia, hia, h⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨ty, rfl, .inr ⟨a, ia, rfl, hia, h⟩⟩
    · cases h
  · cases h

/-- The comparisons `Iv.decideU` decides do not read the width. -/
theorem decideU_eval {op : CmpOp} {a b : Iv} {t : Bool} (h : Iv.decideU op a b = some t) (n x y : Nat) :
    op.eval n x y = op.eval 256 x y := by
  cases op <;> first | rfl | simp [Iv.decideU] at h

/-- A statement whose operands' intervals decide it gives that value, at a point where the claims of CAE, the definitions and the
    declared types hold. -/
theorem ivDecided_sound {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {R RW RZ : Hint} {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} {v : Nat} {bb : Bool}
    (hF : ClaimsAt (zextT f) f R RW RZ blk k e st) (hd : DefPoint (pureSpec c) f b k e st) (hT : EnvFits c.structs f e)
    (hdec : ivDecided (ivAt f (zextT f) R RW (wordZT f) RZ blk k) s v = some bb) (h : HStep c I e st s (.ok vals st')) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  obtain ⟨ty, hsd, hc⟩ := ivDecided_spec hdec
  refine ⟨ty, hsd, ?_⟩
  have hsat {o : Operand} (ho : o ∈ s.inst.args) {X : H.Val} (hX : H.evalOp e o = some X) {i : Iv}
      (hi : ivAt f (zextT f) R RW (wordZT f) RZ blk k o = some i) : i.Sat (st.word X) :=
    Cae.ivAt_sat hP hb hr hF.1 hF.2.1 hF.2.2 hd hT (MemLeg.ops_domAt hP hb hr hs o ho) hX hi
  rcases hc with ⟨op, a, b', ia, ib, hsi, hia, hib, hdu⟩ | ⟨a, ia, hsi, hia, hdu⟩
  · have hi := Gvn.stepInst_of_hstep (by rw [hsi]; rfl) h
    rw [hsi] at hi
    obtain ⟨X, Y, hX, hY, rfl⟩ := RangeH.stepInst_cmp hi
    have hxs := hsat (by rw [hsi]; simp [H.HInst.args, H.HInst.skel, Inst.args]) hX hia
    have hys := hsat (by rw [hsi]; simp [H.HInst.args, H.HInst.skel, Inst.args]) hY hib
    rw [decideU_eval hdu, Iv.decideU_sound hxs hys hdu]
  · have hi := Gvn.stepInst_of_hstep (by rw [hsi]; rfl) h
    rw [hsi] at hi
    obtain ⟨X, hX, rfl⟩ := RangeH.stepInst_isZero hi
    have hxs := hsat (by rw [hsi]; simp [H.HInst.args, H.HInst.skel, Inst.args]) hX hia
    have hz : (st.word X == 0) = bb := Iv.decideU_sound hxs Iv.sat_point hdu
    rw [hz]

theorem selfDecided_spec {s : HStmt} {v : Nat} {bb : Bool} (h : selfDecided s v = some bb) :
    ∃ ty op x, s.dsts = [(v, ty)] ∧ s.inst = .base (.cmp op (.var x) (.var x)) ∧ bb = selfCmp op := by
  obtain ⟨⟨v', w, n⟩, hso, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  split at h
  · rename_i hv
    subst hv
    obtain ⟨ty, hsd⟩ := selfOf_dsts hso
    obtain ⟨op, x, hsi, -, rfl⟩ := selfOf_inst hso
    obtain rfl := Option.some.inj h
    exact ⟨ty, op, x, hsd, hsi, by cases selfCmp op <;> rfl⟩
  · cases h

/-- A comparison of a value with itself gives the value `selfCmp` says. -/
theorem selfDecided_sound {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    {v : Nat} {bb : Bool} (hdec : selfDecided s v = some bb) (h : HStep c I e st s (.ok vals st')) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  obtain ⟨ty, op, x, hsd, hsi, rfl⟩ := selfDecided_spec hdec
  refine ⟨ty, hsd, ?_⟩
  have hi := Gvn.stepInst_of_hstep (by rw [hsi]; rfl) h
  rw [hsi] at hi
  obtain ⟨X, Y, hX, hY, rfl⟩ := RangeH.stepInst_cmp hi
  rw [hX] at hY
  obtain rfl := Option.some.inj hY
  rw [cmpEval_self]

/-- The value of the comparison `v` that statement `s` (statement `k` of `blk`) makes, decided at the claims of CAE `R`, `RW`, `RZ`: by
    the intervals of its operands' words (`ivDecided`, `Cae.ivAt`), by one operand the other plus an immediate where the claims exclude
    the wrap (`RangeRel.decidedRel`), or a value against itself (`selfDecided`). -/
def decidedZ (f : HFunc) (R RW RZ : Hint) (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat) : Option Bool :=
  ((ivDecided (ivAt f (zextT f) R RW (wordZT f) RZ blk k) s v).or
    (decidedRel f (factsTakeT (zextT f) R blk k) (factsTakeW RW blk k) s v)).or (selfDecided s v)

theorem decidedZ_cases {f : HFunc} {R RW RZ : Hint} {blk : HBlock} {k : Nat} {s : HStmt} {v : Nat} {bb : Bool}
    (h : decidedZ f R RW RZ blk k s v = some bb) :
    ivDecided (ivAt f (zextT f) R RW (wordZT f) RZ blk k) s v = some bb ∨
      decidedRel f (factsTakeT (zextT f) R blk k) (factsTakeW RW blk k) s v = some bb ∨ selfDecided s v = some bb := by
  unfold decidedZ at h
  cases hi : ivDecided (ivAt f (zextT f) R RW (wordZT f) RZ blk k) s v with
  | some b => rw [hi, Option.some_or, Option.some_or] at h; exact .inl h
  | none =>
    rw [hi, Option.none_or] at h
    cases hr : decidedRel f (factsTakeT (zextT f) R blk k) (factsTakeW RW blk k) s v with
    | some b => rw [hr, Option.some_or] at h; exact .inr (.inl h)
    | none => rw [hr, Option.none_or] at h; exact .inr (.inr h)

/-- A statement `decidedZ` decides makes a comparison or an `is_zero`, of one result `v`. -/
theorem decidedZ_spec {f : HFunc} {R RW RZ : Hint} {blk : HBlock} {k : Nat} {s : HStmt} {v : Nat} {bb : Bool}
    (h : decidedZ f R RW RZ blk k s v = some bb) :
    ∃ ty, s.dsts = [(v, ty)] ∧ ((∃ op a b, s.inst = .base (.cmp op a b)) ∨ ∃ a, s.inst = .base (.isZero a)) := by
  rcases decidedZ_cases h with h | h | h
  · obtain ⟨ty, hsd, ⟨op, a, b, -, -, hsi, -⟩ | ⟨a, -, hsi, -⟩⟩ := ivDecided_spec h
    · exact ⟨ty, hsd, .inl ⟨op, a, b, hsi⟩⟩
    · exact ⟨ty, hsd, .inr ⟨a, hsi⟩⟩
  · obtain ⟨ty, op, p, q, hsd, hsi, -⟩ := decidedRel_dsts h
    exact ⟨ty, hsd, .inl ⟨op, _, _, hsi⟩⟩
  · obtain ⟨ty, op, x, hsd, hsi, -⟩ := selfDecided_spec h
    exact ⟨ty, hsd, .inl ⟨op, _, _, hsi⟩⟩

/-- A statement `decidedZ` decides gives that value, at a point where the claims of CAE, the definitions, the fit of the environment
    and the declared types hold. -/
theorem decidedZ_sound {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {R RW RZ : Hint} {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} {v : Nat} {bb : Bool}
    (hF : ClaimsAt (zextT f) f R RW RZ blk k e st) (hd : DefPoint (pureSpec c) f b k e st) (hE : BoundFit e)
    (hT : EnvFits c.structs f e) (hdec : decidedZ f R RW RZ blk k s v = some bb) (h : HStep c I e st s (.ok vals st')) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  rcases decidedZ_cases hdec with hdec | hdec | hdec
  · exact ivDecided_sound hP hb hr hs hF hd hT hdec h
  · exact decidedRel_sound hP hb hr hs hd hF.1 hF.2.1 hE hdec h
  · exact selfDecided_sound hdec h

/-- An entry `v ↦ t` of `L` at the claims of CAE `R`, `RW`, `RZ`: the statement of `f` that defines `v` makes a comparison `decidedZ`
    decides, and `t` is its value; or `v` is the flag of a checked statement that `Cae.flagFalse` says is false, and `t` is `0.i1`
    (`Cae.FlagAt`). -/
def WfZ (f : HFunc) (R RW RZ : Hint) (L : List (Nat × Operand)) : Prop :=
  ∀ v t, L.lookup v = some t → (∃ b k blk s bb, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    decidedZ f R RW RZ blk k s v = some bb ∧ t = .imm 1 (if bb then 1 else 0)) ∨ FlagAt f (zextT f) R RW RZ v t

/-- `decidedZ` using precomputed maps. -/
def decidedZM (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) (T TZ : Transfer) (R RW RZ : Hint)
    (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat) : Option Bool :=
  ((ivDecided (Cae.ivAtM tys dm T R RW TZ RZ blk k) s v).or
    (RangeRel.decidedRelM dm (factsTakeT T R blk k) (factsTakeW RW blk k) s v)).or (selfDecided s v)

theorem decidedZM_eq (f : HFunc) (R RW RZ : Hint) (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat) :
    decidedZM f.tyMap f.defMap (zextT f) (wordZT f) R RW RZ blk k s v = decidedZ f R RW RZ blk k s v := by
  have hiv : Cae.ivAtM f.tyMap f.defMap (zextT f) R RW (wordZT f) RZ blk k =
      ivAt f (zextT f) R RW (wordZT f) RZ blk k :=
    funext fun o => Cae.ivAtM_eq f (zextT f) R RW (wordZT f) RZ blk k o
  simp only [decidedZM, decidedZ, hiv, RangeRel.decidedRelM_eq]

/-- `WfZ` as a check using precomputed maps. -/
def wfZBM (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (TD : Steps.DomTree)
    (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) (T TZ : Transfer) (R RW RZ : Hint)
    (L : List (Nat × Operand)) : Bool :=
  L.all fun p =>
    match dm.find? p.1 with
    | some (bId, k, s) => match bm.find? bId with
      | some blk =>
        (s.dsts.map (·.1) == [p.1] &&
          match decidedZM tys dm T TZ R RW RZ blk k s p.1 with
          | some bb => p.2 == .imm 1 (if bb then 1 else 0)
          | none => false) ||
        (p.2 == .imm 1 0 &&
          (match s.dsts with
            | [_, (o, .int 1)] => o == p.1
            | _ => false) && (Cae.plainOf s.inst).isSome && Cae.flagFalseM f bm D TD tys dm T R RW TZ RZ blk k s)
      | none => false
    | none => false

theorem wfZ_of_wfZBM {f : HFunc} {R RW RZ : Hint} (hP : hPre f = true) {L : List (Nat × Operand)}
    (h : wfZBM f f.blockMap (Steps.defsOf f.skel) f.dom f.tyMap f.defMap (zextT f) (wordZT f) R RW RZ L = true) :
    WfZ f R RW RZ L := by
  intro v t hl
  have hp := List.all_eq_true.mp h (v, t) (Steps.mem_of_lookup hl)
  cases hdm : f.defMap.find? v with
  | none => simp [hdm] at hp
  | some q =>
    obtain ⟨bId, k, s⟩ := q
    simp only [hdm] at hp
    cases hbm : f.blockMap.find? bId with
    | none => simp [hbm] at hp
    | some blk =>
      simp only [hbm] at hp
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ hblock?_of_mem hP hbm'
      have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
      rw [hbk] at hs'
      rcases Bool.or_eq_true_iff.mp hp with he | he
      · left
        simp only [Bool.and_eq_true, decidedZM_eq] at he
        obtain ⟨-, he⟩ := he
        cases hd : decidedZ f R RW RZ blk k s v with
        | none => simp [hd] at he
        | some bb =>
          simp only [hd, beq_iff_eq] at he
          exact ⟨bId, k, blk, s, bb, hfb, hs', hd, he⟩
      · right
        simp only [Bool.and_eq_true, beq_iff_eq, Cae.flagFalseM_eq] at he
        obtain ⟨⟨⟨rfl, hdst⟩, hp'⟩, hf⟩ := he
        obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.mp hp'
        refine ⟨bId, k, blk, s, p', hfb, hs', ?_, hp', hf, rfl⟩
        split at hdst
        · rename_i d o' hsd
          simp only [beq_iff_eq] at hdst
          subst hdst
          exact ⟨d.1, d.2, hsd⟩
        · cases hdst

/-- `WfZ` as a check.  Only the statement that defines the value is tried, as in `wfRB`; a flag is checked by `Cae.flagsB`. -/
def wfZB (f : HFunc) (R RW RZ : Hint) (L : List (Nat × Operand)) : Bool :=
  let S := DomScope.of f
  let tys := f.tyMap
  wfZBM f f.blockMap S.defs S.dom tys f.defMap ⟨Cae.zextStep tys, fun _ => []⟩ ⟨Cae.wzStep tys, wentry⟩ R RW RZ L

theorem wfZ_of_wfZB {f : HFunc} {R RW RZ : Hint} (hP : hPre f = true) {L : List (Nat × Operand)}
    (h : wfZB f R RW RZ L = true) : WfZ f R RW RZ L :=
  wfZ_of_wfZBM hP h

theorem decidedZFM_eq {t1 t2 t3 : Option Nat} {FM FWM FZM : RangeH.FactsM}
    (f : HFunc) (R RW RZ : Hint) (blk : HBlock) (k : Nat) (s : HStmt) (v : Nat)
    (h1 : FM.Equiv t1 (factsTakeT (zextT f) R blk k))
    (h2 : FWM.Equiv t2 (factsTakeW RW blk k))
    (h3 : FZM.Equiv t3 (factsTakeT (wordZT f) RZ blk k)) :
    decidedZFM f.tyMap f.defMap FM FWM FZM s v = decidedZ f R RW RZ blk k s v := by
  have hiv : Cae.ivAtFM f.tyMap f.defMap FM FWM FZM = ivAt f (zextT f) R RW (wordZT f) RZ blk k :=
    funext fun o => Cae.ivAtFM_eq f (zextT f) R RW (wordZT f) RZ blk k h1 h2 h3 o
  unfold decidedZFM decidedZ
  rw [hiv, RangeRel.decidedRelFM_eq h1 h2]
  cases ivDecided (ivAt f (zextT f) R RW (wordZT f) RZ blk k) s v with
  | some b => rfl
  | none =>
    cases decidedRel f (factsTakeT (zextT f) R blk k) (factsTakeW RW blk k) s v <;> rfl

private theorem wfZWalk_sound {f : HFunc} {R RW RZ : Hint} {blk : HBlock}
    {atK : Steps.NatMap (List (Nat × Operand))} {maxK : Nat} :
    ∀ {k : Nat} {ss : List HStmt} {FM FWM FZM : RangeH.FactsM},
      blk.body.drop k = ss →
      FM.Equiv none (factsTakeT (zextT f) R blk k) →
      FWM.Equiv none (factsTakeW RW blk k) →
      FZM.Equiv none (factsTakeT (wordZT f) RZ blk k) →
      wfZWalk f f.blockMap (Steps.defsOf f.skel) f.dom f.tyMap f.defMap RW blk atK maxK k ss FM FWM FZM = true →
      ∀ {k' : Nat} {s : HStmt} {qs : List (Nat × Operand)} {p : Nat × Operand},
        k ≤ k' → k' ≤ maxK → blk.body[k']? = some s → atK.find? k' = some qs → p ∈ qs →
        ((s.dsts.map (·.1) == [p.1] &&
          match decidedZ f R RW RZ blk k' s p.1 with
          | some bb => p.2 == .imm 1 (if bb then 1 else 0)
          | none => false) ||
        (p.2 == .imm 1 0 &&
          (match s.dsts with | [_, (o, .int 1)] => o == p.1 | _ => false) &&
          (Cae.plainOf s.inst).isSome &&
          Cae.flagFalse f (zextT f) R RW (wordZT f) RZ blk k' s)) = true
  | k, [], FM, FWM, FZM, hdrop, _, _, _, _, k', s, _, _, hk, _, hget, _, _ => by
    have hle : blk.body.length ≤ k := List.drop_eq_nil_iff.mp hdrop
    have hlt : k' < blk.body.length := (List.getElem?_eq_some_iff.mp hget).1
    omega
  | k, s₀ :: ss, FM, FWM, FZM, hdrop, h1, h2, h3, hw, k', s, qs, p, hk, hmax, hget, hat, hp => by
    have hnot : ¬ (maxK < k) := by omega
    unfold wfZWalk at hw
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
      have hp' := List.all_eq_true.mp hhere p hp
      rw [heq]
      rw [decidedZFM_eq f R RW RZ blk k s₀ p.1 h1 h2 h3,
          Cae.flagFalseFM_eq f (zextT f) R RW (wordZT f) RZ blk k s₀ h1 h2 h3] at hp'
      exact hp'
    · have hdrop' : blk.body.drop (k + 1) = ss := by
        have hlt := (List.getElem?_eq_some_iff.mp hk0).1
        have := List.drop_eq_getElem_cons hlt
        have hs0 : blk.body[k]'hlt = s₀ := by
          have h := List.getElem?_eq_getElem hlt
          rw [hk0] at h
          exact Option.some.inj h.symm
        rw [hs0, hdrop] at this
        exact (List.cons.inj this).2.symm
      have h1' : (Cae.zextStepM f.tyMap none FM s₀).Equiv none (factsTakeT (zextT f) R blk (k + 1)) := by
        rw [factsTakeT_succ hk0]
        exact Cae.zextStepM_sound f.tyMap none FM _ s₀ h1
      have h2' : (wstepM none FWM s₀).Equiv none (factsTakeW RW blk (k + 1)) := by
        rw [factsTakeW_succ hk0]
        exact wstepM_sound none FWM _ s₀ h2
      have h3' : (Cae.wzStepM f.tyMap none FZM s₀).Equiv none (factsTakeT (wordZT f) RZ blk (k + 1)) := by
        rw [factsTakeT_succ hk0]
        exact Cae.wzStepM_sound f.tyMap none FZM _ s₀ h3
      exact wfZWalk_sound hdrop' h1' h2' h3' hrest (by omega) hmax hget hat hp

theorem wfZBM_of_wfZFast {f : HFunc} (hP : hPre f = true) {R RW RZ : Hint} {L : List (Nat × Operand)}
    (h : wfZFast f f.blockMap (Steps.defsOf f.skel) f.dom f.tyMap f.defMap R RW RZ L = true) :
    wfZBM f f.blockMap (Steps.defsOf f.skel) f.dom f.tyMap f.defMap (zextT f) (wordZT f) R RW RZ L = true := by
  unfold wfZFast at h
  cases hg : Cae.groupFlags f.defMap L with
  | none => rw [hg] at h; cases h
  | some p =>
    obtain ⟨bIds, byBlk⟩ := p
    rw [hg] at h
    dsimp only at h
    obtain ⟨hdom, -, hmem⟩ := Cae.groupFlags_mem L (fun _ _ _ hf => by simp at hf) hg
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
      have hw := wfZWalk_sound (blk := blk) (List.drop_zero) h1 h2 h3 hblk (Nat.zero_le k) hle hs' hat hqin
      simpa only [hdm, hbm, decidedZM_eq, Cae.flagFalseM_eq] using hw

theorem wfZ_of_wfZFast {f : HFunc} (hP : hPre f = true) {R RW RZ : Hint} {L : List (Nat × Operand)}
    (h : wfZFast f f.blockMap (Steps.defsOf f.skel) f.dom f.tyMap f.defMap R RW RZ L = true) :
    WfZ f R RW RZ L :=
  wfZ_of_wfZBM hP (wfZBM_of_wfZFast hP h)

/-- What `AliasGen` needs of an entry: `v` is a result of its statement. -/
theorem WfZ.locatedDef {f : HFunc} {R RW RZ : Hint} {L : List (Nat × Operand)} (hW : WfZ f R RW RZ L) : LocatedDef f L :=
  fun v t hl => by
  rcases hW v t hl with ⟨b, k, blk, s, bb, hb, hs, hd, rfl⟩ | ⟨b, k, blk, s, p, hb, hs, ⟨v', ty, hsd⟩, -, -, rfl⟩
  · obtain ⟨ty, hty, -⟩ := decidedZ_spec hd
    exact ⟨b, k, blk, s, hb, hs, by simp [hty], fun x hx => by cases hx⟩
  · exact ⟨b, k, blk, s, hb, hs, by simp [hsd], fun x hx => by cases hx⟩

/-! ## The run -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {R RW RZ : Hint} {L : List (Nat × Operand)}

/-- The entries are completed by the statements that define them: a comparison gives the value `decidedZ` says, a checked statement
    the flag `0`; a call defines none of them. -/
theorem zHid (hP : hPre f = true) (hW : WfZ f R RW RZ L) : ClaimsHid f (zextT f) R RW RZ L c I where
  step hb hr hs hF hG hE hd hT hst hbv := completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v t hl j hj => by
    rcases hW v t hl with ⟨ba, ka, bk, sv, bb, hbl, hsv, hdec, rfl⟩ | hfl
    · obtain ⟨ty, hty, -⟩ := decidedZ_spec hdec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
      obtain ⟨-, -, rfl⟩ := decidedZ_sound hP hb hr hs hF hd hE hT hdec hst
      obtain rfl : j = 0 := by
        rw [hty] at hj
        cases j with
        | zero => rfl
        | succ j => simp at hj
      exact ⟨.int 1 (if bb then 1 else 0), rfl, rfl⟩
    · refine Cae.flag_hid (L := [(v, t)]) hP (fun o t' hl' => ?_) hb hr hs hF hG hd hT hst v t (by simp [List.lookup]) j hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (Steps.mem_of_lookup hl'))
      exact hfl
  call hb hr hs hsi hbv := completes_of_idx hP hW.locatedDef.mix hb hr hs hbv fun v t hl _ hj => by
    rcases hW v t hl with ⟨ba, ka, bk, sv, bb, hbl, hsv, hdec, -⟩ | ⟨b₀, k₀, blk₀, s₀, p, hb₀, hs₀, ⟨v', ty, hsd⟩, hp, -⟩
    · obtain ⟨ty, hty, hc⟩ := decidedZ_spec hdec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
      rcases hc with ⟨op, a, b, hc⟩ | ⟨a, hc⟩ <;> rw [hsi] at hc <;> cases hc
    · exact (Cae.checked_not_call hP hb₀ hs₀ (by simp [hsd]) hp hb hs hsi (mem_of_idx hj)).elim

/-- The aliases substituted: the same behaviour at the relation that carries pointer validity, where the claims of CAE are inductive
    and the calldata fits. -/
theorem zSim (hP : hPre f = true) (hW : WfZ f R RW RZ L) (hok : hintOkT (zextT f) f R = true) (hokW : hintOkW f RW = true)
    (hokZ : hintOkT (wordZT f) f RZ = true) (c : H.Ctx) (I : ExecutionEnv) (hcf : CalldataFits I) :
    FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_gen hP hW.locatedDef.located (hW.locatedDef.covered hP)
    (Cae.claimsClient hP (zHid hP hW) hok hokW hokZ hcf (Cae.zextT_sound hcf f))

/-- Witness-parameterized `ivDecided_sound`. -/
theorem ivDecided_soundW {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} {v : Nat} {bb : Bool}
    (hF : ClaimsAt (zextT f) f R RW RZ blk k e st) (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st)
    (hT : EnvFits c.structs f e)
    (hdec : ivDecided (ivAt f (zextT f) R RW (wordZT f) RZ blk k) s v = some bb) (h : HStep c I e st s (.ok vals st')) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  obtain ⟨ty, hsd, hc⟩ := ivDecided_spec hdec
  refine ⟨ty, hsd, ?_⟩
  have hsat {o : Operand} (ho : o ∈ s.inst.args) {X : H.Val} (hX : H.evalOp e o = some X) {i : Iv}
      (hi : ivAt f (zextT f) R RW (wordZT f) RZ blk k o = some i) : i.Sat (st.word X) :=
    Cae.ivAt_satW hP hb hr hF.1 hF.2.1 hF.2.2 hd hT (MemLeg.ops_domAtW hP hb hr hs o ho) hX hi
  rcases hc with ⟨op, a, b', ia, ib, hsi, hia, hib, hdu⟩ | ⟨a, ia, hsi, hia, hdu⟩
  · have hi := Gvn.stepInst_of_hstep (by rw [hsi]; rfl) h
    rw [hsi] at hi
    obtain ⟨X, Y, hX, hY, rfl⟩ := RangeH.stepInst_cmp hi
    have hxs := hsat (by rw [hsi]; simp [H.HInst.args, H.HInst.skel, Inst.args]) hX hia
    have hys := hsat (by rw [hsi]; simp [H.HInst.args, H.HInst.skel, Inst.args]) hY hib
    rw [decideU_eval hdu, Iv.decideU_sound hxs hys hdu]
  · have hi := Gvn.stepInst_of_hstep (by rw [hsi]; rfl) h
    rw [hsi] at hi
    obtain ⟨X, hX, rfl⟩ := RangeH.stepInst_isZero hi
    have hxs := hsat (by rw [hsi]; simp [H.HInst.args, H.HInst.skel, Inst.args]) hX hia
    have hz : (st.word X == 0) = bb := Iv.decideU_sound hxs Iv.sat_point hdu
    rw [hz]

/-- Witness-parameterized `decidedZ_sound`. -/
theorem decidedZ_soundW {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} {v : Nat} {bb : Bool}
    (hF : ClaimsAt (zextT f) f R RW RZ blk k e st) (hd : DefFacts.DefPointW (pureSpec c) f TD b k e st)
    (hE : BoundFit e) (hT : EnvFits c.structs f e) (hdec : decidedZ f R RW RZ blk k s v = some bb)
    (h : HStep c I e st s (.ok vals st')) :
    ∃ ty, s.dsts = [(v, ty)] ∧ vals = [.int 1 (if bb then 1 else 0)] := by
  rcases decidedZ_cases hdec with hdec | hdec | hdec
  · exact ivDecided_soundW hP hb hr hs hF hd hT hdec h
  · exact RangeRel.decidedRel_soundW hP hb hr hs hd hF.1 hF.2.1 hE hdec h
  · exact selfDecided_sound hdec h

/-- Witness-parameterized `WfZ` using an explicit validated dominator tree `TD`. -/
def WfZW (f : HFunc) (TD : Steps.DomTree) (R RW RZ : Hint) (L : List (Nat × Operand)) : Prop :=
  ∀ v t, L.lookup v = some t → (∃ b k blk s bb, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    decidedZ f R RW RZ blk k s v = some bb ∧ t = .imm 1 (if bb then 1 else 0)) ∨ Cae.FlagAtW f TD (zextT f) R RW RZ v t

/-- Witness-parameterized `wfZ_of_wfZBM`. -/
theorem wfZW_of_wfZBM {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    (h : wfZBM f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap (zextT f) (wordZT f) R RW RZ L = true) :
    WfZW f TD R RW RZ L := by
  intro v t hl
  have hp := List.all_eq_true.mp h (v, t) (Steps.mem_of_lookup hl)
  cases hdm : f.defMap.find? v with
  | none => simp [hdm] at hp
  | some q =>
    obtain ⟨bId, k, s⟩ := q
    simp only [hdm] at hp
    cases hbm : f.blockMap.find? bId with
    | none => simp [hbm] at hp
    | some blk =>
      simp only [hbm] at hp
      obtain ⟨blk', hbm', hbId, hs', -⟩ := HFunc.defMap_mem hdm
      have hfb' : f.block? bId = some blk' := hbId ▸ MemLeg.hblock?_of_memW hP hbm'
      have hfb : f.block? bId = some blk := HFunc.blockMap_find? f bId ▸ hbm
      have hbk : blk' = blk := Option.some.inj (hfb'.symm.trans hfb)
      rw [hbk] at hs'
      rcases Bool.or_eq_true_iff.mp hp with he | he
      · left
        simp only [Bool.and_eq_true, decidedZM_eq] at he
        obtain ⟨-, he⟩ := he
        cases hd : decidedZ f R RW RZ blk k s v with
        | none => simp [hd] at he
        | some bb =>
          simp only [hd, beq_iff_eq] at he
          exact ⟨bId, k, blk, s, bb, hfb, hs', hd, he⟩
      · right
        simp only [Bool.and_eq_true, beq_iff_eq] at he
        obtain ⟨⟨⟨rfl, hdst⟩, hp'⟩, hff⟩ := he
        obtain ⟨p, hp''⟩ := Option.isSome_iff_exists.mp hp'
        refine ⟨bId, k, blk, s, p, hfb, hs', ?_, hp'', hff, rfl⟩
        split at hdst
        · rename_i d o hsd
          simp only [beq_iff_eq] at hdst
          subst hdst
          exact ⟨d.1, d.2, hsd⟩
        · cases hdst

/-- Witness-parameterized `wfZWalk_sound`. -/
private theorem wfZWalkW_sound {f : HFunc} {TD : Steps.DomTree} {R RW RZ : Hint} {blk : HBlock}
    {atK : Steps.NatMap (List (Nat × Operand))} {maxK : Nat} :
    ∀ {k : Nat} {ss : List HStmt} {FM FWM FZM : RangeH.FactsM},
      blk.body.drop k = ss →
      FM.Equiv none (factsTakeT (zextT f) R blk k) →
      FWM.Equiv none (factsTakeW RW blk k) →
      FZM.Equiv none (factsTakeT (wordZT f) RZ blk k) →
      wfZWalk f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap RW blk atK maxK k ss FM FWM FZM = true →
      ∀ {k' : Nat} {s : HStmt} {qs : List (Nat × Operand)} {q : Nat × Operand},
        k ≤ k' → k' ≤ maxK → blk.body[k']? = some s → atK.find? k' = some qs → q ∈ qs →
        ((s.dsts.map (·.1) == [q.1] &&
            match decidedZ f R RW RZ blk k' s q.1 with
            | some bb => q.2 == .imm 1 (if bb then 1 else 0)
            | none => false) ||
          (q.2 == .imm 1 0 &&
            (match s.dsts with | [_, (o, .int 1)] => o == q.1 | _ => false) &&
            (Cae.plainOf s.inst).isSome &&
            Cae.flagFalseM f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap (zextT f) R RW (wordZT f) RZ blk k' s)) = true
  | k, [], FM, FWM, FZM, hdrop, _, _, _, _, k', s, _, _, hk, _, hget, _, _ => by
    have hle : blk.body.length ≤ k := List.drop_eq_nil_iff.mp hdrop
    have hlt : k' < blk.body.length := (List.getElem?_eq_some_iff.mp hget).1
    omega
  | k, s₀ :: ss, FM, FWM, FZM, hdrop, h1, h2, h3, hw, k', s, qs, q, hk, hmax, hget, hat, hq => by
    have hnot : ¬ (maxK < k) := by omega
    unfold wfZWalk at hw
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
      rwa [decidedZFM_eq f R RW RZ blk k s₀ q.1 h1 h2 h3,
        Cae.flagFalseFM_eq_M f (zextT f) R RW (wordZT f) RZ blk k s₀ h1 h2 h3] at hq'
    · have hdrop' : blk.body.drop (k + 1) = ss := by
        have hlt := (List.getElem?_eq_some_iff.mp hk0).1
        have := List.drop_eq_getElem_cons hlt
        have hs0 : blk.body[k]'hlt = s₀ := by
          have h := List.getElem?_eq_getElem hlt
          rw [hk0] at h
          exact Option.some.inj h.symm
        rw [hs0, hdrop] at this
        exact (List.cons.inj this).2.symm
      have h1' : (Cae.zextStepM f.tyMap none FM s₀).Equiv none (factsTakeT (zextT f) R blk (k + 1)) := by
        rw [factsTakeT_succ hk0]
        exact Cae.zextStepM_sound f.tyMap none FM _ s₀ h1
      have h2' : (wstepM none FWM s₀).Equiv none (factsTakeW RW blk (k + 1)) := by
        rw [factsTakeW_succ hk0]
        exact wstepM_sound none FWM _ s₀ h2
      have h3' : (Cae.wzStepM f.tyMap none FZM s₀).Equiv none (factsTakeT (wordZT f) RZ blk (k + 1)) := by
        rw [factsTakeT_succ hk0]
        exact Cae.wzStepM_sound f.tyMap none FZM _ s₀ h3
      exact wfZWalkW_sound hdrop' h1' h2' h3' hrest (by omega) hmax hget hat hq

/-- Witness-parameterized `wfZBM_of_wfZFast`. -/
theorem wfZBM_of_wfZFastW {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    (h : wfZFast f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap R RW RZ L = true) :
    wfZBM f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap (zextT f) (wordZT f) R RW RZ L = true := by
  unfold wfZFast at h
  cases hg : Cae.groupFlags f.defMap L with
  | none => rw [hg] at h; cases h
  | some p =>
    obtain ⟨bIds, byBlk⟩ := p
    rw [hg] at h
    dsimp only at h
    obtain ⟨hdom, -, hmem⟩ := Cae.groupFlags_mem L (fun _ _ _ hf => by simp at hf) hg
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
      have hw := wfZWalkW_sound (blk := blk) (List.drop_zero) h1 h2 h3 hblk (Nat.zero_le k) hle hs' hat hqin
      simpa only [hdm, hbm, decidedZM_eq] using hw

/-- Witness-parameterized `wfZ_of_wfZFast`. -/
theorem wfZW_of_wfZFast {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    (h : wfZFast f f.blockMap (Steps.defsOf f.skel) TD f.tyMap f.defMap R RW RZ L = true) :
    WfZW f TD R RW RZ L :=
  wfZW_of_wfZBM hP (wfZBM_of_wfZFastW hP h)

/-- Witness-parameterized `WfZ.locatedDef`. -/
theorem WfZW.locatedDefW {TD : Steps.DomTree} (hW : WfZW f TD R RW RZ L) : AliasGen.LocatedDefW f TD L :=
  fun v t hl => by
  rcases hW v t hl with ⟨b, k, blk, s, bb, hb, hs, hd, rfl⟩ | ⟨b, k, blk, s, p, hb, hs, ⟨v', ty, hsd⟩, -, -, rfl⟩
  · obtain ⟨ty, hty, -⟩ := decidedZ_spec hd
    exact ⟨b, k, blk, s, hb, hs, by simp [hty], fun _ x hx => by cases hx⟩
  · exact ⟨b, k, blk, s, hb, hs, by simp [hsd], fun _ x hx => by cases hx⟩

/-- Witness-parameterized `zHid`. -/
theorem zHidW {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true) (hW : WfZW f TD R RW RZ L) :
    Cae.ClaimsHidW f TD (zextT f) R RW RZ L c I where
  step hb hr hs hF hG hE hd hT hst hbv := AliasGen.completes_of_idxW hP hW.locatedDefW.mix hb hr hs hbv fun v t hl j hj => by
    rcases hW v t hl with ⟨ba, ka, bk, sv, bb, hbl, hsv, hdec, rfl⟩ | hfl
    · obtain ⟨ty, hty, -⟩ := decidedZ_spec hdec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
      obtain ⟨-, -, rfl⟩ := decidedZ_soundW hP hb hr hs hF hd hE hT hdec hst
      obtain rfl : j = 0 := by
        rw [hty] at hj
        cases j with
        | zero => rfl
        | succ j => simp at hj
      exact ⟨.int 1 (if bb then 1 else 0), rfl, rfl⟩
    · refine Cae.flag_hidW (L := [(v, t)]) hP (fun o t' hl' => ?_) hb hr hs hF hG hd hT hst v t (by simp [List.lookup]) j hj
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp (Steps.mem_of_lookup hl'))
      exact hfl
  call hb hr hs hsi hbv := AliasGen.completes_of_idxW hP hW.locatedDefW.mix hb hr hs hbv fun v t hl _ hj => by
    rcases hW v t hl with ⟨ba, ka, bk, sv, bb, hbl, hsv, hdec, -⟩ | ⟨b₀, k₀, blk₀, s₀, p, hb₀, hs₀, ⟨v', ty, hsd⟩, hp, -⟩
    · obtain ⟨ty, hty, hc⟩ := decidedZ_spec hdec
      obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hbl hsv (by simp [hty]) hb hs (mem_of_idx hj)
      rcases hc with ⟨op, a, b, hc⟩ | ⟨a, hc⟩ <;> rw [hsi] at hc <;> cases hc
    · exact (Cae.checked_not_callW hP hb₀ hs₀ (by simp [hsd]) hp hb hs hsi (mem_of_idx hj)).elim

/-- Witness-parameterized `zSim`. -/
theorem zSimW {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true) (hW : WfZW f TD R RW RZ L)
    (hok : hintOkTW (zextT f) f TD.reach R = true) (hokW : hintOkTW .word f TD.reach RW = true)
    (hokZ : hintOkTW (wordZT f) f TD.reach RZ = true) (c : H.Ctx) (I : ExecutionEnv) (hcf : CalldataFits I) :
    FuncSimV c I (mapFunc L f) f :=
  AliasGen.aliasSimV_genW hP hW.locatedDefW.located (hW.locatedDefW.covered hP)
    (Cae.claimsClientW hP (zHidW hP hW) hok hokW hokZ hcf (Cae.zextT_sound hcf f))

end sim

end Fe.Sonatina.Stage3.Place.BranchPrune
