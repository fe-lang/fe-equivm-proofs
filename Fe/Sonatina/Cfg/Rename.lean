import Fe.Sonatina.Cfg.InjH

/-!
# Renaming operands: the output's environment pulled back (`s3/s11a`)

A pass that renames values (S11a, `keccak_words`: each hash's result `vR` becomes the digest
`vD`) writes the output's operands through a map `g : Operand → Operand`.  `HInst.mapOps` and
friends apply `g` to every operand of an instruction, terminator or phi.

`stepInst_mapOps` (and `stepTerm_mapOps`, `hstep_mapOps`, `phiVals_mapOps`): an instruction with
renamed operands, in one environment, is the original in another, when the two agree on the
operands (`evalOp e₁ (g o) = evalOp e₂ o`).  They read the environment only through `evalOp`, as
`stepInst_mono` does.

`pullEnv keys ren e'` is the environment of the original names: key `k` is bound to `e'[ren k]`.
`EnvM keys ren ρ e' e` says the output's values, read through `ren`, are related to the input's:
`EnvRel ρ (pullEnv keys ren e') e`, stated by lookup.  With these, an unchanged statement of the
renamed function runs through the existing `hstep_rel` and `hterm_rel` of `InjH.lean`.
-/

namespace Fe.Sonatina.H

open Fe Fe.Sonatina Fe.Sonatina.Steps

/-- The operands an instruction of H reads. -/
def HInst.ops : HInst → List Operand
  | .base i => i.args
  | .gep _ b idxs => b :: idxs
  | .mloadBytes a l => [a, l]
  | .truncNuw a _ => [a]
  | .aggMake _ args => args.filterMap AggArg.operand?
  | .extractConst agg _ => [agg]
  | .enumMake _ _ args => args.filterMap AggArg.operand?
  | .enumTag a | .enumIsVariant a _ | .enumAssertVariant a _ | .enumExtract a _ _ => [a]
  | .enumGetTag _ o | .enumAssertVariantRef _ o _ | .enumProj _ o _ _ => [o]
  | .divOvf _ a b => [a, b]
  | .bswap a => [a]
  | .objAlloc _ => []
  | .objProj _ b idxs => b :: idxs
  | .objIndex _ b i => [b, i]
  | .objLoad _ o => [o]
  | .objStore _ o v => [o, v]
  | .objStoreV _ o v => [o, v]
  | .objMaterializeStack _ o => [o]
  | .constRef _ _ => []
  | .constProj _ b idxs => b :: idxs
  | .constIndex _ b i => [b, i]
  | .constLoad _ r => [r]

/-- The field with `g` applied to its operand, if it has one. -/
def AggArg.mapOp (g : Operand → Operand) : AggArg → AggArg
  | .op o => .op (g o)
  | .zero ty => .zero ty

/-- The instruction with `g` applied to each operand. -/
def HInst.mapOps (g : Operand → Operand) : HInst → HInst
  | .base i => .base (i.mapOps g)
  | .gep ty b idxs => .gep ty (g b) (idxs.map g)
  | .mloadBytes a l => .mloadBytes (g a) (g l)
  | .truncNuw a ty => .truncNuw (g a) ty
  | .aggMake ty args => .aggMake ty (args.map (AggArg.mapOp g))
  | .extractConst agg k => .extractConst (g agg) k
  | .enumMake name variant args => .enumMake name variant (args.map (AggArg.mapOp g))
  | .enumTag a => .enumTag (g a)
  | .enumIsVariant a variant => .enumIsVariant (g a) variant
  | .enumAssertVariant a variant => .enumAssertVariant (g a) variant
  | .enumExtract a variant idx => .enumExtract (g a) variant idx
  | .enumGetTag name o => .enumGetTag name (g o)
  | .enumAssertVariantRef name o variant => .enumAssertVariantRef name (g o) variant
  | .enumProj name o variant idx => .enumProj name (g o) variant idx
  | .divOvf op a b => .divOvf op (g a) (g b)
  | .bswap a => .bswap (g a)
  | .objAlloc ty => .objAlloc ty
  | .objProj ty b idxs => .objProj ty (g b) (idxs.map g)
  | .objIndex ty b i => .objIndex ty (g b) (g i)
  | .objLoad ty o => .objLoad ty (g o)
  | .objStore ty o v => .objStore ty (g o) (g v)
  | .objStoreV ty o v => .objStoreV ty (g o) (g v)
  | .objMaterializeStack ty o => .objMaterializeStack ty (g o)
  | .constRef ty n => .constRef ty n
  | .constProj ty b idxs => .constProj ty (g b) (idxs.map g)
  | .constIndex ty b i => .constIndex ty (g b) (g i)
  | .constLoad ty r => .constLoad ty (g r)

/-- The statement with `g` applied to each operand. -/
def HStmt.mapOps (g : Operand → Operand) (s : HStmt) : HStmt := ⟨s.dsts, s.inst.mapOps g⟩

/-- The operands a terminator of H reads. -/
def HTerm.ops : HTerm → List Operand
  | .base t => t.args
  | .returnCode o l => [o, l]
  | .revertWord s w => [s, w]
  | .returnWord w | .revertBareWord w => [w]

/-- The terminator with `g` applied to each operand. -/
def HTerm.mapOps (g : Operand → Operand) : HTerm → HTerm
  | .base t => .base (t.mapOps g)
  | .returnCode o l => .returnCode (g o) (g l)
  | .revertWord s w => .revertWord (g s) (g w)
  | .returnWord w => .returnWord (g w)
  | .revertBareWord w => .revertBareWord (g w)

/-- The phi with `g` applied to each operand. -/
def mapPhi (g : Operand → Operand) (φ : Phi) : Phi :=
  { φ with incoming := φ.incoming.map fun q => (g q.1, q.2) }

/-- The value ids an operand names. -/
def _root_.Fe.Sonatina.Operand.ids : Operand → List Nat
  | .var x => [x]
  | .imm _ _ => []

end Fe.Sonatina.H

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-! ## Operand maps -/

theorem mapM_agree {β : Type} (f₁ f₂ : Operand → Option β) (g : Operand → Operand) :
    ∀ (l : List Operand), (∀ o ∈ l, f₁ (g o) = f₂ o) → (l.map g).mapM f₁ = l.mapM f₂
  | [], _ => rfl
  | o :: l, h => by
    simp only [List.map_cons, List.mapM_cons, h o (List.mem_cons_self ..),
      mapM_agree f₁ f₂ g l (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]

theorem mapM_map_agree {α γ : Type} (m : α → α) (f₁ f₂ : α → Option γ) :
    ∀ (l : List α), (∀ a ∈ l, f₁ (m a) = f₂ a) → (l.map m).mapM f₁ = l.mapM f₂
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..),
      mapM_map_agree m f₁ f₂ l (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))]

theorem brCases_agree (w : H.Val → Nat) {e₁ e₂ : H.HEnv} (g : Operand → Operand) :
    ∀ (cs : List (Operand × Nat)), (∀ c ∈ cs, H.evalOp e₁ (g c.1) = H.evalOp e₂ c.1) →
      (cs.map fun c => (g c.1, c.2)).mapM (H.caseEval w e₁) = cs.mapM (H.caseEval w e₂)
  | [], _ => rfl
  | (o, b) :: cs, h => by
    simp only [List.map_cons, List.mapM_cons]
    have := h (o, b) (List.mem_cons_self ..)
    simp only [H.caseEval, this]
    rw [brCases_agree w g cs (fun c hc => h c (List.mem_cons_of_mem _ hc))]

/-- An instruction with renamed operands, in an environment, is the original in one that agrees
    on its operands. -/
theorem stepInst_mapOps (c : H.Ctx) (I : ExecutionEnv) (st : H.State) (g : Operand → Operand)
    {e₁ e₂ : H.HEnv} (i : HInst) (h : ∀ o ∈ i.ops, H.evalOp e₁ (g o) = H.evalOp e₂ o) :
    H.stepInst c I e₁ st (i.mapOps g) = H.stepInst c I e₂ st i := by
  cases i with
  | base i =>
    cases i with
    | evm eop args =>
      have hm := mapM_agree _ _ g args (by simpa [HInst.ops, Inst.args] using h)
      simp only [HInst.mapOps, Inst.mapOps, H.stepInst, hm]
    | keccakWords ws =>
      have hm := mapM_agree _ _ g ws (by simpa [HInst.ops, Inst.args] using h)
      simp only [HInst.mapOps, Inst.mapOps, H.stepInst, hm]
    | call f args => simp [HInst.mapOps, Inst.mapOps, H.stepInst]
    | _ => simp_all [H.stepInst, HInst.mapOps, Inst.mapOps, HInst.ops, Inst.args]
  | gep ty b idxs =>
    have hb := h b (by simp [HInst.ops])
    have hm := mapM_agree _ _ g idxs (fun o ho => h o (by simp [HInst.ops, ho]))
    simp only [HInst.mapOps, H.stepInst, hb, hm]
  | mloadBytes a l =>
    have ha := h a (by simp [HInst.ops])
    have hl := h l (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ha, hl]
  | truncNuw a ty =>
    have ha := h a (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ha]
  | aggMake ty args =>
    have hm : (args.map (AggArg.mapOp g)).mapM (H.evalAggArg c e₁) = args.mapM (H.evalAggArg c e₂) :=
      mapM_map_agree _ _ _ args fun a ha => by
        cases a with
        | op o => exact h o (List.mem_filterMap.mpr ⟨.op o, ha, rfl⟩)
        | zero t => rfl
    simp only [HInst.mapOps, H.stepInst, hm]
  | extractConst agg k =>
    have ha := h agg (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ha]
  | enumMake name variant args =>
    have hm : (args.map (AggArg.mapOp g)).mapM (H.evalAggArg c e₁) = args.mapM (H.evalAggArg c e₂) :=
      mapM_map_agree _ _ _ args fun a ha => by
        cases a with
        | op o => exact h o (List.mem_filterMap.mpr ⟨.op o, ha, rfl⟩)
        | zero t => rfl
    simp only [HInst.mapOps, H.stepInst, hm]
  | enumTag a =>
    have ha := h a (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ha]
  | enumIsVariant a variant =>
    have ha := h a (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ha]
  | enumAssertVariant a variant =>
    have ha := h a (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ha]
  | enumExtract a variant idx =>
    have ha := h a (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ha]
  | enumGetTag name o =>
    have ho := h o (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ho]
  | enumAssertVariantRef name o variant =>
    have ho := h o (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ho]
  | enumProj name o variant idx =>
    have ho := h o (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ho]
  | divOvf op a b =>
    have ha := h a (by simp [HInst.ops])
    have hb := h b (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ha, hb]
  | bswap a =>
    have ha := h a (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ha]
  | objAlloc ty => simp [HInst.mapOps, H.stepInst]
  | objProj ty b idxs =>
    have hb := h b (by simp [HInst.ops])
    have hm := mapM_agree _ _ g idxs (fun o ho => h o (by simp [HInst.ops, ho]))
    simp only [HInst.mapOps, H.stepInst, hb, hm]
  | objIndex ty b i =>
    have hb := h b (by simp [HInst.ops])
    have hi := h i (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, hb, hi]
  | objLoad ty o =>
    have ho := h o (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ho]
  | objStore ty o v =>
    have ho := h o (by simp [HInst.ops])
    have hv := h v (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ho, hv]
  | objStoreV ty o v =>
    have ho := h o (by simp [HInst.ops])
    have hv := h v (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ho, hv]
  | objMaterializeStack ty o =>
    have ho := h o (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, ho]
  | constRef ty n => simp [HInst.mapOps, H.stepInst]
  | constProj ty b idxs =>
    have hb := h b (by simp [HInst.ops])
    have hm := mapM_agree _ _ g idxs (fun o ho => h o (by simp [HInst.ops, ho]))
    simp only [HInst.mapOps, H.stepInst, hb, hm]
  | constIndex ty b i =>
    have hb := h b (by simp [HInst.ops])
    have hi := h i (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, hb, hi]
  | constLoad ty r =>
    have hr := h r (by simp [HInst.ops])
    simp only [HInst.mapOps, H.stepInst, hr]

/-- A terminator with renamed operands, in an environment, is the original in one that agrees on
    its operands. -/
theorem stepTerm_mapOps (I : ExecutionEnv) (st : H.State) (g : Operand → Operand)
    {e₁ e₂ : H.HEnv} (t : HTerm) (h : ∀ o ∈ t.ops, H.evalOp e₁ (g o) = H.evalOp e₂ o) :
    H.stepTerm I e₁ st (t.mapOps g) = H.stepTerm I e₂ st t := by
  cases t with
  | base t =>
    cases t with
    | brTable s d cs =>
      have hs := h s (by simp [HTerm.ops, Term.args])
      have hc := brCases_agree st.word g cs (fun c hc => h c.1 (by
        simp only [HTerm.ops, Term.args, List.mem_cons]
        exact .inr (List.mem_map_of_mem hc)))
      simp only [HTerm.mapOps, Term.mapOps, H.stepTerm, hs, hc]
    | ret vs =>
      have hm := mapM_agree _ _ g vs (by simpa [HTerm.ops, Term.args] using h)
      simp only [HTerm.mapOps, Term.mapOps, H.stepTerm, hm]
    | _ => simp_all [H.stepTerm, HTerm.mapOps, Term.mapOps, HTerm.ops, Term.args]
  | returnCode o l => simp_all [H.stepTerm, HTerm.mapOps, HTerm.ops]
  | revertWord s w => simp_all [H.stepTerm, HTerm.mapOps, HTerm.ops]
  | returnWord w => simp_all [H.stepTerm, HTerm.mapOps, HTerm.ops]
  | revertBareWord w => simp_all [H.stepTerm, HTerm.mapOps, HTerm.ops]

theorem HInst.mapOps_eq_alloca {g : Operand → Operand} {i : HInst} {ty : Ty}
    (h : i.mapOps g = .base (.alloca ty)) : i = .base (.alloca ty) := by
  cases i with
  | base i =>
    cases i with
    | alloca ty' =>
      simp only [HInst.mapOps, Inst.mapOps, HInst.base.injEq, Inst.alloca.injEq] at h
      rw [h]
    | _ => simp [HInst.mapOps, Inst.mapOps] at h
  | _ => simp [HInst.mapOps] at h

theorem HInst.mapOps_eq_malloc {g : Operand → Operand} {i : HInst} {a' : Operand}
    (h : i.mapOps g = .base (.malloc a')) : ∃ a, i = .base (.malloc a) ∧ a' = g a := by
  cases i with
  | base i =>
    cases i with
    | malloc s =>
      simp only [HInst.mapOps, Inst.mapOps, HInst.base.injEq, Inst.malloc.injEq] at h
      exact ⟨s, rfl, h.symm⟩
    | _ => simp [HInst.mapOps, Inst.mapOps] at h
  | _ => simp [HInst.mapOps] at h

theorem HInst.mapOps_eq_objAlloc {g : Operand → Operand} {i : HInst} {ty : Ty}
    (h : i.mapOps g = .objAlloc ty) : i = .objAlloc ty := by
  cases i with
  | base i => cases i <;> simp [HInst.mapOps, Inst.mapOps] at h
  | objAlloc ty' => simpa [HInst.mapOps] using h
  | _ => simp [HInst.mapOps] at h

theorem HInst.mapOps_eq_objStoreV {g : Operand → Operand} {i : HInst} {ty : Ty} {o' v' : Operand}
    (h : i.mapOps g = .objStoreV ty o' v') : ∃ o v, i = .objStoreV ty o v ∧ o' = g o ∧ v' = g v := by
  cases i with
  | base i => cases i <;> simp [HInst.mapOps, Inst.mapOps] at h
  | objStoreV ty' o v =>
    simp only [HInst.mapOps, HInst.objStoreV.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨o, v, rfl, rfl, rfl⟩
  | _ => simp [HInst.mapOps] at h

/-- A statement (not a call) with renamed operands steps as the original in an environment that
    agrees on its operands. -/
theorem hstep_mapOps {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {g : Operand → Operand}
    {e₁ e₂ : H.HEnv} {s : HStmt} {r : SRes H.Val H.State H.Outcome}
    (h : ∀ o ∈ s.inst.ops, H.evalOp e₁ (g o) = H.evalOp e₂ o)
    (hs : HStep c I e₁ st (s.mapOps g) r) : HStep c I e₂ st s r := by
  cases hs with
  | ok hi => exact .ok ((stepInst_mapOps c I st g s.inst h).symm.trans hi)
  | exit hi => exact .exit ((stepInst_mapOps c I st g s.inst h).symm.trans hi)
  | ub hi => exact .ub ((stepInst_mapOps c I st g s.inst h).symm.trans hi)
  | alloca hs hn ha hf =>
    have hs' : s.inst.mapOps g = .base (.alloca _) := hs
    exact .alloca (HInst.mapOps_eq_alloca hs') hn ha hf
  | objAlloc hs hn ha hf =>
    have hs' : s.inst.mapOps g = .objAlloc _ := hs
    exact .objAlloc (HInst.mapOps_eq_objAlloc hs') hn ha hf
  | objStoreEnum hs hx hxs hy hty hn hr hc =>
    have hs' : s.inst.mapOps g = .objStoreV _ _ _ := hs
    obtain ⟨o, v, hi, rfl, rfl⟩ := HInst.mapOps_eq_objStoreV hs'
    refine .objStoreEnum hi ?_ hxs ?_ hty hn hr hc
    · rw [← h o (by simp [hi, HInst.ops])]; exact hx
    · rw [← h v (by simp [hi, HInst.ops])]; exact hy
  | malloc hs hv hsc hbud ha hf =>
    have hs' : s.inst.mapOps g = .base (.malloc _) := hs
    obtain ⟨a, hi, rfl⟩ := HInst.mapOps_eq_malloc hs'
    refine .malloc hi ?_ hsc hbud ha hf
    rw [← h a (by simp [hi, HInst.ops, Inst.args])]
    exact hv
  | exhausted hs hv hsc hbud =>
    have hs' : s.inst.mapOps g = .base (.malloc _) := hs
    obtain ⟨a, hi, rfl⟩ := HInst.mapOps_eq_malloc hs'
    refine .exhausted hi ?_ hsc hbud
    rw [← h a (by simp [hi, HInst.ops, Inst.args])]
    exact hv

/-! ## The values of a block's phis -/

/-- The value a phi takes on entry from `prev`, read in `env`. -/
def phiVal (env : H.HEnv) (prev : Option Nat) (phi : Phi) : Option H.Val := do
  let p ← prev
  let (o, _) ← phi.incoming.find? (·.2 == p)
  H.evalOp env o

/-- The values a block's phis take on entry from `prev`, all read in `env`. -/
def phiVals (env : H.HEnv) (prev : Option Nat) (phis : List Phi) : Option (List H.Val) :=
  phis.mapM (phiVal env prev)

theorem enter_phiVals (structs : List (String × List Ty)) (env : H.HEnv) (prev : Option Nat)
    (b : HBlock) :
    H.enter structs env prev b = (phiVals env prev b.phis).bind fun vals =>
      H.bindVals structs env (b.phis.map fun phi => (phi.dst, phi.ty)) vals := rfl

theorem find_mapPhi (g : Operand → Operand) (inc : List (Operand × Nat)) (p : Nat) :
    (inc.map fun q => (g q.1, q.2)).find? (·.2 == p) =
      (inc.find? (·.2 == p)).map fun q => (g q.1, q.2) := by
  induction inc with
  | nil => rfl
  | cons q inc ih =>
    simp only [List.map_cons, List.find?_cons]
    cases hq : (q.2 == p) <;> simp [ih]

theorem phiVal_mapOps {g : Operand → Operand} {e₁ e₂ : H.HEnv} (prev : Option Nat) {φ : Phi}
    (h : ∀ q ∈ φ.incoming, H.evalOp e₁ (g q.1) = H.evalOp e₂ q.1) :
    phiVal e₁ prev (mapPhi g φ) = phiVal e₂ prev φ := by
  cases prev with
  | none => rfl
  | some p =>
    simp only [phiVal, mapPhi, find_mapPhi]
    rcases hf : φ.incoming.find? (·.2 == p) with _ | q
    · simp [hf]
    · simp [hf, h q (List.mem_of_find?_eq_some hf)]

theorem phiVals_mapOps {g : Operand → Operand} {e₁ e₂ : H.HEnv} (prev : Option Nat) :
    ∀ (phis : List Phi), (∀ φ ∈ phis, ∀ q ∈ φ.incoming, H.evalOp e₁ (g q.1) = H.evalOp e₂ q.1) →
      phiVals e₁ prev (phis.map (mapPhi g)) = phiVals e₂ prev phis
  | [], _ => rfl
  | φ :: phis, h => by
    have hrest := phiVals_mapOps (g := g) prev phis (fun φ' hφ' => h φ' (List.mem_cons_of_mem _ hφ'))
    simp only [phiVals, List.map_cons, List.mapM_cons] at hrest ⊢
    rw [hrest, phiVal_mapOps prev (h φ (List.mem_cons_self ..))]

/-! ## The environment pulled back -/

/-- The output's environment `e` read through `ren` on the keys `keys`: key `k` is bound to the
    output's value of `ren k`. -/
def pullEnv (keys : List Nat) (ren : Nat → Nat) (e : H.HEnv) : H.HEnv :=
  keys.foldl (fun acc k => match e[ren k]? with
    | some v => acc.insert k v
    | none => acc) {}

theorem pullEnv_foldl_get (e : H.HEnv) (ren : Nat → Nat) :
    ∀ (keys : List Nat) (acc : H.HEnv) (k : Nat),
      (keys.foldl (fun acc k => match e[ren k]? with
        | some v => acc.insert k v
        | none => acc) acc)[k]? =
        if k ∈ keys then (match e[ren k]? with | some v => some v | none => acc[k]?)
        else acc[k]?
  | [], acc, k => by simp
  | k₀ :: keys, acc, k => by
    simp only [List.foldl_cons]
    rw [pullEnv_foldl_get e ren keys _ k]
    by_cases hk : k = k₀
    · subst hk
      cases hv : e[ren k]? with
      | none => simp
      | some v => by_cases hm : k ∈ keys <;> simp [hm]
    · by_cases hm : k ∈ keys
      · cases hv : e[ren k]? with
        | none =>
          cases hv₀ : e[ren k₀]? <;> simp [hm, hk, insert_get, Ne.symm hk]
        | some v => simp [hm]
      · cases hv₀ : e[ren k₀]? <;> simp [hm, hk, insert_get, Ne.symm hk]

theorem pullEnv_get (keys : List Nat) (ren : Nat → Nat) (e : H.HEnv) (k : Nat) :
    (pullEnv keys ren e)[k]? = if k ∈ keys then e[ren k]? else none := by
  unfold pullEnv
  rw [pullEnv_foldl_get]
  by_cases hk : k ∈ keys
  · rcases hv : e[ren k]? with _ | v <;> simp [hk]
  · simp [hk]

/-- `ren` applied to the variables of an operand. -/
def renOp (ren : Nat → Nat) : Operand → Operand
  | .var x => .var (ren x)
  | .imm b v => .imm b v

/-- Every variable of the operands is a key. -/
def KeysOps (keys : List Nat) (os : List Operand) : Prop := ∀ o ∈ os, ∀ x ∈ o.ids, x ∈ keys

theorem evalOp_pull {keys : List Nat} {ren : Nat → Nat} {e : H.HEnv} {o : Operand}
    (h : ∀ x ∈ o.ids, x ∈ keys) :
    H.evalOp (pullEnv keys ren e) o = H.evalOp e (renOp ren o) := by
  cases o with
  | var x =>
    simp only [H.evalOp, renOp, pullEnv_get, ite_eq_left (h x (by simp [Operand.ids]))]
  | imm b v => rfl

/-! ## The environment relation -/

/-- The output's environment, read through `ren` at the keys, is related to the input's. -/
def EnvM (keys : List Nat) (ren : Nat → Nat) (ρ : Inj) (e' e : H.HEnv) : Prop :=
  ∀ k ∈ keys, ∀ v', e'[ren k]? = some v' → ∃ v, e[k]? = some v ∧ ValRel ρ v' v

theorem EnvM.pull {keys : List Nat} {ren : Nat → Nat} {ρ : Inj} {e' e : H.HEnv}
    (he : EnvM keys ren ρ e' e) : EnvRel ρ (pullEnv keys ren e') e := by
  intro k v' hk
  rw [pullEnv_get] at hk
  by_cases hm : k ∈ keys
  · rw [ite_eq_left hm] at hk
    exact he k hm v' hk
  · rw [ite_eq_right hm] at hk
    cases hk

theorem EnvM.empty (keys : List Nat) (ren : Nat → Nat) (ρ : Inj) : EnvM keys ren ρ {} {} :=
  fun k _ v' hk => by simp at hk

theorem EnvM.mono {keys : List Nat} {ren : Nat → Nat} {ρ ρ' : Inj} (hle : Inj.le ρ ρ')
    {e' e : H.HEnv} (he : EnvM keys ren ρ e' e) : EnvM keys ren ρ' e' e := fun k hk v' hv => by
  obtain ⟨v, hv, hr⟩ := he k hk v' hv
  exact ⟨v, hv, hr.mono hle⟩

/-- A definition of `d` that the renaming leaves alone: a key, mapped to itself, and the only key
    mapped to it. -/
def Plain (keys : List Nat) (ren : Nat → Nat) (d : Nat) : Prop :=
  d ∈ keys ∧ ren d = d ∧ ∀ k ∈ keys, ren k = d → k = d

theorem EnvM.insert {keys : List Nat} {ren : Nat → Nat} {ρ : Inj} {e' e : H.HEnv}
    (he : EnvM keys ren ρ e' e) {d : Nat} {v' v : H.Val} (hv : ValRel ρ v' v)
    (hd : Plain keys ren d) : EnvM keys ren ρ (e'.insert d v') (e.insert d v) := by
  intro k hk w' hw
  rw [insert_get] at hw
  by_cases hdk : d = ren k
  · rw [ite_eq_left hdk] at hw
    cases hw
    have : k = d := hd.2.2 k hk hdk.symm
    subst this
    exact ⟨v, by rw [insert_get, ite_eq_left rfl], hv⟩
  · rw [ite_eq_right hdk] at hw
    obtain ⟨w, hw2, hr2⟩ := he k hk w' hw
    have hdk' : d ≠ k := fun h => hdk (by rw [← h]; exact hd.2.1.symm)
    exact ⟨w, by rw [insert_get, ite_eq_right hdk']; exact hw2, hr2⟩

theorem foldl_insert_envM {keys : List Nat} {ren : Nat → Nat} {ρ : Inj} {vs' vs : List H.Val}
    (hv : List.Forall₂ (ValRel ρ) vs' vs) :
    ∀ (ds : List (Nat × Ty)) {e' e : H.HEnv}, EnvM keys ren ρ e' e →
      (∀ d ∈ ds, Plain keys ren d.1) →
      EnvM keys ren ρ ((ds.zip vs').foldl (fun env (d, v) => env.insert d.1 v) e')
        ((ds.zip vs).foldl (fun env (d, v) => env.insert d.1 v) e) := by
  induction hv with
  | nil => intro ds e' e he _; cases ds <;> exact he
  | cons h _ ih =>
    intro ds e' e he hds
    cases ds with
    | nil => exact he
    | cons d ds =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      exact ih ds (he.insert h (hds d (List.mem_cons_self ..)))
        (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))

/-- Binding related values to the same declarations, none of which the renaming touches, succeeds
    in the input when it does in the output, and keeps the environments related. -/
theorem EnvM.bindVals {keys : List Nat} {ren : Nat → Nat} {ρ : Inj} {e' e : H.HEnv}
    (structs : List (String × List Ty)) (he : EnvM keys ren ρ e' e) {ds : List (Nat × Ty)}
    {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel ρ) vs' vs)
    (hds : ∀ d ∈ ds, Plain keys ren d.1) {e₁' : H.HEnv}
    (h : H.bindVals structs e' ds vs' = some e₁') :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧ EnvM keys ren ρ e₁' e₁ := by
  unfold H.bindVals at h ⊢
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rw [ite_eq_left]
    · exact ⟨_, rfl, foldl_insert_envM hv ds he hds⟩
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨hc.1.trans hv.length_eq, by rw [← zip_fits_eq structs hv]; exact hc.2⟩
  · cases h

/-! ## The ids of a function -/

/-- Every value id a function names: parameters, phis (values and operands), statements (values
    and operands) and terminators' operands. -/
def _root_.Fe.Sonatina.H.HFunc.ids (f : HFunc) : List Nat :=
  f.params.map (·.1) ++ f.blocks.flatMap fun b =>
    b.phis.flatMap (fun φ => φ.dst :: φ.incoming.flatMap (·.1.ids)) ++
      b.body.flatMap (fun s => s.dsts.map (·.1) ++ s.inst.ops.flatMap Operand.ids) ++
      b.term.ops.flatMap Operand.ids

/-- What `keys` must hold of a block: the ids of its phis and statements, and the variables of
    their operands and of its terminator. -/
structure BlockIn (keys : List Nat) (b : HBlock) : Prop where
  phiDst : ∀ φ ∈ b.phis, φ.dst ∈ keys
  phiOps : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∈ keys
  dsts : ∀ s ∈ b.body, ∀ d ∈ s.dsts, d.1 ∈ keys
  ops : ∀ s ∈ b.body, KeysOps keys s.inst.ops
  term : KeysOps keys b.term.ops

theorem HFunc.blockIn {f : HFunc} {b : HBlock} (hb : b ∈ f.blocks) : BlockIn f.ids b := by
  have hmem : ∀ {x : Nat}, x ∈ (f.blocks.flatMap fun b =>
      b.phis.flatMap (fun φ => φ.dst :: φ.incoming.flatMap (·.1.ids)) ++
        b.body.flatMap (fun s => s.dsts.map (·.1) ++ s.inst.ops.flatMap Operand.ids) ++
        b.term.ops.flatMap Operand.ids) → x ∈ f.ids :=
    fun h => List.mem_append_right _ h
  refine ⟨fun φ hφ => ?_, fun φ hφ q hq x hx => ?_, fun s hs d hd => ?_, fun s hs o ho x hx => ?_,
    fun o ho x hx => ?_⟩
  · apply hmem
    refine List.mem_flatMap.mpr ⟨b, hb, ?_⟩
    simp only [List.mem_append]
    exact .inl (.inl (List.mem_flatMap.mpr ⟨φ, hφ, List.mem_cons_self ..⟩))
  · apply hmem
    refine List.mem_flatMap.mpr ⟨b, hb, ?_⟩
    simp only [List.mem_append]
    refine .inl (.inl (List.mem_flatMap.mpr ⟨φ, hφ, List.mem_cons_of_mem _ ?_⟩))
    exact List.mem_flatMap.mpr ⟨q, hq, hx⟩
  · apply hmem
    refine List.mem_flatMap.mpr ⟨b, hb, ?_⟩
    simp only [List.mem_append]
    exact .inl (.inr (List.mem_flatMap.mpr ⟨s, hs, List.mem_append_left _
      (List.mem_map_of_mem hd)⟩))
  · apply hmem
    refine List.mem_flatMap.mpr ⟨b, hb, ?_⟩
    simp only [List.mem_append]
    exact .inl (.inr (List.mem_flatMap.mpr ⟨s, hs, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨o, ho, hx⟩)⟩))
  · apply hmem
    refine List.mem_flatMap.mpr ⟨b, hb, ?_⟩
    simp only [List.mem_append]
    exact .inr (List.mem_flatMap.mpr ⟨o, ho, hx⟩)

theorem HFunc.param_mem {f : HFunc} {p : Nat × Ty} (hp : p ∈ f.params) : p.1 ∈ f.ids :=
  List.mem_append_left _ (List.mem_map_of_mem hp)

end Fe.Sonatina.Cfg
