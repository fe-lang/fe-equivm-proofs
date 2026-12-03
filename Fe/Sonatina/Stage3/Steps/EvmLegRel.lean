import Fe.Sonatina.Stage3.Steps.EvmLeg
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Conv

/-!
# EVM legalization, core tier: the relation (`s3/s7a`, DESIGN section 2)

The output's value for an input's is `norm v`: a narrow integer widened to 256 bits, everything else
unchanged (a pointer keeps its origin, an aggregate its fields).  `EnvT` says the output's environment,
read through the renaming `ρ`, is the input's with `norm` applied, and that each value of the input fits
the type its variable is declared at (this is what keeps the input from being stuck where the output
goes on).  States are equal.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The output's value for an input's: a narrow integer is the 256-bit integer of the same value. -/
def norm : H.Val → H.Val
  | .int n x => .int (wbits n) x
  | v => v

theorem norm_word (addr : Nat → Nat) (v : H.Val) : (norm v).word addr = v.word addr := by
  cases v <;> simp [norm, H.Val.word]

theorem norm_isScalar (v : H.Val) : (norm v).isScalar = v.isScalar := by cases v <;> rfl

theorem norm_cells (v : H.Val) : (norm v).cells = v.cells := by
  cases v <;> simp [norm, H.Val.cells]

theorem norm_stWord (st : H.State) (v : H.Val) : st.word (norm v) = st.word v := norm_word _ v

theorem norm_range (st : H.State) (v : H.Val) (len : Nat) : st.range (norm v) len = st.range v len := by
  cases v <;> simp [norm, H.State.range]

/-- A value that fits a type the pass does not widen is its own `norm`. -/
theorem norm_eq_of_fits {structs : List (String × List Ty)} {v : H.Val} {τ : Ty}
    (h : v.fitsIn structs τ = true) (hn : narrowTy τ = false) : norm v = v := by
  cases v with
  | int n x =>
    cases τ <;> simp_all [H.Val.fitsIn, norm, wbits, narrowTy, narrow]
  | ptr b o => rfl
  | agg fs => rfl

/-- A narrow value that fits an `iN` is an `iN`, below `2 ^ N`, and its `norm` is the `i256` of it. -/
theorem norm_of_fits_narrow {structs : List (String × List Ty)} {v : H.Val} {N : Nat}
    (hN : narrow N = true) (h : v.fitsIn structs (.int N) = true) : ∃ x, v = .int N x ∧ x < 2 ^ N ∧ norm v = .int (wbits N) x := by
  cases v <;> simp_all [H.Val.fitsIn, norm, wbits, narrow, Ty.fieldTys]

/-- Whether a scalar value fits a scalar type depends on the type's width only. -/
theorem fitsIn_of_bits {structs : List (String × List Ty)} {v : H.Val} {a b : Ty}
    (ha : Ty.value a = true) (hb : Ty.value b = true) (hab : a.bits = b.bits)
    (h : v.fitsIn structs a = true) : v.fitsIn structs b = true := by
  cases a <;> cases b <;> cases v <;>
    simp_all [H.Val.fitsIn, Ty.value, Ty.bits, Ty.fieldTys]

/-- The value fits `legalTy τ` as it fits `τ`, for a type the pass keeps the width of. -/
theorem fitsIn_legal {structs : List (String × List Ty)} {v : H.Val} {τ : Ty}
    (hn : narrowTy τ = false) : v.fitsIn structs (legalTy τ) = v.fitsIn structs τ := by
  cases τ <;> cases v <;> simp_all [H.Val.fitsIn, legalTy, narrowTy, wbits, Ty.fieldTys]

/-- The widening of a value of type `τ` fits `legalTy τ`. -/
theorem fitsIn_norm_legal {structs : List (String × List Ty)} {v : H.Val} {τ : Ty}
    (h : v.fitsIn structs τ = true) : (norm v).fitsIn structs (legalTy τ) = true := by
  by_cases hn : narrowTy τ = true
  · cases τ <;> simp [narrowTy] at hn
    next N =>
      obtain ⟨x, rfl, hx, hv⟩ := norm_of_fits_narrow hn h
      have h256 : x < 2 ^ 256 :=
        Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by
          simp only [narrow, Bool.or_eq_true, beq_iff_eq] at hn; omega))
      simp_all [H.Val.fitsIn, legalTy, norm, wbits]
  · have hn' : narrowTy τ = false := by simpa using hn
    rw [norm_eq_of_fits h hn', fitsIn_legal hn']
    exact h

/-! ## The environments -/

/-- The output's environment, read through the renaming, is the input's widened, and the input's values
    fit the types they are declared at. -/
def EnvT (structs : List (String × List Ty)) (D : List (Nat × Ty)) (ρ : Nat → Nat) (e' e : HEnv) :
    Prop :=
  ∀ x ∈ D.map (·.1), e'[ρ x]? = (e[x]?).map norm ∧
    ∀ v, e[x]? = some v → ∃ τ, D.lookup x = some τ ∧ v.fitsIn structs τ = true

/-- The renaming is one-to-one on the declared values. -/
def RInj (D : List (Nat × Ty)) (ρ : Nat → Nat) : Prop :=
  ∀ x ∈ D.map (·.1), ∀ y ∈ D.map (·.1), ρ x = ρ y → x = y

theorem EnvT.insert {structs D ρ} {e' e : HEnv} (h : EnvT structs D ρ e' e) (hinj : RInj D ρ)
    {d w : Nat} {τ : Ty} {v : H.Val} (hd : D.lookup d = some τ) (hfit : v.fitsIn structs τ = true)
    (hw : ρ d = w) (hdk : d ∈ D.map (·.1)) :
    EnvT structs D ρ (e'.insert w (norm v)) (e.insert d v) := by
  intro x hx
  by_cases hxd : x = d
  · subst hxd
    rw [hw, Cfg.insert_get, Cfg.insert_get]
    refine ⟨by simp, fun v₁ hv₁ => ?_⟩
    simp only [ite_true] at hv₁
    obtain rfl := Option.some.inj hv₁
    exact ⟨τ, hd, hfit⟩
  · have hne : ρ x ≠ w := fun hc => hxd (hinj x hx d hdk (hc.trans hw.symm))
    rw [Cfg.insert_get, Cfg.insert_get]
    have h1 : ¬ w = ρ x := fun hc => hne hc.symm
    have h2 : ¬ d = x := fun hc => hxd hc.symm
    simp only [h1, h2, ite_false]
    exact h x hx

theorem EnvT.insert_tmp {structs D ρ} {e' e : HEnv} (h : EnvT structs D ρ e' e) {w : Nat}
    (hw : ∀ x ∈ D.map (·.1), ρ x ≠ w) (v' : H.Val) : EnvT structs D ρ (e'.insert w v') e := by
  intro x hx
  rw [Cfg.insert_get]
  have : ¬ w = ρ x := fun hc => hw x hx hc.symm
  simp only [this, ite_false]
  exact h x hx

/-- Binding values to declared values: the output's `g z` for the input's `z.2` (`norm z.2`, or the
    value itself where `norm` does not change it). -/
theorem EnvT.bind {structs D ρ} (hinj : RInj D ρ) (g : (Nat × Ty) × H.Val → H.Val) :
    ∀ (zs : List ((Nat × Ty) × H.Val)) {e' e : HEnv}, EnvT structs D ρ e' e →
      (∀ z ∈ zs, g z = norm z.2 ∧ D.lookup z.1.1 = some z.1.2 ∧ z.2.fitsIn structs z.1.2 = true ∧
        ρ z.1.1 = z.1.1 ∧ z.1.1 ∈ D.map (·.1)) →
      EnvT structs D ρ (zs.foldl (fun m z => m.insert z.1.1 (g z)) e')
        (zs.foldl (fun m z => m.insert z.1.1 z.2) e)
  | [], _, _, h, _ => h
  | z :: zs, e', e, h, hz => by
    rw [List.foldl_cons, List.foldl_cons]
    obtain ⟨h0, h1, h2, h3, h4⟩ := hz z (List.mem_cons_self ..)
    rw [h0]
    exact EnvT.bind hinj g zs (h.insert hinj h1 h2 h3 h4)
      (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz'))

/-- The input's binding, from the output's: the output's values are the input's widened, the input's
    fit their declared types, and the declared values are bound where the output binds them. -/
theorem bindVals_input {structs D ρ} (hinj : RInj D ρ) {e' e e₁' : HEnv} {ds : List (Nat × Ty)}
    {vs vs' : List H.Val} (h : EnvT structs D ρ e' e) (hvs : vs' = vs.map norm)
    (hfit : ∀ z ∈ ds.zip vs, z.2.fitsIn structs z.1.2 = true) (hlen : ds.length = vs.length)
    (hd : ∀ d ∈ ds, D.lookup d.1 = some d.2 ∧ ρ d.1 = d.1 ∧ d.1 ∈ D.map (·.1))
    (hb : H.bindVals structs e' (ds.map fun d => (d.1, legalTy d.2)) vs' = some e₁') :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧ EnvT structs D ρ e₁' e₁ := by
  subst hvs
  rw [AdceH.bindVals_iff] at hb
  obtain ⟨-, -, rfl⟩ := hb
  refine ⟨_, (AdceH.bindVals_iff).mpr ⟨hlen, hfit, rfl⟩, ?_⟩
  have hz : (ds.map fun d => (d.1, legalTy d.2)).zip (vs.map norm) =
      (ds.zip vs).map fun z => ((z.1.1, legalTy z.1.2), norm z.2) := by
    rw [List.zip_map]; rfl
  rw [hz, List.foldl_map]
  exact EnvT.bind hinj (fun z => norm z.2) (ds.zip vs) h (fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hd z.1 (List.of_mem_zip (show (z.1, z.2) ∈ ds.zip vs from hz)).1
    exact ⟨rfl, h1, hfit z hz, h2, h3⟩)

/-- Binding values that fit declared types the pass keeps: the output binds the same values. -/
theorem bindVals_plain {structs D ρ} (hinj : RInj D ρ) {e' e e₁' : HEnv} {ds : List (Nat × Ty)}
    {vs : List H.Val} (h : EnvT structs D ρ e' e) (hnn : ∀ d ∈ ds, narrowTy d.2 = false)
    (hd : ∀ d ∈ ds, D.lookup d.1 = some d.2 ∧ ρ d.1 = d.1 ∧ d.1 ∈ D.map (·.1))
    (hb : H.bindVals structs e' (ds.map fun d => (d.1, legalTy d.2)) vs = some e₁') :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧ EnvT structs D ρ e₁' e₁ := by
  have hb' := hb
  rw [AdceH.bindVals_iff] at hb'
  obtain ⟨hl, hf, rfl⟩ := hb'
  have hlen : ds.length = vs.length := by simpa using hl
  have hzz : (ds.map fun d => (d.1, legalTy d.2)).zip vs =
      (ds.zip vs).map fun z => ((z.1.1, legalTy z.1.2), z.2) := by
    rw [List.zip_map_left]; rfl
  have hfit : ∀ z ∈ ds.zip vs, z.2.fitsIn structs z.1.2 = true := by
    intro z hz
    have := hf ((z.1.1, legalTy z.1.2), z.2) (by rw [hzz]; exact List.mem_map_of_mem hz)
    have hn := hnn z.1 (List.of_mem_zip (show (z.1, z.2) ∈ ds.zip vs from hz)).1
    simpa [fitsIn_legal hn] using this
  refine ⟨_, (AdceH.bindVals_iff).mpr ⟨hlen, hfit, rfl⟩, ?_⟩
  rw [hzz, List.foldl_map]
  exact EnvT.bind hinj (fun z => z.2) (ds.zip vs) h (fun z hz => by
    have hm := List.of_mem_zip (show (z.1, z.2) ∈ ds.zip vs from hz)
    obtain ⟨h1, h2, h3⟩ := hd z.1 hm.1
    exact ⟨(norm_eq_of_fits (hfit z hz) (hnn z.1 hm.1)).symm, h1, hfit z hz, h2, h3⟩)

end Fe.Sonatina.Stage3.Place.EvmLeg
