import Fe.Sonatina.Stage3.Steps.EvmLegCls
import Fe.Sonatina.Stage3.Steps.EvmLegOvf
import Fe.Sonatina.Stage3.Steps.EvmLegMul
import Fe.Sonatina.Stage3.Steps.EvmLegAggSim
import Fe.Sonatina.Stage3.Steps.EvmLegNarrow
import Fe.Sonatina.Stage3.Steps.EvmLegBswap
import Fe.Sonatina.Stage3.Steps.EvmLegCode
import Fe.Sonatina.Stage3.Steps.EvmLegCtz
import Fe.Sonatina.Stage3.Steps.EvmLegScmp
import Fe.Sonatina.Stage3.Steps.EvmLegDiv
import Fe.Sonatina.Stage3.Steps.EvmLegLoad
import Fe.Sonatina.Stage3.Steps.EvmLegNuw
import Fe.Sonatina.Stage3.Steps.EvmLegSar
import Fe.Sonatina.Stage3.Steps.EvmLegSgn
import Fe.Sonatina.Stage3.Steps.EvmLegStore

/-!
# EVM legalization, core tier: a body (`s3/s7a`)

`body_sim`: from the output's run of a body the checker accepted, the input's run of the input's
body: its statements in place or as windows, by induction on the input's statements.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The input's run of a body, from the output's. -/
def BodySim {c' c : H.Ctx} {I : ExecutionEnv} (C : CallRel (HLang c I))
    (structs : List (String × List Ty)) (D : List (Nat × Ty)) (ρ : Nat → Nat) (ss : List HStmt)
    (e : HEnv) (st : H.State) (b' : (HLang c' I).BO) : Prop :=
  (∃ x, (HLang c I).Excuse x ∧ ExecBodyO (HLang c I) C e ss st (.halt x)) ∨
  (∃ x, b' = .halt x ∧ ExecBodyO (HLang c I) C e ss st (.halt x)) ∨
  (∃ e'₁ e₁ st₁, b' = .cont e'₁ st₁ ∧ EnvT structs D ρ e'₁ e₁ ∧
    ExecBodyO (HLang c I) C e ss st (.cont e₁ st₁))

theorem StmtSim.body {c' c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)}
    {C : CallRel (HLang c I)}
    {structs : List (String × List Ty)} {D : List (Nat × Ty)} {ρ : Nat → Nat}
    {bnd : List (Nat × Nat)} {s : HStmt} {rest rest' : List HStmt} {e : HEnv} {st : H.State}
    {b' : (HLang c' I).BO} (hss : StmtSim C' C structs D ρ bnd s e st rest' b')
    (ih : ∀ e'₁ e₁ st₁, EnvT structs D ρ e'₁ e₁ → BoundsOk D e₁ (updBounds D bnd s) →
      ExecBodyO (HLang c' I) C' e'₁ rest' st₁ b' → BodySim C structs D ρ rest e₁ st₁ b') :
    BodySim C structs D ρ (s :: rest) e st b' := by
  rcases hss with ⟨x, hx, hh⟩ | ⟨x, rfl, hh⟩ | ⟨e'₁, e₁, st₁, hE₁, hB₁, hcl, hr⟩
  · exact .inl ⟨x, hx, hh rest⟩
  · exact .inr (.inl ⟨x, rfl, hh rest⟩)
  · rcases ih e'₁ e₁ st₁ hE₁ hB₁ hr with ⟨x, hx, hex⟩ | ⟨x, rfl, hex⟩ | ⟨e'₂, e₂, st₂, rfl, hE₂, hex⟩
    · exact .inl ⟨x, hx, hcl rest _ hex⟩
    · exact .inr (.inl ⟨x, rfl, hcl rest _ hex⟩)
    · exact .inr (.inr ⟨e'₂, e₂, st₂, rfl, hE₂, hcl rest _ hex⟩)

/-- The renaming and the temporaries of a function's windows, against its declarations. -/
structure RenOk (D : List (Nat × Ty)) (m : List (Nat × Nat)) (T : List Nat) : Prop where
  inj : RInj D (renId m)
  ren : ∀ p ∈ m, renId m p.1 = p.2
  tmp : ∀ t ∈ T, ∀ x ∈ D.map (·.1), renId m x ≠ t

theorem renId_fix {m : List (Nat × Nat)} {x : Nat} (h : x ∉ m.map (·.1)) : renId m x = x := by
  have : m.lookup x = none := by
    induction m with
    | nil => rfl
    | cons p m ih =>
      obtain ⟨k, v⟩ := p
      simp only [List.map_cons, List.mem_cons, not_or] at h
      have hne : (x == k) = false := by simpa using h.1
      simp only [List.lookup, hne]
      exact ih h.2
  simp [renId, this]

theorem win_zext {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d k : Nat} {x : Operand} {ids : List Nat}
    {body' : List HStmt} (hid : winIds (body'.take 1) = some ids)
    (hmem : body'.take 1 ∈ expectWins bnd ρ (.zext d k x) ids) :
    ∃ d' rest', ids = [d'] ∧ body' = ⟨[(d', .int 256)], .base (if k == 1 then .cast .bitcast (wop ρ x) (.int 256)
      else .bin .or (wop ρ x) (.imm 256 0))⟩ :: rest' := by
  rcases ids with _ | ⟨d', _ | ⟨d'', ids⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨d', body'.drop 1, rfl, ?_⟩
  cases body' with
  | nil => simp at hmem
  | cons w rest' =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hmem
    simp [hmem]

theorem win_trunc256 {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d n : Nat} {x : Operand}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 1) = some ids)
    (hmem : body'.take 1 ∈ expectWins bnd ρ (.trunc d n 256 x) ids) :
    ∃ d' rest', ids = [d'] ∧
      (body' = ⟨[(d', .int 256)], .base (.bin .and (wop ρ x) (.imm 256 (2 ^ n - 1)))⟩ :: rest' ∨
        (fitsLocally bnd x n = true ∧
          body' = ⟨[(d', .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩ :: rest')) := by
  rcases ids with _ | ⟨d', _ | ⟨d2, _ | ⟨d3, ids⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨d', body'.drop 1, rfl, ?_⟩
  cases body' with
  | nil => simp at hmem
  | cons w rest' =>
    simp only [List.take_succ_cons, List.take_zero] at hmem
    by_cases hf : fitsLocally bnd x n = true
    · simp only [hf, if_true, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, List.cons.injEq, and_true] at hmem
      rcases hmem with h | h
      · exact .inl (by simp [h])
      · exact .inr ⟨hf, by simp [h]⟩
    · simp only [hf, if_false, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, List.cons.injEq, and_true] at hmem
      rcases hmem with h | h
      · exact .inl (by simp [h])
      · exact absurd h.1 (by simp)

theorem win_trunc_narrow {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d n k : Nat} {x : Operand}
    {ids : List Nat} {body' : List HStmt} (hk : k ≠ 256) (hid : winIds (body'.take 2) = some ids)
    (hmem : body'.take 2 ∈ expectWins bnd ρ (.trunc d n k x) ids) :
    ∃ e d' rest', ids = [e, d'] ∧
      body' = ⟨[(e, .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩ ::
        ⟨[(d', .int 256)], .base (.bin .and (.var e) (.imm 256 (2 ^ n - 1)))⟩ :: rest' := by
  rcases ids with _ | ⟨e, _ | ⟨d', _ | ⟨d'', ids⟩⟩⟩ <;> simp [expectWins, hk] at hmem
  refine ⟨e, d', body'.drop 2, rfl, ?_⟩
  rcases body' with _ | ⟨w₁, _ | ⟨w₂, rest'⟩⟩ <;> simp at hmem
  simp [hmem]

theorem win_udivo {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d f k : Nat} {a b : Operand}
    {ids : List Nat} {body' : List HStmt}
    (hmem : body'.take 2 ∈ expectWins bnd ρ (.udivo d f k a b) ids) :
    ∃ s' f' rest', ids = [s', f'] ∧
      body' = ⟨[(s', .int 256)], .base (.bin .evmUdiv (wop ρ a) (wop ρ b))⟩ ::
        ⟨[(f', .int 1)], .base (.cmp .eq (wop ρ b) (.imm 256 0))⟩ :: rest' := by
  rcases ids with _ | ⟨s', _ | ⟨f', _ | ⟨d'', ids⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨s', f', body'.drop 2, rfl, ?_⟩
  rcases body' with _ | ⟨w₁, _ | ⟨w₂, rest'⟩⟩ <;> simp at hmem
  simp [hmem]

theorem win_ovfN {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {op : OvfOp} {d f k : Nat}
    {a b : Operand} {ids : List Nat} {body' : List HStmt}
    (hmem : body'.take 3 ∈ expectWins bnd ρ (.ovfN op d f k a b) ids) :
    ∃ r s' f' rest', ids = [r, s', f'] ∧
      body' = ⟨[(r, .int 256)], .base (.bin (ovfBin op) (wop ρ a) (wop ρ b))⟩ ::
        ⟨[(s', .int 256)], .base (.bin .and (.var r) (.imm 256 (2 ^ k - 1)))⟩ ::
        ⟨[(f', .int 1)], .base (ovfFlag op (wop ρ a) (wop ρ b) r s')⟩ :: rest' := by
  rcases ids with _ | ⟨r, _ | ⟨s', _ | ⟨f', _ | ⟨x, ids⟩⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨r, s', f', body'.drop 3, rfl, ?_⟩
  rcases body' with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, rest'⟩⟩⟩ <;> simp at hmem
  simp [hmem]

theorem win_ovf {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {add : Bool} {d f : Nat} {a b : Operand}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 2) = some ids)
    (hmem : body'.take 2 ∈ expectWins bnd ρ (.ovf add d f a b) ids) :
    ∃ s' f' rest', ids = [s', f'] ∧
      body' = ⟨[(s', .int 256)], .base (.bin (if add then .add else .sub) (wop ρ a) (wop ρ b))⟩ ::
        ⟨[(f', .int 1)], .base (.cmp .lt (if add then .var s' else wop ρ a)
          (if add then wop ρ a else wop ρ b))⟩ :: rest' := by
  rcases ids with _ | ⟨s', _ | ⟨f', _ | ⟨d'', ids⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨s', f', body'.drop 2, rfl, ?_⟩
  rcases body' with _ | ⟨w₁, _ | ⟨w₂, rest'⟩⟩ <;> simp at hmem
  simp [hmem]

theorem win_mulo {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d f : Nat} {a b : Operand}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 5) = some ids)
    (hmem : body'.take 5 ∈ expectWins bnd ρ (.mulo d f a b) ids) :
    ∃ r nz q c f' rest', ids = [r, nz, q, c, f'] ∧ body' = mulWin ρ r nz q c f' a b ++ rest' ∧
      body'.drop 5 = rest' := by
  rcases ids with _ | ⟨r, _ | ⟨nz, _ | ⟨q, _ | ⟨c, _ | ⟨f', _ | ⟨z, ids⟩⟩⟩⟩⟩⟩ <;>
    simp [expectWins] at hmem
  refine ⟨r, nz, q, c, f', body'.drop 5, rfl, ?_, rfl⟩
  rw [← hmem]; exact (List.take_append_drop 5 body').symm

theorem win_mulp {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d f : Nat} {x : Operand} {k : Nat}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 3) = some ids)
    (hmem : body'.take 3 ∈ expectWins bnd ρ (.mulp d f x k) ids) :
    ∃ r hi f' rest', ids = [r, hi, f'] ∧ body' = mulpWin ρ r hi f' x k ++ rest' ∧
      body'.drop 3 = rest' := by
  rcases ids with _ | ⟨r, _ | ⟨hi, _ | ⟨f', _ | ⟨z, ids⟩⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨r, hi, f', body'.drop 3, rfl, ?_, rfl⟩
  rw [← hmem]; exact (List.take_append_drop 3 body').symm

theorem win_codeLoad {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d : Nat} {off : Operand}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 1) = some ids)
    (hmem : body'.take 1 ∈ expectWins bnd ρ (.codeLoad d off) ids) :
    ∃ d' rest', ids = [d'] ∧
      body' = ⟨[(d', .int 256)], .base (.evm .codeLoad [wop ρ off])⟩ :: rest' := by
  rcases ids with _ | ⟨d', _ | ⟨d'', ids⟩⟩ <;> simp [expectWins] at hmem
  cases body' with
  | nil => simp at hmem
  | cons w rest' =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hmem
    exact ⟨d', rest', rfl, by simp [hmem]⟩

theorem win_mulpZ {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d f : Nat} {x : Operand} {k : Nat}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 2) = some ids)
    (hmem : body'.take 2 ∈ expectWins bnd ρ (.mulpZ d f x k) ids) :
    ∃ r z rest', ids = [r, z] ∧ body' = mulpZWin ρ r z x k ++ rest' ∧ body'.drop 2 = rest' := by
  rcases ids with _ | ⟨r, _ | ⟨z, _ | ⟨y, ids⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨r, z, body'.drop 2, rfl, ?_, rfl⟩
  rw [← hmem]; exact (List.take_append_drop 2 body').symm

theorem win_ext {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d : Nat} {F : Ty} {a : Operand} {k : Nat}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 1) = some ids)
    (hmem : body'.take 1 ∈ expectWins bnd ρ (.ext d F a k) ids) :
    ∃ rest', ids = [d] ∧ body' = ⟨[(d, legalTy F)], .extractConst (wop ρ a) k⟩ :: rest' := by
  rcases ids with _ | ⟨d', _ | ⟨d'', ids⟩⟩ <;> simp [expectWins] at hmem
  obtain ⟨rfl, hmem⟩ := hmem
  cases body' with
  | nil => simp at hmem
  | cons w rest' =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hmem
    exact ⟨rest', rfl, by simp [hmem]⟩

theorem win_extB {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d : Nat} {a : Operand} {k : Nat}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 2) = some ids)
    (hmem : body'.take 2 ∈ expectWins bnd ρ (.extB d a k) ids) :
    ∃ t d' rest', ids = [t, d'] ∧
      body' = ⟨[(t, .int 256)], .extractConst (wop ρ a) k⟩ ::
        ⟨[(d', .int 1)], .base (.cast .bitcast (.var t) (.int 1))⟩ :: rest' := by
  rcases ids with _ | ⟨t, _ | ⟨d', _ | ⟨d'', ids⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨t, d', body'.drop 2, rfl, ?_⟩
  rcases body' with _ | ⟨w₁, _ | ⟨w₂, rest'⟩⟩ <;> simp at hmem
  simp [hmem]

theorem win_mkAgg {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d : Nat} {ty : Ty}
    {args : List AggArg} {fs : List Ty} {ids : List Nat} {body' : List HStmt}
    (hmem : body'.take (tmpCount args fs + 1) ∈ expectWins bnd ρ (.mkAgg d ty args fs) ids) :
    ids.getLast? = some d ∧
      body' = ((mkParts ρ args fs ids.dropLast).1 ++
        [⟨[(d, legalTy ty)], .aggMake (legalTy ty) (mkParts ρ args fs ids.dropLast).2⟩]) ++
        body'.drop (tmpCount args fs + 1) := by
  simp only [expectWins] at hmem
  split at hmem
  · next hc =>
    simp only [List.mem_singleton] at hmem
    refine ⟨by simpa using hc, ?_⟩
    rw [← hmem]
    exact (List.take_append_drop _ body').symm
  · simp at hmem

theorem win_same {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d : Nat} {τ : Ty} {i : HInst}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 1) = some ids)
    (hmem : body'.take 1 ∈ expectWins bnd ρ (.same d τ i) ids) :
    ∃ rest', ids = [d] ∧ body' = ⟨[(d, legalTy τ)], i.legalize (wop ρ)⟩ :: rest' := by
  rcases ids with _ | ⟨d', _ | ⟨d'', ids⟩⟩ <;> simp [expectWins] at hmem
  obtain ⟨rfl, hmem⟩ := hmem
  cases body' with
  | nil => simp at hmem
  | cons w rest' =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hmem
    exact ⟨rest', rfl, by simp [hmem]⟩

theorem win_loadAgg {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d : Nat} {ty : Ty} {a : Operand}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 1) = some ids)
    (hmem : body'.take 1 ∈ expectWins bnd ρ (.loadAgg d ty a) ids) :
    ∃ rest', ids = [d] ∧
      body' = ⟨[(d, legalTy ty)], .base (.mload (wop ρ a) (legalTy ty))⟩ :: rest' := by
  rcases ids with _ | ⟨d', _ | ⟨d'', ids⟩⟩ <;> simp [expectWins] at hmem
  obtain ⟨rfl, hmem⟩ := hmem
  cases body' with
  | nil => simp at hmem
  | cons w rest' =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hmem
    exact ⟨rest', rfl, by simp [hmem]⟩

theorem win_truncNuw {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d n : Nat} {x : Operand}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 1) = some ids)
    (hmem : body'.take 1 ∈ expectWins bnd ρ (.truncNuw d n x) ids) :
    ∃ d' rest', ids = [d'] ∧
      body' = ⟨[(d', .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩ :: rest' := by
  rcases ids with _ | ⟨d', _ | ⟨d'', ids⟩⟩ <;> simp [expectWins] at hmem
  cases body' with
  | nil => simp at hmem
  | cons w rest' =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hmem
    exact ⟨d', rest', rfl, by simp [hmem]⟩

theorem win_loadB {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d : Nat} {a : Operand}
    {ids : List Nat} {body' : List HStmt}
    (hmem : body'.take 2 ∈ expectWins bnd ρ (.loadB d a) ids) :
    ∃ t d' rest', ids = [t, d'] ∧
      body' = ⟨[(t, .int 256)], .base (.mload (wop ρ a) (.int 256))⟩ ::
        ⟨[(d', .int 1)], .truncNuw (.var t) (.int 1)⟩ :: rest' := by
  rcases ids with _ | ⟨t, _ | ⟨d', _ | ⟨x, ids⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨t, d', body'.drop 2, rfl, ?_⟩
  rcases body' with _ | ⟨w₁, _ | ⟨w₂, rest'⟩⟩ <;> simp at hmem
  simp [hmem]

theorem win_sarN {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d k : Nat} {a b : Operand}
    {ids : List Nat} {body' : List HStmt}
    (hmem : body'.take 4 ∈ expectWins bnd ρ (.arithN d k .sar a b) ids) :
    ∃ t u r d' rest', ids = [t, u, r, d'] ∧
      body' = ⟨[(t, .int 256)], .base (.bin .shl (.imm 256 (256 - k)) (wop ρ b))⟩ ::
        ⟨[(u, .int 256)], .base (.bin .sar (.imm 256 (256 - k)) (.var t))⟩ ::
        ⟨[(r, .int 256)], .base (.bin .sar (wop ρ a) (.var u))⟩ ::
        ⟨[(d', .int 256)], .base (.bin .and (.var r) (.imm 256 (2 ^ k - 1)))⟩ :: rest' := by
  rcases ids with _ | ⟨t, _ | ⟨u, _ | ⟨r, _ | ⟨d', _ | ⟨x, ids⟩⟩⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨t, u, r, d', body'.drop 4, rfl, ?_⟩
  rcases body' with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, _ | ⟨w₄, rest'⟩⟩⟩⟩ <;> simp at hmem
  simp [hmem]

theorem win_bswapN {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d k : Nat} {a : Operand}
    {ids : List Nat} {body' : List HStmt}
    (hmem : body'.take (5 * (bsHalves k).length) ∈ expectWins bnd ρ (.bswapN d k a) ids) :
    ids.length = 5 * (bsHalves k).length ∧ ids.Nodup ∧
      ∃ rest', body' = bsWin k (bsHalves k) (wop ρ a) ids ++ rest' ∧
        body'.drop (5 * (bsHalves k).length) = rest' := by
  simp only [expectWins] at hmem
  split at hmem
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    simp only [List.mem_singleton] at hmem
    refine ⟨hc.1, hc.2, body'.drop (5 * (bsHalves k).length), ?_, rfl⟩
    rw [← hmem, List.take_append_drop]
  · simp at hmem

theorem win_ctzW {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d k : Nat} {a : Operand}
    {ids : List Nat} {body' : List HStmt}
    (hmem : body'.take 5 ∈ expectWins bnd ρ (.ctzW d k a) ids) :
    ∃ i₁ i₂ i₃ i₄ i₅ rest', ids = [i₁, i₂, i₃, i₄, i₅] ∧ [i₁, i₂, i₃, i₄, i₅].Nodup ∧
      body' = ctzWin k (wop ρ a) i₁ i₂ i₃ i₄ i₅ ++ rest' ∧ body'.drop 5 = rest' := by
  rcases ids with _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, _ | ⟨i₄, _ | ⟨i₅, _ | ⟨i₆, ids⟩⟩⟩⟩⟩⟩ <;>
    simp only [expectWins] at hmem <;> try simp at hmem
  obtain ⟨hc, hmem⟩ := hmem
  refine ⟨i₁, i₂, i₃, i₄, i₅, body'.drop 5, rfl, by simpa using hc, ?_, rfl⟩
  rw [← hmem, List.take_append_drop]

theorem win_scmp {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d k : Nat} {op : CmpOp} {a b : Operand}
    {ids : List Nat} {body' : List HStmt} (hop : op = .slt ∨ op = .sgt)
    (hmem : body'.take 5 ∈ expectWins bnd ρ (.scmpN d k op a b) ids) :
    ∃ t₁ u₁ t₂ u₂ d' rest', ids = [t₁, u₁, t₂, u₂, d'] ∧ [t₁, u₁, t₂, u₂, d'].Nodup ∧
      body' = (sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(d', .int 1)], .base (.cmp op (.var u₁) (.var u₂))⟩]) ++ rest' ∧ body'.drop 5 = rest' := by
  rcases hop with rfl | rfl <;>
  · rcases ids with _ | ⟨t₁, _ | ⟨u₁, _ | ⟨t₂, _ | ⟨u₂, _ | ⟨d', _ | ⟨x, ids⟩⟩⟩⟩⟩⟩ <;>
      simp only [expectWins] at hmem <;> try (simp at hmem; done)
    split at hmem
    · next hc =>
      simp only [decide_eq_true_eq] at hc
      simp only [List.mem_singleton] at hmem
      refine ⟨t₁, u₁, t₂, u₂, d', body'.drop 5, rfl, hc, ?_, rfl⟩
      rw [← hmem, List.take_append_drop]
    · simp at hmem

theorem win_scmpz {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d k : Nat} {op : CmpOp} {a b : Operand}
    {ids : List Nat} {body' : List HStmt} (hop : op = .sle ∨ op = .sge)
    (hmem : body'.take 6 ∈ expectWins bnd ρ (.scmpN d k op a b) ids) :
    ∃ t₁ u₁ t₂ u₂ z d' op' rest', ids = [t₁, u₁, t₂, u₂, z, d'] ∧ [t₁, u₁, t₂, u₂, z, d'].Nodup ∧
      ((op = .sge ∧ op' = .slt) ∨ (op = .sle ∧ op' = .sgt)) ∧
      body' = (sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(z, .int 1)], .base (.cmp op' (.var u₁) (.var u₂))⟩,
         ⟨[(d', .int 1)], .base (.isZero (.var z))⟩]) ++ rest' ∧ body'.drop 6 = rest' := by
  rcases hop with rfl | rfl <;>
  · rcases ids with _ | ⟨t₁, _ | ⟨u₁, _ | ⟨t₂, _ | ⟨u₂, _ | ⟨z, _ | ⟨d', _ | ⟨x, ids⟩⟩⟩⟩⟩⟩⟩ <;>
      simp only [expectWins] at hmem <;> try (simp at hmem; done)
    split at hmem
    · next hc =>
      simp only [decide_eq_true_eq] at hc
      simp only [List.mem_singleton] at hmem
      first
        | exact ⟨t₁, u₁, t₂, u₂, z, d', .slt, body'.drop 6, rfl, hc, .inl ⟨rfl, rfl⟩, by
            rw [← hmem, List.take_append_drop], rfl⟩
        | exact ⟨t₁, u₁, t₂, u₂, z, d', .sgt, body'.drop 6, rfl, hc, .inr ⟨rfl, rfl⟩, by
            rw [← hmem, List.take_append_drop], rfl⟩
    · simp at hmem

theorem win_sovfN {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {add : Bool} {d f k : Nat} {a b : Operand}
    {ids : List Nat} {body' : List HStmt}
    (hmem : body'.take 9 ∈ expectWins bnd ρ (.sovfN add d f k a b) ids) :
    ∃ t₁ u₁ t₂ u₂ s' r t₃ u₃ f' rest', ids = [t₁, u₁, t₂, u₂, s', r, t₃, u₃, f'] ∧
      [t₁, u₁, t₂, u₂, s', r, t₃, u₃, f'].Nodup ∧
      body' = (sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(s', .int 256)], .base (.bin (if add then .add else .sub) (.var u₁) (.var u₂))⟩,
         ⟨[(r, .int 256)], .base (.bin .and (.var s') (.imm 256 (2 ^ k - 1)))⟩] ++
        sextWin k (.var r) t₃ u₃ ++
        [⟨[(f', .int 1)], .base (.cmp .ne (.var u₃) (.var s'))⟩]) ++ rest' ∧ body'.drop 9 = rest' := by
  rcases ids with _ | ⟨t₁, _ | ⟨u₁, _ | ⟨t₂, _ | ⟨u₂, _ | ⟨s', _ | ⟨r, _ | ⟨t₃, _ | ⟨u₃, _ | ⟨f', _ | ⟨x, ids⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [expectWins] at hmem <;> try (simp at hmem; done)
  split at hmem
  · next hc =>
    simp only [decide_eq_true_eq] at hc
    simp only [List.mem_singleton] at hmem
    refine ⟨t₁, u₁, t₂, u₂, s', r, t₃, u₃, f', body'.drop 9, rfl, hc, ?_, rfl⟩
    rw [← hmem, List.take_append_drop]
  · simp at hmem

theorem win_sovf {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {add : Bool} {d f : Nat} {a b : Operand}
    {ids : List Nat} {body' : List HStmt}
    (hmem : body'.take 7 ∈ expectWins bnd ρ (.sovf add d f a b) ids) :
    ∃ s' sa sb sr e₀ n f' rest', ids = [s', sa, sb, sr, e₀, n, f'] ∧
      [s', sa, sb, sr, e₀, n, f'].Nodup ∧
      body' = [⟨[(s', .int 256)], .base (.bin (if add then .add else .sub) (wop ρ a) (wop ρ b))⟩,
        ⟨[(sa, .int 1)], .base (.cmp .slt (wop ρ a) (.imm 256 0))⟩,
        ⟨[(sb, .int 1)], .base (.cmp .slt (wop ρ b) (.imm 256 0))⟩,
        ⟨[(sr, .int 1)], .base (.cmp .slt (.var s') (.imm 256 0))⟩,
        ⟨[(e₀, .int 1)], .base (.cmp (if add then .eq else .ne) (.var sa) (.var sb))⟩,
        ⟨[(n, .int 1)], .base (.cmp .ne (.var sr) (.var sa))⟩,
        ⟨[(f', .int 1)], .base (.bin .and (.var e₀) (.var n))⟩] ++ rest' ∧ body'.drop 7 = rest' := by
  rcases ids with _ | ⟨s', _ | ⟨sa, _ | ⟨sb, _ | ⟨sr, _ | ⟨e₀, _ | ⟨n, _ | ⟨f', _ | ⟨x, ids⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [expectWins] at hmem <;> try (simp at hmem; done)
  split at hmem
  · next hc =>
    simp only [decide_eq_true_eq] at hc
    simp only [List.mem_singleton] at hmem
    refine ⟨s', sa, sb, sr, e₀, n, f', body'.drop 7, rfl, hc, ?_, rfl⟩
    rw [← hmem, List.take_append_drop]
  · simp at hmem

theorem win_sdivoN {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d f k : Nat} {a b : Operand}
    {ids : List Nat} {body' : List HStmt}
    (hmem : body'.take 11 ∈ expectWins bnd ρ (.sdivoN d f k a b) ids) :
    ∃ t₁ u₁ t₂ u₂ q r z m n o f' rest', ids = [t₁, u₁, t₂, u₂, q, r, z, m, n, o, f'] ∧
      [t₁, u₁, t₂, u₂, q, r, z, m, n, o, f'].Nodup ∧
      body' = (sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(q, .int 256)], .base (.bin .evmSdiv (.var u₁) (.var u₂))⟩,
         ⟨[(r, .int 256)], .base (.bin .and (.var q) (.imm 256 (2 ^ k - 1)))⟩,
         ⟨[(z, .int 1)], .base (.cmp .eq (wop ρ b) (.imm 256 0))⟩,
         ⟨[(m, .int 1)], .base (.cmp .eq (wop ρ a) (.imm 256 (2 ^ (k - 1))))⟩,
         ⟨[(n, .int 1)], .base (.cmp .eq (wop ρ b) (.imm 256 (2 ^ k - 1)))⟩,
         ⟨[(o, .int 1)], .base (.bin .and (.var m) (.var n))⟩,
         ⟨[(f', .int 1)], .base (.bin .or (.var z) (.var o))⟩]) ++ rest' ∧ body'.drop 11 = rest' := by
  rcases ids with _ | ⟨t₁, _ | ⟨u₁, _ | ⟨t₂, _ | ⟨u₂, _ | ⟨q, _ | ⟨r, _ | ⟨z, _ | ⟨m, _ | ⟨n, _ | ⟨o, _ | ⟨f', _ | ⟨x, ids⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [expectWins] at hmem <;> try (simp at hmem; done)
  split at hmem
  · next hc =>
    simp only [decide_eq_true_eq] at hc
    simp only [List.mem_singleton] at hmem
    refine ⟨t₁, u₁, t₂, u₂, q, r, z, m, n, o, f', body'.drop 11, rfl, hc, ?_, rfl⟩
    rw [← hmem, List.take_append_drop]
  · simp at hmem

theorem win_storeB {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {a x : Operand} {ids : List Nat}
    {body' : List HStmt} (hmem : body'.take 2 ∈ expectWins bnd ρ (.storeB a x) ids) :
    ∃ t z rest', ids = [t, z] ∧
      body' = ⟨[(t, .int 256)], .base (.cast .bitcast (wop ρ x) (.int 256))⟩ ::
        ⟨[], .base (.mstore (wop ρ a) (.var t) (.int 256))⟩ :: rest' := by
  rcases ids with _ | ⟨t, _ | ⟨z, _ | ⟨x', ids⟩⟩⟩ <;> simp [expectWins] at hmem
  refine ⟨t, z, body'.drop 2, rfl, ?_⟩
  rcases body' with _ | ⟨w₁, _ | ⟨w₂, rest'⟩⟩ <;> simp at hmem
  simp [hmem]

theorem win_notN {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d n : Nat} {a : Operand}
    {ids : List Nat} {body' : List HStmt} (hid : winIds (body'.take 1) = some ids)
    (hmem : body'.take 1 ∈ expectWins bnd ρ (.notN d n a) ids) :
    ∃ d' rest', ids = [d'] ∧
      body' = ⟨[(d', .int 256)], .base (.bin .xor (wop ρ a) (.imm 256 (2 ^ n - 1)))⟩ :: rest' := by
  rcases ids with _ | ⟨d', _ | ⟨d'', ids⟩⟩ <;> simp [expectWins] at hmem
  cases body' with
  | nil => simp at hmem
  | cons w rest' =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at hmem
    exact ⟨d', rest', rfl, by simp [hmem]⟩

theorem win_arithN {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d k : Nat} {op : BinOp}
    {a b : Operand} {ids : List Nat} {body' : List HStmt} (hop : op ≠ .sar)
    (hid : winIds (body'.take 2) = some ids)
    (hmem : body'.take 2 ∈ expectWins bnd ρ (.arithN d k op a b) ids) :
    ∃ r d' rest', ids = [r, d'] ∧
      body' = ⟨[(r, .int 256)], .base (.bin op (wop ρ a) (wop ρ b))⟩ ::
        ⟨[(d', .int 256)], .base (.bin .and (.var r) (.imm 256 (2 ^ k - 1)))⟩ :: rest' := by
  rcases ids with _ | ⟨r, _ | ⟨d', _ | ⟨d'', ids⟩⟩⟩ <;> simp [expectWins, hop] at hmem
  refine ⟨r, d', body'.drop 2, rfl, ?_⟩
  rcases body' with _ | ⟨w₁, _ | ⟨w₂, rest'⟩⟩ <;> simp at hmem
  simp [hmem]

theorem win_sext {bnd : List (Nat × Nat)} {ρ : Nat → Nat} {d k m : Nat} {a : Operand}
    {ids : List Nat} {body' : List HStmt}
    (hmem : body'.take (if m == 256 then 2 else 3) ∈ expectWins bnd ρ (.sext d k m a) ids) :
    (m = 256 ∧ ∃ t d' rest', ids = [t, d'] ∧
      body' = ⟨[(t, .int 256)], .base (.bin .shl (.imm 256 (256 - k)) (wop ρ a))⟩ ::
        ⟨[(d', .int 256)], .base (.bin .sar (.imm 256 (256 - k)) (.var t))⟩ :: rest') ∨
    (m ≠ 256 ∧ ∃ t u d' rest', ids = [t, u, d'] ∧
      body' = ⟨[(t, .int 256)], .base (.bin .shl (.imm 256 (256 - k)) (wop ρ a))⟩ ::
        ⟨[(u, .int 256)], .base (.bin .sar (.imm 256 (256 - k)) (.var t))⟩ ::
        ⟨[(d', .int 256)], .base (.bin .and (.var u) (.imm 256 (2 ^ m - 1)))⟩ :: rest') := by
  by_cases hm : m = 256
  · subst hm
    refine .inl ⟨rfl, ?_⟩
    simp only [beq_self_eq_true, if_true] at hmem
    rcases ids with _ | ⟨t, _ | ⟨d', _ | ⟨d'', _ | ⟨d3, ids⟩⟩⟩⟩ <;> simp [expectWins] at hmem
    refine ⟨t, d', body'.drop 2, rfl, ?_⟩
    rcases body' with _ | ⟨w₁, _ | ⟨w₂, rest'⟩⟩ <;> simp at hmem
    simp [hmem]
  · refine .inr ⟨hm, ?_⟩
    have hb : (m == 256) = false := by simpa using hm
    simp only [hb, Bool.false_eq_true, if_false] at hmem
    rcases ids with _ | ⟨t, _ | ⟨u, _ | ⟨d', _ | ⟨d'', ids⟩⟩⟩⟩ <;> simp [expectWins, hb] at hmem
    refine ⟨t, u, d', body'.drop 3, rfl, ?_⟩
    rcases body' with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, rest'⟩⟩⟩ <;> simp at hmem
    simp [hmem]

theorem imm_lt {D : List (Nat × Ty)} {c : Nat} (h : opBits D (.imm 256 c) = some 256) : c < 2 ^ 256 := by
  obtain ⟨t, ht, hv, hb, hvo⟩ := opBits_value h
  unfold valOp at hvo
  simp only [Bool.and_eq_true] at hvo
  have h2 := hvo.1
  unfold immOk at h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  exact h2.2

theorem mulp_roles {D : List (Nat × Ty)} {a b x : Operand} {k d : Nat} (ha : opBits D a = some 256)
    (hb : opBits D b = some 256) (had : a ≠ .var d) (hbd : b ≠ .var d)
    (hx : (pow2Imm b = some k ∧ x = a) ∨ (pow2Imm b = none ∧ pow2Imm a = some k ∧ x = b)) :
    ((b = .imm 256 (2 ^ k) ∧ x = a) ∨ (a = .imm 256 (2 ^ k) ∧ x = b)) ∧ 1 < 2 ^ k ∧ k < 256 ∧
      opBits D x = some 256 ∧ x ≠ .var d := by
  have hlt : ∀ {o : Operand}, o = .imm 256 (2 ^ k) → opBits D o = some 256 → k < 256 := by
    intro o ho hbo
    rw [ho] at hbo
    have := imm_lt hbo
    by_contra hk
    exact absurd (Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hk)) (not_le.mpr this)
  rcases hx with ⟨hp, rfl⟩ | ⟨-, hp, rfl⟩
  · obtain ⟨hbe, h1⟩ := pow2Imm_spec hp
    exact ⟨.inl ⟨hbe, rfl⟩, h1, hlt hbe hb, ha, had⟩
  · obtain ⟨hae, h1⟩ := pow2Imm_spec hp
    exact ⟨.inr ⟨hae, rfl⟩, h1, hlt hae ha, hb, hbd⟩

/-- No statements: the run continues at once. -/
theorem ExecBodyO.nil_inv {F B S T : Type} {Y : Syn F B S T} {L : Lang Y} {C : CallRel L}
    {e : L.Env} {st : L.St} {b : L.BO} (h : ExecBodyO L C e ([] : List S) st b) :
    b = .cont e st := by
  cases h with
  | nil => rfl

/-- A body the checker accepted, run by the output, is run by the input. -/
theorem body_sim {c' c : H.Ctx} (hcc : CtxRel c' c) {I : ExecutionEnv}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}
    {M : HModule} (hC : CallLeConv (K c' c I M) C' C) {D : List (Nat × Ty)} {m : List (Nat × Nat)}
    {T : List Nat} (hR : RenOk D m T)
    (hDN : ∀ p ∈ D, tyIn c'.structs c.structs sizeFuel p.2 = true) :
    ∀ (ss body' : List HStmt) (bnd : List (Nat × Nat)) (r : Found) (e' e : HEnv) (st : H.State)
      (b' : (HLang c' I).BO),
      bodyOk c.structs M D (renId m) bnd ss body' = .ok r →
      (∀ p ∈ r.ren, p ∈ m) → (∀ t ∈ r.tmp, t ∈ T) → r.tmp.Nodup →
      (∀ w ∈ body', ∀ d ∈ w.dsts, d.1 ∉ m.map (·.1)) →
      (∀ s ∈ ss, ∀ d ∈ s.dsts, D.lookup d.1 = some d.2 ∧ d.1 ∈ D.map (·.1)) →
      (∀ s ∈ ss, (∀ t ∈ s.inst.namedTys, tyIn c'.structs c.structs sizeFuel t = true) ∧
        ∀ ty b idxs, s.inst = .gep ty b idxs → gepIn c'.structs c.structs ty idxs = true) →
      EnvT c.structs D (renId m) e' e → BoundsOk D e bnd →
      ExecBodyO (HLang c' I) C' e' body' st b' → BodySim C c.structs D (renId m) ss e st b'
  | [], body', bnd, r, e', e, st, b', hok, _, _, _, _, _, _, hE, _, h => by
    cases body' with
    | nil =>
      rw [ExecBodyO.nil_inv h]
      exact .inr (.inr ⟨e', e, st, rfl, hE, .nil⟩)
    | cons _ _ => simp [bodyOk] at hok
  | s :: rest, body', bnd, r, e', e, st, b', hok, hr, ht, hnd, hout, hD, hty, hE, hB, h => by
    have hsD := hD s (List.mem_cons_self ..)
    have hrestD : ∀ s' ∈ rest, ∀ d ∈ s'.dsts, D.lookup d.1 = some d.2 ∧ d.1 ∈ D.map (·.1) :=
      fun s' hs' => hD s' (List.mem_cons_of_mem _ hs')
    have hsTy := hty s (List.mem_cons_self ..)
    have hrestTy : ∀ s' ∈ rest, (∀ t ∈ s'.inst.namedTys, tyIn c'.structs c.structs sizeFuel t = true) ∧
        ∀ ty b idxs, s'.inst = .gep ty b idxs → gepIn c'.structs c.structs ty idxs = true :=
      fun s' hs' => hty s' (List.mem_cons_of_mem _ hs')
    cases hcl : classify c.structs D s with
    | error msg => simp [bodyOk, hcl] at hok
    | ok k =>
      cases k with
      | inPlace =>
        obtain ⟨rest', rfl, hw, hp, hrec⟩ := bodyOk_inplace hok hcl
        have hdst : ∀ d ∈ s.dsts, D.lookup d.1 = some d.2 ∧ renId m d.1 = d.1 ∧ d.1 ∈ D.map (·.1) := by
          intro d hd
          obtain ⟨h1, h2⟩ := hsD d hd
          refine ⟨h1, renId_fix (hout (legalStmt (renId m) s) (List.mem_cons_self ..)
            (d.1, legalTy d.2) ?_), h2⟩
          simp only [legalStmt, List.mem_map]
          exact ⟨d, hd, rfl⟩
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' := by
          by_cases hnc : ∀ g as, s.inst ≠ .base (.call g as)
          · exact inplace_sim hcc hR.inj hnc hp hdst hDN hsTy.1 hsTy.2 hE
              (fun vs st' e₁ hst hb => bounds_inplace hE hB hdst hst hb) h
          · obtain ⟨g, as, hsi⟩ : ∃ g as, s.inst = .base (.call g as) := by
              by_contra hcon
              exact hnc fun g as h' => hcon ⟨g, as, h'⟩
            have hw' : callWhy c.structs M D s g as = none := by simpa [inPlaceWhy, hsi] using hw
            exact call_sim hC hR.inj hsi hw' hdst hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r e'₁ e₁ st₁ b' hrec hr ht hnd
            (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hrestTy hE₁ hB₁ hr₁
      | zext d k x =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨m₀, hsd, hsi, hk, hk1, hkm, hm⟩ := classify_zext hcl
        have hwl : (RK.zext d k x).winLen = 1 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨d', rest', rfl, rfl⟩ := win_zext hids hmem
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        obtain ⟨hdl, hdk⟩ := hsD (d, .int m₀) (by simp [hsd])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          zext_sim hR.inj hsd hsi hk hk1 hkm hm hdl hdk hρd hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp])) (fun t htt => ht t (by rw [hreq]; simp [htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hrestTy hE₁ hB₁ hr₁
      | trunc d n k x =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, hk, hn, hk', hnk⟩ := classify_trunc hcl
        obtain ⟨hdl, hdk⟩ := hsD (d, .int n) (by simp [hsd])
        by_cases hk256 : k = 256
        · subst hk256
          have hwl : (RK.trunc d n 256 x).winLen = 1 := by simp [RK.winLen]
          rw [hwl] at hids hmem hrec
          obtain ⟨d', rest', rfl, hb⟩ := win_trunc256 hids hmem
          have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
          rcases hb with rfl | ⟨hfit, rfl⟩
          · simp only [List.drop_succ_cons, List.drop_zero] at hrec
            have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
              trunc256_sim hR.inj hsd hsi hk hn hdl hdk hρd hE hB h
            exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
              body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
                (fun p hp => hr p (by rw [hreq]; simp [hp]))
                (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
                (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hrestTy hE₁ hB₁ hr₁
          · simp only [List.drop_succ_cons, List.drop_zero] at hrec
            have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
              trunc_omit_sim hR.inj hsd hsi hk hn hdl hdk hρd hE hB hfit h
            exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
              body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
                (fun p hp => hr p (by rw [hreq]; simp [hp]))
                (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
                (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hrestTy hE₁ hB₁ hr₁
        · have hkn : narrow k = true := hk'.resolve_right hk256
          have hwl : (RK.trunc d n k x).winLen = 2 := by simp [RK.winLen, hk256]
          rw [hwl] at hids hmem hrec
          obtain ⟨e₀, d', rest', rfl, rfl⟩ := win_trunc_narrow hk256 hids hmem
          have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
          have he₀ : e₀ ∈ T := ht e₀ (by rw [hreq]; simp [RK.tmpIds, hk256])
          simp only [List.drop_succ_cons, List.drop_zero] at hrec
          have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
            trunc_narrow_sim hR.inj hsd hsi hk hkn hn hdl hdk hρd (hR.tmp e₀ he₀) hE hB h
          exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
            body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
              (fun p hp => hr p (by rw [hreq]; simp [hp]))
              (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
              (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
              hrestD hrestTy hE₁ hB₁ hr₁
      | ovf add d f a b =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨op, hsd, hsi, hop, ha, hb, had, hbd⟩ := classify_ovf hcl
        have hwl : (RK.ovf add d f a b).winLen = 2 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨s', f', rest', rfl, rfl⟩ := win_ovf hids hmem
        have hρd : renId m d = s' := hR.ren (d, s') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hρf : renId m f = f' := hR.ren (f, f') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        obtain ⟨hdl₁, hdk₁⟩ := hsD (d, .int 256) (by simp [hsd])
        obtain ⟨hdl₂, hdk₂⟩ := hsD (f, .int 1) (by simp [hsd])
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          ovf_sim hR.inj hsd hsi hop ha hb had hbd hdl₁ hdl₂ hdk₁ hdk₂ hρd hρf hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t htt => ht t (by rw [hreq]; simp [htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
            hrestD hrestTy hE₁ hB₁ hr₁

      | mulo d f a b =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, ha, hb, had, hbd⟩ := classify_mulo hcl
        have hwl : (RK.mulo d f a b).winLen = 5 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨r₀, nz, q, cc, f', rest', rfl, hbody, hdrop⟩ := win_mulo hids hmem
        rw [hdrop] at hrec
        subst hbody
        have hρd : renId m d = r₀ := hR.ren (d, r₀) (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hρf : renId m f = f' := hR.ren (f, f') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hT : ∀ w ∈ [nz, q, cc], ∀ x ∈ D.map (·.1), renId m x ≠ w := fun w hw =>
          hR.tmp w (ht w (by rw [hreq]; simp only [RK.tmpIds, List.mem_append]; exact .inl hw))
        have hnd3 : [nz, q, cc].Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).1
        obtain ⟨hdl₁, hdk₁⟩ := hsD (d, .int 256) (by simp [hsd])
        obtain ⟨hdl₂, hdk₂⟩ := hsD (f, .int 1) (by simp [hsd])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          mulo_sim hR.inj hsd hsi ha hb had hbd hdl₁ hdl₂ hdk₁ hdk₂ hρd hρf hT hnd3 hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_append_right _ hw')) hrestD hrestTy hE₁ hB₁ hr₁
      | mulp d f x k =>
        by_cases hfit : fitsLocally bnd x (256 - k) = true
        · obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ :=
            bodyOk_win hok hcl (by simp [RK.fold, hfit] : RK.fold bnd (.mulp d f x k) = .mulpZ d f x k)
              (by intro h; cases h)
          have hnd' : r'.tmp.Nodup := by
            rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
          obtain ⟨a, b, hsd, hsi, ha, hb, had, hbd, hx⟩ := classify_mulp hcl
          obtain ⟨hroles, hk1, hk, hxb, hxd⟩ := mulp_roles ha hb had hbd hx
          have hwl : (RK.mulpZ d f x k).winLen = 2 := rfl
          rw [hwl] at hids hmem hrec
          obtain ⟨r₀, z₀, rest', rfl, hbody, hdrop⟩ := win_mulpZ hids hmem
          rw [hdrop] at hrec
          subst hbody
          have hρd : renId m d = r₀ := hR.ren (d, r₀) (hr _ (by rw [hreq]; simp [RK.renPairs]))
          have hρf : renId m f = z₀ := hR.ren (f, z₀) (hr _ (by rw [hreq]; simp [RK.renPairs]))
          obtain ⟨hdl₁, hdk₁⟩ := hsD (d, .int 256) (by simp [hsd])
          obtain ⟨hdl₂, hdk₂⟩ := hsD (f, .int 1) (by simp [hsd])
          have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
            mulpZ_sim hR.inj hsd hsi hxb hxd hroles hk1 hk hdl₁ hdl₂ hdk₁ hdk₂ hρd hρf hE hB hfit h
          exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
            body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
              (fun p hp => hr p (by rw [hreq]; simp [hp]))
              (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
              (fun w hw' => hout w (List.mem_append_right _ hw')) hrestD hrestTy hE₁ hB₁ hr₁
        · obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ :=
            bodyOk_win hok hcl (by simp [RK.fold, hfit] : RK.fold bnd (.mulp d f x k) = .mulp d f x k)
              (by intro h; cases h)
          have hnd' : r'.tmp.Nodup := by
            rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
          obtain ⟨a, b, hsd, hsi, ha, hb, had, hbd, hx⟩ := classify_mulp hcl
          obtain ⟨hroles, hk1, hk, hxb, hxd⟩ := mulp_roles ha hb had hbd hx
          have hwl : (RK.mulp d f x k).winLen = 3 := rfl
          rw [hwl] at hids hmem hrec
          obtain ⟨r₀, hi, f', rest', rfl, hbody, hdrop⟩ := win_mulp hids hmem
          rw [hdrop] at hrec
          subst hbody
          have hρd : renId m d = r₀ := hR.ren (d, r₀) (hr _ (by rw [hreq]; simp [RK.renPairs]))
          have hρf : renId m f = f' := hR.ren (f, f') (hr _ (by rw [hreq]; simp [RK.renPairs]))
          have hT : ∀ w ∈ [hi], ∀ x ∈ D.map (·.1), renId m x ≠ w := fun w hw =>
            hR.tmp w (ht w (by rw [hreq]; simp only [RK.tmpIds, List.mem_append]; exact .inl hw))
          obtain ⟨hdl₁, hdk₁⟩ := hsD (d, .int 256) (by simp [hsd])
          obtain ⟨hdl₂, hdk₂⟩ := hsD (f, .int 1) (by simp [hsd])
          have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
            mulp_sim hR.inj hsd hsi hxb hxd hroles hk1 hk hdl₁ hdl₂ hdk₁ hdk₂ hρd hρf hT hE hB h
          exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
            body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
              (fun p hp => hr p (by rw [hreq]; simp [hp]))
              (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
              (fun w hw' => hout w (List.mem_append_right _ hw')) hrestD hrestTy hE₁ hB₁ hr₁

      | mulpZ d f x k => exact (classify_ne_mulpZ hcl).elim
      | codeLoad d off =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h)
          (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, ho⟩ := classify_codeLoad hcl
        obtain ⟨hdl, hdk⟩ := hsD (d, .int 256) (by simp [hsd])
        have hwl : (RK.codeLoad d off).winLen = 1 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨d', rest', rfl, rfl⟩ := win_codeLoad hids hmem
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          codeLoad_sim hR.inj hsd hsi ho hdl hdk hρd hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ hw'))
            hrestD hrestTy hE₁ hB₁ hr₁

      | mkAgg d ty args fs =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, hfs, hv, hh, hl, hargs⟩ := classify_mkAgg hcl
        have hwl : (RK.mkAgg d ty args fs).winLen = tmpCount args fs + 1 := rfl
        rw [hwl] at hids hmem hrec hlen
        obtain ⟨hlast, hbody⟩ := win_mkAgg hmem
        have hidl : ids.length = tmpCount args fs + 1 := by
          have h1 : ids.length = (body'.take (tmpCount args fs + 1)).length := mapM_length_opt hids
          rw [h1, hlen]
        have hts : ids.dropLast.length = tmpCount args fs := by
          rw [List.length_dropLast]; omega
        have hfin : (⟨[(d, legalTy ty)], .aggMake (legalTy ty) (mkParts (renId m) args fs ids.dropLast).2⟩ : HStmt) ∈ body' := by
          rw [hbody]; simp
        have hρd : renId m d = d := renId_fix (hout _ hfin (d, legalTy ty) (by simp))
        have hnd3 : ids.dropLast.Nodup := by
          rw [hreq] at hnd
          have := (List.nodup_append.mp hnd).1
          simpa [RK.tmpIds] using this
        have hT : ∀ t ∈ ids.dropLast, ∀ x ∈ D.map (·.1), renId m x ≠ t := fun w hw =>
          hR.tmp w (ht w (by rw [hreq]; simp only [RK.tmpIds, List.mem_append]; exact .inl hw))
        obtain ⟨hdl, hdk⟩ := hsD (d, ty) (by simp [hsd])
        have hz : ∀ zT, AggArg.zero zT ∈ args → tyIn c'.structs c.structs sizeFuel zT = true :=
          fun zT hzT => hsTy.1 zT (by
            simp only [hsi, HInst.namedTys, List.mem_cons]
            exact .inr (List.mem_filterMap.mpr ⟨.zero zT, hzT, rfl⟩))
        have hDNty : tyIn c'.structs c.structs sizeFuel ty = true :=
          hsTy.1 ty (by simp [hsi, HInst.namedTys])
        obtain ⟨hlast', hbody'⟩ := (⟨hlast, hbody⟩ : _ ∧ _)
        generalize hrest' : body'.drop (tmpCount args fs + 1) = rest' at hbody' hrec
        subst hbody'
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          mkAgg_sim hR.inj hsd hsi hfs hh hl hargs hdl hdk hρd hDNty hz hts hnd3 hT hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [RK.renPairs, hp]))
            (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_append_right _ hw')) hrestD hrestTy hE₁ hB₁ hr₁
      | ext d F a j =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨x, rfl, hsd, hsi, A, fs, F', hla, hfs, hk, hcm, hn1⟩ := classify_ext hcl
        have hwl : (RK.ext d F (.var x) j).winLen = 1 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨rest', rfl, rfl⟩ := win_ext hids hmem
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hρd : renId m d = d :=
          renId_fix (hout _ (List.mem_cons_self ..) (d, legalTy F) (by simp))
        obtain ⟨hdl, hdk⟩ := hsD (d, F) (by simp [hsd])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          ext_sim hR.inj hsd hsi hla hfs hk hcm hn1 hdl hdk hρd
            (hDN _ (Steps.mem_of_lookup hdl)) hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [RK.renPairs, hp]))
            (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hrestTy hE₁ hB₁ hr₁
      | extB d a j =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨x, rfl, hsd, hsi, A, fs, hla, hfs, hk⟩ := classify_extB hcl
        have hwl : (RK.extB d (.var x) j).winLen = 2 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨t, d', rest', rfl, rfl⟩ := win_extB hids hmem
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hT : ∀ y ∈ D.map (·.1), renId m y ≠ t := fun y hy =>
          hR.tmp t (ht t (by rw [hreq]; simp [RK.tmpIds])) y hy
        obtain ⟨hdl, hdk⟩ := hsD (d, .int 1) (by simp [hsd])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          extB_sim hR.inj hsd hsi hla hfs hk hdl hdk hρd hT hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
            hrestD hrestTy hE₁ hB₁ hr₁

      | same d τ i =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, hsame⟩ := classify_same hcl
        have hwl : (RK.same d τ i).winLen = 1 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨rest', rfl, rfl⟩ := win_same hids hmem
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hρd : renId m d = d :=
          renId_fix (hout _ (List.mem_cons_self ..) (d, legalTy τ) (by simp))
        obtain ⟨hdl, hdk⟩ := hsD (d, τ) (by simp [hsd])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' := by
          rcases sameOk_cases hsame with ⟨op, a, b, k, rfl, hop, ha, hb, hk, rfl⟩ |
            ⟨cop, a, b, k, rfl, hcop, ha, hb, hk, rfl⟩ | ⟨a, k, rfl, ha, hk, rfl⟩ |
            ⟨a, k, rfl, ha, hk, rfl⟩
          · exact same_bin_sim hR.inj hsd hsi hop ha hb hk hdl hdk hρd hE hB
              (by simpa [legalTy, narrow_wbits hk, HInst.legalize, HInst.mapOps, Inst.mapOps] using h)
          · exact same_cmp_sim hR.inj hsd hsi hcop ha hb hk hdl hdk hρd hE hB
              (by simpa [legalTy, wbits, narrow, HInst.legalize, HInst.mapOps, Inst.mapOps] using h)
          · exact same_isZero_sim hR.inj hsd hsi ha hk hdl hdk hρd hE hB
              (by simpa [legalTy, wbits, narrow, HInst.legalize, HInst.mapOps, Inst.mapOps] using h)
          · exact same_mload_sim hR.inj hsd hsi ha hk hdl hdk hρd hE hB
              (by simpa [legalTy, narrow_wbits hk, HInst.legalize, HInst.mapOps, Inst.mapOps] using h)
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [RK.renPairs, hp]))
            (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hrestTy hE₁ hB₁ hr₁
      | notN d n a =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨τ, hsd, hsi, hnot⟩ := classify_notN hcl
        obtain ⟨ha, hk, rfl⟩ := notOk_cases hnot
        have hwl : (RK.notN d n a).winLen = 1 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨d', rest', rfl, rfl⟩ := win_notN hids hmem
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        obtain ⟨hdl, hdk⟩ := hsD (d, .int n) (by simp [hsd])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          notN_sim hR.inj hsd hsi ha hk hdl hdk hρd hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hrestTy hE₁ hB₁ hr₁

      | arithN d k op a b =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨τ, hsd, hsi, harith⟩ := classify_arithN hcl
        obtain ⟨hop, ha, hb, hk, rfl⟩ := arithOk_cases harith
        obtain ⟨hdl, hdk⟩ := hsD (d, .int k) (by simp [hsd])
        by_cases hsar : op = .sar
        · subst hsar
          have hwl : (RK.arithN d k .sar a b).winLen = 4 := rfl
          rw [hwl] at hids hmem hrec
          obtain ⟨t₀, u₀, r₀, d', rest', rfl, rfl⟩ := win_sarN hmem
          simp only [List.drop_succ_cons, List.drop_zero] at hrec
          have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
          have hT : ∀ y ∈ D.map (·.1), renId m y ≠ t₀ := fun y hy =>
            hR.tmp t₀ (ht t₀ (by rw [hreq]; simp [RK.tmpIds])) y hy
          have hU : ∀ y ∈ D.map (·.1), renId m y ≠ u₀ := fun y hy =>
            hR.tmp u₀ (ht u₀ (by rw [hreq]; simp [RK.tmpIds])) y hy
          have hRr : ∀ y ∈ D.map (·.1), renId m y ≠ r₀ := fun y hy =>
            hR.tmp r₀ (ht r₀ (by rw [hreq]; simp [RK.tmpIds])) y hy
          have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
            sarN_sim hR.inj hsd hsi ha hb hk hdl hdk hρd hT hU hRr hE hB (by simpa using h)
          exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
            body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
              (fun p hp => hr p (by rw [hreq]; simp [hp]))
              (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
              (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))))
              hrestD hrestTy hE₁ hB₁ hr₁
        · have hop4 : op = .add ∨ op = .sub ∨ op = .mul ∨ op = .shl := by
            rcases hop with h | h | h | h | h <;> first | exact absurd h hsar | simp [h]
          have hwl : (RK.arithN d k op a b).winLen = 2 := by
            cases op <;> first | exact absurd rfl hsar | rfl
          rw [hwl] at hids hmem hrec
          obtain ⟨r₀, d', rest', rfl, rfl⟩ := win_arithN hsar hids hmem
          simp only [List.drop_succ_cons, List.drop_zero] at hrec
          have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
          have hT : ∀ y ∈ D.map (·.1), renId m y ≠ r₀ := fun y hy =>
            hR.tmp r₀ (ht r₀ (by rw [hreq]; simp [RK.tmpIds])) y hy
          have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
            arithN_sim hR.inj hsd hsi hop4 ha hb hk hdl hdk hρd hT hE hB h
          exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
            body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
              (fun p hp => hr p (by rw [hreq]; simp [hp]))
              (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
              (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
              hrestD hrestTy hE₁ hB₁ hr₁

      | bswapN d k a =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, ha, hk, -⟩ := classify_bswapN hcl
        obtain ⟨hdl, hdk⟩ := hsD (d, .int k) (by simp [hsd])
        have hwl : (RK.bswapN d k a).winLen = 5 * (bsHalves k).length := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨hlen', hnodup, rest', hb, hdrop⟩ := win_bswapN hmem
        rw [hdrop] at hrec
        subst hb
        have hhal : (bsHalves k).length ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl <;> simp [bsHalves]
        cases hgl : ids.getLast? with
        | none =>
          exfalso
          have : ids = [] := List.getLast?_eq_none_iff.mp hgl
          subst this
          simp only [List.length_nil] at hlen'
          omega
        | some L =>
          have hρd : renId m d = L := hR.ren (d, L) (hr _ (by rw [hreq]; simp [RK.renPairs, hgl]))
          have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
            bswapN_sim hR.inj hsd hsi ha hk hdl hdk hρd hlen' hnodup hgl
              (fun t htm hne y hy => hR.tmp t (ht t (by
                rw [hreq]; simp only [RK.tmpIds, List.mem_append]
                exact Or.inl (mem_dropLast_of_ne hgl htm hne))) y hy) hE hB h
          exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
            body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
              (fun p hp => hr p (by rw [hreq]; simp [hp]))
              (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
              (fun w hw' => hout w (List.mem_append_right _ hw'))
              hrestD hrestTy hE₁ hB₁ hr₁

      | ctzW d k a =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, ha, hk, -⟩ := classify_ctzW hcl
        obtain ⟨hdl, hdk⟩ := hsD (d, .int k) (by simp [hsd])
        have hwl : (RK.ctzW d k a).winLen = 5 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨i₁, i₂, i₃, i₄, i₅, rest', rfl, hnodup, hb, hdrop⟩ := win_ctzW hmem
        rw [hdrop] at hrec
        subst hb
        have hρd : renId m d = i₅ := hR.ren (d, i₅) (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have htmp : ∀ t ∈ [i₁, i₂, i₃, i₄], ∀ y ∈ D.map (·.1), renId m y ≠ t := by
          intro t htm y hy
          refine hR.tmp t (ht t ?_) y hy
          rcases (by simpa using htm : t = i₁ ∨ t = i₂ ∨ t = i₃ ∨ t = i₄) with rfl | rfl | rfl | rfl <;>
            (rw [hreq]; simp [RK.tmpIds])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          ctzW_sim hR.inj hsd hsi ha hk hdl hdk hρd hnodup htmp hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_append_right _ hw'))
            hrestD hrestTy hE₁ hB₁ hr₁

      | sovfN add d f k a b =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨op, hsd, hsi, hop, hk, ha, hb⟩ := classify_sovfN hcl
        have hsi' : s.inst = .base (.ovf (if add then .saddo else .ssubo) a b) := by
          rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using hsi
        have hwl : (RK.sovfN add d f k a b).winLen = 9 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨t₁, u₁, t₂, u₂, s', r, t₃, u₃, f', rest', rfl, hnodup, hbody, hdrop⟩ := win_sovfN hmem
        rw [hdrop] at hrec
        subst hbody
        have hρd : renId m d = r := hR.ren (d, r) (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hρf : renId m f = f' := hR.ren (f, f') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        obtain ⟨hdl₁, hdk₁⟩ := hsD (d, .int k) (by simp [hsd])
        obtain ⟨hdl₂, hdk₂⟩ := hsD (f, .int 1) (by simp [hsd])
        have htm : ∀ t, t ∈ [t₁, u₁, t₂, u₂, s', t₃, u₃] → ∀ y ∈ D.map (·.1), renId m y ≠ t := by
          intro t htm y hy
          refine hR.tmp t (ht t ?_) y hy
          rcases (by simpa using htm : t = t₁ ∨ t = u₁ ∨ t = t₂ ∨ t = u₂ ∨ t = s' ∨ t = t₃ ∨ t = u₃) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hreq]; simp [RK.tmpIds])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          sovfN_sim hR.inj hsd hsi' ha hb hk hdl₁ hdl₂ hdk₁ hdk₂ hρd hρf hnodup (htm _ (by simp))
            (htm _ (by simp)) (htm _ (by simp)) (htm _ (by simp)) (htm _ (by simp)) (htm _ (by simp))
            (htm _ (by simp)) hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_append_right _ hw'))
            hrestD hrestTy hE₁ hB₁ hr₁

      | sovf add d f a b =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨op, hsd, hsi, hop, ha, hb, had, hbd⟩ := classify_sovf hcl
        have hsi' : s.inst = .base (.ovf (if add then .saddo else .ssubo) a b) := by
          rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using hsi
        have hwl : (RK.sovf add d f a b).winLen = 7 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨s', sa, sb, sr, e₀, n, f', rest', rfl, hnodup, hbody, hdrop⟩ := win_sovf hmem
        rw [hdrop] at hrec
        subst hbody
        have hρd : renId m d = s' := hR.ren (d, s') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hρf : renId m f = f' := hR.ren (f, f') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        obtain ⟨hdl₁, hdk₁⟩ := hsD (d, .int 256) (by simp [hsd])
        obtain ⟨hdl₂, hdk₂⟩ := hsD (f, .int 1) (by simp [hsd])
        have htm : ∀ t, t ∈ [sa, sb, sr, e₀, n] → ∀ y ∈ D.map (·.1), renId m y ≠ t := by
          intro t htm y hy
          refine hR.tmp t (ht t ?_) y hy
          rcases (by simpa using htm : t = sa ∨ t = sb ∨ t = sr ∨ t = e₀ ∨ t = n) with
            rfl | rfl | rfl | rfl | rfl <;> (rw [hreq]; simp [RK.tmpIds])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          sovf_sim hR.inj hsd hsi' ha hb had hbd hdl₁ hdl₂ hdk₁ hdk₂ hρd hρf hnodup (htm _ (by simp))
            (htm _ (by simp)) (htm _ (by simp)) (htm _ (by simp)) (htm _ (by simp)) hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_append_right _ hw'))
            hrestD hrestTy hE₁ hB₁ hr₁

      | sdivoN d f k a b =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, hk, ha, hb, had, hbd⟩ := classify_sdivoN hcl
        have hwl : (RK.sdivoN d f k a b).winLen = 11 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨t₁, u₁, t₂, u₂, q, r, z, m', n, o, f', rest', rfl, hnodup, hbody, hdrop⟩ := win_sdivoN hmem
        rw [hdrop] at hrec
        subst hbody
        have hρd : renId m d = r := hR.ren (d, r) (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hρf : renId m f = f' := hR.ren (f, f') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        obtain ⟨hdl₁, hdk₁⟩ := hsD (d, .int k) (by simp [hsd])
        obtain ⟨hdl₂, hdk₂⟩ := hsD (f, .int 1) (by simp [hsd])
        have htm : ∀ t, t ∈ [t₁, u₁, t₂, u₂, q, z, m', n, o] → ∀ y ∈ D.map (·.1), renId m y ≠ t := by
          intro t htm y hy
          refine hR.tmp t (ht t ?_) y hy
          rcases (by simpa using htm : t = t₁ ∨ t = u₁ ∨ t = t₂ ∨ t = u₂ ∨ t = q ∨ t = z ∨ t = m' ∨ t = n ∨ t = o) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [hreq]; simp [RK.tmpIds])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          sdivoN_sim hR.inj hsd hsi ha hb hk had hbd hdl₁ hdl₂ hdk₁ hdk₂ hρd hρf hnodup (htm _ (by simp))
            (htm _ (by simp)) (htm _ (by simp)) (htm _ (by simp)) (htm _ (by simp)) (htm _ (by simp))
            (htm _ (by simp)) (htm _ (by simp)) (htm _ (by simp)) hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_append_right _ hw'))
            hrestD hrestTy hE₁ hB₁ hr₁

      | scmpN d k op a b =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨τ, hsd, hsi, hok'⟩ := classify_scmpN hcl
        obtain ⟨hop, ha, hb, hk, rfl⟩ := scmpOk_cases hok'
        obtain ⟨hdl, hdk⟩ := hsD (d, .int 1) (by simp [hsd])
        by_cases hop2 : op = .slt ∨ op = .sgt
        · have hwl : (RK.scmpN d k op a b).winLen = 5 := by rcases hop2 with rfl | rfl <;> rfl
          rw [hwl] at hids hmem hrec
          obtain ⟨t₁, u₁, t₂, u₂, d', rest', rfl, hnodup, hbody, hdrop⟩ := win_scmp hop2 hmem
          rw [hdrop] at hrec
          subst hbody
          have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
          have htm : ∀ t, t ∈ [t₁, u₁, t₂, u₂] → ∀ y ∈ D.map (·.1), renId m y ≠ t := by
            intro t htm y hy
            refine hR.tmp t (ht t ?_) y hy
            rcases (by simpa using htm : t = t₁ ∨ t = u₁ ∨ t = t₂ ∨ t = u₂) with rfl | rfl | rfl | rfl <;>
              (rw [hreq]; simp [RK.tmpIds])
          have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
            scmp_sim hR.inj hsd hsi hop2 ha hb hk hdl hdk hρd hnodup (htm _ (by simp)) (htm _ (by simp))
              (htm _ (by simp)) (htm _ (by simp)) hE hB h
          exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
            body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
              (fun p hp => hr p (by rw [hreq]; simp [hp]))
              (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
              (fun w hw' => hout w (List.mem_append_right _ hw'))
              hrestD hrestTy hE₁ hB₁ hr₁
        · have hop3 : op = .sle ∨ op = .sge := by tauto
          have hwl : (RK.scmpN d k op a b).winLen = 6 := by rcases hop3 with rfl | rfl <;> rfl
          rw [hwl] at hids hmem hrec
          obtain ⟨t₁, u₁, t₂, u₂, z, d', op', rest', rfl, hnodup, hflip, hbody, hdrop⟩ := win_scmpz hop3 hmem
          rw [hdrop] at hrec
          subst hbody
          have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
          have htm : ∀ t, t ∈ [t₁, u₁, t₂, u₂, z] → ∀ y ∈ D.map (·.1), renId m y ≠ t := by
            intro t htm y hy
            refine hR.tmp t (ht t ?_) y hy
            rcases (by simpa using htm : t = t₁ ∨ t = u₁ ∨ t = t₂ ∨ t = u₂ ∨ t = z) with
              rfl | rfl | rfl | rfl | rfl <;> (rw [hreq]; simp [RK.tmpIds])
          have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
            scmpz_sim hR.inj hsd hsi hflip ha hb hk hdl hdk hρd hnodup (htm _ (by simp)) (htm _ (by simp))
              (htm _ (by simp)) (htm _ (by simp)) (htm _ (by simp)) hE hB h
          exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
            body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
              (fun p hp => hr p (by rw [hreq]; simp [hp]))
              (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
              (fun w hw' => hout w (List.mem_append_right _ hw'))
              hrestD hrestTy hE₁ hB₁ hr₁

      | sext d k mm a =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, ha, hk, hm, hkm⟩ := classify_sext hcl
        have hwl : (RK.sext d k mm a).winLen = if mm == 256 then 2 else 3 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨hdl, hdk⟩ := hsD (d, .int mm) (by simp [hsd])
        rcases win_sext hmem with ⟨rfl, t, d', rest', rfl, rfl⟩ | ⟨hm256, t, u, d', rest', rfl, rfl⟩
        · simp only [beq_self_eq_true, if_true, List.drop_succ_cons, List.drop_zero] at hrec
          have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
          have hT : ∀ y ∈ D.map (·.1), renId m y ≠ t := fun y hy =>
            hR.tmp t (ht t (by rw [hreq]; simp [RK.tmpIds])) y hy
          have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
            sext256_sim hR.inj hsd hsi ha hk hdl hdk hρd hT hE hB (by simpa using h)
          exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
            body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
              (fun p hp => hr p (by rw [hreq]; simp [hp]))
              (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
              (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
              hrestD hrestTy hE₁ hB₁ hr₁
        · have hb : (mm == 256) = false := by simpa using hm256
          simp only [hb, Bool.false_eq_true, if_false, List.drop_succ_cons, List.drop_zero] at hrec
          have hmn : narrow mm = true := hm.resolve_right hm256
          have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
          have hT : ∀ y ∈ D.map (·.1), renId m y ≠ t := fun y hy =>
            hR.tmp t (ht t (by rw [hreq]; simp [RK.tmpIds])) y hy
          have hU : ∀ y ∈ D.map (·.1), renId m y ≠ u := fun y hy =>
            hR.tmp u (ht u (by rw [hreq]; simp [RK.tmpIds])) y hy
          have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
            sextN_sim hR.inj hsd hsi ha hk hmn hdl hdk hρd hT hU hE hB (by simpa using h)
          exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
            body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
              (fun p hp => hr p (by rw [hreq]; simp [hp]))
              (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
              (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ hw'))))
              hrestD hrestTy hE₁ hB₁ hr₁

      | ovfN op d f k a b =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, hk, ha, hb, had, hbd, hop⟩ := classify_ovfN hcl
        have hwl : (RK.ovfN op d f k a b).winLen = 3 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨t, s', f', rest', rfl, rfl⟩ := win_ovfN hmem
        have hρd : renId m d = s' := hR.ren (d, s') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hρf : renId m f = f' := hR.ren (f, f') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hT : ∀ y ∈ D.map (·.1), renId m y ≠ t := fun y hy =>
          hR.tmp t (ht t (by rw [hreq]; simp [RK.tmpIds])) y hy
        obtain ⟨hdl₁, hdk₁⟩ := hsD (d, .int k) (by simp [hsd])
        obtain ⟨hdl₂, hdk₂⟩ := hsD (f, .int 1) (by simp [hsd])
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          ovfN_sim hR.inj hsd hsi hop ha hb hk had hbd hdl₁ hdl₂ hdk₁ hdk₂ hρd hρf hT hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ hw'))))
            hrestD hrestTy hE₁ hB₁ hr₁

      | udivo d f k a b =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, hk, ha, hb, had, hbd⟩ := classify_udivo hcl
        have hwl : (RK.udivo d f k a b).winLen = 2 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨s', f', rest', rfl, rfl⟩ := win_udivo hmem
        have hρd : renId m d = s' := hR.ren (d, s') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hρf : renId m f = f' := hR.ren (f, f') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        obtain ⟨hdl₁, hdk₁⟩ := hsD (d, .int k) (by simp [hsd])
        obtain ⟨hdl₂, hdk₂⟩ := hsD (f, .int 1) (by simp [hsd])
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          udivo_sim hR.inj hsd hsi ha hb hk had hbd hdl₁ hdl₂ hdk₁ hdk₂ hρd hρf hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t htt => ht t (by rw [hreq]; simp [htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
            hrestD hrestTy hE₁ hB₁ hr₁

      | loadAgg d ty a =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, hv, ha, hh⟩ := classify_loadAgg hcl
        have hwl : (RK.loadAgg d ty a).winLen = 1 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨rest', rfl, rfl⟩ := win_loadAgg hids hmem
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hρd : renId m d = d :=
          renId_fix (hout _ (List.mem_cons_self ..) (d, legalTy ty) (by simp))
        obtain ⟨hdl, hdk⟩ := hsD (d, ty) (by simp [hsd])
        have hi := hDN (d, ty) (Steps.mem_of_lookup hdl)
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          loadAgg_sim hR.inj hsd hsi hv ha hh hi hdl hdk hρd hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [RK.renPairs, hp]))
            (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hrestTy hE₁ hB₁ hr₁

      | truncNuw d n x =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, hn, hx⟩ := classify_truncNuw hcl
        have hwl : (RK.truncNuw d n x).winLen = 1 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨d', rest', rfl, rfl⟩ := win_truncNuw hids hmem
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        obtain ⟨hdl, hdk⟩ := hsD (d, .int n) (by simp [hsd])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          truncNuw_sim hR.inj hsd hsi hx hn hdl hdk hρd hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t htt => ht t (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ hw')) hrestD hrestTy hE₁ hB₁ hr₁

      | loadB d a =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, ha⟩ := classify_loadB hcl
        have hwl : (RK.loadB d a).winLen = 2 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨t, d', rest', rfl, rfl⟩ := win_loadB hmem
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hρd : renId m d = d' := hR.ren (d, d') (hr _ (by rw [hreq]; simp [RK.renPairs]))
        have hT : ∀ y ∈ D.map (·.1), renId m y ≠ t := fun y hy =>
          hR.tmp t (ht t (by rw [hreq]; simp [RK.tmpIds])) y hy
        obtain ⟨hdl, hdk⟩ := hsD (d, .int 1) (by simp [hsd])
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          loadB_sim hR.inj hsd hsi ha hdl hdk hρd hT hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [hp]))
            (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
            hrestD hrestTy hE₁ hB₁ hr₁

      | storeB a x =>
        obtain ⟨ids, hids, hlen, hmem, r', hrec, hreq⟩ := bodyOk_win₁ hok hcl (by intro h; cases h) (by intro d f x j h; cases h)
        have hnd' : r'.tmp.Nodup := by
          rw [hreq] at hnd; exact (List.nodup_append.mp hnd).2.1
        obtain ⟨hsd, hsi, ha, hx⟩ := classify_storeB hcl
        have hwl : (RK.storeB a x).winLen = 2 := rfl
        rw [hwl] at hids hmem hrec
        obtain ⟨t, z, rest', rfl, rfl⟩ := win_storeB hmem
        simp only [List.drop_succ_cons, List.drop_zero] at hrec
        have hT : ∀ y ∈ D.map (·.1), renId m y ≠ t := fun y hy =>
          hR.tmp t (ht t (by rw [hreq]; simp [RK.tmpIds])) y hy
        have hss : StmtSim C' C c.structs D (renId m) bnd s e st rest' b' :=
          storeB_sim hsd hsi ha hx hT hE hB h
        exact hss.body fun e'₁ e₁ st₁ hE₁ hB₁ hr₁ =>
          body_sim hcc hC hR hDN rest rest' (updBounds D bnd s) r' e'₁ e₁ st₁ b' hrec
            (fun p hp => hr p (by rw [hreq]; simp [RK.renPairs, hp]))
            (fun t' htt => ht t' (by rw [hreq]; simp [RK.tmpIds, htt])) hnd'
            (fun w hw' => hout w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw')))
            hrestD hrestTy hE₁ hB₁ hr₁

end Fe.Sonatina.Stage3.Place.EvmLeg
