import Fe.Sonatina.Stage3.Steps.EvmLegSpec

/-!
# EVM legalization, core tier: the relation and the conventions (`s3/s7a`, DESIGN sections 2, 3)

`R c I`: values are related by `norm` (the output's is the input's widened), states and outcomes are
equal, one world.  `kConv f`: the convention of an input function `f`: the arguments the output
passes are the input's widened, and fit `f`'s parameter types; the results likewise.
`StmtSim`: how one statement of the input is run from the output's run of its image.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Three lists, entry by entry. -/
inductive F3 {α β γ : Type} (P : α → β → γ → Prop) : List α → List β → List γ → Prop
  | nil : F3 P [] [] []
  | cons {a b c as bs cs} : P a b c → F3 P as bs cs → F3 P (a :: as) (b :: bs) (c :: cs)

/-- The relation between the output's runs (in the context `c'`) and the input's (in `c`): equal
    states, widened values. -/
def R (c' c : H.Ctx) (I : ExecutionEnv) : Rel2 (HLang c' I) (HLang c I) where
  W := Unit
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  val _ v' v := v' = norm v
  st _ st' st := st' = st
  halt x' x := x' = x
  env _ _ _ := True
  val_mono _ h := h

/-- The calling convention of an input function: the output's arguments are the input's widened, and
    the input's fit its parameter types; the same for the results. -/
def kConv (c' c : H.Ctx) (I : ExecutionEnv) (f : HFunc) : Conv (R c' c I) where
  pre _ cl := F3 (fun (p : Nat × Ty) a' a => a' = norm a ∧ a.fitsIn c.structs p.2 = true)
      f.params cl.args' cl.args ∧ cl.st' = cl.st
  rv _ _ _ r := F3 (fun (τ : Ty) v' v => v' = norm v ∧ v.fitsIn c.structs τ = true)
      f.rets r.vals' r.vals

/-- The convention of a function the section does not have: no call. -/
def deadConv (c' c : H.Ctx) (I : ExecutionEnv) : Conv (R c' c I) where
  pre _ _ := False
  rv _ _ _ _ := False

/-- The table of conventions of a section: by the input's functions. -/
def K (c' c : H.Ctx) (I : ExecutionEnv) (M : HModule) (g : String) : Conv (R c' c I) :=
  match M.func? g with
  | some f => kConv c' c I f
  | none => deadConv c' c I

/-- The input's bounds, a block's earlier results: integers below a power of two. -/
def BoundsOk (D : List (Nat × Ty)) (e : HEnv) (bnd : List (Nat × Nat)) : Prop :=
  ∀ p ∈ bnd, p.1 ∈ D.map (·.1) ∧ ∃ w, e[p.1]? = some (.int 256 w) ∧ w < 2 ^ p.2

/-- The input's result of one statement, from the output's run of its image. -/
def StmtSim {c' c : H.Ctx} {I : ExecutionEnv} (C' : CallRel (HLang c' I)) (C : CallRel (HLang c I))
    (structs : List (String × List Ty)) (D : List (Nat × Ty))
    (ρ : Nat → Nat) (bnd : List (Nat × Nat)) (s : HStmt) (e : HEnv) (st : H.State)
    (rest' : List HStmt) (b' : (HLang c' I).BO) : Prop :=
  (∃ x, (HLang c I).Excuse x ∧ ∀ rest, ExecBodyO (HLang c I) C e (s :: rest) st (.halt x)) ∨
  (∃ x, b' = .halt x ∧ ∀ rest, ExecBodyO (HLang c I) C e (s :: rest) st (.halt x)) ∨
  (∃ e'₁ e₁ st₁, EnvT structs D ρ e'₁ e₁ ∧ BoundsOk D e₁ (updBounds D bnd s) ∧
    (∀ rest b, ExecBodyO (HLang c I) C e₁ rest st₁ b → ExecBodyO (HLang c I) C e (s :: rest) st b) ∧
    ExecBodyO (HLang c' I) C' e'₁ rest' st₁ b')

end Fe.Sonatina.Stage3.Place.EvmLeg
