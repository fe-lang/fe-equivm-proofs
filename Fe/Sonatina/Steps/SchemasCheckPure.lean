import Fe.Sonatina.Steps.SchemasG
import Fe.Sonatina.Steps.SchemasD
import Fe.Sonatina.Steps.SchemasS2Check

/-!
# The checker's entry points (pure executable subset)

Pure executable `checkExact`, `checkDemand`, `checkBranchOn`, and `Term.norm` / `Term.nf` helpers,
split out from `SchemasCheck.lean` so `SchemasStep` and `Steps/ValidateCheck` do not import
`Fe.Sonatina.Interp`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Steps.Schemas

open KB

/-! ## Commutative normalization -/

/-- The commutative operations, as `is_commutative_binary` on machine IR. -/
def Op2.comm : Op2 → Bool
  | .add | .mul | .and | .or | .xor | .eq => true
  | _ => false

theorem Op2.eval_comm {o : Op2} (h : o.comm = true) (x y : Nat) : o.eval x y = o.eval y x := by
  cases o <;> simp only [Op2.comm, reduceCtorEq] at h <;> simp only [Op2.eval]
  · rw [Nat.add_comm]
  · rw [Nat.mul_comm]
  · rw [Nat.and_comm]
  · rw [Nat.or_comm]
  · rw [Nat.xor_comm]
  · by_cases hxy : x = y
    · rw [hxy]
    · have h1 : (x == y) = false := by simpa using hxy
      have h2 : (y == x) = false := by simpa using Ne.symm hxy
      rw [h1, h2]

def Op1.idx : Op1 → Nat
  | .not => 0 | .isZero => 1 | .clz => 2

def Op2.idx : Op2 → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .udiv => 3 | .sdiv => 4 | .umod => 5 | .smod => 6
  | .exp => 7 | .shl => 8 | .shr => 9 | .sar => 10 | .and => 11 | .or => 12 | .xor => 13
  | .byte => 14 | .signextend => 15 | .lt => 16 | .gt => 17 | .slt => 18 | .sgt => 19 | .eq => 20

def Op3.idx : Op3 → Nat
  | .addmod => 0 | .mulmod => 1

/-- The term in prefix order: fixed arities make it a unique code. -/
def Term.code : Term → List Nat
  | .atom v => [0, v]
  | .lit w => [1, w]
  | .op1 o a => [2, o.idx] ++ a.code
  | .op2 o a b => [3, o.idx] ++ a.code ++ b.code
  | .op3 o a b c => [4, o.idx] ++ a.code ++ b.code ++ c.code

/-- Lexicographic order on codes. -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLe as bs

namespace Term

/-- Literals reduced modulo `2 ^ 256`, operands of commutative operations in code order. -/
def norm : Term → Term
  | .atom v => .atom v
  | .lit w => .lit (w % W)
  | .op1 o a => .op1 o a.norm
  | .op2 o a b =>
    if o.comm && !lexLe a.norm.code b.norm.code then .op2 o b.norm a.norm
    else .op2 o a.norm b.norm
  | .op3 o a b c => .op3 o a.norm b.norm c.norm

theorem norm_eval (ρ : Nat → Nat) : ∀ t : Term, t.norm.eval ρ = t.eval ρ
  | .atom _ => rfl
  | .lit _ => by simp [norm, eval]
  | .op1 o a => by simp only [norm, eval, norm_eval ρ a]
  | .op2 o a b => by
    simp only [norm]
    split
    · next h =>
      simp only [Bool.and_eq_true] at h
      simp only [eval, norm_eval ρ a, norm_eval ρ b]
      exact Op2.eval_comm h.1 _ _
    · simp only [eval, norm_eval ρ a, norm_eval ρ b]
  | .op3 o a b c => by simp only [norm, eval, norm_eval ρ a, norm_eval ρ b, norm_eval ρ c]

/-- Equality up to commutativity of `add`, `mul`, `and`, `or`, `xor`, `eq`. -/
def commEq (t u : Term) : Bool := t.norm == u.norm

theorem commEq_eval (ρ : Nat → Nat) {t u : Term} (h : commEq t u = true) :
    t.eval ρ = u.eval ρ := by
  simp only [commEq, beq_iff_eq] at h
  rw [← norm_eval ρ t, h, norm_eval]

/-- The folded normal form. -/
def nf (t : Term) : Term := t.fold.norm

theorem nf_eval (ρ : Nat → Nat) (t : Term) : t.nf.eval ρ = t.eval ρ := by
  rw [nf, norm_eval, fold_eval]

/-- The term has atom `v`. -/
def hasAtom (v : Nat) : Term → Bool
  | .atom u => u == v
  | .lit _ => false
  | .op1 _ a => a.hasAtom v
  | .op2 _ a b => a.hasAtom v || b.hasAtom v
  | .op3 _ a b c => a.hasAtom v || b.hasAtom v || c.hasAtom v

/-- The term has `clz`, whose meaning here is Osaka's (review 9, finding 8). -/
def hasClz : Term → Bool
  | .atom _ | .lit _ => false
  | .op1 o a => o == .clz || a.hasClz
  | .op2 _ a b => a.hasClz || b.hasClz
  | .op3 _ a b c => a.hasClz || b.hasClz || c.hasClz

end Term

/-! ## Facts on the atoms only -/

/-- The facts of the atoms of `ts` hold. -/
def FactsOn (kb : Nat → KB) (ρ : Nat → Nat) (ts : List Term) : Prop :=
  ∀ v, ts.any (·.hasAtom v) = true → (kb v).Sat (ρ v % W)

/-- The facts of the atoms of `ts`, unknown elsewhere. -/
def restrict (kb : Nat → KB) (ts : List Term) : Nat → KB :=
  fun v => if ts.any (·.hasAtom v) then kb v else unknown

theorem factsHold_restrict {kb : Nat → KB} {ρ : Nat → Nat} {ts : List Term}
    (h : FactsOn kb ρ ts) : FactsHold (restrict kb ts) ρ := by
  intro v
  unfold restrict
  split
  · next hv => exact h v hv
  · exact sat_unknown _

/-! ## Entry points -/

/-- Exact mode: `T_in` and `T_out` have one value.  Folded normal forms equal (F and commutative
    equality), or an identity, `scalar_canonicalize` or GVN schema on the terms or on their
    folded normal forms. -/
def checkExact (kb : Nat → KB) (l r : Term) : Bool :=
  let k := restrict kb [l, r]
  l.nf == r.nf || checkI k l r || checkS k l r || checkS2 k l r || checkG k l r ||
    checkI k l.nf r.nf || checkS k l.nf r.nf || checkS2 k l.nf r.nf || checkG k l.nf r.nf

/-- Demanded-bits mode (D1–D3): `T_in` and `T_out` agree on the demanded bits `d`. -/
def checkDemand (kb : Nat → KB) (d : Nat) (l r : Term) : Bool :=
  let k := restrict kb [l, r]
  checkD k d l r || checkD k d l.nf r.nf

/-- A branch on `c'` stands for a branch on `c`, the targets swapped if `swap` (B1–B3). -/
def checkBranchOn (kb : Nat → KB) (c c' : Term) (swap : Bool) : Bool :=
  let k := restrict kb [c, c']
  checkBranch k c c' swap || checkBranch k c.nf c'.nf swap

end Fe.Sonatina.Steps.Schemas
