import Fe.Sonatina.Steps.SchemasS

/-!
# `scalar_canonicalize` schemas added since the design (S16–S24, pure checker subset)

Pure executable schema checks split out from `SchemasS2.lean` so `SchemasCheckPure` and
`Steps/ValidateCheck` do not import `Mathlib`.
-/

namespace Fe.Sonatina.Steps.Schemas

open KB

/-! ## The checks -/

/-- `o` cancels the shared operand `key`: `add`, `sub`, `xor`, and `mul` by an odd constant. -/
def keyOk (kb : Nat → KB) (o : Op2) (key : Term) : Bool :=
  match o with
  | .add | .sub | .xor => true
  | .mul => match key.const? kb with
    | some k => k % 2 == 1
    | none => false
  | _ => false

/-- The operand pairs left when `o a b` and `o c d` share an operand (`cancel_common_operand`):
    first in both, second in both, or, `o` other than `sub`, first in one and second in the
    other; `add`, `sub`, `xor`, and `mul` by an odd constant. -/
def cancelPairs (kb : Nat → KB) (o : Op2) (a b c d : Term) : List (Term × Term) :=
  (if a == c && keyOk kb o a then [(b, d)] else []) ++
    (if b == d && keyOk kb o b then [(a, c)] else []) ++
    (if o != .sub && a == d && keyOk kb o a then [(b, c)] else []) ++
    (if o != .sub && b == c && keyOk kb o b then [(a, d)] else [])

/-- `cancel_common_operand`: `eq (o a b) (o c d) → eq x y` for a pair `cancelPairs` gives, in
    either order (S16). -/
def cancelCommon (kb : Nat → KB) : Term → Term → Bool
  | .op2 .eq (.op2 o a b) (.op2 o' c d), .op2 .eq x y =>
    o == o' && (cancelPairs kb o a b c d).any fun p =>
      (x == p.1 && y == p.2) || (x == p.2 && y == p.1)
  | _, _ => false

/-- `q` is `evm_udiv x c` for a constant `c ≠ 0`, and `r` is `lt x c`. -/
def udivZero (kb : Nat → KB) (q r : Term) : Bool :=
  match q, r with
  | .op2 .udiv x c, .op2 .lt x' c' => x' == x && match c.const? kb with
    | some n => n != 0 && isC kb c' n
    | none => false
  | _, _ => false

/-- The quotient zero tests (S17). -/
def quotientZero (kb : Nat → KB) (l r : Term) : Bool :=
  match l with
  | .op2 .eq a b => (isC kb b 0 && udivZero kb a r) || (isC kb a 0 && udivZero kb b r)
  | .op1 .isZero a => udivZero kb a r
  | _ => false

/-- `not (sub (shl n 1) 1) → shl n (-1)` (S18). -/
def complShl (kb : Nat → KB) : Term → Term → Bool
  | .op1 .not (.op2 .sub (.op2 .shl n one) one'), .op2 .shl n' m =>
    isC kb one 1 && isC kb one' 1 && n' == n && isC kb m M
  | _, _ => false

/-- `not (sub x 1) → sub 0 x` (S18). -/
def complSub1 (kb : Nat → KB) : Term → Term → Bool
  | .op1 .not (.op2 .sub x one), .op2 .sub z x' => isC kb one 1 && isC kb z 0 && x' == x
  | _, _ => false

/-- `t` is `not x`. -/
def notOf (t x : Term) : Bool :=
  match t with
  | .op1 .not y => y == x
  | _ => false

/-- `not (add (not x) y)`, `not (add y (not x)) → sub x y` (S18). -/
def complAdd : Term → Term → Bool
  | .op1 .not (.op2 .add a b), .op2 .sub x y => (notOf a x && b == y) || (notOf b x && a == y)
  | _, _ => false

/-- `not (sub (not x) y) → add x y`, the output's operands in either order (S18). -/
def complSub : Term → Term → Bool
  | .op1 .not (.op2 .sub a y), .op2 .add x y' =>
    (notOf a x && y' == y) || (notOf a y' && x == y)
  | _, _ => false

/-- `sub (not x) (not y) → sub y x` (S18). -/
def subNots : Term → Term → Bool
  | .op2 .sub a b, .op2 .sub y x => notOf a x && notOf b y
  | _, _ => false

/-- `canonicalize_signed_top_field` (S19). -/
def signedTop (kb : Nat → KB) : Term → Term → Bool
  | .op2 .signextend b v, .op2 .sar c' x' =>
    match b.const? kb with
    | some nb => decide (nb < 31) && isC kb c' (248 - 8 * nb) && match v with
      | .op2 .shr c x => isC kb c (248 - 8 * nb) && x' == x
      | .op2 .byte i x => nb == 0 && isC kb i 0 && x' == x
      | _ => false
    | none => false
  | _, _ => false

/-- `fold_shifted_byte` (S20). -/
def shiftedByte (kb : Nat → KB) : Term → Term → Bool
  | .op2 .byte i (.op2 o c x), .op2 .byte j x' =>
    x' == x && match i.const? kb, c.const? kb, j.const? kb with
    | some ni, some nc, some nj => decide (ni < 32 ∧ nc < 256 ∧ nc % 8 = 0) &&
        ((o == .shl && decide (ni + nc / 8 < 32) && nj == ni + nc / 8) ||
          (o == .shr && decide (nc / 8 ≤ ni) && nj == ni - nc / 8))
    | _, _, _ => false
  | _, _ => false

/-- `fold_dynamic_pow2_division` (S21). -/
def dynPow2Div (kb : Nat → KB) : Term → Term → Bool
  | .op2 .udiv x (.op2 .shl n one), .op2 .shr n' x' => isC kb one 1 && n' == n && x' == x
  | _, _ => false

/-- `t` is `sar _ x`. -/
def sarOf (t x : Term) : Bool :=
  match t with
  | .op2 .sar _ y => y == x
  | _ => false

/-- `fold_shifted_sign_test` (S22). -/
def signTest (kb : Nat → KB) (l r : Term) : Bool :=
  match l, r with
  | .op2 o a b, .op2 o' x z =>
    (o == .slt && o' == .slt && isC kb z 0 && isC kb b 0 && sarOf a x) ||
    (o == .sgt && o' == .sgt && isC kb z M && isC kb b M && sarOf a x) ||
    (o == .sgt && o' == .slt && isC kb z 0 && isC kb a 0 && sarOf b x) ||
    (o == .slt && o' == .sgt && isC kb z M && isC kb a M && sarOf b x)
  | _, _ => false

/-- `evm_exp 2 e → shl e 1`, `evm_exp b 2 → mul b b` (S23). -/
def expTwo (kb : Nat → KB) : Term → Term → Bool
  | .op2 .exp b e, .op2 .shl e' one => isC kb b 2 && isC kb one 1 && e' == e
  | .op2 .exp b e, .op2 .mul b' b'' => isC kb e 2 && b' == b && b'' == b
  | _, _ => false

/-- `evm_add_mod x 0 m`, `evm_add_mod 0 x m`, `evm_mul_mod x 1 m`, `evm_mul_mod 1 x m → evm_umod
    x m` (S24). -/
def modopUmod (kb : Nat → KB) : Term → Term → Bool
  | .op3 .addmod a b m, .op2 .umod x m' =>
    m' == m && ((isC kb b 0 && x == a) || (isC kb a 0 && x == b))
  | .op3 .mulmod a b m, .op2 .umod x m' =>
    m' == m && ((isC kb b 1 && x == a) || (isC kb a 1 && x == b))
  | _, _ => false

/-- The schemas of this file. -/
def checkS2 (kb : Nat → KB) (l r : Term) : Bool :=
  cancelCommon kb l r || quotientZero kb l r || complShl kb l r || complSub1 kb l r ||
    complAdd l r || complSub l r || subNots l r || signedTop kb l r || shiftedByte kb l r ||
    dynPow2Div kb l r || signTest kb l r || expTwo kb l r || modopUmod kb l r

end Fe.Sonatina.Steps.Schemas
