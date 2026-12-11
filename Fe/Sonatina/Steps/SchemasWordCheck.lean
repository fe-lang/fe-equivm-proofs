import Fe.Sonatina.Syntax

/-!
# Words and the pure operations of the machine IR (pure subset)

Pure executable definitions and `Nat`-level bounds/identities for the machine IR's pure operations,
split out from `SchemasWord.lean` so `KnownBits`, `SchemasTerm`, `SchemasI`, `SchemasS`,
`SchemasG`, `SchemasD`, `SchemasCheckPure`, and `Steps/ValidateCheck` do not import
`Fe.Sonatina.Interp`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Steps.Schemas

/-- `2 ^ 256`: the words are the naturals below it. -/
abbrev W : Nat := 2 ^ 256

/-- The word with every bit set. -/
abbrev M : Nat := 2 ^ 256 - 1

/-- `omega` after unfolding `W` and `M`. -/
macro "womega" : tactic => `(tactic| (try simp only [W, M] at *) <;> omega)

/-- A boolean as the word `1` or `0`, as `bool` and `Val.as` make a comparison's result. -/
def ofBool (b : Bool) : Nat := if b then 1 else 0

/-- The pure unary operations of the machine IR. -/
inductive Op1 where
  | not | isZero | clz
  deriving DecidableEq, Repr, Inhabited

/-- The pure binary operations of the machine IR.  `udiv`, `sdiv`, `umod`, `smod` are the EVM
    forms (`evm_udiv` …), which give zero for a zero divisor; the shifts take the amount
    first; `byte` and `signextend` take the index first. -/
inductive Op2 where
  | add | sub | mul | udiv | sdiv | umod | smod | exp
  | shl | shr | sar | and | or | xor | byte | signextend
  | lt | gt | slt | sgt | eq
  deriving DecidableEq, Repr, Inhabited

/-- The pure ternary operations of the machine IR: `evm_add_mod`, `evm_mul_mod`. -/
inductive Op3 where
  | addmod | mulmod
  deriving DecidableEq, Repr, Inhabited

/-! ## The operations on words -/

/-- `shr`: zero for an amount of 256 or more. -/
def shrW (s y : Nat) : Nat := if 256 ≤ s then 0 else y >>> s

/-- `shl`: zero for an amount of 256 or more. -/
def shlW (s y : Nat) : Nat := if 256 ≤ s then 0 else (y <<< s) % W

/-- `sar`: a negative word shifts in ones, as the complement of the complement shifted. -/
def sarW (s y : Nat) : Nat := if y < 2 ^ 255 then shrW s y else M - shrW s (M - y)

/-- `evm_sdiv`: truncating division of the two's complement integers, zero for a zero divisor. -/
def sdivW (x y : Nat) : Nat := if y = 0 then 0 else wrap 256 ((signed 256 x).tdiv (signed 256 y))

/-- `evm_smod`: the remainder of truncating division, with the dividend's sign. -/
def smodW (x y : Nat) : Nat := if y = 0 then 0 else wrap 256 ((signed 256 x).tmod (signed 256 y))

/-- `evm_byte i y`: byte `i` of `y`, counting from the most significant; zero for `i > 31`. -/
def byteW (i y : Nat) : Nat := if 31 < i then 0 else (y >>> ((31 - i) * 8)) &&& 255

/-- `evm_signextend b y`: `y` sign-extended from bit `8 b + 7`; `y` itself for `b > 31`. -/
def signextendW (b y : Nat) : Nat :=
  if b ≤ 31 then
    if y &&& 2 ^ (8 * b + 7) ≠ 0 then y ||| (W - 2 ^ (8 * b + 7))
    else y &&& (2 ^ (8 * b + 7) - 1)
  else y

/-- Square-and-multiply modulo `2 ^ 256`, one step per bit of the exponent. -/
def expLoop : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | n + 1, b, e, acc => expLoop n (b * b % W) (e / 2) (if e % 2 = 1 then acc * b % W else acc)

/-- `evm_exp`: `b ^ e` modulo `2 ^ 256`. -/
def expW (b e : Nat) : Nat := expLoop 256 (b % W) e 1

/-- `clz`: the zero bits above the highest set bit; 256 for zero. -/
def clzW (x : Nat) : Nat := if x = 0 then 256 else 255 - x.log2

/-- `evm_add_mod`, `evm_mul_mod` without wrapping, zero for a zero modulus. -/
def addmodW (a b m : Nat) : Nat := if m = 0 then 0 else (a + b) % m

def mulmodW (a b m : Nat) : Nat := if m = 0 then 0 else (a * b) % m

def Op1.eval : Op1 → Nat → Nat
  | .not, x => M - x
  | .isZero, x => ofBool (x == 0)
  | .clz, x => clzW x

def Op2.eval : Op2 → Nat → Nat → Nat
  | .add, x, y => (x + y) % W
  | .sub, x, y => (x + (W - y)) % W
  | .mul, x, y => (x * y) % W
  | .udiv, x, y => if y = 0 then 0 else x / y
  | .sdiv, x, y => sdivW x y
  | .umod, x, y => if y = 0 then 0 else x % y
  | .smod, x, y => smodW x y
  | .exp, x, y => expW x y
  | .shl, x, y => shlW x y
  | .shr, x, y => shrW x y
  | .sar, x, y => sarW x y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .byte, x, y => byteW x y
  | .signextend, x, y => signextendW x y
  | .lt, x, y => ofBool (decide (x < y))
  | .gt, x, y => ofBool (decide (y < x))
  | .slt, x, y => ofBool (decide (signed 256 x < signed 256 y))
  | .sgt, x, y => ofBool (decide (signed 256 y < signed 256 x))
  | .eq, x, y => ofBool (x == y)

def Op3.eval : Op3 → Nat → Nat → Nat → Nat
  | .addmod, a, b, m => addmodW a b m
  | .mulmod, a, b, m => mulmodW a b m

/-! ## Bounds -/

theorem ofBool_lt (b : Bool) : ofBool b < W := by unfold ofBool; split <;> decide

theorem wrap_lt (n : Int) : wrap 256 n < W := by
  unfold wrap
  have h1 : 0 ≤ n % (2 ^ 256 : Int) := Int.emod_nonneg _ (by decide)
  have h2 : n % (2 ^ 256 : Int) < 2 ^ 256 := Int.emod_lt_of_pos _ (by decide)
  show _ < 2 ^ 256
  omega

theorem shrW_le (s y : Nat) : shrW s y ≤ y := by
  unfold shrW; split
  · exact Nat.zero_le _
  · rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _

theorem expLoop_lt {n b e acc : Nat} (h : acc < W) : expLoop n b e acc < W := by
  induction n generalizing b e acc with
  | zero => exact h
  | succ n ih =>
    unfold expLoop; apply ih; split
    · exact Nat.mod_lt _ (by decide)
    · exact h

theorem Op1.eval_lt (o : Op1) {x : Nat} (hx : x < W) : o.eval x < W := by
  cases o with
  | not => simp only [Op1.eval]; womega
  | isZero => exact ofBool_lt _
  | clz => simp only [Op1.eval, clzW]; split <;> womega

theorem Op2.eval_lt (o : Op2) {x y : Nat} (hx : x < W) (hy : y < W) : o.eval x y < W := by
  cases o <;> simp only [Op2.eval]
  all_goals try first
    | exact Nat.mod_lt _ (by decide)
    | exact ofBool_lt _
  case udiv =>
    split
    · decide
    · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
  case umod =>
    split
    · decide
    · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
  case sdiv =>
    unfold sdivW; split
    · decide
    · exact wrap_lt _
  case smod =>
    unfold smodW; split
    · decide
    · exact wrap_lt _
  case exp => exact expLoop_lt (by decide)
  case shl =>
    unfold shlW; split
    · decide
    · exact Nat.mod_lt _ (by decide)
  case shr => exact Nat.lt_of_le_of_lt (shrW_le _ _) hy
  case sar =>
    unfold sarW; split
    · exact Nat.lt_of_le_of_lt (shrW_le _ _) hy
    · womega
  case and => exact Nat.and_lt_two_pow _ hy
  case or => exact Nat.or_lt_two_pow hx hy
  case xor => exact Nat.xor_lt_two_pow hx hy
  case byte =>
    unfold byteW; split
    · decide
    · exact Nat.and_lt_two_pow _ (n := 256) (by decide)
  case signextend =>
    unfold signextendW; split
    · split
      · have := Nat.pow_pos (a := 2) (n := 8 * x + 7) (by decide)
        exact Nat.or_lt_two_pow hy (by womega)
      · exact Nat.and_lt_two_pow _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.pow_lt_pow_right (by decide) (by omega)))
    · exact hy

theorem Op3.eval_lt (o : Op3) {a b m : Nat} (hm : m < W) : o.eval a b m < W := by
  cases o <;> simp only [Op3.eval, addmodW, mulmodW] <;> split
  all_goals first | decide | exact Nat.lt_trans (Nat.mod_lt _ (by womega)) hm

/-! ## Word identities -/

theorem wrap_natCast (n : Nat) : wrap 256 (n : Int) = n % W := by
  unfold wrap
  rw [show (2 : Int) ^ 256 = ((W : Nat) : Int) by decide, ← Int.natCast_emod, Int.toNat_natCast]

theorem wrap_sub {x y : Nat} (hy : y < W) : wrap 256 ((x : Int) - y) = (x + (W - y)) % W := by
  rw [← wrap_natCast]; unfold wrap; congr 1; simp only [W] at *; omega

theorem mul_pow_mod (X Y m : Nat) : X * (Y % W) ^ m % W = X * Y ^ m % W := by
  rw [← Nat.mul_mod_mod, ← Nat.pow_mod, Nat.mul_mod_mod]

/-- `expLoop` computes `acc * b ^ e` modulo `2 ^ 256` for an exponent below `2 ^ n`. -/
theorem expLoop_eq {n b e acc : Nat} (he : e < 2 ^ n) (hacc : acc < W) :
    expLoop n b e acc = acc * b ^ e % W := by
  induction n generalizing b e acc with
  | zero =>
    have : e = 0 := by omega
    subst this; simp [expLoop, Nat.mod_eq_of_lt hacc]
  | succ n ih =>
    unfold expLoop
    have he' : e / 2 < 2 ^ n := by rw [Nat.pow_succ] at he; omega
    have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
    rw [ih he' (by split <;> first | exact Nat.mod_lt _ (by decide) | exact hacc), hsplit,
      mul_pow_mod]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · simp only [h, Nat.zero_ne_one, ite_false, Nat.pow_zero, Nat.mul_one]
    · simp only [h, ite_true, Nat.pow_one]
      rw [Nat.mod_mul_mod]; congr 1
      rw [Nat.mul_assoc, Nat.mul_comm b ((b * b) ^ (e / 2)), ← Nat.mul_assoc]

theorem expW_eq {b e : Nat} (he : e < W) : expW b e = b ^ e % W := by
  unfold expW; rw [expLoop_eq he (by decide), Nat.one_mul, ← Nat.pow_mod]

theorem two_pow_255 : (2 : Nat) ^ (256 - 1) = 2 ^ 255 := rfl

theorem signed_of_lt {y : Nat} (h : y < 2 ^ 255) : signed 256 y = y := by
  simp only [signed, two_pow_255, if_pos h]

theorem signed_of_ge {y : Nat} (h : ¬ y < 2 ^ 255) : signed 256 y = (y : Int) - 2 ^ 256 := by
  simp only [signed, two_pow_255, if_neg h]

/-- The interpreter's binary operation of an `Op2` that is not a comparison. -/
def Op2.binOp? : Op2 → Option BinOp
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .udiv => some .evmUdiv | .sdiv => some .evmSdiv | .umod => some .evmUmod
  | .smod => some .evmSmod | .exp => some .evmExp
  | .shl => some .shl | .shr => some .shr | .sar => some .sar
  | .and => some .and | .or => some .or | .xor => some .xor
  | .byte => some .evmByte | .signextend => some .evmSignExtend
  | .lt | .gt | .slt | .sgt | .eq => none

/-- The interpreter's comparison of an `Op2` that is one. -/
def Op2.cmpOp? : Op2 → Option CmpOp
  | .lt => some .lt | .gt => some .gt | .slt => some .slt | .sgt => some .sgt | .eq => some .eq
  | _ => none

/-! ## Pure instructions -/

/-- A pure instruction of the machine IR, on its operands. -/
inductive PureInst where
  | op1 (o : Op1) (a : Operand)
  | op2 (o : Op2) (a b : Operand)
  | op3 (o : Op3) (a b c : Operand)
  deriving Repr

/-- The instruction of the interpreter's syntax. -/
def PureInst.toInst : PureInst → Inst
  | .op1 .not a => .not a
  | .op1 .isZero a => .isZero a
  | .op1 .clz a => .clz a
  | .op2 o a b => match o.binOp?, o.cmpOp? with
    | some op, _ => .bin op a b
    | none, some op => .cmp op a b
    | none, none => .bin .add a b
  | .op3 .addmod a b c => .evm .addMod [a, b, c]
  | .op3 .mulmod a b c => .evm .mulMod [a, b, c]

/-- The pure instruction an instruction of the machine IR is, if it is one.  The non-EVM
    division forms (`udiv` …) and the instructions outside the machine instruction set (`neg`,
    `ctz`, the casts, `ovf`, `select`, the other comparisons) are not. -/
def pureInst? : Inst → Option PureInst
  | .bin .add a b => some (.op2 .add a b)
  | .bin .sub a b => some (.op2 .sub a b)
  | .bin .mul a b => some (.op2 .mul a b)
  | .bin .evmUdiv a b => some (.op2 .udiv a b)
  | .bin .evmSdiv a b => some (.op2 .sdiv a b)
  | .bin .evmUmod a b => some (.op2 .umod a b)
  | .bin .evmSmod a b => some (.op2 .smod a b)
  | .bin .evmExp a b => some (.op2 .exp a b)
  | .bin .shl a b => some (.op2 .shl a b)
  | .bin .shr a b => some (.op2 .shr a b)
  | .bin .sar a b => some (.op2 .sar a b)
  | .bin .and a b => some (.op2 .and a b)
  | .bin .or a b => some (.op2 .or a b)
  | .bin .xor a b => some (.op2 .xor a b)
  | .bin .evmByte a b => some (.op2 .byte a b)
  | .bin .evmSignExtend a b => some (.op2 .signextend a b)
  | .cmp .lt a b => some (.op2 .lt a b)
  | .cmp .gt a b => some (.op2 .gt a b)
  | .cmp .slt a b => some (.op2 .slt a b)
  | .cmp .sgt a b => some (.op2 .sgt a b)
  | .cmp .eq a b => some (.op2 .eq a b)
  | .not a => some (.op1 .not a)
  | .isZero a => some (.op1 .isZero a)
  | .clz a => some (.op1 .clz a)
  | .evm .addMod [a, b, c] => some (.op3 .addmod a b c)
  | .evm .mulMod [a, b, c] => some (.op3 .mulmod a b c)
  | _ => none

theorem pureInst?_toInst {i : Inst} {p : PureInst} (h : pureInst? i = some p) : p.toInst = i := by
  unfold pureInst? at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- The width of the value an operation's instruction gives: a comparison and `is_zero` give an
    `i1`, which `bind` makes the `i256` the machine IR declares (`Val.as`). -/
def PureInst.bits : PureInst → Nat
  | .op1 .isZero _ => 1
  | .op2 o _ _ => if o.cmpOp?.isSome then 1 else 256
  | _ => 256

/-- The word the operation gives on the words of its operands. -/
def PureInst.evalOn : PureInst → List Nat → Nat
  | .op1 o _, [x] => o.eval x
  | .op2 o _ _, [x, y] => o.eval x y
  | .op3 o _ _ _, [x, y, z] => o.eval x y z
  | _, _ => 0

def PureInst.args : PureInst → List Operand
  | .op1 _ a => [a]
  | .op2 _ a b => [a, b]
  | .op3 _ a b c => [a, b, c]

end Fe.Sonatina.Steps.Schemas
