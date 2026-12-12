import Fe.Sonatina.Cfg.AdceHCheck
import Fe.Sonatina.Stage3.Steps.CastAliasCheck

/-!
# Lightweight `ScalarCanon` checker definitions

Pure executable definitions for `ScalarCanon.rwFunc`, `checkFunc`, `whyFunc`, `secCheckUpdate`,
and `checkUpdate`, with no dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.ScalarCanon

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The exponent `j < 256` with `2 ^ j = c`, if there is one. -/
def pow2? (c : Nat) : Option Nat := (List.range 256).find? fun j => 2 ^ j == c

/-- A statement `v = op a b`. -/
def binOf? (s : HStmt) : Option (Nat × Ty × BinOp × Operand × Operand) :=
  match s.dsts, s.inst with
  | [(v, ty)], .base (.bin op a b) => some (v, ty, op, a, b)
  | _, _ => none

/-- `t = shr k x` before `v = and t 255`: the byte `(248 - k) / 8` of `x`. -/
def byteRw (t : Nat) (p : HStmt) : Option HInst :=
  match binOf? p with
  | some (t', _, .shr, .imm w k, .var x) =>
    if t' == t && w == 256 && x != t && k % 8 == 0 && k ≤ 248 then
      some (.base (.bin .evmByte (.imm 256 ((248 - k) / 8)) (.var x)))
    else none
  | _ => none

/-- The operand is not the value `t`. -/
def notVar (xo : Operand) (t : Nat) : Bool :=
  match xo with
  | .var x => x != t
  | .imm _ _ => true

/-- `t = shl k x` before `v = sar k t`: the sign extension from byte `(248 - k) / 8`. -/
def sextRw (k' t : Nat) (p : HStmt) : Option HInst :=
  match binOf? p with
  | some (t', _, .shl, .imm w k, xo) =>
    if t' == t && w == 256 && notVar xo t && k == k' && k % 8 == 0 && 8 ≤ k && k ≤ 248 then
      some (.base (.bin .evmSignExtend (.imm 256 ((248 - k) / 8)) xo))
    else none
  | _ => none

/-- `t = sar a x` before `v = sar b t`: `sar (min (a + b) 255) x`, `x` a declared value. -/
def sarRw (D : List (Nat × Ty)) (b t : Nat) (p : HStmt) : Option HInst :=
  match binOf? p with
  | some (t', _, .sar, .imm w a, .var x) =>
    if t' == t && w == 256 && x != t && decide (a < 256) && decide (b < 256) && D.any (·.1 == x) then
      some (.base (.bin .sar (.imm 256 (min (a + b) 255)) (.var x)))
    else none
  | _ => none

/-- `t = shr a x` before `v = shr b t`: `shr (a + b) x`. -/
def shrRw (b t : Nat) (p : HStmt) : Option HInst :=
  match binOf? p with
  | some (t', _, .shr, .imm w a, .var x) =>
    if t' == t && w == 256 && x != t && decide (a + b < 256) then
      some (.base (.bin .shr (.imm 256 (a + b)) (.var x)))
    else none
  | _ => none

/-- `t = shl a x` before `v = shl b t`: `shl (a + b) x`. -/
def shlRw (b t : Nat) (p : HStmt) : Option HInst :=
  match binOf? p with
  | some (t', _, .shl, .imm w a, .var x) =>
    if t' == t && w == 256 && x != t && decide (a + b < 256) then
      some (.base (.bin .shl (.imm 256 (a + b)) (.var x)))
    else none
  | _ => none

/-- `v = shr 248 x` of a declared value (its word is below `2 ^ 256`, `WordsLt`): `evm_byte 0 x`. -/
def byte0Rw (D : List (Nat × Ty)) (b x : Nat) : Option HInst :=
  if b == 248 && D.any (·.1 == x) then some (.base (.bin .evmByte (.imm 256 0) (.var x))) else none

/-- The exponent `j ≥ 1` of an immediate `2 ^ j` of 256 bits (Sonatina's `nontrivial_pow2_shift`: a multiplication or a division
    by 1 is left alone). -/
def shiftOf? : Operand → Option Nat
  | .imm 256 c => (pow2? c).filter (· != 0)
  | _ => none

/-- A multiplication by `2 ^ j`, the immediate on the left first (Sonatina's `mul_pow2_rewrite`). -/
def mulRw (a b : Operand) : Option HInst :=
  match shiftOf? a with
  | some j => some (.base (.bin .shl (.imm 256 j) b))
  | none => (shiftOf? b).map fun j => .base (.bin .shl (.imm 256 j) a)

/-- An EVM division by `2 ^ j`. -/
def udivRw (a b : Operand) : Option HInst := (shiftOf? b).map fun j => .base (.bin .shr (.imm 256 j) a)

/-- An EVM remainder by `2 ^ j`. -/
def umodRw (a b : Operand) : Option HInst := (shiftOf? b).map fun j => .base (.bin .and a (.imm 256 (2 ^ j - 1)))

/-- A statement `v = cmp a b`. -/
def cmpOf? (s : HStmt) : Option (Nat × Ty × CmpOp × Operand × Operand) :=
  match s.dsts, s.inst with
  | [(v, ty)], .base (.cmp op a b) => some (v, ty, op, a, b)
  | _, _ => none

/-- Decidable list membership without importing Mathlib. -/
private def decMem {α : Type} [DecidableEq α] (a : α) : (l : List α) → Decidable (a ∈ l)
  | [] => isFalse (by simp)
  | x :: xs =>
    if h : a = x then isTrue (by simp [h])
    else match decMem a xs with
      | isTrue ht => isTrue (by simp [ht])
      | isFalse hf => isFalse (by simp [h, hf])

local instance {α : Type} [DecidableEq α] (a : α) (l : List α) : Decidable (a ∈ l) := decMem a l

/-- `v = eq x 0` of a value declared `i256` (so of 256 bits: `eq` is stuck on any other width, `is_zero` is not): `is_zero x`. -/
def eqzRw (D : List (Nat × Ty)) (s : HStmt) : Option HInst :=
  match cmpOf? s with
  | some (_, _, .eq, .var x, .imm w c) =>
    if w == 256 && c == 0 && decide ((x, Ty.int 256) ∈ D) then some (.base (.isZero (.var x))) else none
  | _ => none

/-- The instruction the statement `s` is rewritten to, given the statement `prev` before it. -/
def rewriteBin (D : List (Nat × Ty)) (prev : Option HStmt) (s : HStmt) : Option HInst :=
  match binOf? s with
  | some (_, _, .and, .var t, .imm w c) => if w == 256 && c == 255 then prev.bind (byteRw t) else none
  | some (_, _, .sar, .imm w k, .var t) =>
    if w == 256 then
      match prev.bind (sextRw k t) with
      | some i => some i
      | none => prev.bind (sarRw D k t)
    else none
  | some (_, _, .shr, .imm w b, .var t) =>
    if w == 256 then
      match prev.bind (shrRw b t) with
      | some i => some i
      | none => byte0Rw D b t
    else none
  | some (_, _, .shl, .imm w b, .var t) => if w == 256 then prev.bind (shlRw b t) else none
  | some (_, _, .mul, a, b) => mulRw a b
  | some (_, _, .evmUdiv, a, b) => udivRw a b
  | some (_, _, .evmUmod, a, b) => umodRw a b
  | _ => none

def rewriteInst (D : List (Nat × Ty)) (prev : Option HStmt) (s : HStmt) : Option HInst :=
  match rewriteBin D prev s with
  | some i => some i
  | none => eqzRw D s

/-- The instructions that give values and keep the state, whatever the environment: the pure ones (`HInst.Pure` but `clz`/`ctz`, which
    read the fork, `evm_keccak256_words`, and the ones with two results) and `sym_addr` (`stepInst_keeps`). -/
def keepsState : HInst → Bool
  | .base (.bin ..) | .base (.cmp ..) | .base (.isZero _) | .base (.not _) | .base (.neg _) | .base (.sat ..)
  | .base (.cast ..) | .base (.select ..) | .base (.blackBox _) | .base (.symAddr _) | .truncNuw .. | .bswap _ => true
  | _ => false

/-- A statement a rule reads as the first of a pair: a shift by an immediate. -/
def shiftImm (s : HStmt) : Bool :=
  match binOf? s with
  | some (_, _, op, .imm _ _, _) => op == .shr || op == .shl || op == .sar
  | _ => false

/-- The statement the next one reads as its predecessor: `s`, or the one before `s` when `s` keeps the state, is itself no first of
    a pair, and defines neither the result of that statement nor a variable it reads (the shifts of a pair may have such a
    statement between them: the pass leaves a hoisted `sym_addr` there). -/
def nextPrev (prev : Option HStmt) (s : HStmt) : Option HStmt :=
  match prev.bind binOf? with
  | some (t, _, _, _, xo) =>
    if keepsState s.inst && !shiftImm s && s.dsts.all (fun d => d.1 != t && notVar xo d.1) then prev else some s
  | none => some s

/-- The statements of a block with each rewrite applied, `prev` the original statement before the first (`nextPrev` for the next). -/
def rwGo (D : List (Nat × Ty)) : Option HStmt → List HStmt → List HStmt
  | _, [] => []
  | prev, s :: rest =>
    (match rewriteInst D prev s with
      | some i' => (⟨s.dsts, i'⟩ : HStmt)
      | none => s) :: rwGo D (nextPrev prev s) rest

def rwBlock (D : List (Nat × Ty)) (b : HBlock) : HBlock := { b with body := rwGo D none b.body }

/-- `f` with each statement rewritten by its predecessor's. -/
def rwFunc (f : HFunc) : HFunc := { f with blocks := f.blocks.map (rwBlock (Cfg.declsOf f)) }

/-! ## The check -/

/-- `f₂` is `f₁` with the rewrites applied (hop A) and the dead statements removed (hop B), or with the rewrites applied, the uses
    of the casts `bitcast (bitcast x i256) i1` replaced by `x` (`CastAlias`) and the dead statements removed. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  decide (DeclsNodup f₁) &&
    (AdceH.checkFunc structs globals (rwFunc f₁) f₂ || CastAlias.checkFunc structs globals (rwFunc f₁) f₂)

/-- Why a pair is refused (a diagnostic). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Option String :=
  match AdceH.whyFunc structs globals (rwFunc f₁) f₂ with
  | none => none
  | some w =>
    if (CastAlias.aliases (rwFunc f₁) f₂).isEmpty then some w
    else CastAlias.whyFunc structs globals (rwFunc f₁) f₂

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its rewrites applied. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals f f'

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.ScalarCanon
