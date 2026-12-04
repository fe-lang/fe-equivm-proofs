import Mathlib.Data.ZMod.Basic
import Fe.Sonatina.Cfg.IntVars
import Fe.Sonatina.Stage3.Steps.GepFold

/-!
# The arithmetic of addresses in H, with no state (`s3/loops`)

The addresses `loop_strength_reduce` computes are built from a base (a pointer, or an `i256` integer that stands for an address), an
induction variable that is an integer, and `gep`, `bitcast`, `ptr_to_int`, `add`, `sub` and `mul` over them.  In H each of those keeps
the pointer's origin and moves its offset modulo `2 ^ 256`, and none reads the state when the operands that must be integers are:
the word of an integer is its number.  This file is that arithmetic as functions of values (`addrF`, `arithV`, `castV`, `gepV`), and
the facts that H's `binVal`, `castVal` and `gepOffset` are those functions at the operands the checker admits.  Congruences modulo
`2 ^ 256` are equalities in `ZMod (2 ^ 256)` (`Z`), where `ring` does the arithmetic.
-/

namespace Fe.Sonatina.Stage3.Place.LsrVal

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- The integers modulo `2 ^ 256`. -/
abbrev Z : Type := ZMod (2 ^ 256)

theorem cg_iff {x y : Nat} : x % 2 ^ 256 = y % 2 ^ 256 ↔ (x : Z) = (y : Z) :=
  (ZMod.natCast_eq_natCast_iff' x y (2 ^ 256)).symm

theorem natCast_negMod (x : Nat) : ((2 ^ 256 - x % 2 ^ 256 : Nat) : Z) = -(x : Z) := by
  have h : x % 2 ^ 256 ≤ 2 ^ 256 := (Nat.mod_lt _ (by positivity)).le
  rw [Nat.cast_sub h, ZMod.natCast_mod]
  have : ((2 ^ 256 : Nat) : Z) = 0 := ZMod.natCast_self (2 ^ 256)
  rw [this]
  ring

theorem wrap_cast (n : Int) : ((wrap 256 n : Nat) : Z) = (n : Z) := by
  unfold wrap
  have h : 0 ≤ n % (2 ^ 256 : Int) := Int.emod_nonneg _ (by positivity)
  have h2 : (((n % (2 ^ 256 : Int)).toNat : Nat) : Int) = n % (2 ^ 256 : Int) := Int.toNat_of_nonneg h
  have h3 := ZMod.intCast_mod n (2 ^ 256)
  rw [← Int.cast_natCast, h2]
  simpa using h3

theorem wrap_lt256 (n : Int) : wrap 256 n < 2 ^ 256 := by
  unfold wrap
  have : n % (2 ^ 256 : Int) < 2 ^ 256 := Int.emod_lt_of_pos _ (by positivity)
  omega

/-- Two naturals below `2 ^ 256` that are equal modulo it are equal. -/
theorem nat_eq_of_cast {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (h : (x : Z) = (y : Z)) : x = y := by
  have := cg_iff.mpr h
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem eval_add_z (a b : Nat) : ((BinOp.add.eval 256 a b : Nat) : Z) = (a : Z) + b := by
  simp only [BinOp.eval]
  rw [wrap_cast]
  push_cast
  rfl

theorem eval_sub_z (a b : Nat) : ((BinOp.sub.eval 256 a b : Nat) : Z) = (a : Z) - b := by
  simp only [BinOp.eval]
  rw [wrap_cast]
  push_cast
  rfl

theorem eval_mul_z (a b : Nat) : ((BinOp.mul.eval 256 a b : Nat) : Z) = (a : Z) * b := by
  simp only [BinOp.eval]
  rw [wrap_cast]
  push_cast
  rfl

theorem eval_add_nat (a b : Nat) : BinOp.add.eval 256 a b = (a + b) % 2 ^ 256 := by
  refine nat_eq_of_cast (by simp only [BinOp.eval]; exact wrap_lt256 _) (Nat.mod_lt _ (by positivity)) ?_
  rw [eval_add_z, ZMod.natCast_mod]; push_cast; rfl

/-! ## Addresses -/

/-- The address `d` bytes from the base value: a pointer keeps its origin, an integer is the 256-bit integer. -/
def addrF : H.Val → Nat → H.Val
  | .ptr b o, d => .ptr b ((o + d) % 2 ^ 256)
  | .int _ n, d => .int 256 ((n + d) % 2 ^ 256)
  | v, _ => v

/-- A base value that `addrF` leaves as it is for `d = 0`: a pointer below `2 ^ 256`, a 256-bit integer below `2 ^ 256`. -/
def AddrOk : H.Val → Prop
  | .ptr _ o => o < 2 ^ 256
  | .int w n => w = 256 ∧ n < 2 ^ 256
  | _ => False

theorem addrF_congr (v : H.Val) {d d' : Nat} (h : (d : Z) = (d' : Z)) : addrF v d = addrF v d' := by
  have h' : d % 2 ^ 256 = d' % 2 ^ 256 := cg_iff.mpr h
  cases v <;> simp only [addrF]
  · congr 1; rw [Nat.add_mod, h', ← Nat.add_mod]
  · congr 1; rw [Nat.add_mod, h', ← Nat.add_mod]

theorem addrF_addrF (v : H.Val) (d k : Nat) : addrF (addrF v d) k = addrF v (d + k) := by
  cases v <;> simp only [addrF]
  · congr 1; rw [Nat.mod_add_mod, Nat.add_assoc]
  · congr 1; rw [Nat.mod_add_mod, Nat.add_assoc]

theorem addrF_zero {v : H.Val} (h : AddrOk v) : addrF v 0 = v := by
  cases v with
  | ptr b o => simp only [AddrOk] at h; simp only [addrF, Nat.add_zero, Nat.mod_eq_of_lt h]
  | int w n => obtain ⟨rfl, hn⟩ := h; simp only [addrF, Nat.add_zero, Nat.mod_eq_of_lt hn]
  | agg _ => exact h.elim
  | cref _ _ _ => exact h.elim

/-! ## Arithmetic -/

/-- `add`, `sub` and `mul` with an integer second operand (and, for `mul`, first), on values, with no state: what `H.binVal` gives
    there. -/
def arithV (op : BinOp) : H.Val → H.Val → Option H.Val
  | .int w a, .int w' b => if w = w' then some (.int w (op.eval w a b)) else none
  | .ptr blk o, .int w k =>
    if w = 256 then
      match op with
      | .add => some (.ptr blk ((o + k) % 2 ^ 256))
      | .sub => some (.ptr blk ((o + (2 ^ 256 - k % 2 ^ 256)) % 2 ^ 256))
      | _ => none
    else none
  | _, _ => none

/-- `H.binVal` at an integer second operand (`add`, `sub`; `mul` also needs an integer first one) is `arithV`, whatever the state. -/
theorem binVal_arithV (st : H.State) {op : BinOp} (hop : op = .add ∨ op = .sub ∨ op = .mul) {x y : H.Val}
    (hy : ∃ w k, y = .int w k) (hx : op = .mul → ∃ w a, x = .int w a) : H.binVal st op x y = arithV op x y := by
  obtain ⟨w, k, rfl⟩ := hy
  cases x with
  | int w' a =>
    rcases hop with rfl | rfl | rfl <;> by_cases h : w' = w <;>
      simp [H.binVal, arithV, h, H.Val.bits, BinOp.generic] <;> simp [Ne.symm h]
  | ptr blk o =>
    by_cases h : w = 256
    · subst h
      rcases hop with rfl | rfl | rfl
      · simp [H.binVal, arithV, H.ptrBin, H.Val.bits, BinOp.generic]
      · simp [H.binVal, arithV, H.ptrBin, H.Val.bits, BinOp.generic]
      · obtain ⟨_, _, hh⟩ := hx rfl; cases hh
    · simp [H.binVal, arithV, h, H.Val.bits, BinOp.generic, Ne.symm h]
  | agg _ => by_cases h : (0 : Nat) = w <;> simp [H.binVal, arithV, H.Val.bits, BinOp.generic, h]
  | cref _ _ _ => by_cases h : (0 : Nat) = w <;> simp [H.binVal, arithV, H.Val.bits, BinOp.generic, h]

theorem arithV_add_addrF {vb : H.Val} (hvb : AddrOk vb) {d m d' : Nat} (h : (d : Z) + (m : Z) = (d' : Z)) :
    arithV .add (addrF vb d) (.int 256 m) = some (addrF vb d') := by
  have h' : (d + m) % 2 ^ 256 = d' % 2 ^ 256 := cg_iff.mpr (by push_cast; exact h)
  cases vb with
  | ptr b o =>
    simp only [addrF, arithV, if_true, Option.some.injEq, Val.ptr.injEq, true_and]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, h', ← Nat.add_mod]
  | int w n =>
    obtain ⟨rfl, -⟩ := hvb
    simp only [addrF, arithV, if_true, Option.some.injEq, Val.int.injEq, true_and, eval_add_nat]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod, h', ← Nat.add_mod]
  | agg _ => exact hvb.elim
  | cref _ _ _ => exact hvb.elim

theorem eval_sub_nat (a b : Nat) : BinOp.sub.eval 256 a b = (a + (2 ^ 256 - b % 2 ^ 256)) % 2 ^ 256 := by
  refine nat_eq_of_cast (by simp only [BinOp.eval]; exact wrap_lt256 _) (Nat.mod_lt _ (by positivity)) ?_
  rw [eval_sub_z, ZMod.natCast_mod, Nat.cast_add, natCast_negMod]; ring

theorem arithV_sub_addrF {vb : H.Val} (hvb : AddrOk vb) {d m d' : Nat} (h : (d : Z) - (m : Z) = (d' : Z)) :
    arithV .sub (addrF vb d) (.int 256 m) = some (addrF vb d') := by
  have key : ∀ o : Nat, ((o + d) % 2 ^ 256 + (2 ^ 256 - m % 2 ^ 256)) % 2 ^ 256 = (o + d') % 2 ^ 256 := fun o => by
    refine cg_iff.mpr ?_
    rw [Nat.cast_add, natCast_negMod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add]
    linear_combination h
  cases vb with
  | ptr b o => simp only [addrF, arithV, if_true, Option.some.injEq, Val.ptr.injEq, true_and]; exact key o
  | int w n =>
    obtain ⟨rfl, -⟩ := hvb
    simp only [addrF, arithV, if_true, Option.some.injEq, Val.int.injEq, true_and, eval_sub_nat]
    rw [key n]
  | agg _ => exact hvb.elim
  | cref _ _ _ => exact hvb.elim

/-- A cast of an address-shaped value, with no state. -/
def castV (op : CastOp) (ty : Ty) : H.Val → Option H.Val
  | .ptr b o => some (.ptr b o)
  | .int w v => some (match ty with
      | .ptr _ => .int 256 v
      | _ => .int ty.bits (op.eval w v ty.bits))
  | _ => none

/-- `bitcast` to a pointer type and `ptr_to_int` to `i256` are `castV`, whatever the state. -/
theorem castVal_castV (st : H.State) {op : CastOp} {ty : Ty}
    (h : (op = .bitcast ∧ ∃ t, ty = .ptr t) ∨ (op = .ptrToInt ∧ ty = .int 256)) (x : H.Val) :
    H.castVal st op x ty = castV op ty x := by
  rcases h with ⟨rfl, t, rfl⟩ | ⟨rfl, rfl⟩ <;> cases x <;>
    simp [H.castVal, castV, Ty.value, Ty.bits, widths, H.State.word, H.Val.word, H.Val.bits]

theorem castV_addrF {op : CastOp} {ty : Ty} (h : (op = .bitcast ∧ ∃ t, ty = .ptr t) ∨ (op = .ptrToInt ∧ ty = .int 256))
    {vb : H.Val} (hvb : AddrOk vb) (d : Nat) : castV op ty (addrF vb d) = some (addrF vb d) := by
  rcases h with ⟨rfl, t, rfl⟩ | ⟨rfl, rfl⟩
  · cases vb with
    | ptr b o => simp [addrF, castV]
    | int w n => obtain ⟨rfl, -⟩ := hvb; simp [addrF, castV]
    | agg _ => exact hvb.elim
    | cref _ _ _ => exact hvb.elim
  · cases vb with
    | ptr b o => simp [addrF, castV]
    | int w n =>
      obtain ⟨rfl, -⟩ := hvb
      simp only [addrF, castV, Ty.bits, Option.some.injEq, Val.int.injEq, true_and, CastOp.eval]
      have : wrap 256 (((n + d) % 2 ^ 256 : Nat) : Int) = (n + d) % 2 ^ 256 :=
        nat_eq_of_cast (wrap_lt256 _) (Nat.mod_lt _ (by positivity)) (by rw [wrap_cast, Int.cast_natCast])
      rw [this]
    | agg _ => exact hvb.elim
    | cref _ _ _ => exact hvb.elim

/-! ## `gep` -/

/-- The stride of a `gep` through `*τ` (or into an array `τ`) with first index 0: the size of the element, when `τ` has a size. -/
def gepStride (structs : List (String × List Ty)) : Ty → Option Nat
  | .array e n => (H.sizeOf structs H.sizeFuel (.array e n)).bind fun _ => H.sizeOf structs H.sizeFuel e
  | .ptr e => (H.sizeOf structs H.sizeFuel (.ptr e)).bind fun _ => H.sizeOf structs H.sizeFuel e
  | _ => none

/-- A `gep` of an address value with the indices `0` and an integer, with no state. -/
def gepV (structs : List (String × List Ty)) (τ : Ty) : H.Val → H.Val → Option H.Val
  | .ptr blk o, .int _ m => (gepStride structs τ).map fun sz => .ptr blk ((o + m * sz) % 2 ^ 256)
  | .int _ n, .int _ m => (gepStride structs τ).map fun sz => .int 256 ((n + m * sz) % 2 ^ 256)
  | _, _ => none

theorem gepV_addrF {structs : List (String × List Ty)} {τ : Ty} {sz : Nat} (h : gepStride structs τ = some sz)
    {vb : H.Val} (hvb : AddrOk vb) (w m : Nat) : gepV structs τ vb (.int w m) = some (addrF vb (m * sz)) := by
  cases vb with
  | ptr b o => simp [gepV, addrF, h, Nat.add_comm]
  | int w' n => simp [gepV, addrF, h]
  | agg _ => exact hvb.elim
  | cref _ _ _ => exact hvb.elim

theorem gepOffset_stride {structs : List (String × List Ty)} {τ : Ty} {sz : Nat} (h : gepStride structs τ = some sz)
    (w : H.Val → Nat) (hw : ∀ w1 v, w (.int w1 v) = v) (w1 m : Nat) :
    gepOffset structs w (.ptr τ) [.int 256 0, .int w1 m] = some (m * sz) := by
  cases τ with
  | array e n =>
    simp only [gepStride] at h
    obtain ⟨s0, hs0, hs1⟩ := Option.bind_eq_some_iff.mp h
    simp [gepOffset, hs0, hs1, hw]
  | ptr e =>
    simp only [gepStride] at h
    obtain ⟨s0, hs0, hs1⟩ := Option.bind_eq_some_iff.mp h
    simp [gepOffset, hs0, hs1, hw]
  | _ => simp [gepStride] at h

end Fe.Sonatina.Stage3.Place.LsrVal
