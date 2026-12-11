import Fe.Sonatina.Cfg.RenOp
import Fe.Sonatina.Global
import Fe.Sonatina.H.Layout
import Fe.Sonatina.H.Skel
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# EVM legalization, the core tier (`s3/s7a`, pass `evm_legalize`)

The check of Sonatina's `evm_legalize` (`crates/codegen/src/transform/evm/legalize.rs`) on H, for the
rewrites that every contract needs:

* **types**: `iN` (`N` = 8, 16, 32, 64, 128) becomes `i256` in every parameter, result, phi, statement
  result and in the types a statement names (`alloca`, `gep`, `mload`, `mstore`, a cast's target), and
  `*iN` becomes `*i256`; `i1`, `i256`, pointers to the same, and aggregates are unchanged.  An
  immediate `c.iN` becomes `c.i256`.  A struct or array a function touches has only `i256` and
  pointer leaves (`stableTy`), so the struct table is the same on both sides;
* **`zext x T`** is `or x 0.i256`, or `bitcast x i256` for an `i1` source;
* **`trunc x iN`** is `and x (2^N - 1)`, after `or x 0` if `x` is narrow; the mask is dropped (`or x 0`)
  when `x` is a 256-bit value that an earlier statement *of the same block* bounds below `2^N`:
  `shr c _` with `256 - c ≤ N`, `and _ m` with `m` a low mask of at most `N` bits, a `bitcast` or `zext`
  of an `i1`, or an immediate below `2^N` (`value_fits_narrow_locally`, of which this is the part that
  does not need the width tags);
* **`uaddo a b`** at 256 bits is `s = add a b; f = lt s a`, **`usubo a b`** is `s = sub a b; f = lt a b`;
* every other statement is the input's with its types and immediates widened (`inPlaceWhy`: the
  instruction kinds the pass leaves alone at 256 bits, `i1` and pointers).

Tier C adds the narrow operations (`Narrow.lean`): `add`, `sub`, `mul`, `shl` of narrow operands are the
256-bit operation then `and` with the mask; `and`, `or`, `xor`, `shr`, unsigned comparisons and `is_zero`
stay in place, widened; narrow `not` is `xor` with the mask; `sext` is `shl (256 - K)`, `sar (256 - K)`
(then the mask for a narrow result); a narrow `mstore` stores the widened value at `i256`; narrow `uaddo`,
`usubo`, `umulo` are the 256-bit operation, the mask and the flag (`ne` raw masked, or `lt a b`).

Tier S7b adds, on top of tier C: the overflow divisions (`evm_udivo` is `evm_udiv` and `eq b 0`), narrow
and aggregate `mload`, `trunc_nuw` (`or x 0`), narrow `sar` (the sign extension, the shift, the mask),
`mstore` at `i1` (a `bitcast`, then an `i256` store), `evm_mstore8`/`evm_udiv`/`evm_umod` of narrow
operands in place, `bswap` (a halving step per half: `shr`, mask, mask, `shl`, `or`), `ctz`
(`not`/`xor`, `sub 1`, `and`, `clz`, `sub 256`) and the signed comparisons of narrow operands (both
sign-extended, then `slt`/`sgt`; `sle`/`sge` add `is_zero`).  The proofs of the narrow `mload`,
`trunc_nuw` and `ctz` use the rules of H in `H/NarrowFacts.lean`.

What the checker still rejects, with the reason: `neg`, division and `clz` on narrow values, a changed
struct table (tier 2), the signed overflow operations, `evm_sdiv`/`evm_smod` (the pass copies them to a
new id), `evm_sdivo`, `select` (the pass lowers it to
`xor`/`and`/`xor`, which drops a pointer's origin: **not provable as H stands**), generic division
(stuck in H), `sat`, and the `umulo` whose flag the pass folds into a later statement.

The input must be well typed for H (`inPlaceWhy` and the windows): an ill-typed narrow program is
stuck in the input while the widened output runs, which no refinement excuses.  `infer` reads the
renaming off the output (the ids the windows define); `whyWith` checks every window against it, and is
what the proof trusts.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Fe Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## Types -/

/-- The integer widths the pass widens to 256 bits. -/
def narrow (n : Nat) : Bool := n == 8 || n == 16 || n == 32 || n == 64 || n == 128

/-- The type is a narrow integer. -/
def narrowTy : Ty → Bool
  | .int n => narrow n
  | _ => false

/-- The width an `iN` has after the pass. -/
def wbits (n : Nat) : Nat := if narrow n then 256 else n

/-- The width an `iN` has as a member of an aggregate after the pass: an `i1` member is a word too. -/
def wmem (n : Nat) : Nat := if narrow n || n == 1 then 256 else n

/-- A value's type after the pass: the members of an array (and of a struct, in the struct table) are
    words, `i1` included. -/
def legalTy : Ty → Ty
  | .int n => .int (wbits n)
  | .ptr t => .ptr (legalTy t)
  | .array e n => .array (match e with | .int k => .int (wmem k) | e => legalTy e) n
  | t => t

/-- A member's type after the pass. -/
def legalMem : Ty → Ty
  | .int n => .int (wmem n)
  | t => legalTy t

/-- The struct `n` of `T'` has the fields of `T`'s widened: the pass has touched it.  (The pass
    widens a struct type only if a value of the module reaches it, so an unused one keeps its
    narrow members.) -/
def nameOk (T' T : List (String × List Ty)) (n : String) : Bool :=
  decide (T'.lookup n = (T.lookup n).map (·.map legalMem))

/-- The struct types `t` reaches through arrays and fields, within `fuel` levels, are touched.  A
    pointer's pointee is not looked into (`gepIn` does for a `gep`). -/
def tyIn (T' T : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int _ => true
  | _, .ptr _ => true
  | 0, .struct _ => false
  | 0, .array .. => false
  | f + 1, .struct n =>
    nameOk T' T n && match T.lookup n with | some fs => fs.all (tyIn T' T f) | none => true
  | f + 1, .array e _ => tyIn T' T f e
  | _, .objRef _ => false
  | _, .enum _ => false
  | _, _ => true

/-- The struct types a `gep`'s path visits are touched: through a pointer or an array, and through
    a struct by an immediate index. -/
def gepIn (T' T : List (String × List Ty)) : Ty → List Operand → Bool
  | _, [] => true
  | .ptr e, _ :: rest | .array e _, _ :: rest => tyIn T' T sizeFuel e && gepIn T' T e rest
  | .struct n, .imm _ k :: rest =>
    nameOk T' T n && match T.lookup n with
      | some fs => fs.all (tyIn T' T sizeFuel) &&
          match fs[k]? with | some f => gepIn T' T f rest | none => true
      | none => true
  | .struct _, _ :: _ => false
  | _, _ :: _ => true

/-- A type the pass leaves alone and H can hold in memory: `i256`, a pointer (whatever it points
    to), a struct or array of such, within `fuel` levels. -/
def stableTy (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int n => n == 256
  | _, .ptr _ => true
  | 0, _ => false
  | fuel + 1, .struct name => match structs.lookup name with
    | some tys => tys.all fun t => stableTy structs fuel t
    | none => false
  | fuel + 1, .array elem _ => stableTy structs fuel elem
  | _ + 1, _ => false

/-- A type a variable of the tier has: an integer of a Sonatina width, a pointer to such a type, or
    a struct or array of H's types (`Ty.hType`, whose members may be narrow or `i1`). -/
def coreTy (structs : List (String × List Ty)) : Ty → Bool
  | .int n => widths.contains n
  | .ptr t => coreTy structs t
  | t => Ty.hType structs sizeFuel t

/-- A value of type `a` is accepted where `b` is declared: two scalars of one width (a pointer is a
    word: `Val.fitsIn`), or one aggregate type. -/
def compat (structs : List (String × List Ty)) (a b : Ty) : Bool :=
  if Ty.value a then Ty.value b && a.bits == b.bits else decide (a = b) && Ty.hType structs sizeFuel a

/-! ## Operands -/

/-- The type an operand has: a variable's declared one, an immediate's. -/
def opTy (decls : List (Nat × Ty)) : Operand → Option Ty
  | .var x => decls.lookup x
  | .imm n _ => some (.int n)

/-- An immediate of a Sonatina width is in range of it. -/
def immOk : Operand → Bool
  | .var _ => true
  | .imm n c => widths.contains n && decide (c < 2 ^ n)

/-- The operand evaluates to a scalar of a value type (an aggregate or an unbound variable is stuck). -/
def valOp (decls : List (Nat × Ty)) (o : Operand) : Bool := immOk o && (opTy decls o).any Ty.value

/-- The width of a scalar operand. -/
def opBits (decls : List (Nat × Ty)) (o : Operand) : Option Nat :=
  if valOp decls o then (opTy decls o).map Ty.bits else none

/-- The renaming of the output: the ids the rewritten statements' results are given. -/
def renId (ps : List (Nat × Nat)) (x : Nat) : Nat := (ps.lookup x).getD x

/-- An operand of the output: renamed, an immediate widened. -/
def wop (ρ : Nat → Nat) : Operand → Operand
  | .var x => .var (ρ x)
  | .imm n c => .imm (wbits n) c

/-- The instruction as the pass leaves it: operands renamed and widened, the types it names
    widened. -/
def _root_.Fe.Sonatina.H.HInst.legalize (g : Operand → Operand) : HInst → HInst
  | .base (.alloca ty) => .base (.alloca (legalTy ty))
  | .base (.mload a ty) => .base (.mload (g a) (legalTy ty))
  | .base (.mstore a v ty) => .base (.mstore (g a) (g v) (legalTy ty))
  | .base (.cast op a ty) => .base (.cast op (g a) (legalTy ty))
  | .gep ty b idxs => .gep (legalTy ty) (g b) (idxs.map g)
  | i => i.mapOps g

/-- A statement the pass leaves in its place, with its types and immediates widened. -/
def legalStmt (ρ : Nat → Nat) (s : HStmt) : HStmt :=
  ⟨s.dsts.map fun d => (d.1, legalTy d.2), s.inst.legalize (wop ρ)⟩

/-- The `n`-bit low masks the compiler tests for (`low_mask_bits`). -/
def maskBits (c : Nat) : Option Nat := [1, 8, 16, 32, 64, 128, 256].find? fun b => c == 2 ^ b - 1

/-! ## The statements the pass leaves in place -/

/-- Why a call statement is not typed as H needs: the callee is a function of the input with scalar
    parameters and results, and the arguments and results have the callee's widths. -/
def callWhy (structs : List (String × List Ty)) (M : HModule) (D : List (Nat × Ty)) (s : HStmt)
    (g : String) (args : List Operand) : Option String :=
  match M.funcN g with
  | none => some "a call to an unknown function"
  | some callee =>
    if !(callee.params.all (fun p => Ty.value p.2)) || !(callee.rets.all Ty.value) then
      some "a call to a function with an aggregate signature"
    else if args.length == callee.params.length && args.all (valOp D) &&
        (args.zip callee.params).all (fun (a, p) => (opTy D a).any (fun t => compat structs t p.2)) &&
        s.dsts.length == callee.rets.length &&
        (s.dsts.zip callee.rets).all (fun (d, r) => compat structs d.2 r) then none
    else some "a call's arguments or results differ from the callee's signature"

/-- Why an input statement is not one the pass leaves alone at the tier's widths, or `none` if it is,
    typed so that H runs it: every operand a scalar of a value type, widths as `stepInst` needs them,
    results of the types `bindVals` accepts.  The instruction kinds are those `legalize_inst` does not
    rewrite when every operand and result is `i1`, `i256`, a pointer or a stable aggregate. -/
def inPlaceWhy (structs : List (String × List Ty)) (M : HModule) (D : List (Nat × Ty)) (s : HStmt) :
    Option String :=
  let v := valOp D
  let bits := opBits D
  let cv (o : Operand) : Bool := v o && (bits o == some 256 || bits o == some 1)
  let word (t : Ty) : Bool := Ty.value t && t.bits == 256
  let one (p : Ty → Bool) : Bool := match s.dsts with | [d] => p d.2 | _ => false
  let agg (t : Ty) : Bool := !Ty.value t && Ty.hType structs sizeFuel t
  let stab (t : Ty) : Bool := !Ty.value t && stableTy structs sizeFuel t
  match s.inst with
  | .base (.bin op a b) =>
    if op.generic then some "a generic division (stuck in H)"
    else if op == .evmSdiv || op == .evmSmod then
      some "evm_sdiv or evm_smod (the pass copies it to a new id)"
    else if op == .add || op == .sub || op == .mul || op == .shl || op == .shr || op == .sar ||
        op == .evmUdiv || op == .evmUmod || op == .evmExp || op == .evmByte ||
        op == .evmSignExtend then
      if bits a == some 256 && bits b == some 256 && one word then none
      else some "a bin on narrow or ill-typed operands (tier 3)"
    else
      if (bits a == some 256 || bits a == some 1) && bits b == bits a &&
          one (fun t => Ty.value t && some t.bits == bits a) then none
      else some "a bitwise op on narrow or ill-typed operands (tier 3)"
  | .base (.cmp op a b) =>
    let signed := op == .slt || op == .sgt || op == .sle || op == .sge
    if (bits a == some 256 || (!signed && bits a == some 1)) && bits b == bits a &&
        one (fun t => t == .int 1) then none
    else some "a comparison on narrow or ill-typed operands (tier 3)"
  | .base (.isZero a) =>
    if (bits a == some 256 || bits a == some 1) && one (fun t => t == .int 1) then none
    else some "is_zero of a narrow or ill-typed operand (tier 3)"
  | .base (.not a) =>
    if bits a == some 256 && one word then none else some "not of a narrow or ill-typed operand (tier 3)"
  | .base (.neg _) => some "neg (the pass rewrites it to sub)"
  | .base (.clz a) =>
    if bits a == some 256 && one word then none
    else some "a clz of a narrow or ill-typed operand (tier 3)"
  | .base (.ctz _) => some "a ctz outside the tier (an operand that is not narrow or 256 bits, or an i1)"
  | .base (.ovf _ _ _) => some "an overflow operation outside uaddo and usubo at 256 bits"
  | .base (.sat ..) => some "a saturating operation"
  | .base (.select ..) => some "select (lowered to xor/and/xor, which drops a pointer's origin)"
  | .base (.evm op args) =>
    if op == .codeLoad then some "an evm_code_load that is not one i256 result of a word operand"
    else match op.arity with
      | none => some "an EVM operation H does not define"
      | some (n, r) =>
        if args.length == n && args.all cv && s.dsts.length == r && s.dsts.all (fun d => word d.2) then
          none
        else if op == .mstore8 && s.dsts.isEmpty &&
            (match args with
              | [a, x] => cv a && v x && (match bits x with | some k => narrow k | none => false)
              | _ => false) then none
        else some "an evm operation with the wrong operands or results"
  | .base (.mload a ty) =>
    if !(bits a == some 256) then some "an mload address that is not a word"
    else if Ty.value ty then
      if ty.bits == 256 && one (fun t => compat structs t ty) then none
      else if ty.bits == 1 then some "an i1 typed load of a result of another type"
      else some "a narrow typed load of a result of another type"
    else if stab ty then (if one (· == ty) then none else some "an aggregate mload of another type")
    else if agg ty then some "an aggregate load with narrow or i1 members"
    else some "an mload at a type outside the tier"
  | .base (.mstore a x ty) =>
    if !(bits a == some 256) || !s.dsts.isEmpty then some "an mstore address that is not a word"
    else if Ty.value ty then
      if (ty.bits == 256 || narrowTy ty) && bits x == some ty.bits then none
      else some "an mstore at an i1 or of a value of another width (tier C)"
    else if agg ty then
      match x with
      | .var y => if D.lookup y == some ty then none else some "an aggregate mstore of another type"
      | .imm .. => some "an aggregate mstore of an immediate"
    else some "an mstore at a type outside the tier"
  | .base (.memzero d l) =>
    if cv d && cv l && s.dsts.isEmpty then none else some "a memzero with ill-typed operands"
  | .base (.malloc a) =>
    if cv a && one word then none else some "an evm_malloc with an ill-typed operand"
  | .base (.alloca ty) =>
    if coreTy structs ty && (sizeOf structs sizeFuel ty).isSome && one word then none
    else some "an alloca of a type outside the tier"
  | .base (.symAddr _) | .base (.symSize _) =>
    if one word then none else some "a symbol operation with a result that is not a word"
  | .base (.funcPtr _) => some "get_function_ptr"
  | .base (.blackBox _) => some "black_box"
  | .base (.insertValue ..) => some "insert_value"
  | .base (.extractValue ..) => some "extract_value with a value index"
  | .base (.keccakWords ws) =>
    if ws.all cv && one word then none else some "a keccak of ill-typed operands"
  | .base (.cast op x ty) =>
    match op with
    | .ptrToInt =>
      if bits x == some 256 && ty == .int 256 && s.dsts.map (·.2) == [ty] then none
      else some "a ptr_to_int outside the tier"
    | .intToPtr =>
      if bits x == some 256 && (match ty with | .ptr _ => coreTy structs ty | _ => false) &&
          s.dsts.map (·.2) == [ty] then none
      else some "an int_to_ptr outside the tier"
    | .bitcast =>
      if (bits x == some 256 || bits x == some 1) && Ty.value ty &&
          (ty.bits == 256 || ty.bits == 1) && coreTy structs ty && s.dsts.map (·.2) == [ty] then
        if (opTy D x).any (fun xt => legalTy xt != legalTy ty) then none
        else some "a bitcast the pass drops"
      else some "a bitcast outside the tier"
    | .sext => some "sext"
    | .zext | .trunc => some "a zext or trunc outside the tier"
  | .base (.call g args) => callWhy structs M D s g args
  | .gep baseTy base idxs =>
    if (match baseTy with | .ptr _ => true | _ => false) && opTy D base == some baseTy &&
        coreTy structs baseTy && gepPathOk structs baseTy idxs && v base && idxs.all v &&
        one word then none
    else some "a gep outside the tier"
  | .mloadBytes a l =>
    if cv a && cv l && one word then none else some "an evm_mload_bytes with ill-typed operands"
  | .truncNuw a ty =>
    if ty == .int 1 && bits a == some 256 && one (· == .int 1) then none
    else some "a trunc_nuw outside the tier"
  | .aggMake .. => some "an agg.make is a window"
  | .extractConst .. => some "an extract_value is a window"
  | .enumMake .. | .enumTag .. | .enumIsVariant .. | .enumAssertVariant .. | .enumExtract ..
  | .enumGetTag .. | .enumAssertVariantRef .. | .enumProj .. => some "an enum instruction (before obj_lower)"
  | .divOvf .. => some "an overflow-reporting division (evm_udivo, evm_sdivo)"
  | .bswap _ => some "bswap (the pass lowers it to a network of shifts and masks)"
  | .objAlloc .. | .objProj .. | .objIndex .. | .objLoad .. | .objStore .. | .objStoreV ..
  | .objMaterializeStack .. => some "an obj instruction (after the pass)"
  | .constRef .. | .constProj .. | .constIndex .. | .constLoad .. =>
    some "a const instruction (after the pass)"

/-! ## The statements the pass rewrites -/

/-- The statements of the tier that have a window: `zext`, `trunc`, `uaddo`, `usubo`; the rest are
    in place. -/
inductive RK where
  | inPlace
  /-- `d.iM = zext x iM`, `x` of `k` bits. -/
  | zext (d k : Nat) (x : Operand)
  /-- `d.iN = trunc x iN`, `x` of `k` bits. -/
  | trunc (d n k : Nat) (x : Operand)
  /-- `(d.i256, f.i1) = uaddo a b` (`add`) or `usubo a b`. -/
  | ovf (add : Bool) (d f : Nat) (a b : Operand)
  /-- `(d.i256, f.i1) = umulo a b`, neither a power of two: `mul`, `ne b 0`, `evm_udiv`, `ne`, `and`. -/
  | mulo (d f : Nat) (a b : Operand)
  /-- `(d.i256, f.i1) = umulo x 2^k` (or `umulo 2^k x`): `shl k x`, `shr (256 - k) x`, `ne _ 0`. -/
  | mulp (d f : Nat) (x : Operand) (k : Nat)
  /-- `(d.i256, f.i1) = umulo x 2^k` with `x` below `2^(256-k)` by an earlier statement of the block (`fitsLocally`):
      the pass has `r = shl k x` and the flag folded to `0.i1`; the checker reads the flag as a variable
      `z = ne 0 0` after the `shl`, which the next hop (`FoldConst`) substitutes. -/
  | mulpZ (d f : Nat) (x : Operand) (k : Nat)
  /-- `d = agg.make ty args`, `fs` the field types: the output's `agg.make` of the widened type, an
      `i1` operand widened through a `bitcast` to a temporary before it; the result keeps its id. -/
  | mkAgg (d : Nat) (ty : Ty) (args : List AggArg) (fs : List Ty)
  /-- A statement with narrow operands that the pass leaves in place, its types widened: `and`, `or`,
      `xor`, `shr`, an unsigned comparison, `is_zero`. -/
  | same (d : Nat) (τ : Ty) (i : HInst)
  /-- `d.iN = not a`, `a` of `N` bits: `xor a (2^N - 1)`. -/
  | notN (d n : Nat) (a : Operand)
  /-- `d.iN = op a b` for `op` one of `add`, `sub`, `mul`, `shl`: the 256-bit `op`, then `and` with
      the mask. -/
  | arithN (d k : Nat) (op : BinOp) (a b : Operand)
  /-- `(d.iK, f.i1) = op a b` for `op` one of `uaddo`, `usubo`, `umulo` at a narrow width `K`: the
      256-bit `add`, `sub` or `mul`, `and` with the mask, and the flag (`ne` of the two for `uaddo`
      and `umulo`, `lt a b` for `usubo`). -/
  | ovfN (op : OvfOp) (d f k : Nat) (a b : Operand)
  /-- `(d.iK, f.i1) = evm_udivo a b`, `a` and `b` of `K` bits (256 or narrow): `evm_udiv a b` and
      `eq b 0`. -/
  | udivo (d f k : Nat) (a b : Operand)
  /-- `d.iM = sext a iM`, `a` of `K` bits: `shl (256 - K) a`, `sar (256 - K) _`, and with the mask
      unless `M = 256`. -/
  | sext (d k m : Nat) (a : Operand)
  /-- `mstore a x i1`: the `bitcast` of `x` to `i256` into a temporary, then `mstore a t i256`. -/
  | storeB (a x : Operand)
  /-- `d.iK = bswap a`, `K` one of 16, 32, 64, 128: the network of halving steps (`bsWin`). -/
  | bswapN (d k : Nat) (a : Operand)
  /-- `d.i1 = slt/sgt/sle/sge a b` of two `K`-bit operands: both sign-extended to 256 bits (`sextWin`), then
      `slt`/`sgt` of the extensions; `sle`/`sge` is the `is_zero` of the opposite one. -/
  | scmpN (d k : Nat) (op : CmpOp) (a b : Operand)
  /-- `d.iK = ctz a`, `K` narrow or 256: `f = xor a (2^K-1)` (`not a` at 256 bits), `b = sub a 1`, `l = and b f`,
      `c = clz l` and `d' = sub 256 c` (`ctzWin`). -/
  | ctzW (d k : Nat) (a : Operand)
  /-- `d.i256 = evm_code_load off`: one statement with the result renamed (the pass writes `alloca`, `evm_code_copy`,
      `mload` for it, which the `CodeLoad` hop reads back). -/
  | codeLoad (d : Nat) (off : Operand)
  /-- `d.i1 = mload a i1`: an `i256` load into a temporary, then `trunc_nuw` of it to `i1`. -/
  | loadB (d : Nat) (a : Operand)
  /-- `(d.iK, f.i1) = saddo a b` (`add`) or `ssubo a b` at a narrow width `K`: both operands sign-extended
      (`sextWin`), the 256-bit `add` or `sub` `s`, its low `K` bits `r`, `r` sign-extended again and `ne` of it
      and `s`. -/
  | sovfN (add : Bool) (d f k : Nat) (a b : Operand)
  /-- `(d.i256, f.i1) = saddo a b` (`add`) or `ssubo a b`: `add` or `sub`, the signs of the two operands and of
      the result (`slt _ 0`), and the flag from them (`eq` of the signs of the operands and `ne` of the result's
      for `saddo`, `ne` and `ne` for `ssubo`, `and`). -/
  | sovf (add : Bool) (d f : Nat) (a b : Operand)
  /-- `(d.iK, f.i1) = evm_sdivo a b` at a narrow width `K`: both operands sign-extended, `evm_sdiv`, the mask,
      and the flag `b = 0 or (a = MIN and b = -1)` on the operands as they are. -/
  | sdivoN (d f k : Nat) (a b : Operand)
  /-- `d.iN = trunc_nuw x iN` with `x` a word and `N` narrow: `or x 0` (the check is dropped). -/
  | truncNuw (d n : Nat) (x : Operand)
  /-- `d = mload a ty` of an aggregate type with narrow or `i1` members: in place, its types widened;
      its value is the input's with the members widened. -/
  | loadAgg (d : Nat) (ty : Ty) (a : Operand)
  /-- `d = extract_value a k` of a field that is not an `i1`: in place, with its type widened. -/
  | ext (d : Nat) (F : Ty) (a : Operand) (k : Nat)
  /-- `d.i1 = extract_value a k` of an `i1` field (a word after the pass): the word, then a `bitcast`
      to `i1`. -/
  | extB (d : Nat) (a : Operand) (k : Nat)

/-- The temporaries of an `agg.make`: one for each operand of an `i1` field. -/
def tmpCount : List AggArg → List Ty → Nat
  | .op _ :: as, F :: Fs => (if decide (F = .int 1) then 1 else 0) + tmpCount as Fs
  | _ :: as, _ :: Fs => tmpCount as Fs
  | _, _ => 0

/-- The temporaries (`bitcast` to `i256`, with the ids `ts` in turn) and the fields of the output's
    `agg.make`: an `i1` field's operand is the temporary, another operand is widened, a zero has
    the widened type. -/
def mkParts (ρ : Nat → Nat) : List AggArg → List Ty → List Nat → List HStmt × List AggArg
  | .op o :: as, F :: Fs, ts =>
    if decide (F = .int 1) then
      match ts with
      | t :: ts' =>
        let r := mkParts ρ as Fs ts'
        (⟨[(t, .int 256)], .base (.cast .bitcast (wop ρ o) (.int 256))⟩ :: r.1, .op (.var t) :: r.2)
      | [] => ([], [])
    else
      let r := mkParts ρ as Fs ts
      (r.1, .op (wop ρ o) :: r.2)
  | .zero zT :: as, _ :: Fs, ts =>
    let r := mkParts ρ as Fs ts
    (r.1, .zero (legalTy zT) :: r.2)
  | [], [], _ => ([], [])
  | _, _, _ => ([], [])

/-- The exponent of a power-of-two constant above one (the pass rewrites a full-width product by
    one specially). -/
def pow2Imm : Operand → Option Nat
  | .imm 256 c => if 1 < c && c == 2 ^ c.log2 then some c.log2 else none
  | _ => none

/-- The operands of an overflow operation `(d, f) = op a b` are words, and are not its result. -/
def ovfOk (D : List (Nat × Ty)) (d : Nat) (a b : Operand) : Bool :=
  opBits D a == some 256 && opBits D b == some 256 && decide (a ≠ .var d ∧ b ≠ .var d)

/-- The window `umulo a b` has: with a power-of-two constant (the pass looks at the right operand
    first) or without. -/
def mulRK (d f : Nat) (a b : Operand) : RK :=
  match pow2Imm b with
  | some k => .mulp d f a k
  | none =>
    match pow2Imm a with
    | some k => .mulp d f b k
    | none => .mulo d f a b

/-- An overflow operation `(d.i256, f.i1) = op a b`: `uaddo`, `usubo` and `umulo`. -/
def classifyOvf (D : List (Nat × Ty)) (d f : Nat) (op : OvfOp) (a b : Operand) : Except String RK :=
  if ovfOk D d a b then
    match op with
    | .uaddo => .ok (.ovf true d f a b)
    | .usubo => .ok (.ovf false d f a b)
    | .umulo => .ok (mulRK d f a b)
    | .saddo | .ssubo | .smulo => .error "an overflow operation outside uaddo, usubo and umulo at 256 bits"
  else .error "an overflow operation of operands that are not words, or reading its result"

/-- A statement with narrow operands the pass leaves in place with its types widened: `and`, `or`,
    `xor` and `shr` of two operands of one narrow width, an unsigned comparison of two, `is_zero`
    of one, an `mload` at a narrow integer type (the output loads an `i256`). -/
def sameOk (D : List (Nat × Ty)) (τ : Ty) : HInst → Bool
  | .base (.bin op a b) =>
    (match op with | .and | .or | .xor | .shr | .evmUdiv | .evmUmod => true | _ => false) &&
      match opBits D a with
      | some k => narrow k && opBits D b == some k && decide (τ = .int k)
      | none => false
  | .base (.cmp cop a b) =>
    (match cop with | .lt | .gt | .le | .ge | .eq | .ne => true | _ => false) &&
      match opBits D a with
      | some k => narrow k && opBits D b == some k && decide (τ = .int 1)
      | none => false
  | .base (.isZero a) =>
    match opBits D a with
    | some k => narrow k && decide (τ = .int 1)
    | none => false
  | .base (.mload a (.int k)) => opBits D a == some 256 && narrow k && decide (τ = .int k)
  | _ => false

/-- `not` of a narrow operand. -/
def notOk (D : List (Nat × Ty)) (τ : Ty) (a : Operand) : Option Nat :=
  match opBits D a with
  | some k => if narrow k && decide (τ = .int k) then some k else none
  | none => none

/-- An `agg.make` of a type of H, one field for each operand, of the type the field has. -/
def classifyMk (structs : List (String × List Ty)) (D : List (Nat × Ty)) (d : Nat) (dty ty : Ty)
    (args : List AggArg) : Except String RK :=
  match ty.fieldTys structs with
  | none => .error "an agg.make of a type with no fields"
  | some fs =>
    if decide (dty = ty) && !Ty.value ty && Ty.hType structs sizeFuel ty && args.length == fs.length &&
        (args.zip fs).all (fun (a, F) => match a with
          | .op o => if Ty.value F then valOp D o && opBits D o == some F.bits else
              (match o with | .var y => decide (D.lookup y = some F) | .imm .. => false)
          | .zero zT => decide (zT = F) && !Ty.value zT) then .ok (.mkAgg d ty args fs)
    else .error "an agg.make outside the tier"

/-- An `extract_value` of a field of an aggregate variable, to a type the field's is accepted at. -/
def classifyExt (structs : List (String × List Ty)) (D : List (Nat × Ty)) (d : Nat) (F : Ty)
    (a k : Nat) : Except String RK :=
  match D.lookup a with
  | none => .error "an extract_value of an undeclared value"
  | some A =>
    match A.fieldTys structs with
    | none => .error "an extract_value of a scalar"
    | some fs =>
      if Ty.value A || !Ty.hType structs sizeFuel A then .error "an extract_value outside the tier"
      else match fs[k]? with
        | none => .error "an extract_value past the fields"
        | some F' =>
          if !compat structs F F' then .error "an extract_value result of another type"
          else if decide (F' = .int 1) then .ok (.extB d (.var a) k) else .ok (.ext d F (.var a) k)

/-- `not` of a narrow operand is a window, another `not` is in place. -/
def classifyNot (D : List (Nat × Ty)) (d : Nat) (τ : Ty) (a : Operand) : RK :=
  match notOk D τ a with
  | some n => .notN d n a
  | none => .inPlace

/-- A statement with narrow operands the pass leaves in place with its types widened, or another
    statement in place. -/
def classifySame (D : List (Nat × Ty)) (d : Nat) (τ : Ty) (i : HInst) : RK :=
  if sameOk D τ i then .same d τ i else .inPlace

/-- `add`, `sub`, `mul`, `shl`, `sar` of two operands of one narrow width, the result of that width. -/
def arithOk (D : List (Nat × Ty)) (τ : Ty) (op : BinOp) (a b : Operand) : Option Nat :=
  if (match op with | .add | .sub | .mul | .shl | .sar => true | _ => false) then
    match opBits D a with
    | some k => if narrow k && opBits D b == some k && decide (τ = .int k) then some k else none
    | none => none
  else none

/-- A binary operation of narrow operands: a window for the arithmetic ones, in place for the
    bitwise ones and `shr`, or another statement in place. -/
def classifyBin (D : List (Nat × Ty)) (d : Nat) (τ : Ty) (op : BinOp) (a b : Operand) : RK :=
  match arithOk D τ op a b with
  | some k => .arithN d k op a b
  | none => classifySame D d τ (.base (.bin op a b))

/-- An overflow operation `(d.iK, f.i1) = op a b` at a narrow width: `uaddo`, `usubo`, `umulo`. -/
def classifyOvfN (D : List (Nat × Ty)) (d f k : Nat) (op : OvfOp) (a b : Operand) :
    Except String RK :=
  if narrow k && opBits D a == some k && opBits D b == some k && decide (a ≠ .var d ∧ b ≠ .var d) then
    match op with
    | .uaddo | .usubo | .umulo => .ok (.ovfN op d f k a b)
    | .saddo | .ssubo | .smulo => .error "an overflow operation outside uaddo, usubo and umulo"
  else .error "an overflow operation of operands that are not words, or reading its result"

/-- An `evm_udivo` of two operands of one width, 256 or narrow; `evm_sdivo` is outside the tier. -/
def classifyDiv (D : List (Nat × Ty)) (ds : List (Nat × Ty)) (op : DivOvfOp) (a b : Operand) :
    Except String RK :=
  match op, ds with
  | .udivo, [(d, .int k), (f, .int 1)] =>
    if (k == 256 || narrow k) && opBits D a == some k && opBits D b == some k &&
        decide (a ≠ .var d ∧ b ≠ .var d) then .ok (.udivo d f k a b)
    else .error "an evm_udivo of operands that are not words, or reading its result"
  | _, _ => .error "evm_sdivo, or an evm_udivo outside the tier"

/-- A signed overflow operation `(d.iK, f.i1) = saddo/ssubo a b`: a window of sign extensions at a narrow
    width, of sign tests at 256 bits. -/
def classifySovf (D : List (Nat × Ty)) (d f k : Nat) (add : Bool) (a b : Operand) : Except String RK :=
  if opBits D a == some k && opBits D b == some k then
    if k == 256 then
      if decide (a ≠ .var d ∧ b ≠ .var d) then .ok (.sovf add d f a b)
      else .error "a signed overflow operation reading its result"
    else if narrow k then .ok (.sovfN add d f k a b)
    else .error "a signed overflow operation outside the tier"
  else .error "an overflow operation of operands that are not words, or reading its result"

/-- An `evm_sdivo` of two narrow operands of one width; the other widths are outside the tier. -/
def classifyDivS (D : List (Nat × Ty)) (ds : List (Nat × Ty)) (a b : Operand) : Except String RK :=
  match ds with
  | [(d, .int k), (f, .int 1)] =>
    if narrow k && opBits D a == some k && opBits D b == some k && decide (a ≠ .var d ∧ b ≠ .var d) then
      .ok (.sdivoN d f k a b)
    else .error "an evm_sdivo of operands that are not narrow words, or reading its result"
  | _ => .error "an evm_sdivo outside the tier"

/-- The lane mask of a halving step of `bswap`: the low `h` bits of each `2 h`-bit block of `k` bits. -/
def bsMask (k h : Nat) : Nat :=
  (List.range (k / (2 * h))).foldl (fun acc j => acc ||| ((2 ^ h - 1) <<< (2 * h * j))) 0

/-- The halves of the network of a width, in the order the pass takes them. -/
def bsHalves : Nat → List Nat
  | 16 => [8]
  | 32 => [16, 8]
  | 64 => [32, 16, 8]
  | 128 => [64, 32, 16, 8]
  | _ => []

/-- The five statements of a halving step: the high lane shifted down and masked, the low lane masked and
    shifted up, their `or`. -/
def bsBlock (k h : Nat) (word : Operand) (i₁ i₂ i₃ i₄ i₅ : Nat) : List HStmt :=
  [⟨[(i₁, .int 256)], .base (.bin .shr (.imm 256 h) word)⟩,
   ⟨[(i₂, .int 256)], .base (.bin .and (.var i₁) (.imm 256 (bsMask k h)))⟩,
   ⟨[(i₃, .int 256)], .base (.bin .and word (.imm 256 (bsMask k h)))⟩,
   ⟨[(i₄, .int 256)], .base (.bin .shl (.imm 256 h) (.var i₃))⟩,
   ⟨[(i₅, .int 256)], .base (.bin .or (.var i₂) (.var i₄))⟩]

/-- The statements of the network, a step for each half, the next reading the `or` of the last. -/
def bsWin (k : Nat) : List Nat → Operand → List Nat → List HStmt
  | h :: hs, word, i₁ :: i₂ :: i₃ :: i₄ :: i₅ :: ids =>
    bsBlock k h word i₁ i₂ i₃ i₄ i₅ ++ bsWin k hs (.var i₅) ids
  | _, _, _ => []

/-- The sign extension of a narrow word to 256 bits: `shl (256 - k)` then `sar (256 - k)`. -/
def sextWin (k : Nat) (a : Operand) (t u : Nat) : List HStmt :=
  [⟨[(t, .int 256)], .base (.bin .shl (.imm 256 (256 - k)) a)⟩,
   ⟨[(u, .int 256)], .base (.bin .sar (.imm 256 (256 - k)) (.var t))⟩]

/-- The five statements of a `ctz`: the bits below the lowest set bit of the word, `clz` of them, and the
    difference from 256. -/
def ctzWin (k : Nat) (word : Operand) (i₁ i₂ i₃ i₄ i₅ : Nat) : List HStmt :=
  [⟨[(i₁, .int 256)], if k == 256 then .base (.not word) else .base (.bin .xor word (.imm 256 (2 ^ k - 1)))⟩,
   ⟨[(i₂, .int 256)], .base (.bin .sub word (.imm 256 1))⟩,
   ⟨[(i₃, .int 256)], .base (.bin .and (.var i₂) (.var i₁))⟩,
   ⟨[(i₄, .int 256)], .base (.clz (.var i₃))⟩,
   ⟨[(i₅, .int 256)], .base (.bin .sub (.imm 256 256) (.var i₄))⟩]

/-- A signed comparison of two operands of one narrow width, the result `i1`. -/
def scmpOk (D : List (Nat × Ty)) (τ : Ty) (op : CmpOp) (a b : Operand) : Option Nat :=
  if (match op with | .slt | .sgt | .sle | .sge => true | _ => false) then
    match opBits D a with
    | some k => if narrow k && opBits D b == some k && decide (τ = .int 1) then some k else none
    | none => none
  else none

/-- A signed comparison of two narrow operands is a window; any other comparison is as `classifySame`. -/
def classifyScmp (D : List (Nat × Ty)) (d : Nat) (τ : Ty) (op : CmpOp) (a b : Operand) : RK :=
  match scmpOk D τ op a b with
  | some k => .scmpN d k op a b
  | none => classifySame D d τ (.base (.cmp op a b))

/-- A `ctz` of a narrow or 256-bit word is a window. -/
def classifyCtz (D : List (Nat × Ty)) (d : Nat) (τ : Ty) (a : Operand) : RK :=
  match opBits D a with
  | some k =>
    if (narrow k || k == 256) && decide (τ = .int k) && decide (a ≠ .var d) then .ctzW d k a else .inPlace
  | none => .inPlace

/-- A `bswap` of a word of a width the network has is a window. -/
def classifyBswap (D : List (Nat × Ty)) (d : Nat) (τ : Ty) (a : Operand) : RK :=
  match opBits D a with
  | some k =>
    if (k == 16 || k == 32 || k == 64 || k == 128) && decide (τ = .int k) && decide (a ≠ .var d)
    then .bswapN d k a else .inPlace
  | none => .inPlace

/-- An `mstore` of an `i1` through an address word is a window. -/
def classifyStoreB (D : List (Nat × Ty)) (a x : Operand) : RK :=
  if opBits D a == some 256 && opBits D x == some 1 then .storeB a x else .inPlace

/-- A `trunc_nuw` of a word to a narrow integer is a window; to `i1` it is left in place. -/
def classifyTN (D : List (Nat × Ty)) (d : Nat) (τ : Ty) (x : Operand) (ty : Ty) : RK :=
  match τ, ty with
  | .int n, .int n' =>
    if n == n' && narrow n && opBits D x == some 256 then .truncNuw d n x else .inPlace
  | _, _ => .inPlace

/-- A load: of a narrow integer (`same`), or of an aggregate with narrow or `i1` members, a type
    of H that is not stable, through an address word; else in place. -/
def classifyLoad (structs : List (String × List Ty)) (D : List (Nat × Ty)) (d : Nat) (τ : Ty)
    (a : Operand) (ty : Ty) : RK :=
  if sameOk D τ (.base (.mload a ty)) then .same d τ (.base (.mload a ty))
  else if decide (ty = .int 1) && decide (τ = .int 1) && opBits D a == some 256 then .loadB d a
  else if !Ty.value ty && decide (τ = ty) && opBits D a == some 256 &&
      Ty.hType structs sizeFuel ty && !stableTy structs sizeFuel ty then .loadAgg d ty a
  else .inPlace

/-- How the tier reads an input statement: a rewritten one with its operands, or in place; `error`
    for a rewritable kind outside the tier. -/
def classify (structs : List (String × List Ty)) (D : List (Nat × Ty)) (s : HStmt) :
    Except String RK :=
  match s.dsts, s.inst with
  | [(d, .int m)], .base (.cast .zext x (.int m')) =>
    match opBits D x with
    | some k =>
      if m == m' && (k == 1 || narrow k) && k < m && (narrow m || m == 256) then .ok (.zext d k x)
      else .error "a zext outside the tier"
    | none => .error "a zext of an ill-typed operand"
  | [(d, .int n)], .base (.cast .trunc x (.int n')) =>
    match opBits D x with
    | some k =>
      if n == n' && narrow n && (narrow k || k == 256) && n < k then .ok (.trunc d n k x)
      else .error "a trunc outside the tier"
    | none => .error "a trunc of an ill-typed operand"
  | [(d, .int k), (f, .int 1)], .base (.ovf .saddo a b) => classifySovf D d f k true a b
  | [(d, .int k), (f, .int 1)], .base (.ovf .ssubo a b) => classifySovf D d f k false a b
  | [(d, .int 256), (f, .int 1)], .base (.ovf op a b) => classifyOvf D d f op a b
  | [(d, .int k), (f, .int 1)], .base (.ovf op a b) => classifyOvfN D d f k op a b
  | _, .base (.cast .zext ..) => .error "a zext outside the tier"
  | _, .base (.cast .trunc ..) => .error "a trunc outside the tier"
  | _, .base (.ovf ..) => .error "an overflow operation outside uaddo, usubo and umulo at 256 bits"
  | ds, .divOvf .sdivo a b => classifyDivS D ds a b
  | ds, .divOvf op a b => classifyDiv D ds op a b
  | [(d, dty)], .aggMake ty args => classifyMk structs D d dty ty args
  | _, .aggMake .. => .error "an agg.make outside the tier"
  | [(d, F)], .extractConst (.var a) k => classifyExt structs D d F a k
  | _, .extractConst .. => .error "an extract_value outside the tier"
  | [(d, .int m)], .base (.cast .sext x (.int m')) =>
    match opBits D x with
    | some k =>
      if m == m' && narrow k && (narrow m || m == 256) && k < m then .ok (.sext d k m x)
      else .error "a sext outside the tier"
    | none => .error "a sext of an ill-typed operand"
  | _, .base (.cast .sext ..) => .error "a sext outside the tier"
  | [(d, τ)], .base (.not a) => .ok (classifyNot D d τ a)
  | [(d, τ)], .base (.cmp op a b) => .ok (classifyScmp D d τ op a b)
  | [(d, τ)], .base (.bin op a b) => .ok (classifyBin D d τ op a b)
  | [(d, τ)], .base (.mload a ty) => .ok (classifyLoad structs D d τ a ty)
  | [(d, τ)], .truncNuw x ty => .ok (classifyTN D d τ x ty)
  | [], .base (.mstore a x (.int 1)) => .ok (classifyStoreB D a x)
  | [(d, τ)], .bswap a => .ok (classifyBswap D d τ a)
  | [(d, τ)], .base (.ctz a) => .ok (classifyCtz D d τ a)
  | [(d, .int 256)], .base (.evm .codeLoad [off]) =>
    if opBits D off == some 256 then .ok (.codeLoad d off)
    else .error "an evm_code_load of an operand that is not a word"
  | [(d, τ)], i => .ok (classifySame D d τ i)
  | _, _ => .ok .inPlace

/-- The operand `x` is below `2 ^ t` by an earlier statement of its block, or is an immediate that is. -/
def fitsLocally (bnd : List (Nat × Nat)) : Operand → Nat → Bool
  | .imm _ c, t => decide (c < 2 ^ t)
  | .var x, t => (bnd.lookup x).any (· ≤ t)

/-- The kind of an input statement given what the earlier statements of its block bound: a product by a power
    of two of an operand known to be small has no overflow check in the output. -/
def RK.fold (bnd : List (Nat × Nat)) : RK → RK
  | .mulp d f x k => if fitsLocally bnd x (256 - k) then .mulpZ d f x k else .mulp d f x k
  | r => r

/-- The number of statements the output has for an input statement. -/
def RK.winLen : RK → Nat
  | .inPlace | .zext .. => 1
  | .trunc _ _ k _ => if k == 256 then 1 else 2
  | .ovf .. => 2
  | .mulo .. => 5
  | .mulp .. => 3
  | .mulpZ .. => 2
  | .mkAgg _ _ args fs => tmpCount args fs + 1
  | .ext .. => 1
  | .extB .. => 2
  | .same .. | .notN .. => 1
  | .arithN _ _ .sar .. => 4
  | .arithN .. => 2
  | .ovfN .. => 3
  | .udivo .. => 2
  | .sovfN .. => 9
  | .sovf .. => 7
  | .sdivoN .. => 11
  | .loadAgg .. => 1
  | .truncNuw .. => 1
  | .loadB .. => 2
  | .storeB .. => 2
  | .bswapN _ k _ => 5 * (bsHalves k).length
  | .ctzW .. => 5
  | .codeLoad .. => 1
  | .scmpN _ _ .slt .. | .scmpN _ _ .sgt .. => 5
  | .scmpN .. => 6
  | .sext _ _ m _ => if m == 256 then 2 else 3

/-- The ids an input statement's results are replaced by, given those of its window, and the replaced
    ones. -/
def RK.renPairs : RK → List Nat → List (Nat × Nat)
  | .inPlace, _ => []
  | .zext d .., ids | .trunc d .., ids | .arithN d .., ids | .sext d .., ids =>
    match ids.getLast? with | some i => [(d, i)] | none => []
  | .ovf _ d f .., ids => match ids with | [i, j] => [(d, i), (f, j)] | _ => []
  | .udivo d f .., ids => match ids with | [i, j] => [(d, i), (f, j)] | _ => []
  | .mulo d f .., ids => match ids with | [i, _, _, _, j] => [(d, i), (f, j)] | _ => []
  | .mulp d f .., ids => match ids with | [i, _, j] => [(d, i), (f, j)] | _ => []
  | .mulpZ d f .., ids => match ids with | [i, j] => [(d, i), (f, j)] | _ => []
  | .notN d .., ids => match ids.getLast? with | some i => [(d, i)] | none => []
  | .truncNuw d .., ids => match ids.getLast? with | some i => [(d, i)] | none => []
  | .loadB d .., ids => match ids.getLast? with | some i => [(d, i)] | none => []
  | .bswapN d .., ids => match ids.getLast? with | some i => [(d, i)] | none => []
  | .ctzW d .., ids => match ids.getLast? with | some i => [(d, i)] | none => []
  | .codeLoad d .., ids => match ids.getLast? with | some i => [(d, i)] | none => []
  | .scmpN d .., ids => match ids.getLast? with | some i => [(d, i)] | none => []
  | .ovfN _ d f .., ids => match ids with | [_, i, j] => [(d, i), (f, j)] | _ => []
  | .sovfN _ d f .., ids => match ids with | [_, _, _, _, _, r, _, _, j] => [(d, r), (f, j)] | _ => []
  | .sovf _ d f .., ids => match ids with | [i, _, _, _, _, _, j] => [(d, i), (f, j)] | _ => []
  | .sdivoN d f .., ids => match ids with | [_, _, _, _, _, r, _, _, _, _, j] => [(d, r), (f, j)] | _ => []
  | .mkAgg .., _ | .ext .., _ | .same .., _ | .loadAgg .., _ | .storeB .., _ => []
  | .extB d .., ids => match ids with | [_, j] => [(d, j)] | _ => []

/-- The ids of a window that are no result of the input's: the `or` before the `and` of a `trunc` of a
    narrow value. -/
def RK.tmpIds : RK → List Nat → List Nat
  | .trunc _ _ k _, ids => if k == 256 then [] else ids.dropLast
  | .mulo .., ids => match ids with | [_, x, y, z, _] => [x, y, z] | _ => []
  | .mulp .., ids => match ids with | [_, x, _] => [x] | _ => []
  | .mkAgg .., ids | .extB .., ids | .arithN .., ids | .sext .., ids => ids.dropLast
  | .ovfN .., ids => ids.take 1
  | .sovfN .., ids => match ids with | [t₁, u₁, t₂, u₂, s, _, t₃, u₃, _] => [t₁, u₁, t₂, u₂, s, t₃, u₃] | _ => []
  | .sovf .., ids => match ids with | [_, a, b, c, e, n, _] => [a, b, c, e, n] | _ => []
  | .sdivoN .., ids =>
    match ids with | [t₁, u₁, t₂, u₂, q, _, z, m, n, o, _] => [t₁, u₁, t₂, u₂, q, z, m, n, o] | _ => []
  | .loadB .., ids => ids.take 1
  | .storeB .., ids => ids.take 1
  | .bswapN .., ids => ids.dropLast
  | .ctzW .., ids => ids.dropLast
  | .scmpN .., ids => ids.dropLast
  | _, _ => []

/-- The width of the low mask an operand is, if it is one. -/
def maskOf : Operand → Option Nat
  | .imm _ c => maskBits c
  | .var _ => none

/-- What an input statement tells the later `trunc`s of its block: its result is an integer below
    `2 ^ k` (`and _ m` with `m` all ones keeps a pointer, so it tells nothing). -/
def newBound (D : List (Nat × Ty)) (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, .int 256)], .base (.bin .shr (.imm _ c) y) =>
    if c ≤ 256 && opBits D y == some 256 then some (v, 256 - c) else none
  | [(v, .int 256)], .base (.bin .and a b) =>
    match maskOf a <|> maskOf b with
    | some k => if k < 256 && opBits D a == some 256 && opBits D b == some 256 then some (v, k) else none
    | none => none
  | [(v, .int 256)], .base (.cast .bitcast x (.int 256)) =>
    if opBits D x == some 1 then some (v, 1) else none
  | [(v, .int 256)], .base (.cast .zext x (.int 256)) =>
    match opBits D x with
    | some k => if k == 1 || narrow k then some (v, k) else none
    | none => none
  | _, _ => none

/-- The bounds after a statement: its own, and the earlier ones of the values it does not define. -/
def updBounds (D : List (Nat × Ty)) (bnd : List (Nat × Nat)) (s : HStmt) : List (Nat × Nat) :=
  (newBound D s).toList ++ bnd.filter fun p => !(s.dsts.any (·.1 == p.1))

/-- A type whose values the pass keeps: not a narrow integer, and an aggregate only if it is stable. -/
def plainTyB (structs : List (String × List Ty)) (t : Ty) : Bool :=
  !narrowTy t && (Ty.value t || stableTy structs sizeFuel t)

/-- An operand whose value the output has as the input's: an immediate of a width the pass keeps, a
    variable declared at a type it keeps the values of. -/
def plainOp (structs : List (String × List Ty)) (D : List (Nat × Ty)) : Operand → Bool
  | .var x => (D.lookup x).any (plainTyB structs)
  | .imm n _ => !narrow n

/-- The instructions whose `stepInst` reads nothing of the struct table: not an access at an
    aggregate type, an `agg.make`, an `enum.make` or a `gep`. -/
def tblFree : HInst → Bool
  | .base (.mload _ ty) | .base (.mstore _ _ ty) => Ty.value ty
  | .aggMake .. | .gep .. | .enumMake .. | .enumGetTag .. | .enumAssertVariantRef .. | .enumProj .. => false
  | .objAlloc .. | .objProj .. | .objIndex .. | .objLoad .. | .objStore .. | .objStoreV ..
  | .objMaterializeStack .. => false
  | .constRef .. | .constProj .. | .constIndex .. | .constLoad .. => false
  | _ => true

/-- A load of a stable aggregate: the output's is the input's over the widened table. -/
def stabLoad (structs : List (String × List Ty)) : HInst → Bool
  | .base (.mload _ ty) => !Ty.value ty && stableTy structs sizeFuel ty
  | _ => false

/-- An in-place statement of the tier whose operands and results the output has as the input's:
    no narrow operand or result, and no narrow integer a memory access or a cast names. -/
def plainGen (structs : List (String × List Ty)) (D : List (Nat × Ty)) (s : HStmt) : Bool :=
  (tblFree s.inst || stabLoad structs s.inst) && s.inst.ops.all (plainOp structs D) &&
    s.dsts.all (fun d => plainTyB structs d.2) &&
    match s.inst with
    | .base (.mload _ ty) | .base (.mstore _ _ ty) | .base (.cast _ _ ty) => !narrowTy ty
    | _ => true

/-- A store of a narrow integer (the output stores the widened value at `i256`), or `evm_mstore8` of a
    narrow value (the output's word is the same). -/
def narrowStore (structs : List (String × List Ty)) (D : List (Nat × Ty)) (s : HStmt) : Bool :=
  match s.inst with
  | .base (.mstore a x ty) =>
    narrowTy ty && plainOp structs D a && valOp D x && opBits D x == some ty.bits && s.dsts.isEmpty
  | .base (.evm .mstore8 [a, x]) =>
    plainOp structs D a && valOp D x && (match opBits D x with | some k => narrow k | none => false) &&
      s.dsts.isEmpty
  | _ => false

/-- An in-place statement: a call, a `gep` (its indices read by their words), a store of an
    aggregate variable or of a narrow integer (which the output has widened), or a statement as
    `plainGen` says. -/
def plainShape (structs : List (String × List Ty)) (D : List (Nat × Ty)) (s : HStmt) : Bool :=
  match s.inst with
  | .base (.call ..) => true
  | .gep _ b idxs => plainOp structs D b && idxs.all (valOp D) && s.dsts.all fun d => plainTyB structs d.2
  | .base (.mstore a (.var y) ty) =>
    if Ty.value ty then plainGen structs D s || narrowStore structs D s
    else plainOp structs D a && decide (D.lookup y = some ty) && Ty.hType structs sizeFuel ty && s.dsts.isEmpty
  | _ => plainGen structs D s || narrowStore structs D s

/-- The window of `umulo a b` with no power-of-two constant: `r = mul a b`, `nz = ne b 0`,
    `q = evm_udiv r b`, `c = ne q a`, `f = and nz c`. -/
def mulWin (ρ : Nat → Nat) (r nz q c f : Nat) (a b : Operand) : List HStmt :=
  [⟨[(r, .int 256)], .base (.bin .mul (wop ρ a) (wop ρ b))⟩,
   ⟨[(nz, .int 1)], .base (.cmp .ne (wop ρ b) (.imm 256 0))⟩,
   ⟨[(q, .int 256)], .base (.bin .evmUdiv (.var r) (wop ρ b))⟩,
   ⟨[(c, .int 1)], .base (.cmp .ne (.var q) (wop ρ a))⟩,
   ⟨[(f, .int 1)], .base (.bin .and (.var nz) (.var c))⟩]

/-- The window of `umulo x 2^k`: `r = shl k x`, `hi = shr (256 - k) x`, `f = ne hi 0`. -/
def mulpWin (ρ : Nat → Nat) (r hi f : Nat) (x : Operand) (k : Nat) : List HStmt :=
  [⟨[(r, .int 256)], .base (.bin .shl (.imm 256 k) (wop ρ x))⟩,
   ⟨[(hi, .int 256)], .base (.bin .shr (.imm 256 (256 - k)) (wop ρ x))⟩,
   ⟨[(f, .int 1)], .base (.cmp .ne (.var hi) (.imm 256 0))⟩]

/-- The window of `umulo x 2^k` whose flag the pass folds: `r = shl k x` and the flag `z = ne 0 0`
    (`FoldConst` substitutes the constant). -/
def mulpZWin (ρ : Nat → Nat) (r z : Nat) (x : Operand) (k : Nat) : List HStmt :=
  [⟨[(r, .int 256)], .base (.bin .shl (.imm 256 k) (wop ρ x))⟩,
   ⟨[(z, .int 1)], .base (.cmp .ne (.imm 256 0) (.imm 256 0))⟩]

/-- The 256-bit operation a narrow `uaddo`, `usubo` or `umulo` is lowered to. -/
def ovfBin : OvfOp → BinOp
  | .uaddo => .add
  | .usubo => .sub
  | _ => .mul

/-- The flag of a narrow `uaddo`, `usubo` or `umulo` at its window: `lt a b` for `usubo`, else the
    raw result `r` differs from the masked one `s`. -/
def ovfFlag (op : OvfOp) (a b : Operand) (r s : Nat) : Inst :=
  match op with
  | .usubo => .cmp .lt a b
  | _ => .cmp .ne (.var r) (.var s)

/-- The windows the pass may write for a rewritten statement whose results have the ids `ids` (one per
    statement of the window): none if there are not as many.  A `trunc` of a 256-bit value that fits
    below `2 ^ n` may be `or x 0` as well as the masked `and`. -/
def expectWins (bnd : List (Nat × Nat)) (ρ : Nat → Nat) : RK → List Nat → List (List HStmt)
  | .inPlace, _ => []
  | .zext _ k x, [d'] =>
    [[⟨[(d', .int 256)], .base (if k == 1 then .cast .bitcast (wop ρ x) (.int 256)
      else .bin .or (wop ρ x) (.imm 256 0))⟩]]
  | .trunc _ n k x, [d'] =>
    if k == 256 then
      ⟨[(d', .int 256)], .base (.bin .and (wop ρ x) (.imm 256 (2 ^ n - 1)))⟩ ::
        (if fitsLocally bnd x n then [⟨[(d', .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩] else [])
        |>.map fun w => [w]
    else []
  | .trunc _ n k x, [e, d'] =>
    if k == 256 then []
    else [[⟨[(e, .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩,
      ⟨[(d', .int 256)], .base (.bin .and (.var e) (.imm 256 (2 ^ n - 1)))⟩]]
  | .ovf add _ _ a b, [s', f'] =>
    [[⟨[(s', .int 256)], .base (.bin (if add then .add else .sub) (wop ρ a) (wop ρ b))⟩,
      ⟨[(f', .int 1)], .base (.cmp .lt (if add then .var s' else wop ρ a) (if add then wop ρ a else wop ρ b))⟩]]
  | .mulo _ _ a b, [r, nz, q, c, f'] => [mulWin ρ r nz q c f' a b]
  | .mulp _ _ x k, [r, hi, f'] => [mulpWin ρ r hi f' x k]
  | .mulpZ _ _ x k, [r, z] => [mulpZWin ρ r z x k]
  | .mkAgg d ty args fs, ids =>
    if ids.getLast? == some d then
      let r := mkParts ρ args fs ids.dropLast
      [r.1 ++ [⟨[(d, legalTy ty)], .aggMake (legalTy ty) r.2⟩]]
    else []
  | .ext d F a k, [d'] =>
    if d' == d then [[⟨[(d, legalTy F)], .extractConst (wop ρ a) k⟩]] else []
  | .same d τ i, [d'] => if d' == d then [[⟨[(d, legalTy τ)], i.legalize (wop ρ)⟩]] else []
  | .scmpN _ k .slt a b, [t₁, u₁, t₂, u₂, d'] =>
    if decide [t₁, u₁, t₂, u₂, d'].Nodup then
      [sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(d', .int 1)], .base (.cmp .slt (.var u₁) (.var u₂))⟩]]
    else []
  | .scmpN _ k .sgt a b, [t₁, u₁, t₂, u₂, d'] =>
    if decide [t₁, u₁, t₂, u₂, d'].Nodup then
      [sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(d', .int 1)], .base (.cmp .sgt (.var u₁) (.var u₂))⟩]]
    else []
  | .scmpN _ k .sge a b, [t₁, u₁, t₂, u₂, z, d'] =>
    if decide [t₁, u₁, t₂, u₂, z, d'].Nodup then
      [sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(z, .int 1)], .base (.cmp .slt (.var u₁) (.var u₂))⟩, ⟨[(d', .int 1)], .base (.isZero (.var z))⟩]]
    else []
  | .scmpN _ k .sle a b, [t₁, u₁, t₂, u₂, z, d'] =>
    if decide [t₁, u₁, t₂, u₂, z, d'].Nodup then
      [sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(z, .int 1)], .base (.cmp .sgt (.var u₁) (.var u₂))⟩, ⟨[(d', .int 1)], .base (.isZero (.var z))⟩]]
    else []
  | .codeLoad _ off, [d'] => [[⟨[(d', .int 256)], .base (.evm .codeLoad [wop ρ off])⟩]]
  | .ctzW _ k a, [i₁, i₂, i₃, i₄, i₅] =>
    if decide [i₁, i₂, i₃, i₄, i₅].Nodup then [ctzWin k (wop ρ a) i₁ i₂ i₃ i₄ i₅] else []
  | .bswapN _ k a, ids =>
    if ids.length == 5 * (bsHalves k).length && decide ids.Nodup then
      [bsWin k (bsHalves k) (wop ρ a) ids]
    else []
  | .storeB a x, [t, _] =>
    [[⟨[(t, .int 256)], .base (.cast .bitcast (wop ρ x) (.int 256))⟩,
      ⟨[], .base (.mstore (wop ρ a) (.var t) (.int 256))⟩]]
  | .loadB _ a, [t, d'] =>
    [[⟨[(t, .int 256)], .base (.mload (wop ρ a) (.int 256))⟩,
      ⟨[(d', .int 1)], .truncNuw (.var t) (.int 1)⟩]]
  | .truncNuw _ _ x, [d'] => [[⟨[(d', .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩]]
  | .loadAgg d ty a, [d'] =>
    if d' == d then [[⟨[(d, legalTy ty)], .base (.mload (wop ρ a) (legalTy ty))⟩]] else []
  | .notN _ n a, [d'] => [[⟨[(d', .int 256)], .base (.bin .xor (wop ρ a) (.imm 256 (2 ^ n - 1)))⟩]]
  | .udivo _ _ _ a b, [d', f'] =>
    [[⟨[(d', .int 256)], .base (.bin .evmUdiv (wop ρ a) (wop ρ b))⟩,
      ⟨[(f', .int 1)], .base (.cmp .eq (wop ρ b) (.imm 256 0))⟩]]
  | .ovfN op _ _ k a b, [r, s', f'] =>
    [[⟨[(r, .int 256)], .base (.bin (ovfBin op) (wop ρ a) (wop ρ b))⟩,
      ⟨[(s', .int 256)], .base (.bin .and (.var r) (.imm 256 (2 ^ k - 1)))⟩,
      ⟨[(f', .int 1)], .base (ovfFlag op (wop ρ a) (wop ρ b) r s')⟩]]
  | .sovfN add _ _ k a b, [t₁, u₁, t₂, u₂, s', r, t₃, u₃, f'] =>
    if decide [t₁, u₁, t₂, u₂, s', r, t₃, u₃, f'].Nodup then
      [sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(s', .int 256)], .base (.bin (if add then .add else .sub) (.var u₁) (.var u₂))⟩,
         ⟨[(r, .int 256)], .base (.bin .and (.var s') (.imm 256 (2 ^ k - 1)))⟩] ++
        sextWin k (.var r) t₃ u₃ ++
        [⟨[(f', .int 1)], .base (.cmp .ne (.var u₃) (.var s'))⟩]]
    else []
  | .sovf add _ _ a b, [s', sa, sb, sr, e, n, f'] =>
    if decide [s', sa, sb, sr, e, n, f'].Nodup then
      [[⟨[(s', .int 256)], .base (.bin (if add then .add else .sub) (wop ρ a) (wop ρ b))⟩,
        ⟨[(sa, .int 1)], .base (.cmp .slt (wop ρ a) (.imm 256 0))⟩,
        ⟨[(sb, .int 1)], .base (.cmp .slt (wop ρ b) (.imm 256 0))⟩,
        ⟨[(sr, .int 1)], .base (.cmp .slt (.var s') (.imm 256 0))⟩,
        ⟨[(e, .int 1)], .base (.cmp (if add then .eq else .ne) (.var sa) (.var sb))⟩,
        ⟨[(n, .int 1)], .base (.cmp .ne (.var sr) (.var sa))⟩,
        ⟨[(f', .int 1)], .base (.bin .and (.var e) (.var n))⟩]]
    else []
  | .sdivoN _ _ k a b, [t₁, u₁, t₂, u₂, q, r, z, m, n, o, f'] =>
    if decide [t₁, u₁, t₂, u₂, q, r, z, m, n, o, f'].Nodup then
      [sextWin k (wop ρ a) t₁ u₁ ++ sextWin k (wop ρ b) t₂ u₂ ++
        [⟨[(q, .int 256)], .base (.bin .evmSdiv (.var u₁) (.var u₂))⟩,
         ⟨[(r, .int 256)], .base (.bin .and (.var q) (.imm 256 (2 ^ k - 1)))⟩,
         ⟨[(z, .int 1)], .base (.cmp .eq (wop ρ b) (.imm 256 0))⟩,
         ⟨[(m, .int 1)], .base (.cmp .eq (wop ρ a) (.imm 256 (2 ^ (k - 1))))⟩,
         ⟨[(n, .int 1)], .base (.cmp .eq (wop ρ b) (.imm 256 (2 ^ k - 1)))⟩,
         ⟨[(o, .int 1)], .base (.bin .and (.var m) (.var n))⟩,
         ⟨[(f', .int 1)], .base (.bin .or (.var z) (.var o))⟩]]
    else []
  | .sext _ k m a, [t, d'] =>
    if m == 256 then
      [[⟨[(t, .int 256)], .base (.bin .shl (.imm 256 (256 - k)) (wop ρ a))⟩,
        ⟨[(d', .int 256)], .base (.bin .sar (.imm 256 (256 - k)) (.var t))⟩]]
    else []
  | .sext _ k m a, [t, u, d'] =>
    if m == 256 then []
    else
      [[⟨[(t, .int 256)], .base (.bin .shl (.imm 256 (256 - k)) (wop ρ a))⟩,
        ⟨[(u, .int 256)], .base (.bin .sar (.imm 256 (256 - k)) (.var t))⟩,
        ⟨[(d', .int 256)], .base (.bin .and (.var u) (.imm 256 (2 ^ m - 1)))⟩]]
  | .arithN _ k .sar a b, [t, u, r, d'] =>
    [[⟨[(t, .int 256)], .base (.bin .shl (.imm 256 (256 - k)) (wop ρ b))⟩,
      ⟨[(u, .int 256)], .base (.bin .sar (.imm 256 (256 - k)) (.var t))⟩,
      ⟨[(r, .int 256)], .base (.bin .sar (wop ρ a) (.var u))⟩,
      ⟨[(d', .int 256)], .base (.bin .and (.var r) (.imm 256 (2 ^ k - 1)))⟩]]
  | .arithN _ _ .sar .., _ => []
  | .arithN _ k op a b, [r, d'] =>
    [[⟨[(r, .int 256)], .base (.bin op (wop ρ a) (wop ρ b))⟩,
      ⟨[(d', .int 256)], .base (.bin .and (.var r) (.imm 256 (2 ^ k - 1)))⟩]]
  | .extB _ a k, [t, d'] =>
    [[⟨[(t, .int 256)], .extractConst (wop ρ a) k⟩, ⟨[(d', .int 1)], .base (.cast .bitcast (.var t) (.int 1))⟩]]
  | _, _ => []

/-- The ids the statements of a window define, if each defines one; a store, which defines none, has
    the id `0` (it is never a result's replacement or a temporary). -/
def winIds (win : List HStmt) : Option (List Nat) :=
  win.mapM fun (w : HStmt) => match w.dsts with | [(d, _)] => some d | [] => some 0 | _ => none

/-! ## The check -/

/-- What the check of the statements finds: the renaming of the rewritten windows (replaced id, the id
    that stands for it) and the ids of the windows that stand for nothing, in the order of the blocks. -/
structure Found where
  ren : List (Nat × Nat)
  tmp : List Nat
  deriving Repr

/-- A block's statements against the output's: each input statement is, in the output, its widened
    self (`inPlaceWhy`), or the window of a rewrite.  `bnd` is what the earlier statements of the block
    bound.  What the windows define. -/
def bodyOk (structs : List (String × List Ty)) (M : HModule) (D : List (Nat × Ty))
    (ρ : Nat → Nat) : List (Nat × Nat) → List HStmt → List HStmt → Except String Found
  | _, [], [] => .ok ⟨[], []⟩
  | _, [], _ :: _ => .error "statements differ"
  | bnd, s :: rest, body' =>
    match classify structs D s with
    | .error e => .error e
    | .ok k₀ =>
    match RK.fold bnd k₀ with
    | .inPlace =>
      match body' with
      | [] => .error "statements differ"
      | s' :: rest' =>
        match inPlaceWhy structs M D s with
        | some e => .error e
        | none =>
          if !plainShape structs D s then .error "an operand or a result of a narrow type"
          else if s' ≠ legalStmt ρ s then .error "a statement differs"
          else bodyOk structs M D ρ (updBounds D bnd s) rest rest'
    | k =>
      let win := body'.take k.winLen
      match winIds win with
      | none => .error "a window defines something other than one value a statement"
      | some ids =>
        if win.length ≠ k.winLen || !((expectWins bnd ρ k ids).any fun e => decide (win = e)) then
          .error "a rewritten statement's window differs"
        else
          match bodyOk structs M D ρ (updBounds D bnd s) rest (body'.drop k.winLen) with
          | .error e => .error e
          | .ok r => .ok ⟨k.renPairs ids ++ r.ren, k.tmpIds ids ++ r.tmp⟩

/-- Why a block's phis are not the input's widened, if they are not. -/
def phisWhy (structs : List (String × List Ty)) (D : List (Nat × Ty)) (ρ : Nat → Nat) :
    List Phi → List Phi → Option String
  | [], [] => none
  | φ :: ps, φ' :: ps' =>
    if φ' ≠ { mapPhi (wop ρ) φ with ty := legalTy φ.ty } then some "phis differ"
    else if !(φ.incoming.all fun q =>
        immOk q.1 && (opTy D q.1).any (fun t => compat structs t φ.ty)) then
      some "a phi operand of another type than the phi"
    else phisWhy structs D ρ ps ps'
  | _, _ => some "phis differ"

/-- The terminators whose operands the output may widen from a narrow type: the others read a
    scalar of the tier. -/
def termWide : HTerm → Bool
  | .base (.brTable ..) | .base (.ret _) | .revertWord .. => true
  | _ => false

/-- A `return` returns values of the function's result types. -/
def retOk (structs : List (String × List Ty)) (D : List (Nat × Ty)) (f : HFunc) (vs : List Operand) :
    Bool :=
  vs.length == f.rets.length &&
    (vs.zip f.rets).all fun (o, r) => (opTy D o).any (fun ty => compat structs ty r)

/-- The terminator's operands are scalars: of the tier, or any for the terminators the output may
    widen from a narrow type. -/
def termOpsOk (D : List (Nat × Ty)) (t : HTerm) : Bool :=
  t.ops.all fun o => valOp D o && (termWide t || opBits D o == some 256 || opBits D o == some 1)

/-- The terminator is a `return` of values other than the function's result types. -/
def retBad (structs : List (String × List Ty)) (D : List (Nat × Ty)) (f : HFunc) : HTerm → Bool
  | .base (.ret vs) => !retOk structs D f vs
  | _ => false

/-- Why a terminator is not the input's widened, if it is not: every operand a scalar; a `return`
    returns the function's result types. -/
def termWhy (structs : List (String × List Ty)) (D : List (Nat × Ty)) (f : HFunc) (ρ : Nat → Nat)
    (t t' : HTerm) : Option String :=
  if !termOpsOk D t then some "a terminator operand that is not a scalar of the tier"
  else if retBad structs D f t then some "returned values differ from the function's results"
  else if t' ≠ t.mapOps (wop ρ) then some "terminator differs"
  else none

/-- The blocks, one by one: the same id; the phis, terminator and statements as above. -/
def blocksOk (structs : List (String × List Ty)) (M : HModule) (D : List (Nat × Ty)) (f : HFunc)
    (ρ : Nat → Nat) : List HBlock → List HBlock → Except String Found
  | [], [] => .ok ⟨[], []⟩
  | b :: bs, b' :: bs' =>
    if b'.id ≠ b.id then .error "block ids differ"
    else match bodyOk structs M D ρ [] b.body b'.body with
      | .error e => .error e
      | .ok r =>
        match phisWhy structs D ρ b.phis b'.phis with
        | some e => .error e
        | none =>
          match termWhy structs D f ρ b.term b'.term with
          | some e => .error e
          | none =>
            match blocksOk structs M D f ρ bs bs' with
            | .error e => .error e
            | .ok r' => .ok ⟨r.ren ++ r'.ren, r.tmp ++ r'.tmp⟩
  | _, _ => .error "blocks differ"

/-- An integer leaf satisfying `p` is in the type (through pointers and aggregates): for the reason
    a type is outside the tier. -/
def tyHasInt (structs : List (String × List Ty)) (p : Nat → Bool) : Nat → Ty → Bool
  | _, .int n => p n
  | f, .ptr t => tyHasInt structs p f t
  | 0, _ => false
  | f + 1, .struct name => (structs.lookup name).any fun tys => tys.any (tyHasInt structs p f)
  | f + 1, .array e _ => tyHasInt structs p f e
  | _, _ => false

/-- Why a type is outside the tier (the reason only: `coreTy` decides). -/
def tyWhy (structs : List (String × List Ty)) (t : Ty) : String :=
  match t with
  | .int _ => "an integer width H does not have"
  | _ =>
    if tyHasInt structs (· == 1) sizeFuel t then "an i1 in an aggregate or array type (tier 2)"
    else if tyHasInt structs narrow sizeFuel t then
      "a narrow integer in an aggregate or array type (tier 2)"
    else "a type no H value has (unit, a reference, or an undeclared struct)"

/-- The ids a function names, as a set. -/
def idSet (f : HFunc) : Steps.NatMap Unit := Steps.NatMap.ofList (f.ids.map fun x => (x, ()))

/-- Why a function declares a type outside the tier, if it does. -/
def typesWhy (structs : List (String × List Ty)) (f : HFunc) : Option String :=
  (f.decls.find? fun d => !coreTy structs d.2).map fun d => tyWhy structs d.2

/-! ## The folded flags: the function between `EvmLeg` and `FoldConst` (untrusted) -/

/-- The statement `z.i1 = ne 0.i256 0.i256`: the constant `0.i1` the pass folds a flag to, as a variable. -/
def zStmt (z : Nat) : HStmt := ⟨[(z, .int 1)], .base (.cmp .ne (.imm 256 0) (.imm 256 0))⟩

/-- A block's statements as `EvmLeg` reads them: the output's, with the statement `zStmt z` put back after the
    `shl` of each product `umulo x 2^k` the pass left with no overflow check (`RK.mulpZ`), the ids `z` new
    (`base + the flag's id`); and the flags with their `z`.  The leftover output statements stay at the end. -/
def foldBody (structs : List (String × List Ty)) (D : List (Nat × Ty)) (base : Nat) :
    List (Nat × Nat) → List HStmt → List HStmt → List HStmt × List (Nat × Nat)
  | _, [], rest => (rest, [])
  | bnd, s :: ss, body' =>
    match classify structs D s with
    | .error _ =>
      let r := foldBody structs D base (updBounds D bnd s) ss (body'.drop 1)
      (body'.take 1 ++ r.1, r.2)
    | .ok k₀ =>
      match RK.fold bnd k₀ with
      | .inPlace =>
        let r := foldBody structs D base (updBounds D bnd s) ss (body'.drop 1)
        (body'.take 1 ++ r.1, r.2)
      | .mulpZ _ f _ _ =>
        let r := foldBody structs D base (updBounds D bnd s) ss (body'.drop 1)
        (body'.take 1 ++ zStmt (base + f) :: r.1, (f, base + f) :: r.2)
      | k =>
        let r := foldBody structs D base (updBounds D bnd s) ss (body'.drop k.winLen)
        (body'.take k.winLen ++ r.1, r.2)

/-- The terminator with a branch on a folded flag put back: `br 0.i1` in the output where the input branches on
    the flag. -/
def foldTerm (flags : List (Nat × Nat)) (t t₂ : HTerm) : HTerm :=
  match t, t₂ with
  | .base (.br (.var v) _ _), .base (.br (.imm 1 0) a b) =>
    match flags.lookup v with
    | some z => .base (.br (.var z) a b)
    | none => t₂
  | _, _ => t₂

/-- Some statement is a product by a power of two: the only statement whose flag the pass folds. -/
def hasPow2Mul (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any fun s => match s.inst with
    | .base (.ovf .umulo a b) => (pow2Imm a).isSome || (pow2Imm b).isSome
    | _ => false

/-- Why the pair `(f, f')` is rejected with the renaming `m`, if it is, apart from the types it declares
    (`typesWhy`).  `M` is the module of the input: its struct types and the signatures of the
    callees. -/
def whyRest (M : HModule) (f f' : HFunc) (m : List (Nat × Nat)) : Option String :=
  let structs := M.structs
  let D := f.decls
  if f'.name ≠ f.name then some "function name"
  else if f'.params ≠ f.params.map (fun p => (p.1, legalTy p.2)) then some "parameters differ"
  else if f'.rets ≠ f.rets.map legalTy then some "return types differ"
  else if !f.params.all (fun p => Ty.value p.2) then some "an aggregate parameter"
  else if !f.rets.all Ty.value then some "an aggregate return"
  else
    match blocksOk structs M D f (renId m) f.blocks f'.blocks with
    | .error e => some e
    | .ok r =>
      let K := idSet f
      let K' := idSet f'
      if r.ren ≠ m then some "the renaming is not that of the windows"
      else if !Steps.distinct (r.ren.map (·.1)) then some "an id is replaced twice"
      else if !Steps.distinct (r.ren.map (·.2) ++ r.tmp) then some "a new id is defined twice"
      else if !((r.ren.map (·.2) ++ r.tmp).all fun x => (K.find? x).isNone) then
        some "a new id is in the input"
      else if !(r.ren.all fun p => (K'.find? p.1).isNone) then
        some "a replaced id is named in the output"
      else none

/-- Fast `NatMap`-backed renaming lookup (`renIdM_ofList`). -/
def renIdM (M : Steps.NatMap Nat) (x : Nat) : Nat := (M.find? x).getD x

theorem renIdM_ofList (ps : List (Nat × Nat)) : renIdM (Steps.NatMap.ofList ps) = renId ps := by
  funext x
  simp only [renIdM, renId, Steps.NatMap.find?_ofList]

/-- Fast `opTy` reading declarations from a lookup function `df`. -/
def opTyF (df : Nat → Option Ty) : Operand → Option Ty
  | .var x => df x
  | .imm n _ => some (.int n)

theorem opTyF_eq (D : List (Nat × Ty)) : opTyF (fun x => D.lookup x) = opTy D := by
  funext o; cases o <;> rfl

/-- Fast `valOp` reading declarations from `df`. -/
def valOpF (df : Nat → Option Ty) (o : Operand) : Bool := immOk o && (opTyF df o).any Ty.value

theorem valOpF_eq (D : List (Nat × Ty)) : valOpF (fun x => D.lookup x) = valOp D := by
  funext o; simp only [valOpF, valOp, opTyF_eq]

/-- Fast `opBits` reading declarations from `df`. -/
def opBitsF (df : Nat → Option Ty) (o : Operand) : Option Nat :=
  if valOpF df o then (opTyF df o).map Ty.bits else none

theorem opBitsF_eq (D : List (Nat × Ty)) : opBitsF (fun x => D.lookup x) = opBits D := by
  funext o; simp only [opBitsF, opBits, valOpF_eq, opTyF_eq]

/-- Fast `callWhy` reading declarations from `df`. -/
def callWhyF (structs : List (String × List Ty)) (M : HModule) (df : Nat → Option Ty) (s : HStmt)
    (g : String) (args : List Operand) : Option String :=
  match M.funcN g with
  | none => some "a call to an unknown function"
  | some callee =>
    if !(callee.params.all (fun p => Ty.value p.2)) || !(callee.rets.all Ty.value) then
      some "a call to a function with an aggregate signature"
    else if args.length == callee.params.length && args.all (valOpF df) &&
        (args.zip callee.params).all (fun (a, p) => (opTyF df a).any (fun t => compat structs t p.2)) &&
        s.dsts.length == callee.rets.length &&
        (s.dsts.zip callee.rets).all (fun (d, r) => compat structs d.2 r) then none
    else some "a call's arguments or results differ from the callee's signature"

theorem callWhyF_eq (structs : List (String × List Ty)) (M : HModule) (D : List (Nat × Ty)) (s : HStmt)
    (g : String) (args : List Operand) :
    callWhyF structs M (fun x => D.lookup x) s g args = callWhy structs M D s g args := by
  simp only [callWhyF, callWhy, valOpF_eq, opTyF_eq]

/-- Fast `inPlaceWhy` reading declarations from `df`. -/
def inPlaceWhyF (structs : List (String × List Ty)) (M : HModule) (df : Nat → Option Ty) (s : HStmt) :
    Option String :=
  let v := valOpF df
  let bits := opBitsF df
  let cv (o : Operand) : Bool := v o && (bits o == some 256 || bits o == some 1)
  let word (t : Ty) : Bool := Ty.value t && t.bits == 256
  let one (p : Ty → Bool) : Bool := match s.dsts with | [d] => p d.2 | _ => false
  let agg (t : Ty) : Bool := !Ty.value t && Ty.hType structs sizeFuel t
  let stab (t : Ty) : Bool := !Ty.value t && stableTy structs sizeFuel t
  match s.inst with
  | .base (.bin op a b) =>
    if op.generic then some "a generic division (stuck in H)"
    else if op == .evmSdiv || op == .evmSmod then
      some "evm_sdiv or evm_smod (the pass copies it to a new id)"
    else if op == .add || op == .sub || op == .mul || op == .shl || op == .shr || op == .sar ||
        op == .evmUdiv || op == .evmUmod || op == .evmExp || op == .evmByte ||
        op == .evmSignExtend then
      if bits a == some 256 && bits b == some 256 && one word then none
      else some "a bin on narrow or ill-typed operands (tier 3)"
    else
      if (bits a == some 256 || bits a == some 1) && bits b == bits a &&
          one (fun t => Ty.value t && some t.bits == bits a) then none
      else some "a bitwise op on narrow or ill-typed operands (tier 3)"
  | .base (.cmp op a b) =>
    let signed := op == .slt || op == .sgt || op == .sle || op == .sge
    if (bits a == some 256 || (!signed && bits a == some 1)) && bits b == bits a &&
        one (fun t => t == .int 1) then none
    else some "a comparison on narrow or ill-typed operands (tier 3)"
  | .base (.isZero a) =>
    if (bits a == some 256 || bits a == some 1) && one (fun t => t == .int 1) then none
    else some "is_zero of a narrow or ill-typed operand (tier 3)"
  | .base (.not a) =>
    if bits a == some 256 && one word then none else some "not of a narrow or ill-typed operand (tier 3)"
  | .base (.neg _) => some "neg (the pass rewrites it to sub)"
  | .base (.clz a) =>
    if bits a == some 256 && one word then none
    else some "a clz of a narrow or ill-typed operand (tier 3)"
  | .base (.ctz _) => some "a ctz outside the tier (an operand that is not narrow or 256 bits, or an i1)"
  | .base (.ovf _ _ _) => some "an overflow operation outside uaddo and usubo at 256 bits"
  | .base (.sat ..) => some "a saturating operation"
  | .base (.select ..) => some "select (lowered to xor/and/xor, which drops a pointer's origin)"
  | .base (.evm op args) =>
    if op == .codeLoad then some "an evm_code_load that is not one i256 result of a word operand"
    else match op.arity with
      | none => some "an EVM operation H does not define"
      | some (n, r) =>
        if args.length == n && args.all cv && s.dsts.length == r && s.dsts.all (fun d => word d.2) then
          none
        else if op == .mstore8 && s.dsts.isEmpty &&
            (match args with
              | [a, x] => cv a && v x && (match bits x with | some k => narrow k | none => false)
              | _ => false) then none
        else some "an evm operation with the wrong operands or results"
  | .base (.mload a ty) =>
    if !(bits a == some 256) then some "an mload address that is not a word"
    else if Ty.value ty then
      if ty.bits == 256 && one (fun t => compat structs t ty) then none
      else if ty.bits == 1 then some "an i1 typed load of a result of another type"
      else some "a narrow typed load of a result of another type"
    else if stab ty then (if one (· == ty) then none else some "an aggregate mload of another type")
    else if agg ty then some "an aggregate load with narrow or i1 members"
    else some "an mload at a type outside the tier"
  | .base (.mstore a x ty) =>
    if !(bits a == some 256) || !s.dsts.isEmpty then some "an mstore address that is not a word"
    else if Ty.value ty then
      if (ty.bits == 256 || narrowTy ty) && bits x == some ty.bits then none
      else some "an mstore at an i1 or of a value of another width (tier C)"
    else if agg ty then
      match x with
      | .var y => if df y == some ty then none else some "an aggregate mstore of another type"
      | .imm .. => some "an aggregate mstore of an immediate"
    else some "an mstore at a type outside the tier"
  | .base (.memzero d l) =>
    if cv d && cv l && s.dsts.isEmpty then none else some "a memzero with ill-typed operands"
  | .base (.malloc a) =>
    if cv a && one word then none else some "an evm_malloc with an ill-typed operand"
  | .base (.alloca ty) =>
    if coreTy structs ty && (sizeOf structs sizeFuel ty).isSome && one word then none
    else some "an alloca of a type outside the tier"
  | .base (.symAddr _) | .base (.symSize _) =>
    if one word then none else some "a symbol operation with a result that is not a word"
  | .base (.funcPtr _) => some "get_function_ptr"
  | .base (.blackBox _) => some "black_box"
  | .base (.insertValue ..) => some "insert_value"
  | .base (.extractValue ..) => some "extract_value with a value index"
  | .base (.keccakWords ws) =>
    if ws.all cv && one word then none else some "a keccak of ill-typed operands"
  | .base (.cast op x ty) =>
    match op with
    | .ptrToInt =>
      if bits x == some 256 && ty == .int 256 && s.dsts.map (·.2) == [ty] then none
      else some "a ptr_to_int outside the tier"
    | .intToPtr =>
      if bits x == some 256 && (match ty with | .ptr _ => coreTy structs ty | _ => false) &&
          s.dsts.map (·.2) == [ty] then none
      else some "an int_to_ptr outside the tier"
    | .bitcast =>
      if (bits x == some 256 || bits x == some 1) && Ty.value ty &&
          (ty.bits == 256 || ty.bits == 1) && coreTy structs ty && s.dsts.map (·.2) == [ty] then
        if (opTyF df x).any (fun xt => legalTy xt != legalTy ty) then none
        else some "a bitcast the pass drops"
      else some "a bitcast outside the tier"
    | .sext => some "sext"
    | .zext | .trunc => some "a zext or trunc outside the tier"
  | .base (.call g args) => callWhyF structs M df s g args
  | .gep baseTy base idxs =>
    if (match baseTy with | .ptr _ => true | _ => false) && opTyF df base == some baseTy &&
        coreTy structs baseTy && gepPathOk structs baseTy idxs && v base && idxs.all v &&
        one word then none
    else some "a gep outside the tier"
  | .mloadBytes a l =>
    if cv a && cv l && one word then none else some "an evm_mload_bytes with ill-typed operands"
  | .truncNuw a ty =>
    if ty == .int 1 && bits a == some 256 && one (· == .int 1) then none
    else some "a trunc_nuw outside the tier"
  | .aggMake .. => some "an agg.make is a window"
  | .extractConst .. => some "an extract_value is a window"
  | .enumMake .. | .enumTag .. | .enumIsVariant .. | .enumAssertVariant .. | .enumExtract ..
  | .enumGetTag .. | .enumAssertVariantRef .. | .enumProj .. => some "an enum instruction (before obj_lower)"
  | .divOvf .. => some "an overflow-reporting division (evm_udivo, evm_sdivo)"
  | .bswap _ => some "bswap (the pass lowers it to a network of shifts and masks)"
  | .objAlloc .. | .objProj .. | .objIndex .. | .objLoad .. | .objStore .. | .objStoreV ..
  | .objMaterializeStack .. => some "an obj instruction (after the pass)"
  | .constRef .. | .constProj .. | .constIndex .. | .constLoad .. =>
    some "a const instruction (after the pass)"

theorem inPlaceWhyF_eq (structs : List (String × List Ty)) (M : HModule) (D : List (Nat × Ty)) (s : HStmt) :
    inPlaceWhyF structs M (fun x => D.lookup x) s = inPlaceWhy structs M D s := by
  unfold inPlaceWhyF inPlaceWhy
  simp only [valOpF_eq, opBitsF_eq, opTyF_eq, callWhyF_eq]

/-- Fast `ovfOk` reading declarations from `df`. -/
def ovfOkF (df : Nat → Option Ty) (d : Nat) (a b : Operand) : Bool :=
  opBitsF df a == some 256 && opBitsF df b == some 256 && decide (a ≠ .var d ∧ b ≠ .var d)

/-- Fast `classifyOvf` reading declarations from `df`. -/
def classifyOvfF (df : Nat → Option Ty) (d f : Nat) (op : OvfOp) (a b : Operand) : Except String RK :=
  if ovfOkF df d a b then
    match op with
    | .uaddo => .ok (.ovf true d f a b)
    | .usubo => .ok (.ovf false d f a b)
    | .umulo => .ok (mulRK d f a b)
    | .saddo | .ssubo | .smulo => .error "an overflow operation outside uaddo, usubo and umulo at 256 bits"
  else .error "an overflow operation of operands that are not words, or reading its result"

/-- Fast `sameOk` reading declarations from `df`. -/
def sameOkF (df : Nat → Option Ty) (τ : Ty) : HInst → Bool
  | .base (.bin op a b) =>
    (match op with | .and | .or | .xor | .shr | .evmUdiv | .evmUmod => true | _ => false) &&
      match opBitsF df a with
      | some k => narrow k && opBitsF df b == some k && decide (τ = .int k)
      | none => false
  | .base (.cmp cop a b) =>
    (match cop with | .lt | .gt | .le | .ge | .eq | .ne => true | _ => false) &&
      match opBitsF df a with
      | some k => narrow k && opBitsF df b == some k && decide (τ = .int 1)
      | none => false
  | .base (.isZero a) =>
    match opBitsF df a with
    | some k => narrow k && decide (τ = .int 1)
    | none => false
  | .base (.mload a (.int k)) => opBitsF df a == some 256 && narrow k && decide (τ = .int k)
  | _ => false

/-- Fast `notOk` reading declarations from `df`. -/
def notOkF (df : Nat → Option Ty) (τ : Ty) (a : Operand) : Option Nat :=
  match opBitsF df a with
  | some k => if narrow k && decide (τ = .int k) then some k else none
  | none => none

/-- Fast `classifyMk` reading declarations from `df`. -/
def classifyMkF (structs : List (String × List Ty)) (df : Nat → Option Ty) (d : Nat) (dty ty : Ty)
    (args : List AggArg) : Except String RK :=
  match ty.fieldTys structs with
  | none => .error "an agg.make of a type with no fields"
  | some fs =>
    if decide (dty = ty) && !Ty.value ty && Ty.hType structs sizeFuel ty && args.length == fs.length &&
        (args.zip fs).all (fun (a, F) => match a with
          | .op o => if Ty.value F then valOpF df o && opBitsF df o == some F.bits else
              (match o with | .var y => decide (df y = some F) | .imm .. => false)
          | .zero zT => decide (zT = F) && !Ty.value zT) then .ok (.mkAgg d ty args fs)
    else .error "an agg.make outside the tier"

/-- Fast `classifyExt` reading declarations from `df`. -/
def classifyExtF (structs : List (String × List Ty)) (df : Nat → Option Ty) (d : Nat) (F : Ty)
    (a k : Nat) : Except String RK :=
  match df a with
  | none => .error "an extract_value of an undeclared value"
  | some A =>
    match A.fieldTys structs with
    | none => .error "an extract_value of a scalar"
    | some fs =>
      if Ty.value A || !Ty.hType structs sizeFuel A then .error "an extract_value outside the tier"
      else match fs[k]? with
        | none => .error "an extract_value past the fields"
        | some F' =>
          if !compat structs F F' then .error "an extract_value result of another type"
          else if decide (F' = .int 1) then .ok (.extB d (.var a) k) else .ok (.ext d F (.var a) k)

/-- Fast `classifyNot` reading declarations from `df`. -/
def classifyNotF (df : Nat → Option Ty) (d : Nat) (τ : Ty) (a : Operand) : RK :=
  match notOkF df τ a with
  | some n => .notN d n a
  | none => .inPlace

/-- Fast `classifySame` reading declarations from `df`. -/
def classifySameF (df : Nat → Option Ty) (d : Nat) (τ : Ty) (i : HInst) : RK :=
  if sameOkF df τ i then .same d τ i else .inPlace

/-- Fast `arithOk` reading declarations from `df`. -/
def arithOkF (df : Nat → Option Ty) (τ : Ty) (op : BinOp) (a b : Operand) : Option Nat :=
  if (match op with | .add | .sub | .mul | .shl | .sar => true | _ => false) then
    match opBitsF df a with
    | some k => if narrow k && opBitsF df b == some k && decide (τ = .int k) then some k else none
    | none => none
  else none

/-- Fast `classifyBin` reading declarations from `df`. -/
def classifyBinF (df : Nat → Option Ty) (d : Nat) (τ : Ty) (op : BinOp) (a b : Operand) : RK :=
  match arithOkF df τ op a b with
  | some k => .arithN d k op a b
  | none => classifySameF df d τ (.base (.bin op a b))

/-- Fast `classifyOvfN` reading declarations from `df`. -/
def classifyOvfNF (df : Nat → Option Ty) (d f k : Nat) (op : OvfOp) (a b : Operand) :
    Except String RK :=
  if narrow k && opBitsF df a == some k && opBitsF df b == some k && decide (a ≠ .var d ∧ b ≠ .var d) then
    match op with
    | .uaddo | .usubo | .umulo => .ok (.ovfN op d f k a b)
    | .saddo | .ssubo | .smulo => .error "an overflow operation outside uaddo, usubo and umulo"
  else .error "an overflow operation of operands that are not words, or reading its result"

/-- Fast `classifyDiv` reading declarations from `df`. -/
def classifyDivF (df : Nat → Option Ty) (ds : List (Nat × Ty)) (op : DivOvfOp) (a b : Operand) :
    Except String RK :=
  match op, ds with
  | .udivo, [(d, .int k), (f, .int 1)] =>
    if (k == 256 || narrow k) && opBitsF df a == some k && opBitsF df b == some k &&
        decide (a ≠ .var d ∧ b ≠ .var d) then .ok (.udivo d f k a b)
    else .error "an evm_udivo of operands that are not words, or reading its result"
  | _, _ => .error "evm_sdivo, or an evm_udivo outside the tier"

/-- Fast `classifySovf` reading declarations from `df`. -/
def classifySovfF (df : Nat → Option Ty) (d f k : Nat) (add : Bool) (a b : Operand) : Except String RK :=
  if opBitsF df a == some k && opBitsF df b == some k then
    if k == 256 then
      if decide (a ≠ .var d ∧ b ≠ .var d) then .ok (.sovf add d f a b)
      else .error "a signed overflow operation reading its result"
    else if narrow k then .ok (.sovfN add d f k a b)
    else .error "a signed overflow operation outside the tier"
  else .error "an overflow operation of operands that are not words, or reading its result"

/-- Fast `classifyDivS` reading declarations from `df`. -/
def classifyDivSF (df : Nat → Option Ty) (ds : List (Nat × Ty)) (a b : Operand) : Except String RK :=
  match ds with
  | [(d, .int k), (f, .int 1)] =>
    if narrow k && opBitsF df a == some k && opBitsF df b == some k && decide (a ≠ .var d ∧ b ≠ .var d) then
      .ok (.sdivoN d f k a b)
    else .error "an evm_sdivo of operands that are not narrow words, or reading its result"
  | _ => .error "an evm_sdivo outside the tier"

/-- Fast `scmpOk` reading declarations from `df`. -/
def scmpOkF (df : Nat → Option Ty) (τ : Ty) (op : CmpOp) (a b : Operand) : Option Nat :=
  if (match op with | .slt | .sgt | .sle | .sge => true | _ => false) then
    match opBitsF df a with
    | some k => if narrow k && opBitsF df b == some k && decide (τ = .int 1) then some k else none
    | none => none
  else none

/-- Fast `classifyScmp` reading declarations from `df`. -/
def classifyScmpF (df : Nat → Option Ty) (d : Nat) (τ : Ty) (op : CmpOp) (a b : Operand) : RK :=
  match scmpOkF df τ op a b with
  | some k => .scmpN d k op a b
  | none => classifySameF df d τ (.base (.cmp op a b))

/-- Fast `classifyCtz` reading declarations from `df`. -/
def classifyCtzF (df : Nat → Option Ty) (d : Nat) (τ : Ty) (a : Operand) : RK :=
  match opBitsF df a with
  | some k =>
    if (narrow k || k == 256) && decide (τ = .int k) && decide (a ≠ .var d) then .ctzW d k a else .inPlace
  | none => .inPlace

/-- Fast `classifyBswap` reading declarations from `df`. -/
def classifyBswapF (df : Nat → Option Ty) (d : Nat) (τ : Ty) (a : Operand) : RK :=
  match opBitsF df a with
  | some k =>
    if (k == 16 || k == 32 || k == 64 || k == 128) && decide (τ = .int k) && decide (a ≠ .var d)
    then .bswapN d k a else .inPlace
  | none => .inPlace

/-- Fast `classifyStoreB` reading declarations from `df`. -/
def classifyStoreBF (df : Nat → Option Ty) (a x : Operand) : RK :=
  if opBitsF df a == some 256 && opBitsF df x == some 1 then .storeB a x else .inPlace

/-- Fast `classifyTN` reading declarations from `df`. -/
def classifyTNF (df : Nat → Option Ty) (d : Nat) (τ : Ty) (x : Operand) (ty : Ty) : RK :=
  match τ, ty with
  | .int n, .int n' =>
    if n == n' && narrow n && opBitsF df x == some 256 then .truncNuw d n x else .inPlace
  | _, _ => .inPlace

/-- Fast `classifyLoad` reading declarations from `df`. -/
def classifyLoadF (structs : List (String × List Ty)) (df : Nat → Option Ty) (d : Nat) (τ : Ty)
    (a : Operand) (ty : Ty) : RK :=
  if sameOkF df τ (.base (.mload a ty)) then .same d τ (.base (.mload a ty))
  else if decide (ty = .int 1) && decide (τ = .int 1) && opBitsF df a == some 256 then .loadB d a
  else if !Ty.value ty && decide (τ = ty) && opBitsF df a == some 256 &&
      Ty.hType structs sizeFuel ty && !stableTy structs sizeFuel ty then .loadAgg d ty a
  else .inPlace

/-- Fast `classify` reading declarations from `df`. -/
def classifyF (structs : List (String × List Ty)) (df : Nat → Option Ty) (s : HStmt) :
    Except String RK :=
  match s.dsts, s.inst with
  | [(d, .int m)], .base (.cast .zext x (.int m')) =>
    match opBitsF df x with
    | some k =>
      if m == m' && (k == 1 || narrow k) && k < m && (narrow m || m == 256) then .ok (.zext d k x)
      else .error "a zext outside the tier"
    | none => .error "a zext of an ill-typed operand"
  | [(d, .int n)], .base (.cast .trunc x (.int n')) =>
    match opBitsF df x with
    | some k =>
      if n == n' && narrow n && (narrow k || k == 256) && n < k then .ok (.trunc d n k x)
      else .error "a trunc outside the tier"
    | none => .error "a trunc of an ill-typed operand"
  | [(d, .int k), (f, .int 1)], .base (.ovf .saddo a b) => classifySovfF df d f k true a b
  | [(d, .int k), (f, .int 1)], .base (.ovf .ssubo a b) => classifySovfF df d f k false a b
  | [(d, .int 256), (f, .int 1)], .base (.ovf op a b) => classifyOvfF df d f op a b
  | [(d, .int k), (f, .int 1)], .base (.ovf op a b) => classifyOvfNF df d f k op a b
  | _, .base (.cast .zext ..) => .error "a zext outside the tier"
  | _, .base (.cast .trunc ..) => .error "a trunc outside the tier"
  | _, .base (.ovf ..) => .error "an overflow operation outside uaddo, usubo and umulo at 256 bits"
  | ds, .divOvf .sdivo a b => classifyDivSF df ds a b
  | ds, .divOvf op a b => classifyDivF df ds op a b
  | [(d, dty)], .aggMake ty args => classifyMkF structs df d dty ty args
  | _, .aggMake .. => .error "an agg.make outside the tier"
  | [(d, F)], .extractConst (.var a) k => classifyExtF structs df d F a k
  | _, .extractConst .. => .error "an extract_value outside the tier"
  | [(d, .int m)], .base (.cast .sext x (.int m')) =>
    match opBitsF df x with
    | some k =>
      if m == m' && narrow k && (narrow m || m == 256) && k < m then .ok (.sext d k m x)
      else .error "a sext outside the tier"
    | none => .error "a sext of an ill-typed operand"
  | _, .base (.cast .sext ..) => .error "a sext outside the tier"
  | [(d, τ)], .base (.not a) => .ok (classifyNotF df d τ a)
  | [(d, τ)], .base (.cmp op a b) => .ok (classifyScmpF df d τ op a b)
  | [(d, τ)], .base (.bin op a b) => .ok (classifyBinF df d τ op a b)
  | [(d, τ)], .base (.mload a ty) => .ok (classifyLoadF structs df d τ a ty)
  | [(d, τ)], .truncNuw x ty => .ok (classifyTNF df d τ x ty)
  | [], .base (.mstore a x (.int 1)) => .ok (classifyStoreBF df a x)
  | [(d, τ)], .bswap a => .ok (classifyBswapF df d τ a)
  | [(d, τ)], .base (.ctz a) => .ok (classifyCtzF df d τ a)
  | [(d, .int 256)], .base (.evm .codeLoad [off]) =>
    if opBitsF df off == some 256 then .ok (.codeLoad d off)
    else .error "an evm_code_load of an operand that is not a word"
  | [(d, τ)], i => .ok (classifySameF df d τ i)
  | _, _ => .ok .inPlace

theorem sameOkF_eq (D : List (Nat × Ty)) (τ : Ty) (i : HInst) : sameOkF (fun x => D.lookup x) τ i = sameOk D τ i := by
  cases i with
  | base bi => cases bi <;> simp only [sameOkF, sameOk, opBitsF_eq]
  | _ => rfl

theorem classifyF_eq (structs : List (String × List Ty)) (D : List (Nat × Ty)) (s : HStmt) :
    classifyF structs (fun x => D.lookup x) s = classify structs D s := by
  rcases s with ⟨ds, inst⟩
  unfold classifyF classify
  simp only [classifySovfF, classifySovf, classifyOvfF, classifyOvf, ovfOkF, ovfOk,
    classifyOvfNF, classifyOvfN, classifyDivSF, classifyDivS, classifyDivF, classifyDiv,
    classifyMkF, classifyMk, classifyExtF, classifyExt, classifyNotF, classifyNot, notOkF, notOk,
    classifyScmpF, classifyScmp, scmpOkF, scmpOk, classifySameF, classifySame, sameOkF_eq,
    classifyBinF, classifyBin, arithOkF, arithOk, classifyLoadF, classifyLoad, classifyTNF, classifyTN,
    classifyStoreBF, classifyStoreB, classifyBswapF, classifyBswap, classifyCtzF, classifyCtz,
    opBitsF_eq, valOpF_eq]
  rfl

/-- Fast `fitsLocally` reading block bounds from a lookup function `bf`. -/
def fitsLocallyF (bf : Nat → Option Nat) : Operand → Nat → Bool
  | .imm _ c, t => decide (c < 2 ^ t)
  | .var x, t => (bf x).any (· ≤ t)

theorem fitsLocallyF_eq {bf : Nat → Option Nat} {bnd : List (Nat × Nat)}
    (h : ∀ x, bf x = bnd.lookup x) (o : Operand) (t : Nat) :
    fitsLocallyF bf o t = fitsLocally bnd o t := by
  cases o with
  | imm _ _ => rfl
  | var x => simp only [fitsLocallyF, fitsLocally, h]

/-- Fast `RK.fold` reading block bounds from `bf`. -/
def RK.foldF (bf : Nat → Option Nat) : RK → RK
  | .mulp d f x k => if fitsLocallyF bf x (256 - k) then .mulpZ d f x k else .mulp d f x k
  | r => r

theorem RK.foldF_eq {bf : Nat → Option Nat} {bnd : List (Nat × Nat)}
    (h : ∀ x, bf x = bnd.lookup x) (r : RK) :
    r.foldF bf = r.fold bnd := by
  cases r <;> simp only [RK.foldF, RK.fold, fitsLocallyF_eq h]

/-- Fast `expectWins` reading block bounds from `bf`. -/
def expectWinsF (bf : Nat → Option Nat) (ρ : Nat → Nat) : RK → List Nat → List (List HStmt)
  | .trunc _ n k x, [d'] =>
    if k == 256 then
      ⟨[(d', .int 256)], .base (.bin .and (wop ρ x) (.imm 256 (2 ^ n - 1)))⟩ ::
        (if fitsLocallyF bf x n then [⟨[(d', .int 256)], .base (.bin .or (wop ρ x) (.imm 256 0))⟩] else [])
        |>.map fun w => [w]
    else []
  | k, ids => expectWins [] ρ k ids

theorem expectWinsF_eq {bf : Nat → Option Nat} {bnd : List (Nat × Nat)}
    (h : ∀ x, bf x = bnd.lookup x) (ρ : Nat → Nat) (k : RK) (ids : List Nat) :
    expectWinsF bf ρ k ids = expectWins bnd ρ k ids := by
  unfold expectWinsF
  split
  · simp only [expectWins, fitsLocallyF_eq h]
  · next hne =>
    unfold expectWins
    split <;> first | rfl | exact (hne _ _ _ _ _ rfl rfl).elim

/-- Fast `newBound` reading declarations from `df`. -/
def newBoundF (df : Nat → Option Ty) (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, .int 256)], .base (.bin .shr (.imm _ c) y) =>
    if c ≤ 256 && opBitsF df y == some 256 then some (v, 256 - c) else none
  | [(v, .int 256)], .base (.bin .and a b) =>
    match maskOf a <|> maskOf b with
    | some k => if k < 256 && opBitsF df a == some 256 && opBitsF df b == some 256 then some (v, k) else none
    | none => none
  | [(v, .int 256)], .base (.cast .bitcast x (.int 256)) =>
    if opBitsF df x == some 1 then some (v, 1) else none
  | [(v, .int 256)], .base (.cast .zext x (.int 256)) =>
    match opBitsF df x with
    | some k => if k == 1 || narrow k then some (v, k) else none
    | none => none
  | _, _ => none

theorem newBoundF_eq (D : List (Nat × Ty)) (s : HStmt) : newBoundF (fun x => D.lookup x) s = newBound D s := by
  simp only [newBoundF, newBound, opBitsF_eq]

/-- Lookup of a `NatMap (Option Nat)` block-bounds table (`some none` represents deletion). -/
def bndFind (m : Steps.NatMap (Option Nat)) (x : Nat) : Option Nat :=
  match m.find? x with
  | some v => v
  | none => none

/-- O(log B) `updBounds` updating a `NatMap (Option Nat)` table. -/
def updBoundsM (df : Nat → Option Ty) (bnd : Steps.NatMap (Option Nat)) (s : HStmt) :
    Steps.NatMap (Option Nat) :=
  let bnd₁ := s.dsts.foldl (fun m d => m.insert d.1 none) bnd
  match newBoundF df s with
  | some (v, k) => bnd₁.insert v (some k)
  | none => bnd₁

private theorem foldl_insert_none (ds : List (Nat × Ty)) (m : Steps.NatMap (Option Nat)) (x : Nat) :
    bndFind (ds.foldl (fun m d => m.insert d.1 none) m) x =
      if ds.any (·.1 == x) then none else bndFind m x := by
  induction ds generalizing m with
  | nil => simp [bndFind]
  | cons d ds ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih]
    by_cases hds : ds.any (·.1 == x) = true
    · simp [hds]
    · have hds' : ds.any (·.1 == x) = false := by cases h : ds.any (·.1 == x) <;> simp_all
      simp only [hds', Bool.or_false, bndFind, Steps.NatMap.find?_insert]
      by_cases hdx : d.1 = x
      · subst hdx; simp
      · have h1 : (d.1 == x) = false := beq_false_of_ne hdx
        simp [h1, Ne.symm hdx]

private theorem lookup_filter_not_any (bnd : List (Nat × Nat)) (ds : List (Nat × Ty)) (x : Nat) :
    (bnd.filter fun p => !(ds.any (·.1 == p.1))).lookup x =
      if ds.any (·.1 == x) then none else bnd.lookup x := by
  induction bnd with
  | nil => simp [List.lookup]
  | cons p ps ih =>
    simp only [List.filter_cons]
    by_cases hp : ds.any (·.1 == p.1) = true
    · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hxp : x = p.1
      · subst hxp; simp [hp]
      · simp [List.lookup, beq_false_of_ne hxp]
    · have hp' : ds.any (·.1 == p.1) = false := by cases h : ds.any (·.1 == p.1) <;> simp_all
      simp only [hp', Bool.not_false, ↓reduceIte, List.lookup]
      by_cases hxp : x = p.1
      · subst hxp; simp [hp']
      · simp [beq_false_of_ne hxp, ih]

theorem updBoundsM_eq {D : List (Nat × Ty)} {bndM : Steps.NatMap (Option Nat)} {bnd : List (Nat × Nat)}
    (h : ∀ x, bndFind bndM x = bnd.lookup x) (s : HStmt) (x : Nat) :
    bndFind (updBoundsM (fun y => D.lookup y) bndM s) x = (updBounds D bnd s).lookup x := by
  unfold updBoundsM updBounds
  rw [newBoundF_eq]
  cases hn : newBound D s with
  | none =>
    simp only [Option.toList_none, List.nil_append]
    rw [foldl_insert_none, lookup_filter_not_any, h]
  | some p =>
    rcases p with ⟨v, k⟩
    simp only [Option.toList_some, List.cons_append, List.nil_append, List.lookup]
    by_cases hxv : x = v
    · subst hxv; simp [bndFind, Steps.NatMap.find?_insert]
    · have h1 : (x == v) = false := beq_false_of_ne hxv
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hbi : bndFind ((s.dsts.foldl (fun m d => m.insert d.1 none) bndM).insert v (some k)) x =
          bndFind (s.dsts.foldl (fun m d => m.insert d.1 none) bndM) x := by
        simp [bndFind, Steps.NatMap.find?_insert, hxv]
      rw [hbi, foldl_insert_none, lookup_filter_not_any, h]

/-- Fast `plainOp` reading declarations from `df`. -/
def plainOpF (structs : List (String × List Ty)) (df : Nat → Option Ty) : Operand → Bool
  | .var x => (df x).any (plainTyB structs)
  | .imm n _ => !narrow n

theorem plainOpF_eq (structs : List (String × List Ty)) (D : List (Nat × Ty)) :
    plainOpF structs (fun x => D.lookup x) = plainOp structs D := by
  funext o; cases o <;> rfl

/-- Fast `plainGen` reading declarations from `df`. -/
def plainGenF (structs : List (String × List Ty)) (df : Nat → Option Ty) (s : HStmt) : Bool :=
  (tblFree s.inst || stabLoad structs s.inst) && s.inst.ops.all (plainOpF structs df) &&
    s.dsts.all (fun d => plainTyB structs d.2) &&
    match s.inst with
    | .base (.mload _ ty) | .base (.mstore _ _ ty) | .base (.cast _ _ ty) => !narrowTy ty
    | _ => true

/-- Fast `narrowStore` reading declarations from `df`. -/
def narrowStoreF (structs : List (String × List Ty)) (df : Nat → Option Ty) (s : HStmt) : Bool :=
  match s.inst with
  | .base (.mstore a x ty) =>
    narrowTy ty && plainOpF structs df a && valOpF df x && opBitsF df x == some ty.bits && s.dsts.isEmpty
  | .base (.evm .mstore8 [a, x]) =>
    plainOpF structs df a && valOpF df x && (match opBitsF df x with | some k => narrow k | none => false) &&
      s.dsts.isEmpty
  | _ => false

/-- Fast `plainShape` reading declarations from `df`. -/
def plainShapeF (structs : List (String × List Ty)) (df : Nat → Option Ty) (s : HStmt) : Bool :=
  match s.inst with
  | .base (.call ..) => true
  | .gep _ b idxs => plainOpF structs df b && idxs.all (valOpF df) && s.dsts.all fun d => plainTyB structs d.2
  | .base (.mstore a (.var y) ty) =>
    if Ty.value ty then plainGenF structs df s || narrowStoreF structs df s
    else plainOpF structs df a && decide (df y = some ty) && Ty.hType structs sizeFuel ty && s.dsts.isEmpty
  | _ => plainGenF structs df s || narrowStoreF structs df s

theorem plainShapeF_eq (structs : List (String × List Ty)) (D : List (Nat × Ty)) (s : HStmt) :
    plainShapeF structs (fun x => D.lookup x) s = plainShape structs D s := by
  simp only [plainShapeF, plainShape, plainGenF, plainGen, narrowStoreF, narrowStore,
    plainOpF_eq, valOpF_eq, opBitsF_eq]

/-- Fast `bodyOk` using lookup function `df` and `NatMap`-backed block bounds `bndM`. -/
def bodyOkF (structs : List (String × List Ty)) (M : HModule) (df : Nat → Option Ty)
    (ρ : Nat → Nat) : Steps.NatMap (Option Nat) → List HStmt → List HStmt → Except String Found
  | _, [], [] => .ok ⟨[], []⟩
  | _, [], _ :: _ => .error "statements differ"
  | bndM, s :: rest, body' =>
    match classifyF structs df s with
    | .error e => .error e
    | .ok k₀ =>
    match RK.foldF (bndFind bndM) k₀ with
    | .inPlace =>
      match body' with
      | [] => .error "statements differ"
      | s' :: rest' =>
        match inPlaceWhyF structs M df s with
        | some e => .error e
        | none =>
          if !plainShapeF structs df s then .error "an operand or a result of a narrow type"
          else if s' ≠ legalStmt ρ s then .error "a statement differs"
          else bodyOkF structs M df ρ (updBoundsM df bndM s) rest rest'
    | k =>
      let win := body'.take k.winLen
      match winIds win with
      | none => .error "a window defines something other than one value a statement"
      | some ids =>
        if win.length ≠ k.winLen || !((expectWinsF (bndFind bndM) ρ k ids).any fun e => decide (win = e)) then
          .error "a rewritten statement's window differs"
        else
          match bodyOkF structs M df ρ (updBoundsM df bndM s) rest (body'.drop k.winLen) with
          | .error e => .error e
          | .ok r => .ok ⟨k.renPairs ids ++ r.ren, k.tmpIds ids ++ r.tmp⟩

theorem bodyOkF_eq (structs : List (String × List Ty)) (M : HModule) (D : List (Nat × Ty)) (ρ : Nat → Nat) :
    ∀ (bndM : Steps.NatMap (Option Nat)) (bnd : List (Nat × Nat))
      (_ : ∀ x, bndFind bndM x = bnd.lookup x) (body body' : List HStmt),
      bodyOkF structs M (fun x => D.lookup x) ρ bndM body body' = bodyOk structs M D ρ bnd body body'
  | _, _, _, [], [] => rfl
  | _, _, _, [], _ :: _ => rfl
  | bndM, bnd, hb, s :: rest, body' => by
    unfold bodyOkF bodyOk
    rw [classifyF_eq]
    cases classify structs D s with
    | error e => rfl
    | ok k₀ =>
      dsimp only
      rw [RK.foldF_eq hb]
      cases hk : k₀.fold bnd with
      | inPlace =>
        cases body' with
        | nil => rfl
        | cons s' rest' =>
          simp only [inPlaceWhyF_eq, plainShapeF_eq]
          cases inPlaceWhy structs M D s with
          | some e => rfl
          | none =>
            by_cases hps : plainShape structs D s = true
            · simp only [hps, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hs' : s' ≠ legalStmt ρ s
              · simp [hs']
              · simp only [hs', ↓reduceIte]
                exact bodyOkF_eq structs M D ρ (updBoundsM (fun x => D.lookup x) bndM s) (updBounds D bnd s)
                  (updBoundsM_eq hb s) rest rest'
            · simp [hps]
      | _ =>
        simp only [expectWinsF_eq hb]
        cases winIds (body'.take _) with
        | none => rfl
        | some ids =>
          split
          · rfl
          · rw [bodyOkF_eq structs M D ρ (updBoundsM (fun x => D.lookup x) bndM s) (updBounds D bnd s)
              (updBoundsM_eq hb s) rest (body'.drop _)]

/-- Fast `phisWhy` reading declarations from `df`. -/
def phisWhyF (structs : List (String × List Ty)) (df : Nat → Option Ty) (ρ : Nat → Nat) :
    List Phi → List Phi → Option String
  | [], [] => none
  | φ :: ps, φ' :: ps' =>
    if φ' ≠ { mapPhi (wop ρ) φ with ty := legalTy φ.ty } then some "phis differ"
    else if !(φ.incoming.all fun q =>
        immOk q.1 && (opTyF df q.1).any (fun t => compat structs t φ.ty)) then
      some "a phi operand of another type than the phi"
    else phisWhyF structs df ρ ps ps'
  | _, _ => some "phis differ"

theorem phisWhyF_eq (structs : List (String × List Ty)) (D : List (Nat × Ty)) (ρ : Nat → Nat) :
    ∀ ps ps', phisWhyF structs (fun x => D.lookup x) ρ ps ps' = phisWhy structs D ρ ps ps'
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | φ :: ps, φ' :: ps' => by
    simp only [phisWhyF, phisWhy, opTyF_eq, phisWhyF_eq structs D ρ ps ps']

/-- Fast `retOk` reading declarations from `df`. -/
def retOkF (structs : List (String × List Ty)) (df : Nat → Option Ty) (f : HFunc) (vs : List Operand) :
    Bool :=
  vs.length == f.rets.length &&
    (vs.zip f.rets).all fun (o, r) => (opTyF df o).any (fun ty => compat structs ty r)

/-- Fast `termOpsOk` reading declarations from `df`. -/
def termOpsOkF (df : Nat → Option Ty) (t : HTerm) : Bool :=
  t.ops.all fun o => valOpF df o && (termWide t || opBitsF df o == some 256 || opBitsF df o == some 1)

/-- Fast `retBad` reading declarations from `df`. -/
def retBadF (structs : List (String × List Ty)) (df : Nat → Option Ty) (f : HFunc) : HTerm → Bool
  | .base (.ret vs) => !retOkF structs df f vs
  | _ => false

/-- Fast `termWhy` reading declarations from `df`. -/
def termWhyF (structs : List (String × List Ty)) (df : Nat → Option Ty) (f : HFunc) (ρ : Nat → Nat)
    (t t' : HTerm) : Option String :=
  if !termOpsOkF df t then some "a terminator operand that is not a scalar of the tier"
  else if retBadF structs df f t then some "returned values differ from the function's results"
  else if t' ≠ t.mapOps (wop ρ) then some "terminator differs"
  else none

theorem termWhyF_eq (structs : List (String × List Ty)) (D : List (Nat × Ty)) (f : HFunc) (ρ : Nat → Nat)
    (t t' : HTerm) : termWhyF structs (fun x => D.lookup x) f ρ t t' = termWhy structs D f ρ t t' := by
  have hrb : retBadF structs (fun x => D.lookup x) f t = retBad structs D f t := by
    cases t with
    | base bt => cases bt <;> simp only [retBadF, retBad, retOkF, retOk, opTyF_eq]
    | _ => rfl
  simp only [termWhyF, termWhy, termOpsOkF, termOpsOk, hrb, valOpF_eq, opBitsF_eq, opTyF_eq]
  rfl

/-- Fast `blocksOk` reading declarations from `df`. -/
def blocksOkF (structs : List (String × List Ty)) (M : HModule) (df : Nat → Option Ty) (f : HFunc)
    (ρ : Nat → Nat) : List HBlock → List HBlock → Except String Found
  | [], [] => .ok ⟨[], []⟩
  | b :: bs, b' :: bs' =>
    if b'.id ≠ b.id then .error "block ids differ"
    else match bodyOkF structs M df ρ .empty b.body b'.body with
      | .error e => .error e
      | .ok r =>
        match phisWhyF structs df ρ b.phis b'.phis with
        | some e => .error e
        | none =>
          match termWhyF structs df f ρ b.term b'.term with
          | some e => .error e
          | none =>
            match blocksOkF structs M df f ρ bs bs' with
            | .error e => .error e
            | .ok r' => .ok ⟨r.ren ++ r'.ren, r.tmp ++ r'.tmp⟩
  | _, _ => .error "blocks differ"

theorem blocksOkF_eq (structs : List (String × List Ty)) (M : HModule) (D : List (Nat × Ty)) (f : HFunc)
    (ρ : Nat → Nat) :
    ∀ bs bs', blocksOkF structs M (fun x => D.lookup x) f ρ bs bs' = blocksOk structs M D f ρ bs bs'
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, b' :: bs' => by
    unfold blocksOkF blocksOk
    split
    · rfl
    · rw [bodyOkF_eq structs M D ρ .empty [] (fun _ => rfl), phisWhyF_eq, termWhyF_eq,
        blocksOkF_eq structs M D f ρ bs bs']

/-- Fast `NatMap`-backed `whyRest` (`whyRestM_eq`). -/
def whyRestM (M : HModule) (f f' : HFunc) (m : List (Nat × Nat)) : Option String :=
  let structs := M.structs
  if f'.name ≠ f.name then some "function name"
  else if f'.params ≠ f.params.map (fun p => (p.1, legalTy p.2)) then some "parameters differ"
  else if f'.rets ≠ f.rets.map legalTy then some "return types differ"
  else if !f.params.all (fun p => Ty.value p.2) then some "an aggregate parameter"
  else if !f.rets.all Ty.value then some "an aggregate return"
  else
    let DM := Steps.NatMap.ofList f.decls
    let RM := Steps.NatMap.ofList m
    match blocksOkF structs M DM.find? f (renIdM RM) f.blocks f'.blocks with
    | .error e => some e
    | .ok r =>
      let K := idSet f
      let K' := idSet f'
      if r.ren ≠ m then some "the renaming is not that of the windows"
      else if !Steps.distinct (r.ren.map (·.1)) then some "an id is replaced twice"
      else if !Steps.distinct (r.ren.map (·.2) ++ r.tmp) then some "a new id is defined twice"
      else if !((r.ren.map (·.2) ++ r.tmp).all fun x => (K.find? x).isNone) then
        some "a new id is in the input"
      else if !(r.ren.all fun p => (K'.find? p.1).isNone) then
        some "a replaced id is named in the output"
      else none

theorem whyRestM_eq (M : HModule) (f f' : HFunc) (m : List (Nat × Nat)) :
    whyRestM M f f' m = whyRest M f f' m := by
  unfold whyRestM whyRest
  have hD : (Steps.NatMap.ofList f.decls).find? = (fun x => f.decls.lookup x) :=
    funext (Steps.NatMap.find?_ofList f.decls)
  simp only [hD, renIdM_ofList, blocksOkF_eq]

/-- Fast untrusted `foldBody` using `df` and `NatMap` block bounds. -/
private def foldBodyF (structs : List (String × List Ty)) (df : Nat → Option Ty) (base : Nat) :
    Steps.NatMap (Option Nat) → List HStmt → List HStmt → List HStmt × List (Nat × Nat)
  | _, [], rest => (rest, [])
  | bndM, s :: ss, body' =>
    match classifyF structs df s with
    | .error _ =>
      let r := foldBodyF structs df base (updBoundsM df bndM s) ss (body'.drop 1)
      (body'.take 1 ++ r.1, r.2)
    | .ok k₀ =>
      match RK.foldF (bndFind bndM) k₀ with
      | .inPlace =>
        let r := foldBodyF structs df base (updBoundsM df bndM s) ss (body'.drop 1)
        (body'.take 1 ++ r.1, r.2)
      | .mulpZ _ f _ _ =>
        let r := foldBodyF structs df base (updBoundsM df bndM s) ss (body'.drop 1)
        (body'.take 1 ++ zStmt (base + f) :: r.1, (f, base + f) :: r.2)
      | k =>
        let r := foldBodyF structs df base (updBoundsM df bndM s) ss (body'.drop k.winLen)
        (body'.take k.winLen ++ r.1, r.2)

/-- The function `f₂` (the output with its code loads put back) as `EvmLeg` reads it against the input
    `f`: with the folded flags named.  The new ids are above every id of the output. -/
def foldFunc (structs : List (String × List Ty)) (f f₂ : HFunc) : HFunc :=
  if !hasPow2Mul f then f₂
  else
    let base := f₂.ids.foldl max 0 + 1
    let DM := Steps.NatMap.ofList f.decls
    { f₂ with blocks := (f.blocks.zip f₂.blocks).map fun (b, b₂) =>
        let r := foldBodyF structs DM.find? base .empty b.body b₂.body
        { b₂ with body := r.1, term := foldTerm r.2 b.term b₂.term } }

/-- Why the pair `(f, f')` is rejected with the renaming `m`, if it is: `none` is acceptance. -/
def whyWith (M : HModule) (f f' : HFunc) (m : List (Nat × Nat)) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else typesWhy M.structs f <|> whyRestM M f f' m

/-! ## The renaming: reading it off a pair -/

/-- The renaming of a block's windows, read off the output without looking at their operands: the ids
    the window of each rewritten statement defines.  A guess: `bodyOk` checks it. -/
def inferBody (structs : List (String × List Ty)) (D : List (Nat × Ty)) :
    List (Nat × Nat) → List HStmt → List HStmt → List (Nat × Nat)
  | _, [], _ => []
  | bnd, s :: rest, body' =>
    match classify structs D s with
    | .error _ => inferBody structs D (updBounds D bnd s) rest (body'.drop 1)
    | .ok k₀ =>
      match RK.fold bnd k₀ with
      | .inPlace => inferBody structs D (updBounds D bnd s) rest (body'.drop 1)
      | k =>
        let ids := (body'.take k.winLen).filterMap fun w => (w.dsts.head?).map (·.1)
        k.renPairs ids ++ inferBody structs D (updBounds D bnd s) rest (body'.drop k.winLen)

/-- Fast untrusted `inferBody` using `df` and `NatMap` block bounds. -/
private def inferBodyF (structs : List (String × List Ty)) (df : Nat → Option Ty) :
    Steps.NatMap (Option Nat) → List HStmt → List HStmt → List (Nat × Nat)
  | _, [], _ => []
  | bndM, s :: rest, body' =>
    match classifyF structs df s with
    | .error _ => inferBodyF structs df (updBoundsM df bndM s) rest (body'.drop 1)
    | .ok k₀ =>
      match RK.foldF (bndFind bndM) k₀ with
      | .inPlace => inferBodyF structs df (updBoundsM df bndM s) rest (body'.drop 1)
      | k =>
        let ids := (body'.take k.winLen).filterMap fun w => (w.dsts.head?).map (·.1)
        k.renPairs ids ++ inferBodyF structs df (updBoundsM df bndM s) rest (body'.drop k.winLen)

/-- The renaming of a pair, read off the output.  A guess. -/
def infer (structs : List (String × List Ty)) (f f' : HFunc) : List (Nat × Nat) :=
  let DM := Steps.NatMap.ofList f.decls
  (f.blocks.zip f'.blocks).flatMap fun (b, b') => inferBodyF structs DM.find? .empty b.body b'.body

/-- Why `checkFunc` rejects the pair, if it does. -/
def whyFunc (M : HModule) (f f' : HFunc) : Option String := whyWith M f f' (infer M.structs f f')

/-- `f'` is `f` legalized (core tier), in the module `M` of the input. -/
def checkFunc (M : HModule) (f f' : HFunc) : Bool := (whyFunc M f f').isNone

/-! ## Sections and objects -/

/-- The types an instruction names besides the types of its operands and results, other than a
    `gep`'s: an allocation's, an access's, an `agg.make`'s and its zero fields'. -/
def _root_.Fe.Sonatina.H.HInst.namedTys : HInst → List Ty
  | .base (.alloca ty) | .base (.mload _ ty) | .base (.mstore _ _ ty) | .base (.cast _ _ ty) => [ty]
  | .aggMake ty args => ty :: args.filterMap fun a => match a with | .zero t => some t | _ => none
  | .truncNuw _ ty => [ty]
  | _ => []

/-- The types a function declares or names. -/
def fnTypes (f : HFunc) : List Ty :=
  f.decls.map (·.2) ++ f.blocks.flatMap fun b => b.body.flatMap fun s => s.inst.namedTys

/-- Every `gep` of the function walks touched struct types. -/
def gepsIn (T' T : List (String × List Ty)) (f : HFunc) : Bool :=
  f.blocks.all fun b => b.body.all fun s => match s.inst with
    | .gep ty _ idxs => gepIn T' T ty idxs
    | _ => true

/-- Why `S'` is not `S` legalized by the relation of `EvmLeg` alone, the first hop of `secWhy`: the entry, symbols, globals and fixed memory limit are the
    same, the bytes of each global are the same under the output's struct table, the entry has no
    parameters, every function of `S'` is the legalization of the function of its name in `S`
    (`checkFunc`), and the struct types that function names are the input's with their fields
    widened (the pass leaves a struct type that no value reaches as it was); the function and the
    reason of the first that is not. -/
def legSecWhy (S S' : HSection) : Option (String × String) :=
  if S'.entry ≠ S.entry then some ("section", "entry")
  else if S'.symbols ≠ S.symbols then some ("section", "symbols")
  else if S'.module.globals ≠ S.module.globals then some ("section", "globals")
  else if !(S.module.globals.all fun g =>
      (S.symbols.lookup g.name).isNone ||
      (encodeGlobal S'.module.structs g.ty g.init).map (·.data.toList) ==
        (encodeGlobal S.module.structs g.ty g.init).map (·.data.toList)) then
    some ("section", "a global's bytes depend on a widened struct field")
  else if S'.module.fixedLimit ≠ S.module.fixedLimit then some ("section", "fixed memory limit")
  else if !((S.module.funcN S.entry).any fun f => f.params.isEmpty) then
    some ("section", "the entry takes parameters")
  else
    S'.module.funcs.findSome? fun f' =>
      match S.module.funcN f'.name with
      | none => some (f'.name, "a function the input does not have")
      | some f =>
        if !((fnTypes f).all (tyIn S'.module.structs S.module.structs sizeFuel) &&
            gepsIn S'.module.structs S.module.structs f) then
          some (f'.name, "a struct type the pass left as it was")
        else (whyFunc S.module f f').map fun r => (f'.name, r)

/-- `S'` is `S` legalized, by the relation of `EvmLeg` alone (the first hop of `secWhy`). -/
def legSecCheck (S S' : HSection) : Bool := (legSecWhy S S').isNone

end Fe.Sonatina.Stage3.Place.EvmLeg
