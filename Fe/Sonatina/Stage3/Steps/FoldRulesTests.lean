import Fe.Sonatina.Stage3.Steps.FoldRules
import Fe.Sonatina.Cfg.AdceHTests

/-!
# Tests of the fold rules R2 and R3 (`Stage3/Steps/FoldRules.lean`, `s3/constref`)

**R2** (`foldLoad` on the static references `inferRefs` reads, checked by `staticWfB`), on a module of constant globals read from text, and
against H's own `stepInst` on the statement, with the static variables bound to their references:

* folded: an array element (`const.ref`, `const.index`), a field (`const.proj`), an element of an array of arrays and of an array of
  structs (the path through nested aggregates), a leaf of `i1`, `i8` with a negative initialiser (wrapped: `-1` is `255`), `i256`
  with `-1` (all ones);
* not folded: an index at or past the array's length (`ub` in H: no immediate), the whole aggregate (not an integer), a load at another type than
  the reference's, a variable that is not static (defined twice, or by a phi), a reference of a function without the global;
* a table that is not well-formed (an entry for a variable defined twice, a wrong path) is refused by `staticWfB`.

**R3** (`identityBin`, `truncZextOf`): the recogniser by the declared width, and H's `binVal` on a **pointer**: at 256 bits `add x 0` keeps
the pointer and `mul x 0` is the integer 0, whereas `mul x 1` and `shl 0 x` give the integer of the pointer's word, which is not the pointer, so they are
not folded at `i256` (and are at `i128`, where a value is an integer).  The pointer facts are decided by H's own function, and every helper
fails on a text that does not parse.
-/

namespace Fe.Sonatina.Stage3.Place.FoldRules.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.AdceH.Tests

def types : List String :=
  ["type @p = {i64, i256};",
   "global private const [i64; 3] $a = [10, 20, 30];",
   "global private const [[i256; 2]; 2] $m = [[1, 2], [3, 4]];",
   "global private const @p $s = {7, 8};",
   "global private const [i8; 2] $sg = [-1, 127];",
   "global private const [i1; 2] $b = [1, 0];",
   "global private const [i256; 1] $n = [-1];",
   "global private const [@p; 2] $ps = [{1, 2}, {3, 4}];"]

/-- The module a text reads as; `none` for a text that does not parse or has no function, so that every helper below is `false` or `none`
    on it, never an accepted default. -/
def modOf? (fn : String) : Option HModule :=
  match H.Parse.parseModule (hdr types ++ fn) with
  | .ok m => if m.funcs.isEmpty then none else some m
  | .error _ => none

#guard (modOf? "func nonsense").isNone
#guard (modOf? "").isNone

def prog (body : String) : String := "
func private %main() {
    block0:
@BODY@
        evm_stop;
}
".replace "@BODY@" body

/-- The table `inferRefs` reads. -/
def tableOf (m : HModule) : List SEntry := inferRefs m.structs (m.funcs.headD default)

/-- `staticWfB` accepts the table `inferRefs` reads (false for a text that does not parse). -/
def wf (body : String) : Bool :=
  match modOf? (prog body) with
  | some m => staticWfB (m.funcs.headD default) m.structs (tableOf m)
  | none => false

/-- The immediate `foldLoad` reads for `v = const.load x` at the type `ty` (`none` for a text that does not parse, `some none` for no fold). -/
def fold (body : String) (x : Nat) (ty : Ty) : Option (Option Operand) :=
  (modOf? (prog body)).map fun m => foldLoad m.structs m.globals (tableOf m) x ty

def ctxOf (m : HModule) : H.Ctx := ⟨(fun _ => none), m.structs, m.globals⟩

/-- A state to run in (no instruction tested reads the world). -/
def st0 : H.State := H.State.init (Fe.EVM.World.init default default)

/-- H's own result of `const.load x` at `ty`, the static variables bound to their references. -/
def run (body : String) (x : Nat) (ty : Ty) : Option H.IRes :=
  (modOf? (prog body)).map fun m =>
    let env : HEnv := (tableOf m).foldl (fun env q => env.insert q.x (.cref q.r.ty q.r.g q.r.path)) {}
    H.stepInst (ctxOf m) default env st0 (.constLoad ty (.var x))

/-- The fold agrees with H: the immediate evaluates to the value H gives. -/
def agrees (body : String) (x : Nat) (ty : Ty) : Bool :=
  match fold body x ty, run body x ty with
  | some (some o), some (.ok [w] _) => H.evalOp {} o == some w
  | _, _ => false

/-- H gives `ub`. -/
def isUb (body : String) (x : Nat) (ty : Ty) : Bool :=
  match run body x ty with
  | some .ub => true
  | _ => false

/-- The text parses and `staticWfB` refuses the table. -/
def refuses (body : String) (tbl : HFunc → List SEntry) : Bool :=
  match modOf? (prog body) with
  | some m => let f := m.funcs.headD default; !staticWfB f m.structs (tbl f)
  | none => false

def arr (idx : String) : String := "
        v1.constref<[i64; 3]> = const.ref $a;
        v2.constref<i64> = const.index v1 @I@.i256;
        v3.i64 = const.load v2;".replace "@I@" idx

-- an element of an array
#guard wf (arr "1") && fold (arr "1") 2 (.int 64) == some (some (.imm 64 20)) && agrees (arr "1") 2 (.int 64)
#guard fold (arr "0") 2 (.int 64) == some (some (.imm 64 10)) && agrees (arr "0") 2 (.int 64)
#guard fold (arr "2") 2 (.int 64) == some (some (.imm 64 30)) && agrees (arr "2") 2 (.int 64)
-- an index at the length, or past it: `ub` in H, no immediate
#guard fold (arr "3") 2 (.int 64) == some none && isUb (arr "3") 2 (.int 64)
#guard fold (arr "100") 2 (.int 64) == some none && isUb (arr "100") 2 (.int 64)
-- a load at another type than the reference's
#guard fold (arr "1") 2 (.int 32) == some none && fold (arr "1") 2 (.int 256) == some none
-- the reference itself is no integer
#guard fold (arr "1") 1 (.array (.int 64) 3) == some none

def nested : String := "
        v1.constref<[[i256; 2]; 2]> = const.ref $m;
        v2.constref<[i256; 2]> = const.index v1 1.i256;
        v3.constref<i256> = const.index v2 0.i256;
        v4.i256 = const.load v3;
        v5.[i256; 2] = const.load v2;"

-- an element of an array of arrays: the path through two arrays; the whole inner array is no integer
#guard wf nested && fold nested 3 (.int 256) == some (some (.imm 256 3)) && agrees nested 3 (.int 256)
#guard fold nested 2 (.array (.int 256) 2) == some none

def structs : String := "
        v1.constref<@p> = const.ref $s;
        v2.constref<i256> = const.proj v1 1.i256;
        v3.i256 = const.load v2;
        v4.constref<[@p; 2]> = const.ref $ps;
        v5.constref<@p> = const.index v4 1.i256;
        v6.constref<i64> = const.proj v5 0.i256;
        v7.i64 = const.load v6;"

-- a field, and a field of an element of an array of structs
#guard wf structs && fold structs 2 (.int 256) == some (some (.imm 256 8)) && agrees structs 2 (.int 256)
#guard fold structs 6 (.int 64) == some (some (.imm 64 3)) && agrees structs 6 (.int 64)

def leaves : String := "
        v1.constref<[i8; 2]> = const.ref $sg;
        v2.constref<i8> = const.index v1 0.i256;
        v3.i8 = const.load v2;
        v4.constref<[i1; 2]> = const.ref $b;
        v5.constref<i1> = const.index v4 0.i256;
        v6.i1 = const.load v5;
        v7.constref<[i256; 1]> = const.ref $n;
        v8.constref<i256> = const.index v7 0.i256;
        v9.i256 = const.load v8;"

-- `i1`, a negative `i8` initialiser (its two's complement), and `-1` at 256 bits
#guard wf leaves && fold leaves 2 (.int 8) == some (some (.imm 8 255)) && agrees leaves 2 (.int 8)
#guard fold leaves 5 (.int 1) == some (some (.imm 1 1)) && agrees leaves 5 (.int 1)
#guard fold leaves 8 (.int 256) == some (some (.imm 256 (2 ^ 256 - 1))) && agrees leaves 8 (.int 256)

-- a variable defined twice is no static reference: nothing is folded through it, and a table that lists it is refused
def twice : String := arr "1" ++ "
        v2.constref<i64> = const.index v1 2.i256;"

#guard fold twice 2 (.int 64) == some none && wf twice
#guard refuses twice fun f => [⟨2, ⟨.int 64, "a", [1]⟩, (f.blocks.headD default).body[1]!⟩]
-- a wrong path in a table is refused
#guard refuses (arr "1") fun f =>
  [⟨1, ⟨.array (.int 64) 3, "a", []⟩, (f.blocks.headD default).body[0]!⟩,
   ⟨2, ⟨.int 64, "a", [2]⟩, (f.blocks.headD default).body[1]!⟩]
-- the honest table is accepted, and a variable that a phi also defines is no static one
def phiDef : String := "
        v1.constref<[i64; 3]> = const.ref $a;
        jump block1;
    block1:
        v1.constref<[i64; 3]> = phi (v1 block0);
        v2.constref<i64> = const.index v1 1.i256;
        v3.i64 = const.load v2;"

#guard (match modOf? (prog phiDef) with | some m => (tableOf m).isEmpty | none => false)
#guard fold phiDef 2 (.int 64) == some none

/-! ## R3 -/

def tys (xs : List (Nat × Ty)) : Nat → Option Ty := fun x => xs.lookup x

def t128 := tys [(1, .int 128)]
def t256 := tys [(1, .int 256)]

-- `mul x 1`, `add x 0`, `shl 0 x`: at 128 bits, in both operand orders
#guard identityBin t128 .mul (.var 1) (.imm 128 1) == some (.var 1)
#guard identityBin t128 .mul (.imm 128 1) (.var 1) == some (.var 1)
#guard identityBin t128 .add (.var 1) (.imm 128 0) == some (.var 1)
#guard identityBin t128 .add (.imm 128 0) (.var 1) == some (.var 1)
#guard identityBin t128 .shl (.imm 128 0) (.var 1) == some (.var 1)
#guard identityBin t128 .mul (.var 1) (.imm 128 0) == some (.imm 128 0)
-- at 256 bits only `add x 0` and `mul x 0`
#guard identityBin t256 .add (.var 1) (.imm 256 0) == some (.var 1)
#guard identityBin t256 .add (.imm 256 0) (.var 1) == some (.var 1)
#guard identityBin t256 .mul (.var 1) (.imm 256 0) == some (.imm 256 0)
#guard identityBin t256 .mul (.var 1) (.imm 256 1) == none
#guard identityBin t256 .mul (.imm 256 1) (.var 1) == none
#guard identityBin t256 .shl (.imm 256 0) (.var 1) == none
-- the immediate's width must be the declared one, and the variable declared
#guard identityBin t128 .mul (.var 1) (.imm 64 1) == none
#guard identityBin t128 .mul (.var 2) (.imm 128 1) == none
#guard identityBin t128 .add (.var 1) (.imm 128 1) == none
#guard identityBin t128 .sub (.var 1) (.imm 128 0) == some (.var 1)
#guard identityBin t128 .sub (.imm 128 0) (.var 1) == none
-- `or`, `xor` with `0` and `and` with all ones, at every width; a mask that is not all ones
#guard identityBin t256 .or (.var 1) (.imm 256 0) == some (.var 1)
#guard identityBin t256 .xor (.imm 256 0) (.var 1) == some (.var 1)
#guard identityBin t256 .and (.var 1) (.imm 256 (2 ^ 256 - 1)) == some (.var 1)
#guard identityBin t128 .and (.imm 128 (2 ^ 128 - 1)) (.var 1) == some (.var 1)
#guard identityBin t128 .and (.var 1) (.imm 128 (2 ^ 128 - 2)) == none
#guard identityBin t128 .and (.var 1) (.imm 128 (2 ^ 64 - 1)) == none
-- `shr 0 x`, `sar 0 x`, `evm_udiv x 1` below 256 bits only
#guard identityBin t128 .shr (.imm 128 0) (.var 1) == some (.var 1)
#guard identityBin t128 .sar (.imm 128 0) (.var 1) == some (.var 1)
#guard identityBin t128 .evmUdiv (.var 1) (.imm 128 1) == some (.var 1)
#guard identityBin t256 .shr (.imm 256 0) (.var 1) == none
#guard identityBin t256 .sar (.imm 256 0) (.var 1) == none
#guard identityBin t256 .evmUdiv (.var 1) (.imm 256 1) == none

/-- A pointer value and its word: the result of `binVal` is never the pointer but for `add x 0`. -/
def ptr : H.Val := .ptr 0 5

-- H's own function on a pointer: `add` keeps it, `mul x 0` is the integer 0, `mul x 1` and `shl 0 x` are an integer, not the pointer
#guard H.binVal st0 .add ptr (.int 256 0) == some ptr && H.binVal st0 .add (.int 256 0) ptr == some ptr
#guard H.binVal st0 .mul ptr (.int 256 0) == some (.int 256 0) && H.binVal st0 .mul (.int 256 0) ptr == some (.int 256 0)
#guard H.binVal st0 .mul ptr (.int 256 1) != some ptr && (H.binVal st0 .mul ptr (.int 256 1)).isSome
#guard H.binVal st0 .mul (.int 256 1) ptr != some ptr && (H.binVal st0 .mul (.int 256 1) ptr).isSome
#guard H.binVal st0 .shl (.int 256 0) ptr != some ptr && (H.binVal st0 .shl (.int 256 0) ptr).isSome
-- a narrow value against a 256-bit immediate: the input is stuck, where the output would run
#guard H.binVal st0 .mul (.int 128 5) (.int 256 1) == none && H.binVal st0 .add (.int 128 5) (.int 256 0) == none
-- at 128 bits the values are integers
#guard H.binVal st0 .mul (.int 128 5) (.int 128 1) == some (.int 128 5)
#guard H.binVal st0 .shl (.int 128 0) (.int 128 5) == some (.int 128 5)
-- the pointer kept by `sub x 0`, `or`, `xor` with `0`, `and` with all ones; not by `shr 0 x`, `sar 0 x`, `evm_udiv x 1`
#guard H.binVal st0 .sub ptr (.int 256 0) == some ptr && H.binVal st0 .or (.int 256 0) ptr == some ptr
#guard H.binVal st0 .xor ptr (.int 256 0) == some ptr && H.binVal st0 .and (.int 256 (2 ^ 256 - 1)) ptr == some ptr
#guard H.binVal st0 .shr (.int 256 0) ptr != some ptr && H.binVal st0 .evmUdiv ptr (.int 256 1) != some ptr
#guard H.binVal st0 .sar (.int 128 0) (.int 128 (2 ^ 128 - 3)) == some (.int 128 (2 ^ 128 - 3))

-- `trunc (zext y)`
def zd : Nat → Option (Nat × Nat) := fun u => if u = 7 then some (1, 128) else none
def t64 := tys [(1, .int 64), (7, .int 128)]

#guard truncZextOf t64 zd (.var 7) 64 == some (.var 1)
-- not the narrower of two widths, not an `i256` source, not a variable defined by a `zext`, not an immediate
#guard truncZextOf t64 zd (.var 7) 32 == none
#guard truncZextOf (tys [(1, .int 256)]) (fun u => if u = 7 then some (1, 256) else none) (.var 7) 256 == none
#guard truncZextOf t64 zd (.var 8) 64 == none
#guard truncZextOf t64 zd (.imm 128 5) 64 == none
-- `zext` of an integer and of a pointer: H's value, and the extension `zextVal` says (only the integer's is state-free)
#guard H.castVal st0 .zext (.int 64 9) (.int 128) == zextVal 128 (.int 64 9)
#guard zextVal 128 ptr == none

-- `trunc (sext y)`
#guard truncSextOf t64 zd (.var 7) 64 == some (.var 1)
#guard truncSextOf t64 zd (.var 7) 32 == none
#guard truncSextOf (tys [(1, .int 256)]) (fun u => if u = 7 then some (1, 256) else none) (.var 7) 256 == none
-- the sign extension of a negative `i64` and its truncation back
#guard (H.castVal st0 .sext (.int 64 (2 ^ 64 - 3)) (.int 128)) == sextVal 128 (.int 64 (2 ^ 64 - 3))
#guard (sextVal 128 (.int 64 (2 ^ 64 - 3))).bind (fun v => H.castVal st0 .trunc v (.int 64)) == some (.int 64 (2 ^ 64 - 3))

end Fe.Sonatina.Stage3.Place.FoldRules.Tests
