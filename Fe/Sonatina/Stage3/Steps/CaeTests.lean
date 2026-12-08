import Fe.Sonatina.Stage3.Steps.Cae
import Fe.Sonatina.H.Parse

/-!
# Tests of the check of `checked_arith_elim` (`Stage3/Steps/Cae.lean`, `s4/passes`)

`Cae.checkFunc [] [] f f'` on hand-written pairs in the IR text syntax, in the shapes of DESIGN-DATA §3.2's examples: `f` is the
function before the step, `f'` after it.  Each accepted pair is accepted by `checkFunc` and by `whyFunc`; each refused one is refused
by both, for the reason `whyFunc` names.  A text that does not parse, or has no function, is a failed test.

Accepted: immediates (`uaddo 32 0`, class 1); a chain through `zext`, an eliminated `umulo` and an eliminated `uaddo` (class 2, the
second reads the first's twin); `zext` to `i128` and an `i128` `uaddo`; `and` with a mask and `shr` by an immediate; a phi of two
immediates (class 3, the integer claims); the `zext` rule in the claims (class 4a: the false edge of `gt v1 (zext v17 i256)`, a phi
of two `zext`s); a `usubo` on the false edge of `gt` (class 6, the guard), and two dominator levels below it (class 7); `usubo 256`
of a `clz` and of a `ctz` (class 5); `evm_udivo` by a non-zero immediate
(the removal of an overflowing division); an unused value (no twin); a value read by a phi of a loop header (`i64`).

Each operation of `ovfSafe` (`uaddo`, `usubo`, `umulo`, `saddo`, `evm_udivo`, `evm_sdivo`) at `i64` or `i128`: accepted on bounded
operands, refused on operands that may overflow.

T-CAE-3b: `uaddo` of a `trunc` to `i32` of a value below `2 ^ 24`, accepted, and of one below `2 ^ 33`, refused; `saddo` at `i128` of
a `sext` of an `i32` and an immediate that leaves room for it, accepted, and of a `sext` of an `i64` (wider than that room),
refused; of the sum of two `sext`s and one of them, accepted; of the sum of an `i64` `sext` to itself, refused (the sum may wrap).

Refused, one per side condition: a flag nothing bounds (two `i256` parameters); a `usubo` on the true edge of `gt` (the guard the
wrong way); an `i8` sum that may wrap; `evm_udivo` by a parameter; a twin of another operation; a twin of other operands; a twin
that reuses an id of the input (not fresh); a block gone (no twin can be put in); a flag made `1.i1`; a value with users and no twin;
another change in the output; an input that is not in strict SSA form; and, on hand-made inputs, a twin of other operands or another
operation or not before the checked statement (`twinsB`), a claim that is not inductive (`hintOkT`).
-/

namespace Fe.Sonatina.Stage3.Place.Cae.Tests

open Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

/-- The first function of a module text; a parse error, or a module with no function, is an error. -/
def read (fn : String) : Except String HFunc :=
  match H.Parse.parseModule (hdr ++ fn) with
  | .ok m => match m.funcs.head? with
    | some f => .ok f
    | none => .error "no function"
  | .error e => .error e

def run (f f' : String) : Except String (Bool × Option String) := do
  let f ← read f
  let f' ← read f'
  return (checkFunc [] [] f f', whyFunc [] [] f f')

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def accepts (f f' : String) : Bool :=
  match run f f' with
  | .ok (true, none) => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def rejects (r : String) (f f' : String) : Bool :=
  match run f f' with
  | .ok (false, some w) => has w r || dbgTrace s!"expected {repr r}, got {repr w}" fun _ => false
  | other => dbgTrace s!"expected {repr r}, got {repr other}" fun _ => false

/-! ## Class 1: immediates (WETH9 `abi_payload_size`) -/

def imm : String := "
func private %f(v0.i256) -> i256 {
    block0:
        (v7.i256, v8.i1) = uaddo 32.i256 0.i256;
        br v8 block5 block2;

    block5:
        evm_invalid;

    block2:
        return v7;
}"

def immOut (twin flag : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v13.i256 = @T@;
        br @F@ block5 block2;

    block5:
        evm_invalid;

    block2:
        return v13;
}".replace "@T@" twin |>.replace "@F@" flag

#guard accepts imm (immOut "add 32.i256 0.i256" "0.i1")
-- the twin of another operation, of other operands; the flag made `1.i1`
#guard rejects "checked statements" imm (immOut "sub 32.i256 0.i256" "0.i1")
#guard rejects "checked statements" imm (immOut "add 32.i256 1.i256" "0.i1")
#guard rejects "checked statements" imm (immOut "add 32.i256 0.i256" "1.i1")

-- a twin that reuses the input's parameter `v0`: not fresh (the plan puts no twin, the output has a statement more)
#guard rejects "checked statements" imm "
func private %f(v0.i256) -> i256 {
    block0:
        v0.i256 = add 32.i256 0.i256;
        br 0.i1 block5 block2;

    block5:
        evm_invalid;

    block2:
        return v0;
}"

-- the value has a user and the output no twin
#guard rejects "checked statements" imm "
func private %f(v0.i256) -> i256 {
    block0:
        br 0.i1 block5 block2;

    block5:
        evm_invalid;

    block2:
        return v7;
}"

-- a block of the output gone: the twins cannot be put in
#guard rejects "not fresh statements" imm "
func private %f(v0.i256) -> i256 {
    block0:
        v13.i256 = add 32.i256 0.i256;
        jump block2;

    block2:
        return v13;
}"

-- another change in the output
#guard rejects "checked statements" imm "
func private %f(v0.i256) -> i256 {
    block0:
        v13.i256 = add 32.i256 0.i256;
        br 0.i1 block5 block2;

    block5:
        evm_stop;

    block2:
        return v13;
}"

/-! ## Class 2: definitions (`lane_pattern_writes`): `zext`, an eliminated `umulo` read by an eliminated `uaddo` -/

def chain : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v3.i8 = trunc v0 i8;
        v4.i256 = zext v3 i256;
        (v6.i256, v7.i1) = umulo v4 100.i256;
        br v7 block9 block1;

    block1:
        v16.i8 = trunc v1 i8;
        v17.i256 = zext v16 i256;
        (v20.i256, v21.i1) = uaddo v6 v17;
        br v21 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v20;
}"

def chainOut : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v3.i8 = trunc v0 i8;
        v4.i256 = zext v3 i256;
        v29.i256 = mul v4 100.i256;
        br 0.i1 block9 block1;

    block1:
        v16.i8 = trunc v1 i8;
        v17.i256 = zext v16 i256;
        v31.i256 = add v29 v17;
        br 0.i1 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v31;
}"

#guard accepts chain chainOut

-- at `i8` the same sum of two bytes may wrap
#guard rejects "not decided false" "
func private %f(v0.i256, v1.i256) -> i8 {
    block0:
        v3.i8 = trunc v0 i8;
        v16.i8 = trunc v1 i8;
        (v20.i8, v21.i1) = uaddo v3 v16;
        br v21 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v20;
}" "
func private %f(v0.i256, v1.i256) -> i8 {
    block0:
        v3.i8 = trunc v0 i8;
        v16.i8 = trunc v1 i8;
        v31.i8 = add v3 v16;
        br 0.i1 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v31;
}"

/-! ## Narrow widths: `zext` to `i128`, a mask and a shift -/

#guard accepts "
func private %f(v0.i64, v1.i256) -> i128 {
    block0:
        v4.i128 = zext v0 i128;
        (v6.i128, v7.i1) = uaddo v4 v4;
        br v7 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v6;
}" "
func private %f(v0.i64, v1.i256) -> i128 {
    block0:
        v4.i128 = zext v0 i128;
        v8.i128 = add v4 v4;
        br 0.i1 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v8;
}"

#guard accepts "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = and v0 65535.i256;
        v3.i256 = shr 128.i256 v1;
        (v6.i256, v7.i1) = umulo v2 v3;
        br v7 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v6;
}" "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = and v0 65535.i256;
        v3.i256 = shr 128.i256 v1;
        v8.i256 = mul v2 v3;
        br 0.i1 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v8;
}"

/-! ## Class 3: the integer claims (`abi_array_view`: a phi of immediates) -/

#guard accepts "
func private %f(v0.i1) -> i256 {
    block0:
        br v0 block12 block13;

    block12:
        jump block13;

    block13:
        v7.i256 = phi (32.i256 block0) (0.i256 block12);
        (v8.i256, v9.i1) = uaddo 32.i256 v7;
        br v9 block14 block2;

    block14:
        evm_invalid;

    block2:
        return v8;
}" "
func private %f(v0.i1) -> i256 {
    block0:
        br v0 block12 block13;

    block12:
        jump block13;

    block13:
        v7.i256 = phi (32.i256 block0) (0.i256 block12);
        v12.i256 = add 32.i256 v7;
        br 0.i1 block14 block2;

    block14:
        evm_invalid;

    block2:
        return v12;
}"

-- two parameters nothing bounds
def free : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        (v2.i256, v3.i1) = uaddo v0 v1;
        br v3 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v2;
}"

#guard rejects "not decided false" free "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v4.i256 = add v0 v1;
        br 0.i1 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v4;
}"

/-! ## Class 6: the guard (Blake2F `lane_at`) -/

def guarded (edge : String) : String := "
func private %f(v1.i256, v9.i256) -> i256 {
    block0:
        v13.i1 = gt v1 v9;
        br v13 @E@;

    block12:
        evm_invalid;

    block15:
        (v16.i256, v17.i1) = usubo v9 v1;
        br v17 block16 block17;

    block16:
        evm_invalid;

    block17:
        return v16;
}".replace "@E@" edge

def guardedOut (edge : String) : String := "
func private %f(v1.i256, v9.i256) -> i256 {
    block0:
        v13.i1 = gt v1 v9;
        br v13 @E@;

    block12:
        evm_invalid;

    block15:
        v30.i256 = sub v9 v1;
        br 0.i1 block16 block17;

    block16:
        evm_invalid;

    block17:
        return v30;
}".replace "@E@" edge

#guard accepts (guarded "block12 block15") (guardedOut "block12 block15")
-- the true edge of `gt v1 v9`: `v9 < v1`, the difference wraps
#guard rejects "not decided false" (guarded "block15 block12") (guardedOut "block15 block12")

/-! ## `evm_udivo` (Modexp `window_width`'s `evm_udivo v0 2`) -/

def udivo (d : String) : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        (v8.i256, v9.i1) = evm_udivo v0 @D@;
        br v9 block10 block2;

    block10:
        evm_invalid;

    block2:
        return v8;
}".replace "@D@" d

def udivoOut (d : String) : String := "
func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v55.i256 = evm_udiv v0 @D@;
        br 0.i1 block10 block2;

    block10:
        evm_invalid;

    block2:
        return v55;
}".replace "@D@" d

#guard accepts (udivo "2.i256") (udivoOut "2.i256")
#guard rejects "not decided false" (udivo "v1") (udivoOut "v1")

/-! ## An unused value, a value read by a phi, an input not in SSA form -/

#guard accepts "
func private %f(v0.i256) -> i256 {
    block0:
        (v1.i256, v2.i1) = usubo v0 0.i256;
        br v2 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v0;
}" "
func private %f(v0.i256) -> i256 {
    block0:
        br 0.i1 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v0;
}"

-- `Bn254Mul`'s counter: a value read by a phi of the loop header, `i64`, decremented under `is_zero`'s false edge
#guard accepts "
func private %f(v0.i64) -> i64 {
    block0:
        jump block67;

    block67:
        v141.i64 = phi (v0 block0) (v144 block68);
        v175.i1 = is_zero v141;
        br v175 block104 block68;

    block68:
        (v144.i64, v145.i1) = usubo v141 0.i64;
        br v145 block82 block67;

    block82:
        evm_invalid;

    block104:
        return v141;
}" "
func private %f(v0.i64) -> i64 {
    block0:
        jump block67;

    block67:
        v141.i64 = phi (v0 block0) (v179 block68);
        v175.i1 = is_zero v141;
        br v175 block104 block68;

    block68:
        v179.i64 = sub v141 0.i64;
        br 0.i1 block82 block67;

    block82:
        evm_invalid;

    block104:
        return v141;
}"

-- `v2` defined twice
#guard rejects "strict SSA" "
func private %f(v0.i256) -> i256 {
    block0:
        v2.i256 = add v0 1.i256;
        (v2.i256, v3.i1) = uaddo 32.i256 0.i256;
        br v3 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v2;
}" "
func private %f(v0.i256) -> i256 {
    block0:
        v2.i256 = add v0 1.i256;
        v4.i256 = add 32.i256 0.i256;
        br 0.i1 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v4;
}"

/-! ## Each operation of `ovfSafe` at a narrow width (`i64`, `i128`): one accepted, one refused

`v0` is an `i32`, `v1` of the width under test, `v2` an `i64`. -/

def narrow (ty defs op a b : String) : String := "
func private %f(v0.i32, v1.@T@, v2.i64) -> @T@ {
    block0:
        @D@
        (v6.@T@, v7.i1) = @O@ @A@ @B@;
        br v7 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v6;
}".replace "@T@" ty |>.replace "@D@" defs |>.replace "@O@" op |>.replace "@A@" a |>.replace "@B@" b

def narrowOut (ty defs op a b : String) : String := "
func private %f(v0.i32, v1.@T@, v2.i64) -> @T@ {
    block0:
        @D@
        v8.@T@ = @O@ @A@ @B@;
        br 0.i1 block9 block2;

    block9:
        evm_invalid;

    block2:
        return v8;
}".replace "@T@" ty |>.replace "@D@" defs |>.replace "@O@" op |>.replace "@A@" a |>.replace "@B@" b

def narrowOk (ty defs op plain a b : String) : Bool := accepts (narrow ty defs op a b) (narrowOut ty defs plain a b)

def narrowNo (ty defs op plain a b : String) : Bool :=
  rejects "not decided false" (narrow ty defs op a b) (narrowOut ty defs plain a b)

-- `uaddo`: two `i32`s extended to `i64` do not wrap; two `i64` parameters may
#guard narrowOk "i64" "v3.i64 = zext v0 i64;" "uaddo" "add" "v3" "v3"
#guard narrowNo "i64" "v3.i64 = zext v0 i64;" "uaddo" "add" "v1" "v2"
-- `usubo`: a byte from 1000; 1000 from a byte
#guard narrowOk "i64" "v3.i64 = and v1 255.i64;" "usubo" "sub" "1000.i64" "v3"
#guard narrowNo "i64" "v3.i64 = and v1 255.i64;" "usubo" "sub" "v3" "1000.i64"
-- `umulo`: an `i64` by an `i32`, at `i128`; an `i128` parameter by 2
#guard narrowOk "i128" "v3.i128 = zext v2 i128;\n        v4.i128 = zext v0 i128;" "umulo" "mul" "v3" "v4"
#guard narrowNo "i128" "v3.i128 = zext v2 i128;" "umulo" "mul" "v1" "2.i128"
-- `saddo`: two non-negative `i32`s at `i64`; an `i64` parameter plus 1
#guard narrowOk "i64" "v3.i64 = zext v0 i64;" "saddo" "add" "v3" "v3"
#guard narrowNo "i64" "v3.i64 = zext v0 i64;" "saddo" "add" "v1" "1.i64"
-- `evm_udivo`: by 3; by a parameter
#guard narrowOk "i128" "v3.i128 = zext v0 i128;" "evm_udivo" "evm_udiv" "v1" "3.i128"
#guard narrowNo "i128" "v3.i128 = zext v0 i128;" "evm_udivo" "evm_udiv" "v1" "v1"
-- `evm_sdivo`: by 2; by `-1` (the signed minimum divided by `-1` sets the flag)
#guard narrowOk "i64" "v3.i64 = zext v0 i64;" "evm_sdivo" "evm_sdiv" "v1" "2.i64"
#guard narrowNo "i64" "v3.i64 = zext v0 i64;" "evm_sdivo" "evm_sdiv" "v1" "-1.i64"

/-! ## T-CAE-3b: `trunc` in the definitions, the signed bound of `saddo`

`trunc` keeps its operand's interval where it ends below the target width (`lane_holds_before_halts`: `trunc v96 i32` of a value
below `2 ^ 24`); `saddo` of `sext`s and of their sum (`storage_packing`) is decided on the signed readings of its operands. -/

-- `trunc` to `i32` of a value below `2 ^ 24`: one more stays below `2 ^ 32`; of a value below `2 ^ 33`, the target width bounds it
#guard narrowOk "i32" "v3.i64 = and v2 16777215.i64;\n        v4.i32 = trunc v3 i32;" "uaddo" "add" "v4" "1.i32"
#guard narrowNo "i32" "v3.i64 = and v2 8589934591.i64;\n        v4.i32 = trunc v3 i32;" "uaddo" "add" "v4" "1.i32"

-- `sext` to `i128` of an `i32` is a signed `i32`: `2 ^ 127 - 2 ^ 31` more is a signed `i128`; of an `i64` it may not be
#guard narrowOk "i128" "v3.i128 = sext v0 i128;" "saddo" "add" "v3" "170141183460469231731687303713736622080.i128"
#guard narrowNo "i128" "v3.i128 = sext v2 i128;" "saddo" "add" "v3" "170141183460469231731687303713736622080.i128"

-- the sum of the `sext`s of an `i32` and an `i64`, and one of them again; the sum of an `i64` `sext` to `i64` with itself may wrap
#guard narrowOk "i128" "v3.i128 = sext v0 i128;\n        v4.i128 = sext v2 i128;\n        v5.i128 = add v3 v4;" "saddo" "add"
  "v5" "v3"
#guard narrowNo "i64" "v3.i64 = sext v2 i64;\n        v4.i64 = add v3 v3;" "saddo" "add" "v4" "0.i64"

/-! ## The side conditions on the plan, refused directly

The plan puts each twin before its checked statement with the checked statement's operands, and the claims are derived inductive, so
`checkFunc` never sees these refused; the checks are tested on hand-made inputs. -/

def withTwin (twin : String) : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v13.i256 = @T@;
        (v7.i256, v8.i1) = uaddo 32.i256 0.i256;
        br v8 block5 block2;

    block5:
        evm_invalid;

    block2:
        return v7;
}".replace "@T@" twin

-- the twin of the checked statement (`twinsB`): its plain operation of the same operands, directly before it
#guard (read (withTwin "add 32.i256 0.i256")).toOption.map (twinsB · [(7, .var 13)]) == some true
#guard (read (withTwin "add 32.i256 1.i256")).toOption.map (twinsB · [(7, .var 13)]) == some false
#guard (read (withTwin "sub 32.i256 0.i256")).toOption.map (twinsB · [(7, .var 13)]) == some false
#guard (read (withTwin "add 32.i256 0.i256")).toOption.map (twinsB · [(8, .var 13)]) == some false

-- the claims are inductive (`hintOkT`): no predecessor gives the parameter `v0` the claim `[0, 0]` at `block2`
#guard (read free).toOption.map (Cfg.RangeH.hintOkT .int · [(2, [(0, ⟨0, 0⟩)])]) == some false
#guard (read free).toOption.map (Cfg.RangeH.hintOkT .int · []) == some true

/-! ## The `zext` rule in the claims (class 4a)

`abi_decode_field_names/C`: the false edge of `gt v1 (zext v17 i256)` bounds the word of the parameter `v1` below `2 ^ 64` (the claims
about the words with the rule, `wordZT`); a phi of two `zext`s is below the larger bound (the integer claims with the rule, `zextT`). -/

def guardZext (edge : String) : String := "
func private %f(v1.i256, v17.i64) -> i256 {
    block0:
        v18.i256 = zext v17 i256;
        v19.i1 = gt v1 v18;
        br v19 @E@;

    block20:
        evm_invalid;

    block23:
        (v32.i256, v33.i1) = uaddo v1 32.i256;
        br v33 block20 block26;

    block26:
        return v32;
}".replace "@E@" edge

def guardZextOut (edge : String) : String := "
func private %f(v1.i256, v17.i64) -> i256 {
    block0:
        v18.i256 = zext v17 i256;
        v19.i1 = gt v1 v18;
        br v19 @E@;

    block20:
        evm_invalid;

    block23:
        v38.i256 = add v1 32.i256;
        br 0.i1 block20 block26;

    block26:
        return v38;
}".replace "@E@" edge

#guard accepts (guardZext "block20 block23") (guardZextOut "block20 block23")
-- the true edge: `v1` above a word below `2 ^ 64`, nothing bounds it
#guard rejects "not decided false" (guardZext "block23 block20") (guardZextOut "block23 block20")

def phiZext (other : String) : String := "
func private %f(v0.i64, v1.i32, v7.i256, v9.i1) -> i256 {
    block0:
        v2.i256 = zext v0 i256;
        br v9 block1 block2;

    block1:
        v3.i256 = zext v1 i256;
        jump block2;

    block2:
        v4.i256 = phi (v2 block0) (@O@ block1);
        (v5.i256, v6.i1) = umulo v4 v4;
        br v6 block7 block8;

    block7:
        evm_invalid;

    block8:
        return v5;
}".replace "@O@" other

def phiZextOut (other : String) : String := "
func private %f(v0.i64, v1.i32, v7.i256, v9.i1) -> i256 {
    block0:
        v2.i256 = zext v0 i256;
        br v9 block1 block2;

    block1:
        v3.i256 = zext v1 i256;
        jump block2;

    block2:
        v4.i256 = phi (v2 block0) (@O@ block1);
        v10.i256 = mul v4 v4;
        br 0.i1 block7 block8;

    block7:
        evm_invalid;

    block8:
        return v10;
}".replace "@O@" other

#guard accepts (phiZext "v3") (phiZextOut "v3")
-- a parameter of 256 bits on the other edge
#guard rejects "not decided false" (phiZext "v7") (phiZextOut "v7")

/-! ## T-CAE-3: a guard two dominator levels up (class 7) and `clz`/`ctz` (class 5)

`abi_dynamic_payload/BytesViewBounds %get_word`: the `usubo v5 v1` is in `block17`, which `block15`, entered on the false edge of
`gt v1 v5`, dominates (`block17` has two predecessors, so it has no guard of its own).  `Bn254Mul %mul__g2cdf`: `usubo 256 (clz x)`. -/

def guardDomIn (edge : String) : String := "
func private %f(v1.i256, v5.i256, v9.i1) -> i256 {
    block0:
        v13.i1 = gt v1 v5;
        br v13 @E@;

    block12:
        evm_invalid;

    block15:
        br v9 block16 block17;

    block16:
        jump block17;

    block17:
        (v23.i256, v24.i1) = usubo v5 v1;
        br v24 block12 block18;

    block18:
        return v23;
}".replace "@E@" edge

def guardDomOut (edge : String) : String := "
func private %f(v1.i256, v5.i256, v9.i1) -> i256 {
    block0:
        v13.i1 = gt v1 v5;
        br v13 @E@;

    block12:
        evm_invalid;

    block15:
        br v9 block16 block17;

    block16:
        jump block17;

    block17:
        v48.i256 = sub v5 v1;
        br 0.i1 block12 block18;

    block18:
        return v48;
}".replace "@E@" edge

#guard accepts (guardDomIn "block12 block15") (guardDomOut "block12 block15")
-- the true edge into `block15`: `v5 < v1`
#guard rejects "not decided false" (guardDomIn "block15 block12") (guardDomOut "block15 block12")

def clzIn (op w : String) : String := "
func private %f(v0.@W@) -> @W@ {
    block0:
        v133.@W@ = @O@ v0;
        (v135.@W@, v136.i1) = usubo 256.@W@ v133;
        br v136 block82 block98;

    block82:
        evm_invalid;

    block98:
        return v135;
}".replace "@O@" op |>.replace "@W@" w

def clzOut (op w : String) : String := "
func private %f(v0.@W@) -> @W@ {
    block0:
        v133.@W@ = @O@ v0;
        v178.@W@ = sub 256.@W@ v133;
        br 0.i1 block82 block98;

    block82:
        evm_invalid;

    block98:
        return v178;
}".replace "@O@" op |>.replace "@W@" w

#guard accepts (clzIn "clz" "i256") (clzOut "clz" "i256")
#guard accepts (clzIn "ctz" "i256") (clzOut "ctz" "i256")
-- a `not` is any word
#guard rejects "not decided false" (clzIn "not" "i256") (clzOut "not" "i256")

end Fe.Sonatina.Stage3.Place.Cae.Tests
