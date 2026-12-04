import Fe.Sonatina.Stage3.Steps.KbAliasTests

/-!
# Tests of the interval rules of `known_bits_simplify`'s check (`Cfg/RangeStep.lean`, `s3/kb3`)

`KbAlias.checkFunc` on pairs whose redundant masks need the rules of `resultIv` beyond the binary operations of `binIv`:

* an EVM operation's result is a word, and the false edge of `gt x 255` bounds it (the shape of `FeNarrowAbi`'s decoding);
* `evm_mload_bytes a 16` is below `2 ^ 128`;
* `evm_byte` is below `2 ^ 8`, of two claimed operands and of a parameter, which has no claim;
* `sym_size` and `evm_code_size` are words, but nothing bounds them below `2 ^ 64`;
* a binary operation of two claimed values that may wrap is a word, which a comparison then bounds.

Each rule is tested with the tightest mask (accepted) and one bit less (refused, the mask is not redundant).
-/

namespace Fe.Sonatina.Stage3.Place.KbAlias.RangeTests

open Fe.Sonatina.Stage3.Place.KbAlias.Tests (accepts rejects)

/-! ## A word from the calldata, bounded on the false edge of a comparison -/

def narrowAbi : String := "
func private %main() -> i256 {
    block0:
        v44.i256 = evm_calldata_load 4.i256;
        v46.i1 = gt v44 255.i256;
        br v46 block22 block21;
    block21:
        v123.i256 = and v44 255.i256;
        v124.i256 = add v123 1.i256;
        return v124;
    block22:
        return 0.i256;
}
"

def narrowAbiPost : String := "
func private %main() -> i256 {
    block0:
        v44.i256 = evm_calldata_load 4.i256;
        v46.i1 = gt v44 255.i256;
        br v46 block22 block21;
    block21:
        v124.i256 = add v44 1.i256;
        return v124;
    block22:
        return 0.i256;
}
"

#guard accepts [] narrowAbi narrowAbiPost
#guard rejects "redundant mask" [] (narrowAbi.replace "and v44 255" "and v44 127") narrowAbiPost
-- on the true edge nothing bounds the word
#guard rejects "redundant mask" []
  ((narrowAbi.replace "br v46 block22 block21" "br v46 block21 block22"))
  (narrowAbiPost.replace "br v46 block22 block21" "br v46 block21 block22")

/-! ## `evm_mload_bytes` -/

def mloadBytes : String := "
func private %main(v515.i256) -> i256 {
    block0:
        v516.i256 = evm_mload_bytes v515 16.i256;
        v909.i256 = and v516 340282366920938463463374607431768211455.i256;
        v910.i256 = add v909 1.i256;
        return v910;
}
"

def mloadBytesPost : String := "
func private %main(v515.i256) -> i256 {
    block0:
        v516.i256 = evm_mload_bytes v515 16.i256;
        v910.i256 = add v516 1.i256;
        return v910;
}
"

#guard accepts [] mloadBytes mloadBytesPost
-- the mask of 120 bits
#guard rejects "redundant mask" []
  (mloadBytes.replace "340282366920938463463374607431768211455" "1329227995784915872903807060280344575") mloadBytesPost

/-! ## `evm_byte` -/

def evmByte : String := "
func private %main() -> i256 {
    block0:
        v1.i256 = evm_calldata_load 0.i256;
        v2.i256 = evm_calldata_load 32.i256;
        v3.i256 = evm_byte v1 v2;
        v4.i256 = and v3 255.i256;
        v5.i256 = add v4 1.i256;
        return v5;
}
"

def evmBytePost : String := "
func private %main() -> i256 {
    block0:
        v1.i256 = evm_calldata_load 0.i256;
        v2.i256 = evm_calldata_load 32.i256;
        v3.i256 = evm_byte v1 v2;
        v5.i256 = add v3 1.i256;
        return v5;
}
"

#guard accepts [] evmByte evmBytePost
#guard rejects "redundant mask" [] (evmByte.replace "and v3 255" "and v3 127") evmBytePost

/-- `evm_byte` of a parameter, which may be a pointer: H never keeps a pointer's origin for it, so the result is below `2 ^ 8`
    although the operand has no claim. -/
def evmByteParam : String := "
func private %main(v91.i256) -> i256 {
    block0:
        v48.i256 = evm_byte 0.i256 v91;
        v92.i256 = and v48 255.i256;
        v93.i256 = add v92 1.i256;
        return v93;
}
"

def evmByteParamPost : String := "
func private %main(v91.i256) -> i256 {
    block0:
        v48.i256 = evm_byte 0.i256 v91;
        v93.i256 = add v48 1.i256;
        return v93;
}
"

#guard accepts [] evmByteParam evmByteParamPost
#guard rejects "redundant mask" [] (evmByteParam.replace "and v48 255" "and v48 127") evmByteParamPost
-- neither operand has a claim
#guard accepts [] (evmByteParam.replace "evm_byte 0.i256 v91" "evm_byte v91 v91")
  (evmByteParamPost.replace "evm_byte 0.i256 v91" "evm_byte v91 v91")

/-! ## `sym_size` and `evm_code_size`: words, unbounded -/

/-- The size of the running section and of the code: each is a word, so the false edge of a comparison with an immediate
    bounds it. -/
def symSize : String := "
func private %main() -> i256 {
    block0:
        v9.i256 = sym_size .;
        v10.i256 = evm_code_size;
        v11.i1 = gt v9 65535.i256;
        br v11 block2 block1;
    block1:
        v12.i1 = gt v10 255.i256;
        br v12 block2 block3;
    block3:
        v13.i256 = and v9 65535.i256;
        v14.i256 = and v10 255.i256;
        v15.i256 = add v13 v14;
        return v15;
    block2:
        return 0.i256;
}
"

def symSizePost : String := "
func private %main() -> i256 {
    block0:
        v9.i256 = sym_size .;
        v10.i256 = evm_code_size;
        v11.i1 = gt v9 65535.i256;
        br v11 block2 block1;
    block1:
        v12.i1 = gt v10 255.i256;
        br v12 block2 block3;
    block3:
        v15.i256 = add v9 v10;
        return v15;
    block2:
        return 0.i256;
}
"

#guard accepts [] symSize symSizePost
#guard rejects "redundant mask" [] (symSize.replace "and v9 65535" "and v9 32767") symSizePost
#guard rejects "redundant mask" [] (symSize.replace "and v10 255" "and v10 127") symSizePost

/-- The code size less the section's size, where the code is at least the section: a word, but nothing bounds it below
    `2 ^ 64` without a bound on the size of the code. -/
def codeTail : String := "
func private %main() -> i256 {
    block0:
        v10.i256 = evm_code_size;
        v9.i256 = sym_size .;
        v11.i1 = lt v10 v9;
        br v11 block1 block2;
    block1:
        return 0.i256;
    block2:
        v26.i256 = sub v10 v9;
        v27.i256 = and v26 18446744073709551615.i256;
        v28.i256 = add v27 1.i256;
        return v28;
}
"

def codeTailPost : String := "
func private %main() -> i256 {
    block0:
        v10.i256 = evm_code_size;
        v9.i256 = sym_size .;
        v11.i1 = lt v10 v9;
        br v11 block1 block2;
    block1:
        return 0.i256;
    block2:
        v26.i256 = sub v10 v9;
        v28.i256 = add v26 1.i256;
        return v28;
}
"

#guard rejects "redundant mask" [] codeTail codeTailPost

/-! ## A binary operation of claimed values that may wrap -/

/-- A product of two words may wrap: no interval from `binIv`, but it is a word, which the false edge of `gt` bounds. -/
def product : String := "
func private %main() -> i256 {
    block0:
        v1.i256 = evm_calldata_load 0.i256;
        v2.i256 = evm_calldata_load 32.i256;
        v3.i256 = mul v1 v2;
        v4.i1 = gt v3 255.i256;
        br v4 block2 block1;
    block1:
        v5.i256 = and v3 255.i256;
        v6.i256 = add v5 1.i256;
        return v6;
    block2:
        return 0.i256;
}
"

def productPost : String := "
func private %main() -> i256 {
    block0:
        v1.i256 = evm_calldata_load 0.i256;
        v2.i256 = evm_calldata_load 32.i256;
        v3.i256 = mul v1 v2;
        v4.i1 = gt v3 255.i256;
        br v4 block2 block1;
    block1:
        v6.i256 = add v3 1.i256;
        return v6;
    block2:
        return 0.i256;
}
"

#guard accepts [] product productPost
#guard rejects "redundant mask" [] (product.replace "and v3 255" "and v3 127") productPost

/-- A product of parameters, which may be pointers: no claim, so the comparison bounds nothing. -/
def productParams : String := "
func private %main(v1.i256, v2.i256) -> i256 {
    block0:
        v3.i256 = mul v1 v2;
        v4.i1 = gt v3 255.i256;
        br v4 block2 block1;
    block1:
        v5.i256 = and v3 255.i256;
        v6.i256 = add v5 1.i256;
        return v6;
    block2:
        return 0.i256;
}
"

def productParamsPost : String := "
func private %main(v1.i256, v2.i256) -> i256 {
    block0:
        v3.i256 = mul v1 v2;
        v4.i1 = gt v3 255.i256;
        br v4 block2 block1;
    block1:
        v6.i256 = add v3 1.i256;
        return v6;
    block2:
        return 0.i256;
}
"

#guard rejects "redundant mask" [] productParams productParamsPost

end Fe.Sonatina.Stage3.Place.KbAlias.RangeTests
