import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Steps.HopDecide
import Fe.Sonatina.Stage3.Steps.ModOpt

/-!
# Tests of the checker of `jump_thread` and `loop_rotate` (`Cfg/HopCheck.lean`)

`Cfg.Hop.checkFunc` (with `HopDecide.hopKb`, the knowledge of tips T4 and T5, and `immKb`, immediates only) and `whyFunc`, which must
agree with it, on real function steps of corpus v22 (`top265v`), the examples of `s4/passes/DESIGN-CFG.md` §1:

- `jump_thread`: a branch decided by copies that fold (`lone`, class B1), by an immediate condition and a phi entry that is an
  immediate (`viewer`, B2), by an `enumtag` immediate of a `br_table` (`store`, B3), by `gt 0 x` (`probe`, B4), a change in
  code no run reaches (`bank`, A), a slot threaded through two blocks with new phis (`chain`, C1 and C3), a branch on the
  name the predecessor's own branch is on (`lowprod`, B5, the edge pin);
- `loop_rotate`: a reused preheader and a plain latch (`mix1`), a created preheader with phis and a split latch (`mix2`), an
  aggregate copied (`mandel`), a created preheader with no phi and two loops (`words`);
- tip T5: a branch decided by the variant of an `enum.make` of the block (`modexp`, B6) and by the branch of the edges into the
  block (`weth`, B7).

Then one refused mutant per condition the check tests, each refused for the reason it should be, one per kind of fact the
knowledge `hopKb` gives, and the entries `jump_thread` and `loop_rotate` of `ModOpt.table`.
-/

namespace Fe.Sonatina.Cfg.Hop.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.Hop Fe.Sonatina.Stage3.Place

def fail {α : Type} (msg : String) : IO α := throw (IO.userError msg)

/-- A function step: the function's name, the module's declarations, its text before and after the step. -/
structure Pair where
  name : String
  header : String
  before : String
  after : String

def readFn (header text name : String) : IO HFunc :=
  match H.Parse.parseModule (header ++ text) with
  | .ok m => match m.funcs.find? (·.name == name) with
    | some f => pure f
    | none => fail s!"no function {name}"
  | .error e => fail e

def fns (p : Pair) : IO (HFunc × HFunc) := return (← readFn p.header p.before p.name, ← readFn p.header p.after p.name)

/-- Accepted by `kb`, and `whyFunc` agrees. -/
def acceptsFn (what : String) (kb : KB) (f f' : HFunc) : IO Unit := do
  unless checkFunc kb f f' do fail s!"{what}: refused: {(whyFunc kb f f').getD "no reason"}"
  if let some w := whyFunc kb f f' then fail s!"{what}: accepted, but `whyFunc` gives {w}"

/-- Refused by `kb`, for a reason that contains `r`. -/
def refusesFn (what r : String) (kb : KB) (f f' : HFunc) : IO Unit := do
  if checkFunc kb f f' then fail s!"{what}: accepted"
  match whyFunc kb f f' with
  | some w => unless (w.splitOn r).length > 1 do fail s!"{what}: refused for `{w}`, not `{r}`"
  | none => fail s!"{what}: refused, but `whyFunc` gives nothing"

def accepts (what : String) (kb : KB) (p : Pair) : IO Unit := do
  let (f, f') ← fns p
  acceptsFn what kb f f'

def refuses (what r : String) (kb : KB) (p : Pair) : IO Unit := do
  let (f, f') ← fns p
  refusesFn what r kb f f'

/-- The pair with a text replaced in the output (`after`) or the input (`before`). -/
def Pair.editAfter (p : Pair) (a b : String) : Pair := { p with after := p.after.replace a b }
def Pair.editBefore (p : Pair) (a b : String) : Pair := { p with before := p.before.replace a b }

/-! ## Real steps -/

/-- storage_packing_value_types/Lone `%contract_recv_abi_Lone_8`, `jump_thread` application 2 (corpus v22 `top265v`). -/
def lone : Pair :=
  ⟨"contract_recv_abi_Lone_8", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {};
type @layout_3 = {@layout_2};
type @layout_4 = {i256, i256, i256};
type @layout_5 = {i256, i256};
type @layout_6 = {i256, i256};
type @layout_7 = {i256};
type @layout_8 = {i32};
type @layout_9 = enum {
    #variant_0,
    #variant_1(i256),
};

"#,
    r#"func private %contract_recv_abi_Lone_8() {
    block0:
        v1.i256 = evm_call_value;
        v51.i1 = is_zero v1;
        br v51 block100 block2;

    block2:
        evm_revert 0.i256 0.i256;

    block100:
        v67.i1 = gt 64.i256 18446744073709551615.i256;
        br v67 block101 block102;

    block101:
        evm_revert_word 1313373041.i32 65.i256;

    block102:
        evm_revert 0.i256 0.i256;
}
"#,
    r#"func private %contract_recv_abi_Lone_8() {
    block0:
        v1.i256 = evm_call_value;
        v51.i1 = is_zero v1;
        v72.i1 = gt 64.i256 18446744073709551615.i256;
        br v51 block102 block2;

    block2:
        evm_revert 0.i256 0.i256;

    block102:
        evm_revert 0.i256 0.i256;
}
"#⟩

/-- abi_array_view/Viewer `%abi_payload_size__geb2e`, `jump_thread` application 1 (corpus v22 `top265v`). -/
def viewer : Pair :=
  ⟨"abi_payload_size__geb2e", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {i256};
type @layout_3 = {@layout_1, i256, i256};
type @layout_4 = {i256, i256, i256};
type @layout_5 = {i256, i256};
type @layout_6 = {i256, i256};
type @layout_7 = {i8, @layout_0, i256};
type @layout_8 = {};
type @layout_9 = {@layout_8};
type @layout_10 = {@layout_3};
type @layout_11 = enum {
    #variant_0,
    #variant_1(i8),
};
type @layout_12 = enum {
    #variant_0,
    #variant_1(@layout_3),
};

"#,
    r#"func private %abi_payload_size__geb2e(v0.@layout_1) -> i256 {
    block0:
        br 0.i1 block13 block12;

    block12:
        jump block13;

    block13:
        v7.i256 = phi (32.i256 block0) (0.i256 block12);
        v12.i256 = add 32.i256 v7;
        br 0.i1 block14 block2;

    block14:
        evm_revert_word 1313373041.i32 17.i256;

    block2:
        return v12;
}
"#,
    r#"func private %abi_payload_size__geb2e(v0.@layout_1) -> i256 {
    block0:
        v13.i256 = add 32.i256 32.i256;
        br 0.i1 block14 block12;

    block12:
        v14.i256 = add 32.i256 0.i256;
        jump block2;

    block14:
        evm_revert_word 1313373041.i32 17.i256;

    block2:
        return v14;
}
"#⟩

/-- known_product_destructure_storage/Store `%tested`, `jump_thread` application 1 (corpus v22 `top265v`). -/
def store : Pair :=
  ⟨"tested", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {};
type @layout_3 = {@layout_2};
type @layout_4 = {i256, i256};
type @layout_5 = {i256, i256, i256};
type @layout_6 = {i256, i256};
type @layout_7 = {i256, i256};
type @layout_8 = {i256, objref<i256>};
type @layout_10 = {i256, i256};
type @layout_9 = enum {
    #variant_0,
    #variant_1(i256),
};

global private const @layout_6 $const_region_0 = {3, 4};

"#,
    r#"func private %tested(v0.i256, v1.i256) -> i256 {
    block0:
        v8.i256 = evm_sload v1;
        v9.i8 = trunc v8 i8;
        br_table v9 block9 (0.i8 block5) (1.i8 block8);

    block2:
        v17.i256 = phi (0.i256 block5) (v28 block11);
        return v17;

    block4:
        v22.i256 = add v1 1.i256;
        v23.i256 = evm_sload v22;
        (v24.i256, v25.i1) = uaddo v23 v0;
        br v25 block10 block11;

    block5:
        v16.enumtag(@layout_9) = phi (0.enumtag(@layout_9) block0) (1.enumtag(@layout_9) block8);
        br_table v16 (0.enumtag(@layout_9) block2) (1.enumtag(@layout_9) block4);

    block8:
        jump block5;

    block9:
        evm_revert_word 1313373041.i32 33.i256;

    block10:
        evm_revert_word 1313373041.i32 17.i256;

    block11:
        evm_sstore v22 v24;
        v28.i256 = evm_sload v22;
        jump block2;
}
"#,
    r#"func private %tested(v0.i256, v1.i256) -> i256 {
    block0:
        v8.i256 = evm_sload v1;
        v9.i8 = trunc v8 i8;
        br_table v9 block9 (0.i8 block2) (1.i8 block8);

    block2:
        v17.i256 = phi (v28 block11) (0.i256 block0);
        return v17;

    block4:
        v22.i256 = add v1 1.i256;
        v23.i256 = evm_sload v22;
        (v24.i256, v25.i1) = uaddo v23 v0;
        br v25 block10 block11;

    block8:
        jump block4;

    block9:
        evm_revert_word 1313373041.i32 33.i256;

    block10:
        evm_revert_word 1313373041.i32 17.i256;

    block11:
        evm_sstore v22 v24;
        v28.i256 = evm_sload v22;
        jump block2;
}
"#⟩

/-- snapshot_view_call_effects/Probe `%decode_from_bounded`, `jump_thread` application 1 (corpus v22 `top265v`). -/
def probe : Pair :=
  ⟨"decode_from_bounded", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {i256, i256};
type @layout_3 = {i256, i256, i256};
type @layout_4 = {i256, i256};
type @layout_5 = {@layout_0};
type @layout_6 = {};
type @layout_7 = {@layout_6};
type @layout_8 = enum {
    #variant_0,
    #variant_1(i256),
};

"#,
    r#"func private %decode_from_bounded(noalias nocapture readonly v0.objref<@layout_4>, v1.i256, v2.i256) {
    block0:
        v9.i1 = gt v1 v2;
        br v9 block7 block10;

    block7:
        evm_revert 0.i256 0.i256;

    block9:
        return;

    block10:
        v10.i256 = sub v2 v1;
        v11.i1 = gt 0.i256 v10;
        br v11 block7 block9;
}
"#,
    r#"func private %decode_from_bounded(noalias nocapture readonly v0.objref<@layout_4>, v1.i256, v2.i256) {
    block0:
        v9.i1 = gt v1 v2;
        v13.i256 = sub v2 v1;
        v14.i1 = gt 0.i256 v13;
        br v9 block7 block9;

    block7:
        evm_revert 0.i256 0.i256;

    block9:
        return;
}
"#⟩

/-- Case44Bank/Case44Bank `%downcast_truncate`, `jump_thread` application 1 (corpus v22 `top265v`). -/
def bank : Pair :=
  ⟨"downcast_truncate", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {i256};
type @layout_3 = {@layout_0, i256};
type @layout_4 = {};
type @layout_5 = {@layout_4};
type @layout_6 = {i256, i256};
type @layout_7 = {i256, i256, i256};
type @layout_8 = {i256, i256};

"#,
    r#"func private %downcast_truncate(v0.i256) -> i64 {
    block0:
        br 0.i1 block10 block3;

    block10:
        v13.i256 = and v0 18446744073709551615.i256;
        v14.i256 = and v13 0.i256;
        v23.i1 = is_zero v14;
        br v23 block13 block11;

    block11:
        v18.i256 = xor -1.i256 18446744073709551615.i256;
        v19.i256 = or v13 v18;
        jump block13;

    block13:
        v20.i256 = phi (v19 block11) (v13 block10);
        v21.i64 = trunc v20 i64;
        jump block4;

    block3:
        v10.i256 = and v0 18446744073709551615.i256;
        v22.i64 = trunc v10 i64;
        jump block4;

    block4:
        v12.i64 = phi (v21 block13) (v22 block3);
        return v12;
}
"#,
    r#"func private %downcast_truncate(v0.i256) -> i64 {
    block0:
        v24.i256 = and v0 18446744073709551615.i256;
        v25.i256 = and v24 0.i256;
        v26.i1 = is_zero v25;
        br 0.i1 block13 block3;

    block13:
        v21.i64 = trunc v24 i64;
        jump block4;

    block3:
        v10.i256 = and v0 18446744073709551615.i256;
        v22.i64 = trunc v10 i64;
        jump block4;

    block4:
        v12.i64 = phi (v21 block13) (v22 block3);
        return v12;
}
"#⟩

/-- associated_shape_forwarding/C `%contract_runtime_root_C`, `jump_thread` application 1 (corpus v22 `top265v`). -/
def chain : Pair :=
  ⟨"contract_runtime_root_C", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {};
type @layout_3 = {@layout_2};
type @layout_4 = {i256, i256};
type @layout_5 = {i256, i256, i256};
type @layout_6 = {i256, i256};
type @layout_7 = {i256, @layout_6};

"#,
    r#"func private %contract_runtime_root_C() {
    block0:
        v1.i256 = evm_calldata_size;
        v2.i1 = lt v1 4.i256;
        br v2 block3 block2;

    block2:
        v4.i256 = evm_calldata_load 0.i256;
        v6.i256 = shr 224.i256 v4;
        v7.i32 = trunc v6 i32;
        br_table v7 block3 (1.i32 block8) (2.i32 block5);

    block3:
        evm_revert 0.i256 0.i256;

    block8:
        v10.i256 = evm_call_value;
        v46.i1 = is_zero v10;
        br v46 block10 block9;

    block9:
        evm_revert 0.i256 0.i256;

    block10:
        v15.i256 = evm_calldata_size;
        v17.i1 = gt 0.i256 v15;
        br v17 block25 block24;

    block24:
        v49.i256 = sub v15 0.i256;
        br 0.i1 block26 block27;

    block25:
        v25.i64 = phi (0.i64 block10) (v23 block27);
        v26.i256 = zext v25 i256;
        v47.i1 = is_zero 0.i256;
        br v47 block52 block32;

    block26:
        evm_revert_word 1313373041.i32 17.i256;

    block27:
        v23.i64 = call %downcast_truncate v49;
        jump block25;

    block32:
        v29.i256 = sub v26 4.i256;
        v30.i1 = slt v29 0.i256;
        br v30 block41 block52;

    block41:
        evm_revert 0.i256 0.i256;

    block52:
        v33.i256 = add 0.i256 1.i256;
        v50.i256 = add 10.i256 3.i256;
        br 0.i1 block62 block63;

    block62:
        evm_revert_word 1313373041.i32 17.i256;

    block63:
        evm_sstore 0.i256 v50;
        evm_sstore v33 20.i256;
        evm_return 0.i256 0.i256;

    block5:
        call %contract_recv_abi_C_2;
        unreachable;
}
"#,
    r#"func private %contract_runtime_root_C() {
    block0:
        v1.i256 = evm_calldata_size;
        v2.i1 = lt v1 4.i256;
        br v2 block3 block2;

    block2:
        v4.i256 = evm_calldata_load 0.i256;
        v6.i256 = shr 224.i256 v4;
        v7.i32 = trunc v6 i32;
        br_table v7 block3 (1.i32 block8) (2.i32 block5);

    block3:
        evm_revert 0.i256 0.i256;

    block8:
        v10.i256 = evm_call_value;
        v46.i1 = is_zero v10;
        br v46 block10 block9;

    block9:
        evm_revert 0.i256 0.i256;

    block10:
        v15.i256 = evm_calldata_size;
        v17.i1 = gt 0.i256 v15;
        v51.i256 = zext 0.i64 i256;
        v52.i1 = is_zero 0.i256;
        br v17 block52 block24;

    block24:
        v49.i256 = sub v15 0.i256;
        br 0.i1 block26 block27;

    block26:
        evm_revert_word 1313373041.i32 17.i256;

    block27:
        v23.i64 = call %downcast_truncate v49;
        v53.i256 = zext v23 i256;
        v54.i1 = is_zero 0.i256;
        v55.i256 = add 0.i256 1.i256;
        v56.i256 = add 10.i256 3.i256;
        jump block63;

    block52:
        v33.i256 = add 0.i256 1.i256;
        v50.i256 = add 10.i256 3.i256;
        br 0.i1 block62 block63;

    block62:
        evm_revert_word 1313373041.i32 17.i256;

    block63:
        v58.i256 = phi (v50 block52) (v56 block27);
        v57.i256 = phi (v33 block52) (v55 block27);
        evm_sstore 0.i256 v58;
        evm_sstore v57 20.i256;
        evm_return 0.i256 0.i256;

    block5:
        call %contract_recv_abi_C_2;
        unreachable;
}
"#⟩

/-- evm_init_code_hash/Factory `%mix`, `loop_rotate` application 1 (corpus v22 `top265v`). -/
def mix1 : Pair :=
  ⟨"mix", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {i256};
type @layout_3 = {i256, i256, i256};
type @layout_4 = {i256, i256};
type @layout_5 = {i256, i256};
type @layout_6 = {};
type @layout_7 = {@layout_6};

global private const [i8; 182] $external_code_0 = [52, 21, 96, 8, 87, 95, 95, -3, 91, 96, 19, 96, -93, -128, -111, 95, 57, 95, -13, 54, 96, 4, -112, 16, 96, 33, 87, 95, 53, 96, -32, 28, 99, 17, 17, 17, 17, -127, 20, 96, 26, 87, 96, 33, 86, 91, 80, 52, 21, 96, 37, 87, 91, 95, 95, -3, 91, 54, 96, 4, -112, 3, 96, 64, -112, 18, 96, 33, 87, 96, 4, 53, 96, 36, 53, -128, 21, 96, -102, 87, 96, 31, -126, 2, 96, 31, -127, 4, -125, 20, 21, 96, -122, 87, 95, -112, -111, -110, 96, 84, 86, 91, -111, 91, -127, -125, 1, -110, -125, 16, 96, -122, 87, 96, 3, 28, -112, -111, 24, -112, 96, 1, 1, -126, -127, 16, 21, 96, 127, 87, 96, 31, -126, 2, 96, 31, -127, 4, -125, 20, 96, 82, 87, 96, -122, 86, 91, 80, -112, 80, 96, -100, 86, 91, 99, 78, 72, 123, 113, 96, -32, 27, 95, 82, 96, 17, 96, 4, 82, 96, 36, 95, -3, 91, 80, 91, 95, 82, 96, 32, 95, -13];

"#,
    r#"func private %mix(v0.i256, v1.i256) -> i256 {
    block0:
        jump block2;

    block2:
        v26.i256 = phi (v0 block0) (v19 block7);
        v4.i256 = phi (0.i256 block0) (v29 block7);
        v6.i1 = lt v4 v1;
        br v6 block3 block4;

    block3:
        (v9.i256, v10.i1) = umulo v26 31.i256;
        br v10 block5 block6;

    block4:
        return v26;

    block5:
        evm_revert_word 1313373041.i32 17.i256;

    block6:
        (v14.i256, v15.i1) = uaddo v9 v4;
        br v15 block5 block7;

    block7:
        v18.i256 = shr 3.i256 v26;
        v19.i256 = xor v14 v18;
        v29.i256 = add v4 1.i256;
        jump block2;
}
"#,
    r#"func private %mix(v0.i256, v1.i256) -> i256 {
    block0:
        v32.i1 = lt 0.i256 v1;
        br v32 block3 block4;

    block3:
        v31.i256 = phi (v0 block0) (v19 block7);
        v30.i256 = phi (0.i256 block0) (v29 block7);
        (v9.i256, v10.i1) = umulo v31 31.i256;
        br v10 block5 block6;

    block4:
        v34.i256 = phi (v0 block0) (v19 block7);
        return v34;

    block5:
        evm_revert_word 1313373041.i32 17.i256;

    block6:
        (v14.i256, v15.i1) = uaddo v9 v30;
        br v15 block5 block7;

    block7:
        v18.i256 = shr 3.i256 v31;
        v19.i256 = xor v14 v18;
        v29.i256 = add v30 1.i256;
        v33.i1 = lt v29 v1;
        br v33 block3 block4;
}
"#⟩

/-- evm_init_code_hash/Factory `%mix`, `loop_rotate` application 2 (corpus v22 `top265v`). -/
def mix2 : Pair :=
  ⟨"mix", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {i256};
type @layout_3 = {i256, i256, i256};
type @layout_4 = {i256, i256};
type @layout_5 = {i256, i256};
type @layout_6 = {};
type @layout_7 = {@layout_6};

global private const [i8; 182] $external_code_0 = [52, 21, 96, 8, 87, 95, 95, -3, 91, 96, 19, 96, -93, -128, -111, 95, 57, 95, -13, 54, 96, 4, -112, 16, 96, 33, 87, 95, 53, 96, -32, 28, 99, 17, 17, 17, 17, -127, 20, 96, 26, 87, 96, 33, 86, 91, 80, 52, 21, 96, 37, 87, 91, 95, 95, -3, 91, 54, 96, 4, -112, 3, 96, 64, -112, 18, 96, 33, 87, 96, 4, 53, 96, 36, 53, -128, 21, 96, -102, 87, 96, 31, -126, 2, 96, 31, -127, 4, -125, 20, 21, 96, -122, 87, 95, -112, -111, -110, 96, 84, 86, 91, -111, 91, -127, -125, 1, -110, -125, 16, 96, -122, 87, 96, 3, 28, -112, -111, 24, -112, 96, 1, 1, -126, -127, 16, 21, 96, 127, 87, 96, 31, -126, 2, 96, 31, -127, 4, -125, 20, 96, 82, 87, 96, -122, 86, 91, 80, -112, 80, 96, -100, 86, 91, 99, 78, 72, 123, 113, 96, -32, 27, 95, 82, 96, 17, 96, 4, 82, 96, 36, 95, -3, 91, 80, 91, 95, 82, 96, 32, 95, -13];

"#,
    r#"func private %mix(v0.i256, v1.i256) -> i256 {
    block0:
        v37.i1 = is_zero v1;
        br v37 block4 block3;

    block3:
        v31.i256 = phi (v0 block0) (v19 block7);
        v30.i256 = phi (0.i256 block0) (v29 block7);
        (v9.i256, v10.i1) = umulo v31 31.i256;
        br v10 block5 block6;

    block4:
        v34.i256 = phi (v0 block0) (v19 block7);
        return v34;

    block5:
        evm_revert_word 1313373041.i32 17.i256;

    block6:
        (v14.i256, v15.i1) = uaddo v9 v30;
        br v15 block5 block7;

    block7:
        v18.i256 = shr 3.i256 v31;
        v19.i256 = xor v14 v18;
        v29.i256 = add v30 1.i256;
        v33.i1 = lt v29 v1;
        br v33 block3 block4;
}
"#,
    r#"func private %mix(v0.i256, v1.i256) -> i256 {
    block0:
        v37.i1 = is_zero v1;
        br v37 block4 block10;

    block9:
        (v45.i256, v46.i1) = umulo v19 31.i256;
        br v46 block5 block6;

    block10:
        v39.i256 = phi (0.i256 block0);
        v38.i256 = phi (v0 block0);
        (v43.i256, v44.i1) = umulo v38 31.i256;
        br v44 block5 block6;

    block4:
        v34.i256 = phi (v0 block0) (v19 block7);
        return v34;

    block5:
        evm_revert_word 1313373041.i32 17.i256;

    block6:
        v42.i256 = phi (v38 block10) (v19 block9);
        v41.i256 = phi (v39 block10) (v29 block9);
        v40.i256 = phi (v43 block10) (v45 block9);
        (v14.i256, v15.i1) = uaddo v40 v41;
        br v15 block5 block7;

    block7:
        v18.i256 = shr 3.i256 v42;
        v19.i256 = xor v14 v18;
        v29.i256 = add v41 1.i256;
        v33.i1 = lt v29 v1;
        br v33 block9 block4;
}
"#⟩

/-- mandelbrot/Mandelbrot `%iterate`, `loop_rotate` application 1 (corpus v22 `top265v`). -/
def mandel : Pair :=
  ⟨"iterate", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256, i1};
type @layout_1 = {i256};
type @layout_2 = {@layout_0, @layout_0};
type @layout_3 = {i256};
type @layout_4 = {i256, i1, i256, i1, i256};
type @layout_5 = {i256, i1, i256, i1, i256, i256, i256};
type @layout_6 = {};
type @layout_7 = {@layout_6};
type @layout_8 = {i256, i256};
type @layout_9 = {i256, i256, i256};
type @layout_10 = {@layout_6, i256};
type @layout_11 = enum {
    #variant_0(i256),
    #variant_1,
};

global private const @layout_0 $const_region_0 = {0, 0};

"#,
    r#"func private %iterate(v0.@layout_2, v1.i256) -> @layout_11 {
    block0:
        v35.constref<@layout_0> = const.ref $const_region_0;
        v36.@layout_0 = const.load v35;
        v37.constref<@layout_0> = const.ref $const_region_0;
        v38.@layout_0 = const.load v37;
        jump block2;

    block2:
        v126.@layout_0 = phi (v36 block0) (v122 block38);
        v127.@layout_0 = phi (v38 block0) (v124 block38);
        v4.i256 = phi (0.i256 block0) (v130 block38);
        v128.@layout_2 = agg.make @layout_2 v126 v127;
        v6.i1 = lt v4 v1;
        br v6 block3 block4;

    block3:
        v8.i256 = call %mag_sq v128;
        v10.i1 = lt v8 73786976294838206464.i256;
        br v10 block24 block5;

    block4:
        v13.i256 = call %mag_sq v128;
        v14.i1 = lt v13 73786976294838206464.i256;
        br v14 block10 block8;

    block5:
        v17.@layout_11 = enum.make @layout_11 #variant_0 v4;
        return v17;

    block24:
        v70.@layout_0 = extract_value v0 0.i256;
        v71.i256 = extract_value v70 0.i256;
        v72.@layout_0 = extract_value v0 0.i256;
        v73.i1 = extract_value v72 1.i256;
        v74.@layout_0 = agg.make @layout_0 v71 v73;
        v75.@layout_0 = extract_value v0 1.i256;
        v76.i256 = extract_value v75 0.i256;
        v77.@layout_0 = extract_value v0 1.i256;
        v78.i1 = extract_value v77 1.i256;
        v79.@layout_0 = agg.make @layout_0 v76 v78;
        v80.i256 = extract_value v126 0.i256;
        v81.i256 = extract_value v126 0.i256;
        (v82.i256, v83.i1) = umulo v80 v81;
        br v83 block27 block28;

    block27:
        evm_revert_word 1313373041.i32 17.i256;

    block28:
        v84.i1 = extract_value v126 1.i256;
        v85.i1 = extract_value v126 1.i256;
        v86.i1 = eq v84 v85;
        v87.i1 = is_zero v86;
        v89.i256 = shr 64.i256 v82;
        v90.@layout_0 = agg.make @layout_0 v89 v87;
        v91.i256 = extract_value v127 0.i256;
        v92.i256 = extract_value v127 0.i256;
        (v93.i256, v94.i1) = umulo v91 v92;
        br v94 block32 block33;

    block32:
        evm_revert_word 1313373041.i32 17.i256;

    block33:
        v95.i1 = extract_value v127 1.i256;
        v96.i1 = extract_value v127 1.i256;
        v97.i1 = eq v95 v96;
        v98.i1 = is_zero v97;
        v99.i256 = shr 64.i256 v93;
        v101.i256 = extract_value v126 0.i256;
        v102.i256 = extract_value v127 0.i256;
        (v103.i256, v104.i1) = umulo v101 v102;
        br v104 block37 block38;

    block37:
        evm_revert_word 1313373041.i32 17.i256;

    block38:
        v105.i1 = extract_value v126 1.i256;
        v106.i1 = extract_value v127 1.i256;
        v107.i1 = eq v105 v106;
        v108.i1 = is_zero v107;
        v109.i256 = shr 64.i256 v103;
        v113.@layout_0 = agg.make @layout_0 v109 v108;
        v116.@layout_0 = agg.make @layout_0 v109 v108;
        v119.i1 = is_zero v98;
        v120.@layout_0 = agg.make @layout_0 v99 v119;
        v121.@layout_0 = call %add v90 v120;
        v122.@layout_0 = call %add v121 v74;
        v123.@layout_0 = call %add v113 v116;
        v124.@layout_0 = call %add v123 v79;
        v130.i256 = add v4 1.i256;
        jump block2;

    block8:
        v28.@layout_11 = enum.make @layout_11 #variant_0 v1;
        return v28;

    block10:
        v29.@layout_11 = enum.make @layout_11 #variant_1;
        return v29;
}
"#,
    r#"func private %iterate(v0.@layout_2, v1.i256) -> @layout_11 {
    block0:
        v35.constref<@layout_0> = const.ref $const_region_0;
        v36.@layout_0 = const.load v35;
        v37.constref<@layout_0> = const.ref $const_region_0;
        v38.@layout_0 = const.load v37;
        v135.@layout_2 = agg.make @layout_2 v36 v38;
        v137.i1 = lt 0.i256 v1;
        br v137 block3 block4;

    block3:
        v134.@layout_0 = phi (v36 block0) (v122 block38);
        v133.@layout_0 = phi (v38 block0) (v124 block38);
        v132.i256 = phi (0.i256 block0) (v130 block38);
        v131.@layout_2 = phi (v135 block0) (v136 block38);
        v8.i256 = call %mag_sq v131;
        v10.i1 = lt v8 73786976294838206464.i256;
        br v10 block24 block5;

    block4:
        v139.@layout_2 = phi (v135 block0) (v136 block38);
        v13.i256 = call %mag_sq v139;
        v14.i1 = lt v13 73786976294838206464.i256;
        br v14 block10 block8;

    block5:
        v17.@layout_11 = enum.make @layout_11 #variant_0 v132;
        return v17;

    block24:
        v70.@layout_0 = extract_value v0 0.i256;
        v71.i256 = extract_value v70 0.i256;
        v72.@layout_0 = extract_value v0 0.i256;
        v73.i1 = extract_value v72 1.i256;
        v74.@layout_0 = agg.make @layout_0 v71 v73;
        v75.@layout_0 = extract_value v0 1.i256;
        v76.i256 = extract_value v75 0.i256;
        v77.@layout_0 = extract_value v0 1.i256;
        v78.i1 = extract_value v77 1.i256;
        v79.@layout_0 = agg.make @layout_0 v76 v78;
        v80.i256 = extract_value v134 0.i256;
        v81.i256 = extract_value v134 0.i256;
        (v82.i256, v83.i1) = umulo v80 v81;
        br v83 block27 block28;

    block27:
        evm_revert_word 1313373041.i32 17.i256;

    block28:
        v84.i1 = extract_value v134 1.i256;
        v85.i1 = extract_value v134 1.i256;
        v86.i1 = eq v84 v85;
        v87.i1 = is_zero v86;
        v89.i256 = shr 64.i256 v82;
        v90.@layout_0 = agg.make @layout_0 v89 v87;
        v91.i256 = extract_value v133 0.i256;
        v92.i256 = extract_value v133 0.i256;
        (v93.i256, v94.i1) = umulo v91 v92;
        br v94 block32 block33;

    block32:
        evm_revert_word 1313373041.i32 17.i256;

    block33:
        v95.i1 = extract_value v133 1.i256;
        v96.i1 = extract_value v133 1.i256;
        v97.i1 = eq v95 v96;
        v98.i1 = is_zero v97;
        v99.i256 = shr 64.i256 v93;
        v101.i256 = extract_value v134 0.i256;
        v102.i256 = extract_value v133 0.i256;
        (v103.i256, v104.i1) = umulo v101 v102;
        br v104 block37 block38;

    block37:
        evm_revert_word 1313373041.i32 17.i256;

    block38:
        v105.i1 = extract_value v134 1.i256;
        v106.i1 = extract_value v133 1.i256;
        v107.i1 = eq v105 v106;
        v108.i1 = is_zero v107;
        v109.i256 = shr 64.i256 v103;
        v113.@layout_0 = agg.make @layout_0 v109 v108;
        v116.@layout_0 = agg.make @layout_0 v109 v108;
        v119.i1 = is_zero v98;
        v120.@layout_0 = agg.make @layout_0 v99 v119;
        v121.@layout_0 = call %add v90 v120;
        v122.@layout_0 = call %add v121 v74;
        v123.@layout_0 = call %add v113 v116;
        v124.@layout_0 = call %add v123 v79;
        v130.i256 = add v132 1.i256;
        v136.@layout_2 = agg.make @layout_2 v122 v124;
        v138.i1 = lt v130 v1;
        br v138 block3 block4;

    block8:
        v28.@layout_11 = enum.make @layout_11 #variant_0 v1;
        return v28;

    block10:
        v29.@layout_11 = enum.make @layout_11 #variant_1;
        return v29;
}
"#⟩

/-- acceptance/StoredWords `%__StoredWords_init`, `loop_rotate` application 1 (corpus v22 `top265v`). -/
def words : Pair :=
  ⟨"__StoredWords_init", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256};
type @layout_1 = {i256};
type @layout_2 = {};
type @layout_3 = {@layout_2};
type @layout_4 = {i256, i256};
type @layout_5 = {i256, i256, i256};

"#,
    r#"func private %__StoredWords_init(v0.i256) {
    block0:
        jump block2;

    block2:
        v70.i256 = phi (1.i256 block0) (v37 block53);
        v6.i256 = phi (2.i256 block0) (v75 block53);
        v74.i1 = lt v6 3.i256;
        br v74 block13 block6;

    block53:
        v75.i256 = sub v6 1.i256;
        jump block2;

    block6:
        v16.i256 = phi (0.i256 block2) (v78 block30);
        v77.i1 = lt v16 3.i256;
        br v77 block21 block9;

    block9:
        return;

    block13:
        v30.i1 = lt v6 3.i256;
        jump block27;

    block21:
        v50.i1 = lt v16 3.i256;
        jump block31;

    block27:
        v35.i256 = add v0 v6;
        evm_sstore v35 v70;
        (v37.i256, v38.i1) = uaddo v70 1.i256;
        br v38 block28 block53;

    block28:
        evm_revert_word 1313373041.i32 17.i256;

    block30:
        evm_sstore v53 v43;
        v78.i256 = add v16 1.i256;
        jump block6;

    block31:
        v53.i256 = add v0 v16;
        v42.i256 = evm_sload v53;
        (v43.i256, v44.i1) = umulo v42 10.i256;
        br v44 block28 block30;
}
"#,
    r#"func private %__StoredWords_init(v0.i256) {
    block0:
        v85.i1 = lt 2.i256 3.i256;
        br v85 block13 block80;

    block53:
        v75.i256 = sub v83 1.i256;
        v86.i1 = lt v75 3.i256;
        br v86 block13 block80;

    block80:
        v81.i1 = lt 0.i256 3.i256;
        br v81 block21 block9;

    block9:
        return;

    block13:
        v84.i256 = phi (1.i256 block0) (v37 block53);
        v83.i256 = phi (2.i256 block0) (v75 block53);
        v30.i1 = lt v83 3.i256;
        jump block27;

    block21:
        v80.i256 = phi (0.i256 block80) (v78 block30);
        v50.i1 = lt v80 3.i256;
        jump block31;

    block27:
        v35.i256 = add v0 v83;
        evm_sstore v35 v84;
        (v37.i256, v38.i1) = uaddo v84 1.i256;
        br v38 block28 block53;

    block28:
        evm_revert_word 1313373041.i32 17.i256;

    block30:
        evm_sstore v53 v43;
        v78.i256 = add v80 1.i256;
        v82.i1 = lt v78 3.i256;
        br v82 block21 block9;

    block31:
        v53.i256 = add v0 v80;
        v42.i256 = evm_sload v53;
        (v43.i256, v44.i1) = umulo v42 10.i256;
        br v44 block28 block30;
}
"#⟩

/-- Precompiles/Modexp `%try_new_zeroed`, `jump_thread` application 1 (corpus v22 `top265v`). -/
def modexp : Pair :=
  ⟨"try_new_zeroed", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i64, i64};
type @layout_1 = {i256, i256};
type @layout_2 = {@layout_1, i256, i256};
type @layout_3 = {i256, i256, i256};
type @layout_4 = {i64, i64, i64, i64};
type @layout_5 = {@layout_4, i64};
type @layout_7 = {};
type @layout_8 = {@layout_7, i256};
type @layout_9 = {i256, i256};
type @layout_10 = {i8, i64, @layout_3};
type @layout_11 = {@layout_1, i64, i64, i64};
type @layout_12 = {@layout_1, i64, i64};
type @layout_17 = {i256, i256, i1};
type @layout_6 = enum {
    #variant_0,
    #variant_1(@layout_1),
};
type @layout_13 = enum {
    #variant_0,
    #variant_1(i256),
};
type @layout_14 = enum {
    #variant_0,
    #variant_1(@layout_11),
};
type @layout_15 = enum {
    #variant_0,
    #variant_1(@layout_3),
};
type @layout_16 = enum {
    #variant_0,
    #variant_1(@layout_2),
};

global private const @layout_4 $const_region_0 = {0, 0, 0, 0};
global private const [@layout_4; 64] $const_region_1 = [{0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}];
global private const @layout_4 $const_region_2 = {1, 0, 0, 0};

"#,
    r#"func private %try_new_zeroed(v0.i256) -> @layout_6 {
    block0:
        br 1.i1 block12 block11;

    block9:
        jump block20;

    block11:
        v44.i256 = mul v0 8.i256;
        br 0.i1 block18 block19;

    block12:
        v15.i1 = gt v0 2305843009213693951.i256;
        br v15 block9 block11;

    block13:
        enum.assert_variant v22 #variant_1;
        v24.i256 = enum.extract v22 #variant_1 0.i256;
        jump block20;

    block17:
        jump block20;

    block18:
        evm_revert_word 1313373041.i32 17.i256;

    block19:
        v22.@layout_13 = call %try_alloc_bytes v44;
        v23.i1 = enum.is_variant v22 #variant_1;
        br v23 block13 block17;

    block20:
        v38.enumtag(@layout_13) = phi (0.enumtag(@layout_13) block9) (1.enumtag(@layout_13) block13) (0.enumtag(@layout_13) block17);
        v39.i256 = phi (0.i256 block9) (v24 block13) (0.i256 block17);
        v42.i1 = eq v38 1.enumtag(@layout_13);
        br v42 block21 block22;

    block21:
        v30.@layout_1 = agg.make @layout_1 v39 v0;
        v31.@layout_6 = enum.make @layout_6 #variant_1 v30;
        jump block4;

    block22:
        v32.@layout_6 = enum.make @layout_6 #variant_0;
        jump block4;

    block4:
        v33.@layout_6 = phi (v31 block21) (v32 block22);
        v3.i1 = enum.is_variant v33 #variant_1;
        br v3 block2 block3;

    block2:
        enum.assert_variant v33 #variant_1;
        v6.@layout_1 = enum.extract v33 #variant_1 0.i256;
        v7.i256 = extract_value v6 0.i256;
        v35.i256 = extract_value v6 1.i256;
        (v36.i256, v37.i1) = umulo v35 8.i256;
        br v37 block29 block33;

    block29:
        evm_revert_word 1313373041.i32 17.i256;

    block33:
        memzero v7 v36;
        v11.@layout_6 = enum.make @layout_6 #variant_1 v6;
        return v11;

    block3:
        v12.@layout_6 = enum.make @layout_6 #variant_0;
        return v12;
}
"#,
    r#"func private %try_new_zeroed(v0.i256) -> @layout_6 {
    block0:
        br 1.i1 block12 block11;

    block9:
        v45.i1 = eq 0.enumtag(@layout_13) 1.enumtag(@layout_13);
        jump block22;

    block11:
        v44.i256 = mul v0 8.i256;
        br 0.i1 block18 block19;

    block12:
        v15.i1 = gt v0 2305843009213693951.i256;
        br v15 block9 block11;

    block13:
        enum.assert_variant v22 #variant_1;
        v24.i256 = enum.extract v22 #variant_1 0.i256;
        v46.i1 = eq 1.enumtag(@layout_13) 1.enumtag(@layout_13);
        jump block21;

    block17:
        v47.i1 = eq 0.enumtag(@layout_13) 1.enumtag(@layout_13);
        jump block22;

    block18:
        evm_revert_word 1313373041.i32 17.i256;

    block19:
        v22.@layout_13 = call %try_alloc_bytes v44;
        v23.i1 = enum.is_variant v22 #variant_1;
        br v23 block13 block17;

    block21:
        v30.@layout_1 = agg.make @layout_1 v24 v0;
        v31.@layout_6 = enum.make @layout_6 #variant_1 v30;
        v48.i1 = enum.is_variant v31 #variant_1;
        jump block2;

    block22:
        v32.@layout_6 = enum.make @layout_6 #variant_0;
        v49.i1 = enum.is_variant v32 #variant_1;
        jump block3;

    block2:
        enum.assert_variant v31 #variant_1;
        v6.@layout_1 = enum.extract v31 #variant_1 0.i256;
        v7.i256 = extract_value v6 0.i256;
        v35.i256 = extract_value v6 1.i256;
        (v36.i256, v37.i1) = umulo v35 8.i256;
        br v37 block29 block33;

    block29:
        evm_revert_word 1313373041.i32 17.i256;

    block33:
        memzero v7 v36;
        v11.@layout_6 = enum.make @layout_6 #variant_1 v6;
        return v11;

    block3:
        v12.@layout_6 = enum.make @layout_6 #variant_0;
        return v12;
}
"#⟩

/-- WETH9/WETH9 `%payload_word`, `jump_thread` application 3 (corpus v22 `top265v`). -/
def weth : Pair :=
  ⟨"payload_word", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i256, i256, i256};
type @layout_1 = {i256};
type @layout_2 = {i256};
type @layout_3 = {i256};
type @layout_4 = {i256, i256};
type @layout_5 = {@layout_1, @layout_1, i256};
type @layout_6 = {@layout_1, i256};
type @layout_7 = {@layout_1};
type @layout_8 = {@layout_1, @layout_1};
type @layout_9 = {};
type @layout_10 = {@layout_9};
type @layout_11 = {i1, i256};
type @layout_12 = {i256, i256};

"#,
    r#"func private %payload_word(noalias nocapture readonly v0.objref<@layout_4>, v1.i256) -> i256 {
    block0:
        v57.objref<i256> = obj.proj v0 1.i256;
        v58.i256 = obj.load v57;
        v55.objref<i256> = obj.proj v0 0.i256;
        v56.i256 = obj.load v55;
        v5.i1 = lt v1 v58;
        br v5 block16 block2;

    block2:
        return 0.i256;

    block16:
        v21.i256 = sub v58 v1;
        v24.i256 = add v56 v1;
        v26.i1 = lt v21 32.i256;
        br v26 block26 block28;

    block26:
        v27.i256 = evm_mload_bytes v24 v21;
        v29.i256 = shl 3.i256 v21;
        v31.i256 = sub 256.i256 v29;
        v32.i256 = shl v31 v27;
        jump block8;

    block28:
        v33.i256 = mload v24 i256;
        jump block8;

    block8:
        v35.i256 = phi (v32 block26) (v33 block28);
        br v26 block31 block32;

    block31:
        v45.i256 = shl 3.i256 v21;
        v47.i256 = shr v45 -1.i256;
        v48.i256 = not v47;
        v49.i256 = and v35 v48;
        jump block32;

    block32:
        v50.i256 = phi (v35 block8) (v49 block31);
        return v50;
}
"#,
    r#"func private %payload_word(noalias nocapture readonly v0.objref<@layout_4>, v1.i256) -> i256 {
    block0:
        v57.objref<i256> = obj.proj v0 1.i256;
        v58.i256 = obj.load v57;
        v55.objref<i256> = obj.proj v0 0.i256;
        v56.i256 = obj.load v55;
        v5.i1 = lt v1 v58;
        br v5 block16 block2;

    block2:
        return 0.i256;

    block16:
        v21.i256 = sub v58 v1;
        v24.i256 = add v56 v1;
        v26.i1 = lt v21 32.i256;
        br v26 block26 block28;

    block26:
        v27.i256 = evm_mload_bytes v24 v21;
        v29.i256 = shl 3.i256 v21;
        v31.i256 = sub 256.i256 v29;
        v32.i256 = shl v31 v27;
        jump block31;

    block28:
        v33.i256 = mload v24 i256;
        jump block32;

    block31:
        v45.i256 = shl 3.i256 v21;
        v47.i256 = shr v45 -1.i256;
        v48.i256 = not v47;
        v49.i256 = and v32 v48;
        jump block32;

    block32:
        v50.i256 = phi (v49 block31) (v33 block28);
        return v50;
}
"#⟩

/-- Precompiles/Modexp `%low_product`, `jump_thread` application 2 (corpus v22 `top265v`). -/
def lowprod : Pair :=
  ⟨"low_product", r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x0

type @layout_0 = {i64, i64};
type @layout_1 = {i256, i256};
type @layout_2 = {@layout_1, i256, i256};
type @layout_3 = {i256, i256, i256};
type @layout_4 = {i64, i64, i64, i64};
type @layout_5 = {@layout_4, i64};
type @layout_7 = {};
type @layout_8 = {@layout_7, i256};
type @layout_9 = {i256, i256};
type @layout_10 = {i8, i64, @layout_3};
type @layout_11 = {@layout_1, i64, i64, i64};
type @layout_12 = {@layout_1, i64, i64};
type @layout_17 = {i256, i256, i1};
type @layout_6 = enum {
    #variant_0,
    #variant_1(@layout_1),
};
type @layout_13 = enum {
    #variant_0,
    #variant_1(i256),
};
type @layout_14 = enum {
    #variant_0,
    #variant_1(@layout_11),
};
type @layout_15 = enum {
    #variant_0,
    #variant_1(@layout_3),
};
type @layout_16 = enum {
    #variant_0,
    #variant_1(@layout_2),
};

global private const @layout_4 $const_region_0 = {0, 0, 0, 0};
global private const [@layout_4; 64] $const_region_1 = [{0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}, {0, 0, 0, 0}];
global private const @layout_4 $const_region_2 = {1, 0, 0, 0};

"#,
    r#"func private %low_product(noalias nocapture readonly v0.objref<@layout_1>, noalias nocapture readonly v1.objref<@layout_1>, noalias nocapture v2.objref<@layout_1>) {
    block0:
        v360.objref<i256> = obj.proj v2 1.i256;
        v361.i256 = obj.load v360;
        v362.objref<i256> = obj.proj v0 1.i256;
        v363.i256 = obj.load v362;
        v10.i1 = lt v363 v361;
        br v10 block3 block65;

    block3:
        jump block4;

    block4:
        v14.i1 = phi (1.i1 block65) (0.i1 block3);
        br v14 block148 block150;

    block150:
        evm_invalid;

    block148:
        v364.objref<i256> = obj.proj v0 0.i256;
        v365.i256 = obj.load v364;
        v366.objref<i256> = obj.proj v1 0.i256;
        v367.i256 = obj.load v366;
        v368.objref<i256> = obj.proj v2 0.i256;
        v369.i256 = obj.load v368;
        jump block6;

    block65:
        v370.objref<i256> = obj.proj v1 1.i256;
        v371.i256 = obj.load v370;
        v30.i1 = lt v371 v361;
        br v30 block3 block4;

    block6:
        v33.i256 = phi (0.i256 block148) (v377 block7);
        v375.i1 = lt v33 v361;
        br v375 block7 block72;

    block72:
        v423.i1 = is_zero v361;
        br v423 block147 block13;

    block7:
        v398.i256 = shl 3.i256 v33;
        v399.i256 = add v369 v398;
        evm_mstore8 v399 0.i8;
        v162.i256 = add v399 1.i256;
        evm_mstore8 v162 0.i8;
        v165.i256 = add v399 2.i256;
        evm_mstore8 v165 0.i8;
        v168.i256 = add v399 3.i256;
        evm_mstore8 v168 0.i8;
        v171.i256 = add v399 4.i256;
        evm_mstore8 v171 0.i8;
        v174.i256 = add v399 5.i256;
        evm_mstore8 v174 0.i8;
        v177.i256 = add v399 6.i256;
        evm_mstore8 v177 0.i8;
        v179.i256 = add v399 7.i256;
        evm_mstore8 v179 0.i8;
        v377.i256 = add v33 1.i256;
        jump block6;

    block11:
        v424.i1 = is_zero v48;
        br v424 block147 block13;

    block13:
        v422.i256 = phi (v361 block72) (v48 block11);
        v48.i256 = sub v422 1.i256;
        v378.i256 = shl 3.i256 v48;
        v379.i256 = add v365 v378;
        v52.i256 = evm_mload_bytes v379 8.i256;
        v53.i64 = trunc v52 i64;
        v409.i1 = is_zero v53;
        br v409 block11 block147;

    block147:
        v425.i256 = phi (v361 block72) (v48 block11) (v422 block13);
        br v423 block16 block17;

    block15:
        v420.i1 = is_zero v64;
        br v420 block16 block17;

    block16:
        v421.i256 = phi (v361 block147) (v64 block15) (v418 block17);
        jump block18;

    block17:
        v418.i256 = phi (v361 block147) (v64 block15);
        v64.i256 = sub v418 1.i256;
        v380.i256 = shl 3.i256 v64;
        v381.i256 = add v367 v380;
        v67.i256 = evm_mload_bytes v381 8.i256;
        v68.i64 = trunc v67 i64;
        v411.i1 = is_zero v68;
        br v411 block15 block16;

    block18:
        v71.i256 = phi (0.i256 block16) (v387 block105);
        v385.i1 = lt v71 v425;
        br v385 block19 block21;

    block19:
        v400.i256 = shl 3.i256 v71;
        v401.i256 = add v365 v400;
        v185.i256 = evm_mload_bytes v401 8.i256;
        v186.i64 = trunc v185 i64;
        v187.i128 = zext v186 i128;
        v189.i256 = sub v361 v71;
        v191.i1 = lt v189 v421;
        br v191 block22 block24;

    block105:
        v387.i256 = add v71 1.i256;
        jump block18;

    block21:
        return;

    block22:
        jump block24;

    block24:
        v82.i256 = phi (v189 block22) (v421 block19);
        jump block25;

    block25:
        v272.i64 = phi (0.i64 block24) (v431 block26);
        v86.i256 = phi (0.i256 block24) (v393 block26);
        v391.i1 = lt v86 v82;
        br v391 block26 block28;

    block26:
        v196.i256 = add v71 v86;
        v402.i256 = shl 3.i256 v196;
        v403.i256 = add v369 v402;
        v199.i256 = evm_mload_bytes v403 8.i256;
        v200.i64 = trunc v199 i64;
        v201.i128 = zext v200 i128;
        v404.i256 = shl 3.i256 v86;
        v405.i256 = add v367 v404;
        v204.i256 = evm_mload_bytes v405 8.i256;
        v205.i64 = trunc v204 i64;
        v206.i128 = zext v205 i128;
        v208.i128 = mul v187 v206;
        v209.i128 = add v201 v208;
        v211.i128 = zext v272 i128;
        v212.i128 = add v209 v211;
        v428.i256 = zext v212 i256;
        v429.i64 = trunc v428 i64;
        v216.i256 = zext v429 i256;
        v217.i256 = shr 56.i256 v216;
        v218.i8 = trunc v217 i8;
        evm_mstore8 v403 v218;
        v219.i256 = shr 48.i256 v216;
        v220.i8 = trunc v219 i8;
        v221.i256 = add v403 1.i256;
        evm_mstore8 v221 v220;
        v222.i256 = shr 40.i256 v216;
        v223.i8 = trunc v222 i8;
        v224.i256 = add v403 2.i256;
        evm_mstore8 v224 v223;
        v225.i256 = shr 32.i256 v216;
        v226.i8 = trunc v225 i8;
        v227.i256 = add v403 3.i256;
        evm_mstore8 v227 v226;
        v228.i256 = shr 24.i256 v216;
        v229.i8 = trunc v228 i8;
        v230.i256 = add v403 4.i256;
        evm_mstore8 v230 v229;
        v231.i256 = shr 16.i256 v216;
        v232.i8 = trunc v231 i8;
        v233.i256 = add v403 5.i256;
        evm_mstore8 v233 v232;
        v234.i256 = shr 8.i256 v216;
        v235.i8 = trunc v234 i8;
        v236.i256 = add v403 6.i256;
        evm_mstore8 v236 v235;
        v237.i8 = trunc v429 i8;
        v238.i256 = add v403 7.i256;
        evm_mstore8 v238 v237;
        v239.i128 = shr 64.i128 v212;
        v430.i256 = zext v239 i256;
        v431.i64 = trunc v430 i64;
        v393.i256 = add v86 1.i256;
        jump block25;

    block28:
        v95.i256 = add v71 v82;
        v415.i1 = is_zero v272;
        br v415 block105 block32;

    block128:
        v394.i256 = shl 3.i256 v414;
        v395.i256 = add v369 v394;
        v102.i256 = evm_mload_bytes v395 8.i256;
        v103.i64 = trunc v102 i64;
        v104.i128 = zext v103 i128;
        v106.i128 = zext v413 i128;
        v107.i128 = add v104 v106;
        v432.i256 = zext v107 i256;
        v433.i64 = trunc v432 i64;
        v110.i256 = zext v433 i256;
        v112.i256 = shr 56.i256 v110;
        v113.i8 = trunc v112 i8;
        evm_mstore8 v395 v113;
        v115.i256 = shr 48.i256 v110;
        v116.i8 = trunc v115 i8;
        v117.i256 = add v395 1.i256;
        evm_mstore8 v117 v116;
        v119.i256 = shr 40.i256 v110;
        v120.i8 = trunc v119 i8;
        v122.i256 = add v395 2.i256;
        evm_mstore8 v122 v120;
        v124.i256 = shr 32.i256 v110;
        v125.i8 = trunc v124 i8;
        v127.i256 = add v395 3.i256;
        evm_mstore8 v127 v125;
        v129.i256 = shr 24.i256 v110;
        v130.i8 = trunc v129 i8;
        v132.i256 = add v395 4.i256;
        evm_mstore8 v132 v130;
        v134.i256 = shr 16.i256 v110;
        v135.i8 = trunc v134 i8;
        v137.i256 = add v395 5.i256;
        evm_mstore8 v137 v135;
        v138.i256 = shr 8.i256 v110;
        v139.i8 = trunc v138 i8;
        v141.i256 = add v395 6.i256;
        evm_mstore8 v141 v139;
        v142.i8 = trunc v433 i8;
        v144.i256 = add v395 7.i256;
        evm_mstore8 v144 v142;
        v146.i128 = shr 64.i128 v107;
        v434.i256 = zext v146 i256;
        v435.i64 = trunc v434 i64;
        v148.i256 = add v414 1.i256;
        v416.i1 = is_zero v435;
        br v416 block105 block32;

    block32:
        v414.i256 = phi (v95 block28) (v148 block128);
        v413.i64 = phi (v272 block28) (v435 block128);
        v151.i1 = lt v414 v361;
        br v151 block128 block105;
}
"#,
    r#"func private %low_product(noalias nocapture readonly v0.objref<@layout_1>, noalias nocapture readonly v1.objref<@layout_1>, noalias nocapture v2.objref<@layout_1>) {
    block0:
        v360.objref<i256> = obj.proj v2 1.i256;
        v361.i256 = obj.load v360;
        v362.objref<i256> = obj.proj v0 1.i256;
        v363.i256 = obj.load v362;
        v10.i1 = lt v363 v361;
        br v10 block3 block65;

    block3:
        jump block150;

    block150:
        evm_invalid;

    block148:
        v364.objref<i256> = obj.proj v0 0.i256;
        v365.i256 = obj.load v364;
        v366.objref<i256> = obj.proj v1 0.i256;
        v367.i256 = obj.load v366;
        v368.objref<i256> = obj.proj v2 0.i256;
        v369.i256 = obj.load v368;
        jump block6;

    block65:
        v370.objref<i256> = obj.proj v1 1.i256;
        v371.i256 = obj.load v370;
        v30.i1 = lt v371 v361;
        br v30 block3 block148;

    block6:
        v33.i256 = phi (0.i256 block148) (v377 block7);
        v375.i1 = lt v33 v361;
        br v375 block7 block72;

    block72:
        v423.i1 = is_zero v361;
        br v423 block16 block13;

    block7:
        v398.i256 = shl 3.i256 v33;
        v399.i256 = add v369 v398;
        evm_mstore8 v399 0.i8;
        v162.i256 = add v399 1.i256;
        evm_mstore8 v162 0.i8;
        v165.i256 = add v399 2.i256;
        evm_mstore8 v165 0.i8;
        v168.i256 = add v399 3.i256;
        evm_mstore8 v168 0.i8;
        v171.i256 = add v399 4.i256;
        evm_mstore8 v171 0.i8;
        v174.i256 = add v399 5.i256;
        evm_mstore8 v174 0.i8;
        v177.i256 = add v399 6.i256;
        evm_mstore8 v177 0.i8;
        v179.i256 = add v399 7.i256;
        evm_mstore8 v179 0.i8;
        v377.i256 = add v33 1.i256;
        jump block6;

    block11:
        v424.i1 = is_zero v48;
        br v424 block147 block13;

    block13:
        v422.i256 = phi (v361 block72) (v48 block11);
        v48.i256 = sub v422 1.i256;
        v378.i256 = shl 3.i256 v48;
        v379.i256 = add v365 v378;
        v52.i256 = evm_mload_bytes v379 8.i256;
        v53.i64 = trunc v52 i64;
        v409.i1 = is_zero v53;
        br v409 block11 block147;

    block147:
        v425.i256 = phi (v48 block11) (v422 block13);
        br v423 block16 block17;

    block15:
        v420.i1 = is_zero v64;
        br v420 block16 block17;

    block16:
        v437.i256 = phi (v425 block147) (v425 block15) (v425 block17) (v361 block72);
        v421.i256 = phi (v361 block147) (v64 block15) (v418 block17) (v361 block72);
        jump block18;

    block17:
        v418.i256 = phi (v361 block147) (v64 block15);
        v64.i256 = sub v418 1.i256;
        v380.i256 = shl 3.i256 v64;
        v381.i256 = add v367 v380;
        v67.i256 = evm_mload_bytes v381 8.i256;
        v68.i64 = trunc v67 i64;
        v411.i1 = is_zero v68;
        br v411 block15 block16;

    block18:
        v71.i256 = phi (0.i256 block16) (v387 block105);
        v385.i1 = lt v71 v437;
        br v385 block19 block21;

    block19:
        v400.i256 = shl 3.i256 v71;
        v401.i256 = add v365 v400;
        v185.i256 = evm_mload_bytes v401 8.i256;
        v186.i64 = trunc v185 i64;
        v187.i128 = zext v186 i128;
        v189.i256 = sub v361 v71;
        v191.i1 = lt v189 v421;
        br v191 block22 block24;

    block105:
        v387.i256 = add v71 1.i256;
        jump block18;

    block21:
        return;

    block22:
        jump block24;

    block24:
        v82.i256 = phi (v189 block22) (v421 block19);
        jump block25;

    block25:
        v272.i64 = phi (0.i64 block24) (v431 block26);
        v86.i256 = phi (0.i256 block24) (v393 block26);
        v391.i1 = lt v86 v82;
        br v391 block26 block28;

    block26:
        v196.i256 = add v71 v86;
        v402.i256 = shl 3.i256 v196;
        v403.i256 = add v369 v402;
        v199.i256 = evm_mload_bytes v403 8.i256;
        v200.i64 = trunc v199 i64;
        v201.i128 = zext v200 i128;
        v404.i256 = shl 3.i256 v86;
        v405.i256 = add v367 v404;
        v204.i256 = evm_mload_bytes v405 8.i256;
        v205.i64 = trunc v204 i64;
        v206.i128 = zext v205 i128;
        v208.i128 = mul v187 v206;
        v209.i128 = add v201 v208;
        v211.i128 = zext v272 i128;
        v212.i128 = add v209 v211;
        v428.i256 = zext v212 i256;
        v429.i64 = trunc v428 i64;
        v216.i256 = zext v429 i256;
        v217.i256 = shr 56.i256 v216;
        v218.i8 = trunc v217 i8;
        evm_mstore8 v403 v218;
        v219.i256 = shr 48.i256 v216;
        v220.i8 = trunc v219 i8;
        v221.i256 = add v403 1.i256;
        evm_mstore8 v221 v220;
        v222.i256 = shr 40.i256 v216;
        v223.i8 = trunc v222 i8;
        v224.i256 = add v403 2.i256;
        evm_mstore8 v224 v223;
        v225.i256 = shr 32.i256 v216;
        v226.i8 = trunc v225 i8;
        v227.i256 = add v403 3.i256;
        evm_mstore8 v227 v226;
        v228.i256 = shr 24.i256 v216;
        v229.i8 = trunc v228 i8;
        v230.i256 = add v403 4.i256;
        evm_mstore8 v230 v229;
        v231.i256 = shr 16.i256 v216;
        v232.i8 = trunc v231 i8;
        v233.i256 = add v403 5.i256;
        evm_mstore8 v233 v232;
        v234.i256 = shr 8.i256 v216;
        v235.i8 = trunc v234 i8;
        v236.i256 = add v403 6.i256;
        evm_mstore8 v236 v235;
        v237.i8 = trunc v429 i8;
        v238.i256 = add v403 7.i256;
        evm_mstore8 v238 v237;
        v239.i128 = shr 64.i128 v212;
        v430.i256 = zext v239 i256;
        v431.i64 = trunc v430 i64;
        v393.i256 = add v86 1.i256;
        jump block25;

    block28:
        v95.i256 = add v71 v82;
        v415.i1 = is_zero v272;
        br v415 block105 block32;

    block128:
        v394.i256 = shl 3.i256 v414;
        v395.i256 = add v369 v394;
        v102.i256 = evm_mload_bytes v395 8.i256;
        v103.i64 = trunc v102 i64;
        v104.i128 = zext v103 i128;
        v106.i128 = zext v413 i128;
        v107.i128 = add v104 v106;
        v432.i256 = zext v107 i256;
        v433.i64 = trunc v432 i64;
        v110.i256 = zext v433 i256;
        v112.i256 = shr 56.i256 v110;
        v113.i8 = trunc v112 i8;
        evm_mstore8 v395 v113;
        v115.i256 = shr 48.i256 v110;
        v116.i8 = trunc v115 i8;
        v117.i256 = add v395 1.i256;
        evm_mstore8 v117 v116;
        v119.i256 = shr 40.i256 v110;
        v120.i8 = trunc v119 i8;
        v122.i256 = add v395 2.i256;
        evm_mstore8 v122 v120;
        v124.i256 = shr 32.i256 v110;
        v125.i8 = trunc v124 i8;
        v127.i256 = add v395 3.i256;
        evm_mstore8 v127 v125;
        v129.i256 = shr 24.i256 v110;
        v130.i8 = trunc v129 i8;
        v132.i256 = add v395 4.i256;
        evm_mstore8 v132 v130;
        v134.i256 = shr 16.i256 v110;
        v135.i8 = trunc v134 i8;
        v137.i256 = add v395 5.i256;
        evm_mstore8 v137 v135;
        v138.i256 = shr 8.i256 v110;
        v139.i8 = trunc v138 i8;
        v141.i256 = add v395 6.i256;
        evm_mstore8 v141 v139;
        v142.i8 = trunc v433 i8;
        v144.i256 = add v395 7.i256;
        evm_mstore8 v144 v142;
        v146.i128 = shr 64.i128 v107;
        v434.i256 = zext v146 i256;
        v435.i64 = trunc v434 i64;
        v148.i256 = add v414 1.i256;
        v416.i1 = is_zero v435;
        br v416 block105 block32;

    block32:
        v414.i256 = phi (v95 block28) (v148 block128);
        v413.i64 = phi (v272 block28) (v435 block128);
        v151.i1 = lt v414 v361;
        br v151 block128 block105;
}
"#⟩

#eval show IO Unit from do
  for (what, p) in [("lone", lone), ("viewer", viewer), ("store", store), ("probe", probe), ("bank", bank),
      ("chain", chain), ("lowprod", lowprod), ("mix1", mix1), ("mix2", mix2), ("mandel", mandel), ("words", words),
      ("modexp", modexp), ("weth", weth)] do
    accepts what HopDecide.hopKb p
  -- immediates alone decide B2 and B3, and loop rotation decides nothing
  for (what, p) in [("viewer", viewer), ("store", store), ("bank", bank), ("mix1", mix1), ("mix2", mix2),
      ("mandel", mandel), ("words", words)] do
    accepts what immKb p
  -- a fold and `gt 0 x` need the copies' constants
  refuses "lone (immediates)" "is not decided" immKb lone
  refuses "probe (immediates)" "is not decided" immKb probe
  -- the edge pin needs the output block's own branch
  refuses "lowprod (immediates)" "is not decided" immKb lowprod
  -- an `enum.make` variant, and the edges into the block
  refuses "modexp (immediates)" "is not decided" immKb modexp
  refuses "weth (immediates)" "is not decided" immKb weth

/-! ## Mutants: one per condition -/

#eval show IO Unit from do
  let kb := HopDecide.hopKb
  -- the frame
  let (f, f') ← fns mix1
  refusesFn "name" "names differ" kb f { f' with name := "other" }
  refusesFn "parameters" "parameters differ" kb f { f' with params := [(0, .int 256)] }
  refusesFn "entry" "entry blocks differ" kb f { f' with blocks := f'.blocks.reverse }
  -- the input is not in SSA form (`hPre`)
  refuses "hPre" "hPre" kb (mix1.editBefore "        v6.i1 = lt v4 v1;\n" "        v6.i1 = lt v4 v1;\n        v6.i1 = lt v4 v1;\n")
  -- a statement both run reads an operand that is no image of the input's
  refuses "statement" "statement" kb (mix1.editAfter "v18.i256 = shr 3.i256 v31;" "v18.i256 = shr 3.i256 v30;")
  -- a copy that is not pure: an EVM operation that reads the world
  refuses "impure copy" "not pure and stable" kb
    (mix1.editAfter "        v32.i1 = lt 0.i256 v1;\n" "        v32.i1 = lt 0.i256 v1;\n        v35.i256 = evm_calldata_load 0.i256;\n")
  -- two copies of one name
  refuses "copy defined twice" "not pure and stable" kb
    (mix1.editAfter "        v33.i1 = lt v29 v1;\n" "        v33.i1 = lt v29 v1;\n        v33.i1 = lt v29 v1;\n")
  -- a copy that reads a name a later copy defines
  refuses "unstable copy" "not pure and stable" kb
    (probe.editAfter "        v13.i256 = sub v2 v1;\n        v14.i1 = gt 0.i256 v13;\n"
      "        v14.i1 = gt 0.i256 v13;\n        v13.i256 = sub v2 v1;\n")
  -- a hop statement no copy computes (the merged header's comparison is gone)
  refuses "no copy" "no copy computes" kb (mix1.editAfter "        v32.i1 = lt 0.i256 v1;\n" "        v32.i1 = lt 1.i256 v1;\n")
  -- the merged hop's phis are not typed on the edge
  refuses "untyped hop phi" "not typed" kb (viewer.editBefore "(0.i256 block12)" "(0.i64 block12)")
  -- a threaded branch that nothing decides
  refuses "undecided" "is not decided" kb (viewer.editBefore "        br 0.i1 block14 block2;" "        br v12 block14 block2;")
  -- the terminators differ
  refuses "terminator" "terminators differ" kb (probe.editAfter "        return;\n" "        evm_revert 0.i256 0.i256;\n")
  -- a slot that leads elsewhere than the input goes: the input does not reach the output's target
  refuses "slot" "is not decided" kb (probe.editAfter "br v9 block7 block9;" "br v9 block9 block7;")

/-! ## The knowledge of `jump_thread` (`HopDecide.hopKb`): one refused mutant per kind of fact -/

#eval show IO Unit from do
  let kb := HopDecide.hopKb
  -- a fold that selects the other slot: `gt (2^64 - 1) 64` is true, so the input reverts where the output does not
  let big := "gt 18446744073709551615.i256 64.i256"
  refuses "fold" "is not decided" kb
    ((lone.editBefore "gt 64.i256 18446744073709551615.i256" big).editAfter "gt 64.i256 18446744073709551615.i256" big)
  -- a comparison with one, not zero, can be true
  refuses "zero comparison" "is not decided" kb
    ((probe.editBefore "v11.i1 = gt 0.i256 v10;" "v11.i1 = gt 1.i256 v10;").editAfter "v14.i1 = gt 0.i256 v13;"
      "v14.i1 = gt 1.i256 v13;")
  -- the edge pin: on the first slot of `br v423`, `v423` is not zero, so the input's hop goes to block16, not to the output's
  -- block17, and on to block18, whose statements no copy computes
  refuses "edge pin" "block18: no copy computes" kb (lowprod.editAfter "br v423 block16 block13;" "br v423 block17 block13;")

/-! ## The knowledge of tip T5: the variants of the enum values a block makes, the edges into a block

`hopKb` on single queries of the output of `modexp` (block21 makes `v31` of variant 1, its copy `v48 = enum.is_variant v31
#variant_1`) and of `weth` (block16 ends in `br v26 block26 block28`, `v26` an `i1`), then one case per condition each is refused
for, and refused mutants of the steps. -/

/-- The output block `b` of `p` with the statements after its first `pre` as the copies: what `hopKb` gives of `o`. -/
def kbAt (p : Pair) (b pre : Nat) (o : Operand) : IO (Option Fact) := do
  let f' ← readFn p.header p.after p.name
  let some blk := f'.block? b | fail s!"no block{b}"
  return HopDecide.hopKb f' b (blk.body.drop pre) blk.term 0 o

def kbIs (what : String) (p : Pair) (b pre : Nat) (o : Operand) (fact : Option Fact) : IO Unit := do
  let r ← kbAt p b pre o
  unless r == fact do fail s!"{what}: {repr r}, not {repr fact}"

/-- What `edgePin` gives of `r` at the output block `X` of `p`. -/
def edgeIs (what : String) (p : Pair) (X r : Nat) (fact : Option Fact) : IO Unit := do
  let f' ← readFn p.header p.after p.name
  let e := HopDecide.edgePin f' X r
  unless e == fact do fail s!"{what}: {repr e}, not {repr fact}"

#eval show IO Unit from do
  let kb := HopDecide.hopKb
  -- variants: `v48` is 1, and `v49 = enum.is_variant v32 #variant_1` of block22, `v32` of variant 0, is 0
  kbIs "variant" modexp 21 2 (.var 48) (some (.word 1))
  kbIs "variant 0" modexp 22 1 (.var 49) (some (.word 0))
  -- V2: a statement after the `enum.make` binds `v31` again
  kbIs "variant rebound" (modexp.editAfter "        v48.i1 = enum.is_variant v31 #variant_1;\n"
    "        v48.i1 = enum.is_variant v31 #variant_1;\n        v31.@layout_6 = enum.make @layout_6 #variant_0;\n") 21 2
    (.var 48) (some (.word 0))
  kbIs "variant rebound (no enum)" (modexp.editAfter "        v48.i1 = enum.is_variant v31 #variant_1;\n"
    "        v48.i1 = enum.is_variant v31 #variant_1;\n        v31.i256 = add v0 v0;\n") 21 2 (.var 48) none
  -- V2: the block does not make `v31` (block2 ends with the copy, but `v31` is made in block21)
  kbIs "variant made elsewhere" (modexp.editAfter "        (v36.i256, v37.i1) = umulo v35 8.i256;\n"
    "        (v36.i256, v37.i1) = umulo v35 8.i256;\n        v50.i1 = enum.is_variant v31 #variant_1;\n") 2 5
    (.var 50) none
  -- V1: a copy that is no `enum.tag` or `enum.is_variant`
  kbIs "variant of no tag" (modexp.editAfter "v48.i1 = enum.is_variant v31 #variant_1;" "v48.i1 = is_zero v0;") 21 2
    (.var 48) none
  -- the copy before the `enum.make`: the block's statements are not the input's
  refuses "copy before the make" "differs" kb (modexp.editAfter
    "        v31.@layout_6 = enum.make @layout_6 #variant_1 v30;\n        v48.i1 = enum.is_variant v31 #variant_1;\n"
    "        v48.i1 = enum.is_variant v31 #variant_1;\n        v31.@layout_6 = enum.make @layout_6 #variant_1 v30;\n")
  -- the copy's result of another type than the input statement's
  refuses "copy of another type" "no copy computes" kb (modexp.editAfter "v48.i1 = enum.is_variant" "v48.i8 = enum.is_variant")
  -- the variant made: block22 makes variant 1, so the input's hop goes on to block2, not to the output's block3, and block2's
  -- statements are no copies of block22
  let v1 := "v32.@layout_6 = enum.make @layout_6 #variant_1;"
  refuses "the variant made" "slot 0 to block3: block2: no copy computes" kb
    ((modexp.editBefore "v32.@layout_6 = enum.make @layout_6 #variant_0;" v1).editAfter
      "v32.@layout_6 = enum.make @layout_6 #variant_0;" v1)
  -- the edge pin: `v26` is not zero in block26 and zero in block28
  kbIs "edge pin" weth 26 4 (.var 26) (some .nonzero)
  kbIs "edge pin zero" weth 28 1 (.var 26) (some (.word 0))
  edgeIs "edge pin" weth 26 26 (some .nonzero)
  -- E1: the entry block (no block goes to it)
  edgeIs "entry" weth 0 26 none
  -- E2: a block that goes to block26 by `jump`, by `br_table`, by both slots, or on the other slot; block26 its own
  -- predecessor on the other slot
  let extra (t : String) := weth.editAfter "    block28:\n" s!"    block99:\n        {t}\n\n    block28:\n"
  edgeIs "jump into the block" (extra "jump block26;") 26 26 none
  edgeIs "br_table into the block" (extra "br_table v26 block26 (1.i1 block28);") 26 26 none
  edgeIs "both slots" (extra "br v26 block26 block26;") 26 26 none
  edgeIs "the other slot" (extra "br v26 block28 block26;") 26 26 none
  edgeIs "own predecessor" (weth.editAfter "        v32.i256 = shl v31 v27;\n        jump block31;"
    "        v32.i256 = shl v31 v27;\n        br v26 block31 block26;") 26 26 none
  edgeIs "another condition" (extra "br v5 block26 block28;") 26 26 none
  -- E3: the block binds `v26`
  edgeIs "bound in the block" (weth.editAfter "        v32.i256 = shl v31 v27;\n        jump block31;"
    "        v32.i256 = shl v31 v27;\n        v26.i1 = lt v21 32.i256;\n        jump block31;") 26 26 none
  -- E4: `v26` declared as a word, which a pointer fits
  let wide := "v26.i256 = lt v21 32.i256;"
  edgeIs "a word" (weth.editAfter "v26.i1 = lt v21 32.i256;" wide) 26 26 none
  refuses "a word" "is not decided" kb ((weth.editBefore "v26.i1 = lt v21 32.i256;" wide).editAfter
    "v26.i1 = lt v21 32.i256;" wide)
  -- a block no run reaches that jumps to block26: the threaded slot is not decided
  refuses "jump into the block" "is not decided" kb (extra "jump block26;")

/-! ## The witness -/

#eval show IO Unit from do
  let kb := HopDecide.hopKb
  let (f, f') ← fns mix1
  let some W := infer kb f f' | fail "mix1: the inference does not converge"
  unless checkPair kb f f' W do fail "mix1: the inferred witness is refused"
  -- the entry must be the identity
  let W₁ := W.map fun (b, e) => if b == 0 then (b, { e with corr := [(4, [])] }) else (b, e)
  if checkPair kb f f' W₁ then fail "witness: an entry that is not the identity is accepted"
  unless ((whyPair kb f f' W₁).getD "").startsWith "the witness's entry" do fail "witness: the entry's reason"
  -- an image the edges do not give
  let W₂ := W.map fun (b, e) => if b == 4 then (b, { e with corr := (26, [.var 99]) :: e.corr }) else (b, e)
  if checkPair kb f f' W₂ then fail "witness: an image the edges do not give is accepted"
  unless ((whyPair kb f f' W₂).getD "").contains "do not include" do fail s!"witness: the edge's reason: {whyPair kb f f' W₂}"
  -- a live block the witness lacks
  let W₃ := W.filter fun (b, _) => b != 4
  if checkPair kb f f' W₃ then fail "witness: a live block missing is accepted"
  unless ((whyPair kb f f' W₃).getD "").contains "not live in the witness" do fail "witness: the missing block's reason"

/-! ## The entry of `ModOpt.table` -/

/-- `ModOpt.check` of a record of one pass `name` whose one step (of the kind `name`) lists `f` in both sections, from the module
    of `f` to the module of `f'`, and the pass it stops at. -/
def modCheck (name : String) (p : Pair) (after : String) : IO (Bool × Option (Nat × String × String × String)) := do
  let U ← match H.Parse.parseModule (p.header ++ p.before) with
    | .ok m => pure m
    | .error e => fail e
  let M ← match H.Parse.parseModule (p.header ++ after) with
    | .ok m => pure m
    | .error e => fail e
  let fs := U.funcs.filter fun f => M.func? f.name != some f
  let mo : ModOpt.Rec := [⟨name, .step ⟨[⟨name, ⟨fs, fs⟩, {}⟩], ⟨[], []⟩, ⟨[], []⟩⟩⟩]
  let hU : Select.Handover := ⟨U, p.name, p.name⟩
  let hM : Select.Handover := ⟨M, p.name, p.name⟩
  return (ModOpt.check hU hM mo [] [], ModOpt.why hU hM mo [] [])

#eval show IO Unit from do
  -- a rotated loop is accepted by the table's `loop_rotate`
  match ← modCheck "loop_rotate" mix1 mix1.after with
  | (true, none) => pure ()
  | r => fail s!"loop_rotate: expected accepted, got {repr r}"
  -- a mutant is refused by it
  match ← modCheck "loop_rotate" mix1 (mix1.after.replace "v18.i256 = shr 3.i256 v31;" "v18.i256 = shr 3.i256 v30;") with
  | (false, some (0, "loop_rotate", _, _)) => pure ()
  | r => fail s!"loop_rotate mutant: expected refused by the pass, got {repr r}"
  -- threaded steps are accepted by the table's `jump_thread`
  for (what, p) in [("viewer", viewer), ("lone", lone), ("lowprod", lowprod), ("modexp", modexp), ("weth", weth)] do
    match ← modCheck "jump_thread" p p.after with
    | (true, none) => pure ()
    | r => fail s!"jump_thread {what}: expected accepted, got {repr r}"
  -- a mutant is refused by it
  match ← modCheck "jump_thread" lowprod (lowprod.after.replace "br v423 block16 block13;" "br v423 block17 block13;") with
  | (false, some (0, "jump_thread", _, _)) => pure ()
  | r => fail s!"jump_thread mutant: expected refused by the pass, got {repr r}"

end Fe.Sonatina.Cfg.Hop.Tests
