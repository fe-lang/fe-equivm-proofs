import Fe.Sonatina.Stage3.Steps.ObjLowerRead

/-!
# Tests of the enum tier of `obj_lower`: the mutants of reviews 90 and 96 (`s3/enumtier`)

The cases of `reviews/scratch-96/test_mutants_v19.py` as sections of text: the declarations before and after, and the
functions before and after, checked by `ObjLower.reportSec`.  A case "rejected" is refused by the checker or by the reader of
the text (no sidecar has a function the reader refuses); one "accepted" is accepted by every function.  The reasons are
printed.  `A1`, `CE-2`, `CE-3` and `CE-4` are the cases review 90 refused for the access of an `unmat` block: with poison cells
(R2) the raw read of an inactive payload word is `ub` in the input, so they are accepted and sound.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower.Tests

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.ExpandAbi

/-- A section of text: the functions before and after (all listed by the step), the declarations before and after. -/
def secOf (preD postD : String) (pre post : List (String × String)) : SecTexts :=
  ⟨"t", pre, post, pre.map (·.1), preD, postD⟩

/-- Whether the section is accepted, and the first reason it is not. -/
def verdict (s : SecTexts) : Bool × String :=
  let r := reportSec s
  (r.ok, (r.declsErr.map id).getD ((r.refused.head?.map fun (n, w) => s!"{n}: {w}").getD
    ((r.uRefused.head?.map fun (n, w) => s!"{n}: {w}").getD ((r.notRead.head?.map fun (n, _, w) => s!"{n}: {w}").getD ""))))

/-- The same case through the frame's form `checkUpdate`: the functions before and the declarations before as a
    `DChanged`, the section after as the object (both sections the same); `none` if the reader refuses a text. -/
def viaUpdate (preD postD : String) (pre post : List (String × String)) : Option Bool := do
  let mb ← (H.Parse.parseModule (preD ++ "\n" ++ "\n".intercalate (pre.map (·.2)))).toOption
  let ma ← (H.Parse.parseModule (postD ++ "\n" ++ "\n".intercalate (post.map (·.2)))).toOption
  let S' : HSection := ⟨ma, "main", []⟩
  let c : Early.Head.DChanged :=
    ⟨⟨mb.funcs, mb.funcs⟩, some (Early.Head.Decls.ofModule mb), some (Early.Head.Decls.ofModule mb)⟩
  return checkUpdate ⟨S', S'⟩ c


/-! ### A1 (CE-1): enum.proj -> materialize -> mload -/

def case0 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f() -> i256 {
block0:
    v0.objref<@E> = obj.alloc @E;
    v1.@E = enum.make @E #A 42.i256;
    obj.store v0 v1;
    v2.@E = enum.make @E #B;
    obj.store v0 v2;
    v3.objref<i256> = enum.proj v0 #A 0.i256;
    v4.*i256 = obj.materialize.stack v3;
    v5.i256 = mload v4 i256;
    return v5;
}"#)]
  [("f", r#"func private %f() -> i256 {
block0:
    v0.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    v10.*i256 = gep v0 0.i64 1.i64;
    mstore v10 42.i256 i256;
    v11.*i1 = gep v0 0.i64 0.i64;
    mstore v11 0.i1 i1;
    v12.*i1 = gep v0 0.i64 0.i64;
    mstore v12 1.i1 i1;
    v13.*i256 = gep v0 0.i64 1.i64;
    v5.i256 = mload v13 i256;
    return v5;
}"#)])

#guard case0.1 == true
#eval IO.println s!"A1: {case0.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f() -> i256 {
block0:
    v0.objref<@E> = obj.alloc @E;
    v1.@E = enum.make @E #A 42.i256;
    obj.store v0 v1;
    v2.@E = enum.make @E #B;
    obj.store v0 v2;
    v3.objref<i256> = enum.proj v0 #A 0.i256;
    v4.*i256 = obj.materialize.stack v3;
    v5.i256 = mload v4 i256;
    return v5;
}"#)]
  [("f", r#"func private %f() -> i256 {
block0:
    v0.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    v10.*i256 = gep v0 0.i64 1.i64;
    mstore v10 42.i256 i256;
    v11.*i1 = gep v0 0.i64 0.i64;
    mstore v11 0.i1 i1;
    v12.*i1 = gep v0 0.i64 0.i64;
    mstore v12 1.i1 i1;
    v13.*i256 = gep v0 0.i64 1.i64;
    v5.i256 = mload v13 i256;
    return v5;
}"#)]) == some true

/-! ### A2: Missing refStmtOk (add + evm_mload on objref) -/

def case1 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f() -> i256 {
block0:
    v0.objref<@E> = obj.alloc @E;
    v1.@E = enum.make @E #A 42.i256;
    obj.store v0 v1;
    v2.@E = enum.make @E #B;
    obj.store v0 v2;
    v3.i256 = add v0 32.i256;
    v4.i256 = evm_mload v3;
    return v4;
}"#)]
  [("f", r#"func private %f() -> i256 {
block0:
    v0.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    v10.*i256 = gep v0 0.i64 1.i64;
    mstore v10 42.i256 i256;
    v11.*i1 = gep v0 0.i64 0.i64;
    mstore v11 0.i1 i1;
    v12.*i1 = gep v0 0.i64 0.i64;
    mstore v12 1.i1 i1;
    v3.i256 = add v0 32.i256;
    v4.i256 = evm_mload v3;
    return v4;
}"#)])

#guard case1.1 == false
#eval IO.println s!"A2: {case1.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f() -> i256 {
block0:
    v0.objref<@E> = obj.alloc @E;
    v1.@E = enum.make @E #A 42.i256;
    obj.store v0 v1;
    v2.@E = enum.make @E #B;
    obj.store v0 v2;
    v3.i256 = add v0 32.i256;
    v4.i256 = evm_mload v3;
    return v4;
}"#)]
  [("f", r#"func private %f() -> i256 {
block0:
    v0.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    v10.*i256 = gep v0 0.i64 1.i64;
    mstore v10 42.i256 i256;
    v11.*i1 = gep v0 0.i64 0.i64;
    mstore v11 0.i1 i1;
    v12.*i1 = gep v0 0.i64 0.i64;
    mstore v12 1.i1 i1;
    v3.i256 = add v0 32.i256;
    v4.i256 = evm_mload v3;
    return v4;
}"#)]) != some true

/-! ### A3: Dominance violation (use across sibling) -/

def case2 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.i1) -> i1 {
block0:
    br v0 block2 block1;
block1:
    v1.@E = enum.make @E #B;
    return 0.i1;
block2:
    v2.i1 = enum.is_variant v1 #B;
    return v2;
}"#)]
  [("f", r#"func private %f(v0.i1) -> i1 {
block0:
    br v0 block2 block1;
block1:
    v10.@__enum_lowered_E_0 = agg.make @__enum_lowered_E_0 1.i1 0.i256;
    return 0.i1;
block2:
    v11.i1 = extract_value v10 0.i64;
    v12.i1 = eq v11 1.i1;
    return v12;
}"#)])

#guard case2.1 == false
#eval IO.println s!"A3: {case2.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.i1) -> i1 {
block0:
    br v0 block2 block1;
block1:
    v1.@E = enum.make @E #B;
    return 0.i1;
block2:
    v2.i1 = enum.is_variant v1 #B;
    return v2;
}"#)]
  [("f", r#"func private %f(v0.i1) -> i1 {
block0:
    br v0 block2 block1;
block1:
    v10.@__enum_lowered_E_0 = agg.make @__enum_lowered_E_0 1.i1 0.i256;
    return 0.i1;
block2:
    v11.i1 = extract_value v10 0.i64;
    v12.i1 = eq v11 1.i1;
    return v12;
}"#)]) != some true

/-! ### A4: Duplicate def (v1 defined twice in block) -/

def case3 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.i256) -> i1 {
block0:
    v1.@E = enum.make @E #A v0;
    v1.@E = enum.make @E #B;
    v2.i1 = enum.is_variant v1 #A;
    return v2;
}"#)]
  [("f", r#"func private %f(v0.i256) -> i1 {
block0:
    v10.@__enum_lowered_E_0 = agg.make @__enum_lowered_E_0 0.i1 v0;
    v11.@__enum_lowered_E_0 = agg.make @__enum_lowered_E_0 1.i1 0.i256;
    v12.i1 = extract_value v11 0.i64;
    v13.i1 = eq v12 0.i1;
    return v13;
}"#)])

#guard case3.1 == false
#eval IO.println s!"A4: {case3.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.i256) -> i1 {
block0:
    v1.@E = enum.make @E #A v0;
    v1.@E = enum.make @E #B;
    v2.i1 = enum.is_variant v1 #A;
    return v2;
}"#)]
  [("f", r#"func private %f(v0.i256) -> i1 {
block0:
    v10.@__enum_lowered_E_0 = agg.make @__enum_lowered_E_0 0.i1 v0;
    v11.@__enum_lowered_E_0 = agg.make @__enum_lowered_E_0 1.i1 0.i256;
    v12.i1 = extract_value v11 0.i64;
    v13.i1 = eq v12 0.i1;
    return v13;
}"#)]) != some true

/-! ### A5: Kept gep on raw *@E -/

def case4 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.*@E) -> *i1 {
block0:
    v1.*i1 = gep v0 0.i64 0.i64;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.*@__enum_lowered_E_0) -> *i1 {
block0:
    v1.*i1 = gep v0 0.i64 0.i64;
    return v1;
}"#)])

#guard case4.1 == false
#eval IO.println s!"A5: {case4.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.*@E) -> *i1 {
block0:
    v1.*i1 = gep v0 0.i64 0.i64;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.*@__enum_lowered_E_0) -> *i1 {
block0:
    v1.*i1 = gep v0 0.i64 0.i64;
    return v1;
}"#)]) != some true

/-! ### A6: Kept extract_value on @E -/

def case5 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.@E) -> i256 {
block0:
    v1.i256 = extract_value v0 1.i64;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.@__enum_lowered_E_0) -> i256 {
block0:
    v1.i256 = extract_value v0 1.i64;
    return v1;
}"#)])

#guard case5.1 == false
#eval IO.println s!"A6: {case5.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.@E) -> i256 {
block0:
    v1.i256 = extract_value v0 1.i64;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.@__enum_lowered_E_0) -> i256 {
block0:
    v1.i256 = extract_value v0 1.i64;
    return v1;
}"#)]) != some true

/-! ### A7: enum.make arg type mismatch (i256 for i8) -/

def case6 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @S = {@E};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
type @S = {@__enum_lowered_E_0};
"#
  [("f", r#"func private %f(v0.i256) -> @E {
block0:
    v1.@E = enum.make @E #A v0;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.i256) -> @__enum_lowered_E_0 {
block0:
    v10.i256 = zext v0 i256;
    v11.@__enum_lowered_E_0 = agg.make @__enum_lowered_E_0 0.i1 v10;
    return v11;
}"#)])

#guard case6.1 == false
#eval IO.println s!"A7: {case6.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @S = {@E};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
type @S = {@__enum_lowered_E_0};
"#
  [("f", r#"func private %f(v0.i256) -> @E {
block0:
    v1.@E = enum.make @E #A v0;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.i256) -> @__enum_lowered_E_0 {
block0:
    v10.i256 = zext v0 i256;
    v11.@__enum_lowered_E_0 = agg.make @__enum_lowered_E_0 0.i1 v10;
    return v11;
}"#)]) != some true

/-! ### A8: enum.tag operand is struct, not @E -/

def case7 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};

type @P = {i1, i256};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};

type @P = {i1, i256};
"#
  [("f", r#"func private %f(v0.@P) -> enumtag(@E) {
block0:
    v1.enumtag(@E) = enum.tag v0;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.@P) -> i1 {
block0:
    v10.i1 = extract_value v0 0.i64;
    return v10;
}"#)])

#guard case7.1 == false
#eval IO.println s!"A8: {case7.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};

type @P = {i1, i256};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};

type @P = {i1, i256};
"#
  [("f", r#"func private %f(v0.@P) -> enumtag(@E) {
block0:
    v1.enumtag(@E) = enum.tag v0;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.@P) -> i1 {
block0:
    v10.i1 = extract_value v0 0.i64;
    return v10;
}"#)]) != some true

/-! ### A9: enum.extract negative field index (-1.i256) -/

def case8 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.@E) -> i256 {
block0:
    v1.i256 = enum.extract v0 #A -1.i256;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.@__enum_lowered_E_0) -> i256 {
block0:
    v10.i256 = extract_value v0 1.i64;
    return v10;
}"#)])

#guard case8.1 == false
#eval IO.println s!"A9: {case8.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.@E) -> i256 {
block0:
    v1.i256 = enum.extract v0 #A -1.i256;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.@__enum_lowered_E_0) -> i256 {
block0:
    v10.i256 = extract_value v0 1.i64;
    return v10;
}"#)]) != some true

/-! ### A10: zero.@E in agg.make -/

def case9 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @S = {@E};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
type @S = {@__enum_lowered_E_0};
"#
  [("f", r#"func private %f() -> @S {
block0:
    v0.@S = agg.make @S zero.@E;
    return v0;
}"#)]
  [("f", r#"func private %f() -> @S {
block0:
    v0.@S = agg.make @S zero.@__enum_lowered_E_0;
    return v0;
}"#)])

#guard case9.1 == false
#eval IO.println s!"A10: {case9.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @S = {@E};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
type @S = {@__enum_lowered_E_0};
"#
  [("f", r#"func private %f() -> @S {
block0:
    v0.@S = agg.make @S zero.@E;
    return v0;
}"#)]
  [("f", r#"func private %f() -> @S {
block0:
    v0.@S = agg.make @S zero.@__enum_lowered_E_0;
    return v0;
}"#)]) != some true

/-! ### A11: out-of-range enumtag imm 5.enumtag(@E) -/

def case10 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f() -> enumtag(@E) {
block0:
    return 5.enumtag(@E);
}"#)]
  [("f", r#"func private %f() -> i1 {
block0:
    return 5.i1;
}"#)])

#guard case10.1 == false
#eval IO.println s!"A11: {case10.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f() -> enumtag(@E) {
block0:
    return 5.enumtag(@E);
}"#)]
  [("f", r#"func private %f() -> i1 {
block0:
    return 5.i1;
}"#)]) != some true

/-! ### A12a: Real Sonatina @RefOrNum ({i1, *i256}) -/

def case11 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @RefOrNum = enum {
    #Ref(objref<i256>),
    #Num(i64),
};
"# r#"
target = "evm-ethereum-osaka"
type @RefOrNum = enum {
    #Ref(objref<i256>),
    #Num(i64),
};
type @__enum_lowered_RefOrNum_0 = {i1, *i256};
"#
  [("f", r#"func private %f() {
block0:
    return;
}"#)]
  [("f", r#"func private %f() {
block0:
    return;
}"#)])

#guard case11.1 == true
#eval IO.println s!"A12a: {case11.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @RefOrNum = enum {
    #Ref(objref<i256>),
    #Num(i64),
};
"# r#"
target = "evm-ethereum-osaka"
type @RefOrNum = enum {
    #Ref(objref<i256>),
    #Num(i64),
};
type @__enum_lowered_RefOrNum_0 = {i1, *i256};
"#
  [("f", r#"func private %f() {
block0:
    return;
}"#)]
  [("f", r#"func private %f() {
block0:
    return;
}"#)]) == some true

/-! ### A12b: Fake/wrong @RefOrNum ({i1, i256}) -/

def case12 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @RefOrNum = enum {
    #Ref(objref<i256>),
    #Num(i64),
};
"# r#"
target = "evm-ethereum-osaka"
type @RefOrNum = enum {
    #Ref(objref<i256>),
    #Num(i64),
};
type @__enum_lowered_RefOrNum_0 = {i1, i256};
"#
  [("f", r#"func private %f() {
block0:
    return;
}"#)]
  [("f", r#"func private %f() {
block0:
    return;
}"#)])

#guard case12.1 == false
#eval IO.println s!"A12b: {case12.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @RefOrNum = enum {
    #Ref(objref<i256>),
    #Num(i64),
};
"# r#"
target = "evm-ethereum-osaka"
type @RefOrNum = enum {
    #Ref(objref<i256>),
    #Num(i64),
};
type @__enum_lowered_RefOrNum_0 = {i1, i256};
"#
  [("f", r#"func private %f() {
block0:
    return;
}"#)]
  [("f", r#"func private %f() {
block0:
    return;
}"#)]) != some true

/-! ### A13: br_table i8 scrutinee with enumtag keys -/

def case13 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.i8) {
block0:
    br_table v0 (0.enumtag(@E) block1) (1.enumtag(@E) block2);
block1:
    return;
block2:
    return;
}"#)]
  [("f", r#"func private %f(v0.i8) {
block0:
    br_table v0 (0.i1 block1) (1.i1 block2);
block1:
    return;
block2:
    return;
}"#)])

#guard case13.1 == true
#eval IO.println s!"A13: {case13.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.i8) {
block0:
    br_table v0 (0.enumtag(@E) block1) (1.enumtag(@E) block2);
block1:
    return;
block2:
    return;
}"#)]
  [("f", r#"func private %f(v0.i8) {
block0:
    br_table v0 (0.i1 block1) (1.i1 block2);
block1:
    return;
block2:
    return;
}"#)]) == some true

/-! ### A14: Kept agg.make with wrong field type (i256) -/

def case14 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};

type @S = {@E};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};

type @S = {@__enum_lowered_E_0};
"#
  [("f", r#"func private %f(v0.i256) -> @S {
block0:
    v1.@S = agg.make @S v0;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.i256) -> @S {
block0:
    v1.@S = agg.make @S v0;
    return v1;
}"#)])

#guard case14.1 == false
#eval IO.println s!"A14: {case14.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};

type @S = {@E};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};

type @S = {@__enum_lowered_E_0};
"#
  [("f", r#"func private %f(v0.i256) -> @S {
block0:
    v1.@S = agg.make @S v0;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.i256) -> @S {
block0:
    v1.@S = agg.make @S v0;
    return v1;
}"#)]) != some true

/-! ### CE-2: Interprocedural enum.proj -> callee materialize -/

def case15 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("read_raw", r#"func private %read_raw(v0.objref<i256>) -> i256 {
block0:
    v1.*i256 = obj.materialize.stack v0;
    v2.i256 = mload v1 i256;
    return v2;
}"#), ("f", r#"func private %f() -> i256 {
block0:
    v0.objref<@E> = obj.alloc @E;
    v1.@E = enum.make @E #A 42.i256;
    obj.store v0 v1;
    v2.@E = enum.make @E #B;
    obj.store v0 v2;
    v3.objref<i256> = enum.proj v0 #A 0.i256;
    v4.i256 = call %read_raw v3;
    return v4;
}"#)]
  [("read_raw", r#"func private %read_raw(v0.*i256) -> i256 {
block0:
    v2.i256 = mload v0 i256;
    return v2;
}"#), ("f", r#"func private %f() -> i256 {
block0:
    v0.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    v10.*i256 = gep v0 0.i64 1.i64;
    mstore v10 42.i256 i256;
    v11.*i1 = gep v0 0.i64 0.i64;
    mstore v11 0.i1 i1;
    v12.*i1 = gep v0 0.i64 0.i64;
    mstore v12 1.i1 i1;
    v13.*i256 = gep v0 0.i64 1.i64;
    v4.i256 = call %read_raw v13;
    return v4;
}"#)])

#guard case15.1 == true
#eval IO.println s!"CE-2: {case15.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("read_raw", r#"func private %read_raw(v0.objref<i256>) -> i256 {
block0:
    v1.*i256 = obj.materialize.stack v0;
    v2.i256 = mload v1 i256;
    return v2;
}"#), ("f", r#"func private %f() -> i256 {
block0:
    v0.objref<@E> = obj.alloc @E;
    v1.@E = enum.make @E #A 42.i256;
    obj.store v0 v1;
    v2.@E = enum.make @E #B;
    obj.store v0 v2;
    v3.objref<i256> = enum.proj v0 #A 0.i256;
    v4.i256 = call %read_raw v3;
    return v4;
}"#)]
  [("read_raw", r#"func private %read_raw(v0.*i256) -> i256 {
block0:
    v2.i256 = mload v0 i256;
    return v2;
}"#), ("f", r#"func private %f() -> i256 {
block0:
    v0.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    v10.*i256 = gep v0 0.i64 1.i64;
    mstore v10 42.i256 i256;
    v11.*i1 = gep v0 0.i64 0.i64;
    mstore v11 0.i1 i1;
    v12.*i1 = gep v0 0.i64 0.i64;
    mstore v12 1.i1 i1;
    v13.*i256 = gep v0 0.i64 1.i64;
    v4.i256 = call %read_raw v13;
    return v4;
}"#)]) == some true

/-! ### CE-3: Non-enum sibling of {@E, i256} materialized -/

def case16 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};

type @Pair = {@E, i256};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};

type @Pair = {@__enum_lowered_E_0, i256};
"#
  [("f", r#"func private %f() -> i256 {
block0:
    v0.objref<@Pair> = obj.alloc @Pair;
    v1.objref<@E> = obj.proj v0 0.i64;
    v2.@E = enum.make @E #A 42.i256;
    obj.store v1 v2;
    v3.@E = enum.make @E #B;
    obj.store v1 v3;
    v4.objref<i256> = obj.proj v0 1.i64;
    v5.*i256 = obj.materialize.stack v4;
    v6.i256 = sub v5 32.i256;
    v7.*i256 = int_to_ptr v6 *i256;
    v8.i256 = mload v7 i256;
    return v8;
}"#)]
  [("f", r#"func private %f() -> i256 {
block0:
    v0.*@Pair = alloca @Pair;
    v1.*@__enum_lowered_E_0 = gep v0 0.i64 0.i64;
    v10.*i256 = gep v1 0.i64 1.i64;
    mstore v10 42.i256 i256;
    v11.*i1 = gep v1 0.i64 0.i64;
    mstore v11 0.i1 i1;
    v12.*i1 = gep v1 0.i64 0.i64;
    mstore v12 1.i1 i1;
    v4.*i256 = gep v0 0.i64 1.i64;
    v6.i256 = sub v4 32.i256;
    v7.*i256 = int_to_ptr v6 *i256;
    v8.i256 = mload v7 i256;
    return v8;
}"#)])

#guard case16.1 == true
#eval IO.println s!"CE-3: {case16.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};

type @Pair = {@E, i256};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};

type @Pair = {@__enum_lowered_E_0, i256};
"#
  [("f", r#"func private %f() -> i256 {
block0:
    v0.objref<@Pair> = obj.alloc @Pair;
    v1.objref<@E> = obj.proj v0 0.i64;
    v2.@E = enum.make @E #A 42.i256;
    obj.store v1 v2;
    v3.@E = enum.make @E #B;
    obj.store v1 v3;
    v4.objref<i256> = obj.proj v0 1.i64;
    v5.*i256 = obj.materialize.stack v4;
    v6.i256 = sub v5 32.i256;
    v7.*i256 = int_to_ptr v6 *i256;
    v8.i256 = mload v7 i256;
    return v8;
}"#)]
  [("f", r#"func private %f() -> i256 {
block0:
    v0.*@Pair = alloca @Pair;
    v1.*@__enum_lowered_E_0 = gep v0 0.i64 0.i64;
    v10.*i256 = gep v1 0.i64 1.i64;
    mstore v10 42.i256 i256;
    v11.*i1 = gep v1 0.i64 0.i64;
    mstore v11 0.i1 i1;
    v12.*i1 = gep v1 0.i64 0.i64;
    mstore v12 1.i1 i1;
    v4.*i256 = gep v0 0.i64 1.i64;
    v6.i256 = sub v4 32.i256;
    v7.*i256 = int_to_ptr v6 *i256;
    v8.i256 = mload v7 i256;
    return v8;
}"#)]) == some true

/-! ### CE-4: ptr_to_int i256 -> folded #A/#B -> mload i8 -/

def case17 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f() -> i8 {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.objref<@E> = obj.alloc @E;
    v3.@E = enum.make @E #A v1;
    obj.store v2 v3;
    v4.@E = enum.make @E #B;
    obj.store v2 v4;
    v5.objref<i256> = enum.proj v2 #A 0.i256;
    v6.*i256 = obj.materialize.stack v5;
    v7.*i8 = bitcast v6 *i8;
    v8.i8 = mload v7 i8;
    return v8;
}"#)]
  [("f", r#"func private %f() -> i8 {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    v10.*i256 = gep v2 0.i64 1.i64;
    mstore v10 v1 i256;
    v11.*i1 = gep v2 0.i64 0.i64;
    mstore v11 0.i1 i1;
    v12.*i1 = gep v2 0.i64 0.i64;
    mstore v12 1.i1 i1;
    v13.*i256 = gep v2 0.i64 1.i64;
    v7.*i8 = bitcast v13 *i8;
    v8.i8 = mload v7 i8;
    return v8;
}"#)])

#guard case17.1 == true
#eval IO.println s!"CE-4: {case17.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f() -> i8 {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.objref<@E> = obj.alloc @E;
    v3.@E = enum.make @E #A v1;
    obj.store v2 v3;
    v4.@E = enum.make @E #B;
    obj.store v2 v4;
    v5.objref<i256> = enum.proj v2 #A 0.i256;
    v6.*i256 = obj.materialize.stack v5;
    v7.*i8 = bitcast v6 *i8;
    v8.i8 = mload v7 i8;
    return v8;
}"#)]
  [("f", r#"func private %f() -> i8 {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    v10.*i256 = gep v2 0.i64 1.i64;
    mstore v10 v1 i256;
    v11.*i1 = gep v2 0.i64 0.i64;
    mstore v11 0.i1 i1;
    v12.*i1 = gep v2 0.i64 0.i64;
    mstore v12 1.i1 i1;
    v13.*i256 = gep v2 0.i64 1.i64;
    v7.*i8 = bitcast v13 *i8;
    v8.i8 = mload v7 i8;
    return v8;
}"#)]) == some true

/-! ### M1: 0-word enum.proj refused -/

def case18 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @EZ = enum {
    #A([i64; 0], i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @EZ = enum {
    #A([i64; 0], i256),
    #B,
};
type @__enum_lowered_EZ_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.objref<@EZ>) -> objref<[i64; 0]> {
block0:
    v1.objref<[i64; 0]> = enum.proj v0 #A 0.i256;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.*@__enum_lowered_EZ_0) -> *[i64; 0] {
block0:
    v10.*[i64; 0] = bitcast v0 *[i64; 0];
    return v10;
}"#)])

#guard case18.1 == false
#eval IO.println s!"M1: {case18.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @EZ = enum {
    #A([i64; 0], i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @EZ = enum {
    #A([i64; 0], i256),
    #B,
};
type @__enum_lowered_EZ_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.objref<@EZ>) -> objref<[i64; 0]> {
block0:
    v1.objref<[i64; 0]> = enum.proj v0 #A 0.i256;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.*@__enum_lowered_EZ_0) -> *[i64; 0] {
block0:
    v10.*[i64; 0] = bitcast v0 *[i64; 0];
    return v10;
}"#)]) != some true

/-! ### M2: 1-arm br_table -> jump on non-scalar @E -/

def case19 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.@E) {
block0:
    br_table v0 (0.i1 block1);
block1:
    return;
}"#)]
  [("f", r#"func private %f(v0.@__enum_lowered_E_0) {
block0:
    jump block1;
block1:
    return;
}"#)])

#guard case19.1 == false
#eval IO.println s!"M2: {case19.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.@E) {
block0:
    br_table v0 (0.i1 block1);
block1:
    return;
}"#)]
  [("f", r#"func private %f(v0.@__enum_lowered_E_0) {
block0:
    jump block1;
block1:
    return;
}"#)]) != some true

/-! ### M3: Folded store drops payload mstore -/

def case20 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.objref<@E>, v1.i256) {
block0:
    v2.@E = enum.make @E #A v1;
    obj.store v0 v2;
    return;
}"#)]
  [("f", r#"func private %f(v0.*@__enum_lowered_E_0, v1.i256) {
block0:
    v10.*i1 = gep v0 0.i64 0.i64;
    mstore v10 0.i1 i1;
    return;
}"#)])

#guard case20.1 == false
#eval IO.println s!"M3: {case20.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.objref<@E>, v1.i256) {
block0:
    v2.@E = enum.make @E #A v1;
    obj.store v0 v2;
    return;
}"#)]
  [("f", r#"func private %f(v0.*@__enum_lowered_E_0, v1.i256) {
block0:
    v10.*i1 = gep v0 0.i64 0.i64;
    mstore v10 0.i1 i1;
    return;
}"#)]) != some true

/-! ### M4: enum.extract uses trunc instead of trunc_nuw -/

def case21 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @S = {@E};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
type @S = {@__enum_lowered_E_0};
"#
  [("f", r#"func private %f(v0.@E) -> i8 {
block0:
    v1.i8 = enum.extract v0 #A 0.i256;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.@__enum_lowered_E_0) -> i8 {
block0:
    v10.i256 = extract_value v0 1.i64;
    v11.i8 = trunc v10 i8;
    return v11;
}"#)])

#guard case21.1 == false
#eval IO.println s!"M4: {case21.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @S = {@E};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i8),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
type @S = {@__enum_lowered_E_0};
"#
  [("f", r#"func private %f(v0.@E) -> i8 {
block0:
    v1.i8 = enum.extract v0 #A 0.i256;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.@__enum_lowered_E_0) -> i8 {
block0:
    v10.i256 = extract_value v0 1.i64;
    v11.i8 = trunc v10 i8;
    return v11;
}"#)]) != some true

/-! ### M5: Fresh ID collides with input var v0 -/

def case22 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.@E) -> enumtag(@E) {
block0:
    v1.enumtag(@E) = enum.tag v0;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.@__enum_lowered_E_0) -> i1 {
block0:
    v0.i1 = extract_value v0 0.i64;
    return v0;
}"#)])

#guard case22.1 == false
#eval IO.println s!"M5: {case22.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.@E) -> enumtag(@E) {
block0:
    v1.enumtag(@E) = enum.tag v0;
    return v1;
}"#)]
  [("f", r#"func private %f(v0.@__enum_lowered_E_0) -> i1 {
block0:
    v0.i1 = extract_value v0 0.i64;
    return v0;
}"#)]) != some true

/-! ### P1: Valid 1-arm br_table over enumtag(@Single) -> jump -/

def case23 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @Single = enum {
    #Only,
};
"# r#"
target = "evm-ethereum-osaka"
type @Single = enum {
    #Only,
};
type @__enum_lowered_Single_0 = {i1};
"#
  [("f", r#"func private %f(v0.enumtag(@Single)) {
block0:
    br_table v0 (0.enumtag(@Single) block1);
block1:
    return;
}"#)]
  [("f", r#"func private %f(v0.i1) {
block0:
    jump block1;
block1:
    return;
}"#)])

#guard case23.1 == true
#eval IO.println s!"P1: {case23.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @Single = enum {
    #Only,
};
"# r#"
target = "evm-ethereum-osaka"
type @Single = enum {
    #Only,
};
type @__enum_lowered_Single_0 = {i1};
"#
  [("f", r#"func private %f(v0.enumtag(@Single)) {
block0:
    br_table v0 (0.enumtag(@Single) block1);
block1:
    return;
}"#)]
  [("f", r#"func private %f(v0.i1) {
block0:
    jump block1;
block1:
    return;
}"#)]) == some true

/-! ### A13b: promoted default over i8 scrutinee with i1 keys -/

def case24 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.i8) {
block0:
    br_table v0 (0.i1 block1) (1.i1 block2);
block1:
    return;
block2:
    return;
}"#)]
  [("f", r#"func private %f(v0.i8) {
block0:
    br_table v0 block2 (0.i1 block1);
block1:
    return;
block2:
    return;
}"#)])

#guard case24.1 == false
#eval IO.println s!"A13b: {case24.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.i8) {
block0:
    br_table v0 (0.i1 block1) (1.i1 block2);
block1:
    return;
block2:
    return;
}"#)]
  [("f", r#"func private %f(v0.i8) {
block0:
    br_table v0 block2 (0.i1 block1);
block1:
    return;
block2:
    return;
}"#)]) != some true

/-! ### A13c: promoted default over an i1 scrutinee with i1 keys -/

def case25 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.i1) {
block0:
    br_table v0 (0.i1 block1) (1.i1 block2);
block1:
    return;
block2:
    return;
}"#)]
  [("f", r#"func private %f(v0.i1) {
block0:
    br_table v0 block2 (0.i1 block1);
block1:
    return;
block2:
    return;
}"#)])

#guard case25.1 == true
#eval IO.println s!"A13c: {case25.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(i256),
    #B,
};
type @__enum_lowered_E_0 = {i1, i256};
"#
  [("f", r#"func private %f(v0.i1) {
block0:
    br_table v0 (0.i1 block1) (1.i1 block2);
block1:
    return;
block2:
    return;
}"#)]
  [("f", r#"func private %f(v0.i1) {
block0:
    br_table v0 block2 (0.i1 block1);
block1:
    return;
block2:
    return;
}"#)]) == some true

/-! ### X1a: obj.alloc of an enum with an objref payload, nothing else -/

def case26 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
type @__enum_lowered_E_0 = {i1, *i8};
"#
  [("f", r#"func private %f() {
block0:
    v0.objref<@E> = obj.alloc @E;
    return;
}"#)]
  [("f", r#"func private %f() {
block0:
    v0.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    return;
}"#)])

#guard case26.1 == true
#eval IO.println s!"X1a: {case26.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
type @__enum_lowered_E_0 = {i1, *i8};
"#
  [("f", r#"func private %f() {
block0:
    v0.objref<@E> = obj.alloc @E;
    return;
}"#)]
  [("f", r#"func private %f() {
block0:
    v0.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    return;
}"#)]) == some true

/-! ### X1b: a store of an enum with an objref payload -/

def case27 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
type @__enum_lowered_E_0 = {i1, *i8};
"#
  [("f", r#"func private %f() {
block0:
    v0.objref<@E> = obj.alloc @E;
    v1.@E = enum.make @E #B;
    obj.store v0 v1;
    return;
}"#)]
  [("f", r#"func private %f() {
block0:
    v0.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    v10.*i1 = gep v0 0.i64 0.i64;
    mstore v10 1.i1 i1;
    return;
}"#)])

#guard case27.1 == false
#eval IO.println s!"X1b: {case27.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
type @__enum_lowered_E_0 = {i1, *i8};
"#
  [("f", r#"func private %f() {
block0:
    v0.objref<@E> = obj.alloc @E;
    v1.@E = enum.make @E #B;
    obj.store v0 v1;
    return;
}"#)]
  [("f", r#"func private %f() {
block0:
    v0.*@__enum_lowered_E_0 = alloca @__enum_lowered_E_0;
    v10.*i1 = gep v0 0.i64 0.i64;
    mstore v10 1.i1 i1;
    return;
}"#)]) != some true

/-! ### X1c: a load of an enum with an objref payload -/

def case28 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
type @__enum_lowered_E_0 = {i1, *i8};
"#
  [("f", r#"func private %f(v0.objref<@E>) -> i1 {
block0:
    v1.@E = obj.load v0;
    v2.i1 = enum.is_variant v1 #B;
    return v2;
}"#)]
  [("f", r#"func private %f(v0.*@__enum_lowered_E_0) -> i1 {
block0:
    v1.@__enum_lowered_E_0 = mload v0 @__enum_lowered_E_0;
    v10.i1 = extract_value v1 0.i64;
    v11.i1 = eq v10 1.i1;
    return v11;
}"#)])

#guard case28.1 == false
#eval IO.println s!"X1c: {case28.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
"# r#"
target = "evm-ethereum-osaka"
type @E = enum {
    #A(objref<i8>),
    #B,
};
type @__enum_lowered_E_0 = {i1, *i8};
"#
  [("f", r#"func private %f(v0.objref<@E>) -> i1 {
block0:
    v1.@E = obj.load v0;
    v2.i1 = enum.is_variant v1 #B;
    return v2;
}"#)]
  [("f", r#"func private %f(v0.*@__enum_lowered_E_0) -> i1 {
block0:
    v1.@__enum_lowered_E_0 = mload v0 @__enum_lowered_E_0;
    v10.i1 = extract_value v1 0.i64;
    v11.i1 = eq v10 1.i1;
    return v11;
}"#)]) != some true

/-! ### X2a: a function that names a struct the pass leaves unlowered -/

def case29 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @S = {i256, objref<i256>};
"# r#"
target = "evm-ethereum-osaka"
type @S = {i256, objref<i256>};
"#
  [("f", r#"func private %f(v0.*@S) {
block0:
    return;
}"#)]
  [("f", r#"func private %f(v0.*@S) {
block0:
    return;
}"#)])

#guard case29.1 == false
#eval IO.println s!"X2a: {case29.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @S = {i256, objref<i256>};
"# r#"
target = "evm-ethereum-osaka"
type @S = {i256, objref<i256>};
"#
  [("f", r#"func private %f(v0.*@S) {
block0:
    return;
}"#)]
  [("f", r#"func private %f(v0.*@S) {
block0:
    return;
}"#)]) != some true

/-! ### X2b: a function that does not -/

def case30 : Bool × String := verdict (secOf r#"
target = "evm-ethereum-osaka"
type @S = {i256, objref<i256>};
"# r#"
target = "evm-ethereum-osaka"
type @S = {i256, objref<i256>};
"#
  [("f", r#"func private %f(v0.i256) {
block0:
    return;
}"#)]
  [("f", r#"func private %f(v0.i256) {
block0:
    return;
}"#)])

#guard case30.1 == true
#eval IO.println s!"X2b: {case30.2}"

#guard (viaUpdate r#"
target = "evm-ethereum-osaka"
type @S = {i256, objref<i256>};
"# r#"
target = "evm-ethereum-osaka"
type @S = {i256, objref<i256>};
"#
  [("f", r#"func private %f(v0.i256) {
block0:
    return;
}"#)]
  [("f", r#"func private %f(v0.i256) {
block0:
    return;
}"#)]) == some true

/-! ### X5: an `obj.alloc` of a type with no size is refused

At the fuel boundary the lowered type can have a size the input's has not (an input enum costs more fuel than its
lowered struct); the `obj.alloc` of the input has no step then.  A struct that holds itself has no size at any fuel. -/

#guard
  let cx : Cx := ⟨[("R", [.struct "R"])], [("R", [.struct "R"])], [], [], [], [], [], [], [], [], []⟩
  match cx.win ⟨[(0, .objRef (.struct "R"))], .objAlloc (.struct "R")⟩
      [⟨[(0, .ptr (.struct "R"))], .base (.alloca (.struct "R"))⟩] with
  | .error e => e == "an object allocated at a type with no size, or one the pass leaves unlowered"
  | .ok _ => false

#guard
  let cx : Cx := ⟨[("S", [.int 256])], [("S", [.int 256])], [], [], [], [], [], [], [], [], []⟩
  match cx.win ⟨[(0, .objRef (.struct "S"))], .objAlloc (.struct "S")⟩
      [⟨[(0, .ptr (.struct "S"))], .base (.alloca (.struct "S"))⟩] with
  | .ok (rest, ks) => rest.isEmpty && ks.isEmpty
  | .error _ => false

#guard
  let cx : Cx := ⟨[("S", [.int 256])], [("S", [.int 256])], [], [], ["S"], [], [], [], [], [], []⟩
  match cx.win ⟨[(0, .objRef (.struct "S"))], .objAlloc (.struct "S")⟩
      [⟨[(0, .ptr (.struct "S"))], .base (.alloca (.struct "S"))⟩] with
  | .error e => e == "an object allocated at a type with no size, or one the pass leaves unlowered"
  | .ok _ => false

/-! ### X6: an instruction on a reference to a type with no size is refused

`obj.proj`, `obj.index`, `enum.proj`, `enum.get_tag` and `enum.assert_variant_ref` check the type behind the reference
(`pteeOk`) before looking at the output: the declared `objref<P>` says nothing of `P`. -/

def cxR : Cx := ⟨[("R", [.struct "R"])], [("R", [.struct "R"])], [], [], [], [], [], [], [], [], []⟩

def pteeMsg : String := "an object instruction on a type with no size, or one the pass leaves unlowered"

def refusedPtee (s : HStmt) : Bool :=
  match cxR.win s [] with
  | .error e => e == pteeMsg
  | .ok _ => false

#guard refusedPtee ⟨[(1, .objRef (.int 256))], .objProj (.struct "R") (.var 0) [.imm 64 0]⟩
#guard refusedPtee ⟨[(1, .objRef (.struct "R"))], .objIndex (.array (.struct "R") 2) (.var 0) (.var 1)⟩
#guard refusedPtee ⟨[(1, .int 8)], .enumGetTag "E" (.var 0)⟩
#guard refusedPtee ⟨[(1, .objRef (.enum "E"))], .enumAssertVariantRef "E" (.var 0) 0⟩
#guard refusedPtee ⟨[(1, .objRef (.int 256))], .enumProj "E" (.var 0) 0 0⟩

-- A statement that names no pointee is not checked by it.
#guard !refusedPtee ⟨[(1, .int 256)], .base (.bin .add (.var 0) (.var 0))⟩

/-! ### X7: an `obj.store` at a type that is not a raw type is refused

The input's `obj.store` steps only at an `hType`; a type that holds an enum is stored by `objStoreV`.  `i7` is no `hType`
and no enum, but has a size and holds no reference: the one check refuses it. -/

def cxS : Cx := ⟨[], [], [], [], [], [], [(0, .objRef (.int 7)), (1, .int 7), (2, .objRef (.int 8)), (3, .int 8)],
  [], [], [], []⟩

#guard
  match cxS.win ⟨[], .objStore (.int 7) (.var 0) (.var 1)⟩ [⟨[], .base (.mstore (.var 0) (.var 1) (.int 7))⟩] with
  | .error e => e == "an object store at a type that is not a raw type (an enum is stored by objStoreV)"
  | .ok _ => false

#guard
  match cxS.win ⟨[], .objStore (.int 8) (.var 2) (.var 3)⟩ [⟨[], .base (.mstore (.var 2) (.var 3) (.int 8))⟩] with
  | .ok (rest, ks) => rest.isEmpty && ks.isEmpty
  | .error _ => false

/-! ### X8: an `obj.store` of a raw type written as `objStoreV` is refused

H requires a type that is no `hType` for `objStoreV`: at an `hType` the input has no step, and the output's `mstore` has. -/

#guard
  match cxS.win ⟨[], .objStoreV (.int 8) (.var 2) (.var 3)⟩ [⟨[], .base (.mstore (.var 2) (.var 3) (.int 8))⟩] with
  | .error e => e == "an object store of a type that is a raw type (obj.store, not objStoreV)"
  | .ok _ => false

/-! ### X9: a kept statement is checked for the types it names

The declarations give the types of the results and of the operands, not those of an `mload`, a `gep` or an `agg.make`:
a type the pass leaves unlowered (`dead`), a `gep` whose path continues through a scalar, an `agg.make` of an aggregate
that holds an enum the pass does not lower. -/

def cxK : Cx :=
  ⟨[("D", [.int 256]), ("S", [.int 256])], [("D", [.int 256]), ("S", [.int 256])], [], [], ["D"], [],
    [(0, .ptr (.struct "D")), (2, .ptr (.struct "S"))], [], [], [], []⟩

#guard
  let s : HStmt := ⟨[(1, .int 256)], .base (.mload (.var 0) (.struct "D"))⟩
  match cxK.win s [lowerStmt [] [] s] with
  | .error e => e == "a kept statement names a type the pass leaves unlowered, or a gep whose path leaves the aggregates"
  | .ok _ => false

#guard
  let s : HStmt := ⟨[(3, .ptr (.int 256))], .gep (.ptr (.struct "S")) (.var 2) [.imm 64 0, .imm 64 0, .imm 64 0]⟩
  match cxK.win s [lowerStmt [] [] s] with
  | .error e => e == "a kept statement names a type the pass leaves unlowered, or a gep whose path leaves the aggregates"
  | .ok _ => false

#guard
  let s : HStmt := ⟨[(3, .ptr (.int 256))], .gep (.ptr (.struct "S")) (.var 2) [.imm 64 0, .imm 64 0]⟩
  match cxK.win s [lowerStmt [] [] s] with
  | .ok (rest, ks) => rest.isEmpty && ks.isEmpty
  | .error _ => false

def cxM : Cx :=
  ⟨enumDecl "E" [("a", [.int 256]), ("b", [])] ++ [("W", [.enum "E"])], [], [], [], [], [],
    [(0, .enum "E")], [], [], [], []⟩

#guard
  let s : HStmt := ⟨[(1, .struct "W")], .aggMake (.struct "W") [.op (.var 0)]⟩
  match cxM.win s [lowerStmt [] [] s] with
  | .error e => e == "an agg.make of a type that names an enum or a struct the pass leaves unlowered"
  | .ok _ => false

/-! ### X10: a kept `const.load` is refused

`obj_lower` runs after `const_data`: no constant-data instruction is left, and the checker looks into none. -/

#guard
  let s : HStmt := ⟨[(1, .int 256)], .constLoad (.int 256) (.var 0)⟩
  let cx : Cx := ⟨[], [], [], [], [], [], [(0, .int 256)], [], [], [], []⟩
  match cx.win s [lowerStmt [] [] s] with
  | .error e => e == "a reference or an enum in an instruction the pass does not lower"
  | .ok _ => false

/-! ### X11: a folded store of an enum is refused if the enum is not live or no value type

`objStoreV` steps only at a value type; the layout of a type with a dead struct is no layout of the table. -/

def leK (F : Ty) : LoweredEnum := ⟨"E", "E.l", 1, [(0, .int 256)], [[(0, F)]]⟩

def cxF (F : Ty) (dead : List String) : Cx :=
  ⟨enumDecl "E" [("a", [F])] ++ [("D", [.int 256])], [], [("E", "E.l")], [leK F], dead, [],
    [(0, .objRef (.enum "E")), (1, F), (2, .enum "E")], [], [], [], []⟩

def foldS : HStmt := ⟨[(2, .enum "E")], .enumMake "E" 0 [.op (.var 1)]⟩
def foldS₂ : HStmt := ⟨[], .objStoreV (.enum "E") (.var 0) (.var 2)⟩

#guard
  match (cxF (.int 7) []).winFold foldS foldS₂ [] with
  | .error e => e == "a folded store of an enum the pass leaves unlowered, or that is no value type"
  | .ok _ => false

#guard
  match (cxF (.struct "D") ["D"]).winFold foldS foldS₂ [] with
  | .error e => e == "a folded store of an enum the pass leaves unlowered, or that is no value type"
  | .ok _ => false

/-! ### X12: two fields of a variant at nodes where one is above the other are refused

`fieldPathsOk` (`leOf` checks it): the fields' words are distinct, so a node holds the words of one field. A layout whose
first field is a struct and whose second is the struct's second word has the second's path below the first's; a struct field spread over
two parts is written child by child, and its children's paths count (the second field is below the first child). -/

def structsP : List (String × List Ty) := [("L", [.int 1, .struct "P"]), ("P", [.int 256, .int 256])]

def leP (fields : List (List (Nat × Ty))) : LoweredEnum := ⟨"E", "L", 1, [(0, .struct "P")], fields⟩

#guard !fieldPathsOk structsP (leP [[(0, .struct "P"), (1, .int 256)]])
#guard fieldPathsOk structsP (leP [[(0, .int 256), (1, .int 256)]])
#guard fieldPathsOk structsP (leP [[(0, .struct "P")], [(0, .int 256)]])

def structsQ : List (String × List Ty) :=
  [("L", [.int 1, .struct "P", .int 256]), ("P", [.int 256, .int 256]), ("Q", [.struct "P", .int 256])]

def leQ (fields : List (List (Nat × Ty))) : LoweredEnum := ⟨"E", "L", 1, [(0, .struct "P"), (2, .int 256)], fields⟩

#guard fieldPathsOk structsQ (leQ [[(0, .struct "Q")]])
#guard !fieldPathsOk structsQ (leQ [[(0, .struct "Q"), (1, .int 256)]])

end Fe.Sonatina.Stage3.Place.ObjLower.Tests
