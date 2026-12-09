import Fe.Sonatina.Cfg.DefinedH
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Cfg.Scope
import Fe.Sonatina.Cfg.StaticRef

/-!
# Dead code elimination on H: the check (`s3/adceh`)

Sonatina's `AdceSolver` (`optim/adce.rs`) deletes the instructions and phis no live root uses.
`checkFuncS structs globals syms f f'` accepts an output `f'` that is the input `f` with dead
statements and dead phis removed, and nothing else (`checkFunc` is `checkFuncS` with no `syms`):

* the same name, parameters, return types and block ids in the same order, and the same
  terminators (a pass that also removes blocks or retargets branches is not this check);
* each block's phis are a subsequence of the input's, and each block's statements are a
  subsequence of the input's (`mergeOk`: a statement the output has is the input's next one, equal;
  a statement the output lacks is removed);
* every removed statement is `rmInstS` (below), every removed phi is `rmPhi`, and no value a removed
  statement or phi defines is named anywhere in `f'`, as a definition or as an operand;
* the input passes `hPre` (`Cfg/DefinedH.lean`): the dominator tree validates and the function is in
  strict SSA form over it.

**What is removable.**  The proof (`Cfg/AdceHSim.lean`) runs the input through each removed
statement: it must give values that bind in the same state, or end the run in `ub`.  `ub` and
`exhausted` of the input excuse anything the output does (`Rel.ref`, `OutRefines`), so a removed
statement may be `ub` (the pilot `Cfg/MiniAdce.lean` removes `trunc_nuw`, which is).  What it must
not be is stuck (no derivation: the input has no run, the output's is not matched), an `exit` (a
trap, a static-context violation: the input ends in an outcome the output does not reach), `diverge`,
or a change of the state (the output's state must equal the input's).  So per instruction
(`rmInstS`, with the reason a proof needs each condition):

* `agg.make T a₀ …`: the type has fields, is a type of H (`Ty.hType`) or of values (`Ty.vType`, an enum
  among its leaves, before `obj_lower`), one operand per field, each
  declared at its field's type (a variable), an immediate that fits it, or a `zero.F` of an
  aggregate type `F`; the one result is declared at `T`.  Then the instruction is never stuck and
  its result fits.  No state change, no `ub`.
* `extract_value a k` (constant index): `a` is declared at a struct or array type with a field `k`,
  the result is declared at the field's type.  Never stuck; no `ub`.
* `mload a T`: `a` is declared at a value type, `T` a type of H, the result declared at `T`.  Never
  stuck; `ub` when the address is out of range (excused).
* `gep` of a base declared at a value type, along a path H defines whatever the variable indices hold
  (an immediate through a struct, a scalar through a pointer or an array), the result declared at a
  pointer or `i256`.  Never stuck.
* the pure scalar instructions (`Cfg/AdceHOps.lean`): a binary operation other than a generic
  division, on two scalars of one width (`exp`, `byte`, `signextend` only at 256 bits), a comparison,
  `is_zero`, `not`, `neg`, `bswap`, a cast, `trunc_nuw` (which is `ub` past its width, and of a pointer to a narrow type), `select`,
  `black_box`, an overflow operation, and an overflowing division (`evm_udivo`, `evm_sdivo`: the quotient
  `evm_udiv`/`evm_sdiv` gives, below the width, and an `i1`); each needs its operands to be scalars that fit their
  declared types and its results declared at the width they have.
* `sym_addr n` of a symbol `n` in `syms`, the symbols the check is told the context declares (at an
  address that fits a word: `HSection.declared` is the list for a section), with the one result
  declared at `i256`.  Then the instruction gives that address and is never stuck; no state change,
  no `ub`.  A symbol the context lacks is stuck, so `checkFunc` (no `syms`) refuses every `sym_addr`.
* the statements of objects (the IR before `obj_lower`; E1, `s4/passes/E1-LIST.md`): `obj.proj` and
  `obj.index` of a scalar base (an object reference is a pointer or a word), along a path H defines whatever
  the variable indices hold, to a pointer, an object reference or `i256` (an index out of an array's bounds
  gives a word, no `ub`); `obj.load` of a type of H, or of a type of values with a size other than `0`, with
  its result declared at it (`ub` where the read fails, excused).
* the statements of enums (E1): `enum.make` of a variant the table declares, its tag within its width, its
  fields fitting the variant's, to the enum; `enum.tag`, `enum.is_variant` and `enum.extract` (`ub` at another
  variant) of a value declared at an enum, to the tag's width, an `i1` and the field's type; `enum.proj` (an
  address, as `obj.proj`), `enum.assert_variant_ref` (the reference itself, `ub` at an unreadable or another
  tag) and `enum.get_tag` (`ub` at an unreadable tag) of a reference.
* `const.load T x` of a static reference `x` (`FoldRules.SRInv`, the table `SccpLoad.refsOf` of `f`: `x` holds `cref T g path` whenever
  it holds anything), `T` constant data, of a global the module has, whose initializer the path follows to a leaf of type `T` that
  has a value (`ginitToVal`), or past an array's end (`ub`, excused), with the one result declared at `T` (`constLoadOk`).  Not in
  `rmInstS`: the proof needs `SRInv` at the statement, which `AdceHSim` carries beside `PointInv`.
* a phi whose every incoming operand has the phi's type.

Everything else is rejected, each for its reason (`whyInst`): the instruction may be stuck given the
types the check can see (a generic division, an operand of another width), may exit (`clz` before
Osaka, the EVM operations), may diverge, or changes the state (a store, `memzero`, `alloca`,
`evm_malloc`, `obj.alloc`, a call).  Which of them the corpus needs is in `s3/adceh/HANDOFF.md`.

**What the proof uses of `hPre f`.**  The input's operands are bound at a removed statement and fit
their declared types (`DefinedH.stmt_uses`); a removed phi's operand from the predecessor evaluates
(`DefinedH.phi_operand`).  A kept statement never reads a removed value: that is not used by the
proof (a read of an unbound value is stuck, and a stuck output has no run to match), it is the
`fresh` check, which keeps the output a function of H a later check accepts.
-/

namespace Fe.Sonatina.Cfg.AdceH

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

/-! ## Subsequences with removable elements -/

/-- `out` is `inp` with removable elements removed: each element of `out` comes after a (possibly
    empty) run of removed elements of `inp`, and the removed elements after the last one end `inp`. -/
inductive Merge {α : Type} (rm : α → Prop) : List α → List α → Prop
  | last {ds : List α} : (∀ d ∈ ds, rm d) → Merge rm [] ds
  | cons {ds : List α} {a : α} {out inp : List α} :
      (∀ d ∈ ds, rm d) → Merge rm out inp → Merge rm (a :: out) (ds ++ a :: inp)

/-- The check of `Merge`, the input first: an element the output has is the input's next one; an
    input element that is not is removed, if `rm` allows. -/
def mergeOk {α : Type} [DecidableEq α] (rm : α → Bool) : List α → List α → Bool
  | [], [] => true
  | [], _ :: _ => false
  | a :: inp, [] => rm a && mergeOk rm inp []
  | a :: inp, o :: out =>
    if a = o then mergeOk rm inp out else rm a && mergeOk rm inp (o :: out)

theorem mergeOk_spec {α : Type} [DecidableEq α] {rm : α → Bool} :
    ∀ {inp out : List α}, mergeOk rm inp out = true → Merge (fun a => rm a = true) out inp
  | [], [], _ => .last (ds := []) (fun _ h => nomatch h)
  | [], _ :: _, h => by simp [mergeOk] at h
  | a :: inp, [], h => by
    simp only [mergeOk, Bool.and_eq_true] at h
    cases mergeOk_spec h.2 with
    | last hds =>
      exact .last (fun d hd => by
        rcases List.mem_cons.mp hd with rfl | hd
        · exact h.1
        · exact hds d hd)
  | a :: inp, o :: out, h => by
    simp only [mergeOk] at h
    split at h
    · next hao =>
      subst hao
      exact .cons (ds := []) (fun _ h => nomatch h) (mergeOk_spec h)
    · simp only [Bool.and_eq_true] at h
      cases mergeOk_spec h.2 with
      | cons hds hm =>
        exact .cons (fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd
          · exact h.1
          · exact hds d hd) hm

/-- The first reason `mergeOk` rejects, if it does: the input element `a` is neither the
    output's next nor removable (`why a`), or the output has an element the input lacks. -/
def mergeWhy {α : Type} [DecidableEq α] (rm : α → Bool) (why : α → String) :
    List α → List α → Option String
  | [], [] => none
  | [], _ :: _ => some "the output has an element the input lacks, or in another order"
  | a :: inp, [] => if rm a then mergeWhy rm why inp [] else some (why a)
  | a :: inp, o :: out =>
    if a = o then mergeWhy rm why inp out
    else if rm a then mergeWhy rm why inp (o :: out) else some (why a)

/-! ## Types of operands -/

/-- The type an operand has: a variable's declared type, `iN` for an `N`-bit immediate. -/
def opTy (decls : List (Nat × Ty)) : Operand → Option Ty
  | .var x => decls.lookup x
  | .imm bits _ => some (.int bits)

/-- The operand has a value type (an integer of a Sonatina width or a pointer), so it evaluates to
    a scalar. -/
def scalarOp (decls : List (Nat × Ty)) (o : Operand) : Bool := (opTy decls o).any Ty.value

/-- An `agg.make` field, or a phi's operand, fits the type `τ`: a variable is declared at `τ`, an
    immediate fits it, and `zero.F` is `F = τ`, an aggregate type (no word, no object reference) with a zero. -/
def argOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) : AggArg → Bool
  | .op (.var x) => decide (decls.lookup x = some τ)
  | .op (.imm b v) => (H.Val.int b v).fitsIn structs τ
  | .zero t => decide (t = τ) && !Ty.value t && !Ty.isObjRef t && (H.Val.zeroOf structs sizeFuel t).isSome

/-- A `gep` result is a pointer or a word: a pointer or a word fits it. -/
def gepDst (τ : Ty) : Bool := match τ with
  | .ptr _ => true
  | .int n => n == 256
  | _ => false

/-! ## Removable instructions -/

/-- An `agg.make ty args` with one result declared at `ty`: `ty` is a struct or array type of H or of
    values (an enum among its leaves), one field operand for each field, each fitting its field's type. -/
def aggMakeOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ ty : Ty)
    (args : List AggArg) : Bool :=
  match ty.fieldTys structs with
  | some tys => decide (τ = ty) && (Ty.hType structs sizeFuel ty || Ty.vType structs sizeFuel ty) &&
      args.length == tys.length &&
      (args.zip tys).all fun p => argOk structs decls p.2 p.1
  | none => false

/-- An `extract_value a k` of the field `k` of an aggregate declared at a struct or array type,
    with one result declared at the field's type. -/
def extractOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty)
    (a : Operand) (k : Nat) : Bool :=
  match (opTy decls a).bind (·.fieldTys structs) with
  | some tys => decide (tys[k]? = some τ)
  | none => false

/-- An `mload a ty` of a scalar address, of a type of H, with one result declared at `ty`. -/
def mloadOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ ty : Ty)
    (a : Operand) : Bool :=
  scalarOp decls a && decide (τ = ty) && Ty.hType structs sizeFuel ty

/-- An immediate fits its width: it evaluates to an integer of its own type. -/
def immOk : Operand → Bool
  | .imm b v => decide (v < 2 ^ b)
  | .var _ => true

/-- The operand has a value type (an integer of a Sonatina width, or a pointer) and, if it is an
    immediate, fits it: it evaluates to a scalar that fits its type. -/
def valOp (decls : List (Nat × Ty)) (o : Operand) : Bool := (opTy decls o).any Ty.value && immOk o

/-- The width of an operand's type. -/
def opBits (decls : List (Nat × Ty)) (o : Operand) : Option Nat := (opTy decls o).map Ty.bits

/-- The path of a `gep` through the type `ty` is one H defines whatever its variable indices hold: an index
    through a pointer or an array is any scalar of a value type (it is multiplied by the element's size,
    which `sizeOf` gives), an index through a struct is an immediate that names a field (`gepOffset` reads
    the field from the index's word, and is stuck past the last one). -/
def gepPathOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) :
    Ty → List Operand → Bool
  | _, [] => true
  | .ptr elem, i :: rest | .array elem _, i :: rest =>
    valOp decls i && (H.sizeOf structs H.sizeFuel elem).isSome && gepPathOk structs decls elem rest
  | .struct name, .imm _ k :: rest =>
    match structs.lookup name with
    | some fields =>
      match fields[k]? with
      | some field =>
        ((fields.take k).foldlM (fun acc t => (acc + ·) <$> H.sizeOf structs H.sizeFuel t) 0).isSome &&
          gepPathOk structs decls field rest
      | none => false
    | none => false
  | _, _ => false

/-- A `gep` of a scalar base, along a path H defines whatever its variable indices hold, to a pointer
    or a word. -/
def gepOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ pt : Ty)
    (base : Operand) (idxs : List Operand) : Bool :=
  scalarOp decls base && gepDst τ && gepPathOk structs decls (.ptr pt) idxs

/-- An integer of `n` bits fits the declared type `τ`: `τ = iN`, or a pointer if `n = 256`. -/
def dstInt (τ : Ty) (n : Nat) : Bool :=
  decide (τ = .int n) || (n == 256 && match τ with | .ptr _ => true | _ => false)

/-- The EVM's `exp`, `byte` and `signextend` compute on words. -/
def wideOp : BinOp → Bool
  | .evmExp | .evmByte | .evmSignExtend => true
  | _ => false

/-- A binary operation (not a generic division, which is stuck) on two scalars of one width, to a
    result of that width.  The EVM's `exp`, `byte` and `signextend` compute on words: their result
    fits a narrower integer only by luck, so only at 256 bits. -/
def binOk (decls : List (Nat × Ty)) (τ : Ty) (op : BinOp) (a b : Operand) : Bool :=
  !op.generic && valOp decls a && valOp decls b && opBits decls a == opBits decls b &&
    match opBits decls a with
    | some n => dstInt τ n &&
        (n == 256 || !wideOp op)
    | none => false

/-- A comparison of two scalars of one width, to an `i1`. -/
def cmpOk (decls : List (Nat × Ty)) (τ : Ty) (a b : Operand) : Bool :=
  valOp decls a && valOp decls b && opBits decls a == opBits decls b && decide (τ = .int 1)

/-- `iszero` of a scalar, to an `i1`. -/
def isZeroOk (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) : Bool :=
  valOp decls a && decide (τ = .int 1)

/-- `not`, `neg` and `bswap` of a scalar, to an integer of its width. -/
def unOk (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) : Bool :=
  valOp decls a && match opBits decls a with
    | some n => dstInt τ n
    | none => false

/-- A cast of a scalar to a value type, with one result declared at it. -/
def castOk (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) (ty : Ty) : Bool :=
  valOp decls a && Ty.value ty && decide (τ = ty)

/-- `trunc_nuw` of a scalar to an integer value type. -/
def truncOk (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) (ty : Ty) : Bool :=
  valOp decls a && Ty.value ty && decide (τ = ty) && (ty matches .int _)

/-- `select` and `black_box` of values of the declared type: the result is one of them. -/
def selectOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty)
    (c a b : Operand) : Bool :=
  valOp decls c && Ty.value τ && argOk structs decls τ (.op a) && argOk structs decls τ (.op b)

def blackBoxOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty)
    (a : Operand) : Bool :=
  Ty.value τ && argOk structs decls τ (.op a)

/-- An overflow operation, or an overflowing division, on two scalars of one width: a result of that width and an `i1`. -/
def ovfOk (decls : List (Nat × Ty)) (τ₁ τ₂ : Ty) (a b : Operand) : Bool :=
  valOp decls a && valOp decls b && opBits decls a == opBits decls b && decide (τ₂ = .int 1) &&
    match opBits decls a with
    | some n => decide (τ₁ = .int n)
    | none => false

/-- The EVM operations whose run reads the execution environment or the world, or computes a word
    from its operands, and gives one word: `Fe.EVM`'s definition of each is a `read` or a `get` and a
    `return`, so the run leaves the world as it is, does not exit and ends (the model counts no gas and
    keeps no access list or substate: nothing warms).  Not `gas` (it takes the next entry of the feed:
    the world changes, and an empty feed diverges), nor a store, a copy, a log, a call or a creation. -/
def evmReadOp : EvmOp → Bool
  | .address | .origin | .caller | .callValue | .calldataSize | .codeSize | .gasPrice
  | .returnDataSize | .coinbase | .timestamp | .number | .prevRandao | .gasLimit | .chainId
  | .selfBalance | .baseFee | .blobBaseFee | .balance | .calldataLoad | .extCodeSize | .extCodeHash
  | .blockHash | .blobHash | .codeLoad | .sload | .tload | .addMod | .mulMod => true
  | _ => false

/-- A removable EVM operation: a read of the context or the world, a computation, or a read of
    memory (`mload`, `keccak256`: `ub` out of a block, which excuses); scalar operands, as many as
    the operation takes, one result declared at a word. -/
def evmOk (decls : List (Nat × Ty)) (τ : Ty) (eop : EvmOp) (args : List Operand) : Bool :=
  (evmReadOp eop || decide (eop = .mload) || decide (eop = .keccak256)) &&
    eop.arity.map (·.1) == some args.length && args.all (valOp decls) && dstInt τ 256

/-- The hash of the words of scalar operands: one word, no state change. -/
def keccakWordsOk (decls : List (Nat × Ty)) (τ : Ty) (ws : List Operand) : Bool :=
  ws.all (valOp decls) && dstInt τ 256

/-- A `const.ref` of a global of the module whose type is `ty`, which is constant data (`stepInst` is
    stuck at an unknown global, one of another type, and at a type that is not constant data), with one result
    declared at `constref<ty>`, the type of the reference it gives. -/
def constRefOk (structs : List (String × List Ty)) (globals : List HGlobal) (τ ty : Ty) (g : String) :
    Bool :=
  decide (τ = .constRef ty) && (globals.find? (·.name == g)).any (·.ty == ty) &&
    Ty.constData structs sizeFuel ty

/-- An index that is an immediate, non-negative as `const.proj` reads it. -/
def projIdx : Operand → Option Nat
  | .imm b v => if v < 2 ^ (b - 1) then some v else none
  | .var _ => none

/-- A `const.proj` of a base declared at `constref<baseTy>`, through immediate non-negative field indices
    that `constProjTy` follows, with one result declared at the reference to the field's type. -/
def constProjOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ baseTy : Ty)
    (base : Operand) (idxs : List Operand) : Bool :=
  decide (opTy decls base = some (.constRef baseTy)) &&
    match idxs.mapM projIdx with
    | some ks => !ks.isEmpty && match constProjTy structs baseTy ks with
      | some fty => decide (τ = .constRef fty)
      | none => false
    | none => false

/-- A `const.index` of a base declared at `constref<[elem; n]>` by a scalar of a value type, with one result
    declared at `constref<elem>`. -/
def constIndexOk (decls : List (Nat × Ty)) (τ baseTy : Ty) (base idx : Operand) : Bool :=
  decide (opTy decls base = some (.constRef baseTy)) && valOp decls idx &&
    match baseTy with
    | .array elem _ => decide (τ = .constRef elem)
    | _ => false

/-- A dead `const.load T x` of a static reference `x` of the table `S` (`FoldRules.SRInv`: `x` holds `cref T g path` whenever it holds
    anything; `stepInst` is stuck at any other reference), `T` constant data (stuck otherwise), of a global the module has (stuck
    otherwise), whose initializer the path follows to a leaf of type `T` with a value (`.ok`: the value fits `T`,
    `ConstData.ginitToVal_fitsIn`), or past an array's end (`.oob`: the load is `ub`, which excuses the output); with one result declared
    at `T`.  A path the initializer does not follow (`.invalid`) is stuck and refused. -/
def constLoadOk (structs : List (String × List Ty)) (globals : List HGlobal) (S : List FoldRules.SEntry) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, τ)], .constLoad ty (.var x) =>
    decide (τ = ty) && Ty.constData structs sizeFuel ty && match S.find? (·.x == x) with
    | some q => decide (q.r.ty = ty) && match globals.find? (·.name == q.r.g) with
      | some gl => match H.evalConstPath structs gl.ty gl.init q.r.path with
        | .ok leafTy init => decide (leafTy = ty) && (H.ginitToVal structs sizeFuel ty init).isSome
        | .oob => true
        | .invalid => false
      | none => false
    | none => false
  | _, _ => false

/-! ## Objects (the IR before `obj_lower`) -/

/-- A type whose values are the pointers and the words: a pointer, an object reference or `i256`. -/
def refDst (τ : Ty) : Bool :=
  match τ with
  | .ptr _ | .objRef _ => true
  | .int n => n == 256
  | _ => false

/-- The operand has a value type or an object reference type: it evaluates to a scalar. -/
def objOp (decls : List (Nat × Ty)) (o : Operand) : Bool :=
  (opTy decls o).any fun t => Ty.value t || Ty.isObjRef t

/-- An `obj.proj` of a scalar base, along the path `gepPathOk` accepts from `*baseTy` after the reference's own
    leading `0`, with one result declared at a pointer, an object reference or a word. -/
def objProjOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ baseTy : Ty) (base : Operand)
    (idxs : List Operand) : Bool :=
  objOp decls base && refDst τ && gepPathOk structs decls (.ptr baseTy) (.imm 256 0 :: idxs)

/-- An `obj.index` of a scalar base into an array, by a scalar index (in bounds or not: no `ub`), with one result
    declared at a pointer, an object reference or a word. -/
def objIndexOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ baseTy : Ty) (base idx : Operand) :
    Bool :=
  objOp decls base && refDst τ && (baseTy matches .array _ _) &&
    gepPathOk structs decls (.ptr baseTy) [.imm 256 0, idx]

/-- An `obj.load` of a scalar reference, of a type of H or of a type of values that has a size other than `0`, with
    one result declared at it. -/
def objLoadOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ ty : Ty) (obj : Operand) : Bool :=
  objOp decls obj && decide (τ = ty) &&
    (Ty.hType structs sizeFuel ty || Ty.vType structs sizeFuel ty && (H.sizeOf structs sizeFuel ty).any (· != 0))

/-! ## Enums (the IR before `obj_lower`) -/

/-- An `enum.make` of the variant `variant` of the enum `name`: the tag fits its width, one field operand for each field
    of the variant, each fitting its type, and one result declared at the enum. -/
def enumMakeOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (name : String) (variant : Nat)
    (args : List AggArg) : Bool :=
  decide (τ = .enum name) && match enumEntry structs name, structs.lookup (variantName name variant) with
    | some (tb, vs), some tys => decide (variant < vs.length) && decide (variant < 2 ^ tb) &&
        args.length == tys.length && (args.zip tys).all fun p => argOk structs decls p.2 p.1
    | _, _ => false

/-- An `enum.tag` of a value declared at an enum, with one result declared at the width of its tags. -/
def enumTagOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) : Bool :=
  match opTy decls a with
  | some (.enum name) => (enumEntry structs name).any fun e => decide (τ = .int e.1)
  | _ => false

/-- An `enum.is_variant` of a value declared at an enum, with one result declared `i1`. -/
def enumIsVariantOk (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) : Bool :=
  match opTy decls a with
  | some (.enum _) => decide (τ = .int 1)
  | _ => false

/-- An `enum.extract` of the field `k` of the variant `variant` of a value declared at an enum (`ub` at another variant),
    with one result declared at the field's type. -/
def enumExtractOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (a : Operand)
    (variant k : Nat) : Bool :=
  match opTy decls a with
  | some (.enum name) => match structs.lookup (variantName name variant) with
    | some tys => decide (tys[k]? = some τ)
    | none => false
  | _ => false

/-- An `enum.proj` of a scalar reference along a field H places, with one result declared at a pointer, an object
    reference or a word. -/
def enumProjOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (name : String) (obj : Operand)
    (variant k : Nat) : Bool :=
  objOp decls obj && refDst τ && (enumFieldOffset structs (H.sizeOf structs H.sizeFuel) name variant k).isSome

/-- An `enum.assert_variant_ref` of an enum the table declares (`ub` at an unreadable or another tag; else the
    reference itself), of an operand declared at a pointer, an object reference or a word, with one result declared at
    one of them. -/
def enumAssertRefOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (name : String)
    (obj : Operand) : Bool :=
  (opTy decls obj).any refDst && immOk obj && refDst τ && (enumEntry structs name).isSome

/-- An `enum.get_tag` of an enum the table declares (`ub` at an unreadable tag), of a scalar reference, with one result
    declared at the width of its tags. -/
def enumGetTagOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (name : String)
    (obj : Operand) : Bool :=
  objOp decls obj && (enumEntry structs name).any fun e => decide (τ = .int e.1)

/-- The statement is removable: it is never stuck at operands that evaluate to values of their
    declared types, never exits, diverges or changes the state, and its values fit their declared
    types.  It may be `ub` (excused).  `syms` are the symbols the context declares (at an address
    that fits a word), which the soundness proof is given (`SymsDeclared`): a `sym_addr` of one is
    removable, of another it is stuck.  The general alternative to a list of names is a
    client-justified removal, the same gap as the vault issue
    `fe-equivm-proofs-adce-h-refuses-pure-evm-reads`; a dead `const.load` is removed so, under the
    invariant of the static references (`constLoadOk`, beside `rmInstS`). -/
def rmInstS (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (decls : List (Nat × Ty)) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, τ)], .aggMake ty args => aggMakeOk structs decls τ ty args
  | [(_, τ)], .extractConst a k => extractOk structs decls τ a k
  | [(_, τ)], .base (.mload a ty) => mloadOk structs decls τ ty a
  | [(_, τ)], .gep (.ptr pt) base idxs => gepOk structs decls τ pt base idxs
  | [(_, τ)], .truncNuw a ty => truncOk decls τ a ty
  | [(_, τ)], .base (.bin op a b) => binOk decls τ op a b
  | [(_, τ)], .base (.cmp _ a b) => cmpOk decls τ a b
  | [(_, τ)], .base (.isZero a) => isZeroOk decls τ a
  | [(_, τ)], .base (.not a) | [(_, τ)], .base (.neg a) => unOk decls τ a
  | [(_, τ)], .base (.cast _ a ty) => castOk decls τ a ty
  | [(_, τ)], .base (.select c a b) => selectOk structs decls τ c a b
  | [(_, τ)], .base (.blackBox a) => blackBoxOk structs decls τ a
  | [(_, τ₁), (_, τ₂)], .base (.ovf _ a b) => ovfOk decls τ₁ τ₂ a b
  | [(_, τ₁), (_, τ₂)], .divOvf _ a b => ovfOk decls τ₁ τ₂ a b
  | [(_, τ)], .base (.evm eop args) => evmOk decls τ eop args
  | [(_, τ)], .base (.keccakWords ws) => keccakWordsOk decls τ ws
  | [(_, τ)], .constRef ty g => constRefOk structs globals τ ty g
  | [(_, τ)], .constProj baseTy base idxs => constProjOk structs decls τ baseTy base idxs
  | [(_, τ)], .constIndex baseTy base idx => constIndexOk decls τ baseTy base idx
  | [(_, τ)], .base (.symAddr n) => decide (τ = .int 256) && syms.contains n
  | [(_, τ)], .objProj baseTy base idxs => objProjOk structs decls τ baseTy base idxs
  | [(_, τ)], .objIndex baseTy base idx => objIndexOk structs decls τ baseTy base idx
  | [(_, τ)], .objLoad ty obj => objLoadOk structs decls τ ty obj
  | [(_, τ)], .enumMake name variant args => enumMakeOk structs decls τ name variant args
  | [(_, τ)], .enumTag a => enumTagOk structs decls τ a
  | [(_, τ)], .enumIsVariant a _ => enumIsVariantOk decls τ a
  | [(_, τ)], .enumExtract a variant k => enumExtractOk structs decls τ a variant k
  | [(_, τ)], .enumProj name obj variant k => enumProjOk structs decls τ name obj variant k
  | [(_, τ)], .enumAssertVariantRef name obj _ => enumAssertRefOk structs decls τ name obj
  | [(_, τ)], .enumGetTag name obj => enumGetTagOk structs decls τ name obj
  | [(_, τ)], .bswap a => unOk decls τ a
  | _, _ => false

/-- No symbol is known to the check: a `sym_addr` is refused. -/
def rmInst (structs : List (String × List Ty)) (globals : List HGlobal) (decls : List (Nat × Ty))
    (s : HStmt) : Bool :=
  rmInstS structs globals [] decls s

theorem rmInst_eq {structs : List (String × List Ty)} {globals : List HGlobal}
    {decls : List (Nat × Ty)} {s : HStmt} :
    rmInst structs globals decls s = rmInstS structs globals [] decls s := rfl

/-- The context declares each symbol of `syms` at an address that fits a word (`wfH`'s
    `symbolRange`), so that `sym_addr` of one gives an `i256`. -/
abbrev SymsDeclared (c : H.Ctx) (syms : List String) : Prop :=
  ∀ n ∈ syms, ∃ offset size, c.symbol n = some (offset, size) ∧ offset < 2 ^ 256

/-- The symbols of a section that its context declares at an address that fits a word: the names to
    give `checkFuncS` of a section's function. -/
def _root_.Fe.Sonatina.H.HSection.declared (S : HSection) : List String :=
  (S.symbols.map (·.1)).filter fun n => (S.symbols.lookup n).any fun p => decide (p.1 < 2 ^ 256)

theorem declared_symbols (S : HSection) : SymsDeclared S.ctx S.declared := by
  intro n hn
  obtain ⟨-, hf⟩ := List.mem_filter.mp hn
  cases hl : S.symbols.lookup n with
  | none => simp [hl] at hf
  | some p => exact ⟨p.1, p.2, by simp [HSection.ctx, hl], by simpa [hl] using hf⟩

/-- A phi is removable: each operand it takes fits its type, so that entering the block binds it. -/
def rmPhi (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (φ : Phi) : Bool :=
  φ.incoming.all fun q => argOk structs decls φ.ty (.op q.1)

/-! ## The check -/

/-- A block of the input `b` and of the output `b'`: the same id and terminator; the phis and the
    statements merge, removing only removable ones (`rmInstS`, or a dead `const.load` of a static reference of `S`, `constLoadOk`)
    whose values `fresh` (not named in the output) allows. -/
def blockOk (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (S : List FoldRules.SEntry)
    (decls : List (Nat × Ty)) (fresh : Nat → Bool) (b b' : HBlock) : Bool :=
  b'.id == b.id && decide (b'.term = b.term) &&
    mergeOk (fun φ => rmPhi structs decls φ && fresh φ.dst) b.phis b'.phis &&
    mergeOk (fun s => (rmInstS structs globals syms decls s || constLoadOk structs globals S s) && s.dsts.all fun d => fresh d.1)
      b.body b'.body

private theorem constLoadOk_nil (structs : List (String × List Ty)) (globals : List HGlobal) (s : HStmt) :
    constLoadOk structs globals [] s = false := by
  rcases s with ⟨ds, i⟩
  cases ds with
  | nil => rfl
  | cons d rest =>
    cases rest with
    | cons _ _ => rfl
    | nil =>
      cases i with
      | constLoad ty a =>
        cases a with
        | imm _ _ => rfl
        | var _ => simp only [constLoadOk, List.find?_nil, Bool.and_false]
      | _ => rfl

/-- `f'` is `f` with dead statements and phis removed, and dead `sym_addr`s of the symbols `syms`.  The declarations of `f`, its
    static references and the ids of `f'` are computed once, not per block. -/
def checkFuncS (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (f f' : HFunc) : Bool :=
  if f'.name != f.name || f'.blocks.length != f.blocks.length then false else
  let decls := f.decls
  let hasCL := f.blocks.any fun b => b.body.any fun s => match s.inst with | .constLoad _ _ => true | _ => false
  let S := if hasCL then SccpLoad.refsOf structs f else []
  let ids := f'.idSet
  hPre f && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
    (f'.blocks.zip f.blocks).all fun p =>
      blockOk structs globals syms S decls (fun x => (ids.find? x).isNone) p.2 p.1

/-- `f'` is `f` with dead statements and phis removed: no symbol is known to the check. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  checkFuncS structs globals [] f f'

/-! ## Why a pair is rejected

For the tests and the corpus counts; not trusted: `checkFuncS syms f f' = (whyFuncS syms f f').isNone` is
tested, not proved. -/

/-- Why `rmInstS` rejects the instruction: the class, and what it needs. -/
def whyInst (s : HStmt) : String :=
  match s.inst with
  | .aggMake .. => "an agg.make whose type, fields or result type do not match (aggMakeOk)"
  | .extractConst .. => "an extract_value of a value not declared at an aggregate type with that field (extractOk)"
  | .base (.mload ..) => "an mload of an operand not declared at a value type, or of a type not of H (mloadOk)"
  | .gep .. => "a gep with an unscalar base, a variable index through a struct or an index of no value type, a path H does not define or a result type that is no pointer or word (gepOk)"
  | .base (.call ..) => "a call is never removed: it may change the state"
  | .base (.alloca _) => "an alloca adds a memory block: removing it changes the state (needs an injection world)"
  | .base (.malloc _) => "an evm_malloc adds a memory block and counts the heap: removing it changes the state"
  | .base (.mstore ..) | .base (.memzero ..) => "a store writes memory"
  | .base (.evm ..) => "an EVM operation that is not a read of the context or the world (it writes, copies, logs, calls, creates, reads the gas feed) or whose operands are not scalars of the right number (evmOk)"
  | .base (.clz _) => "clz exits (trap) before Osaka"
  | .base (.ctz _) => "ctz exits (trap) before Osaka (EVM legalization lowers it through clz)"
  | .base (.insertValue ..) | .base (.extractValue ..) | .base (.funcPtr _) => "H does not define it: it is stuck"
  | .base (.symAddr _) => "a sym_addr of a symbol the section does not declare (not in the symbols the check is given: the lookup is stuck), or whose result is not declared at i256 (rmInstS)"
  | .base (.symSize _) => "a symbol lookup is stuck if the section has no such symbol (not known to the check)"
  | .base (.keccakWords _) => "a keccak of words whose operands are not scalars"
  | .mloadBytes .. => "a memory read not proved removable here"
  | .base (.bin ..) => "a binary operation that may be stuck (a generic division, operands of different widths or not of a value type) or whose result type is not its width"
  | .base (.cmp ..) | .base (.isZero _) => "a comparison whose operands are not scalars of one width, or whose result is not an i1"
  | .base (.not _) | .base (.neg _) | .bswap _ => "a unary operation whose operand is not a scalar, or whose result is not of its width"
  | .base (.cast ..) | .truncNuw .. => "a cast of an operand that is not a scalar, to a type that is not a value type or is not the result's"
  | .base (.select ..) | .base (.blackBox _) => "a select or black_box whose operands are not of the result's value type"
  | .base (.ovf ..) => "an overflow operation whose operands are not scalars of one width, or whose results are not an iN and an i1"
  | .base (.sat ..) => "a saturating operation: not proved removable here"
  | .enumMake .. => "an enum.make of a variant the enum lacks, a tag past its width, fields that do not fit the variant's, or a result not declared at the enum (enumMakeOk)"
  | .enumTag .. => "an enum.tag of a value not declared at an enum, or a result not declared at the width of its tags (enumTagOk)"
  | .enumIsVariant .. => "an enum.is_variant of a value not declared at an enum, or a result that is no i1 (enumIsVariantOk)"
  | .enumExtract .. => "an enum.extract of a value not declared at an enum, of a field the variant lacks, or a result not declared at the field's type (enumExtractOk)"
  | .enumProj .. => "an enum.proj of a reference that is no scalar, along a field H does not place, or whose result type is no pointer, reference or word (enumProjOk)"
  | .enumAssertVariantRef .. => "an enum.assert_variant_ref of an enum the table lacks, of an operand not declared at a pointer, reference or word, or whose result type is none of them (enumAssertRefOk)"
  | .enumGetTag .. => "an enum.get_tag of an enum the table lacks, of a reference that is no scalar, or a result not declared at the width of its tags (enumGetTagOk)"
  | .enumAssertVariant .. => "an enum.assert_variant: not proved removable here"
  | .divOvf .. => "an overflowing division whose operands are not scalars of one width, or whose results are not an iN and an i1"
  | .objProj .. => "an obj.proj of a base that is no scalar, along a path H does not define, or whose result type is no pointer, reference or word (objProjOk)"
  | .objIndex .. => "an obj.index of a base that is no scalar, into a type that is no array or by an index that is no scalar, or whose result type is no pointer, reference or word (objIndexOk)"
  | .objLoad .. => "an obj.load of a reference that is no scalar, of a type that is neither of H nor of values with a size, or declared at another type (objLoadOk)"
  | .objAlloc .. => "an obj.alloc adds an object: removing it changes the state (AdceAlloc removes it)"
  | .objStore .. | .objStoreV .. => "a store writes an object"
  | .objMaterializeStack .. => "an obj.materialize.stack: not proved removable here"
  | .constRef .. => "a const.ref of a global the module lacks, of another type or not constant data, or one declared at another type than the reference (constRefOk)"
  | .constProj .. => "a const.proj of a base not declared at its constant reference type, through an index that is not an immediate field index, or one declared at another type than the field's reference (constProjOk)"
  | .constIndex .. => "a const.index of a base not declared at an array's constant reference type, by an index that is no scalar of a value type, or one declared at another type than the element's reference (constIndexOk)"
  | .constLoad .. => "a const.load of a reference that is no static reference of the function (SccpLoad.refsOf), at a type other than the reference's or not constant data, of a global the module lacks, or whose path the initializer does not follow to a leaf of its type with a value (constLoadOk)"

/-- Why a removed phi is rejected. -/
def whyPhi (φ : Phi) : String := s!"v{φ.dst}: an incoming operand's type is not the phi's (rmPhi)"

/-- Why the statement may not be removed: it is not removable, or a value of it is named in `f'`. -/
def whyStmt (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (S : List FoldRules.SEntry)
    (decls : List (Nat × Ty)) (s : HStmt) : String :=
  if rmInstS structs globals syms decls s || constLoadOk structs globals S s then
    "a result of a removed statement is named in the output"
  else whyInst s

/-- Why a block of the input and a block of the output do not match, if they do not. -/
def whyBlock (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (S : List FoldRules.SEntry)
    (decls : List (Nat × Ty)) (fresh : Nat → Bool) (b b' : HBlock) : Option String :=
  if b'.id != b.id then some s!"block {b.id}: the ids differ"
  else if !decide (b'.term = b.term) then some s!"block {b.id}: the terminator differs"
  else
    (mergeWhy (fun φ => rmPhi structs decls φ && fresh φ.dst)
      (fun φ => if rmPhi structs decls φ then s!"phi v{φ.dst} is named in the output" else whyPhi φ)
      b.phis b'.phis).map (s!"block {b.id}, phis: " ++ ·) <|>
    (mergeWhy (fun s => (rmInstS structs globals syms decls s || constLoadOk structs globals S s) && s.dsts.all fun d => fresh d.1)
      (whyStmt structs globals syms S decls) b.body b'.body).map (s!"block {b.id}, statements: " ++ ·)

/-- Why `checkFuncS` rejects the pair, if it does. -/
def whyFuncS (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (f f' : HFunc) : Option String :=
  if f'.name != f.name then some "the name differs"
  else if !decide (f'.params = f.params) then some "the parameters differ"
  else if !decide (f'.rets = f.rets) then some "the return types differ"
  else match hWhy f with
    | some (r, w) => some s!"the input fails hPre: {r} ({w})"
    | none =>
      if f'.blocks.length != f.blocks.length then
        some "the block lists differ in length (a pass that removes blocks is not this check)"
      else
        let decls := f.decls
        let ids := f'.ids
        let S := SccpLoad.refsOf structs f
        (f'.blocks.zip f.blocks).findSome? fun p => whyBlock structs globals syms S decls (fun x => !ids.contains x) p.2 p.1

/-- Why `checkFunc` rejects the pair, if it does. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  whyFuncS structs globals [] f f'

/-! ## What an accepted pair is -/

/-- A removed statement: removable (`rmInstS`, or a dead `const.load` of a static reference of `f`), and none of its values is
    named in `f'`. -/
def RmStmt (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (f f' : HFunc) (s : HStmt) : Prop :=
  (rmInstS structs globals syms f.decls s = true ∨ constLoadOk structs globals (SccpLoad.refsOf structs f) s = true) ∧
    ∀ d ∈ s.dsts, d.1 ∉ f'.ids

/-- A removed phi: removable, and its value is not named in `f'`. -/
def RmPhi (structs : List (String × List Ty)) (f f' : HFunc) (φ : Phi) : Prop :=
  rmPhi structs f.decls φ = true ∧ φ.dst ∉ f'.ids

/-- Block `b'` of `f'` is block `b` of `f` with removable phis and statements removed. -/
def BlockRm (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (f f' : HFunc) (b' b : HBlock) : Prop :=
  b'.id = b.id ∧ b'.term = b.term ∧ Merge (RmPhi structs f f') b'.phis b.phis ∧
    Merge (RmStmt structs globals syms f f') b'.body b.body

/-- What `checkFuncS` accepting says. -/
structure Spec (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (f f' : HFunc) : Prop where
  pre : hPre f = true
  params : f'.params = f.params
  blocks : List.Forall₂ (BlockRm structs globals syms f f') f'.blocks f.blocks

theorem Merge.mono {α : Type} {rm rm' : α → Prop} (h : ∀ a, rm a → rm' a) :
    ∀ {out inp : List α}, Merge rm out inp → Merge rm' out inp
  | _, _, .last hds => .last fun d hd => h d (hds d hd)
  | _, _, .cons hds hm => .cons (fun d hd => h d (hds d hd)) (Merge.mono h hm)

theorem not_mem_of_not_contains {l : List Nat} {x : Nat} (h : (!l.contains x) = true) : x ∉ l := by
  simpa using h

theorem checkFuncS_spec {structs : List (String × List Ty)} {globals : List HGlobal}
    {syms : List String} {f f' : HFunc} (h : checkFuncS structs globals syms f f' = true) :
    Spec structs globals syms f f' := by
  unfold checkFuncS at h
  split at h
  · cases h
  · rename_i hguard
    have hlen : f'.blocks.length = f.blocks.length := by
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hguard
      exact hguard.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hpre, hparams⟩, -⟩, hall⟩ := h
    refine ⟨hpre, hparams, ?_⟩
    rw [List.forall₂_iff_zip]
    refine ⟨hlen, fun {b' b} hm => ?_⟩
    have hb := hall (b', b) hm
    simp only [blockOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    obtain ⟨⟨⟨hid, hterm⟩, hphis⟩, hbody⟩ := hb
    refine ⟨hid, hterm, Merge.mono (fun φ hφ => ?_) (mergeOk_spec hphis),
      Merge.mono (fun s hs => ?_) (mergeOk_spec hbody)⟩
    · simp only [Bool.and_eq_true, HFunc.not_in_idSet] at hφ
      exact ⟨hφ.1, not_mem_of_not_contains hφ.2⟩
    · simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, HFunc.not_in_idSet] at hs
      refine ⟨?_, fun d hd => not_mem_of_not_contains (hs.2 d hd)⟩
      rcases hs.1 with hrm | hcl
      · exact Or.inl hrm
      · cases hhas : (f.blocks.any fun b => b.body.any fun s => match s.inst with | .constLoad _ _ => true | _ => false) with
        | true =>
          simp only [hhas, ↓reduceIte] at hcl
          exact Or.inr hcl
        | false =>
          simp only [hhas, Bool.false_eq_true, ↓reduceIte, constLoadOk_nil] at hcl

end Fe.Sonatina.Cfg.AdceH
