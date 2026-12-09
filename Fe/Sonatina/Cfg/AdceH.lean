import Fe.Sonatina.Cfg.AdceHCheck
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

/-- The context declares each symbol of `syms` at an address that fits a word (`wfH`'s
    `symbolRange`), so that `sym_addr` of one gives an `i256`. -/
abbrev SymsDeclared (c : H.Ctx) (syms : List String) : Prop :=
  ∀ n ∈ syms, ∃ offset size, c.symbol n = some (offset, size) ∧ offset < 2 ^ 256

theorem declared_symbols (S : HSection) : SymsDeclared S.ctx S.declared := by
  intro n hn
  obtain ⟨-, hf⟩ := List.mem_filter.mp hn
  cases hl : S.symbols.lookup n with
  | none => simp [hl] at hf
  | some p => exact ⟨p.1, p.2, by simp [HSection.ctx, hl], by simpa [hl] using hf⟩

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
    obtain ⟨⟨⟨hparams, -⟩, hall⟩, hpre⟩ := h
    refine ⟨hpre, hparams, ?_⟩
    rw [List.forall₂_iff_zip]
    refine ⟨hlen, fun {b' b} hm => ?_⟩
    have hb := hall (b', b) hm
    rw [blockOkM_eq] at hb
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
      · split at hcl
        · exact Or.inr hcl
        · rw [constLoadOk_nil] at hcl; cases hcl

end Fe.Sonatina.Cfg.AdceH
