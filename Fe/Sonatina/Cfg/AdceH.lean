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

/-- What `checkFuncSWithDom` accepting says, for any validated dominator tree `T` of `f`. -/
structure SpecW (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (T : Steps.DomTree) (f f' : HFunc) : Prop where
  pre : hPreWith f.skel T = true
  params : f'.params = f.params
  blocks : List.Forall₂ (BlockRm structs globals syms f f') f'.blocks f.blocks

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

private theorem merge_refl {α : Type} {rm : α → Prop} : ∀ (l : List α), Merge rm l l
  | [] => .last (ds := []) (fun _ h => nomatch h)
  | _ :: rest => .cons (ds := []) (fun _ h => nomatch h) (merge_refl rest)

/-- `checkFuncSNoPre` together with `hPreWith f.skel T = true` yields `SpecW`. -/
theorem checkFuncSNoPre_spec {structs : List (String × List Ty)} {globals : List HGlobal}
    {syms : List String} {T : Steps.DomTree} {f f' : HFunc}
    (hpre : hPreWith f.skel T = true) (h : checkFuncSNoPre structs globals syms f f' = true) :
    SpecW structs globals syms T f f' := by
  unfold checkFuncSNoPre at h
  split at h
  · cases h
  · rename_i hguard
    simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
      Decidable.not_not] at hguard
    obtain ⟨⟨⟨-, hlen⟩, hparams⟩, -⟩ := hguard
    split at h
    · rename_i heq
      have hf : f' = f := of_decide_eq_true heq
      subst hf
      refine ⟨hpre, rfl, List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl, merge_refl _, merge_refl _⟩⟩
    · cases hcb : collectBlocks (f'.blocks.zip f.blocks) [] [] with
      | none => simp [hcb] at h
      | some r =>
        obtain ⟨rmPhis, rmStmts⟩ := r
        simp only [hcb] at h
        obtain ⟨-, -, hblks⟩ := collectBlocks_spec hcb
        split at h
        · rename_i hemp
          simp only [Bool.and_eq_true, List.isEmpty_iff] at hemp
          obtain ⟨hp0, hs0⟩ := hemp
          subst hp0; subst hs0
          refine ⟨hpre, hparams, ?_⟩
          rw [List.forall₂_iff_zip]
          refine ⟨hlen, fun {b' b} hm => ?_⟩
          obtain ⟨hid, hterm, hpm, hsm⟩ := hblks (b', b) hm
          exact ⟨hid, hterm, Merge.mono (fun _ h => nomatch h) hpm, Merge.mono (fun _ h => nomatch h) hsm⟩
        · split at h
          · cases h
          · rename_i hndisj
            have hdisj : funcDisjoint f' (natSet (rmPhis.map (·.dst) ++ rmStmts.flatMap fun s => s.dsts.map (·.1))) = true := by
              simpa using hndisj
            simp only [Bool.and_eq_true, List.all_eq_true] at h
            obtain ⟨hphOk, hstOk⟩ := h
            have hnotmem : ∀ x ∈ rmPhis.map (·.dst) ++ rmStmts.flatMap (fun s => s.dsts.map (·.1)), x ∉ f'.ids := by
              intro x hx hmem
              have hn := funcDisjoint_spec hdisj x hmem
              have hc : inSet (natSet (rmPhis.map (·.dst) ++ rmStmts.flatMap fun s => s.dsts.map (·.1))) x = true := by
                rw [natSet_find?_isSome]; exact List.contains_iff_mem.mpr hx
              unfold inSet at hc
              rw [Option.isNone_iff_eq_none.mp hn] at hc
              cases hc
            refine ⟨hpre, hparams, ?_⟩
            rw [List.forall₂_iff_zip]
            refine ⟨hlen, fun {b' b} hm => ?_⟩
            obtain ⟨hid, hterm, hpm, hsm⟩ := hblks (b', b) hm
            refine ⟨hid, hterm, Merge.mono (fun φ hφ => ?_) hpm, Merge.mono (fun s hs => ?_) hsm⟩
            · have hr := hphOk φ hφ
              rw [rmPhiM_eq] at hr
              exact ⟨hr, hnotmem φ.dst (List.mem_append_left _ (List.mem_map_of_mem hφ))⟩
            · have hr := hstOk s hs
              rw [rmInstSM_eq] at hr
              refine ⟨?_, fun d hd => hnotmem d.1 (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hd⟩))⟩
              rcases Bool.or_eq_true_iff.mp hr with hrm | hcl
              · exact Or.inl hrm
              · split at hcl
                · exact Or.inr hcl
                · rw [constLoadOk_nil] at hcl; cases hcl

/-- `checkFuncSWithDom` accepting yields `SpecW` for the supplied dominator tree `T`. -/
theorem checkFuncSWithDom_spec {structs : List (String × List Ty)} {globals : List HGlobal}
    {syms : List String} {T : Steps.DomTree} {f f' : HFunc}
    (h : checkFuncSWithDom structs globals syms T f f' = true) :
    SpecW structs globals syms T f f' := by
  have hEq : checkFuncSWithDom structs globals syms T f f' =
      (checkFuncSNoPre structs globals syms f f' && hPreWith f.skel T) := by
    unfold checkFuncSWithDom checkFuncSNoPre
    split
    · rfl
    · split
      · simp
      · split
        · rfl
        · split
          · simp
          · dsimp only
            split <;> rfl
  rw [hEq, Bool.and_eq_true] at h
  exact checkFuncSNoPre_spec h.2 h.1

theorem checkFuncS_spec {structs : List (String × List Ty)} {globals : List HGlobal}
    {syms : List String} {f f' : HFunc} (h : checkFuncS structs globals syms f f' = true) :
    Spec structs globals syms f f' := by
  have hs := checkFuncSWithDom_spec (T := f.dom) (by rwa [checkFuncSWithDom_eq rfl])
  exact ⟨hs.pre, hs.params, hs.blocks⟩

end Fe.Sonatina.Cfg.AdceH
