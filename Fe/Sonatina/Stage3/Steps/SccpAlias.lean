import Fe.Sonatina.Stage3.Steps.AggAlias
import Fe.Sonatina.Stage3.Steps.BranchPruneConst
import Fe.Sonatina.Stage3.Steps.DefFacts
import Fe.Sonatina.Stage3.Steps.FoldRules
import Fe.Sonatina.Stage3.Steps.GepFold
import Fe.Sonatina.Stage3.Steps.OvfFold
import Fe.Sonatina.Stage3.Steps.SccpLoad
import Fe.Sonatina.Stage3.Steps.StoInt
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Cfg.EnvFacts
import Fe.Sonatina.Cfg.Scope

/-!
# The folds of `sccp_fold` (`s3/sccp`)

Sonatina's `sccp` replaces a statement whose value it knows by the value: a statement computed from immediates is its constant
(`ImmFold.foldOf`: a binary operation, a comparison, `is_zero`, `zext`, `sext`, `trunc`, `bitcast` of immediates, and chains of them), a
comparison of a value with itself is a constant (`BranchPrune.selfOf`), an identity is its operand (`mul x 1`, `mul x 0`, `add x 0`,
`shl 0 x`, `trunc (zext y)`), a `const.load` of a static reference is the immediate the global holds there, and a `gep` with zero indices
is a `bitcast` of its base (`GepFold`).  The check of a pair `f`, `f₂` is four hops through functions it infers:

* **hop L** (`SccpLoad`, R2): each static `const.load` of `f` whose value `f₂` lacks is rewritten to the `bitcast` of the immediate the
  global holds there (`SccpLoad.rewriteLoads`, `FoldRules.foldLoad`), a fold of an immediate that the next two hops take like any
  other (`AdceH` does not remove a `const.load`, which may be stuck: `AdceH.whyInst`).  Both `f` and the rewritten function are
  checked to be in strict SSA form (`hPre`): hop L reads `f`'s, hop A the rewritten function's;
* **hop A** (`AliasGen`), on the rewritten function: the uses of each statement that `f₂` lacks and that a rule (`AliasRule`) gives an
  alias are replaced by the alias.  The rules, each reading the statement's operands through the aliases before it (`aliasOp L`):
  - **R1, a fold** (`foldR`, `BranchPrune.foldA`): the constant `imm w n`;
  - **R3, an identity** (`identR`, `FoldRules.identityBin`): `mul x 1`, `add x 0`, `shl 0 x` are `x`, `mul x 0` is `0`, at the width `x` is
    declared (`mul x 1` and `shl 0 x` below 256 bits only: a variable of `i256` may hold a pointer);
  - **R3, `trunc (zext y)`** (`truncR`, `FoldRules.truncZextOf`): `trunc u iM` of `u = zext y iK` (`zextsOf`), `y` declared `iM`, is `y`;
  - **R3, `trunc (sext y)`** (`sextR`, `FoldRules.truncSextOf`): the same for `u = sext y iK` (`sextsOf`);
  - **`not` of an immediate** (`notR`): its complement at its width, as `H.stepInst` computes it;
  - **a mask over a known width** (`maskR`): `and u m` of `u = zext y iK` (`zextsOf`), `y` declared `iM` and `m` all ones below bit
    `M`, is `u`;
  - **an overflow operation on immediates** (`ovfR`, `ImmFold.ovfOf`): both its results are constants, the value and the flag, as
    `H.stepInst` computes them;
  - **an identity at `i256` of an integer** (`intIdR`, `identityInt`): `mul x 1`, `mul 1 x`, `shl 0 x`, `shr 0 x`, `sar 0 x` and
    `evm_udiv x 1` at 256 bits are `x` when `x` is of the integer class (`intCls`: `StoFwd.intClass`, closed by `StoFwd.intOk`), whose
    values are no pointers;
  - **the field of a make** (`AggAlias.Entry`, as `aggregate_combine`'s): `extract_value u j` of `u` the make `a = agg.make T args`
    (or a value aliased to it) is the operand `args[j]`, read through the aliases, with `a` and the field in scope;
  - **a phi of one operand** (`AliasGen.AtEnter`): a phi whose operands from the real predecessors are, through the aliases, one
    operand `t` is `t`.

  The aliases are inferred in the order of the statements, the blocks in reverse postorder (`orderOf`) and a block's phis before its
  statements, so that a statement comes after the definitions of the values it reads; the first rule that applies gives the entry.
  Each entry is located at the statement that defines it, its alias, if a value, in scope there, or at the entry of the block of its
  phi (`WfAX`).  The client (`clientX`) carries what the rules read: the definitions of the `zext`s, the `sext`s and the makes
  (`DefFacts.DefPoint` of `zextSpec`, `sextSpec`, `AggAlias.makeSpec`), that each bound value fits its declared type (`EnvFits`;
  `DeclsNodup` from strict SSA, `declsNodup_of_hPre`) and that the values of the integer class are integers (`StoFwd.IntEnv`); from
  them each rule's obligation holds at its statement (`FoldRules.hid_identity_obl`, `hid_truncZext_obl`, `hid_truncSext_obl`;
  `hstep_foldA` for a fold; `obl_not`, `obl_mask`, `obl_ovf`, `obl_int`, `AggAlias.hid_extract`), and a phi's entry owes nothing
  (`AliasGen.completes_entry`);
* **hop B** (`AdceH`): the statements and phis whose results the output does not name are removed (`dropLost`): the aliased ones,
  and the ones that were dead already or became dead (`AdceH` checks that each is removable and named nowhere in what is left);
* **hop C** (`GepFold`): the `gep`s with zero indices that `f₂` has as `bitcast`s.
-/

namespace Fe.Sonatina.Stage3.Place.SccpAlias

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt useOk)
open Fe.Sonatina.Stage3.Place.ImmFold
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedMix AliasPoint same_stmt mem_of_idx completes_of_idx stmt_dsts_nodup
  phiAt_of_hblock)
open Fe.Sonatina.Stage3.Place.BranchPrune (foldA foldA_dsts foldA_eq_none hstep_foldA)
open Fe.Sonatina.Stage3.Place.FoldRules (FitAt identityBin truncZextOf zextVal truncSextOf sextVal)
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_mem ops_domAt uniqueDefs_of stmtAt_of_hblock)

/-! ## The rules -/

theorem zextOfT_eq (f : HFunc) (s : HStmt) : zextOfT f.tyMap.find? s = zextOf f s := by
  have htys : f.tyMap.find? = tysOf f := funext fun x => HFunc.tyMap_find?_declsOf f x
  simp only [zextOfT, zextOf, htys]

theorem sextOfT_eq (f : HFunc) (s : HStmt) : sextOfT f.tyMap.find? s = sextOf f s := by
  have htys : f.tyMap.find? = tysOf f := funext fun x => HFunc.tyMap_find?_declsOf f x
  simp only [sextOfT, sextOf, htys]

/-- R1: the constant of a fold. -/
def foldR (L : List (Nat × Operand)) (s : HStmt) : Option (Nat × Operand) :=
  (foldA L s).map fun p => (p.1, .imm p.2.1 p.2.2)

/-- `v ↦ o` is one of the two constants of `s`, an overflow operation whose operands read through `L` are immediates of one width
    (`ImmFold.ovfOf`). -/
def ovfR (L : List (Nat × Operand)) (s : HStmt) (v : Nat) (o : Operand) : Bool :=
  match ovfOf (s.mapOps (aliasOp L)) with
  | some (r₁, r₂) => (v == r₁.1 && o == .imm r₁.2.1 r₁.2.2) || (v == r₂.1 && o == .imm r₂.2.1 r₂.2.2)
  | none => false

theorem intOk_intCls (f : HFunc) : StoFwd.intOk (intCls f) f = true := by
  unfold intCls
  dsimp only
  rw [StoFwd.intOkM_eq]
  split
  · assumption
  · exact StoFwd.intOk_none f

/-- `v ↦ o` is what the statement `s` of `f` gives by one of the rules, its operands read through `L`. -/
def AliasRule (f : HFunc) (L : List (Nat × Operand)) (s : HStmt) (v : Nat) (o : Operand) : Prop :=
  foldR L s = some (v, o) ∨ identR (tysOf f) L s = some (v, o) ∨
    truncR (tysOf f) (fun u => (zextsOf f).lookup u) L s = some (v, o) ∨
    sextR (tysOf f) (fun u => (sextsOf f).lookup u) L s = some (v, o)

instance (f : HFunc) (L : List (Nat × Operand)) (s : HStmt) (v : Nat) (o : Operand) : Decidable (AliasRule f L s v o) := by
  unfold AliasRule; infer_instance

theorem foldR_eq {L : List (Nat × Operand)} {s : HStmt} {v : Nat} {o : Operand} (h : foldR L s = some (v, o)) :
    ∃ w n, foldA L s = some (v, w, n) ∧ o = .imm w n := by
  obtain ⟨⟨v', w, n⟩, hf, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨w, n, hf, rfl⟩

theorem identR_eq {tys : Nat → Option Ty} {L : List (Nat × Operand)} {s : HStmt} {v : Nat} {o : Operand}
    (h : identR tys L s = some (v, o)) :
    ∃ t op a b, s = ⟨[(v, t)], .base (.bin op a b)⟩ ∧ identityBin tys op (aliasOp L a) (aliasOp L b) = some o := by
  rcases s with ⟨ds, i⟩
  unfold identR at h
  split at h
  · next v' t op a b hd hi =>
    obtain ⟨o', ho, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only at hd hi
    exact ⟨t, op, a, b, by rw [hd, hi], ho⟩
  · cases h

theorem truncR_eq {tys : Nat → Option Ty} {zdefs : Nat → Option (Nat × Nat)} {L : List (Nat × Operand)} {s : HStmt} {v : Nat}
    {o : Operand} (h : truncR tys zdefs L s = some (v, o)) :
    ∃ t a M, s = ⟨[(v, t)], .base (.cast .trunc a (.int M))⟩ ∧ truncZextOf tys zdefs (aliasOp L a) M = some o := by
  rcases s with ⟨ds, i⟩
  unfold truncR at h
  split at h
  · next v' t a M hd hi =>
    obtain ⟨o', ho, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only at hd hi
    exact ⟨t, a, M, by rw [hd, hi], ho⟩
  · cases h

theorem sextR_eq {tys : Nat → Option Ty} {sdefs : Nat → Option (Nat × Nat)} {L : List (Nat × Operand)} {s : HStmt} {v : Nat}
    {o : Operand} (h : sextR tys sdefs L s = some (v, o)) :
    ∃ t a M, s = ⟨[(v, t)], .base (.cast .trunc a (.int M))⟩ ∧ truncSextOf tys sdefs (aliasOp L a) M = some o := by
  rcases s with ⟨ds, i⟩
  unfold sextR at h
  split at h
  · next v' t a M hd hi =>
    obtain ⟨o', ho, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only at hd hi
    exact ⟨t, a, M, by rw [hd, hi], ho⟩
  · cases h

theorem notR_eq {L : List (Nat × Operand)} {s : HStmt} {v : Nat} {o : Operand} (h : notR L s = some (v, o)) :
    ∃ t a w n, s = ⟨[(v, t)], .base (.not a)⟩ ∧ aliasOp L a = .imm w n ∧ o = .imm w (2 ^ w - 1 - n) := by
  rcases s with ⟨ds, i⟩
  unfold notR at h
  split at h
  · next v' t a hd hi =>
    split at h
    · next w n hw =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only at hd hi
      exact ⟨t, a, w, n, by rw [hd, hi], hw, rfl⟩
    · cases h
  · cases h

theorem maskR_eq {tys : Nat → Option Ty} {zdefs : Nat → Option (Nat × Nat)} {L : List (Nat × Operand)} {s : HStmt} {v : Nat}
    {o : Operand} (h : maskR tys zdefs L s = some (v, o)) :
    ∃ t a w m u y K M, s = ⟨[(v, t)], .base (.bin .and a (.imm w m))⟩ ∧ aliasOp L a = .var u ∧ zdefs u = some (y, K) ∧
      tys y = some (.int M) ∧ m % 2 ^ M = 2 ^ M - 1 ∧ o = .var u := by
  rcases s with ⟨ds, i⟩
  unfold maskR at h
  split at h
  · next v' t a w m hd hi =>
    split at h
    · next u hu =>
      split at h
      · next y K hz =>
        split at h
        · next M hty =>
          split at h
          · next hm =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only at hd hi
            exact ⟨t, a, w, m, u, y, K, M, by rw [hd, hi], hu, hz, hty, hm, rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem intIdR_eq {C : Nat → Bool} {L : List (Nat × Operand)} {s : HStmt} {v : Nat} {o : Operand}
    (h : intIdR C L s = some (v, o)) :
    ∃ t op a b, s = ⟨[(v, t)], .base (.bin op a b)⟩ ∧ identityInt C op (aliasOp L a) (aliasOp L b) = some o := by
  rcases s with ⟨ds, i⟩
  unfold intIdR at h
  split at h
  · next v' t op a b hd hi =>
    obtain ⟨o', ho, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simp only at hd hi
    exact ⟨t, op, a, b, by rw [hd, hi], ho⟩
  · cases h

theorem ovfR_eq {L : List (Nat × Operand)} {s : HStmt} {v : Nat} {o : Operand} (h : ovfR L s v o = true) :
    ∃ v₁ w₁ n₁ v₂ w₂ n₂, ovfOf (s.mapOps (aliasOp L)) = some ((v₁, w₁, n₁), (v₂, w₂, n₂)) ∧
      ((v = v₁ ∧ o = .imm w₁ n₁) ∨ (v = v₂ ∧ o = .imm w₂ n₂)) := by
  unfold ovfR at h
  split at h
  · next r₁ r₂ hf =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨r₁.1, r₁.2.1, r₁.2.2, r₂.1, r₂.2.1, r₂.2.2, hf, h⟩
  · cases h

section rule

variable {f : HFunc} {L : List (Nat × Operand)} {s : HStmt} {v : Nat} {o : Operand}

/-- A statement a rule aliases defines one value, the aliased one. -/
theorem AliasRule.dsts (h : AliasRule f L s v o) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases h with h | h | h | h
  · obtain ⟨w, n, hf, -⟩ := foldR_eq h
    exact foldA_dsts hf
  · obtain ⟨t, op, a, b, rfl, -⟩ := identR_eq h
    exact ⟨t, rfl⟩
  · obtain ⟨t, a, M, rfl, -⟩ := truncR_eq h
    exact ⟨t, rfl⟩
  · obtain ⟨t, a, M, rfl, -⟩ := sextR_eq h
    exact ⟨t, rfl⟩

/-- No rule aliases a call. -/
theorem AliasRule.not_call {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as)) :
    ¬ AliasRule f L s v o := by
  rintro (h | h | h | h)
  · obtain ⟨w, n, hf, -⟩ := foldR_eq h
    rw [foldA_eq_none (fun op a b h => by rw [hsi] at h; cases h) (fun op a b h => by rw [hsi] at h; cases h)
      (fun a h => by rw [hsi] at h; cases h) (fun op a ty h => by rw [hsi] at h; cases h)
      (fun ws h => by rw [hsi] at h; cases h)] at hf
    cases hf
  · obtain ⟨t, op, a, b, hse, -⟩ := identR_eq h
    rw [hse] at hsi
    cases hsi
  · obtain ⟨t, a, M, hse, -⟩ := truncR_eq h
    rw [hse] at hsi
    cases hsi
  · obtain ⟨t, a, M, hse, -⟩ := sextR_eq h
    rw [hse] at hsi
    cases hsi

/-- `v ↦ o` is what the statement `s` gives by a rule of the check, the integer class `C`: one of `AliasRule`'s, `not` of an
    immediate, a mask over a known width, a constant of an overflow operation, or an identity at 256 bits of a variable of `C`. -/
def RuleXC (f : HFunc) (C : Nat → Bool) (L : List (Nat × Operand)) (s : HStmt) (v : Nat) (o : Operand) : Prop :=
  AliasRule f L s v o ∨ notR L s = some (v, o) ∨ maskR (tysOf f) (fun u => (zextsOf f).lookup u) L s = some (v, o) ∨
    ovfR L s v o = true ∨ intIdR C L s = some (v, o)

instance (f : HFunc) (C : Nat → Bool) (L : List (Nat × Operand)) (s : HStmt) (v : Nat) (o : Operand) :
    Decidable (RuleXC f C L s v o) := by
  unfold RuleXC; infer_instance

/-- `RuleXC` at the integer class of `f` (`intCls`). -/
def RuleX (f : HFunc) (L : List (Nat × Operand)) (s : HStmt) (v : Nat) (o : Operand) : Prop := RuleXC f (intCls f) L s v o

/-- A statement a rule gives `v ↦ o` defines `v`. -/
theorem RuleX.mem (h : RuleX f L s v o) : v ∈ s.dsts.map (·.1) := by
  rcases h with h | h | h | h | h
  · obtain ⟨ty, hty⟩ := h.dsts
    simp [hty]
  · obtain ⟨t, a, w, n, rfl, -⟩ := notR_eq h
    simp
  · obtain ⟨t, a, w, m, u, y, K, M, rfl, -⟩ := maskR_eq h
    simp
  · obtain ⟨v₁, w₁, n₁, v₂, w₂, n₂, hf, hv⟩ := ovfR_eq h
    obtain ⟨t₁, t₂, hd⟩ := ovfOf_dsts hf
    have hd' : s.dsts = [(v₁, t₁), (v₂, t₂)] := hd
    rcases hv with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hd']
  · obtain ⟨t, op, a, b, rfl, -⟩ := intIdR_eq h
    simp

/-- No rule gives an entry at a call. -/
theorem RuleX.not_call {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as)) : ¬ RuleX f L s v o := by
  rintro (h | h | h | h | h)
  · exact AliasRule.not_call hsi h
  · obtain ⟨t, a, w, n, hse, -⟩ := notR_eq h
    rw [hse] at hsi
    cases hsi
  · obtain ⟨t, a, w, m, u, y, K, M, hse, -⟩ := maskR_eq h
    rw [hse] at hsi
    cases hsi
  · obtain ⟨v₁, w₁, n₁, v₂, w₂, n₂, hf, -⟩ := ovfR_eq h
    rw [ovfOf_mapOps_eq_none (fun _ _ _ h => by rw [hsi] at h; cases h)] at hf
    cases hf
  · obtain ⟨t, op, a, b, hse, -⟩ := intIdR_eq h
    rw [hse] at hsi
    cases hsi

end rule

/-! ## The aliases of a pair -/

/-- The alias the statement `s` of one result gives by the first rule that applies: a fold, an identity, `trunc (zext y)`,
    `trunc (sext y)`, `not` of an immediate, a mask over a known width, an identity at 256 bits of a variable of the class `C`. -/
def ruleOf (tys : Nat → Option Ty) (zdefs sdefs : Nat → Option (Nat × Nat)) (C : Nat → Bool) (L : List (Nat × Operand))
    (s : HStmt) : Option (Nat × Operand) :=
  (foldR L s).or <| (identR tys L s).or <| (truncR tys zdefs L s).or <| (sextR tys sdefs L s).or <| (notR L s).or <|
    (maskR tys zdefs L s).or (intIdR C L s)

/-- The operand a phi of `b` takes from its first real predecessor (a block whose terminator lists `b`), read through `L`: the
    alias a phi of one operand has. -/
def phiOf (f : HFunc) (L : List (Nat × Operand)) (b : HBlock) (φ : Phi) : Option Operand :=
  (φ.incoming.find? fun q => f.blocks.any fun pb => pb.id == q.2 && pb.term.succs.contains b.id).map fun q => aliasOp L q.1

/-- Map-based `ruleOf`: dispatches on statement shape with lazy `.orElse` and O(log |L|) `aliasOpM`. -/
def ruleOfM (tys : Nat → Option Ty) (zdefs sdefs : Nat → Option (Nat × Nat)) (C : Nat → Bool)
    (LM : Steps.NatMap Operand) (s : HStmt) : Option (Nat × Operand) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin op a b) =>
    let a' := ImmFold.aliasOpM LM a
    let b' := ImmFold.aliasOpM LM b
    ((ImmFold.foldOf ⟨s.dsts, .base (.bin op a' b')⟩).map fun p => (p.1, .imm p.2.1 p.2.2)).orElse fun _ =>
      ((identityBin tys op a' b').map (v, ·)).orElse fun _ =>
        (match op, a', b with
         | .and, .var u, .imm _ m =>
           match zdefs u with
           | some (y, _) =>
             match tys y with
             | some (.int M) => if m % 2 ^ M = 2 ^ M - 1 then some (v, Operand.var u) else none
             | _ => none
           | none => none
         | _, _, _ => none).orElse fun _ =>
          (identityInt C op a' b').map (v, ·)
  | [(v, _)], .base (.cast .trunc a (.int M)) =>
    let a' := ImmFold.aliasOpM LM a
    ((ImmFold.foldOf ⟨s.dsts, .base (.cast .trunc a' (.int M))⟩).map fun p => (p.1, .imm p.2.1 p.2.2)).orElse fun _ =>
      ((truncZextOf tys zdefs a' M).map (v, ·)).orElse fun _ =>
        (truncSextOf tys sdefs a' M).map (v, ·)
  | [(v, _)], .base (.not a) =>
    match ImmFold.aliasOpM LM a with
    | .imm w n => some (v, .imm w (2 ^ w - 1 - n))
    | .var _ => none
  | [(_, _)], _ =>
    (BranchPrune.foldAM LM s).map fun p => (p.1, .imm p.2.1 p.2.2)
  | _, _ => none

/-- Precomputed predecessor map `b.id ↦ list of predecessor block ids` for O(log B) `phiOfM`. -/
private def predMapOf (f : HFunc) : Steps.NatMap (List Nat) :=
  f.blocks.foldl (fun pm pb =>
    pb.term.succs.foldl (fun pm s => pm.insert s (pb.id :: (pm.find? s).getD [])) pm) .empty

/-- Map-based `phiOf`: finds the first incoming edge from a real predecessor using `predMap` and `LM`. -/
private def phiOfM (pm : Steps.NatMap (List Nat)) (LM : Steps.NatMap Operand) (b : HBlock) (φ : Phi) : Option Operand :=
  let ps := (pm.find? b.id).getD []
  (φ.incoming.find? fun q => ps.contains q.2).map fun q => ImmFold.aliasOpM LM q.1

/-- Fast untrusted alias inference reusing precomputed `Sc`, `bm`, `phiM`, `T`, `Z`, `S`, `MM`, `C`. -/
def aliasesOfWith (f f₂ : HFunc) (Sc : DomScope) (bm : Steps.NatMap HBlock)
    (phiM : Steps.NatMap (HBlock × Phi)) (T : Steps.NatMap Ty) (Z S : Steps.NatMap (Nat × Nat))
    (MM : Steps.NatMap (List AggArg)) (C : Nat → Bool) : List (Nat × Operand) :=
  let predM := predMapOf f
  let ids₂ := f₂.idSet
  let (_, rev) := (orderOf f).foldl (fun (st : Steps.NatMap Operand × List (Nat × Operand)) b =>
    let st := b.phis.foldl (fun st φ =>
      if inSet ids₂ φ.dst then st else
      match phiOfM predM st.1 b φ with
      | some t =>
        if AliasGen.atEnterBM bm phiM Sc.defs Sc.dom st.1 φ.dst t then
          (st.1.insert φ.dst t, (φ.dst, t) :: st.2)
        else st
      | none => st) st
    b.body.foldl (fun st s =>
      match s.dsts with
      | [(v, _)] =>
        if inSet ids₂ v then st else
        match (ruleOfM T.find? Z.find? S.find? C st.1 s).orElse fun _ =>
            (AggAlias.extractOf s).bind (AggAlias.resolveM MM st.1) with
        | some p => (st.1.insert p.1 p.2, p :: st.2)
        | none => st
      | [(v, _), (o, _)] =>
        match ovfOf (s.mapOps (ImmFold.aliasOpM st.1)) with
        | some (r₁, r₂) =>
          let st := if inSet ids₂ v then st else
            let op₁ := .imm r₁.2.1 r₁.2.2
            (st.1.insert v op₁, (v, op₁) :: st.2)
          if inSet ids₂ o then st else
            let op₂ := .imm r₂.2.1 r₂.2.2
            (st.1.insert o op₂, (o, op₂) :: st.2)
        | none => st
      | _ => st) st) (.empty, [])
  rev.reverse

/-- The aliases of a pair, in the order of the statements (`orderOf`), a block's phis before its statements: each phi of `f` that
    `f₂` lacks and whose operands are one through the aliases before it (`phiOf`, `AliasGen.atEnterB`), and each result of a
    statement of `f` that `f₂` lacks and that a rule aliases, from the aliases before it (an untrusted inference: `wfAXB` checks
    it). -/
def aliasesOf (f f₂ : HFunc) : List (Nat × Operand) :=
  let Sc := DomScope.of f
  let bm := f.blockMap
  let phiM := AliasGen.phiMap f
  let T := f.tyMap
  let Z := Steps.NatMap.ofList (zextsOf f)
  let S := Steps.NatMap.ofList (sextsOf f)
  let MM := Steps.NatMap.ofList (AggAlias.makesOf f)
  let C := intCls f
  aliasesOfWith f f₂ Sc bm phiM T Z S MM C

/-- Parameterized `ruleXCB` taking an operand lookup `aop` (`aliasOp L` or `ImmFold.aliasOpM LM`). -/
def ruleXCBWith (tys : Nat → Option Ty) (zdefs sdefs : Nat → Option (Nat × Nat)) (C : Nat → Bool)
    (aop : Operand → Operand) (s : HStmt) (v : Nat) (o : Operand) : Bool :=
  let foldOk : Bool :=
    decide (((ImmFold.foldOf (s.mapOps aop)).or (BranchPrune.selfOf s)).map (fun p => (p.1, .imm p.2.1 p.2.2)) = some (v, o))
  let identOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.bin op a b) => (identityBin tys op (aop a) (aop b)).map (v', ·)
    | _, _ => none) = some (v, o))
  let truncOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.cast .trunc a (.int M)) => (truncZextOf tys zdefs (aop a) M).map (v', ·)
    | _, _ => none) = some (v, o))
  let sextOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.cast .trunc a (.int M)) => (truncSextOf tys sdefs (aop a) M).map (v', ·)
    | _, _ => none) = some (v, o))
  let notOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.not a) => match aop a with
      | .imm w n => some (v', .imm w (2 ^ w - 1 - n))
      | .var _ => none
    | _, _ => none) = some (v, o))
  let maskOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.bin .and a (.imm _ m)) => match aop a with
      | .var u => match zdefs u with
        | some (y, _) => match tys y with
          | some (.int M) => if m % 2 ^ M = 2 ^ M - 1 then some (v', Operand.var u) else none
          | _ => none
        | none => none
      | .imm .. => none
    | _, _ => none) = some (v, o))
  let ovfOk : Bool := match ovfOf (s.mapOps aop) with
    | some (r₁, r₂) => (v == r₁.1 && o == .imm r₁.2.1 r₁.2.2) || (v == r₂.1 && o == .imm r₂.2.1 r₂.2.2)
    | none => false
  let intIdOk : Bool := decide ((match s.dsts, s.inst with
    | [(v', _)], .base (.bin op a b) => (identityInt C op (aop a) (aop b)).map (v', ·)
    | _, _ => none) = some (v, o))
  foldOk || identOk || truncOk || sextOk || notOk || maskOk || ovfOk || intIdOk

/-- Map-based `ruleXCB` using `ImmFold.aliasOpM LM` (`ruleXCBM_eq`). -/
def ruleXCBM (tys : Nat → Option Ty) (zdefs sdefs : Nat → Option (Nat × Nat)) (C : Nat → Bool)
    (LM : Steps.NatMap Operand) (s : HStmt) (v : Nat) (o : Operand) : Bool :=
  ruleXCBWith tys zdefs sdefs C (ImmFold.aliasOpM LM) s v o

/-- Boolean check of `RuleXC` using precomputed type, zext and sext maps. -/
def ruleXCB (tys : Nat → Option Ty) (zdefs sdefs : Nat → Option (Nat × Nat)) (C : Nat → Bool)
    (L : List (Nat × Operand)) (s : HStmt) (v : Nat) (o : Operand) : Bool :=
  decide (foldR L s = some (v, o)) || decide (identR tys L s = some (v, o)) ||
    decide (truncR tys zdefs L s = some (v, o)) || decide (sextR tys sdefs L s = some (v, o)) ||
    decide (notR L s = some (v, o)) || decide (maskR tys zdefs L s = some (v, o)) ||
    ovfR L s v o || decide (intIdR C L s = some (v, o))

theorem ruleXCBM_eq (tys : Nat → Option Ty) (zdefs sdefs : Nat → Option (Nat × Nat)) (C : Nat → Bool)
    (L : List (Nat × Operand)) (s : HStmt) (v : Nat) (o : Operand) :
    ruleXCBM tys zdefs sdefs C (Steps.NatMap.ofList L) s v o = ruleXCB tys zdefs sdefs C L s v o := by
  unfold ruleXCBM ruleXCBWith ruleXCB foldR foldA identR truncR sextR notR maskR ovfR intIdR
  simp only [ImmFold.aliasOpM_eq]; rfl

theorem ruleXCB_sound {f : HFunc} {C : Nat → Bool} {L : List (Nat × Operand)} {s : HStmt} {v : Nat} {o : Operand}
    (h : ruleXCB f.tyMap.find? (Steps.NatMap.ofList (zextsOf f)).find? (Steps.NatMap.ofList (sextsOf f)).find? C L s v o = true) :
    RuleXC f C L s v o := by
  have htys : f.tyMap.find? = tysOf f := funext fun x => HFunc.tyMap_find?_declsOf f x
  have hz : (Steps.NatMap.ofList (zextsOf f)).find? = fun u => (zextsOf f).lookup u :=
    funext fun u => Steps.NatMap.find?_ofList (zextsOf f) u
  have hs : (Steps.NatMap.ofList (sextsOf f)).find? = fun u => (sextsOf f).lookup u :=
    funext fun u => Steps.NatMap.find?_ofList (sextsOf f) u
  rw [htys, hz, hs] at h
  simp only [ruleXCB, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- Each entry `v ↦ o` of `L` is what a statement of `f` gives by a rule (`RuleX`), the value of `o`, if it is one, in scope at that
    statement; or the extract of the field of a make in scope (`AggAlias.Entry`); or a phi whose operands are one through `L`, at the
    entry of its block (`AliasGen.AtEnter`). -/
def WfAX (f : HFunc) (L : List (Nat × Operand)) : Prop :=
  ∀ v o, L.lookup v = some o →
    (∃ (b k : Nat) (blk : HBlock) (s : HStmt), f.block? b = some blk ∧ blk.body[k]? = some s ∧ RuleX f L s v o ∧
      ∀ x, o = .var x → DomAt f.skel f.dom b k x) ∨
    AggAlias.Entry f L v o ∨ ∃ ba, AliasGen.AtEnter f L ba v o

/-- O(|L| log N) version of `wfAXB` using precomputed `NatMap` tables (`wfAX_of_wfAXBM`). -/
def wfAXBM (Sc : DomScope) (bm : Steps.NatMap HBlock) (dm : Steps.NatMap (Nat × Nat × HStmt))
    (phiM : Steps.NatMap (HBlock × Phi)) (T : Steps.NatMap Ty) (Z Sx : Steps.NatMap (Nat × Nat))
    (MM : Steps.NatMap (List AggArg)) (C : Nat → Bool) (L : List (Nat × Operand)) : Bool :=
  let LM := Steps.NatMap.ofList L
  L.all fun p =>
    (match dm.find? p.1 with
     | some (bId, k, s) =>
       (ruleXCBM T.find? Z.find? Sx.find? C LM s p.1 p.2 && useOk Sc.defs Sc.dom bId k p.2) ||
         AggAlias.entryOkM dm Sc.defs Sc.dom MM LM p.1 p.2
     | none => false) ||
    AliasGen.atEnterBM bm phiM Sc.defs Sc.dom LM p.1 p.2

theorem wfAX_of_wfAXBM {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)}
    (h : wfAXBM (DomScope.of f) f.blockMap f.defMap (AliasGen.phiMap f) f.tyMap
      (Steps.NatMap.ofList (zextsOf f)) (Steps.NatMap.ofList (sextsOf f))
      (Steps.NatMap.ofList (AggAlias.makesOf f)) (intCls f) L = true) : WfAX f L := by
  intro v o hl
  have h1 := List.all_eq_true.mp h (v, o) (Steps.mem_of_lookup hl)
  simp only [DomScope.defs_of, DomScope.dom_of, Bool.or_eq_true] at h1
  rcases h1 with hstmt | hphi
  · cases hdm : f.defMap.find? v with
    | none => rw [hdm] at hstmt; cases hstmt
    | some q =>
      obtain ⟨bId, k, s⟩ := q
      rw [hdm] at hstmt
      simp only [Bool.or_eq_true] at hstmt
      rcases hstmt with hrule | hagg
      · simp only [Bool.and_eq_true, ruleXCBM_eq] at hrule
        obtain ⟨blk, hbm, hbId, hs, -⟩ := HFunc.defMap_mem hdm
        subst hbId
        exact .inl ⟨blk.id, k, blk, s, hblock?_of_mem hP hbm, hs, ruleXCB_sound hrule.1, fun x hx => by
          subst hx
          exact Steps.useOk_sound (hPre_ids hP) hrule.2⟩
      · exact .inr (.inl (AggAlias.entry_of_entryOk hP (AggAlias.entryOk_of_entryOkM hagg)))
  · exact .inr (.inr (AliasGen.atEnter_of_BM hP hphi))

/-- `WfAX` as a boolean: a statement that defines the entry's value and gives it by a rule, its alias in scope there (`useOk`); or
    `AggAlias.entryOk`; or `AliasGen.atEnterB`. -/
def wfAXB (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let Sc := DomScope.of f
  let T := f.tyMap
  let Z := Steps.NatMap.ofList (zextsOf f)
  let Sx := Steps.NatMap.ofList (sextsOf f)
  let M := AggAlias.makesOf f
  let C := intCls f
  L.all fun p => (f.blocks.any fun b => b.body.zipIdx.any fun q =>
      q.1.dsts.any (·.1 == p.1) && ruleXCB T.find? Z.find? Sx.find? C L q.1 p.1 p.2 &&
      useOk Sc.defs Sc.dom b.id q.2 p.2) ||
    AggAlias.entryOk f Sc.defs Sc.dom M L p.1 p.2 || AliasGen.atEnterB f Sc.defs Sc.dom L p.1 p.2

theorem wfAX_of_wfAXB {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)} (h : wfAXB f L = true) : WfAX f L := by
  intro v o hl
  have h1 := List.all_eq_true.mp h (v, o) (Steps.mem_of_lookup hl)
  simp only [DomScope.defs_of, DomScope.dom_of, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · obtain ⟨b, hbm, h2⟩ := List.any_eq_true.mp h1
    obtain ⟨⟨s, k⟩, hsk, h3⟩ := List.any_eq_true.mp h2
    simp only [Bool.and_eq_true] at h3
    obtain ⟨⟨-, hr⟩, hu⟩ := h3
    exact .inl ⟨b.id, k, b, s, hblock?_of_mem hP hbm, List.mem_zipIdx_iff_getElem?.mp hsk, ruleXCB_sound hr, fun x hx => by
      subst hx
      exact Steps.useOk_sound (hPre_ids hP) hu⟩
  · exact .inr (.inl (AggAlias.entry_of_entryOk hP h1))
  · exact .inr (.inr (AliasGen.atEnter_of_B hP h1))

theorem WfAX.locatedMix {f : HFunc} {L : List (Nat × Operand)} (hW : WfAX f L) : LocatedMix f L := fun v o hl => by
  rcases hW v o hl with ⟨b, k, blk, s, hb, hs, hr, hdo⟩ | hE | hE
  · exact .inl ⟨b, k, blk, s, hb, hs, hr.mem, hdo⟩
  · obtain ⟨b, k, blk, s, u, j, a, om, ba, ka, blkm, T, ty, args, hb, hs, hx, -, -, -, -, -, -, -, hdo⟩ := hE
    exact .inl ⟨b, k, blk, s, hb, hs, by simp [AggAlias.extractOf_dsts hx], hdo⟩
  · exact .inr hE

/-! ## What the rules read -/

theorem flatMap_zipIdx {α β : Type} (g : α → List β) :
    ∀ (l : List α) (i : Nat), (l.zipIdx i).flatMap (fun a => g a.1) = l.flatMap g
  | [], _ => rfl
  | x :: l, i => by simp [List.zipIdx_cons, flatMap_zipIdx g l (i + 1)]

/-- Witness-parameterized `declsNodup_of_hPre`: a function satisfying `hPreWith f.skel T` declares each variable once. -/
theorem declsNodup_of_hPreWith {f : HFunc} {T : Steps.DomTree} (hP : hPreWith f.skel T = true) : DeclsNodup f := by
  have h := MemLeg.uniqueDefs_ofW hP
  unfold Steps.UniqueDefs at h
  unfold DeclsNodup
  have he : (Cfg.declsOf f).map (·.1) = (Steps.defList f.skel).map (·.1) := by
    simp only [Cfg.declsOf, Steps.defList, H.HFunc.skel, List.map_append, List.map_flatMap, List.flatMap_map, List.map_map,
      Function.comp_def]
    congr 1
    congr 1
    funext b
    congr 1
    have := flatMap_zipIdx (fun s : Stmt => s.dsts.map (·.1)) (b.body.map fun s => ⟨s.dsts, s.inst.skel⟩) 0
    simp only [List.flatMap_map] at this
    exact this.symm
  rw [he]
  exact h

/-- A function in strict SSA form declares each variable once: its declarations are its definitions (`Steps.defList`). -/
theorem declsNodup_of_hPre {f : HFunc} (hP : hPre f = true) : DeclsNodup f :=
  declsNodup_of_hPreWith hP

/-- The declared types fit the values `EnvFits` speaks of. -/
theorem fitAt_tysOf {structs : List (String × List Ty)} {f : HFunc} {e : HEnv} (h : EnvFits structs f e) :
    FitAt (tysOf f) structs e :=
  fun x t v ht hv => h x t v (Steps.mem_of_lookup (l := Cfg.declsOf f) ht) hv

theorem zextOf_eq {f : HFunc} {s : HStmt} {u y K : Nat} (h : zextOf f s = some (u, y, K)) :
    ∃ t M, s = ⟨[(u, t)], .base (.cast .zext (.var y) (.int K))⟩ ∧ tysOf f y = some (.int M) ∧ Ty.value (.int K) = true ∧
      M ≠ 256 := by
  rcases s with ⟨ds, i⟩
  unfold zextOf at h
  split at h
  · next u' t y' K' hd hi =>
    split at h
    · next M hty =>
      split at h
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only at hd hi
        exact ⟨t, M, by rw [hd, hi], hty, hc.1, hc.2⟩
      · cases h
    · cases h
  · cases h

theorem zextsOf_lookup {f : HFunc} (hP : hPre f = true) {u y K : Nat} (h : (zextsOf f).lookup u = some (y, K)) :
    ∃ (ba ka : Nat) (blk : HBlock) (s : HStmt), f.block? ba = some blk ∧ blk.body[ka]? = some s ∧ zextOf f s = some (u, y, K) := by
  obtain ⟨s, hs, hz⟩ := List.mem_filterMap.mp (Steps.mem_of_lookup h)
  rw [zextOfT_eq] at hz
  obtain ⟨b, hb, hsb⟩ := List.mem_flatMap.mp hs
  obtain ⟨ka, hka⟩ := List.mem_iff_getElem?.mp hsb
  exact ⟨b.id, ka, b, s, hblock?_of_mem hP hb, hka, hz⟩

/-- The definitions of the `zext`s of `f`: `u = zext y iK` gives `y`'s value extended (`zextVal`), an integer by `EnvFits` and `y`'s
    declaration; `run` reads `EnvFits` (`Q`). -/
def zextSpec (c : H.Ctx) (f : HFunc) : DefSpec c where
  supp s := (zextOf f s).isSome
  val s e _ := match s.inst with
    | .base (.cast _ (.var y) (.int K)) => (e[y]?).bind (zextVal K)
    | _ => none
  Q e := EnvFits c.structs f e
  single {s} h := by
    obtain ⟨⟨u, y, K⟩, hz⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨t, M, rfl, -⟩ := zextOf_eq hz
    exact ⟨u, t, rfl⟩
  run {I e st st' s vals} h hQ hs := by
    obtain ⟨⟨u, y, K⟩, hz⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨t, M, rfl, hty, hK, hM⟩ := zextOf_eq hz
    cases hs with
    | ok hi =>
      obtain ⟨x, v, hx, -, hv, rfl, -⟩ := FoldRules.stepInst_cast_ok.mp hi
      have hyx : e[y]? = some x := hx
      obtain ⟨n, rfl, -⟩ := FoldRules.fit_int (hQ y _ x (Steps.mem_of_lookup (l := Cfg.declsOf f) hty) hyx) hM
      rw [castVal_intImm hK (.inl rfl)] at hv
      cases hv
      refine ⟨_, ?_, rfl⟩
      show (e[y]?).bind (zextVal K) = _
      rw [hyx]
      rfl
    | alloca hs' => cases hs'
    | objAlloc hs' => cases hs'
    | malloc hs' => cases hs'
  agree {s e e' _} h hn := by
    obtain ⟨⟨u, y, K⟩, hz⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨t, M, rfl, -⟩ := zextOf_eq hz
    simp only
    rw [hn (.var y) (by simp [HInst.ops, Inst.args]) y (by simp [Operand.ids])]
  stab _ _ _ := rfl

theorem sextOf_eq {f : HFunc} {s : HStmt} {u y K : Nat} (h : sextOf f s = some (u, y, K)) :
    ∃ t M, s = ⟨[(u, t)], .base (.cast .sext (.var y) (.int K))⟩ ∧ tysOf f y = some (.int M) ∧ Ty.value (.int K) = true ∧
      M ≠ 256 := by
  rcases s with ⟨ds, i⟩
  unfold sextOf at h
  split at h
  · next u' t y' K' hd hi =>
    split at h
    · next M hty =>
      split at h
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only at hd hi
        exact ⟨t, M, by rw [hd, hi], hty, hc.1, hc.2⟩
      · cases h
    · cases h
  · cases h

theorem sextsOf_lookup {f : HFunc} (hP : hPre f = true) {u y K : Nat} (h : (sextsOf f).lookup u = some (y, K)) :
    ∃ (ba ka : Nat) (blk : HBlock) (s : HStmt), f.block? ba = some blk ∧ blk.body[ka]? = some s ∧ sextOf f s = some (u, y, K) := by
  obtain ⟨s, hs, hz⟩ := List.mem_filterMap.mp (Steps.mem_of_lookup h)
  rw [sextOfT_eq] at hz
  obtain ⟨b, hb, hsb⟩ := List.mem_flatMap.mp hs
  obtain ⟨ka, hka⟩ := List.mem_iff_getElem?.mp hsb
  exact ⟨b.id, ka, b, s, hblock?_of_mem hP hb, hka, hz⟩

/-- The definitions of the `sext`s of `f`: `u = sext y iK` gives `y`'s value sign-extended (`sextVal`), an integer by `EnvFits` and
    `y`'s declaration; `run` reads `EnvFits` (`Q`). -/
def sextSpec (c : H.Ctx) (f : HFunc) : DefSpec c where
  supp s := (sextOf f s).isSome
  val s e _ := match s.inst with
    | .base (.cast _ (.var y) (.int K)) => (e[y]?).bind (sextVal K)
    | _ => none
  Q e := EnvFits c.structs f e
  single {s} h := by
    obtain ⟨⟨u, y, K⟩, hz⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨t, M, rfl, -⟩ := sextOf_eq hz
    exact ⟨u, t, rfl⟩
  run {I e st st' s vals} h hQ hs := by
    obtain ⟨⟨u, y, K⟩, hz⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨t, M, rfl, hty, hK, hM⟩ := sextOf_eq hz
    cases hs with
    | ok hi =>
      obtain ⟨x, v, hx, -, hv, rfl, -⟩ := FoldRules.stepInst_cast_ok.mp hi
      have hyx : e[y]? = some x := hx
      obtain ⟨n, rfl, -⟩ := FoldRules.fit_int (hQ y _ x (Steps.mem_of_lookup (l := Cfg.declsOf f) hty) hyx) hM
      rw [castVal_intImm hK (.inr (.inl rfl))] at hv
      cases hv
      refine ⟨_, ?_, rfl⟩
      show (e[y]?).bind (sextVal K) = _
      rw [hyx]
      rfl
    | alloca hs' => cases hs'
    | objAlloc hs' => cases hs'
    | malloc hs' => cases hs'
  agree {s e e' _} h hn := by
    obtain ⟨⟨u, y, K⟩, hz⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨t, M, rfl, -⟩ := sextOf_eq hz
    simp only
    rw [hn (.var y) (by simp [HInst.ops, Inst.args]) y (by simp [Operand.ids])]
  stab _ _ _ := rfl

/-! ## Hop A -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}

/-- A value an operand of a statement reads through `L` is in scope at the statement: the operand's, or its alias (`Covered`). -/
theorem aliasOp_dom (hP : hPre f = true) (hC : AliasGen.Covered f L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {a : Operand}
    (ha : a ∈ s.inst.ops) {u : Nat} (hu : aliasOp L a = .var u) : DomAt f.skel f.dom b k u := by
  cases a with
  | imm w n => cases hu
  | var x =>
    cases hl : L.lookup x with
    | none =>
      simp only [aliasOp, hl, Option.getD_none, Operand.var.injEq] at hu
      subst hu
      exact ops_domAt hP hb hr hs (.var x) (by rw [← MemLeg.HInst.ops_eq_args]; exact ha) x rfl
    | some t =>
      simp only [aliasOp, hl, Option.getD_some] at hu
      subst hu
      exact (hC x u hl b blk hb hr).1 k s hs ha

/-- The obligation of an entry a rule of `AliasRule` gives at the statement `s`, from the facts the client carries and the operands
    read through the aliases (`AliasGen.stmt_agree`). -/
theorem obl_of_rule (hP : hPre f = true) (hC : AliasGen.Covered f L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    {st st' : H.State} {vals : List H.Val} (hα : AliasPoint f L b k e) (hd : DefPoint (zextSpec c f) f b k e st)
    (hds : DefPoint (sextSpec c f) f b k e st) (hfit : EnvFits c.structs f e) (hst : HStep c I e st s (.ok vals st'))
    {v : Nat} {o : Operand} (hrule : AliasRule f L s v o) : FoldRules.Obl s.dsts v vals e o := by
  obtain ⟨ty, hty⟩ := hrule.dsts
  have hag := AliasGen.stmt_agree hP hC hb hr hs hα
  rcases hrule with h | h | h | h
  · obtain ⟨w, n, hf, rfl⟩ := foldR_eq h
    exact FoldRules.obl_single hty ⟨_, hstep_foldA hst hf hag, rfl⟩
  · obtain ⟨t, op, a, a', rfl, hrec⟩ := identR_eq h
    exact FoldRules.hid_identity_obl (fitAt_tysOf hfit) (hag a (by simp [HInst.ops, Inst.args]))
      (hag a' (by simp [HInst.ops, Inst.args])) hrec hst
  · obtain ⟨t, a, M, rfl, hrec⟩ := truncR_eq h
    have ha : a ∈ HInst.ops (.base (.cast .trunc a (.int M))) := by simp [HInst.ops, Inst.args]
    refine FoldRules.hid_truncZext_obl (fitAt_tysOf hfit) (hag a ha) hrec (fun u y K hru hz => ?_) hst
    obtain ⟨bz, kz, blz, sz, hbz, hsz, hzo⟩ := zextsOf_lookup hP hz
    have hsupp : (zextSpec c f).supp sz = true := by simp [zextSpec, hzo]
    obtain ⟨tz, Mz, rfl, -⟩ := zextOf_eq hzo
    obtain ⟨-, w, hw, hv⟩ := hd bz kz blz _ hbz hsz hsupp u (by simp) (aliasOp_dom hP hC hb hr hs ha hru)
    have hv' : (e[y]?).bind (zextVal K) = some w := hv
    obtain ⟨yv, hy, hyv⟩ := Option.bind_eq_some_iff.mp hv'
    exact ⟨yv, hy, by rw [hw, hyv]⟩
  · obtain ⟨t, a, M, rfl, hrec⟩ := sextR_eq h
    have ha : a ∈ HInst.ops (.base (.cast .trunc a (.int M))) := by simp [HInst.ops, Inst.args]
    refine FoldRules.hid_truncSext_obl (fitAt_tysOf hfit) (hag a ha) hrec (fun u y K hru hz => ?_) hst
    obtain ⟨bz, kz, blz, sz, hbz, hsz, hzo⟩ := sextsOf_lookup hP hz
    have hsupp : (sextSpec c f).supp sz = true := by simp [sextSpec, hzo]
    obtain ⟨tz, Mz, rfl, -⟩ := sextOf_eq hzo
    obtain ⟨-, w, hw, hv⟩ := hds bz kz blz _ hbz hsz hsupp u (by simp) (aliasOp_dom hP hC hb hr hs ha hru)
    have hv' : (e[y]?).bind (sextVal K) = some w := hv
    obtain ⟨yv, hy, hyv⟩ := Option.bind_eq_some_iff.mp hv'
    exact ⟨yv, hy, by rw [hw, hyv]⟩

/-- `not` of an immediate gives its complement at its width. -/
theorem stepInst_not_ok {e : HEnv} {st st₁ : H.State} {a : Operand} {vals : List H.Val} {w n : Nat}
    (hx : H.evalOp e a = some (.int w n)) (h : H.stepInst c I e st (.base (.not a)) = .ok vals st₁) :
    vals = [.int w (2 ^ w - 1 - n)] ∧ st₁ = st := by
  simp only [H.stepInst, hx] at h
  simp only [H.Val.isScalar, ↓reduceIte, H.Val.bits, H.State.word, H.Val.word, IRes.ok.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- The obligation of `not` of an immediate. -/
theorem obl_not {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val} {v : Nat} {o : Operand}
    (hag : ∀ a ∈ s.inst.ops, H.evalOp e (aliasOp L a) = H.evalOp e a) (hst : HStep c I e st s (.ok vals st'))
    (h : notR L s = some (v, o)) : FoldRules.Obl s.dsts v vals e o := by
  obtain ⟨t, a, w, n, rfl, ha, rfl⟩ := notR_eq h
  refine FoldRules.obl_single rfl ?_
  have hx : H.evalOp e a = some (.int w n) := by
    rw [← hag a (by simp [HInst.ops, Inst.args]), ha]
    rfl
  cases hst with
  | ok hi =>
    obtain ⟨rfl, -⟩ := stepInst_not_ok hx hi
    exact ⟨_, rfl, rfl⟩
  | alloca hs' => cases hs'
  | objAlloc hs' => cases hs'
  | malloc hs' => cases hs'

/-- A word below `2^M` is kept by a mask that is all ones below bit `M`. -/
theorem and_mask {x m M : Nat} (hx : x < 2 ^ M) (hm : m % 2 ^ M = 2 ^ M - 1) : x &&& m = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < M
  · have h1 := congrArg (Nat.testBit · i) hm
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hi, decide_true, Bool.true_and] at h1
    rw [h1, Bool.and_true]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_and]

/-- The obligation of a mask over a known width: the `zext`'s definition (`zextSpec`) and `y`'s declared type bound `u` below `2^M`. -/
theorem obl_mask (hP : hPre f = true) (hC : AliasGen.Covered f L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    {st st' : H.State} {vals : List H.Val} (hα : AliasPoint f L b k e) (hd : DefPoint (zextSpec c f) f b k e st)
    (hfit : EnvFits c.structs f e) (hst : HStep c I e st s (.ok vals st')) {v : Nat} {o : Operand}
    (h : maskR (tysOf f) (fun u => (zextsOf f).lookup u) L s = some (v, o)) : FoldRules.Obl s.dsts v vals e o := by
  obtain ⟨t, a, w, m, u, y, K, M, rfl, ha, hz, hty, hm, rfl⟩ := maskR_eq h
  refine FoldRules.obl_single rfl ?_
  have hao : a ∈ HInst.ops (.base (.bin .and a (.imm w m))) := by simp [HInst.ops, Inst.args]
  have hau : H.evalOp e a = e[u]? := by
    rw [← AliasGen.stmt_agree hP hC hb hr hs hα a hao, ha]
    rfl
  obtain ⟨bz, kz, blz, sz, hbz, hsz, hzo⟩ := zextsOf_lookup hP hz
  have hsupp : (zextSpec c f).supp sz = true := by simp [zextSpec, hzo]
  obtain ⟨tz, Mz, rfl, htyz, -, hMz⟩ := zextOf_eq hzo
  rw [hty, Option.some.injEq, Ty.int.injEq] at htyz
  subst htyz
  obtain ⟨-, wu, hwu, hv⟩ := hd bz kz blz _ hbz hsz hsupp u (by simp) (aliasOp_dom hP hC hb hr hs hao ha)
  have hv' : (e[y]?).bind (zextVal K) = some wu := hv
  obtain ⟨yv, hy, hyv⟩ := Option.bind_eq_some_iff.mp hv'
  obtain ⟨n, rfl, hn⟩ := FoldRules.fit_int (fitAt_tysOf hfit y _ yv hty hy) hMz
  simp only [zextVal, Option.some.injEq] at hyv
  subst hyv
  have hwM : wrap K (n : Int) < 2 ^ M := by
    by_cases hnK : n < 2 ^ K
    · rw [FoldRules.wrap_of_lt hnK]
      exact hn
    · refine lt_of_lt_of_le (AdceH.wrap_lt K n) (Nat.pow_le_pow_right (by decide) ?_)
      by_contra hc
      exact hnK (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
  cases hst with
  | ok hi =>
    obtain ⟨x, x', r, hx, -, hx', -, hr', rfl, -⟩ := FoldRules.stepInst_bin_ok.mp hi
    rw [hau, hwu, Option.some.injEq] at hx
    subst hx
    simp only [H.evalOp, Option.some.injEq] at hx'
    subst hx'
    refine ⟨_, rfl, ?_⟩
    show e[u]? = some r
    rw [hwu]
    by_cases hKw : K = w
    · subst hKw
      rw [FoldRules.binVal_int rfl, Option.some.injEq] at hr'
      subst hr'
      simp only [BinOp.eval, and_mask hwM hm]
    · simp [H.binVal, H.Val.bits, hKw] at hr'
  | alloca hs' => cases hs'
  | objAlloc hs' => cases hs'
  | malloc hs' => cases hs'

/-- The obligation of a constant of an overflow operation: the statement with its operands read through the aliases runs as it does
    (`stepInst_mapOps`), and gives the two constants (`ImmFold.hstep_ovf`). -/
theorem obl_ovf (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} {v : Nat} {o : Operand}
    (hag : ∀ a ∈ s.inst.ops, H.evalOp e (aliasOp L a) = H.evalOp e a) (hst : HStep c I e st s (.ok vals st'))
    (h : ovfR L s v o = true) : FoldRules.Obl s.dsts v vals e o := by
  obtain ⟨v₁, w₁, n₁, v₂, w₂, n₂, hf, hv⟩ := ovfR_eq h
  obtain ⟨t₁, t₂, hd⟩ := ovfOf_dsts hf
  have hd' : s.dsts = [(v₁, t₁), (v₂, t₂)] := hd
  have h' : HStep c I e st (s.mapOps (aliasOp L)) (.ok vals st') := by
    cases hst with
    | ok hi =>
      refine .ok ?_
      show H.stepInst c I e st (s.inst.mapOps (aliasOp L)) = _
      rw [stepInst_mapOps c I st (aliasOp L) s.inst hag]
      exact hi
    | alloca hsi _ _ _ => rw [ovfOf_mapOps_eq_none (fun _ _ _ h => by rw [hsi] at h; cases h)] at hf; cases hf
    | objAlloc hsi _ _ _ => rw [ovfOf_mapOps_eq_none (fun _ _ _ h => by rw [hsi] at h; cases h)] at hf; cases hf
    | malloc hsi _ _ _ _ _ => rw [ovfOf_mapOps_eq_none (fun _ _ _ h => by rw [hsi] at h; cases h)] at hf; cases hf
  obtain ⟨rfl, -⟩ := hstep_ovf h' hf
  have hnd := stmt_dsts_nodup hP hb hs
  rw [hd'] at hnd ⊢
  intro j hj
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · match j, hj with
    | 0, _ => exact ⟨_, rfl, rfl⟩
    | 1, hj =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hj
      subst hj
      simp at hnd
    | j + 2, hj => simp at hj
  · match j, hj with
    | 1, _ => exact ⟨_, rfl, rfl⟩
    | 0, hj =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hj
      subst hj
      simp at hnd
    | j + 2, hj => simp at hj

/-- What `identityInt` says: when `a` and `b` evaluate to `X` and `Y`, the variable of the class to an integer below `2 ^ 256`
    (`StoFwd.IntEnv`), and `binVal` of them is `v`, the operand it gives evaluates to `v`. -/
theorem identityInt_val {C : Nat → Bool} {e : HEnv} (hI : StoFwd.IntEnv C e) {st : H.State} {op : BinOp} {a b o : Operand}
    {X Y v : H.Val} (hrec : identityInt C op a b = some o) (hX : H.evalOp e a = some X) (hY : H.evalOp e b = some Y)
    (hv : H.binVal st op X Y = some v) : H.evalOp e o = some v := by
  unfold identityInt at hrec
  split at hrec <;> (try split at hrec) <;> (try cases hrec)
  all_goals simp only [H.evalOp, Option.some.injEq] at hX hY ⊢
  · next x₀ hc =>
    subst hY
    obtain ⟨k, rfl, hk⟩ := hI x₀ hc X hX
    rw [(FoldRules.binVal_ident_int hk).1] at hv; cases hv; exact hX
  · next x₀ hc =>
    subst hX
    obtain ⟨k, rfl, hk⟩ := hI x₀ hc Y hY
    rw [(FoldRules.binVal_ident_int hk).2.1] at hv; cases hv; exact hY
  · next x₀ hc =>
    subst hX
    obtain ⟨k, rfl, hk⟩ := hI x₀ hc Y hY
    rw [(FoldRules.binVal_ident_int hk).2.2.1] at hv; cases hv; exact hY
  · next x₀ hc =>
    subst hX
    obtain ⟨k, rfl, hk⟩ := hI x₀ hc Y hY
    rw [(FoldRules.binVal_ident_int hk).2.2.2.1] at hv; cases hv; exact hY
  · next x₀ hc =>
    subst hX
    obtain ⟨k, rfl, hk⟩ := hI x₀ hc Y hY
    rw [(FoldRules.binVal_ident_int hk).2.2.2.2.1] at hv; cases hv; exact hY
  · next x₀ hc =>
    subst hY
    obtain ⟨k, rfl, hk⟩ := hI x₀ hc X hX
    rw [(FoldRules.binVal_ident_int hk).2.2.2.2.2] at hv; cases hv; exact hX

/-- The obligation of an identity at 256 bits of an integer (`identityInt_val`). -/
theorem obl_int {C : Nat → Bool} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val} {v : Nat} {o : Operand}
    (hI : StoFwd.IntEnv C e) (hag : ∀ a ∈ s.inst.ops, H.evalOp e (aliasOp L a) = H.evalOp e a)
    (hst : HStep c I e st s (.ok vals st')) (h : intIdR C L s = some (v, o)) : FoldRules.Obl s.dsts v vals e o := by
  obtain ⟨t, op, a, b, rfl, hrec⟩ := intIdR_eq h
  refine FoldRules.obl_single rfl ?_
  cases hst with
  | ok hi =>
    obtain ⟨X, Y, r, hX, -, hY, -, hr, rfl, -⟩ := FoldRules.stepInst_bin_ok.mp hi
    refine ⟨r, rfl, identityInt_val hI hrec ?_ ?_ hr⟩
    · rw [hag a (by simp [HInst.ops, Inst.args]), hX]
    · rw [hag b (by simp [HInst.ops, Inst.args]), hY]
  | alloca hs' => cases hs'
  | objAlloc hs' => cases hs'
  | malloc hs' => cases hs'

/-- The obligation of an entry a rule of `RuleX` gives at the statement `s`. -/
theorem obl_of_ruleX (hP : hPre f = true) (hC : AliasGen.Covered f L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    {st st' : H.State} {vals : List H.Val} (hα : AliasPoint f L b k e) (hd : DefPoint (zextSpec c f) f b k e st)
    (hds : DefPoint (sextSpec c f) f b k e st) (hfit : EnvFits c.structs f e) (hI : StoFwd.IntEnv (intCls f) e)
    (hst : HStep c I e st s (.ok vals st')) {v : Nat} {o : Operand} (hrule : RuleX f L s v o) :
    FoldRules.Obl s.dsts v vals e o := by
  rcases hrule with h | h | h | h | h
  · exact obl_of_rule hP hC hb hr hs hα hd hds hfit hst h
  · exact obl_not (AliasGen.stmt_agree hP hC hb hr hs hα) hst h
  · exact obl_mask hP hC hb hr hs hα hd hfit hst h
  · exact obl_ovf hP hb hs (AliasGen.stmt_agree hP hC hb hr hs hα) hst h
  · exact obl_int hI (AliasGen.stmt_agree hP hC hb hr hs hα) hst h

/-- A statement that gives values completes the entries it defines: a rule's (`obl_of_ruleX`), or the field of a make
    (`AggAlias.hid_extract`); no phi's entry is a statement's result. -/
theorem hidX (hP : hPre f = true) (hW : WfAX f L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    {st st' : H.State} {vals : List H.Val} (hα : AliasPoint f L b k e) (hd : DefPoint (zextSpec c f) f b k e st)
    (hds : DefPoint (sextSpec c f) f b k e st) (hdm : DefPoint (AggAlias.makeSpec c) f b k e st)
    (hfit : EnvFits c.structs f e) (hI : StoFwd.IntEnv (intCls f) e) (hst : HStep c I e st s (.ok vals st')) :
    ∀ v o, L.lookup v = some o → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w := by
  intro v o hl j hj
  rcases hW v o hl with ⟨ba, ka, bk, sv, hbl, hsv, hrule, -⟩ | hE | ⟨ba, bl, φ, hbl, hφ, rfl, -⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hbl hsv hrule.mem hb hs (mem_of_idx hj)
    exact obl_of_ruleX hP (hW.locatedMix.covered hP) hb hr hs hα hd hds hfit hI hst hrule j hj
  · have hE' := hE
    obtain ⟨b₀, k₀, blk₀, s₀, u, j₀, a, om, ba, ka, blkm, T, ty, args, hb₀, hs₀, hx, -⟩ := hE'
    have hds₀ := AggAlias.extractOf_dsts hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb₀ hs₀ (by simp [hds₀]) hb hs (mem_of_idx hj)
    refine AggAlias.hid_extract hP (fun v' o' hl' hv' => ?_) hb hr hs hα hdm hst v o hl j hj
    rw [hds₀, List.mem_singleton] at hv'
    subst hv'
    rw [hl, Option.some.injEq] at hl'
    subst hl'
    exact hE
  · exact ((phiAt_of_hblock hbl hφ).not_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hb hs (mem_of_idx hj))).elim

/-- A call defines no value that has an alias. -/
theorem hid_callX (hP : hPre f = true) (hW : WfAX f L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {v : Nat} {o : Operand} (hl : L.lookup v = some o) (hvm : v ∈ s.dsts.map (·.1)) :
    False := by
  rcases hW v o hl with ⟨b₀, k₀, blk₀, s₀, hb₀, hs₀, hrule, -⟩ | hE | ⟨ba, bl, φ, hbl, hφ, rfl, -⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb₀ hs₀ hrule.mem hb hs hvm
    exact hrule.not_call hsi
  · obtain ⟨b₀, k₀, blk₀, s₀, u, j₀, a, om, ba, ka, blkm, T, ty, args, hb₀, hs₀, hx, -⟩ := hE
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb₀ hs₀ (by simp [AggAlias.extractOf_dsts hx]) hb hs hvm
    obtain ⟨tyv, -, hinst⟩ := AggAlias.extractOf_inst hx
    rw [hinst] at hsi
    cases hsi
  · exact (phiAt_of_hblock hbl hφ).not_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hb hs hvm)

theorem zextSpec_not_call {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    (h : (zextSpec c f).supp s = true) : False := by
  obtain ⟨⟨u, y, K⟩, hz⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨t, M, rfl, -⟩ := zextOf_eq hz
  cases hsi

theorem sextSpec_not_call {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    (h : (sextSpec c f).supp s = true) : False := by
  obtain ⟨⟨u, y, K⟩, hz⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨t, M, rfl, -⟩ := sextOf_eq hz
  cases hsi

theorem makeSpec_not_call {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    (h : (AggAlias.makeSpec c).supp s = true) : False := by
  obtain ⟨_, _, _, _, rfl⟩ := AggAlias.makeSupp_inv h
  cases hsi

/-- The definitions of the `zext`s, the `sext`s and the makes, the declared types, the integers of the class and the point
    invariant (the operands of a statement evaluate to values of their declared types, which a cast of the class reads) along a
    run: the client of the aliases of `WfAX`.  None of the three specs reads the state, so the definition facts hold at every
    state. -/
def clientX (hP : hPre f = true) (hW : WfAX f L) : AliasGen.Client f L c I where
  P b k e := (∀ st, DefPoint (zextSpec c f) f b k e st) ∧ (∀ st, DefPoint (sextSpec c f) f b k e st) ∧
    (∀ st, DefPoint (AggAlias.makeSpec c) f b k e st) ∧ EnvFits c.structs f e ∧ StoFwd.IntEnv (intCls f) e ∧
    PointInv f c.structs b k e
  stepOk hb hr hs _ hd hst hbv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (zextSpec c f).run hsupp hd.2.2.2.1 hst; ⟨w, hw, hv⟩,
      fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.2.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (sextSpec c f).run hsupp hd.2.2.2.1 hst; ⟨w, hw, hv⟩,
      fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.2.2.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (AggAlias.makeSpec c).run hsupp trivial hst; ⟨w, hw, hv⟩,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.2.2.1 hbv,
      StoFwd.intEnv_step (intOk_intCls f) (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd.2.2.2.2.1
        (stmt_uses hP hb hr hs hd.2.2.2.2.2) hst hbv, point_succ hP hb hs hd.2.2.2.2.2 hbv⟩
  stepCall hb hr hs _ hd hsi hbv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp => (zextSpec_not_call hsi hsupp).elim,
      fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.2.1 _) hbv fun hsupp => (sextSpec_not_call hsi hsupp).elim,
      fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.2.2.1 _) hbv fun hsupp => (makeSpec_not_call hsi hsupp).elim,
      EnvFits.bindVals (declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.2.2.1 hbv,
      StoFwd.intEnv_call (intOk_intCls f) (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hsi hd.2.2.2.2.1 hbv,
      point_succ hP hb hs hd.2.2.2.2.2 hbv⟩
  hidStep hb hr hs hα hd hst hbv :=
    completes_of_idx hP hW.locatedMix hb hr hs hbv
      (hidX hP hW hb hr hs hα (hd.1 _) (hd.2.1 _) (hd.2.2.1 _) hd.2.2.2.1 hd.2.2.2.2.1 hst)
  hidCall hb hr hs _ _ hsi hbv := completes_of_idx hP hW.locatedMix hb hr hs hbv
    fun _ _ hl _ hj => (hid_callX hP hW hb hs hsi hl (mem_of_idx hj)).elim
  Pb e prev _ := (∀ st, DefBlk (zextSpec c f) f e st prev) ∧ (∀ st, DefBlk (sextSpec c f) f e st prev) ∧
    (∀ st, DefBlk (AggAlias.makeSpec c) f e st prev) ∧ EnvFits c.structs f e ∧ StoFwd.IntEnv (intCls f) e
  zero hb hi _ hpb he :=
    ⟨fun _ => DefFacts.defPoint_zero hP hb hi (hpb.1 _) he,
      fun _ => DefFacts.defPoint_zero hP hb hi (hpb.2.1 _) he,
      fun _ => DefFacts.defPoint_zero hP hb hi (hpb.2.2.1 _) he,
      EnvFits.enter (declsNodup_of_hPre hP) (List.mem_of_find?_eq_some hb) hpb.2.2.2.1 (by rw [← enter_eq c I]; exact he),
      StoFwd.intEnv_enter (intOk_intCls f) (List.mem_of_find?_eq_some hb) he hpb.2.2.2.2,
      point_zero hP hi hb (by rw [← enter_eq c I]; exact he)⟩
  edge hb _ _ hd _ := ⟨fun _ => DefFacts.defPoint_edge hb (hd.1 _), fun _ => DefFacts.defPoint_edge hb (hd.2.1 _),
    fun _ => DefFacts.defPoint_edge hb (hd.2.2.1 _), hd.2.2.2.1, hd.2.2.2.2.1⟩
  init _ hbv := ⟨(fun _ _ hp => by cases hp), (fun _ _ hp => by cases hp), (fun _ _ hp => by cases hp),
    EnvFits.entry (I := I) (declsNodup_of_hPre hP) hbv, StoFwd.intEnv_init (intOk_intCls f) hbv⟩

/-- Hop A of `WfAX`: the values a rule, a make or a phi of one operand aliases are replaced by their aliases. -/
theorem foldSimX (hP : hPre f = true) (hW : WfAX f L) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  AliasGen.aliasSim_gen hP hW.locatedMix.located (hW.locatedMix.covered hP) (clientX hP hW)

end sim

/-! ## The check -/

theorem ovfEvalPure_eq (op : OvfOp) (bits x y : Nat) : ovfEvalPure op bits x y = op.eval bits x y := by
  cases op <;> rfl

theorem ovfValPure_eq (op : OvfOp) (w a b : Nat) : ovfValPure op w a b = ovfVal op w a b := by
  cases op <;> rfl

theorem ovfOfPure_eq (s : HStmt) : ovfOfPure s = ovfOf s := by
  rcases s with ⟨ds, i⟩
  unfold ovfOfPure ovfOf
  cases ds with
  | nil => rfl
  | cons d₁ ds' =>
    cases ds' with
    | nil => rfl
    | cons d₂ ds'' =>
      cases ds'' with
      | cons _ _ => rfl
      | nil =>
        cases i with
        | base bi =>
          cases bi with
          | ovf op a b =>
            cases a <;> cases b <;> cases op <;> rfl
          | _ => rfl
        | _ => rfl

theorem ruleXCBMPure_imp_ruleXCBM {tys : Nat → Option Ty} {zdefs sdefs : Nat → Option (Nat × Nat)}
    {C₁ C₂ : Nat → Bool} (hC : ∀ x, C₁ x = true → C₂ x = true)
    {LM : Steps.NatMap Operand} {s : HStmt} {v : Nat} {o : Operand}
    (h : ruleXCBMPure tys zdefs sdefs C₁ LM s v o = true) :
    ruleXCBM tys zdefs sdefs C₂ LM s v o = true := by
  unfold ruleXCBMPure ruleXCBWithPure at h
  unfold ruleXCBM ruleXCBWith
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · left; left; left; left; left; left; left
    simp only [decide_eq_true_eq] at h ⊢
    obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp h
    rw [Option.map_eq_some_iff]
    refine ⟨p, ?_, hpe⟩
    cases hfp : BranchPrune.foldOfPure (s.mapOps (ImmFold.aliasOpM LM)) with
    | some r =>
      rw [hfp, Option.some_or] at hp
      rw [BranchPrune.foldOfPure_sound hfp, Option.some_or]
      exact hp
    | none =>
      rw [hfp, Option.none_or] at hp
      cases hf : ImmFold.foldOf (s.mapOps (ImmFold.aliasOpM LM)) with
      | none => rw [Option.none_or]; exact hp
      | some r =>
        exfalso
        rcases s with ⟨ds, i⟩
        unfold BranchPrune.selfOf at hp
        simp only at hp
        split at hp
        · rename_i v' ty op a b
          cases ha : ImmFold.aliasOpM LM (.var a) <;> cases hb : ImmFold.aliasOpM LM (.var b) <;>
            simp [HStmt.mapOps, HInst.mapOps, Inst.mapOps, ha, hb, ImmFold.foldOf] at hf hfp
          rename_i wa xa wb xb
          simp [BranchPrune.foldOfPure] at hfp
          by_cases hw : wa = wb
          · subst hw; simp at hfp
          · simp [hw] at hf
        · cases hp
  · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))
  · exact .inl (.inl (.inl (.inl (.inl (.inr h)))))
  · exact .inl (.inl (.inl (.inl (.inr h))))
  · exact .inl (.inl (.inl (.inr h)))
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr (by rwa [ovfOfPure_eq] at h))
  · right
    simp only [decide_eq_true_eq] at h ⊢
    rcases s with ⟨ds, i⟩
    cases ds with
    | nil => simp at h
    | cons d ds' =>
      cases ds' with
      | cons _ _ => simp at h
      | nil =>
        cases i with
        | base bi =>
          cases bi with
          | bin op a b =>
            simp only at h ⊢
            obtain ⟨r, hr, hre⟩ := Option.map_eq_some_iff.mp h
            rw [Option.map_eq_some_iff]
            refine ⟨r, ?_, hre⟩
            unfold identityInt at hr ⊢
            split at hr <;> (try split at hr) <;> (try cases hr)
            all_goals rename_i hc; simp [hC _ hc]
          | _ => simp at h
        | _ => simp at h

theorem wfAXBMPure_imp_wfAXBM {Sc : DomScope} {bm : Steps.NatMap HBlock} {dm : Steps.NatMap (Nat × Nat × HStmt)}
    {phiM : Steps.NatMap (HBlock × Phi)} {T : Steps.NatMap Ty} {Z Sx : Steps.NatMap (Nat × Nat)}
    {MM : Steps.NatMap (List AggArg)} {C₁ C₂ : Nat → Bool} (hC : ∀ x, C₁ x = true → C₂ x = true)
    {L : List (Nat × Operand)}
    (h : wfAXBMPure Sc bm dm phiM T Z Sx MM C₁ L = true) :
    wfAXBM Sc bm dm phiM T Z Sx MM C₂ L = true := by
  unfold wfAXBMPure at h
  unfold wfAXBM
  refine List.all_eq_true.mpr fun p hp => ?_
  have h1 := List.all_eq_true.mp h p hp
  simp only [Bool.or_eq_true] at h1 ⊢
  rcases h1 with hstmt | hphi
  · left
    cases hdm : dm.find? p.1 with
    | none => simp [hdm] at hstmt
    | some q =>
      obtain ⟨bId, k, s⟩ := q
      simp only [hdm, Bool.or_eq_true, Bool.and_eq_true] at hstmt ⊢
      rcases hstmt with ⟨hr, hu⟩ | hagg
      · exact .inl ⟨ruleXCBMPure_imp_ruleXCBM hC hr, hu⟩
      · exact .inr hagg
  · exact .inr hphi

/-- Witness-verified `SccpAlias.checkWitness` is sound (`FuncSim` at `Rel.eqSub`). -/
theorem checkWitness_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f₂ : HFunc} {useIntCls : Bool} {L : List (Nat × Operand)}
    (h : checkWitness structs globals f f₂ useIntCls L = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f := by
  subst hc hg
  unfold checkWitness at h
  simp only [ImmFold.mapFuncM_eq, SccpLoad.rewriteLoadsPure_eq, Bool.and_eq_true] at h
  obtain ⟨hP, hP₁, hW, hA, hG⟩ := h
  have hPf : hPre f = true := by simpa [DomScope.hPreWith_of] using hP
  have hWf_of : ∀ (f₁ : HFunc) (hPf₁ : hPre f₁ = true),
      (if L.isEmpty then true else
        wfAXBMPure (DomScope.of f₁) f₁.blockMap f₁.defMap (AliasGen.phiMap f₁) f₁.tyMap
          (Steps.NatMap.ofList (zextsOf f₁)) (Steps.NatMap.ofList (sextsOf f₁))
          (Steps.NatMap.ofList (AggAlias.makesOf f₁)) (if useIntCls then intCls f₁ else fun _ => false) L) = true →
      WfAX f₁ L := fun f₁ hPf₁ hw => by
    cases L with
    | nil => intro v o hl; simp at hl
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hw
      have hC : ∀ x, (if useIntCls then intCls f₁ else fun _ => false) x = true → intCls f₁ x = true := by
        intro x hx; cases useIntCls <;> simp at hx ⊢; exact hx
      exact wfAX_of_wfAXBM hPf₁ (wfAXBMPure_imp_wfAXBM hC hw)
  have hGep : ∀ (fa : HFunc), ((fa == f₂) || GepFold.checkFunc c.structs fa f₂) = true →
      FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ fa := fun fa hgf => by
    rcases Bool.or_eq_true_iff.mp hgf with heq | hgc
    · rw [beq_iff_eq.mp heq]; exact FuncSim.refl (fundH c I) _
    · exact GepFold.checkFunc_sound hgc c I rfl
  by_cases hcl : SccpLoad.hasConstLoad f = true
  · simp only [hcl, ↓reduceIte, Bool.not_true, Bool.false_or] at hP₁ hW hA hG
    have hPf₁ : hPre (SccpLoad.rewriteLoads c.structs c.globals f f₂) = true := by
      simpa [DomScope.hPreWith_of] using hP₁
    have hwf := hWf_of (SccpLoad.rewriteLoads c.structs c.globals f f₂) hPf₁ hW
    have hP' := MapFuncPre.hPreWith_mapFunc hPf₁ (hwf.locatedMix.covered hPf₁)
    exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (hGep _ hG)
      (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
        (AdceH.checkFuncNoPre_sound hP' hA c I rfl rfl)
        (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
          (foldSimX hPf₁ hwf I) (SccpLoad.loadSim hPf f₂ c I)))
  · have hclf : SccpLoad.hasConstLoad f = false := Bool.eq_false_iff.mpr hcl
    simp only [hclf, Bool.false_eq_true, ↓reduceIte] at hW hA hG
    have hwf := hWf_of f hPf hW
    have hP' := MapFuncPre.hPreWith_mapFunc hPf (hwf.locatedMix.covered hPf)
    exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (hGep _ hG)
      (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
        (AdceH.checkFuncNoPre_sound hP' hA c I rfl rfl)
        (foldSimX hPf hwf I))

/-- Witness-parameterized `WfAX` using an explicit validated dominator tree `TD`. -/
def WfAXW (f : HFunc) (TD : Steps.DomTree) (L : List (Nat × Operand)) : Prop :=
  ∀ v o, L.lookup v = some o →
    (∃ (b k : Nat) (blk : HBlock) (s : HStmt), f.block? b = some blk ∧ blk.body[k]? = some s ∧ RuleX f L s v o ∧
      ∀ x, o = .var x → DomAt f.skel TD b k x) ∨
    AggAlias.EntryW f TD L v o ∨ ∃ ba, AliasGen.AtEnterW f TD L ba v o

/-- Witness-parameterized `wfAX_of_wfAXBM`. -/
theorem wfAXW_of_wfAXBM {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {L : List (Nat × Operand)}
    (h : wfAXBM (DomScope.ofWithDom f TD) f.blockMap f.defMap (AliasGen.phiMap f) f.tyMap
      (Steps.NatMap.ofList (zextsOf f)) (Steps.NatMap.ofList (sextsOf f))
      (Steps.NatMap.ofList (AggAlias.makesOf f)) (intCls f) L = true) : WfAXW f TD L := by
  intro v o hl
  have h1 := List.all_eq_true.mp h (v, o) (Steps.mem_of_lookup hl)
  simp only [DomScope.ofWithDom, Bool.or_eq_true] at h1
  rcases h1 with hstmt | hphi
  · cases hdm : f.defMap.find? v with
    | none => rw [hdm] at hstmt; cases hstmt
    | some q =>
      obtain ⟨bId, k, s⟩ := q
      rw [hdm] at hstmt
      simp only [Bool.or_eq_true] at hstmt
      rcases hstmt with hrule | hagg
      · simp only [Bool.and_eq_true, ruleXCBM_eq] at hrule
        obtain ⟨blk, hbm, hbId, hs, -⟩ := HFunc.defMap_mem hdm
        subst hbId
        exact .inl ⟨blk.id, k, blk, s, MemLeg.hblock?_of_memW hP hbm, hs, ruleXCB_sound hrule.1, fun x hx => by
          subst hx
          exact Steps.useOk_sound (hPreWith_ids hP) hrule.2⟩
      · exact .inr (.inl (AggAlias.entryW_of_entryOk hP (AggAlias.entryOk_of_entryOkM hagg)))
  · exact .inr (.inr (AliasGen.atEnter_of_BMW hP hphi))

/-- Witness-parameterized `WfAX.locatedMix`. -/
theorem WfAXW.locatedMixW {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hW : WfAXW f TD L) : AliasGen.LocatedMixW f TD L := fun v o hl => by
  rcases hW v o hl with ⟨b, k, blk, s, hb, hs, hr, hdo⟩ | hE | hE
  · exact .inl ⟨b, k, blk, s, hb, hs, hr.mem, fun _ => hdo⟩
  · obtain ⟨b, k, blk, s, u, j, a, om, ba, ka, blkm, T, ty, args, hb, hs, hx, -, -, -, -, -, -, -, hdo⟩ := hE
    exact .inl ⟨b, k, blk, s, hb, hs, by simp [AggAlias.extractOf_dsts hx], fun _ => hdo⟩
  · exact .inr hE

/-- Witness-parameterized `zextsOf_lookup`. -/
theorem zextsOf_lookupW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {u y K : Nat} (h : (zextsOf f).lookup u = some (y, K)) :
    ∃ (ba ka : Nat) (blk : HBlock) (s : HStmt), f.block? ba = some blk ∧ blk.body[ka]? = some s ∧
      zextOf f s = some (u, y, K) := by
  obtain ⟨s, hs, hz⟩ := List.mem_filterMap.mp (Steps.mem_of_lookup h)
  rw [zextOfT_eq] at hz
  obtain ⟨b, hb, hsb⟩ := List.mem_flatMap.mp hs
  obtain ⟨ka, hka⟩ := List.mem_iff_getElem?.mp hsb
  exact ⟨b.id, ka, b, s, MemLeg.hblock?_of_memW hP hb, hka, hz⟩

/-- Witness-parameterized `sextsOf_lookup`. -/
theorem sextsOf_lookupW {f : HFunc} {TD : Steps.DomTree} (hP : hPreWith f.skel TD = true)
    {u y K : Nat} (h : (sextsOf f).lookup u = some (y, K)) :
    ∃ (ba ka : Nat) (blk : HBlock) (s : HStmt), f.block? ba = some blk ∧ blk.body[ka]? = some s ∧
      sextOf f s = some (u, y, K) := by
  obtain ⟨s, hs, hz⟩ := List.mem_filterMap.mp (Steps.mem_of_lookup h)
  rw [sextOfT_eq] at hz
  obtain ⟨b, hb, hsb⟩ := List.mem_flatMap.mp hs
  obtain ⟨ka, hka⟩ := List.mem_iff_getElem?.mp hsb
  exact ⟨b.id, ka, b, s, MemLeg.hblock?_of_memW hP hb, hka, hz⟩

/-- Witness-parameterized `aliasOp_dom`. -/
theorem aliasOp_domW {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hC : AliasGen.CoveredW f TD L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {a : Operand}
    (ha : a ∈ s.inst.ops) {u : Nat} (hu : aliasOp L a = .var u) : DomAt f.skel TD b k u := by
  cases a with
  | imm w n => cases hu
  | var x =>
    cases hl : L.lookup x with
    | none =>
      simp only [aliasOp, hl, Option.getD_none, Operand.var.injEq] at hu
      subst hu
      exact MemLeg.ops_domAtW hP hb hr hs (.var x) (by rw [← MemLeg.HInst.ops_eq_args]; exact ha) x rfl
    | some t =>
      simp only [aliasOp, hl, Option.getD_some] at hu
      subst hu
      exact (hC x u hl b blk hb hr).1 k s hs ha

/-- Witness-parameterized `obl_of_rule`. -/
theorem obl_of_ruleW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hC : AliasGen.CoveredW f TD L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    {st st' : H.State} {vals : List H.Val} (hα : AliasGen.AliasPointW f TD L b k e)
    (hd : DefFacts.DefPointW (zextSpec c f) f TD b k e st)
    (hds : DefFacts.DefPointW (sextSpec c f) f TD b k e st) (hfit : EnvFits c.structs f e)
    (hst : HStep c I e st s (.ok vals st')) {v : Nat} {o : Operand} (hrule : AliasRule f L s v o) :
    FoldRules.Obl s.dsts v vals e o := by
  obtain ⟨ty, hty⟩ := hrule.dsts
  have hag := AliasGen.stmt_agreeW hP hC hb hr hs hα
  rcases hrule with h | h | h | h
  · obtain ⟨w, n, hf, rfl⟩ := foldR_eq h
    exact FoldRules.obl_single hty ⟨_, hstep_foldA hst hf hag, rfl⟩
  · obtain ⟨t, op, a, a', rfl, hrec⟩ := identR_eq h
    exact FoldRules.hid_identity_obl (fitAt_tysOf hfit) (hag a (by simp [HInst.ops, Inst.args]))
      (hag a' (by simp [HInst.ops, Inst.args])) hrec hst
  · obtain ⟨t, a, M, rfl, hrec⟩ := truncR_eq h
    have ha : a ∈ HInst.ops (.base (.cast .trunc a (.int M))) := by simp [HInst.ops, Inst.args]
    refine FoldRules.hid_truncZext_obl (fitAt_tysOf hfit) (hag a ha) hrec (fun u y K hru hz => ?_) hst
    obtain ⟨bz, kz, blz, sz, hbz, hsz, hzo⟩ := zextsOf_lookupW hP hz
    have hsupp : (zextSpec c f).supp sz = true := by simp [zextSpec, hzo]
    obtain ⟨tz, Mz, rfl, -⟩ := zextOf_eq hzo
    obtain ⟨-, w, hw, hv⟩ := hd bz kz blz _ hbz hsz hsupp u (by simp) (aliasOp_domW hP hC hb hr hs ha hru)
    have hv' : (e[y]?).bind (zextVal K) = some w := hv
    obtain ⟨yv, hy, hyv⟩ := Option.bind_eq_some_iff.mp hv'
    exact ⟨yv, hy, by rw [hw, hyv]⟩
  · obtain ⟨t, a, M, rfl, hrec⟩ := sextR_eq h
    have ha : a ∈ HInst.ops (.base (.cast .trunc a (.int M))) := by simp [HInst.ops, Inst.args]
    refine FoldRules.hid_truncSext_obl (fitAt_tysOf hfit) (hag a ha) hrec (fun u y K hru hz => ?_) hst
    obtain ⟨bz, kz, blz, sz, hbz, hsz, hzo⟩ := sextsOf_lookupW hP hz
    have hsupp : (sextSpec c f).supp sz = true := by simp [sextSpec, hzo]
    obtain ⟨tz, Mz, rfl, -⟩ := sextOf_eq hzo
    obtain ⟨-, w, hw, hv⟩ := hds bz kz blz _ hbz hsz hsupp u (by simp) (aliasOp_domW hP hC hb hr hs ha hru)
    have hv' : (e[y]?).bind (sextVal K) = some w := hv
    obtain ⟨yv, hy, hyv⟩ := Option.bind_eq_some_iff.mp hv'
    exact ⟨yv, hy, by rw [hw, hyv]⟩

/-- Witness-parameterized `obl_mask`. -/
theorem obl_maskW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hC : AliasGen.CoveredW f TD L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    {st st' : H.State} {vals : List H.Val} (hα : AliasGen.AliasPointW f TD L b k e)
    (hd : DefFacts.DefPointW (zextSpec c f) f TD b k e st) (hfit : EnvFits c.structs f e)
    (hst : HStep c I e st s (.ok vals st')) {v : Nat} {o : Operand}
    (h : maskR (tysOf f) (fun u => (zextsOf f).lookup u) L s = some (v, o)) : FoldRules.Obl s.dsts v vals e o := by
  obtain ⟨t, a, w, m, u, y, K, M, rfl, ha, hz, hty, hm, rfl⟩ := maskR_eq h
  refine FoldRules.obl_single rfl ?_
  have hao : a ∈ HInst.ops (.base (.bin .and a (.imm w m))) := by simp [HInst.ops, Inst.args]
  have hau : H.evalOp e a = e[u]? := by
    rw [← AliasGen.stmt_agreeW hP hC hb hr hs hα a hao, ha]
    rfl
  obtain ⟨bz, kz, blz, sz, hbz, hsz, hzo⟩ := zextsOf_lookupW hP hz
  have hsupp : (zextSpec c f).supp sz = true := by simp [zextSpec, hzo]
  obtain ⟨tz, Mz, rfl, htyz, -, hMz⟩ := zextOf_eq hzo
  rw [hty, Option.some.injEq, Ty.int.injEq] at htyz
  subst htyz
  obtain ⟨-, wu, hwu, hv⟩ := hd bz kz blz _ hbz hsz hsupp u (by simp) (aliasOp_domW hP hC hb hr hs hao ha)
  have hv' : (e[y]?).bind (zextVal K) = some wu := hv
  obtain ⟨yv, hy, hyv⟩ := Option.bind_eq_some_iff.mp hv'
  obtain ⟨n, rfl, hn⟩ := FoldRules.fit_int (fitAt_tysOf hfit y _ yv hty hy) hMz
  simp only [zextVal, Option.some.injEq] at hyv
  subst hyv
  have hwM : wrap K (n : Int) < 2 ^ M := by
    by_cases hnK : n < 2 ^ K
    · rw [FoldRules.wrap_of_lt hnK]
      exact hn
    · refine lt_of_lt_of_le (AdceH.wrap_lt K n) (Nat.pow_le_pow_right (by decide) ?_)
      by_contra hc
      exact hnK (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
  cases hst with
  | ok hi =>
    obtain ⟨x, x', r, hx, -, hx', -, hr', rfl, -⟩ := FoldRules.stepInst_bin_ok.mp hi
    rw [hau, hwu, Option.some.injEq] at hx
    subst hx
    simp only [H.evalOp, Option.some.injEq] at hx'
    subst hx'
    refine ⟨_, rfl, ?_⟩
    show e[u]? = some r
    rw [hwu]
    by_cases hKw : K = w
    · subst hKw
      rw [FoldRules.binVal_int rfl, Option.some.injEq] at hr'
      subst hr'
      simp only [BinOp.eval, and_mask hwM hm]
    · simp [H.binVal, H.Val.bits, hKw] at hr'
  | alloca hs' => cases hs'
  | objAlloc hs' => cases hs'
  | malloc hs' => cases hs'

/-- Witness-parameterized `obl_ovf`. -/
theorem obl_ovfW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st' : H.State} {vals : List H.Val} {v : Nat} {o : Operand}
    (hag : ∀ a ∈ s.inst.ops, H.evalOp e (aliasOp L a) = H.evalOp e a) (hst : HStep c I e st s (.ok vals st'))
    (h : ovfR L s v o = true) : FoldRules.Obl s.dsts v vals e o := by
  obtain ⟨v₁, w₁, n₁, v₂, w₂, n₂, hf, hv⟩ := ovfR_eq h
  obtain ⟨t₁, t₂, hd⟩ := ovfOf_dsts hf
  have hd' : s.dsts = [(v₁, t₁), (v₂, t₂)] := hd
  have h' : HStep c I e st (s.mapOps (aliasOp L)) (.ok vals st') := by
    cases hst with
    | ok hi =>
      refine .ok ?_
      show H.stepInst c I e st (s.inst.mapOps (aliasOp L)) = _
      rw [stepInst_mapOps c I st (aliasOp L) s.inst hag]
      exact hi
    | alloca hsi _ _ _ => rw [ovfOf_mapOps_eq_none (fun _ _ _ h => by rw [hsi] at h; cases h)] at hf; cases hf
    | objAlloc hsi _ _ _ => rw [ovfOf_mapOps_eq_none (fun _ _ _ h => by rw [hsi] at h; cases h)] at hf; cases hf
    | malloc hsi _ _ _ _ _ => rw [ovfOf_mapOps_eq_none (fun _ _ _ h => by rw [hsi] at h; cases h)] at hf; cases hf
  obtain ⟨rfl, -⟩ := hstep_ovf h' hf
  have hnd := AliasGen.stmt_dsts_nodupW hP hb hs
  rw [hd'] at hnd ⊢
  intro j hj
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · match j, hj with
    | 0, _ => exact ⟨_, rfl, rfl⟩
    | 1, hj =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hj
      subst hj
      simp at hnd
    | j + 2, hj => simp at hj
  · match j, hj with
    | 1, _ => exact ⟨_, rfl, rfl⟩
    | 0, hj =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hj
      subst hj
      simp at hnd
    | j + 2, hj => simp at hj

/-- Witness-parameterized `obl_of_ruleX`. -/
theorem obl_of_ruleXW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hC : AliasGen.CoveredW f TD L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    {st st' : H.State} {vals : List H.Val} (hα : AliasGen.AliasPointW f TD L b k e)
    (hd : DefFacts.DefPointW (zextSpec c f) f TD b k e st)
    (hds : DefFacts.DefPointW (sextSpec c f) f TD b k e st) (hfit : EnvFits c.structs f e)
    (hI : StoFwd.IntEnv (intCls f) e) (hst : HStep c I e st s (.ok vals st')) {v : Nat} {o : Operand}
    (hrule : RuleX f L s v o) : FoldRules.Obl s.dsts v vals e o := by
  rcases hrule with h | h | h | h | h
  · exact obl_of_ruleW hP hC hb hr hs hα hd hds hfit hst h
  · exact obl_not (AliasGen.stmt_agreeW hP hC hb hr hs hα) hst h
  · exact obl_maskW hP hC hb hr hs hα hd hfit hst h
  · exact obl_ovfW hP hb hs (AliasGen.stmt_agreeW hP hC hb hr hs hα) hst h
  · exact obl_int hI (AliasGen.stmt_agreeW hP hC hb hr hs hα) hst h

/-- Witness-parameterized `hidX`. -/
theorem hidXW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hW : WfAXW f TD L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (TD.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    {st st' : H.State} {vals : List H.Val} (hα : AliasGen.AliasPointW f TD L b k e)
    (hd : DefFacts.DefPointW (zextSpec c f) f TD b k e st)
    (hds : DefFacts.DefPointW (sextSpec c f) f TD b k e st)
    (hdm : DefFacts.DefPointW (AggAlias.makeSpec c) f TD b k e st)
    (hfit : EnvFits c.structs f e) (hI : StoFwd.IntEnv (intCls f) e) (hst : HStep c I e st s (.ok vals st')) :
    ∀ v o, L.lookup v = some o → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w := by
  intro v o hl j hj
  rcases hW v o hl with ⟨ba, ka, bk, sv, hbl, hsv, hrule, -⟩ | hE | ⟨ba, bl, φ, hbl, hφ, rfl, -⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hbl hsv hrule.mem hb hs (mem_of_idx hj)
    exact obl_of_ruleXW hP (hW.locatedMixW.covered hP) hb hr hs hα hd hds hfit hI hst hrule j hj
  · have hE' := hE
    obtain ⟨b₀, k₀, blk₀, s₀, u, j₀, a, om, ba, ka, blkm, T, ty, args, hb₀, hs₀, hx, -⟩ := hE'
    have hds₀ := AggAlias.extractOf_dsts hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hb₀ hs₀ (by simp [hds₀]) hb hs (mem_of_idx hj)
    refine AggAlias.hid_extractW hP (fun v' o' hl' hv' => ?_) hb hr hs hα hdm hst v o hl j hj
    rw [hds₀, List.mem_singleton] at hv'
    subst hv'
    rw [hl, Option.some.injEq] at hl'
    subst hl'
    exact hE
  · exact ((phiAt_of_hblock hbl hφ).not_stmt (MemLeg.uniqueDefs_ofW hP) (stmtAt_of_hblock hb hs (mem_of_idx hj))).elim

/-- Witness-parameterized `hid_callX`. -/
theorem hid_callXW {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hW : WfAXW f TD L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {v : Nat} {o : Operand} (hl : L.lookup v = some o) (hvm : v ∈ s.dsts.map (·.1)) :
    False := by
  rcases hW v o hl with ⟨b₀, k₀, blk₀, s₀, hb₀, hs₀, hrule, -⟩ | hE | ⟨ba, bl, φ, hbl, hφ, rfl, -⟩
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hb₀ hs₀ hrule.mem hb hs hvm
    exact hrule.not_call hsi
  · obtain ⟨b₀, k₀, blk₀, s₀, u, j₀, a, om, ba, ka, blkm, T, ty, args, hb₀, hs₀, hx, -⟩ := hE
    obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hb₀ hs₀ (by simp [AggAlias.extractOf_dsts hx]) hb hs hvm
    obtain ⟨tyv, -, hinst⟩ := AggAlias.extractOf_inst hx
    rw [hinst] at hsi
    cases hsi
  · exact (phiAt_of_hblock hbl hφ).not_stmt (MemLeg.uniqueDefs_ofW hP) (stmtAt_of_hblock hb hs hvm)

/-- Witness-parameterized `clientX`. -/
def clientXW {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hW : WfAXW f TD L) : AliasGen.ClientW f TD L c I where
  P b k e := (∀ st, DefFacts.DefPointW (zextSpec c f) f TD b k e st) ∧
    (∀ st, DefFacts.DefPointW (sextSpec c f) f TD b k e st) ∧
    (∀ st, DefFacts.DefPointW (AggAlias.makeSpec c) f TD b k e st) ∧
    EnvFits c.structs f e ∧ StoFwd.IntEnv (intCls f) e ∧ PointInvW f TD c.structs b k e
  stepOk hb hr hs _ hd hst hbv :=
    ⟨fun _ => DefFacts.defPointW_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (zextSpec c f).run hsupp hd.2.2.2.1 hst; ⟨w, hw, hv⟩,
      fun _ => DefFacts.defPointW_succ hP hb hr hs (hd.2.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (sextSpec c f).run hsupp hd.2.2.2.1 hst; ⟨w, hw, hv⟩,
      fun _ => DefFacts.defPointW_succ hP hb hr hs (hd.2.2.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (AggAlias.makeSpec c).run hsupp trivial hst; ⟨w, hw, hv⟩,
      EnvFits.bindVals (declsNodup_of_hPreWith hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.2.2.1 hbv,
      StoFwd.intEnv_step (intOk_intCls f) (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd.2.2.2.2.1
        (stmt_usesW hP hb hr hs hd.2.2.2.2.2) hst hbv, point_succW hP hb hs hd.2.2.2.2.2 hbv⟩
  stepCall hb hr hs _ hd hsi hbv :=
    ⟨fun _ => DefFacts.defPointW_succ hP hb hr hs (hd.1 _) hbv fun hsupp => (zextSpec_not_call hsi hsupp).elim,
      fun _ => DefFacts.defPointW_succ hP hb hr hs (hd.2.1 _) hbv fun hsupp => (sextSpec_not_call hsi hsupp).elim,
      fun _ => DefFacts.defPointW_succ hP hb hr hs (hd.2.2.1 _) hbv fun hsupp => (makeSpec_not_call hsi hsupp).elim,
      EnvFits.bindVals (declsNodup_of_hPreWith hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.2.2.1 hbv,
      StoFwd.intEnv_call (intOk_intCls f) (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hsi hd.2.2.2.2.1 hbv,
      point_succW hP hb hs hd.2.2.2.2.2 hbv⟩
  hidStep hb hr hs hα hd hst hbv :=
    AliasGen.completes_of_idxW hP hW.locatedMixW hb hr hs hbv
      (hidXW hP hW hb hr hs hα (hd.1 _) (hd.2.1 _) (hd.2.2.1 _) hd.2.2.2.1 hd.2.2.2.2.1 hst)
  hidCall hb hr hs _ _ hsi hbv := AliasGen.completes_of_idxW hP hW.locatedMixW hb hr hs hbv
    fun _ _ hl _ hj => (hid_callXW hP hW hb hs hsi hl (mem_of_idx hj)).elim
  Pb e prev _ := (∀ st, DefFacts.DefBlkW (zextSpec c f) f TD e st prev) ∧
    (∀ st, DefFacts.DefBlkW (sextSpec c f) f TD e st prev) ∧
    (∀ st, DefFacts.DefBlkW (AggAlias.makeSpec c) f TD e st prev) ∧
    EnvFits c.structs f e ∧ StoFwd.IntEnv (intCls f) e
  zero hb hi _ hpb he :=
    ⟨fun _ => DefFacts.defPointW_zero hP hb hi (hpb.1 _) he,
      fun _ => DefFacts.defPointW_zero hP hb hi (hpb.2.1 _) he,
      fun _ => DefFacts.defPointW_zero hP hb hi (hpb.2.2.1 _) he,
      EnvFits.enter (declsNodup_of_hPreWith hP) (List.mem_of_find?_eq_some hb) hpb.2.2.2.1 (by rw [← enter_eq c I]; exact he),
      StoFwd.intEnv_enter (intOk_intCls f) (List.mem_of_find?_eq_some hb) he hpb.2.2.2.2,
      point_zeroW hP hi hb (by rw [← enter_eq c I]; exact he)⟩
  edge hb _ _ hd _ := ⟨fun _ => DefFacts.defPointW_edge hb (hd.1 _), fun _ => DefFacts.defPointW_edge hb (hd.2.1 _),
    fun _ => DefFacts.defPointW_edge hb (hd.2.2.1 _), hd.2.2.2.1, hd.2.2.2.2.1⟩
  init _ hbv := ⟨(fun _ _ hp => by cases hp), (fun _ _ hp => by cases hp), (fun _ _ hp => by cases hp),
    EnvFits.entry (I := I) (declsNodup_of_hPreWith hP) hbv, StoFwd.intEnv_init (intOk_intCls f) hbv⟩

/-- Witness-parameterized `foldSimX`. -/
theorem foldSimXW {c : H.Ctx} {f : HFunc} {TD : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith f.skel TD = true) (hW : WfAXW f TD L) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  AliasGen.aliasSim_genW hP hW.locatedMixW.located (hW.locatedMixW.covered hP) (clientXW hP hW)

/-- Soundness of `SccpAlias.checkWitnessWithDom`. -/
theorem checkWitnessWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {TD : Steps.DomTree} {f f₂ : HFunc} {useIntCls : Bool} {L : List (Nat × Operand)}
    (h : checkWitnessWithDom structs globals TD f f₂ useIntCls L = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f := by
  subst hc hg
  unfold checkWitnessWithDom at h
  simp only [ImmFold.mapFuncM_eq, SccpLoad.rewriteLoadsPure_eq, Bool.and_eq_true] at h
  obtain ⟨hP, hP₁, hW, hA, hG⟩ := h
  have hPf : hPreWith f.skel TD = true := by simpa [DomScope.ofWithDom] using hP
  have hWf_of : ∀ (f₁ : HFunc) (hPf₁ : hPreWith f₁.skel TD = true),
      (if L.isEmpty then true else
        wfAXBMPure (DomScope.ofWithDom f₁ TD) f₁.blockMap f₁.defMap (AliasGen.phiMap f₁) f₁.tyMap
          (Steps.NatMap.ofList (zextsOf f₁)) (Steps.NatMap.ofList (sextsOf f₁))
          (Steps.NatMap.ofList (AggAlias.makesOf f₁)) (if useIntCls then intCls f₁ else fun _ => false) L) = true →
      WfAXW f₁ TD L := fun f₁ hPf₁ hw => by
    cases L with
    | nil => intro v o hl; simp at hl
    | cons hd tl =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hw
      have hC : ∀ x, (if useIntCls then intCls f₁ else fun _ => false) x = true → intCls f₁ x = true := by
        intro x hx; cases useIntCls <;> simp at hx ⊢; exact hx
      exact wfAXW_of_wfAXBM hPf₁ (wfAXBMPure_imp_wfAXBM hC hw)
  have hGep : ∀ (fa : HFunc), ((fa == f₂) || GepFold.checkFunc c.structs fa f₂) = true →
      FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ fa := fun fa hgf => by
    rcases Bool.or_eq_true_iff.mp hgf with heq | hgc
    · rw [beq_iff_eq.mp heq]; exact FuncSim.refl (fundH c I) _
    · exact GepFold.checkFunc_sound hgc c I rfl
  by_cases hcl : SccpLoad.hasConstLoad f = true
  · simp only [hcl, ↓reduceIte, Bool.not_true, Bool.false_or] at hP₁ hW hA hG
    have hPf₁ : hPreWith (SccpLoad.rewriteLoads c.structs c.globals f f₂).skel TD = true := by
      simpa [DomScope.ofWithDom] using hP₁
    have hwf := hWf_of (SccpLoad.rewriteLoads c.structs c.globals f f₂) hPf₁ hW
    have hP' := MapFuncPre.hPreWith_mapFunc hPf₁ (hwf.locatedMixW.covered hPf₁)
    exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (hGep _ hG)
      (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
        (AdceH.checkFuncNoPre_sound hP' hA c I rfl rfl)
        (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
          (foldSimXW hPf₁ hwf I) (SccpLoad.loadSimW hPf f₂ c I)))
  · have hclf : SccpLoad.hasConstLoad f = false := Bool.eq_false_iff.mpr hcl
    simp only [hclf, Bool.false_eq_true, ↓reduceIte] at hW hA hG
    have hwf := hWf_of f hPf hW
    have hP' := MapFuncPre.hPreWith_mapFunc hPf (hwf.locatedMixW.covered hPf)
    exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (hGep _ hG)
      (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
        (AdceH.checkFuncNoPre_sound hP' hA c I rfl rfl)
        (foldSimXW hPf hwf I))

/-- The check of a pair: the static loads made `bitcast`s of their immediates (hop L), hop A, the dead statements removed, and the
    `gep`s with zero indices made `bitcast`s. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f₂ : HFunc) : Bool :=
  let Sc₀ := DomScope.of f
  hPreWith Sc₀.skel Sc₀.dom &&
    let hasCL := SccpLoad.hasConstLoad f
    let f₁ := if hasCL then SccpLoad.rewriteLoads structs globals f f₂ else f
    let Sc := if hasCL then DomScope.of f₁ else Sc₀
    (!hasCL || hPreWith Sc.skel Sc.dom) &&
      let bm := f₁.blockMap
      let dm := f₁.defMap
      let phiM := AliasGen.phiMap f₁
      let T := f₁.tyMap
      let Z := Steps.NatMap.ofList (zextsOf f₁)
      let Sx := Steps.NatMap.ofList (sextsOf f₁)
      let MM := Steps.NatMap.ofList (AggAlias.makesOf f₁)
      let C := intCls f₁
      let L := aliasesOfWith f₁ f₂ Sc bm phiM T Z Sx MM C
      wfAXBM Sc bm dm phiM T Z Sx MM C L &&
        let g := ImmFold.mapFuncM L f₁
        let fa := dropLost g f₂
        AdceH.checkFunc structs globals g fa && GepFold.checkFunc structs fa f₂

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f₂ : HFunc}
    (h : checkFunc structs globals f f₂ = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f := by
  subst hc hg
  unfold checkFunc at h
  simp only [ImmFold.mapFuncM_eq, Bool.and_eq_true] at h
  obtain ⟨hP, hP₁, hw, hA, hG⟩ := h
  have hPf : hPre f = true := by simpa [DomScope.hPreWith_of] using hP
  by_cases hcl : SccpLoad.hasConstLoad f = true
  · simp only [hcl, ↓reduceIte, Bool.not_true, Bool.false_or] at hP₁ hw hA hG
    have hPf₁ : hPre (SccpLoad.rewriteLoads c.structs c.globals f f₂) = true := by
      simpa [DomScope.hPreWith_of] using hP₁
    have hwf : WfAX (SccpLoad.rewriteLoads c.structs c.globals f f₂) _ := wfAX_of_wfAXBM hPf₁ hw
    exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (GepFold.checkFunc_sound hG c I rfl)
      (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
        (AdceH.checkFunc_sound hA c I rfl rfl)
        (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
          (foldSimX hPf₁ hwf I) (SccpLoad.loadSim hPf f₂ c I)))
  · have hclf : SccpLoad.hasConstLoad f = false := Bool.eq_false_iff.mpr hcl
    simp only [hclf, Bool.false_eq_true, ↓reduceIte] at hw hA hG
    have hwf : WfAX f _ := wfAX_of_wfAXBM hPf hw
    exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (GepFold.checkFunc_sound hG c I rfl)
      (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
        (AdceH.checkFunc_sound hA c I rfl rfl)
        (foldSimX hPf hwf I))

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eqSub (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl)
    (fun I out out₀ hh => by
      have : out = out₀ := hh
      subst this
      exact H.OutRefines.refl _) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundH (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundH (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-- Why `checkFunc` refuses the pair, as a short reason (nothing is proved about it). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f₂ : HFunc) : Option String :=
  if !hPre f then some "the input is not in strict SSA form"
  else
    let f₁ := SccpLoad.rewriteLoads structs globals f f₂
    if !hPre f₁ then some "the input with its static loads rewritten is not in strict SSA form"
    else if f₁.blocks.any fun b => b.body.any fun s => (s.inst matches .constLoad ..) && s.dsts.any fun d => !f₂.ids.contains d.1 then
      some "a const.load the output lacks is not a static load that folds to an immediate"
    else
      let L := aliasesOf f₁ f₂
      if !wfAXB f₁ L then
        some "an alias is not what a rule gives at the statement that defines it, the field of a make in scope, or a phi of one operand"
      else
        let g := mapFunc L f₁
        let fa := dropLost g f₂
        if !AdceH.checkFunc structs globals g fa then
          some s!"a statement the output lacks is not a fold, or its value is still used: {(AdceH.whyFunc structs globals g fa).getD ""}"
        else if !GepFold.checkFunc structs fa f₂ then
          some "the output is not the input with the folds, the dead statements removed and the zero-index geps made bitcasts"
        else none

end Fe.Sonatina.Stage3.Place.SccpAlias
