import Fe.Sonatina.Cfg.AddFreshCheck
import Fe.Sonatina.Cfg.AdceHCheck
import Fe.Sonatina.Stage3.Steps.AliasGenCheck
import Fe.Sonatina.Stage3.Steps.BranchPruneConstCheck
import Fe.Sonatina.Stage3.Steps.LicmHoistCheck
import Fe.Sonatina.Stage3.Steps.SccpAliasCheck

/-!
# Lightweight `Gvn` checker definitions

Pure executable definitions, `Gvn.Scope`, and Mathlib-free checkers (`checkFuncPure`,
`checkWitnessPure`, `planWitness`) for `Gvn` (zero dependency on `H.Sem`, `EVMLean`, or `Mathlib`).
-/

namespace Fe.Sonatina.Stage3.Place.Gvn

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (NatMap)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp)
open Fe.Sonatina.Stage3.Place.SccpAlias (tysOf identR orderOf)
open Fe.Sonatina.Stage3.Place.LicmHoist (classOk)

/-- The width of a value declared at a scalar type: `iN`'s, a pointer's 256. -/
def scalarBits : Ty → Option Nat
  | .int n => some n
  | .ptr _ => some 256
  | _ => none

/-! ## The G2c rules -/

/-- The results of the single-result `evm_mload_bytes` statements of `f`: integers of 256 bits wherever bound (`stepInst_mloadBytes`,
    `intSrcs_step`). -/
def intSrcs (f : HFunc) : List Nat :=
  f.blocks.flatMap fun b => b.body.filterMap fun s => match s.dsts, s.inst with
    | [(x, _)], .mloadBytes .. => some x
    | _, _ => none

/-- The instruction of the statement of `f` that defines `y` alone. -/
def defInst (f : HFunc) (y : Nat) : Option HInst :=
  (f.blocks.findSome? fun b => b.body.find? fun (s : HStmt) => s.dsts.map (·.1) == [y]).map (·.inst)

theorem dsts_single {s : HStmt} {y : Nat} (h : s.dsts.map (·.1) = [y]) : ∃ ty, s.dsts = [(y, ty)] := by
  rcases hm : s.dsts with _ | ⟨d, _ | ⟨d', ds⟩⟩
  · simp [hm] at h
  · simp only [hm, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact ⟨d.2, by rw [← h]⟩
  · simp [hm] at h

/-- The result and the instruction of a statement of one result. -/
def instOf (s : HStmt) : Option (Nat × HInst) :=
  match s.dsts with
  | [(y, _)] => some (y, s.inst)
  | _ => none

/-- The results and instructions of the single-result statements of `f`, in order: `defInst f` as a list (`lookup_defInsts`). -/
def defInsts (f : HFunc) : List (Nat × HInst) := f.blocks.flatMap fun b => b.body.filterMap instOf

theorem lookup_body (y : Nat) : ∀ ss : List HStmt,
    (ss.filterMap instOf).lookup y = (ss.find? fun s => s.dsts.map (·.1) == [y]).map (·.inst)
  | [] => rfl
  | ⟨ds, i⟩ :: ss => by
    have ih := lookup_body y ss
    rcases ds with _ | ⟨⟨y', ty⟩, _ | ⟨d, ds⟩⟩
    · simpa [List.filterMap_cons, instOf] using ih
    · by_cases h : y' = y
      · subst h
        simp [instOf]
      · have h1 : (y == y') = false := by simp [Ne.symm h]
        have h2 : ([y'] == [y]) = false := by simp [h]
        simp only [List.filterMap_cons, instOf, List.find?_cons, List.lookup_cons, List.map_cons, List.map_nil, h1, h2]
        exact ih
    · simpa [List.filterMap_cons, instOf] using ih

theorem lookup_blocks (y : Nat) : ∀ bs : List HBlock,
    (bs.flatMap fun b => b.body.filterMap instOf).lookup y =
      (bs.findSome? fun b => b.body.find? fun (s : HStmt) => s.dsts.map (·.1) == [y]).map (·.inst)
  | [] => rfl
  | b :: bs => by
    rw [List.flatMap_cons, List.lookup_append, lookup_blocks y bs, lookup_body, List.findSome?_cons]
    cases b.body.find? fun s => s.dsts.map (·.1) == [y] <;> rfl

theorem lookup_defInsts (f : HFunc) (y : Nat) : (defInsts f).lookup y = defInst f y :=
  lookup_blocks y f.blocks

/-! ## What the rules read of a function -/

/-- What the rules read of a function, bound once (`Scope.of`).  Every check binds it once per function and passes it to each call it
    makes; the default `Scope.of f` of `targetOk` serves only the statements of the proofs (audited texts), never a check. -/
structure Scope extends DomScope where
  /-- The declared types, by value. -/
  tys : NatMap Ty
  /-- The integers of `intSrcs`. -/
  ints : List Nat
  /-- The instructions of the single-result statements, by result. -/
  insts : NatMap HInst
  /-- Every statement of `f`, indexed by each destination id. -/
  stmtDefs : NatMap (Nat × Nat × HStmt)

/-- What the rules read of `f`. -/
def Scope.of (f : HFunc) : Scope :=
  ⟨DomScope.of f, f.tyMap, intSrcs f, .ofList (defInsts f), f.defMap⟩

/-- The declared type of `x`. -/
def Scope.ty (S : Scope) (x : Nat) : Option Ty := S.tys.find? x

/-- The instruction of the statement that defines `y` alone. -/
def Scope.inst (S : Scope) (y : Nat) : Option HInst := S.insts.find? y

theorem Scope.ty_of (f : HFunc) : (Scope.of f).ty = tysOf f :=
  funext fun x => Steps.NatMap.find?_ofList (Cfg.declsOf f) x

theorem Scope.inst_of (f : HFunc) : (Scope.of f).inst = defInst f :=
  funext fun y => (Steps.NatMap.find?_ofList (defInsts f) y).trans (lookup_defInsts f y)

theorem Scope.ints_of (f : HFunc) : (Scope.of f).ints = intSrcs f := rfl

/-- `x` when the definition `i` of `y` is `add x k` or `add k x`, `k` the immediate `imm w k` and `x` declared (`ty`, the declared
    types). -/
def addOf (ty : Nat → Option Ty) (i : HInst) (w k : Nat) : Option Operand :=
  match i with
  | .base (.bin .add (.var x) (.imm w' k')) => if w' = w ∧ k' = k ∧ (ty x).isSome then some (.var x) else none
  | .base (.bin .add (.imm w' k') (.var x)) => if w' = w ∧ k' = k ∧ (ty x).isSome then some (.var x) else none
  | _ => none

/-- `x` when the definition `i` of `y` is `sub x k`, `k` the immediate `imm w k` and `x` declared. -/
def subOf (ty : Nat → Option Ty) (i : HInst) (w k : Nat) : Option Operand :=
  match i with
  | .base (.bin .sub (.var x) (.imm w' k')) => if w' = w ∧ k' = k ∧ (ty x).isSome then some (.var x) else none
  | _ => none

/-- Cancellation by an immediate `k`: `sub y k` with `y = add x k` or `add k x`, and `add y k`, `add k y` with `y = sub x k`, are `x`
    (`ins`, the instructions of the single-result statements). -/
def cancelOf (ty : Nat → Option Ty) (ins : Nat → Option HInst) : HInst → Option Operand
  | .base (.bin .sub (.var y) (.imm w k)) => (ins y).bind (addOf ty · w k)
  | .base (.bin .add (.var y) (.imm w k)) => (ins y).bind (subOf ty · w k)
  | .base (.bin .add (.imm w k) (.var y)) => (ins y).bind (subOf ty · w k)
  | _ => none

/-- `k` wrapped to its width when the definition `i` of `y` is `add k x` or `add x k`, `x` declared. -/
def addBackOf (ty : Nat → Option Ty) (i : HInst) (x : Nat) : Option Operand :=
  match i with
  | .base (.bin .add (.imm w k) (.var x')) => if x' = x ∧ (ty x).isSome then some (.imm w (k % 2 ^ w)) else none
  | .base (.bin .add (.var x') (.imm w k)) => if x' = x ∧ (ty x).isSome then some (.imm w (k % 2 ^ w)) else none
  | _ => none

/-- `sub x x` is the zero of `x`'s declared width; `sub y x` with `y = add k x` or `add x k` is `k`. -/
def subSelfOf (ty : Nat → Option Ty) (ins : Nat → Option HInst) : HInst → Option Operand
  | .base (.bin .sub (.var y) (.var x)) =>
    if y = x then ((ty x).bind scalarBits).map (.imm · 0) else (ins y).bind (addBackOf ty · x)
  | _ => none

/-- `shr 0 x` and `shl 0 x` of an integer `x` of `X` (declared) are `x`. -/
def shiftZeroOf (ty : Nat → Option Ty) (X : List Nat) : HInst → Option Operand
  | .base (.bin .shr (.imm _ 0) (.var x)) => if X.contains x && (ty x).isSome then some (.var x) else none
  | .base (.bin .shl (.imm _ 0) (.var x)) => if X.contains x && (ty x).isSome then some (.var x) else none
  | _ => none

/-- c4z: `sub x 0` is `x`, `x` declared (an integer of its width, or a pointer, whose origin `sub` with the pointer first keeps). -/
def subZeroOf (ty : Nat → Option Ty) : HInst → Option Operand
  | .base (.bin .sub (.var x) (.imm _ 0)) => if (ty x).isSome then some (.var x) else none
  | _ => none

/-- c6: a cast round trip, `trunc` or `bitcast` to `iN` of `y = zext x iW` or `y = bitcast x iW`, with `x` declared `iN`, `N ≤ W` and
    `N < 256`, is `x`.  Declared below 256 bits, `x` holds an integer of `N` bits; at 256 bits it may hold a pointer, which `zext` makes
    the integer of its word, so the round trip is not `x` and is refused. -/
def castBackOf (ty : Nat → Option Ty) (ins : Nat → Option HInst) : HInst → Option Operand
  | .base (.cast .trunc (.var y) (.int N)) | .base (.cast .bitcast (.var y) (.int N)) =>
    if N < 256 then
      match ins y with
      | some (.base (.cast .zext (.var x) (.int W))) | some (.base (.cast .bitcast (.var x) (.int W))) =>
        if N ≤ W ∧ ty x = some (.int N) then some (.var x) else none
      | _ => none
    else none
  | _ => none

/-- Redundant bitmask: `and y k₂` (or `and k₂ y`) where `y = and _ k₁` (or `and k₁ _`) at the same width `w` and
    `(k₁ % 2 ^ w) &&& (k₂ % 2 ^ w) = k₁ % 2 ^ w` gives `y` (even when `y` holds a pointer, since then `k₁ % 2^256 = 2^256 - 1`
    forces `k₂ % 2^256 = 2^256 - 1`, which preserves the pointer). -/
def andMaskOf (ins : Nat → Option HInst) : HInst → Option Operand
  | .base (.bin .and (.var y) (.imm w k₂)) | .base (.bin .and (.imm w k₂) (.var y)) =>
    match ins y with
    | some (.base (.bin .and _ (.imm w' k₁))) | some (.base (.bin .and (.imm w' k₁) _)) =>
      if w' = w ∧ k₁ < 2 ^ w ∧ k₂ < 2 ^ w ∧ (k₁ &&& k₂) = k₁ then some (.var y) else none
    | _ => none
  | _ => none

/-- The operands the rules G3 adds give the instruction `m` (its operands read through the aliases). -/
def moreTargets (S : Scope) (m : HInst) : List (Option Operand) :=
  [subZeroOf S.ty m, castBackOf S.ty S.inst m, andMaskOf S.inst m]

/-- `moreTargets` of `f`, read with `tysOf` and `defInst`. -/
theorem moreTargets_of (f : HFunc) (m : HInst) :
    moreTargets (Scope.of f) m = [subZeroOf (tysOf f) m, castBackOf (tysOf f) (defInst f) m, andMaskOf (defInst f) m] := by
  simp only [moreTargets, Scope.ty_of, Scope.inst_of]

/-- `r`, declared at `ty`, is defined alone by a `pureCls` statement whose instruction is `m`, or is `m` once its own operands are
    read through `L`. -/
def repOk (S : Scope) (L : List (Nat × Operand)) (ty : Ty) (m : HInst) (r : Nat) : Bool :=
  decide (S.ty r = some ty) && match S.inst r with
    | some ir => pureCls ir && (decide (ir = m) || decide (ir.mapOps (aliasOp L) = m))
    | none => false

/-- An operand read at the entry of `blk` from `p`: a phi of `blk` as its first operand from `p` (what `enter` binds it to), any other
    operand as itself.  A phi with no operand from `p` is left (`enter` from `p` fails then). -/
def transOp (blk : HBlock) (p : Nat) : Operand → Operand
  | .var y => match blk.phis.find? (·.dst == y) with
    | some φ => ((φ.incoming.find? (·.2 == p)).map (·.1)).getD (.var y)
    | none => .var y
  | .imm w n => .imm w n

/-! ## The inference -/

/-- The values `f` declares: its parameters, and the results of its phis and statements. -/
def defMap (f : HFunc) : NatMap Unit := .ofList ((Cfg.declsOf f).map fun d => (d.1, ()))

/-- The values `f` defines (by statements and phis) that `f'` does not define at all. -/
def lostOf (f f' : HFunc) : NatMap Unit :=
  let D := defMap f'
  .ofList (f.blocks.flatMap fun b =>
    b.phis.filterMap (fun φ => if (D.find? φ.dst).isNone then some (φ.dst, ()) else none) ++
    b.body.flatMap fun s => s.dsts.filterMap fun d => if (D.find? d.1).isNone then some (d.1, ()) else none)

/-- The entries of one aligned pair of operand lists: `v ↦ o'` where the first reads a lost `v` and the second reads another operand
    `o'`. -/
def pairEntries (lost : NatMap Unit) (ops ops' : List Operand) : List (Nat × Operand) :=
  (ops.zip ops').filterMap fun p => match p.1 with
    | .var v => if (lost.find? v).isSome && p.1 != p.2 then some (v, p.2) else none
    | .imm .. => none

/-- The statements of `f` and `f'` that align, in order: a statement of `f` that is not the next of `f'` (same results, none for the
    statements without) is one `f'` lacks. -/
def stmtPairs : List HStmt → List HStmt → List (HStmt × HStmt)
  | s :: ss, s' :: ss' =>
    if s.dsts.map (·.1) = s'.dsts.map (·.1) then (s, s') :: stmtPairs ss ss' else stmtPairs ss (s' :: ss')
  | _, _ => []

/-- `SccpAlias.identR` using a precomputed `NatMap` for `L` (`identRM_eq`). -/
def identRM (tys : Nat → Option Ty) (LM : NatMap Operand) (s : HStmt) : Option (Nat × Operand) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin op a b) => (FoldRules.identityBin tys op (ImmFold.aliasOpM LM a) (ImmFold.aliasOpM LM b)).map (v, ·)
  | _, _ => none

theorem identRM_eq (tys : Nat → Option Ty) (L : List (Nat × Operand)) (s : HStmt) :
    identRM tys (.ofList L) s = identR tys L s := by
  rcases s with ⟨ds, i⟩
  cases ds with
  | nil => rfl
  | cons d ds =>
    cases ds with
    | cons _ _ => rfl
    | nil =>
      cases i with
      | base bi =>
        cases bi with
        | bin op a b => simp [identRM, identR, ImmFold.aliasOpM_eq]
        | _ => rfl
      | _ => rfl

/-- `repOk` using a precomputed `NatMap` for `L` (`repOkM_eq`). -/
def repOkM (S : Scope) (LM : NatMap Operand) (ty : Ty) (m : HInst) (r : Nat) : Bool :=
  decide (S.ty r = some ty) && match S.inst r with
    | some ir => pureCls ir && (decide (ir = m) || decide (ir.mapOps (ImmFold.aliasOpM LM) = m))
    | none => false

theorem repOkM_eq (S : Scope) (L : List (Nat × Operand)) (ty : Ty) (m : HInst) (r : Nat) :
    repOkM S (.ofList L) ty m r = repOk S L ty m r := by
  simp only [repOkM, repOk, ImmFold.aliasOpM_eq]

/-- Two operands agree modulo `L` and frame-invariant EVM reads (`frameInvOne`). -/
def opEqFI (S : Scope) (L : List (Nat × Operand)) (o₁ o₂ : Operand) : Bool :=
  let a₁ := aliasOp L o₁
  let a₂ := aliasOp L o₂
  if a₁ == a₂ then true
  else match a₁, a₂ with
    | .var x₁, .var x₂ =>
      match S.inst x₁, S.inst x₂ with
      | some i₁, some i₂ =>
        frameInvOne i₁ && frameInvOne i₂ &&
          decide (i₁.mapOps (aliasOp L) = i₂.mapOps (aliasOp L))
      | _, _ => false
    | _, _ => false

/-- `opEqFI` using a precomputed `NatMap` for `L` (`opEqFIM_eq`). -/
def opEqFIM (S : Scope) (LM : NatMap Operand) (o₁ o₂ : Operand) : Bool :=
  let a₁ := ImmFold.aliasOpM LM o₁
  let a₂ := ImmFold.aliasOpM LM o₂
  if a₁ == a₂ then true
  else match a₁, a₂ with
    | .var x₁, .var x₂ =>
      match S.inst x₁, S.inst x₂ with
      | some i₁, some i₂ =>
        frameInvOne i₁ && frameInvOne i₂ &&
          decide (i₁.mapOps (ImmFold.aliasOpM LM) = i₂.mapOps (ImmFold.aliasOpM LM))
      | _, _ => false
    | _, _ => false

theorem opEqFIM_eq (S : Scope) (L : List (Nat × Operand)) (o₁ o₂ : Operand) :
    opEqFIM S (.ofList L) o₁ o₂ = opEqFI S L o₁ o₂ := by
  simp only [opEqFIM, opEqFI, ImmFold.aliasOpM_eq]

/-- Canonicalize an operand `o` through `L`, mapping any variable whose aliased value equals an
    earlier operand of `anchor` via `opEqFI` to that anchor operand's alias. -/
def fiSubstOp (S : Scope) (L : List (Nat × Operand)) (anchor : List Operand) (o : Operand) : Operand :=
  let a := aliasOp L o
  match a with
  | .var _ => ((anchor.find? fun o' => opEqFI S L o' o).map (aliasOp L)).getD a
  | .imm _ _ => a

/-- `fiSubstOp` using a precomputed `NatMap` for `L` (`fiSubstOpM_eq`). -/
def fiSubstOpM (S : Scope) (LM : NatMap Operand) (anchor : List Operand) (o : Operand) : Operand :=
  let a := ImmFold.aliasOpM LM o
  match a with
  | .var _ => ((anchor.find? fun o' => opEqFIM S LM o' o).map (ImmFold.aliasOpM LM)).getD a
  | .imm _ _ => a

theorem fiSubstOpM_eq (S : Scope) (L : List (Nat × Operand)) (anchor : List Operand) (o : Operand) :
    fiSubstOpM S (.ofList L) anchor o = fiSubstOp S L anchor o := by
  simp only [fiSubstOpM, fiSubstOp, ImmFold.aliasOpM_eq, opEqFIM_eq]

/-- `r`, declared at `ty`, is defined alone by a `pureOrFrameInv` statement whose instruction agrees
    with `i` modulo `L` and frame-invariant EVM reads. -/
def repOkFI (S : Scope) (L : List (Nat × Operand)) (ty : Ty) (i : HInst) (r : Nat) : Bool :=
  decide (S.ty r = some ty) && match S.inst r with
    | some ir =>
      pureOrFrameInv ir &&
        (decide (ir = i.mapOps (aliasOp L)) ||
         decide (ir.mapOps (aliasOp L) = i.mapOps (aliasOp L)) ||
         decide (ir.mapOps (fiSubstOp S L i.ops) = i.mapOps (fiSubstOp S L i.ops)))
    | none => false

/-- `repOkFI` using a precomputed `NatMap` for `L` (`repOkFIM_eq`). -/
def repOkFIM (S : Scope) (LM : NatMap Operand) (ty : Ty) (i : HInst) (r : Nat) : Bool :=
  decide (S.ty r = some ty) && match S.inst r with
    | some ir =>
      pureOrFrameInv ir &&
        (decide (ir = i.mapOps (ImmFold.aliasOpM LM)) ||
         decide (ir.mapOps (ImmFold.aliasOpM LM) = i.mapOps (ImmFold.aliasOpM LM)) ||
         decide (ir.mapOps (fiSubstOpM S LM i.ops) = i.mapOps (fiSubstOpM S LM i.ops)))
    | none => false

theorem repOkFIM_eq (S : Scope) (L : List (Nat × Operand)) (ty : Ty) (i : HInst) (r : Nat) :
    repOkFIM S (.ofList L) ty i r = repOkFI S L ty i r := by
  have hf : fiSubstOpM S (.ofList L) i.ops = fiSubstOp S L i.ops := funext (fiSubstOpM_eq S L i.ops)
  simp only [repOkFIM, repOkFI, ImmFold.aliasOpM_eq, hf]

/-- The entries from the operands that `f'` replaced: the phis by destination, the statements by `stmtPairs`, the terminators. -/
def useEntries (f f' : HFunc) : List (Nat × Operand) :=
  let lost := lostOf f f'
  (f.blocks.zip f'.blocks).flatMap fun p =>
    let phiM' : NatMap Phi := if p.1.phis.isEmpty then .empty else .ofListBy (·.dst) p.2.phis
    p.1.phis.flatMap (fun φ => match phiM'.find? φ.dst with
      | some φ' => pairEntries lost (φ.incoming.map (·.1)) (φ'.incoming.map (·.1))
      | none => []) ++
    (stmtPairs p.1.body p.2.body).flatMap (fun q => pairEntries lost q.1.inst.ops q.2.inst.ops) ++
    pairEntries lost p.1.term.ops p.2.term.ops

/-- The shape of an instruction: its operands blanked. -/
def shape (i : HInst) : HInst := i.mapOps fun _ => .imm 0 0

/-- The operands of a lost statement and of its representative agree, except where the first reads a lost value. -/
def agreeOps (lost : NatMap Unit) (L : List (Nat × Operand)) (os os' : List Operand) : Bool :=
  os.length == os'.length && (os.zip os').all fun p => match p.1 with
    | .var v => (lost.find? v).isSome || aliasOp L p.1 == p.2
    | .imm .. => p.1 == p.2

/-- The first entry of each value. -/
def firstEntries (L : List (Nat × Operand)) : List (Nat × Operand) :=
  (L.foldl (fun (acc : NatMap Unit × List (Nat × Operand)) p =>
    if (acc.1.find? p.1).isSome then acc else (acc.1.insert p.1 (), p :: acc.2)) (.empty, [])).2.reverse

/-- `agreeOps` using a precomputed `NatMap` for `L`, allowing frame-invariant EVM reads to match. -/
def agreeOpsM (S : Scope) (lost : NatMap Unit) (LM : NatMap Operand) (os os' : List Operand) : Bool :=
  os.length == os'.length && (os.zip os').all fun p => match p.1 with
    | .var v => (lost.find? v).isSome || ImmFold.aliasOpM LM p.1 == p.2 || opEqFIM S LM p.1 p.2
    | .imm .. => p.1 == p.2

/-- Map-backed `propagate` using `S.stmtDefs` and a `NatMap` for `L` (`O(S log |L|)` instead of `O(|L|²)`). -/
def propagateWith (S : Scope) (O : List HBlock) (lost : NatMap Unit) (L : List (Nat × Operand)) : List (Nat × Operand) :=
  let LM0 : NatMap Operand := .ofList L
  let (LM, revExtra) := O.reverse.foldl (fun (LM, extra) b =>
    b.body.reverse.foldl (fun (LM, extra) sw => match sw.dsts with
      | [(w, _)] => match LM.find? w with
        | some (.var r) => match S.stmtDefs.find? r with
          | some (_, _, sv) =>
            if decide (shape sw.inst = shape sv.inst) && agreeOpsM S lost LM sw.inst.ops sv.inst.ops then
              let pe := pairEntries lost sw.inst.ops sv.inst.ops
              pe.foldl (fun (LM, extra) p =>
                if (LM.find? p.1).isSome then (LM, extra) else (LM.insert p.1 p.2, p :: extra)) (LM, extra)
            else (LM, extra)
          | none => (LM, extra)
        | _ => (LM, extra)
      | _ => (LM, extra)) (LM, extra)) (LM0, [])
  let _ := LM
  L ++ revExtra.reverse

/-- `moreTarget` using a precomputed `NatMap` for `L`. -/
def moreTargetM (S : Scope) (LM : NatMap Operand) (b k : Nat) (s : HStmt) : Option Operand :=
  if pureOne s.inst then (moreTargets S (s.inst.mapOps (fiSubstOpM S LM s.inst.ops))).findSome? fun o => o.filter (Steps.useOk S.defs S.dom b k ·)
  else none

/-- Coarse numeric opcode tag of a `pureOrFrameInv` instruction for bucketing `sameTargetM`. -/
def instTag : HInst → Nat
  | .base (.bin ..) => 1 | .base (.cmp ..) => 2 | .base (.isZero _) => 3
  | .base (.not _) => 4 | .base (.neg _) => 5 | .base (.cast ..) => 6
  | .base (.select ..) => 7 | .base (.sat ..) => 8 | .base (.blackBox _) => 9
  | .base (.keccakWords _) => 10 | .bswap _ => 11 | .aggMake .. => 12
  | .extractConst .. => 13 | .objProj .. => 14 | .objIndex .. => 15
  | .constRef .. => 16 | .constIndex .. => 17 | .base (.evm ..) => 18 | _ => 0

/-- `sameTarget` searching pre-bucketed kept `pureOrFrameInv` statements (`O(bucket)` instead of scanning all statements). -/
def sameTargetM (buckets : NatMap (List (Nat × Ty × HInst))) (S : Scope) (LM : NatMap Operand) (b k : Nat) (s : HStmt) :
    Option Operand :=
  match s.dsts with
  | [(w, ty)] =>
    if !pureOrFrameInv s.inst then none else
    let m := s.inst.mapOps (fiSubstOpM S LM s.inst.ops)
    ((buckets.find? (instTag m)).getD []).findSome? fun (r, ty', inst) =>
      if r != w && decide (ty' = ty) &&
          (decide (inst = m) || decide (inst.mapOps (fiSubstOpM S LM s.inst.ops) = m)) &&
          Steps.useOk S.defs S.dom b k (.var r) then
        some (.var r)
      else none
  | _ => none

/-- `f` with the phis of `f'` that `f` does not define put in front of the phis of the block of the same id (where Sonatina's GVN
    inserts a phi): the input of the alias hop.  Untrusted: `AddFresh.addOkB f (withPhis f f')` checks it is `f` with fresh phis. -/
def withPhis (f f' : HFunc) : HFunc :=
  let D := defMap f
  let bm' := f'.blockMap
  { f with blocks := f.blocks.map fun b => match bm'.find? b.id with
      | some b' => { b with phis := b'.phis.filter (fun ψ => (D.find? ψ.dst).isNone) ++ b.phis }
      | none => b }

/-- `phisOf` reusing `S.inst` (`O(log S)` instead of scanning all blocks). -/
def phisOfWith (S : Scope) (f : HFunc) (L : List (Nat × Operand)) : List (Nat × HInst) :=
  let D := defMap f
  L.filterMap fun p => match p.2 with
    | .var x => if (D.find? x).isNone then (S.inst p.1).map (x, ·) else none
    | .imm _ _ => none

/-- The phis' facts: `(x, i)` for each entry `v ↦ var x` of `L` with `x` a value `f` does not define (a phi the step inserts) and `i`
    the instruction of the statement of `f₁` that defines `v` alone.  Untrusted: `phiOk` checks each. -/
def phisOf (f f₁ : HFunc) (L : List (Nat × Operand)) : List (Nat × HInst) :=
  let D := defMap f
  L.filterMap fun p => match p.2 with
    | .var x => if (D.find? x).isNone then (defInst f₁ p.1).map (x, ·) else none
    | .imm _ _ => none

/-- The scope of the check: each statement of `f` that `f'` lacks has one result and is of the classes `LicmHoist.classOk` names (a
    `gep` of a variable base with immediate indices, a `sym_addr`, an `is_zero` of a variable declared narrower than 256 bits) or a
    `pureCls` instruction (`pureOne`, `agg.make`, `extract_value` with an immediate index, `obj.proj`, `obj.index`, `const.ref`,
    `const.index`).  A phi `f'` lacks is removed only where `AdceH` finds it dead once the aliases are substituted. -/
def lostOk (f f' : HFunc) : Bool :=
  let D := defMap f'
  let decls := Cfg.declsOf f
  f.blocks.all fun b => b.body.all fun s => s.dsts.all (fun d => (D.find? d.1).isSome) ||
      match s.dsts with
      | [_] => classOk decls s.inst || pureOrFrameInv s.inst
      | _ => false

/-- `lostOk` reusing precomputed `D' = defMap f'` and `S.tys` (`O(S log |decls|)`). -/
def lostOkWith (D' : NatMap Unit) (tys : NatMap Ty) (f : HFunc) : Bool :=
  f.blocks.all fun b => b.body.all fun s => s.dsts.all (fun d => (D'.find? d.1).isSome) ||
      match s.dsts with
      | [_] => LicmHoist.classOkM tys s.inst || pureOrFrameInv s.inst
      | _ => false

/-! ## Pure Mathlib-free GVN checker and witness verifier -/

/-- Pure Mathlib-free mirror of `constOf` using `BranchPrune.foldOfPure` and `BranchPrune.selfOf`. -/
def constOfPure (ds : List (Nat × Ty)) (m : HInst) : Option Operand :=
  ((BranchPrune.foldOfPure ⟨ds, m⟩).or (BranchPrune.selfOf ⟨ds, m⟩)).map fun p => .imm p.2.1 p.2.2

/-- Pure mirror of `ruleTargetsM` using `constOfPure`. -/
def ruleTargetsPure (S : Scope) (LM : NatMap Operand) (s : HStmt) : List (Option Operand) :=
  let m := s.inst.mapOps (ImmFold.aliasOpM LM)
  [constOfPure s.dsts m, (identRM S.ty LM s).map (·.2), cancelOf S.ty S.inst m, subSelfOf S.ty S.inst m, shiftZeroOf S.ty S.ints m]

/-- `ruleTargetsPure` with frame-invariant EVM read operand canonicalization (`fiSubstOpM`). -/
def ruleTargetsPureFI (S : Scope) (LM : NatMap Operand) (s : HStmt) : List (Option Operand) :=
  let m := s.inst.mapOps (fiSubstOpM S LM s.inst.ops)
  [constOfPure s.dsts m, (identRM S.ty .empty ⟨s.dsts, m⟩).map (·.2),
   cancelOf S.ty S.inst m, subSelfOf S.ty S.inst m, shiftZeroOf S.ty S.ints m]

/-- Pure mirror of `targetOkFIM` using `ruleTargetsPureFI` and `List.contains` (no Mathlib). -/
def targetOkPure (S : Scope) (LM : NatMap Operand) (Φ : List (Nat × HInst)) (ty : Ty) (i : HInst) (t : Operand) : Bool :=
  if !pureOrFrameInv i then false
  else
    let m := i.mapOps (fiSubstOpM S LM i.ops)
    (pureCls i && ((ruleTargetsPureFI S LM ⟨[(0, ty)], i⟩).contains (some t) ||
      (moreTargets S m).contains (some t))) ||
      match t with
      | .var r => repOkFIM S LM ty i r ||
          (pureCls i && Φ.any fun p => p.1 == r &&
            (decide (p.2.mapOps (ImmFold.aliasOpM LM) = i.mapOps (ImmFold.aliasOpM LM)) ||
             decide (p.2.mapOps (fiSubstOpM S LM i.ops) = m)))
      | .imm _ _ => false

/-- Pure mirror of `stmtEntryOkM`. -/
def stmtEntryOkPure (S : Scope) (LM : NatMap Operand) (Φ : List (Nat × HInst)) (w : Nat) (t : Operand) : Bool :=
  match S.stmtDefs.find? w with
  | some (b, k, s) => match s.dsts with
    | [(w', ty)] => w' == w && targetOkPure S LM Φ ty s.inst t && Steps.useOk S.defs S.dom b k t
    | _ => false
  | none => false

/-- Pure mirror of `phiOkM`. -/
def phiOkPure (S : Scope) (f : HFunc) (pm : NatMap (HBlock × Phi)) (LM : NatMap Operand)
    (Φ : List (Nat × HInst)) (x : Nat) (i : HInst) : Bool :=
  match pm.find? x with
  | none => false
  | some (b, ψ) =>
    ψ.dst == x && pureCls i && i.ops.all (Steps.useOk S.defs S.dom b.id 0) &&
      f.blocks.all fun pb => !pb.term.succs.contains b.id ||
        ψ.incoming.all fun q => q.2 != pb.id || targetOkPure S LM Φ ψ.ty (i.mapOps (transOp b pb.id)) q.1

/-- Pure mirror of `aliasesOkStM`. -/
def aliasesOkStPure (S : Scope) (f : HFunc) (bm : NatMap HBlock) (pm : NatMap (HBlock × Phi))
    (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) : Bool :=
  let LM : NatMap Operand := .ofList L
  hPreWith S.skel S.dom && L.all (fun p => (match p.2 with
    | .var r => LicmHoist.entryOkM S.stmtDefs S.defs S.dom S.tys LM p.1 r
    | .imm .. => false) || stmtEntryOkPure S LM Φ p.1 p.2 || AliasGen.atEnterBM bm pm S.defs S.dom LM p.1 p.2) &&
    Φ.all fun p => phiOkPure S f pm LM Φ p.1 p.2

/-- Pure mirror of `ruleTargetM` using `ruleTargetsPureFI`. -/
def ruleTargetPure (S : Scope) (LM : NatMap Operand) (b k : Nat) (s : HStmt) : Option Operand :=
  if pureOne s.inst then (ruleTargetsPureFI S LM s).findSome? fun o => o.filter (Steps.useOk S.defs S.dom b k ·) else none

/-- Pure mirror of `fillWith` using `ruleTargetPure`. -/
def fillPure (S : Scope) (O : List HBlock) (bm : NatMap HBlock) (pm : NatMap (HBlock × Phi))
    (lost : NatMap Unit) (L : List (Nat × Operand)) : List (Nat × Operand) :=
  let buckets : NatMap (List (Nat × Ty × HInst)) :=
    O.foldr (fun b m => b.body.foldr (fun sr m => match sr.dsts with
      | [(r, ty)] =>
        if (lost.find? r).isNone && pureOrFrameInv sr.inst then
          let tag := instTag sr.inst
          m.insert tag ((r, ty, sr.inst) :: (m.find? tag).getD [])
        else m
      | _ => m) m) .empty
  let LM0 : NatMap Operand := .ofList L
  let (_, revExtra) := O.foldl (fun (LM, extra) b =>
    let (LM, extra) := b.phis.foldl (fun (LM, extra) φ =>
      if (lost.find? φ.dst).isNone || (LM.find? φ.dst).isSome then (LM, extra)
      else match b.phis.find? fun ψ => ψ.dst != φ.dst && (lost.find? ψ.dst).isNone &&
          AliasGen.atEnterBM bm pm S.defs S.dom LM φ.dst (.var ψ.dst) with
        | some ψ => (LM.insert φ.dst (.var ψ.dst), (φ.dst, .var ψ.dst) :: extra)
        | none => (LM, extra)) (LM, extra)
    b.body.zipIdx.foldl (fun (LM, extra) q => match q.1.dsts with
      | [(w, _)] =>
        if (lost.find? w).isNone || (LM.find? w).isSome then (LM, extra)
        else match ruleTargetPure S LM b.id q.2 q.1 <|> moreTargetM S LM b.id q.2 q.1 <|>
            sameTargetM buckets S LM b.id q.2 q.1 with
          | some t => (LM.insert w t, (w, t) :: extra)
          | none => (LM, extra)
      | _ => (LM, extra)) (LM, extra)) (LM0, [])
  L ++ revExtra.reverse

/-- Pure mirror of `aliasesOfWith`. -/
def aliasesOfPure (S : Scope) (bm : NatMap HBlock) (pm : NatMap (HBlock × Phi)) (D' : NatMap Unit) (f f' : HFunc) :
    List (Nat × Operand) :=
  let lost : NatMap Unit :=
    .ofList (f.blocks.flatMap fun b =>
      b.phis.filterMap (fun φ => if (D'.find? φ.dst).isNone then some (φ.dst, ()) else none) ++
      b.body.flatMap fun s => s.dsts.filterMap fun d => if (D'.find? d.1).isNone then some (d.1, ()) else none)
  let ue := (f.blocks.zip f'.blocks).flatMap fun p =>
    let phiM' : NatMap Phi := if p.1.phis.isEmpty then .empty else .ofListBy (·.dst) p.2.phis
    p.1.phis.flatMap (fun φ => match phiM'.find? φ.dst with
      | some φ' => pairEntries lost (φ.incoming.map (·.1)) (φ'.incoming.map (·.1))
      | none => []) ++
    (stmtPairs p.1.body p.2.body).flatMap (fun q => pairEntries lost q.1.inst.ops q.2.inst.ops) ++
    pairEntries lost p.1.term.ops p.2.term.ops
  let O := orderOf f
  fillPure S O bm pm lost (firstEntries (propagateWith S O lost (firstEntries ue)))

/-- Witness-verified pure Mathlib-free GVN checker: checks precomputed alias list `L` and phi facts
    `Φ` without running alias inference inside the kernel (`checkWitnessPure_sound`). -/
def checkWitnessPure (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (f f' : HFunc) (L : List (Nat × Operand)) (Φ : List (Nat × HInst)) : Bool :=
  let f₁ := withPhis f f'
  if !AddFresh.addOkB f f₁ then false
  else
    let S := Scope.of f₁
    let bm := f₁.blockMap
    let pm := AliasGen.phiMap f₁
    aliasesOkStPure S f₁ bm pm L Φ &&
      AdceH.checkFuncSNoPre structs globals syms (ImmFold.mapFuncM L f₁) f'

/-- Offline witness planner for `checkWitnessPure`: computes `(L, Φ)` from `(f, f')`. -/
def planWitness (f f' : HFunc) : List (Nat × Operand) × List (Nat × HInst) :=
  let f₁ := withPhis f f'
  let D' := defMap f'
  let S := Scope.of f₁
  let bm := f₁.blockMap
  let pm := AliasGen.phiMap f₁
  let L := aliasesOfPure S bm pm D' f₁ f'
  (L, phisOfWith S f L)

/-- Pure Mathlib-free mirror of `Gvn.checkFunc` (`checkFuncPure_sound`). -/
def checkFuncPure (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (f f' : HFunc) : Bool :=
  let f₁ := withPhis f f'
  if !AddFresh.addOkB f f₁ then false
  else
    let D' := defMap f'
    let S := Scope.of f₁
    if !lostOkWith D' S.tys f₁ then false
    else
      let bm := f₁.blockMap
      let pm := AliasGen.phiMap f₁
      let L := aliasesOfPure S bm pm D' f₁ f'
      aliasesOkStPure S f₁ bm pm L (phisOfWith S f L) &&
        AdceH.checkFuncSNoPre structs globals syms (ImmFold.mapFuncM L f₁) f'

end Fe.Sonatina.Stage3.Place.Gvn
