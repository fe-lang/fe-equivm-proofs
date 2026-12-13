import Fe.Sonatina.Cfg.AddFresh
import Fe.Sonatina.Stage3.Steps.AggAlias
import Fe.Sonatina.Stage3.Steps.LoadStore
import Fe.Sonatina.Stage3.Steps.ObjLsCheck

/-!
# The pass `object_load_store` as a step (T-OLS-2, `s4/passes/DESIGN-DATA.md` §4.4)

`checkFunc structs globals f f'` accepts the pair when `f'` is `f` with, in six hops:

1. the `extract_value` chains the output adds, and the planner's own, put before the loads they replace (`plan`: `f₁`;
   `AddFresh.addOkB`, at `Rel.eqSub`);
2. the `obj.load`s (and `mload`s) `f'` lacks that a fact forwards (`MemAvailHint.fwdOf`: the facts of the load's block before it,
   from the facts claimed at the block's entry, checked inductive over the edges by `hintOk`; an `obj.store` makes a fact, a
   barrier keeps only the facts at the private roots none of its operands is derived from: `MemAvail.tr` with `privRoots`),
   each replaced in its uses by the fact's value, or by the chain of `extract_value`s along
   the field path of the load's place in a fact's bytes that the planner proposes (`X`), as `AliasGen` aliases at
   `Rel.eqSubV` (`LsFwd.fwdSim`);
3. those loads removed (`AdceH.checkFunc`, at `Rel.eqSub`);
4. the planner's `extract_value`s of an `agg.make` that hop 3 left, read off the make (`AggAlias.checkFunc`, at `Rel.eqSub`);
5. the stores into write-only roots (`alloca`, `evm_malloc`, `obj.alloc`) that `f'` lacks, removed (`LsDead.deadOk`, at the
   injection with private blocks `Rel.injW`);
6. the statements and allocations nothing names removed (`AdceNorm.checkFunc`, at `Rel.injLeSub`).

The functions between the hops are built from the pair (`plan` and the stages, untrusted); nothing of the compiler's record is
read.  Hops 1 to 4 compose at the function level (`FuncSimV.trans`), the others at the level of the sections
(`LoadStore.secSound`).  A root is an allocation of the function: nothing is assumed of a parameter (a store through one, a call
or a write the checker cannot read kills every fact but those at the private roots it names no address of).
-/

namespace Fe.Sonatina.Stage3.Place.ObjLs

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Stage3.Place.LsPlan Fe.Sonatina.Stage3.Place.LsDead Fe.Sonatina.Stage3.Place.LsFwd
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc mapFuncM mapFuncM_eq mapFunc_nil)

/-! ## The planner (untrusted) -/

def natSet (l : List Nat) : Steps.NatMap Unit := Steps.NatMap.ofList (l.map (·, ()))

def inSet (S : Steps.NatMap Unit) (x : Nat) : Bool := (S.find? x).isSome

/-- The statements of a function by their first result. -/
def defMap (f : HFunc) : Steps.NatMap HStmt :=
  Steps.NatMap.ofList (f.blocks.flatMap fun b => b.body.filterMap fun s => s.dsts.head?.map fun d => (d.1, s))

/-- `MemAvail.norm` with the statements by result (`defMap`): the same under strict SSA, without the linear search. -/
def normM (structs : List (String × List Ty)) (D : Steps.NatMap HStmt) : Nat → Operand → Option (Nat × Nat)
  | 0, _ => none
  | _ + 1, .imm _ _ => none
  | n + 1, .var x =>
    match D.find? x with
    | none => none
    | some s =>
      if isRoot s then some (x, 0)
      else match addrStep structs s with
        | some (.gep b _ d) => (normM structs D n (.var b)).map fun (r, k) => (r, k + d)
        | some (.cast _ a _) => normM structs D n (.var a)
        | some (.add b k) => (normM structs D n (.var b)).map fun (r, o) => (r, o + k)
        | none => none

/-- `MemAvail.access` with `normM`. -/
def accessM (structs : List (String × List Ty)) (D : Steps.NatMap HStmt) (a : Operand) (ty : Ty) :
    Option (Nat × Nat × Nat) :=
  match normM structs D normFuel a, H.sizeOf structs H.sizeFuel ty with
  | some (r, o), some n => if 0 < n ∧ o + n < 2 ^ 256 then some (r, o, n) else none
  | _, _ => none

/-- `MemAvail.rootOf` with `normM`. -/
def rootOfM (structs : List (String × List Ty)) (D : Steps.NatMap HStmt) (a : Operand) : Option Nat :=
  (normM structs D normFuel a).map (·.1)

/-- `MemAvail.privRoots` with `accessM` and `rootOfM`: the same roots under strict SSA. -/
def privRootsM (structs : List (String × List Ty)) (D : Steps.NatMap HStmt) (f : HFunc) : Steps.NatMap Unit :=
  privWith structs (accessM structs D) (rootOfM structs D) f

/-- `availHintM` reusing a precomputed `defMap`, `DomScope`, and private roots `P`. -/
def availHintWith (structs : List (String × List Ty)) (D : Steps.NatMap HStmt) (f : HFunc) (S : DomScope)
    (P : Steps.NatMap Unit) : Entry :=
  MemAvail.availHintFast f S (accessM structs D) (rootOfM structs D) (inPriv P)

/-- `MemAvailHint.availHint` with `accessM` and `rootOfM`, with the private roots `P`: the same claims under strict SSA. -/
def availHintM (structs : List (String × List Ty)) (D : Steps.NatMap HStmt) (f : HFunc) (P : Steps.NatMap Unit) : Entry :=
  availHintWith structs D f (DomScope.of f) P

/-- The output's `extract_value`s whose result is no id of the input and that no load's chain placed (`skip`), each with its
    anchor: the first result of the last statement before it that defines an id of the input (`none`: the block's start). -/
def freshByAnchor (fids skip : Steps.NatMap Unit) (body' : List HStmt) : List (Option Nat × HStmt) :=
  (body'.foldl (fun (acc : Option Nat × List (Option Nat × HStmt)) t =>
    let (a, out) := acc
    match t.dsts, t.inst with
    | [(d, _)], .extractConst _ _ =>
      if inSet fids d then (some d, out) else if inSet skip d then (a, out) else (a, (a, t) :: out)
    | ds, _ => match ds.find? (fun d => inSet fids d.1) with
      | some d => (some d.1, out)
      | none => (a, out)) (none, [])).2.reverse

/-- The input's body with the chains put before the loads they replace and the output's other fresh extracts after their
    anchors. -/
def mergeBody (fresh : List (Option Nat × HStmt)) (chains : List (Nat × List HStmt)) (body : List HStmt) : List HStmt :=
  let after (a : Option Nat) := (fresh.filter (·.1 == a)).map (·.2)
  after none ++ body.flatMap fun s =>
    let pre := match s.dsts with
      | [(y, _)] => (chains.lookup y).getD []
      | _ => []
    let post := match s.dsts.head? with
      | some (d, _) => after (some d)
      | none => []
    pre ++ [s] ++ post

/-- Fast `mergeBody` indexing `fresh` and `chains` with `NatMap` to avoid O(|body| × |chains|) scans. -/
def mergeBodyF (fresh : List (Option Nat × HStmt)) (chM : Steps.NatMap (List HStmt))
    (hasCh : Bool) (body : List HStmt) : List HStmt :=
  if fresh.isEmpty && !hasCh then body
  else
    let (preHead, afterM) := fresh.foldr (fun (a, t) (hd, m) =>
      match a with
      | none => (t :: hd, m)
      | some d => (hd, m.insert d (t :: (m.find? d).getD []))) ([], (Steps.NatMap.empty : Steps.NatMap (List HStmt)))
    preHead ++ body.flatMap fun s =>
      let pre := if !hasCh then [] else match s.dsts with
        | [(y, _)] => (chM.find? y).getD []
        | _ => []
      let post := if fresh.isEmpty then [] else match s.dsts.head? with
        | some (d, _) => (afterM.find? d).getD []
        | none => []
      if pre.isEmpty && post.isEmpty then [s] else pre ++ [s] ++ post

/-- Where a value is used: an operand of a statement (its first result, the operand's index), of a phi (block, result, index)
    or of a terminator (block, index). -/
inductive Use where
  | stmt (d i : Nat)
  | phi (b d i : Nat)
  | term (b i : Nat)

/-- The first use of each value. -/
def useMap (f : HFunc) : Steps.NatMap Use :=
  let us : List (Nat × Use) := f.blocks.flatMap fun b =>
    (b.body.flatMap fun s => match s.dsts.head? with
      | some (d, _) => s.inst.ops.zipIdx.filterMap fun (o, i) => match o with
        | .var x => some (x, Use.stmt d i)
        | .imm .. => none
      | none => []) ++
    (b.phis.flatMap fun φ => φ.incoming.zipIdx.filterMap fun (q, i) => match q.1 with
      | .var x => some (x, Use.phi b.id φ.dst i)
      | .imm .. => none) ++
    (b.term.ops.zipIdx.filterMap fun (o, i) => match o with
      | .var x => some (x, Use.term b.id i)
      | .imm .. => none)
  Steps.NatMap.ofList us.reverse

/-- What the output uses where the input uses `y`: the operand at `y`'s place in the output's statement, phi or terminator. -/
def replOf (U : Steps.NatMap Use) (D D' : Steps.NatMap HStmt) (B' : Steps.NatMap HBlock) (f : HFunc) (y : Nat) :
    Option Operand :=
  match U.find? y with
  | some (.stmt d i) => (D.find? d).bind fun s => (D'.find? d).bind fun t =>
      if t.dsts != s.dsts then none else t.inst.ops[i]?
  | some (.phi b d i) => (B'.find? b).bind fun b' => (b'.phis.find? (·.dst == d)).bind fun φ' => φ'.incoming[i]?.map (·.1)
  | some (.term b i) => (f.block? b).bind fun _ => (B'.find? b).bind fun b' => b'.term.ops[i]?
  | none => none

/-- `MemAvail.chainTo` with the statements by result. -/
def chainToM (D : Steps.NatMap HStmt) (v : Operand) : Nat → List Nat → Bool
  | x, [] => v == .var x
  | x, k :: rp =>
    match D.find? x with
    | some s => match s.inst with
      | .extractConst (.var w) k' => k == k' && chainToM D v w rp
      | _ => false
    | none => false

/-- The output's fresh extracts that `w` is the last of, base first. -/
def ownChain (fids : Steps.NatMap Unit) (D' : Steps.NatMap HStmt) : Nat → Nat → List HStmt → List HStmt
  | 0, _, acc => acc
  | fuel + 1, w, acc =>
    if inSet fids w then acc else match D'.find? w with
      | some t => match t.inst with
        | .extractConst (.var u) _ => ownChain fids D' fuel u (t :: acc)
        | .extractConst (.imm ..) _ => t :: acc
        | _ => acc
      | none => acc

def fieldTyAt (structs : List (String × List Ty)) (T : Ty) (k : Nat) : Option Ty :=
  (T.fieldTys structs).bind (·[k]?)

/-- The extract chain of `v : T` along `p`, from the id `n` up: the statements and the last id. -/
def mkChain (structs : List (String × List Ty)) (v : Operand) (T : Ty) (p : List Nat) (n : Nat) :
    Option (List HStmt × Nat) :=
  let rec go : Operand → Ty → List Nat → Nat → List HStmt → Option (List HStmt × Nat)
    | .var x, _, [], _, acc => some (acc.reverse, x)
    | .imm .., _, [], _, _ => none
    | o, T, k :: p, n, acc => (fieldTyAt structs T k).bind fun Tk =>
      go (.var n) Tk p (n + 1) (⟨[(n, Tk)], .extractConst o k⟩ :: acc)
  go v T p n []

/-- What the planner proposes: the input with the chains (`f₁`), the proposed values of the field loads (`X`), the facts
    claimed at the entry of each block (`R`), and the planner's own chains' ids. -/
structure Plan where
  f₁ : HFunc
  X : List (Nat × Nat)
  R : Entry
  planned : List Nat

/-- The planner's state along the input. -/
structure PSt where
  n : Nat
  X : List (Nat × Nat)
  ch : List (Nat × List HStmt)
  pl : List Nat
  placed : Steps.NatMap Unit
  assigned : Steps.NatMap Unit

/-- The output's fresh extracts of a block, in order. -/
def freshOfBlock (fids : Steps.NatMap Unit) (b' : HBlock) : List Nat :=
  b'.body.filterMap fun t => match t.dsts, t.inst with
    | [(d, _)], .extractConst _ _ => if inSet fids d then none else some d
    | _, _ => none

/-- The output's fresh `agg.make`s of a block, in order. -/
def freshAggOfBlock (fids : Steps.NatMap Unit) (b' : HBlock) : List Nat :=
  b'.body.filterMap fun t => match t.dsts, t.inst with
    | [(d, _)], .aggMake _ _ => if inSet fids d then none else some d
    | _, _ => none

/-- `plan` reusing a precomputed `DomScope` of `f`. -/
def planWith (structs : List (String × List Ty)) (f f' : HFunc) (S : DomScope) : Plan :=
  let fidsL := f.ids
  let fids := natSet fidsL
  let ids'L := f'.ids
  let ids' := natSet ids'L
  let D := defMap f
  let D' := defMap f'
  let B' : Steps.NatMap HBlock := Steps.NatMap.ofList (f'.blocks.map fun b => (b.id, b))
  let U := useMap f
  let accF := accessM structs D
  let rtF := rootOfM structs D
  let Pf := privRootsM structs D f
  let R := MemAvail.availHintFast f S accF rtF (inPriv Pf)
  let trF := trWith accF rtF (inPriv Pf)
  let RM := Steps.NatMap.ofList R
  let top := (fidsL ++ ids'L).foldl max 0 + 1
  let P := f.blocks.foldl (fun (acc : PSt) b =>
    let hasDroppedLoad := b.body.any fun s => match loadOf s.inst, s.dsts with
      | some (_, ty), [(y, τ)] => !inSet ids' y && τ == ty
      | _, _ => false
    if !hasDroppedLoad then acc
    else
      let cands := ((B'.find? b.id).map (freshOfBlock fids)).getD []
      let aggCands := ((B'.find? b.id).map (freshAggOfBlock fids)).getD []
      (b.body.foldl (fun (st : List Fact × PSt) s =>
        let (F, q) := st
        let F' := trF F s
        let q' : PSt :=
          match loadOf s.inst, s.dsts with
          | some (a, ty), [(y, τ)] =>
            if inSet ids' y || τ != ty then q else
            match accF a ty with
            | some (r, o, len) =>
              match F.findSome? (fun φ => if φ.root == r && φ.off ≤ o && o + len ≤ φ.off + φ.len then
                  (fieldPath structs fieldFuel φ.ty (o - φ.off) ty).bind fun p => if p.isEmpty then none else some (φ, p)
                  else none) with
              | some (φ, p) =>
                let fits (w : Nat) : Bool := chainToM D' φ.val w p.reverse
                let own := (match replOf U D D' B' f y with
                  | some (.var w) => if fits w then some w else none
                  | _ => none) <|>
                  cands.find? (fun w => fits w && !inSet q.assigned w) <|>
                  (cands.filter fun w => fits w && inSet q.assigned w).getLast?
                match own with
                | some w =>
                  let cs := (ownChain fids D' 64 w []).filter fun t => t.dsts.all fun d => !inSet q.placed d.1
                  { q with X := (y, w) :: q.X, ch := (y, cs) :: q.ch, assigned := q.assigned.insert w (),
                           placed := cs.foldl (fun S t => t.dsts.foldl (fun S d => S.insert d.1 ()) S) q.placed }
                | none => match mkChain structs φ.val φ.ty p q.n with
                  | some (stmts, x) =>
                    { q with n := q.n + stmts.length, X := (y, x) :: q.X, ch := (y, stmts) :: q.ch,
                             pl := stmts.flatMap (·.dsts.map (·.1)) ++ q.pl }
                  | none => q
              | none =>
                if Ty.value ty then q else
                  let fitsAgg (w : Nat) : Bool :=
                    match D'.find? w with
                    | some t => match t.dsts, t.inst with
                      | [(d, _)], .aggMake T args =>
                        d == w && T == ty && match ty.fieldTys structs with
                        | some fts => aggFieldsMatch structs F r o args fts
                        | none => false
                      | _, _ => false
                    | none => false
                  let own := (match replOf U D D' B' f y with
                    | some (.var w) => if fitsAgg w then some w else none
                    | _ => none) <|>
                    aggCands.find? (fun w => fitsAgg w && !inSet q.assigned w) <|>
                    (aggCands.filter fun w => fitsAgg w && inSet q.assigned w).getLast?
                  match own with
                  | some w =>
                    let cs := if inSet fids w || inSet q.placed w then [] else
                      match D'.find? w with | some t => [t] | none => []
                    { q with X := (y, w) :: q.X, ch := (y, cs) :: q.ch, assigned := q.assigned.insert w (),
                             placed := cs.foldl (fun S t => t.dsts.foldl (fun S d => S.insert d.1 ()) S) q.placed }
                  | none => q
            | none => q
          | _, _ => q
        (F', q')) ((RM.find? b.id).getD [], acc)).2) ⟨top, [], [], [], .empty, .empty⟩
  let hasCh := !P.ch.isEmpty
  let chM := if hasCh then Steps.NatMap.ofList P.ch else .empty
  let f₁ := { f with blocks := f.blocks.map fun b =>
    let fresh := (B'.find? b.id).map (fun b' => freshByAnchor fids P.placed b'.body) |>.getD []
    if fresh.isEmpty && !hasCh then b else { b with body := mergeBodyF fresh chM hasCh b.body } }
  ⟨f₁, P.X, R, P.pl⟩

/-- The plan of a pair: for each load the output lacks that lies inside a fact's bytes, the output's chain that replaces it
    (its own value where the load was used, or a fresh extract of the block along the same path) or a new one (`mkChain`). -/
def plan (structs : List (String × List Ty)) (f f' : HFunc) : Plan :=
  planWith structs f f' (DomScope.of f)

/-! ## The functions between the hops (untrusted) -/

/-- The loads of `P.f₁` that `f'` lacks and the scan forwards (hop 2) with the private roots `Pr` (`privRoots` of `P.f₁`), with
    the values. -/
def fwdsOf (structs : List (String × List Ty)) (f' : HFunc) (P : Plan) (Pr : Steps.NatMap Unit) : List (Nat × Operand) :=
  let ids' := natSet f'.ids
  fwdOf structs P.f₁ Pr P.X P.R fun y => !inSet ids' y

/-- The planner's extracts of an `agg.make` left in `f₂`, each with the make's operand (hop 4). -/
def foldsOf (P : Plan) (f₂ : HFunc) : List (Nat × Operand) :=
  if P.planned.isEmpty then []
  else
    let pset := natSet P.planned
    let lost := f₂.blocks.flatMap fun b => b.body.filterMap fun s => match AggAlias.extractOf s with
      | some t => if inSet pset t.1 then some t else none
      | none => none
    if lost.isEmpty then []
    else AggAlias.inferAux (AggAlias.makesOf f₂) lost (lost.length + 1) []

/-- After hops 1 to 3. -/
def stage2 (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  let P := plan structs f f'
  LoadStore.stage2With (fwdsOf structs f' P (privRoots structs P.f₁)) [] P.f₁

/-- After hops 1 to 4. -/
def stage3 (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  let f₂ := stage2 structs f f'
  LoadStore.stage2With (foldsOf (plan structs f f') f₂) [] f₂

/-- The values of the write-only roots of the function after hop 4. -/
def deadOf (structs : List (String × List Ty)) (f f' : HFunc) : List Nat := deadVals structs (stage3 structs f f') f'

/-- After hop 5. -/
def stage4 (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  dropStores (deadOf structs f f') (stage3 structs f f') f'

theorem stage3_name (structs : List (String × List Ty)) (f f' : HFunc) : (stage3 structs f f').name = f.name := by
  simp only [stage3, stage2, LoadStore.stage2With, dropDefs_name, mapFuncM_eq, mapFunc]
  rfl

theorem stage4_name (structs : List (String × List Ty)) (f f' : HFunc) : (stage4 structs f f').name = f.name := by
  rw [stage4, dropStores_name, stage3_name]

/-! ## The check -/

/-- `f'` is `f` with field chains added (hop 1), forwarded loads aliased (2) and removed (3), the planner's extracts of makes
    folded (4), dead stores removed (5), then dead code (6); the facts claimed at the entry of each block are inductive. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  let S := DomScope.of f
  let P := planWith structs f f' S
  let dm₁ := P.f₁.defMap
  let Pr := MemAvail.privRootsM structs dm₁ P.f₁
  let ids' := natSet f'.ids
  let L := fwdOfWith structs dm₁ P.f₁ Pr P.X P.R fun y => !inSet ids' y
  let f₂ := LoadStore.stage2With L [] P.f₁
  let folds := foldsOf P f₂
  let f₃ := LoadStore.stage2With folds [] f₂
  let D := deadVals structs f₃ f'
  let f₄ := dropStores D f₃ f'
  if !Cfg.AdceNorm.checkFunc structs globals f₄ f' then false
  else
    let same1 := decide (P.f₁ = f)
    let S₁ := if same1 then S else DomScope.of P.f₁
    hPreWith S.skel S.dom &&
      (same1 || (AddFresh.addOkB f P.f₁ && hPreWith S₁.skel S₁.dom)) &&
      (L.isEmpty || (hintOkM structs P.f₁ dm₁ S₁.defs S₁.dom Pr P.R &&
        LoadStore.locatedBM dm₁ S₁.defs S₁.dom L &&
        Cfg.AdceH.checkFuncWithDom structs globals S₁.dom (mapFuncM L P.f₁) f₂)) &&
      (folds.isEmpty || AggAlias.checkFunc structs globals f₂ f₃) &&
      (D.isEmpty || deadOk structs D f₃ f₄)

/-! ## Soundness of one function -/

theorem checkFunc_spec {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) :
    ((plan structs f f').f₁ = f ∨ AddFresh.addOkB f (plan structs f f').f₁ = true) ∧
      hPre (plan structs f f').f₁ = true ∧
      (fwdsOf structs f' (plan structs f f') (privRoots structs (plan structs f f').f₁) = [] ∨
        hintOk structs (plan structs f f').f₁ (privRoots structs (plan structs f f').f₁) (plan structs f f').R = true ∧
        LoadStore.locatedB (plan structs f f').f₁
          (fwdsOf structs f' (plan structs f f') (privRoots structs (plan structs f f').f₁)) = true ∧
        Cfg.AdceH.checkFunc structs globals
          (mapFunc (fwdsOf structs f' (plan structs f f') (privRoots structs (plan structs f f').f₁)) (plan structs f f').f₁)
          (stage2 structs f f') = true) ∧
      (foldsOf (plan structs f f') (stage2 structs f f') = [] ∨
        AggAlias.checkFunc structs globals (stage2 structs f f') (stage3 structs f f') = true) ∧
      (deadOf structs f f' = [] ∨
        deadOk structs (deadOf structs f f') (stage3 structs f f') (stage4 structs f f') = true) ∧
      Cfg.AdceNorm.checkFunc structs globals (stage4 structs f f') f' = true := by
  dsimp only [checkFunc] at h
  have hS₁ : (if decide ((plan structs f f').f₁ = f) then DomScope.of f else DomScope.of (plan structs f f').f₁) =
      DomScope.of (plan structs f f').f₁ := by
    split
    · rename_i heq; rw [of_decide_eq_true heq]
    · rfl
  change _ = true at h
  rw [show planWith structs f f' (DomScope.of f) = plan structs f f' from rfl] at h
  have hfw : fwdOfWith structs (plan structs f f').f₁.defMap (plan structs f f').f₁
      (MemAvail.privRootsM structs (plan structs f f').f₁.defMap (plan structs f f').f₁) (plan structs f f').X
      (plan structs f f').R (fun y => !inSet (natSet f'.ids) y) =
      fwdsOf structs f' (plan structs f f') (privRoots structs (plan structs f f').f₁) := rfl
  rw [hfw] at h
  cases hn : Cfg.AdceNorm.checkFunc structs globals (stage4 structs f f') f' with
  | false =>
    change (if !Cfg.AdceNorm.checkFunc structs globals (stage4 structs f f') f' then false else _) = true at h
    rw [hn] at h; cases h
  | true =>
    change (if !Cfg.AdceNorm.checkFunc structs globals (stage4 structs f f') f' then false else _) = true at h
    rw [hn] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rw [hS₁] at h
    simp only [DomScope.of, mapFuncM_eq, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hP0, hAdd⟩, hFwd⟩, hFold⟩, hDead⟩ := h
    have hA : (plan structs f f').f₁ = f ∨ AddFresh.addOkB f (plan structs f f').f₁ = true :=
      hAdd.imp id (·.1)
    have hP1 : hPre (plan structs f f').f₁ = true := by
      rcases hAdd with heq | ⟨_, hp1⟩
      · rw [heq]; exact hP0
      · exact hp1
    have hFwd' : fwdsOf structs f' (plan structs f f') (privRoots structs (plan structs f f').f₁) = [] ∨
        hintOk structs (plan structs f f').f₁ (privRoots structs (plan structs f f').f₁) (plan structs f f').R = true ∧
        LoadStore.locatedB (plan structs f f').f₁
          (fwdsOf structs f' (plan structs f f') (privRoots structs (plan structs f f').f₁)) = true ∧
        Cfg.AdceH.checkFunc structs globals
          (mapFunc (fwdsOf structs f' (plan structs f f') (privRoots structs (plan structs f f').f₁)) (plan structs f f').f₁)
          (stage2 structs f f') = true := by
      rcases hFwd with hem | ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inl hem
      · rw [Cfg.AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at h3
        exact Or.inr ⟨h1, h2, h3⟩
    exact ⟨hA, hP1, hFwd', hFold, hDead, rfl⟩

/-- Hops 1 to 4: the output refines the input at the relation that carries pointer validity. -/
theorem hopV {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) : FuncSimV c I (stage3 structs f f') f := by
  obtain ⟨hA, hP, hFwd, hG, -, -⟩ := checkFunc_spec h
  subst hc
  have h1sim : FuncSimV c I (plan c.structs f f').f₁ f := by
    rcases hA with heq | hA
    · rw [heq]; exact FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)
    · exact FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkB_sound hA))
  have h2sim : FuncSimV c I (stage2 c.structs f f') (plan c.structs f f').f₁ := by
    rcases hFwd with hem | ⟨hR, hL, hD⟩
    · have heq : stage2 c.structs f f' = (plan c.structs f f').f₁ := by
        simp [stage2, hem, LoadStore.stage2With, dropDefs_nil, mapFuncM_eq, mapFunc_nil]
      rw [heq]; exact FuncSim.ofEqSub (FuncSim.refl (fundH c I) _)
    · exact FuncSimV.trans (FuncSim.ofEqSub (Cfg.AdceH.checkFunc_sound hD c I rfl hg))
        (fwdSim hP (LsFacts.privRoots_ok hP) hR (fwdWf_of hP (LoadStore.locatedB_sound hP hL)))
  have hGsim : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (stage3 c.structs f f') (stage2 c.structs f f') := by
    rcases hG with hempty | hG
    · have heq : stage3 c.structs f f' = stage2 c.structs f f' := by
        simp [stage3, hempty, LoadStore.stage2With, dropDefs_nil, mapFuncM_eq, mapFunc_nil]
      rw [heq]
      exact FuncSim.refl (fundH c I) _
    · exact AggAlias.checkFunc_sound hG c I rfl hg
  exact FuncSimV.trans (FuncSim.ofEqSub hGsim) (FuncSimV.trans h2sim h1sim)

/-- Hop 5. -/
theorem hopInj {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) :
    FuncSim (HLang c I) (Rel.injW c I) (stage4 structs f f') (stage3 structs f f') := by
  obtain ⟨-, -, -, -, hD, -⟩ := checkFunc_spec h
  subst hc
  rcases hD with hempty | hD
  · have heq : stage4 c.structs f f' = stage3 c.structs f f' := by
      simp [stage4, hempty, dropStores_nil]
    rw [heq]
    exact FuncSim.refl (fundInjW c I) _
  · exact LsDeadSim.deadOk_sound hD

/-! ## Witness-passing soundness (skips untrusted `plan`/stage builders in the kernel) -/

/-- Witness-passing hops 1 to 4: proves `FuncSimV c I f₃ f` from explicit witnesses
    `(f₁, f₂, f₃, X, R, L)` and separate conjunct proofs, without running `ObjLs.plan`,
    `stage2`, or `foldsOf` inside the kernel. -/
theorem witnessHopV {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' f₁ f₂ f₃ : HFunc} {X : List (Nat × Nat)} {R : Entry} {L : List (Nat × Operand)}
    (hA : AddFresh.addOkB f f₁ = true)
    (hP : hPre f₁ = true)
    (hR : hintOk structs f₁ (privRoots structs f₁) R = true)
    (hL : fwdOf structs f₁ (privRoots structs f₁) X R (fun y => !inSet (natSet f'.ids) y) = L)
    (hLoc : LoadStore.locatedB f₁ L = true)
    (hD : Cfg.AdceH.checkFunc structs globals (mapFunc L f₁) f₂ = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hG : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₃ f₂) :
    FuncSimV c I f₃ f := by
  subst hc
  have hLoc' : LoadStore.locatedB f₁ (fwdOf c.structs f₁ (privRoots c.structs f₁) X R (fun y => !inSet (natSet f'.ids) y)) = true := by
    rw [hL]; exact hLoc
  have hfwd : FuncSimV c I (mapFunc L f₁) f₁ := by
    rw [← hL]
    exact fwdSim hP (LsFacts.privRoots_ok hP) hR (fwdWf_of hP (LoadStore.locatedB_sound hP hLoc'))
  exact FuncSimV.trans (FuncSim.ofEqSub hG)
    (FuncSimV.trans (FuncSim.ofEqSub (Cfg.AdceH.checkFunc_sound hD c I rfl hg))
      (FuncSimV.trans hfwd
        (FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkB_sound hA)))))

/-- Witness-passing `ObjLs` hop using a precomputed dominator tree `T` for the `AdceH` check. -/
theorem witnessHopVWithDom {structs : List (String × List Ty)} {globals : List HGlobal}
    {T : Steps.DomTree} {f f' f₁ f₂ f₃ : HFunc} {X : List (Nat × Nat)} {R : Entry} {L : List (Nat × Operand)}
    (hA : AddFresh.addOkB f f₁ = true)
    (hP : hPre f₁ = true)
    (hR : hintOk structs f₁ (privRoots structs f₁) R = true)
    (hL : fwdOf structs f₁ (privRoots structs f₁) X R (fun y => !inSet (natSet f'.ids) y) = L)
    (hLoc : LoadStore.locatedB f₁ L = true)
    (hD : Cfg.AdceH.checkFuncWithDom structs globals T (mapFunc L f₁) f₂ = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hG : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₃ f₂) :
    FuncSimV c I f₃ f := by
  subst hc
  have hLoc' : LoadStore.locatedB f₁ (fwdOf c.structs f₁ (privRoots c.structs f₁) X R (fun y => !inSet (natSet f'.ids) y)) = true := by
    rw [hL]; exact hLoc
  have hfwd : FuncSimV c I (mapFunc L f₁) f₁ := by
    rw [← hL]
    exact fwdSim hP (LsFacts.privRoots_ok hP) hR (fwdWf_of hP (LoadStore.locatedB_sound hP hLoc'))
  exact FuncSimV.trans (FuncSim.ofEqSub hG)
    (FuncSimV.trans (FuncSim.ofEqSub (Cfg.AdceH.checkFuncWithDom_sound hD c I rfl hg))
      (FuncSimV.trans hfwd
        (FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkB_sound hA)))))

/-- Witness-passing `ObjLs` hop using `AdceH.checkFuncNoPre` (reusing `hPre f₁` + `locatedB` via
    `MapFuncPre.hPreWith_mapFunc` to avoid re-running `hPreWith` or `domTree` on `mapFunc L f₁`). -/
theorem witnessHopVNoPre {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' f₁ f₂ f₃ : HFunc} {X : List (Nat × Nat)} {R : Entry} {L : List (Nat × Operand)}
    (hA : AddFresh.addOkB f f₁ = true)
    (hP : hPre f₁ = true)
    (hR : hintOk structs f₁ (privRoots structs f₁) R = true)
    (hL : fwdOf structs f₁ (privRoots structs f₁) X R (fun y => !inSet (natSet f'.ids) y) = L)
    (hLoc : LoadStore.locatedB f₁ L = true)
    (hD : Cfg.AdceH.checkFuncNoPre structs globals (mapFunc L f₁) f₂ = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hG : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₃ f₂) :
    FuncSimV c I f₃ f := by
  subst hc
  have hLoc' : LoadStore.locatedB f₁ (fwdOf c.structs f₁ (privRoots c.structs f₁) X R (fun y => !inSet (natSet f'.ids) y)) = true := by
    rw [hL]; exact hLoc
  have hfwd : FuncSimV c I (mapFunc L f₁) f₁ := by
    rw [← hL]
    exact fwdSim hP (LsFacts.privRoots_ok hP) hR (fwdWf_of hP (LoadStore.locatedB_sound hP hLoc'))
  have hP' := MapFuncPre.hPreWith_mapFunc hP ((LoadStore.locatedB_sound hP hLoc).covered hP)
  exact FuncSimV.trans (FuncSim.ofEqSub hG)
    (FuncSimV.trans (FuncSim.ofEqSub (Cfg.AdceH.checkFuncNoPre_sound hP' hD c I rfl hg))
      (FuncSimV.trans hfwd
        (FuncSim.ofEqSub (AddFresh.addFresh_sim (AddFresh.addOkB_sound hA)))))

/-- Soundness of `checkHopA`: lifts the combined hop A check (sharing `domTree`, `defMap`, and
    hoisted `f'.idSet` once across all six conjuncts) to `FuncSimV`. -/
theorem witnessHopVFast {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' f₁ f₂ f₃ : HFunc} {X : List (Nat × Nat)} {R : Entry} {L : List (Nat × Operand)}
    (h : checkHopA structs globals f f' f₁ f₂ X R L = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals)
    (hG : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₃ f₂) :
    FuncSimV c I f₃ f := by
  unfold checkHopA at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hP⟩, hR⟩, hL⟩, hLoc⟩, hD⟩ := h
  have hR' : hintOk structs f₁ (privRoots structs f₁) R = true := hR
  have hD' : Cfg.AdceH.checkFuncNoPre structs globals (mapFunc L f₁) f₂ = true := by
    rw [ImmFold.mapFuncM_eq] at hD; exact hD
  exact witnessHopVNoPre hA hP hR' hL hLoc hD' c I hc hg hG

/-- Witness-passing section refinement: proves `H.SecRefines (S'.update pre) S'` from explicit
    per-function intermediate stages `(p3, p4)` without invoking `ObjLs.plan`, `stage2`,
    `stage3`, `deadVals`, or `dropStores` inside the kernel. -/
theorem secWitness_sound {S' : HSection} {pre : List HFunc} {p3 p4 : HFunc → HFunc}
    (hn3 : ∀ f, (p3 f).name = f.name) (hn4 : ∀ f, (p4 f).name = f.name)
    (hV : ∀ f ∈ pre, ∀ I, FuncSimV S'.ctx I (p3 f) f)
    (hInj : ∀ f ∈ pre, ∀ I, FuncSim (HLang S'.ctx I) (Rel.injW S'.ctx I) (p4 f) (p3 f))
    (hNorm : ∀ f ∈ pre, ∃ f', S'.module.func? f.name = some f' ∧
      (f' = p4 f ∨ Cfg.AdceNorm.checkFunc S'.module.structs S'.module.globals (p4 f) f' = true)) :
    H.SecRefines (S'.update pre) S' := by
  have h1 : H.SecRefines (S'.update pre) (S'.update (pre.map p3)) := by
    simpa only [List.map_id] using LoadStore.secV (p := id) (p' := p3) (fun _ => rfl) hn3 hV
  have h2 : H.SecRefines (S'.update (pre.map p3)) (S'.update (pre.map p4)) :=
    LoadStore.secInj hn3 hn4 hInj
  have h3 : H.SecRefines (S'.update (pre.map p4)) S' := by
    refine AdceNorm.secCheckUpdate_sound (List.all_eq_true.mpr fun g hg => ?_)
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    obtain ⟨f', hf', hok⟩ := hNorm f hf
    rw [hn4 f, hf']
    rcases hok with rfl | hc
    · simp
    · simp [hc]
  exact h1.trans (h2.trans h3)

/-! ## The sections -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals f f'

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' :=
  LoadStore.secSound (checkFunc S'.module.structs S'.module.globals) (stage3 S'.module.structs) (stage4 S'.module.structs)
    (stage3_name _) (stage4_name _) (fun _ _ hc I => hopV hc S'.ctx I rfl rfl) (fun _ _ hc I => hopInj hc S'.ctx I rfl)
    (fun _ _ hc => (checkFunc_spec hc).2.2.2.2.2) h

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them.  Unconditional: no fact about the calldata or the code. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why `checkFunc` fails: the first hop that is refused. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  let P := plan structs f f'
  let Pr := privRoots structs P.f₁
  let L := fwdsOf structs f' P Pr
  let f₂ := LoadStore.stage2With L [] P.f₁
  let f₃ := LoadStore.stage2With (foldsOf P f₂) [] f₂
  let D := deadVals structs f₃ f'
  let f₄ := dropStores D f₃ f'
  if !hPre f then some "the input is not in strict SSA form"
  else if !AddFresh.addOkB f P.f₁ then some "extracts: the planner's input is not the input with fresh extracts added"
  else if !hPre P.f₁ then some "extracts: the input with the extracts is not in strict SSA form"
  else if !hintOk structs P.f₁ Pr P.R then some "forwarding: the facts claimed at the entry of a block are not inductive"
  else if !LoadStore.locatedB P.f₁ L then some "forwarding: a forwarded load's value is not in scope at the load"
  else
    ((Cfg.AdceH.whyFunc structs globals (mapFunc L P.f₁) f₂).map fun w => s!"forwarded loads: {w}") <|>
      ((AggAlias.whyFunc structs globals f₂ f₃).map fun w => s!"fields of makes: {w}") <|>
      (if deadOk structs D f₃ f₄ then none
        else some "stores: a store the output lacks is not into a private root nothing reads, or the output keeps a store there") <|>
      ((AdceNorm.whyFunc structs globals f₄ f').map fun w => s!"dead code: {w}")

end Fe.Sonatina.Stage3.Place.ObjLs
