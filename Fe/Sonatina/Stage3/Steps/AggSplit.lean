import Fe.Sonatina.Cfg.AddFresh
import Fe.Sonatina.Cfg.RangeEdge
import Fe.Sonatina.Stage3.Steps.AggAlias

/-!
# Class B of `aggregate_combine`: an aggregate phi split into one phi per field (`s3/aggcomb`)

Stage 1: the definitions and the check as `Bool` (the proofs follow).

The pass takes an aggregate phi `p` of a block, whose every incoming value is (through the aliases of class A) an `agg.make T …`, to
one phi `q_k` per field of `T` plus a make `p' = agg.make T q_0 … q_{m-1}`: the uses of `p` read `p'`, the extracts of `p` read `q_k`,
and `p` goes.  `checkFunc f₁ f₂` takes three hops, in the order `f₂ ⊑ mapFunc L g ⊑ g ⊑ f₁`:

* `g` is `f₁` with the phis and the makes `f₂` has and `f₁` does not added (`AddFresh.addFresh_sim`: `g` refines `f₁`);
* `mapFunc L g` has the uses of `p` read `p'` and the extracts' uses read their field operands (`AliasGen.aliasSim_gen`): `L` is the
  class A aliases of `g` and the seeds `p ↦ p'` (the make `p'` defines the alias after the value `p`);
* `f₂` is `mapFunc L g` without the dead statements and phis (`AdceH`).
-/

namespace Fe.Sonatina.Stage3.Place.AggSplit

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AggAlias (srcOf makesOf extractOf lost resolve)
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.AliasGen (AliasPoint AliasBlk Located)
open Fe.Sonatina.Stage3.Place.MemLeg

/-! ## The splits -/

/-- A split: the removed aggregate phi `p` of block `blk`, the make `p'` that replaces it, and the phis `qs` that are its fields. -/
structure Sp where
  p : Nat
  p' : Nat
  blk : Nat
  qs : List Nat
  deriving Repr, BEq

/-- The phis of `f₁` and of `f₂`: `f₂`'s order, with the phis `f₂` no longer has put back before the next one it keeps, and `f₁`'s
    phi where both have one of the name (`f₂`'s may read an alias). -/
def mergePhis : List Phi → List Phi → List Phi
  | ps, [] => ps
  | ps, q :: qs =>
    match ps.dropWhile (·.dst != q.dst) with
    | p :: rest => ps.takeWhile (·.dst != q.dst) ++ p :: mergePhis rest qs
    | [] => q :: mergePhis ps qs

/-- The `agg.make` statements of a block of `f₂` whose result `f₁` (its ids `I₁`) does not have. -/
def newMakes (I₁ : Steps.NatMap Unit) (b : HBlock) : List HStmt :=
  b.body.filter fun s => match s.dsts, s.inst with
    | [(d, _)], .aggMake _ _ => (I₁.find? d).isNone
    | _, _ => false

/-- The operands of an `agg.make` that are all values. -/
def makeVars (args : List AggArg) : Option (List Nat) :=
  args.mapM fun a => match a with
    | .op (.var q) => some q
    | _ => none

/-- The new makes of a block of `f₂` that no other new make reads, with their operands: the rebuilt aggregates, in the order of
    their field phis in the block's phi list (the order of the removed phis they replace: the makes themselves may come in another). -/
def topMakes (I₁ : Steps.NatMap Unit) (b₂ : HBlock) : List (Nat × List Nat) :=
  let ms := newMakes I₁ b₂
  let read := ms.flatMap fun s => match s.inst with | .aggMake _ args => args.filterMap AggArg.operand? | _ => []
  let tops := ms.filterMap fun s => match s.dsts, s.inst with
    | [(d, _)], .aggMake _ args => if read.contains (.var d) then none else (makeVars args).map fun qs => (d, qs)
    | _, _ => none
  let idx : Nat × List Nat → Nat := fun t => (t.2.head?.bind fun q => b₂.phis.findIdx? (·.dst == q)).getD 0
  tops.mergeSort fun a b => decide (idx a ≤ idx b)

/-- An aggregate type. -/
def isAgg : Ty → Bool
  | .struct _ | .array .. => true
  | _ => false

/-- What the inference decides: the splits, the phis it adds to `f₁` besides `f₂`'s (one for each aggregate field a rebuilt make is
    built over, which `f₂` splits in turn: the nested case), and the operands those rebuilt makes have in the extended function. -/
structure Plan where
  seeds : List Sp
  synth : List (Nat × Phi)
  fix : List (Nat × List Nat)
  makes : List (Nat × HStmt)

def Plan.empty : Plan := ⟨[], [], [], []⟩

def Plan.append (a b : Plan) : Plan := ⟨a.seeds ++ b.seeds, a.synth ++ b.synth, a.fix ++ b.fix, a.makes ++ b.makes⟩

/-- The operand `j` of the make that `a` is. -/
def fieldOp (M : List (Nat × List AggArg)) (a : Operand) (j : Nat) : Option Operand :=
  match a with
  | .var av => AggAlias.fieldOf M av j
  | .imm .. => none

/-- The split of a removed phi `φ` of block `blk` into the rebuilt make `t` over `qs`: a field `q` that is a new make of `f₂` (an
    aggregate field of the incoming makes) gets a phi of its own, fresh, which is split in turn; the next free id is returned.  `M`
    and `I₁` are the makes and the ids of `f₁`. -/
def planOne (M : List (Nat × List AggArg)) (I₁ : Steps.NatMap Unit) (b₂ : HBlock) (blk : Nat) (φ : Phi) (t : Nat) (qs : List Nat)
    (n : Nat) : Plan × Nat :=
  let nm := newMakes I₁ b₂
  let step : (List Nat × Plan × Nat) → Nat × Nat → (List Nat × Plan × Nat) := fun (acc, pl, n) (j, q) =>
    if b₂.phis.any (·.dst == q) then (acc ++ [q], pl, n)
    else
      match nm.find? (fun s => s.dsts.map (·.1) == [q]) with
      | some ⟨[(_, ty)], .aggMake _ args⟩ =>
        match makeVars args, φ.incoming.mapM (fun (a, pb) => (fieldOp M a j).map fun o => (o, pb)) with
        | some qs', some inc =>
          (acc ++ [n], ⟨⟨n, q, blk, qs'⟩ :: pl.seeds, (blk, ⟨n, ty, inc⟩) :: pl.synth, pl.fix, pl.makes⟩, n + 1)
        | _, _ => (acc ++ [q], pl, n)
      | _ => (acc ++ [q], pl, n)
  let (qs', pl, n') := (qs.zipIdx.map fun (q, j) => (j, q)).foldl step ([], Plan.empty, n)
  (⟨⟨φ.dst, t, blk, qs'⟩ :: pl.seeds, pl.synth, (t, qs') :: pl.fix, pl.makes⟩, n')

/-- The scalarized aggregate phis `olds` of block `blk` (`aggregate_scalarize`: no rebuilt make is left in `f₂`): each takes the next
    `k` new phis of `f₂`, `k` the number of fields of the first make that is an incoming value, as its fields, and gets a fresh make over
    them (an addition to `f₁`, dead in the output).  `M` and `I₁` are the makes and the ids of `f₁`. -/
def planScal (M : List (Nat × List AggArg)) (I₁ : Steps.NatMap Unit) (b₂ : HBlock) (blk : Nat) (olds : List Phi) (n : Nat) :
    Plan × Nat :=
  let news := (b₂.phis.filter fun φ => (I₁.find? φ.dst).isNone).map (·.dst)
  let step : Plan × List Nat × Nat → Phi → Plan × List Nat × Nat := fun (pl, rest, n) φ =>
    match φ.incoming.findSome? fun (a, _) => match a with
      | .var av => (M.lookup av).map List.length
      | .imm .. => none with
    | some k =>
      let qs := rest.take k
      if qs.length == k then
        (⟨⟨φ.dst, n, blk, qs⟩ :: pl.seeds, pl.synth, pl.fix,
          (blk, ⟨[(n, φ.ty)], .aggMake φ.ty (qs.map fun q => AggArg.op (.var q))⟩) :: pl.makes⟩, rest.drop k, n + 1)
      else (pl, rest, n)
    | none => (pl, rest, n)
  let (pl, _, n') := olds.foldl step (Plan.empty, news, n)
  (pl, n')

/-- The operand `j` of the make that `a` is, looking up in a `NatMap`. -/
def fieldOpM (MM : Steps.NatMap (List AggArg)) (a : Operand) (j : Nat) : Option Operand :=
  match a with
  | .var av => AggAlias.fieldOfM MM av j
  | .imm .. => none

/-- `planOne` using a precomputed `NatMap` of makes. -/
def planOneM (MM : Steps.NatMap (List AggArg)) (I₁ : Steps.NatMap Unit) (b₂ : HBlock) (blk : Nat) (φ : Phi)
    (t : Nat) (qs : List Nat) (n : Nat) : Plan × Nat :=
  let nm := newMakes I₁ b₂
  let step : (List Nat × Plan × Nat) → Nat × Nat → (List Nat × Plan × Nat) := fun (acc, pl, n) (j, q) =>
    if b₂.phis.any (·.dst == q) then (acc ++ [q], pl, n)
    else
      match nm.find? (fun s => s.dsts.map (·.1) == [q]) with
      | some ⟨[(_, ty)], .aggMake _ args⟩ =>
        match makeVars args, φ.incoming.mapM (fun (a, pb) => (fieldOpM MM a j).map fun o => (o, pb)) with
        | some qs', some inc =>
          (acc ++ [n], ⟨⟨n, q, blk, qs'⟩ :: pl.seeds, (blk, ⟨n, ty, inc⟩) :: pl.synth, pl.fix, pl.makes⟩, n + 1)
        | _, _ => (acc ++ [q], pl, n)
      | _ => (acc ++ [q], pl, n)
  let (qs', pl, n') := (qs.zipIdx.map fun (q, j) => (j, q)).foldl step ([], Plan.empty, n)
  (⟨⟨φ.dst, t, blk, qs'⟩ :: pl.seeds, pl.synth, (t, qs') :: pl.fix, pl.makes⟩, n')

/-- `planScal` using a precomputed `NatMap` of makes. -/
def planScalM (MM : Steps.NatMap (List AggArg)) (I₁ : Steps.NatMap Unit) (b₂ : HBlock) (blk : Nat) (olds : List Phi)
    (n : Nat) : Plan × Nat :=
  let news := (b₂.phis.filter fun φ => (I₁.find? φ.dst).isNone).map (·.dst)
  let step : Plan × List Nat × Nat → Phi → Plan × List Nat × Nat := fun (pl, rest, n) φ =>
    match φ.incoming.findSome? fun (a, _) => match a with
      | .var av => (MM.find? av).map List.length
      | .imm .. => none with
    | some k =>
      let qs := rest.take k
      if qs.length == k then
        (⟨⟨φ.dst, n, blk, qs⟩ :: pl.seeds, pl.synth, pl.fix,
          (blk, ⟨[(n, φ.ty)], .aggMake φ.ty (qs.map fun q => AggArg.op (.var q))⟩) :: pl.makes⟩, rest.drop k, n + 1)
      else (pl, rest, n)
    | none => (pl, rest, n)
  let (pl, _, n') := olds.foldl step (Plan.empty, news, n)
  (pl, n')

/-- The plan of a pair: in each block the removed aggregate phis of `f₁` matched, in order, with the rebuilt makes of `f₂`, or, when it
    has none, scalarized. -/
def planOf (f₁ f₂ : HFunc) : Plan :=
  let MM : Steps.NatMap (List AggArg) := .ofList (makesOf f₁)
  let B₂ := f₂.blockMap
  let I₁ := idSet f₁
  let I₂ := idSet f₂
  let base := (f₁.ids ++ f₂.ids).foldl max 0 + 1
  (f₁.blocks.foldl (fun (acc : Plan × Nat) b =>
    match B₂.find? b.id with
    | none => acc
    | some b₂ =>
      let olds := b.phis.filter fun φ => (I₂.find? φ.dst).isNone && isAgg φ.ty
      if olds.isEmpty then acc
      else
        let tops := topMakes I₁ b₂
        if tops.isEmpty then
          let (pl, n) := planScalM MM I₁ b₂ b.id olds acc.2
          (acc.1.append pl, n)
        else
          (olds.zip tops).foldl (fun (acc : Plan × Nat) (φ, t) =>
            let (pl, n) := planOneM MM I₁ b₂ b.id φ t.1 t.2 acc.2
            (acc.1.append pl, n)) acc)
    (Plan.empty, base)).1

/-- The splits of a pair. -/
def seedsOf (f₁ f₂ : HFunc) : List Sp := (planOf f₁ f₂).seeds

/-- `addNew` given a precomputed plan `pl`, indexing `f₂`'s blocks and `pl`'s tables in `NatMap`s. -/
def addNewWith (pl : Plan) (f₁ f₂ : HFunc) : HFunc :=
  let I₁ := idSet f₁
  let B₂ := f₂.blockMap
  let fixM : Steps.NatMap (List Nat) := .ofList pl.fix
  let synthM : Steps.NatMap (List Phi) :=
    pl.synth.foldr (fun (b, φ) m => m.insert b (φ :: (m.find? b).getD [])) .empty
  let makesM : Steps.NatMap (List HStmt) :=
    pl.makes.foldr (fun (b, s) m => m.insert b (s :: (m.find? b).getD [])) .empty
  { f₁ with blocks := f₁.blocks.map fun b =>
      match B₂.find? b.id with
      | none => b
      | some b₂ =>
        let fixMake (s : HStmt) : HStmt := match s.dsts, s.inst with
          | [(d, _)], .aggMake T _ => match fixM.find? d with
            | some qs => ⟨s.dsts, .aggMake T (qs.map fun q => AggArg.op (.var q))⟩
            | none => s
          | _, _ => s
        { b with phis := mergePhis b.phis b₂.phis ++ (synthM.find? b.id).getD [],
                 body := (makesM.find? b.id).getD [] ++ (newMakes I₁ b₂).map fixMake ++ b.body } }

/-- `f₁` with `f₂`'s new phis merged into each block's phi list, the phis of the plan after them, and the makes of the plan and `f₂`'s
    new makes (the rebuilt makes over the plan's phis) put in front of its body. -/
def addNew (f₁ f₂ : HFunc) : HFunc :=
  addNewWith (planOf f₁ f₂) f₁ f₂

def seedL (S : List Sp) : List (Nat × Operand) := S.map fun sd => (sd.p, Operand.var sd.p')

/-- Rounds of `resolve` (the extracts' aliases through the make a seeded alias leads to) until the aliases stop changing. -/
def inferAux (M : List (Nat × List AggArg)) (ls : List (Nat × Nat × Nat)) (seeds : List (Nat × Operand)) :
    Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let L' := seeds ++ ls.filterMap (resolve M L)
    if L' == L then L else inferAux M ls seeds n L'

/-- `inferAux` using precomputed `NatMap`s for `M` and each round's `L`. -/
def inferAuxM (MM : Steps.NatMap (List AggArg)) (ls : List (Nat × Nat × Nat)) (seeds : List (Nat × Operand)) :
    Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let LM := Steps.NatMap.ofList L
    let L' := seeds ++ ls.filterMap (AggAlias.resolveM MM LM)
    if L' == L then L else inferAuxM MM ls seeds n L'

theorem inferAuxM_seeds (MM : Steps.NatMap (List AggArg)) (ls : List (Nat × Nat × Nat))
    (seeds : List (Nat × Operand)) :
    ∀ n L, (∃ rest, L = seeds ++ rest) → ∃ rest, inferAuxM MM ls seeds n L = seeds ++ rest
  | 0, _, h => h
  | n + 1, L, h => by
    unfold inferAuxM
    dsimp only
    split
    · exact h
    · exact inferAuxM_seeds MM ls seeds n _ ⟨_, rfl⟩

/-- The aliases of a pair: the seeds, and the extracts `f₂` lost (class A). -/
def aliases (g f₂ : HFunc) (S : List Sp) : List (Nat × Operand) :=
  let ls := lost g f₂
  inferAuxM (Steps.NatMap.ofList (makesOf g)) ls (seedL S) (ls.length + 2) (seedL S)

/-! ## What a split says of `g` -/

/-- The operand a phi takes from the predecessor `b`. -/
def phiFrom (φ : Phi) (b : Nat) : Option Operand := (φ.incoming.find? (·.2 == b)).map (·.1)

def phiIn (g : HFunc) (blk q : Nat) : Option Phi := (g.block? blk).bind fun b => b.phis.find? (·.dst == q)

/-- The make that the incoming value `a` of `p` is at the end of the predecessor `b`: `a` or its alias, and each field `k` of the make
    is the operand `om` whose alias is the operand `q_k`'s phi takes from `b`.  `M` is the makes of `g`. -/
def edgeOk (g : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (M : List (Nat × List AggArg)) (L : List (Nat × Operand))
    (sd : Sp) (a : Operand) (b : Nat) : Bool :=
  match g.block? b, a with
  | some pb, .var av =>
    match srcOf L av with
    | some m =>
      match M.lookup m with
      | some args =>
        args.length == sd.qs.length && useOk D T b pb.body.length (.var m) && useOk D T b pb.body.length a &&
          (sd.qs.zip args).all fun (q, ar) => match ar, (phiIn g sd.blk q).bind (phiFrom · b) with
            | .op om, some o =>
              aliasOp L om == o && useOk D T b pb.body.length om && useOk D T b pb.body.length o
            | _, _ => false
      | none => false
    | none => false
  | _, _ => false

/-- One split of `g` is as the proof reads it: `p` is a phi of its block with the incoming values `edgeOk`, `p'` is a statement of
    the block `agg.make T q_0 … q_{m-1}` over `qs`, phis of the block that are not `p`. -/
def splitOk (g : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (M : List (Nat × List AggArg)) (L : List (Nat × Operand))
    (sd : Sp) : Bool :=
  match phiIn g sd.blk sd.p, g.block? sd.blk with
  | some φ, some b =>
    sd.qs.all (fun q => (phiIn g sd.blk q).isSome && q != sd.p) &&
      b.body.any (fun s => s.dsts.map (·.1) == [sd.p'] && match s.inst with
        | .aggMake _ args => makeVars args == some sd.qs
        | _ => false) &&
      φ.incoming.all fun (a, pb) => edgeOk g D T M L sd a pb
  | _, _ => false

/-- The alias `p'` is in scope at every read of `p` (a statement, a terminator, a phi on an edge). -/
def coveredOk (g : HFunc) (D : Steps.NatMap Steps.Def) (S : List Sp) : Bool :=
  let T := g.dom
  S.all fun sd => g.blocks.all fun b =>
    (b.body.zipIdx.all fun (s, k) =>
      !((s.inst.ops.flatMap Operand.ids).contains sd.p) || useOk D T b.id k (.var sd.p')) &&
    (!((b.term.ops.flatMap Operand.ids).contains sd.p) || useOk D T b.id b.body.length (.var sd.p')) &&
    (b.phis.all fun φ => φ.incoming.all fun q => !(q.1.ids.contains sd.p) ||
      match g.block? q.2 with
      | some pb => useOk D T pb.id pb.body.length (.var sd.p')
      | none => false)

/-- The class A entries of `L` (all but the seeds) are as `AggAlias` reads them. -/
def entriesOk (g : HFunc) (D : Steps.NatMap Steps.Def) (S : List Sp) (L : List (Nat × Operand)) : Bool :=
  let T := g.dom
  let M := makesOf g
  (L.filter fun p => !S.any (·.p == p.1)).all fun p => AggAlias.entryOk g D T M L p.1 p.2

/-- `edgeOk` using precomputed `blockMap`, `makes` map, and `L` map (`edgeOkM_eq`). -/
def edgeOkM (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (MM : Steps.NatMap (List AggArg)) (LM : Steps.NatMap Operand) (sd : Sp) (a : Operand) (b : Nat) : Bool :=
  match bm.find? b, a with
  | some pb, .var av =>
    match AggAlias.srcOfM LM av with
    | some m =>
      match MM.find? m with
      | some args =>
        args.length == sd.qs.length && useOk D T b pb.body.length (.var m) && useOk D T b pb.body.length a &&
          (sd.qs.zip args).all fun (q, ar) =>
            match ar, ((bm.find? sd.blk).bind fun blk => blk.phis.find? (·.dst == q)).bind (phiFrom · b) with
            | .op om, some o =>
              ImmFold.aliasOpM LM om == o && useOk D T b pb.body.length om && useOk D T b pb.body.length o
            | _, _ => false
      | none => false
    | none => false
  | _, _ => false

theorem edgeOkM_eq (g : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (L : List (Nat × Operand))
    (sd : Sp) (a : Operand) (b : Nat) :
    edgeOkM g.blockMap D T (Steps.NatMap.ofList (makesOf g)) (Steps.NatMap.ofList L) sd a b =
      edgeOk g D T (makesOf g) L sd a b := by
  unfold edgeOkM edgeOk phiIn
  rw [HFunc.blockMap_find? g b]
  cases g.block? b with
  | none => rfl
  | some pb =>
    cases a with
    | imm _ _ => rfl
    | var av =>
      dsimp only
      rw [AggAlias.srcOfM_eq]
      cases srcOf L av with
      | none => rfl
      | some m =>
        dsimp only
        rw [Steps.NatMap.find?_ofList]
        cases (makesOf g).lookup m with
        | none => rfl
        | some args =>
          simp only [HFunc.blockMap_find?, ImmFold.aliasOpM_eq]

/-- `splitOk` using precomputed `blockMap`, `makes` map, and `L` map (`splitOkM_eq`). -/
def splitOkM (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (MM : Steps.NatMap (List AggArg)) (LM : Steps.NatMap Operand) (sd : Sp) : Bool :=
  match bm.find? sd.blk with
  | some b =>
    match b.phis.find? (·.dst == sd.p) with
    | some φ =>
      sd.qs.all (fun q => (b.phis.find? (·.dst == q)).isSome && q != sd.p) &&
        b.body.any (fun s => s.dsts.map (·.1) == [sd.p'] && match s.inst with
          | .aggMake _ args => makeVars args == some sd.qs
          | _ => false) &&
        φ.incoming.all fun (a, pb) => edgeOkM bm D T MM LM sd a pb
    | none => false
  | none => false

theorem splitOkM_eq (g : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (L : List (Nat × Operand))
    (sd : Sp) :
    splitOkM g.blockMap D T (Steps.NatMap.ofList (makesOf g)) (Steps.NatMap.ofList L) sd =
      splitOk g D T (makesOf g) L sd := by
  unfold splitOkM splitOk phiIn
  rw [HFunc.blockMap_find? g sd.blk]
  cases g.block? sd.blk with
  | none => rfl
  | some b =>
    simp only [Option.bind_some]
    cases b.phis.find? (·.dst == sd.p) with
    | none => rfl
    | some φ =>
      simp only [edgeOkM_eq]

/-- Single-pass `coveredOk` using a `NatMap` from split phi ids to rebuilt make ids and `blockMap` (`coveredOk_of_M`). -/
def coveredOkM (g : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (S : List Sp) : Bool :=
  let SM : Steps.NatMap Nat := .ofList (S.map fun sd => (sd.p, sd.p'))
  g.blocks.all fun b =>
    (b.body.zipIdx.all fun (s, k) =>
      (s.inst.ops.flatMap Operand.ids).all fun v => match SM.find? v with
        | some p' => useOk D T b.id k (.var p')
        | none => true) &&
    ((b.term.ops.flatMap Operand.ids).all fun v => match SM.find? v with
      | some p' => useOk D T b.id b.body.length (.var p')
      | none => true) &&
    (b.phis.all fun φ => φ.incoming.all fun q => q.1.ids.all fun v => match SM.find? v with
      | some p' => match bm.find? q.2 with
        | some pb => useOk D T pb.id pb.body.length (.var p')
        | none => false
      | none => true)

theorem lookup_map_nodup {α β : Type} (k : α → Nat) (v : α → β) :
    ∀ {l : List α}, (l.map k).Nodup → ∀ {a : α}, a ∈ l → (l.map fun x => (k x, v x)).lookup (k a) = some (v a)
  | [], _, _, h => by cases h
  | x :: xs, hnd, a, ha => by
    obtain ⟨hx, hnd⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.lookup_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp
    · have hne : k a ≠ k x := fun heq => hx (List.mem_map.mpr ⟨a, hmem, heq⟩)
      have hbf : (k a == k x) = false := beq_eq_false_iff_ne.mpr hne
      simp only [hbf]
      exact lookup_map_nodup k v hnd hmem

theorem coveredOk_of_M {g : HFunc} {D : Steps.NatMap Steps.Def} {S : List Sp}
    (hnd : (S.map (·.p)).Nodup) (h : coveredOkM g g.blockMap D g.dom S = true) : coveredOk g D S = true := by
  unfold coveredOkM at h
  unfold coveredOk
  refine List.all_eq_true.mpr fun sd hsd => List.all_eq_true.mpr fun b hb => ?_
  have hsm : (Steps.NatMap.ofList (S.map fun sd => (sd.p, sd.p'))).find? sd.p = some sd.p' := by
    rw [Steps.NatMap.find?_ofList]
    exact lookup_map_nodup (·.p) (·.p') hnd hsd
  have hblk := List.all_eq_true.mp h b hb
  simp only [Bool.and_eq_true] at hblk ⊢
  obtain ⟨⟨hbody, hterm⟩, hphis⟩ := hblk
  refine ⟨⟨List.all_eq_true.mpr fun ⟨s, k⟩ hsk => ?_, ?_⟩, List.all_eq_true.mpr fun φ hφ => List.all_eq_true.mpr fun q hq => ?_⟩
  · by_cases hm : sd.p ∈ s.inst.ops.flatMap Operand.ids
    · have hu := List.all_eq_true.mp (List.all_eq_true.mp hbody (s, k) hsk) sd.p hm
      rw [hsm] at hu
      exact Bool.or_eq_true_iff.mpr (Or.inr hu)
    · exact Bool.or_eq_true_iff.mpr (Or.inl (by simp [hm]))
  · by_cases hm : sd.p ∈ b.term.ops.flatMap Operand.ids
    · have hu := List.all_eq_true.mp hterm sd.p hm
      rw [hsm] at hu
      exact Bool.or_eq_true_iff.mpr (Or.inr hu)
    · exact Bool.or_eq_true_iff.mpr (Or.inl (by simp [hm]))
  · by_cases hm : sd.p ∈ q.1.ids
    · have hu := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hphis φ hφ) q hq) sd.p hm
      rw [hsm, HFunc.blockMap_find? g q.2] at hu
      exact Bool.or_eq_true_iff.mpr (Or.inr hu)
    · exact Bool.or_eq_true_iff.mpr (Or.inl (by simp [hm]))

/-- `entriesOk` using precomputed `defMap`, `makes` map, `L` map, and seed set (`entriesOk_of_M`). -/
def entriesOkM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (MM : Steps.NatMap (List AggArg)) (LM : Steps.NatMap Operand) (S : List Sp) (L : List (Nat × Operand)) : Bool :=
  let SMap : Steps.NatMap Unit := .ofList (S.map fun sd => (sd.p, ()))
  L.all fun p => (SMap.find? p.1).isSome || AggAlias.entryOkM dm D T MM LM p.1 p.2

theorem entriesOk_of_M {g : HFunc} {D : Steps.NatMap Steps.Def} {S : List Sp} {L : List (Nat × Operand)}
    (h : entriesOkM g.defMap D g.dom (Steps.NatMap.ofList (makesOf g)) (Steps.NatMap.ofList L) S L = true) :
    entriesOk g D S L = true := by
  unfold entriesOkM at h
  unfold entriesOk
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨hpm, hns⟩ := List.mem_filter.mp hp
  have hp' := List.all_eq_true.mp h p hpm
  have hnone : (Steps.NatMap.ofList (S.map fun sd => (sd.p, ()))).find? p.1 = none := by
    rw [Steps.NatMap.find?_ofList]
    cases hlk : (S.map fun sd => (sd.p, ())).lookup p.1 with
    | none => rfl
    | some _ =>
      have hmem := Steps.mem_of_lookup hlk
      obtain ⟨sd, hsd, heq⟩ := List.mem_map.mp hmem
      have h1 : sd.p = p.1 := congrArg Prod.fst heq
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hns
      exact absurd h1 (hns sd hsd)
  simp only [hnone, Option.isSome_none, Bool.false_or] at hp'
  exact AggAlias.entryOk_of_entryOkM hp'

/-! ## The check -/

def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  let pl := planOf f₁ f₂
  let S := pl.seeds
  if S.isEmpty || !decide ((S.map (·.p)).Nodup) then false else
  let g := addNewWith pl f₁ f₂
  if !AddFresh.addOkB f₁ g then false else
  let Sc := DomScope.of g
  if !hPreWith Sc.skel Sc.dom then false else
  let L := aliases g f₂ S
  let bm := g.blockMap
  let dm := g.defMap
  let MM := Steps.NatMap.ofList (makesOf g)
  let LM := Steps.NatMap.ofList L
  S.all (splitOkM bm Sc.defs Sc.dom MM LM) && coveredOkM g bm Sc.defs Sc.dom S &&
    entriesOkM dm Sc.defs Sc.dom MM LM S L &&
    AdceH.checkFunc structs globals (ImmFold.mapFuncM L g) f₂

def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Option String :=
  let S := seedsOf f₁ f₂
  let g := addNew f₁ f₂
  let L := aliases g f₂ S
  let D := Steps.defsOf g.skel
  if S.isEmpty then some "no aggregate phi lost"
  else if !decide ((S.map (·.p)).Nodup) then some "a phi is split twice"
  else if !AddFresh.addOkB f₁ g then some "the phis and makes the output has are not fresh pure additions to the input"
  else if !hPre g then some "the input with the additions fails hPre"
  else if !S.all (splitOk g D g.dom (makesOf g) L) then some "an aggregate phi lost is not split into field phis over the makes of its incoming values"
  else if !coveredOk g D S then some "the rebuilt make does not dominate a read of the phi it replaces"
  else if !entriesOk g D S L then some "a value the output lost is not the extract of a field of an agg.make in scope"
  else AdceH.whyFunc structs globals (mapFunc L g) f₂


/-! ## What the check gives -/

/-- What `edgeOk` says of the incoming value `a` of the split's phi from `b`. -/
def EdgeSem (g : HFunc) (L : List (Nat × Operand)) (sd : Sp) (a : Operand) (b : Nat) : Prop :=
  ∃ (pb : HBlock) (av m : Nat) (args : List AggArg), g.block? b = some pb ∧ a = .var av ∧ srcOf L av = some m ∧
    (makesOf g).lookup m = some args ∧ args.length = sd.qs.length ∧ DomAt g.skel g.dom b pb.body.length m ∧
    DomAt g.skel g.dom b pb.body.length av ∧
    ∀ (k q : Nat) (ar : AggArg), sd.qs[k]? = some q → args[k]? = some ar →
      ∃ om o, ar = .op om ∧ (phiIn g sd.blk q).bind (phiFrom · b) = some o ∧ aliasOp L om = o ∧
        (∀ x, om = .var x → DomAt g.skel g.dom b pb.body.length x) ∧
        (∀ x, o = .var x → DomAt g.skel g.dom b pb.body.length x)

/-- What `splitOk` says: the phi `p`, the make `p'` over the phis `qs`, and the edges. -/
def SpS (g : HFunc) (L : List (Nat × Operand)) (sd : Sp) : Prop :=
  ∃ (blkB : HBlock) (φp : Phi) (kb : Nat) (ty T : Ty), g.block? sd.blk = some blkB ∧ phiIn g sd.blk sd.p = some φp ∧
    (∀ q ∈ sd.qs, (phiIn g sd.blk q).isSome = true ∧ q ≠ sd.p) ∧
    blkB.body[kb]? = some (⟨[(sd.p', ty)], .aggMake T (sd.qs.map fun q => AggArg.op (.var q))⟩ : HStmt) ∧
    ∀ q ∈ φp.incoming, EdgeSem g L sd q.1 q.2

theorem makeVars_eq : ∀ {args : List AggArg} {qs : List Nat}, makeVars args = some qs →
    args = qs.map fun q => AggArg.op (.var q)
  | [], qs, h => by
    simp [makeVars] at h
    subst h
    rfl
  | a :: as, qs, h => by
    have h' : (a :: as).mapM (fun a : AggArg => match a with
        | .op (.var q) => some q
        | _ => none) = some qs := h
    obtain ⟨v, vs', hv, hr, rfl⟩ := AddFresh.mapM_cons_eq_some h'
    cases a with
    | zero T => simp at hv
    | op o =>
      cases o with
      | imm _ _ => simp at hv
      | var q =>
        simp only [Option.some.injEq] at hv
        subst hv
        simp only [List.map_cons]
        rw [makeVars_eq hr]

theorem edgeOk_sem {g : HFunc} {L : List (Nat × Operand)} {sd : Sp} {a : Operand} {b : Nat}
    (hP : hPre g = true)
    (h : edgeOk g (Steps.defsOf g.skel) g.dom (makesOf g) L sd a b = true) : EdgeSem g L sd a b := by
  unfold edgeOk at h
  cases hb : g.block? b with
  | none => rw [hb] at h; simp at h
  | some pb =>
    cases a with
    | imm w c => rw [hb] at h; simp at h
    | var av =>
      rw [hb] at h
      simp only at h
      cases hm : srcOf L av with
      | none => rw [hm] at h; simp at h
      | some m =>
        rw [hm] at h
        simp only at h
        cases hl : (makesOf g).lookup m with
        | none => rw [hl] at h; simp at h
        | some args =>
          rw [hl] at h
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          obtain ⟨⟨⟨hlen, huse⟩, huse'⟩, hall⟩ := h
          refine ⟨pb, av, m, args, hb, rfl, hm, hl, hlen, AggAlias.useOk_dom hP huse m rfl,
            AggAlias.useOk_dom hP huse' av rfl, ?_⟩
          intro k q ar hq har
          have hmem : (q, ar) ∈ sd.qs.zip args :=
            List.mem_iff_getElem?.mpr ⟨k, List.getElem?_zip_eq_some.mpr ⟨hq, har⟩⟩
          have := hall (q, ar) hmem
          cases ar with
          | zero T => simp at this
          | op om =>
            cases hq' : (phiIn g sd.blk q).bind (phiFrom · b) with
            | none => simp [hq'] at this
            | some o =>
              simp only [hq', beq_iff_eq, Bool.and_eq_true] at this
              exact ⟨om, o, rfl, rfl, this.1.1, AggAlias.useOk_dom hP this.1.2, AggAlias.useOk_dom hP this.2⟩

theorem splitOk_sem {g : HFunc} {L : List (Nat × Operand)} {sd : Sp} (hP : hPre g = true)
    (h : splitOk g (Steps.defsOf g.skel) g.dom (makesOf g) L sd = true) : SpS g L sd := by
  unfold splitOk at h
  cases hφ : phiIn g sd.blk sd.p with
  | none => rw [hφ] at h; simp at h
  | some φ =>
    cases hb : g.block? sd.blk with
    | none => rw [hφ, hb] at h; simp at h
    | some blkB =>
      rw [hφ, hb] at h
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, List.any_eq_true] at h
      obtain ⟨⟨hqs, s, hs, hsm⟩, hedge⟩ := h
      obtain ⟨kb, hkb⟩ := List.mem_iff_getElem?.mp hs
      -- the statement is `p' = agg.make T qs`
      rcases s with ⟨ds, i⟩
      simp only at hsm
      rcases ds with _ | ⟨⟨d, ty⟩, _ | ⟨d₂, ds⟩⟩
      · simp at hsm
      · cases i with
        | aggMake T args =>
          simp only [List.map_cons, List.map_nil, beq_iff_eq, List.cons.injEq, and_true, Bool.and_eq_true] at hsm
          obtain ⟨hd, hmk⟩ := hsm
          have hmk' : makeVars args = some sd.qs := by simpa using hmk
          subst hd
          refine ⟨blkB, φ, kb, ty, T, hb, hφ, fun q hq => ?_, ?_, fun q hq => edgeOk_sem hP (hedge q hq)⟩
          · obtain ⟨h1, h2⟩ := hqs q hq
            exact ⟨h1, h2⟩
          · rw [← makeVars_eq hmk']
            exact hkb
        | _ => simp at hsm
      · simp at hsm


/-! ## The facts along a run -/

/-- At an environment where the phi `p` and its field phis are bound: `p` is the aggregate of the fields' values. -/
def SplitFact (sd : Sp) (e : HEnv) : Prop :=
  ∃ fs, e[sd.p]? = some (.agg fs) ∧ sd.qs.map (fun q => e[q]?) = fs.map some

/-- At the point before statement `k` of block `b`: `SplitFact` for each split whose phi is in scope. -/
def SplitPt (g : HFunc) (S : List Sp) (b k : Nat) (e : HEnv) : Prop :=
  ∀ sd ∈ S, DomAt g.skel g.dom b k sd.p → SplitFact sd e

/-- The values the phis would take entering the block of `sd` from `p0`, read in `e` (the end of `p0`): the incoming value of `p` is
    the aggregate of the values of the incoming operands of the field phis. -/
def EdgeFact (g : HFunc) (sd : Sp) (p0 : Nat) (e : HEnv) : Prop :=
  ∀ a, (phiIn g sd.blk sd.p).bind (phiFrom · p0) = some a → ∃ fs, H.evalOp e a = some (.agg fs) ∧
    sd.qs.map (fun q => ((phiIn g sd.blk q).bind (phiFrom · p0)).bind (H.evalOp e)) = fs.map some

theorem mapM_length {α β : Type} {F : α → Option β} : ∀ {l : List α} {vs : List β}, l.mapM F = some vs →
    vs.length = l.length
  | [], vs, h => by simp at h; subst h; rfl
  | a :: l, vs, h => by
    obtain ⟨v, vs', hv, hr, rfl⟩ := AddFresh.mapM_cons_eq_some h
    simp [mapM_length hr]

/-- The edge fact, from the values at the end of the predecessor. -/
theorem edgeFact_of {c : H.Ctx} {g : HFunc} {L : List (Nat × Operand)} {sd : Sp} (hP : hPre g = true) (hS : SpS g L sd)
    {b : Nat} {pb : HBlock} (hb : g.block? b = some pb) {e : HEnv} (hα : AliasPoint g L b pb.body.length e)
    {st : H.State} (hd : DefPoint (AggAlias.makeSpec c) g b pb.body.length e st) : EdgeFact g sd b e := by
  intro a hfa
  obtain ⟨blkB, φp, kb, ty, T, hbB, hφ, hqs, hmk, hedges⟩ := hS
  rw [hφ] at hfa
  simp only [Option.bind_some, phiFrom, Option.map_eq_some_iff] at hfa
  obtain ⟨⟨a₀, b₀⟩, hfind, rfl⟩ := hfa
  have hq : (a₀, b₀) ∈ φp.incoming := List.mem_of_find?_eq_some hfind
  have hb₀ : b₀ = b := by simpa using List.find?_some hfind
  subst hb₀
  obtain ⟨pb', av, m, args, hb', ha, hm, hl, hlen, hdomM, hdomA, hfields⟩ := hedges _ hq
  rw [hb] at hb'
  cases hb'
  simp only at ha
  subst ha
  -- the make `m`
  obtain ⟨ba, ka, blkm, T', ty', hbl, hbody⟩ := AggAlias.mem_makesOf hP (Steps.mem_of_lookup hl)
  have hsupp : (AggAlias.makeSpec c).supp ⟨[(m, ty')], .aggMake T' args⟩ = true := rfl
  obtain ⟨-, w, hw, hv⟩ := hd ba ka blkm _ hbl hbody hsupp m (by simp) hdomM
  have hmk' : args.mapM (H.evalAggArg c e) = some (match w with | .agg fs => fs | _ => []) ∧ ∃ fs, w = .agg fs := by
    simp only [AggAlias.makeSpec] at hv
    cases hm' : args.mapM (H.evalAggArg c e) with
    | none => simp [hm'] at hv
    | some vs =>
      simp only [hm', Option.map_some, Option.some.injEq] at hv
      subst hv
      exact ⟨rfl, vs, rfl⟩
  obtain ⟨hmapM, fs, rfl⟩ := hmk'
  simp only at hmapM
  have hem : e[m]? = some (.agg fs) := hw
  -- the value of the incoming operand
  have hea : e[av]? = some (.agg fs) := by
    rcases AggAlias.srcOf_cases hm with ⟨-, rfl⟩ | hlk
    · exact hem
    · obtain ⟨val, h1, h2⟩ := hα av (.var m) hlk hdomA (fun x hx => by cases hx; exact hdomM)
      simp only [H.evalOp] at h2
      rw [hem] at h2
      cases h2
      exact h1
  refine ⟨fs, by simpa [H.evalOp] using hea, ?_⟩
  have hlenfs : fs.length = args.length := mapM_length hmapM
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map, List.getElem?_map]
  cases hqk : sd.qs[k]? with
  | none =>
    have : args[k]? = none := by
      rw [List.getElem?_eq_none_iff] at hqk ⊢
      omega
    have h2 : fs[k]? = none := by
      rw [List.getElem?_eq_none_iff] at this ⊢
      omega
    simp [h2]
  | some q =>
    have hak : ∃ ar, args[k]? = some ar := by
      have : k < args.length := by
        have := (List.getElem?_eq_some_iff.mp hqk).1
        omega
      exact ⟨args[k], List.getElem?_eq_getElem this⟩
    obtain ⟨ar, har⟩ := hak
    obtain ⟨om, o, rfl, ho, hao, hdomom, hdomo⟩ := hfields k q ar hqk har
    obtain ⟨w', hw', hom⟩ := AggAlias.mapM_getElem? _ hmapM har
    simp only [H.evalAggArg] at hom
    simp only [Option.map_some, ho, Option.bind_some]
    rw [hw']
    simp only [Option.map_some]
    rw [← hao, AliasGen.aliasOp_agree hα hdomom (fun u x hu hlu => by
      subst hu
      have : aliasOp L (.var u) = .var x := by simp [aliasOp, hlu]
      exact hdomo x (by rw [← hao, this]))]
    exact congrArg some hom

theorem phiIn_spec {g : HFunc} {blk q : Nat} {φ : Phi} (h : phiIn g blk q = some φ) :
    ∃ b, g.block? blk = some b ∧ φ ∈ b.phis ∧ φ.dst = q := by
  unfold phiIn at h
  obtain ⟨b, hb, hf⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨b, hb, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

/-- What entering from `p0` binds a phi to: the value of its operand for `p0` there. -/
theorem enter_phi {structs : List (String × List Ty)} {e env₁ : HEnv} {blk : HBlock} {p0 : Nat}
    (hnd : (blk.phis.map (·.dst)).Nodup) (he : H.enter structs e (some p0) blk = some env₁) {φ : Phi}
    (hφ : φ ∈ blk.phis) :
    ∃ w, env₁[φ.dst]? = some w ∧ ((φ.incoming.find? (·.2 == p0)).bind fun (o, _) => H.evalOp e o) = some w := by
  obtain ⟨vals, hm, hbind⟩ := Fe.Sonatina.Cfg.RangeH.enter_vals he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hφ
  obtain ⟨w, hw, hF⟩ := AggAlias.mapM_getElem? _ hm hj
  refine ⟨w, Fe.Sonatina.Cfg.RangeH.bindVals_at (by simpa [List.map_map, Function.comp_def] using hnd) hbind
    (j := j) (d := (φ.dst, φ.ty)) (by simp [hj]) hw, hF⟩

theorem phiFrom_eval {φ : Phi} {p0 : Nat} {e : HEnv} :
    ((some φ).bind (phiFrom · p0)).bind (H.evalOp e) = (φ.incoming.find? (·.2 == p0)).bind fun (o, _) => H.evalOp e o := by
  simp only [Option.bind_some, phiFrom]
  cases φ.incoming.find? (·.2 == p0) with
  | none => rfl
  | some oo => rfl

theorem phis_nodup {g : HFunc} (hP : hPre g = true) {blk : Nat} {b : HBlock} (hb : g.block? blk = some b) :
    (b.phis.map (·.dst)).Nodup := by
  have hmem : b.skel ∈ g.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  simpa [H.HBlock.skel] using (uniqueDefs_of hP).phis hmem

/-- Entering the block from `p0`, with the edge fact at the end of `p0`: the split fact holds. -/
theorem splitFact_enter {structs : List (String × List Ty)} {g : HFunc} {L : List (Nat × Operand)} {sd : Sp}
    (hP : hPre g = true) (hS : SpS g L sd) {p0 : Nat} {e env₁ : HEnv} {blkB : HBlock}
    (hbB : g.block? sd.blk = some blkB) (he : H.enter structs e (some p0) blkB = some env₁)
    (hef : EdgeFact g sd p0 e) : SplitFact sd env₁ := by
  obtain ⟨blkB', φp, kb, ty, T, hbB', hφ, hqs, hmk, hedges⟩ := hS
  rw [hbB] at hbB'
  cases hbB'
  have hnd := phis_nodup hP hbB
  obtain ⟨b', hb', hφmem, hφd⟩ := phiIn_spec hφ
  rw [hbB] at hb'
  cases hb'
  obtain ⟨w, hw, hwv⟩ := enter_phi hnd he hφmem
  obtain ⟨⟨a, pp⟩, hf⟩ : ∃ r, φp.incoming.find? (·.2 == p0) = some r := by
    cases hf : φp.incoming.find? (·.2 == p0) with
    | none => rw [hf] at hwv; simp at hwv
    | some r => exact ⟨r, rfl⟩
  have hfa : (phiIn g sd.blk sd.p).bind (phiFrom · p0) = some a := by
    rw [hφ]; simp [phiFrom, hf]
  obtain ⟨fs, hev, hfs⟩ := hef a hfa
  rw [hf] at hwv
  simp only [Option.bind_some] at hwv
  rw [hev] at hwv
  cases hwv
  refine ⟨fs, by rw [← hφd]; exact hw, ?_⟩
  rw [← hfs]
  apply List.map_congr_left
  intro q hq
  obtain ⟨hsome, -⟩ := hqs q hq
  cases hqφ : phiIn g sd.blk q with
  | none => rw [hqφ] at hsome; simp at hsome
  | some φq =>
    obtain ⟨b'', hb'', hmemq, hdq⟩ := phiIn_spec hqφ
    rw [hbB] at hb''
    cases hb''
    obtain ⟨wq, hwq, hwqv⟩ := enter_phi hnd he hmemq
    rw [hdq] at hwq
    rw [phiFrom_eval, hwqv]
    exact hwq

/-! ## The aliases: the seeds, and the extracts' -/

theorem inferAux_seeds (M : List (Nat × List AggArg)) (ls : List (Nat × Nat × Nat)) (seeds : List (Nat × Operand)) :
    ∀ (n : Nat) (L : List (Nat × Operand)), (∃ rest, L = seeds ++ rest) → ∃ rest, inferAux M ls seeds n L = seeds ++ rest
  | 0, L, h => h
  | n + 1, L, h => by
    simp only [inferAux]
    split
    · exact h
    · exact inferAux_seeds M ls seeds n _ ⟨_, rfl⟩

theorem aliases_seeds (g f₂ : HFunc) (S : List Sp) : ∃ rest, aliases g f₂ S = seedL S ++ rest :=
  inferAuxM_seeds _ _ _ _ _ ⟨[], by simp⟩

theorem lookup_seedL {S : List Sp} {v : Nat} {o : Operand} (h : (seedL S).lookup v = some o) :
    ∃ sd ∈ S, sd.p = v ∧ o = .var sd.p' := by
  induction S with
  | nil => simp [seedL] at h
  | cons sd S ih =>
    simp only [seedL, List.map_cons, List.lookup_cons] at h
    by_cases hv : sd.p = v
    · simp [hv] at h
      exact ⟨sd, List.mem_cons_self .., hv, h.symm⟩
    · have hv' : (v == sd.p) = false := beq_eq_false_iff_ne.mpr (Ne.symm hv)
      simp only [hv'] at h
      obtain ⟨sd', hs, h1, h2⟩ := ih h
      exact ⟨sd', List.mem_cons_of_mem _ hs, h1, h2⟩

theorem lookup_seedL_none {S : List Sp} {v : Nat} (h : v ∉ S.map (·.p)) : (seedL S).lookup v = none := by
  induction S with
  | nil => rfl
  | cons sd S ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [seedL, List.map_cons, List.lookup_cons]
    have hv : (v == sd.p) = false := beq_eq_false_iff_ne.mpr h.1
    simp only [hv]
    exact ih h.2

theorem lookup_seedL_of_mem {S : List Sp} {sd : Sp} (hs : sd ∈ S) (hnd : (S.map (·.p)).Nodup) :
    (seedL S).lookup sd.p = some (.var sd.p') := by
  induction S with
  | nil => cases hs
  | cons sd₀ S ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [seedL, List.map_cons, List.lookup_cons]
    rcases List.mem_cons.mp hs with rfl | hs'
    · simp
    · have hne : (sd.p == sd₀.p) = false := by
        refine beq_eq_false_iff_ne.mpr fun h => hnd.1 ?_
        rw [← h]
        exact List.mem_map_of_mem hs'
      simp only [hne]
      exact ih hs' hnd.2

theorem lookup_append_of_seed {S : List Sp} {rest : List (Nat × Operand)} {v : Nat} (h : v ∈ S.map (·.p)) :
    (seedL S ++ rest).lookup v = (seedL S).lookup v := by
  induction S with
  | nil => simp at h
  | cons sd S ih =>
    simp only [seedL, List.map_cons, List.cons_append, List.lookup_cons]
    cases hv : (v == sd.p) with
    | true => simp
    | false =>
      simp only []
      have : v ∈ S.map (·.p) := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with rfl | h
        · simp at hv
        · exact h
      exact ih this

/-! ## The entries of `L` -/

/-- The entries of `L` that are not seeds. -/
def LA (S : List Sp) (L : List (Nat × Operand)) : List (Nat × Operand) := L.filter fun p => !S.any (·.p == p.1)

/-- The entries of `L`: the seeds `p ↦ p'` of well formed splits, and the others entries `E v o`. -/
def WfE (E : Nat → Operand → Prop) (g : HFunc) (L : List (Nat × Operand)) (S : List Sp) : Prop :=
  (∀ sd ∈ S, SpS g L sd) ∧
    ∀ v o, L.lookup v = some o → (∃ sd ∈ S, sd.p = v ∧ o = .var sd.p') ∨ (v ∉ S.map (·.p) ∧ E v o)

/-- The entries of `L`: the seeds `p ↦ p'` of well formed splits, and the others as `AggAlias` reads them. -/
def Wf (g : HFunc) (L : List (Nat × Operand)) (S : List Sp) : Prop := WfE (AggAlias.Entry g L) g L S

theorem lookup_filter {q : Nat × Operand → Bool} {v : Nat} :
    ∀ {L : List (Nat × Operand)}, (∀ p ∈ L, p.1 = v → q p = true) → (L.filter q).lookup v = L.lookup v
  | [], _ => rfl
  | (k, b) :: L, h => by
    have ih := lookup_filter (fun p' hp' => h p' (List.mem_cons_of_mem _ hp'))
    rw [List.filter_cons]
    by_cases hv : k = v
    · subst hv
      have hq := h (k, b) (List.mem_cons_self ..) rfl
      simp [hq, List.lookup_cons]
    · have hv' : (v == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hv)
      cases hq : q (k, b) <;> simp [hq, List.lookup_cons, hv', ih]

theorem lookup_LA {S : List Sp} {L : List (Nat × Operand)} {v : Nat} (hv : v ∉ S.map (·.p)) :
    (LA S L).lookup v = L.lookup v := by
  refine lookup_filter fun p _ hp => ?_
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  intro sd hsd
  rw [hp]
  exact fun h => hv (h ▸ List.mem_map_of_mem hsd)

theorem lookup_LA_some {S : List Sp} {L : List (Nat × Operand)} {v : Nat} {o : Operand}
    (h : (LA S L).lookup v = some o) : v ∉ S.map (·.p) ∧ L.lookup v = some o := by
  have hm := Steps.mem_of_lookup h
  unfold LA at hm
  obtain ⟨hmL, hq⟩ := List.mem_filter.mp hm
  have hv : v ∉ S.map (·.p) := by
    intro hv
    obtain ⟨sd, hsd, rfl⟩ := List.mem_map.mp hv
    have hany : S.any (fun x => x.p == sd.p) = true := List.any_eq_true.mpr ⟨sd, hsd, by simp⟩
    simp [hany] at hq
  exact ⟨hv, by rw [← lookup_LA hv]; exact h⟩

/-- The pieces of a check give `Wf`. -/
theorem wf_of_checks {g : HFunc} {L : List (Nat × Operand)} {S : List Sp} (hP : hPre g = true)
    (hS : S.all (splitOk g (Steps.defsOf g.skel) g.dom (makesOf g) L) = true)
    (he : entriesOk g (Steps.defsOf g.skel) S L = true) (hL : ∃ rest, L = seedL S ++ rest) : Wf g L S := by
  refine ⟨fun sd hsd => splitOk_sem hP (List.all_eq_true.mp hS sd hsd), fun v o hl => ?_⟩
  by_cases hv : v ∈ S.map (·.p)
  · obtain ⟨rest, hrest⟩ := hL
    rw [hrest, lookup_append_of_seed hv] at hl
    exact .inl (lookup_seedL hl)
  · refine .inr ⟨hv, ?_⟩
    have hm := Steps.mem_of_lookup hl
    have hmem : (v, o) ∈ L.filter fun p => !S.any (·.p == p.1) := by
      refine List.mem_filter.mpr ⟨hm, ?_⟩
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro sd hsd h
      exact hv (h ▸ List.mem_map_of_mem hsd)
    exact AggAlias.entry_of_entryOk hP (List.all_eq_true.mp he (v, o) hmem)

theorem entry_defLocated {g : HFunc} {L : List (Nat × Operand)} {v : Nat} {o : Operand} (hE : AggAlias.Entry g L v o) :
    AliasGen.DefLocated g v o := by
  obtain ⟨b, k, blk, s, u, j, a, om, ba, ka, blkm, T, ty, args, hb, hs, hx, -, -, -, -, -, -, -, hdo⟩ := hE
  exact ⟨b, k, blk, s, hb, hs, by simp [AggAlias.extractOf_dsts hx], hdo⟩

/-- The entries of `L` are located: the seeds at the make that defines `p'`, the others at their definitions. -/
theorem WfE.located {E : Nat → Operand → Prop} {g : HFunc} {L : List (Nat × Operand)} {S : List Sp} (hP : hPre g = true)
    (hW : WfE E g L S) (hD : ∀ v o, E v o → AliasGen.DefLocated g v o) : Located g L := by
  intro v o hl
  rcases hW.2 v o hl with ⟨sd, hsd, rfl, rfl⟩ | ⟨-, hE⟩
  · obtain ⟨blkB, φp, kb, ty, T, hbB, hφ, hqs, hmk, -⟩ := hW.1 sd hsd
    obtain ⟨b', hb', hφmem, hφd⟩ := phiIn_spec hφ
    rw [hbB] at hb'
    cases hb'
    have hPA : PhiAt g.skel sd.blk sd.p := hφd ▸ AliasGen.phiAt_of_hblock hbB hφmem
    refine .inl ⟨sd.blk, kb, blkB, _, hbB, hmk, .inr ⟨sd.p', rfl, by simp⟩,
      .inr ((domAt_phi (uniqueDefs_of hP) hPA).mpr .refl), fun x hx => .inl ?_⟩
    cases hx
    simp
  · obtain ⟨b, k, blk, s, hb, hs, hv, hdo⟩ := hD v o hE
    exact .inl ⟨b, k, blk, s, hb, hs, .inl hv, .inl hv, fun x hx' => .inr (hdo x hx')⟩

/-- The non-seed entries are located at their definitions. -/
theorem WfE.locatedDef_LA {E : Nat → Operand → Prop} {g : HFunc} {L : List (Nat × Operand)} {S : List Sp}
    (hW : WfE E g L S) (hD : ∀ v o, E v o → AliasGen.DefLocated g v o) : AliasGen.LocatedDef g (LA S L) := by
  intro v o hl
  obtain ⟨hvn, hlL⟩ := lookup_LA_some hl
  rcases hW.2 v o hlL with ⟨sd, hsd, rfl, -⟩ | ⟨-, hE⟩
  · exact absurd (List.mem_map_of_mem hsd) hvn
  · exact hD v o hE

/-- The alias is in scope at each read of a value: the seeds by the check, the others as `LocatedDef` gives. -/
theorem WfE.covered {E : Nat → Operand → Prop} {g : HFunc} {L : List (Nat × Operand)} {S : List Sp} (hP : hPre g = true)
    (hW : WfE E g L S) (hD : ∀ v o, E v o → AliasGen.DefLocated g v o) (hC : coveredOk g (Steps.defsOf g.skel) S = true) :
    AliasGen.Covered g L := by
  intro v x hl b blk hb hr
  rcases hW.2 v (.var x) hl with ⟨sd, hsd, rfl, hx⟩ | ⟨hvn, hE⟩
  · cases hx
    have hbm : blk ∈ g.blocks := List.mem_of_find?_eq_some hb
    have hid : blk.id = b := by simpa using List.find?_some hb
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hC sd hsd) blk hbm
    simp only [Bool.and_eq_true] at h1
    obtain ⟨⟨hA, hB⟩, hCc⟩ := h1
    refine ⟨fun k s hs ho => ?_, fun ho => ?_, fun φ hφ q hq hqv pblk hpb hpr => ?_⟩
    · have h2 := List.all_eq_true.mp hA (s, k) (List.mem_zipIdx_iff_getElem?.mpr hs)
      have hc : (s.inst.ops.flatMap Operand.ids).contains sd.p = true :=
        List.elem_eq_true_of_mem (List.mem_flatMap.mpr ⟨.var sd.p, ho, by simp [Operand.ids]⟩)
      simp only [hc, Bool.not_true, Bool.false_or] at h2
      rw [← hid]
      exact AggAlias.useOk_dom hP h2 _ rfl
    · have hc : (blk.term.ops.flatMap Operand.ids).contains sd.p = true :=
        List.elem_eq_true_of_mem (List.mem_flatMap.mpr ⟨.var sd.p, ho, by simp [Operand.ids]⟩)
      simp only [hc, Bool.not_true, Bool.false_or] at hB
      rw [← hid]
      exact AggAlias.useOk_dom hP hB _ rfl
    · have h2 := List.all_eq_true.mp (List.all_eq_true.mp hCc φ hφ) q hq
      have hc : q.1.ids.contains sd.p = true := by
        rw [hqv]
        simp [Operand.ids]
      simp only [hc, Bool.not_true, Bool.false_or, hpb] at h2
      have hpid : pblk.id = q.2 := by simpa using List.find?_some hpb
      rw [← hpid]
      exact AggAlias.useOk_dom hP h2 _ rfl
  · have hLA := AliasGen.covered_of (L := LA S L) hP fun v' x' hl' b' k' blk' hb' hr' hv =>
      (hW.locatedDef_LA hD).target hP hl' hb' hr' hv x' rfl
    have := hLA v x (by rw [lookup_LA hvn]; exact hl) b blk hb hr
    exact this

theorem phiAt_of_phiIn {g : HFunc} {blk q : Nat} {φ : Phi} (h : phiIn g blk q = some φ) : PhiAt g.skel blk q := by
  obtain ⟨b, hb, hmem, hd⟩ := phiIn_spec h
  exact hd ▸ AliasGen.phiAt_of_hblock hb hmem

theorem phiVals_none {env : HEnv} {φ : Phi} : ∀ {phis : List Phi}, φ ∈ phis → phiVals env none phis = none
  | [], h => by cases h
  | ψ :: phis, h => by
    simp only [phiVals, List.mapM_cons]
    rcases List.mem_cons.mp h with rfl | h'
    · simp [phiVal]
    · have := phiVals_none (env := env) h'
      simp only [phiVals] at this
      simp [this]

theorem enter_none_mem {structs : List (String × List Ty)} {env env₁ : HEnv} {blk : HBlock} {φ : Phi} (hφ : φ ∈ blk.phis)
    (he : H.enter structs env none blk = some env₁) : False := by
  rw [enter_phiVals, phiVals_none hφ] at he
  simp at he

/-- A phi of a block is no result of a statement. -/
theorem phi_not_dst {g : HFunc} (hP : hPre g = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : g.block? b = some blk)
    (hs : blk.body[k]? = some s) {B x : Nat} (hPA : PhiAt g.skel B x) : x ∉ s.dsts.map (·.1) :=
  fun hx => hPA.not_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hb hs hx)

/-! ## The client -/

theorem mapM_of_map_some {α β : Type} {F : α → Option β} :
    ∀ {l : List α} {vs : List β}, l.map F = vs.map some → l.mapM F = some vs
  | [], [], _ => rfl
  | a :: l, [], h => by simp at h
  | [], v :: vs, h => by simp at h
  | a :: l, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.mapM_cons, h.1, mapM_of_map_some h.2]
    rfl

theorem mapM_evalAggArg_vars {c : H.Ctx} {e : HEnv} :
    ∀ (qs : List Nat), (qs.map fun q => AggArg.op (.var q)).mapM (H.evalAggArg c e) = qs.mapM (fun q => e[q]?)
  | [] => rfl
  | q :: qs => by
    simp only [List.map_cons, List.mapM_cons, H.evalAggArg, H.evalOp]
    rw [mapM_evalAggArg_vars qs]

/-- The split fact is kept by a statement (or a call) that binds no phi. -/
theorem splitPt_succ {g : HFunc} {L : List (Nat × Operand)} {S : List Sp} (hP : hPre g = true)
    (hW : ∀ sd ∈ S, SpS g L sd) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : g.block? b = some blk)
    (hs : blk.body[k]? = some s) {structs : List (String × List Ty)} {e e₁ : HEnv} {vals : List H.Val}
    (hbv : H.bindVals structs e s.dsts vals = some e₁) (h : SplitPt g S b k e) : SplitPt g S b (k + 1) e₁ := by
  intro sd hsd hdom
  obtain ⟨blkB, φp, kb, ty, T, hbB, hφ, hqs, hmk, hedges⟩ := hW sd hsd
  have hPA := phiAt_of_phiIn hφ
  have hdom0 : DomAt g.skel g.dom b k sd.p := (domAt_phi (uniqueDefs_of hP) hPA).mpr
    ((domAt_phi (uniqueDefs_of hP) hPA).mp hdom)
  obtain ⟨fs, hfs1, hfs2⟩ := h sd hsd hdom0
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  refine ⟨fs, by rw [hframe _ (phi_not_dst hP hb hs hPA)]; exact hfs1, ?_⟩
  rw [← hfs2]
  apply List.map_congr_left
  intro q hq
  obtain ⟨hsome, -⟩ := hqs q hq
  obtain ⟨φq, hφq⟩ := Option.isSome_iff_exists.mp hsome
  exact hframe _ (phi_not_dst hP hb hs (phiAt_of_phiIn hφq))

/-- The make `p'` gives the aggregate of the field phis' values. -/
theorem make_vals {c : H.Ctx} {I : ExecutionEnv} {sd : Sp} {ty T : Ty} {e : HEnv} {st st' : H.State} {vals : List H.Val}
    {fs : List H.Val} (hf : sd.qs.map (fun q => e[q]?) = fs.map some)
    (hst : HStep c I e st (⟨[(sd.p', ty)], .aggMake T (sd.qs.map fun q => AggArg.op (.var q))⟩ : HStmt) (.ok vals st')) :
    vals = [.agg fs] := by
  cases hst with
  | ok hi =>
    obtain ⟨vs, hvs, rfl⟩ := AggAlias.stepInst_aggMake_ok hi
    rw [mapM_evalAggArg_vars, mapM_of_map_some hf] at hvs
    cases hvs
    rfl
  | alloca hs' => cases hs'
  | objAlloc hs' => cases hs'
  | malloc hs' => cases hs'

section client

variable {g : HFunc} {L : List (Nat × Operand)} {S : List Sp}

theorem SpS.phiAt {sd : Sp} (hS : SpS g L sd) : PhiAt g.skel sd.blk sd.p := by
  obtain ⟨-, φp, -, -, -, -, hφ, -⟩ := hS
  exact phiAt_of_phiIn hφ

/-- The make `p'` completes the seed `p ↦ p'`: `p'` is bound to the aggregate `p` holds. -/
theorem hid_seed {E : Nat → Operand → Prop} {c : H.Ctx} {I : ExecutionEnv} (hP : hPre g = true) (hW : WfE E g L S) {sd : Sp}
    (hsd : sd ∈ S)
    {b k : Nat} {blk : HBlock} {s : HStmt} (hb : g.block? b = some blk) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st₁ : H.State} {vals : List H.Val} (hsp : SplitPt g S b k e)
    (hst : HStep c I e st s (.ok vals st₁)) (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    (hp' : sd.p' ∈ s.dsts.map (·.1)) : ∃ val, e₁[sd.p]? = some val ∧ H.evalOp e₁ (.var sd.p') = some val := by
  obtain ⟨blkB, φp, kb, ty, T, hbB, hφ, hqs, hmk, -⟩ := hW.1 sd hsd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmt hP hbB hmk (by simp) hb hs hp'
  have hPA := phiAt_of_phiIn hφ
  have hdom : DomAt g.skel g.dom sd.blk k sd.p := (domAt_phi (uniqueDefs_of hP) hPA).mpr .refl
  obtain ⟨fs, hfs1, hfs2⟩ := hsp sd hsd hdom
  have hvals := make_vals hfs2 hst
  subst hvals
  refine AliasGen.completes_tgt hP hb hs hbv hp' (phi_not_dst hP hb hs hPA) fun j hj => ?_
  obtain rfl : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => simp at hj
  exact ⟨.agg fs, rfl, hfs1⟩

/-- What a statement that gives values completes: the seed its make defines, and the entries `E` it defines, from what it gives
    them (`hid`). -/
theorem completes_mixE {E : Nat → Operand → Prop} {c : H.Ctx} {I : ExecutionEnv} (hP : hPre g = true) (hW : WfE E g L S)
    (hD : ∀ v o, E v o → AliasGen.DefLocated g v o) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st₁ : H.State} {vals : List H.Val} (hsp : SplitPt g S b k e) (hst : HStep c I e st s (.ok vals st₁))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    (hid : ∀ v o, L.lookup v = some o → E v o → ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v →
      ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w) : AliasGen.Completes g L b k s e₁ := by
  have hcomp : AliasGen.Completes g (LA S L) b k s e₁ :=
    AliasGen.completes_of_idx hP (hW.locatedDef_LA hD).mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨hvn, hlL⟩ := lookup_LA_some hl
      rcases hW.2 v o hlL with ⟨sd, hsd, rfl, -⟩ | ⟨-, hE⟩
      · exact absurd (List.mem_map_of_mem hsd) hvn
      · exact hid v o hlL hE j hj
  intro v o hl hdv hv hx
  rcases hW.2 v o hl with ⟨sd, hsd, rfl, rfl⟩ | ⟨hvn, -⟩
  · have hp' : sd.p' ∈ s.dsts.map (·.1) := by
      rcases hdv with h | ⟨x, hx', hxs⟩
      · exact absurd h (phi_not_dst hP hb hs (hW.1 sd hsd).phiAt)
      · cases hx'
        exact hxs
    exact hid_seed hP hW hsd hb hs hsp hst hbv hp'
  · exact hcomp v o (by rw [lookup_LA hvn]; exact hl) hdv hv hx

/-- What a statement that gives values completes: the seed its make defines, the extracts it defines. -/
theorem completes_mix {c : H.Ctx} {I : ExecutionEnv} (hP : hPre g = true) (hW : Wf g L S) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st₁ : H.State} {vals : List H.Val} (hα : AliasPoint g L b k e)
    (hd : DefPoint (AggAlias.makeSpec c) g b k e st) (hsp : SplitPt g S b k e) (hst : HStep c I e st s (.ok vals st₁))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) : AliasGen.Completes g L b k s e₁ := by
  have hEx : ∀ v o, L.lookup v = some o → v ∈ s.dsts.map (·.1) → AggAlias.Entry g L v o := by
    intro v o hl hv
    rcases hW.2 v o hl with ⟨sd, hsd, rfl, rfl⟩ | ⟨-, hE⟩
    · exact absurd hv (phi_not_dst hP hb hs (hW.1 sd hsd).phiAt)
    · exact hE
  exact completes_mixE hP hW (fun _ _ => entry_defLocated) hb hr hs hsp hst hbv fun v o hl _ j hj =>
    AggAlias.hid_extract hP hEx hb hr hs hα hd hst v o hl j hj

/-- The same for a call: it defines no seed's make, and no entry `E` (`hnd`). -/
theorem completes_callE {E : Nat → Operand → Prop} {c : H.Ctx} (hP : hPre g = true) (hW : WfE E g L S)
    (hD : ∀ v o, E v o → AliasGen.DefLocated g v o) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e₁ e : HEnv} {vals : List H.Val} {f : String} {as : List Operand} (hsi : s.inst = .base (.call f as))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    (hnd : ∀ v o, L.lookup v = some o → E v o → v ∉ s.dsts.map (·.1)) : AliasGen.Completes g L b k s e₁ := by
  have hcomp : AliasGen.Completes g (LA S L) b k s e₁ :=
    AliasGen.completes_of_idx hP (hW.locatedDef_LA hD).mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨hvn, hlL⟩ := lookup_LA_some hl
      rcases hW.2 v o hlL with ⟨sd, hsd, rfl, -⟩ | ⟨-, hE⟩
      · exact absurd (List.mem_map_of_mem hsd) hvn
      · exact (hnd v o hlL hE (AliasGen.mem_of_idx hj)).elim
  intro v o hl hdv hv hx
  rcases hW.2 v o hl with ⟨sd, hsd, rfl, rfl⟩ | ⟨hvn, -⟩
  · obtain ⟨blkB, φp, kb, ty, T, hbB, hφ, hqs, hmk, -⟩ := hW.1 sd hsd
    have hp' : sd.p' ∈ s.dsts.map (·.1) := by
      rcases hdv with h | ⟨x, hx', hxs⟩
      · exact absurd h (phi_not_dst hP hb hs (hW.1 sd hsd).phiAt)
      · cases hx'
        exact hxs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmt hP hbB hmk (by simp) hb hs hp'
    cases hsi
  · exact hcomp v o (by rw [lookup_LA hvn]; exact hl) hdv hv hx

/-- The same for a call: it defines no seed's make and no extract. -/
theorem completes_call {c : H.Ctx} (hP : hPre g = true) (hW : Wf g L S) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e₁ e : HEnv} {vals : List H.Val} {f : String} {as : List Operand} (hsi : s.inst = .base (.call f as))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) : AliasGen.Completes g L b k s e₁ := by
  have hEx : ∀ v o, L.lookup v = some o → v ∈ s.dsts.map (·.1) → AggAlias.Entry g L v o := by
    intro v o hl hv
    rcases hW.2 v o hl with ⟨sd, hsd, rfl, rfl⟩ | ⟨-, hE⟩
    · exact absurd hv (phi_not_dst hP hb hs (hW.1 sd hsd).phiAt)
    · exact hE
  exact completes_callE hP hW (fun _ _ => entry_defLocated) hb hr hs hsi hbv fun v o hl _ hv =>
    AggAlias.hid_call hP hEx hb hs hsi hl hv

end client

/-- On entering a block from `prev`: the split fact of each split whose phi is defined in an ancestor of `prev`. -/
def SplitBlk (g : HFunc) (S : List Sp) (e : HEnv) (prev : Option Nat) : Prop :=
  ∀ p0, prev = some p0 → ∀ sd ∈ S, g.dom.Anc sd.blk p0 → SplitFact sd e

/-- On entering `b` from `prev`: the edge fact of each split whose phi is in `b`. -/
def EdgeBlk (g : HFunc) (S : List Sp) (e : HEnv) (prev : Option Nat) (b : Nat) : Prop :=
  ∀ p0, prev = some p0 → ∀ sd ∈ S, sd.blk = b → EdgeFact g sd p0 e

/-- Entering a block gives the split fact of each split whose phi is in scope there. -/
theorem splitPt_zero {E : Nat → Operand → Prop} {g : HFunc} {L : List (Nat × Operand)} {S : List Sp} (hP : hPre g = true)
    (hW : WfE E g L S)
    {structs : List (String × List Ty)} {env env₁ : HEnv} {prev : Option Nat} {b : Nat} {blk : HBlock}
    (hb : g.block? b = some blk) (hi : BlockInv g structs env prev b) (hsb : SplitBlk g S env prev)
    (heb : EdgeBlk g S env prev b) (he : H.enter structs env prev blk = some env₁) : SplitPt g S b 0 env₁ := by
  intro sd hsd hdom
  have hS := hW.1 sd hsd
  have hPA := hS.phiAt
  have hanc : g.dom.Anc sd.blk b := (domAt_phi (uniqueDefs_of hP) hPA).mp hdom
  by_cases hbl : sd.blk = b
  · subst hbl
    cases prev with
    | none =>
      obtain ⟨blkB, φp, kb, ty, T, hbB, hφ, -⟩ := hS
      obtain ⟨b', hb', hmem, -⟩ := phiIn_spec hφ
      rw [hb] at hb'
      cases hb'
      exact (enter_none_mem hmem he).elim
    | some p0 => exact splitFact_enter hP hS hb he (heb p0 rfl sd hsd rfl)
  · obtain ⟨-, -, hprev⟩ := hi
    have hnp : ∀ x, PhiAt g.skel sd.blk x → x ∉ blk.phis.map (·.dst) := fun x hx hmem => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hmem
      exact hbl (hx.unique (uniqueDefs_of hP) (AliasGen.phiAt_of_hblock hb hφ))
    have hfact : SplitFact sd env := by
      cases prev with
      | none =>
        simp only at hprev
        rcases hanc.inv with h | ⟨i, hi', _⟩
        · exact absurd h hbl
        · rw [hprev] at hi'
          cases hi'
      | some p =>
        obtain ⟨hpr, hedge, -⟩ := hprev
        have hanc' := (Steps.DomTree.anc_of_edge (hPre_valid hP) hpr hedge hanc).resolve_left hbl
        exact hsb p rfl sd hsd hanc'
    obtain ⟨fs, h1, h2⟩ := hfact
    refine ⟨fs, by rw [enter_get he _ (hnp _ hPA)]; exact h1, ?_⟩
    rw [← h2]
    apply List.map_congr_left
    intro q hq
    obtain ⟨-, -, -, -, -, -, -, hqs, -⟩ := hS
    obtain ⟨hsome, -⟩ := hqs q hq
    obtain ⟨φq, hφq⟩ := Option.isSome_iff_exists.mp hsome
    exact enter_get he _ (hnp _ (phiAt_of_phiIn hφq))

section client2

variable {g : HFunc} {L : List (Nat × Operand)} {S : List Sp}

/-- The facts along a run: the definitions of the makes and the split facts. -/
def client {c : H.Ctx} {I : ExecutionEnv} (hP : hPre g = true) (hW : Wf g L S) : AliasGen.Client g L c I where
  P b k e := (∀ st, DefPoint (AggAlias.makeSpec c) g b k e st) ∧ SplitPt g S b k e
  stepOk hb hr hs _ hd hst hbv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (AggAlias.makeSpec c).run hsupp trivial hst; ⟨w, hw, hv⟩,
      splitPt_succ hP hW.1 hb hs hbv hd.2⟩
  stepCall hb hr hs _ hd hsi hbv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv (fun hsupp => by
      obtain ⟨_, _, _, _, rfl⟩ := AggAlias.makeSupp_inv hsupp
      cases hsi),
      splitPt_succ hP hW.1 hb hs hbv hd.2⟩
  hidStep hb hr hs hα hd hst hbv := completes_mix hP hW hb hr hs hα (hd.1 _) hd.2 hst hbv
  hidCall hb hr hs _ _ hsi hbv := completes_call hP hW hb hr hs hsi hbv
  Pb e prev b := (∀ st, DefBlk (AggAlias.makeSpec c) g e st prev) ∧ SplitBlk g S e prev ∧ EdgeBlk g S e prev b
  zero hb hi _ hpb he :=
    ⟨fun _ => DefFacts.defPoint_zero hP hb hi (hpb.1 _) he, splitPt_zero hP hW hb hi hpb.2.1 hpb.2.2 he⟩
  edge {_ _ _ st _} hb _ hα hd _ :=
    ⟨fun _ => DefFacts.defPoint_edge hb (hd.1 _),
      fun p0 hp0 sd hsd hanc => by
        cases hp0
        exact hd.2 sd hsd ((domAt_phi (uniqueDefs_of hP) (hW.1 sd hsd).phiAt).mpr hanc),
      fun p0 hp0 sd hsd _ => by
        cases hp0
        exact edgeFact_of hP (hW.1 sd hsd) hb hα (hd.1 st)⟩
  init _ _ := ⟨(fun _ _ hp => by cases hp), (fun _ hp => by cases hp), (fun _ hp => by cases hp)⟩

/-- The seeds and the extracts' aliases substituted: the same behaviour, for any calls. -/
theorem aliasSim {c : H.Ctx} {I : ExecutionEnv} (hP : hPre g = true) (hW : Wf g L S)
    (hC : coveredOk g (Steps.defsOf g.skel) S = true) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L g) g :=
  AliasGen.aliasSim_gen hP (WfE.located hP hW fun _ _ => entry_defLocated) (WfE.covered hP hW (fun _ _ => entry_defLocated) hC)
    (client hP hW)

end client2

/-! ## The check is sound -/

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f₂ : HFunc}
    (h : checkFunc structs globals f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ := by
  unfold checkFunc at h
  dsimp only [DomScope.of] at h
  split at h; · cases h
  rename_i hS0
  have hnd : ((planOf f₁ f₂).seeds.map (·.p)).Nodup := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, Decidable.not_not] at hS0
    exact hS0.2
  split at h; · cases h
  rename_i hadd0
  have hadd : AddFresh.addOkB f₁ (addNewWith (planOf f₁ f₂) f₁ f₂) = true := by simpa using hadd0
  split at h; · cases h
  rename_i hP0
  have hP : hPre (addNewWith (planOf f₁ f₂) f₁ f₂) = true := by
    have h1 : hPreWith (addNewWith (planOf f₁ f₂) f₁ f₂).skel
        (Steps.domTree (addNewWith (planOf f₁ f₂) f₁ f₂).skel) = true := by simpa using hP0
    exact h1
  simp only [Bool.and_eq_true, ImmFold.mapFuncM_eq] at h
  obtain ⟨⟨⟨hSm, hCm⟩, hEm⟩, hA⟩ := h
  have hS : (planOf f₁ f₂).seeds.all
      (splitOk (addNewWith (planOf f₁ f₂) f₁ f₂) (Steps.defsOf (addNewWith (planOf f₁ f₂) f₁ f₂).skel)
        (addNewWith (planOf f₁ f₂) f₁ f₂).dom (makesOf (addNewWith (planOf f₁ f₂) f₁ f₂))
        (aliases (addNewWith (planOf f₁ f₂) f₁ f₂) f₂ (planOf f₁ f₂).seeds)) = true := by
    refine List.all_eq_true.mpr fun sd hsd => ?_
    have h1 := List.all_eq_true.mp hSm sd hsd
    rwa [splitOkM_eq] at h1
  have hC := coveredOk_of_M hnd hCm
  have hE := entriesOk_of_M hEm
  have hW := wf_of_checks hP hS hE (aliases_seeds _ _ _)
  exact FuncSim.trans_eqWith (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (AdceH.checkFunc_sound hA c I hc hg)
    (FuncSim.trans_eqWith (E₃ := Rel.subEnv (HLang c I)) (aliasSim hP hW hC)
      (AddFresh.addFresh_sim (AddFresh.addOkB_sound hadd)))

end Fe.Sonatina.Stage3.Place.AggSplit
