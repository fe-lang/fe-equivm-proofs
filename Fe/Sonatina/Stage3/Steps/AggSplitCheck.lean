import Fe.Sonatina.Cfg.AddFreshCheck
import Fe.Sonatina.Stage3.Steps.AggAliasCheck

/-!
# Lightweight `AggSplit` checker definitions

Pure executable definitions and map-equivalence lemmas for `AggSplit` (zero dependency on `H.Sem`,
`EVMLean`, or `Mathlib`).
-/

namespace Fe.Sonatina.Stage3.Place.AggSplit

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AggAlias (srcOf makesOf extractOf lost resolve)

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
  let I₁ := f₁.idSet
  let I₂ := f₂.idSet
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
  let I₁ := f₁.idSet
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
    AdceH.checkFuncNoPre structs globals (ImmFold.mapFuncM L g) f₂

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

end Fe.Sonatina.Stage3.Place.AggSplit
