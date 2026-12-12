import Fe.Sonatina.Cfg.MergeCheck
import Fe.Sonatina.Stage3.Steps.OptFacts
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# Lightweight `Inline` checker definitions

Pure executable definitions for `Inline.full`, `Inline.simple`, `Inline.rebuild`, `Inline.site`,
`Inline.replay`, and `Inline.replayOk`, with no dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open OptFacts (IdRun InlineSite InlineShape)

/-! ## Id maps -/

/-- The id the runs map `x` to: by the first run that holds it. -/
def runMap (rs : List IdRun) (x : Nat) : Option Nat :=
  rs.findSome? fun r => if r.src ≤ x && x < r.src + r.len then some (r.dst + (x - r.src)) else none

/-- `x` is a target of one of the runs. -/
def inDst (rs : List IdRun) (x : Nat) : Bool := rs.any fun r => r.dst ≤ x && x < r.dst + r.len

/-- The runs' targets are at least `lo`, and each run's come after the previous run's: distinct, each at least `lo`. -/
def runsFresh : Nat → List IdRun → Bool
  | _, [] => true
  | lo, r :: rs => lo ≤ r.dst && runsFresh (r.dst + r.len) rs

/-- The runs' source intervals `[r.src, r.src + r.len)` are pairwise disjoint. -/
def runsSrcDisjoint : List IdRun → Bool
  | [] => true
  | r :: rs =>
    rs.all (fun r' => r.len == 0 || r'.len == 0 || decide (r.src + r.len ≤ r'.src ∨ r'.src + r'.len ≤ r.src)) &&
      runsSrcDisjoint rs

/-- The ids the runs map, each with its target, in order. -/
def runPairs (rs : List IdRun) : List (Nat × Nat) :=
  rs.flatMap fun r => (List.range r.len).map fun i => (r.src + i, r.dst + i)

/-- The smallest value id above every one the function mentions. -/
def nextVal (f : HFunc) : Nat := f.ids.foldl (fun m x => max m (x + 1)) 0

/-- Fused `max (m) (x + 1)` over an operand's variable ids without allocating `Operand.ids`. -/
def maxOpId (m : Nat) : Operand → Nat
  | .var x => max m (x + 1)
  | .imm _ _ => m

/-- Fused `nextVal` avoiding intermediate `HFunc.ids` list allocations. -/
def nextValFast (f : HFunc) : Nat :=
  let m := f.params.foldl (fun m p => max m (p.1 + 1)) 0
  f.blocks.foldl (fun m b =>
    let m := b.phis.foldl (fun m φ =>
      φ.incoming.foldl (fun m q => maxOpId m q.1) (max m (φ.dst + 1))) m
    let m := b.body.foldl (fun m s =>
      let m := s.dsts.foldl (fun m d => max m (d.1 + 1)) m
      s.inst.ops.foldl maxOpId m) m
    b.term.ops.foldl maxOpId m) m

/-- Every block id the function mentions: its blocks', its terminators' targets, its phis' incoming blocks. -/
def blockLabels (f : HFunc) : List Nat :=
  f.blocks.flatMap fun b => b.id :: b.term.succs ++ b.phis.flatMap fun φ => φ.incoming.map (·.2)

/-- The smallest block id above every one the function mentions. -/
def nextBlock (f : HFunc) : Nat := (blockLabels f).foldl (fun m x => max m (x + 1)) 0

/-- Fused `nextBlock` avoiding intermediate `blockLabels` list allocations. -/
def nextBlockFast (f : HFunc) : Nat :=
  f.blocks.foldl (fun m b =>
    let m := max m (b.id + 1)
    let m := b.term.succs.foldl (fun m t => max m (t + 1)) m
    b.phis.foldl (fun m φ => φ.incoming.foldl (fun m q => max m (q.2 + 1)) m) m) 0

/-! ## The copy of the callee -/

/-- What an operand of the callee stands for in its copy: parameter `i` for argument `i`, a copied value for its copy. -/
def sigma (ps : List (Nat × Ty)) (args : List Operand) (vals : List IdRun) : Operand → Operand
  | .var x => match (ps.zip args).find? (·.1.1 == x) with
    | some (_, a) => a
    | none => .var ((runMap vals x).getD x)
  | o => o

/-- An operand of the callee the copy can read: an immediate, a parameter, or a copied value. -/
def known (ps : List (Nat × Ty)) (vals : List IdRun) : Operand → Bool
  | .var x => ps.any (·.1 == x) || (runMap vals x).isSome
  | _ => true

/-- A value the copy defines: copied, and not a parameter. -/
def defOk (ps : List (Nat × Ty)) (vals : List IdRun) (d : Nat) : Bool :=
  (runMap vals d).isSome && !ps.any (·.1 == d)

/-- A block of the callee the copy can copy: every value it defines and reads, and every block it names, is mapped; a
    `return` only with a continuation, from a block the witness lists as returning. -/
def copyOk (ps : List (Nat × Ty)) (vals blks : List IdRun) (cont : Option Nat) (returns : List Nat) (B : HBlock) :
    Bool :=
  B.phis.all (fun φ => defOk ps vals φ.dst && φ.incoming.all fun q => known ps vals q.1 && (runMap blks q.2).isSome) &&
  B.body.all (fun s => s.dsts.all (defOk ps vals ·.1) && s.inst.ops.all (known ps vals)) &&
  B.term.ops.all (known ps vals) && B.term.succs.all (fun p => (runMap blks p).isSome) &&
  match B.term with
  | .base (.ret _) => cont.isSome && returns.contains B.id
  | _ => true

/-- The copy of a phi. -/
def copyPhi (σ : Operand → Operand) (ν β : Nat → Nat) (φ : Phi) : Phi :=
  ⟨ν φ.dst, φ.ty, φ.incoming.map fun q => (σ q.1, β q.2)⟩

/-- The copy of a statement. -/
def copyStmt (σ : Operand → Operand) (ν : Nat → Nat) (s : HStmt) : HStmt :=
  ⟨s.dsts.map fun d => (ν d.1, d.2), s.inst.mapOps σ⟩

/-- The copy of a terminator: a `return` jumps to the continuation `c`. -/
def copyTerm (σ : Operand → Operand) (β : Nat → Nat) (c : Nat) : HTerm → HTerm
  | .base (.ret _) => .base (.jump c)
  | t => (t.mapOps σ).relabel β

/-- The copy of block `B` of the callee, with the id `id`. -/
def copyBlock (σ : Operand → Operand) (ν β : Nat → Nat) (c id : Nat) (B : HBlock) : HBlock :=
  ⟨id, B.phis.map (copyPhi σ ν β), B.body.map (copyStmt σ ν), copyTerm σ β c B.term⟩

/-! ## Lists in `Except` -/

/-- `List.mapM` in `Except String`, by structural recursion (`mapE_ok`). -/
def mapE {α β : Type} : List α → (α → Except String β) → Except String (List β)
  | [], _ => pure []
  | a :: as, f => do
    let b ← f a
    let bs ← mapE as f
    pure (b :: bs)

/-! ## The caller around the call -/

/-- The call of a site: its block, the statements before and after it, its results and arguments. -/
structure Call where
  blk : HBlock
  pre : List HStmt
  rs : List (Nat × Ty)
  args : List Operand
  post : List HStmt

/-- The call the site names: statement `index - phis` of block `block`, a call of `callee` (S1). -/
def callAt (f : HFunc) (s : InlineSite) : Except String Call := do
  let some b := f.block? s.block | throw s!"no block{s.block}"
  unless b.phis.length ≤ s.index do throw s!"line {s.index} of block{s.block} is a phi"
  let k := s.index - b.phis.length
  let some c := b.body[k]? | throw s!"no line {s.index} in block{s.block}"
  match c.inst with
  | .base (.call n args) =>
    unless nameEq n s.callee do throw s!"line {s.index} of block{s.block} calls {n}, not {s.callee}"
    return ⟨b, b.body.take k, c.dsts, args, b.body.drop (k + 1)⟩
  | _ => throw s!"line {s.index} of block{s.block} is not a call"

/-- An argument fits its parameter's type (S4): a variable is declared at it (the caller is in SSA form, so declared at it
    alone), an immediate's value fits it. -/
def argOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (a : Operand) (ty : Ty) : Bool :=
  match a with
  | .var x => decls.lookup x == some ty
  | .imm bits v => (H.Val.int bits v).fitsIn structs ty

/-- Direct lookup of variable `x`'s declared type in `f` without allocating `f.decls`. -/
def findDecl (f : HFunc) (x : Nat) : Option Ty :=
  match f.params.lookup x with
  | some t => some t
  | none =>
    f.blocks.findSome? fun b =>
      match b.phis.findSome? fun φ => if φ.dst == x then some φ.ty else none with
      | some t => some t
      | none => b.body.findSome? fun s => s.dsts.lookup x

/-- Allocation-free `argOk` looking up `x` directly in `f` via `findDecl`. -/
def argOkF (structs : List (String × List Ty)) (f : HFunc) (a : Operand) (ty : Ty) : Bool :=
  match a with
  | .var x => findDecl f x == some ty
  | .imm bits v => (H.Val.int bits v).fitsIn structs ty

/-- What each result of the call stands for, in the operands of the caller. -/
def subst (rs : List (Nat × Ty)) (res : List Operand) : Operand → Operand
  | .var x => match (rs.zip res).find? (·.1.1 == x) with
    | some (_, o) => o
    | none => .var x
  | o => o

/-- The phi with the incoming block `b` renamed `c`. -/
def retarget (b c : Nat) (φ : Phi) : Phi :=
  { φ with incoming := φ.incoming.map fun q => (q.1, if q.2 == b then c else q.2) }

/-- A phi the rebuild rule would simplify: its operands other than itself are one operand, and it has one. -/
def trivialPhi (φ : Phi) : Bool :=
  match (φ.incoming.map (·.1)).filter (· != .var φ.dst) with
  | [] => false
  | o :: os => os.all (· == o)

/-- A block of the caller other than the call's, after the site: the phis of a successor of the call's block take from
    `c` what they took from `b`, and the results of the call are replaced. -/
def fixBlock (sub : Operand → Operand) (b c : Nat) (succs : List Nat) (B : HBlock) : HBlock :=
  ⟨B.id, (if succs.contains B.id then B.phis.map (retarget b c) else B.phis).map (mapPhi sub),
    B.body.map (HStmt.mapOps sub), B.term.mapOps sub⟩

/-- Fast `fixBlock` that skips whole-block `mapOps` traversal when `rs` is empty (`subst [] res = id`). -/
def fixBlockF (rs : List (Nat × Ty)) (res : List Operand) (b c : Nat) (succs : List Nat) (B : HBlock) : HBlock :=
  if rs.isEmpty then
    if succs.contains B.id then { B with phis := B.phis.map (retarget b c) } else B
  else fixBlock (subst rs res) b c succs B

/-! ## A callee that never returns: the region the continuation reaches -/

/-- The blocks reachable from the ids `todo` by the terminators' targets, `seen` the ones found (fuel: the number of
    blocks). -/
def reachFrom (bs : List HBlock) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, x :: todo, seen =>
    let next := ((bs.find? (·.id == x)).map (·.term.succs)).getD [] |>.filter (!seen.contains ·)
    reachFrom bs n (next ++ todo) (seen ++ next)

/-- The blocks `C` reaches that the entry does not, `C` first: what the rebuild rule deletes. -/
def region (bs : List HBlock) (reach : List Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, got => got
  | _ + 1, [], got => got
  | n + 1, x :: todo, got =>
    let next := ((bs.find? (·.id == x)).map (·.term.succs)).getD [] |>.filter
      fun y => !reach.contains y && !got.contains y
    region bs reach n (next ++ todo) (got ++ next)

/-- The blocks with the ones in `D` deleted, and the phi operands each deleted block gave to a block it jumps to. -/
def deleteBlocks (bs : List HBlock) (D : List Nat) : List HBlock :=
  let gone (B : HBlock) (q : Operand × Nat) : Bool :=
    D.contains q.2 && (((bs.find? (·.id == q.2)).map (·.term.succs)).getD []).contains B.id
  (bs.filter fun B => !D.contains B.id).map fun B =>
    { B with phis := B.phis.map fun φ => { φ with incoming := φ.incoming.filter fun q => !gone B q } }

/-- The blocks step 5 deletes: the continuation `c`, and if it jumps anywhere, what it reaches that the entry does not. -/
def regionOf (bs : List HBlock) (c entry : Nat) : List Nat :=
  if (((bs.find? (·.id == c)).map (·.term.succs)).getD []).isEmpty then [c]
  else region bs (reachFrom bs bs.length [entry] [entry]) bs.length [c] [c]

/-- Step 5 of the rule, for a callee that never returns: delete the continuation `c` and what only it reaches; the
    entry stays (S10: no phi of a block that lost an operand is left trivial). -/
def dropRegion (bs : List HBlock) (c : Nat) : Except String (List HBlock) := do
  let some e := bs.head? | throw "no blocks"
  let D := regionOf bs c e.id
  if D.contains e.id then throw "the region of the continuation holds the entry"
  let bs' := deleteBlocks bs D
  if let some B := bs'.find? fun B =>
      B.phis.any trivialPhi && bs.any fun X => D.contains X.id && X.term.succs.contains B.id then
    throw s!"block{B.id} has a trivial phi after the region is deleted"
  return bs'

/-! ## A full site -/

/-- Check whether block `target` is reachable from `f`'s entry block, without constructing a dominator tree. -/
def blockReachable (f : HFunc) (target : Nat) : Bool :=
  match f.blocks with
  | [] => false
  | e :: _ =>
    if e.id == target then true
    else
      let bm := f.blockMap
      let rec push (ss : List Nat) (w : List Nat) (s : Steps.NatMap Unit) : Option (List Nat × Steps.NatMap Unit) :=
        match ss with
        | [] => some (w, s)
        | d :: rest =>
          if d == target then none
          else if (s.find? d).isSome then push rest w s
          else push rest (d :: w) (s.insert d ())
      let rec go : Nat → List Nat → Steps.NatMap Unit → Bool
        | 0, _, _ => false
        | _, [], _ => false
        | fuel + 1, id :: ws, seen =>
          match bm.find? id with
          | none => go fuel ws seen
          | some B =>
            match push B.term.succs ws seen with
            | none => true
            | some (ws', seen') => go fuel ws' seen'
      go f.blocks.length [e.id] ((Steps.NatMap.empty : Steps.NatMap Unit).insert e.id ())

/-- The caller after a site of shape `full`, from the caller `f` and the callee `g` as the module has them when the
    site is inlined (`structs`: the module's struct types).  An error says which side condition fails. -/
def full (structs : List (String × List Ty)) (f g : HFunc) (s : InlineSite) : Except String HFunc := do
  let ⟨b, pre, rs, args, post⟩ ← callAt f s
  let some e := g.blocks.head? | throw s!"{g.name} has no blocks"
  -- S3, S4: the arguments fit the parameters
  unless args.length == g.params.length do
    throw s!"the call passes {args.length} arguments, {g.name} takes {g.params.length}"
  if let some (a, p) := (args.zip g.params).find? fun (a, p) => !argOkF structs f a p.2 then
    throw s!"the argument {repr a} does not fit the parameter v{p.1}"
  -- S5: the new ids are fresh and distinct
  let nv := nextValFast f
  let nb := nextBlockFast f
  unless runsFresh nv s.values do throw s!"the copied values are not fresh above v{nv} and increasing"
  unless runsFresh nb s.blocks do throw s!"the copied blocks are not fresh above block{nb} and increasing"
  unless runsSrcDisjoint s.blocks do throw s!"the copied blocks overlap in {g.name}"
  let c := s.cont.getD 4294967295
  unless nb ≤ c && !inDst s.blocks c do throw s!"the continuation block{c} is not fresh"
  let σ := sigma g.params args s.values
  let ν (x : Nat) : Nat := (runMap s.values x).getD x
  let β (x : Nat) : Nat := (runMap s.blocks x).getD x
  -- the copies
  let some E := runMap s.blocks e.id | throw s!"the entry block{e.id} of {g.name} is not copied"
  let copies ← mapE (runPairs s.blocks) fun (B, B') => do
    let some blk := g.block? B | throw s!"{g.name} has no block{B}"
    unless copyOk g.params s.values s.blocks s.cont s.returns blk do
      throw s!"block{B} of {g.name} names an id the witness does not map, or returns where it may not"
    return copyBlock σ ν β c B' blk
  -- the results (S3, S6, S7) and the continuation's phis
  let cphis ← match s.cont with
    | none =>
      unless s.returns.isEmpty && s.results.isEmpty do throw "a callee that never returns has returns or results"
      pure []
    | some _ =>
      unless s.results.length == rs.length do throw s!"{s.results.length} results for a call with {rs.length}"
      let rets ← mapE s.returns fun R => do
        let some blk := g.block? R | throw s!"{g.name} has no block{R}"
        let .base (.ret os) := blk.term | throw s!"block{R} of {g.name} does not return"
        unless os.length == rs.length && (runMap s.blocks R).isSome do
          throw s!"block{R} of {g.name} returns {os.length} values, or is not copied"
        return (R, os)
      match rets with
      | [] => throw "a continuation but no returning block"
      | [(_, os)] =>
        let bad := ((os.zip rs).zip s.results).findSome? fun ((o, d), r) =>
          if !argOkF structs g o d.2 then some s!"the returned {repr o} is not of the type of the result v{d.1}"
          else if r != σ o then some s!"the result v{d.1} stands for {repr r}, not {repr (σ o)}"
          else match r with
            | .var x =>
              if nv ≤ x || (!rs.any (·.1 == x) && blockReachable f b.id) then none
              else some s!"the result v{d.1} stands for v{x}, which is not in scope at the call (S9)"
            | _ => none
        if let some r := bad then throw r
        pure []
      | _ =>
        unless decide s.returns.Nodup do throw "duplicate returning blocks"
        let ps ← mapE s.results fun r => match r with
          | .var p => if nv ≤ p && !inDst s.values p then pure p else throw s!"the result phi v{p} is not fresh"
          | _ => throw s!"the result {repr r} of several returns is not a phi"
        unless decide ps.Nodup do throw "the result phis are not distinct"
        pure ((rs.zip ps).zipIdx.map fun ((d, p), i) =>
          (⟨p, d.2, rets.map fun (R, os) => (σ (os.getD i (.imm 0 0)), β R)⟩ : Phi)).reverse
  -- S10: no phi of a successor of the call's block to simplify
  if let some x := b.term.succs.find? fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false then
    throw s!"block{x} has a trivial phi"
  let sub := subst rs s.results
  let C : HBlock := ⟨c, cphis, if rs.isEmpty then post else post.map (HStmt.mapOps sub),
    if rs.isEmpty then b.term else b.term.mapOps sub⟩
  let b' : HBlock := ⟨b.id, b.phis, pre, .base (.jump E)⟩
  let fix := fixBlockF rs s.results b.id c b.term.succs
  let blocks ←
    if s.cont.isSome then
      pure (f.blocks.flatMap fun B => if B.id == b.id then fix b' :: copies ++ [C] else [fix B])
    else if b.term.succs.isEmpty then
      if f.blocks.head?.any (·.id == c) then throw "the region of the continuation holds the entry"
      else pure (f.blocks.flatMap fun B => if B.id == b.id then fix b' :: copies else [fix B])
    else
      dropRegion (f.blocks.flatMap fun B => if B.id == b.id then fix b' :: copies ++ [C] else [fix B]) c
  return { f with blocks }

/-! ## The simple shapes -/

/-- The witness of shape `full` a site of a simple shape is checked through: the callee's one block copied at the spare
    id `nextBlock f`, and if it returns, the continuation at the next id. -/
def fullOf (f g : HFunc) (s : InlineSite) : InlineSite :=
  let nb := nextBlockFast f
  match g.blocks with
  | [B] => match B.term with
    | .base (.ret _) => { s with shape := .full, blocks := [⟨B.id, nb, 1⟩], cont := some (nb + 1), returns := [B.id] }
    | _ => { s with shape := .full, blocks := [⟨B.id, nb, 1⟩], cont := none, returns := [] }
  | _ => s

/-- The caller after a site of a simple shape, by its rule: `remove` deletes the call (the callee is a `return` alone),
    `splice` puts the callee's statements in its place (the callee ends in a `return`), `splice_term` puts the callee's
    statements and its exit in place of the call and the rest of the block (the call's block has no successor); every
    reference to a result of the call is replaced by what it stands for. -/
def simple (f g : HFunc) (s : InlineSite) : Except String HFunc := do
  let ⟨b, pre, rs, args, post⟩ ← callAt f s
  let [B] := g.blocks | throw s!"{g.name} is not one block"
  let σ := sigma g.params args s.values
  let body := B.body.map (copyStmt σ fun x => (runMap s.values x).getD x)
  let b' : HBlock ← match s.shape, B.term with
    | .remove, .base (.ret _) =>
      unless B.body.isEmpty do throw s!"{g.name} is not a return alone"
      pure ⟨b.id, b.phis, pre ++ post, b.term⟩
    | .splice, .base (.ret _) => pure ⟨b.id, b.phis, pre ++ body ++ post, b.term⟩
    | .spliceTerm, t =>
      unless t.succs.isEmpty && !(t matches .base (.ret _)) do throw s!"{g.name} does not end in an exit"
      unless b.term.succs.isEmpty do throw s!"block{b.id} has a successor"
      pure ⟨b.id, b.phis, pre ++ body, t.mapOps σ⟩
    | _, _ => throw s!"{g.name} does not end as the shape requires"
  if rs.isEmpty then
    return { f with blocks := f.blocks.map fun X => if X.id == b.id then b' else X }
  else
    let sub := subst rs s.results
    return { f with blocks := f.blocks.map fun X =>
      let X := if X.id == b.id then b' else X
      ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ }

/-- Fast O(|B| + |args|) side-condition check for a simple site (`remove`, `splice`, `spliceTerm`),
    avoiding constructing the full intermediate function `fF` and running `checkMergeH fF fT`. -/
def simpleSideOk (structs : List (String × List Ty)) (f g : HFunc) (s : InlineSite) : Except String Unit := do
  let ⟨b, _, rs, args, _⟩ ← callAt f s
  let [B] := g.blocks | throw s!"{g.name} is not one block"
  unless args.length == g.params.length do
    throw s!"the call passes {args.length} arguments, {g.name} takes {g.params.length}"
  if let some (a, p) := (args.zip g.params).find? fun (a, p) => !argOkF structs f a p.2 then
    throw s!"the argument {repr a} does not fit the parameter v{p.1}"
  let nv := nextValFast f
  let nb := nextBlockFast f
  unless runsFresh nv s.values do throw s!"the copied values are not fresh above v{nv} and increasing"
  let (cont, returns) : Option Nat × List Nat := match B.term with
    | .base (.ret _) => (some (nb + 1), [B.id])
    | _ => (none, [])
  unless copyOk g.params s.values [⟨B.id, nb, 1⟩] cont returns B do
    throw s!"block{B.id} of {g.name} names an id the witness does not map, or returns where it may not"
  let σ := sigma g.params args s.values
  match B.term with
  | .base (.ret os) =>
    unless s.results.length == rs.length do throw s!"{s.results.length} results for a call with {rs.length}"
    unless os.length == rs.length do throw s!"block{B.id} of {g.name} returns {os.length} values"
    let bad := ((os.zip rs).zip s.results).findSome? fun ((o, d), r) =>
      if !argOkF structs g o d.2 then some s!"the returned {repr o} is not of the type of the result v{d.1}"
      else if r != σ o then some s!"the result v{d.1} stands for {repr r}, not {repr (σ o)}"
      else match r with
        | .var x =>
          if nv ≤ x || (!rs.any (·.1 == x) && blockReachable f b.id) then none
          else some s!"the result v{d.1} stands for v{x}, which is not in scope at the call (S9)"
        | _ => none
    if let some r := bad then throw r
  | _ =>
    unless s.results.isEmpty do throw "a callee that never returns has returns or results"
    unless b.term.succs.isEmpty do throw s!"block{b.id} has a successor"
    unless nb < 4294967295 do throw "block id overflow"
  if let some x := b.term.succs.find? fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false then
    throw s!"block{x} has a trivial phi"
  pure ()

/-- The caller after a site: a full one by `full`; a simple one by its rule (`simple`), accepted if it is the full form
    (`full` of `fullOf`) with the copied block and the continuation merged into the call's block (`checkMergeH`). -/
def rebuild (structs : List (String × List Ty)) (f g : HFunc) (s : InlineSite) : Except String HFunc :=
  match s.shape with
  | .full => full structs f g s
  | _ => do
    let fT ← simple f g s
    simpleSideOk structs f g s
    pure fT

/-! ## The sites of a pass, replayed -/

/-- The names in `ok` are of functions the running module has that `hPre` accepts: `h` is added after the test. -/
def ensure (ok : List String) (h : HFunc) : Except String (List String) :=
  if ok.any (nameEq · h.name) then pure ok
  else if hPre h then pure (h.name :: ok)
  else throw s!"{h.name} is not in strict SSA form ({(hWhy h).getD ("", "")})"

/-- Why the caller fails `hPre` at a site (a diagnostic): the call's first argument whose definition does not dominate
    the call (S11), if one, else `r`. -/
def callerWhy (f : HFunc) (s : InlineSite) (r : String) : String :=
  match f.block? s.block with
  | some b =>
    let k := s.index - b.phis.length
    match b.body[k]? with
    | some c =>
      let F := f.skel
      let T := Steps.domTree F
      let D := Steps.defsOf F
      match c.inst.args.find? (fun o => match o with
        | .var x => !Steps.useOk D T s.block k (.var x)
        | _ => false) with
      | some (.var x) => s!"the argument v{x} of the call is not bound at the call (S11): {r}"
      | _ => r
    | none => r
  | none => r

/-- Whether every terminator target in `f` names a block present in `f`. -/
def noDanglingSuccs (f : HFunc) : Bool :=
  let B := Steps.NatMap.ofListBy (·.id) f.blocks
  f.blocks.all fun b => b.term.succs.all fun t => (B.find? t).isSome

/-- One site on the running module `M`: the caller after it put in place of the caller, and the names of the functions
    whose current version `hPre` accepts (the caller's is dropped: it changed). -/
def site (M : HModule) (ok : List String) (s : InlineSite) : Except String (HModule × List String) := do
  let some f := M.funcN s.caller | throw s!"no caller {s.caller}"
  let some g := M.funcN s.callee | throw s!"no callee {s.callee}"
  let ok ← ensure ok g
  let ok ← (ensure ok f).mapError (callerWhy f s)
  let f' ← rebuild M.structs f g s
  let ok' := if s.shape != .full || s.cont.isSome || noDanglingSuccs f' then ok else ok.filter (!nameEq · f.name)
  return (M.updateF [f'], ok')

/-- The sites in order, on the running module; an error names the site's index, caller and callee. -/
def replay : HModule → List String → Nat → List InlineSite → Except String HModule
  | M, _, _, [] => pure M
  | M, ok, i, s :: ss => do
    let (M', ok') ← (site M ok s).mapError fun r => s!"site {i} ({s.caller} calls {s.callee}): {r}"
    replay M' ok' (i + 1) ss


/-- `replay`, with the names `ensure` has accepted after the sites. -/
def replayOk : HModule → List String → Nat → List InlineSite → Except String (HModule × List String)
  | M, ok, _, [] => pure (M, ok)
  | M, ok, i, s :: ss => do
    let (M', ok') ← (site M ok s).mapError fun r => s!"site {i} ({s.caller} calls {s.callee}): {r}"
    replayOk M' ok' (i + 1) ss

/-- Boolean wrapper around `replayOk` so `decide +kernel` checks a site without reducing in the elaborator. -/
def replayOkB (M : HModule) (ok : List String) (i : Nat) (ss : List InlineSite)
    (M' : HModule) (ok' : List String) : Bool :=
  match replayOk M ok i ss with
  | .ok (m, o) => decide (m = M' ∧ o = ok')
  | .error _ => false

theorem replayOk_of_replayOkB {M : HModule} {ok : List String} {i : Nat} {ss : List InlineSite}
    {M' : HModule} {ok' : List String} (h : replayOkB M ok i ss M' ok' = true) :
    replayOk M ok i ss = .ok (M', ok') := by
  unfold replayOkB at h
  cases hr : replayOk M ok i ss with
  | error e => simp [hr] at h
  | ok p =>
    simp only [hr, decide_eq_true_eq] at h
    rcases p with ⟨m, o⟩
    obtain ⟨rfl, rfl⟩ := h
    rfl

private theorem bind_ok' {α β : Type} {x : Except String α} {k : α → Except String β} {b : β}
    (h : (x >>= k) = .ok b) : ∃ a, x = .ok a ∧ k a = .ok b := by
  cases hx : x with
  | error e => simp [hx, Bind.bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, by simpa [hx, Bind.bind, Except.bind] using h⟩

private theorem checkMergeH_name' {f f' : HFunc} (h : checkMergeH f f' = true) : f'.name = f.name := by
  unfold checkMergeH checkMerge at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

theorem replay_of_replayOk : ∀ {M : HModule} {ok : List String} {i : Nat} {ss : List InlineSite} {M' : HModule}
    {ok' : List String}, replayOk M ok i ss = .ok (M', ok') → replay M ok i ss = .ok M'
  | M, ok, i, [], M', ok', h => by
    simp only [replayOk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | M, ok, i, s :: ss, M', ok', h => by
    simp only [replayOk] at h
    obtain ⟨⟨M₁, ok₁⟩, h₁, h₂⟩ := bind_ok' h
    simp only [replay, h₁]
    exact replay_of_replayOk h₂

theorem replayOk_append : ∀ {M : HModule} {ok : List String} {i : Nat} {xs : List InlineSite} {M₁ : HModule}
    {ok₁ : List String}, replayOk M ok i xs = .ok (M₁, ok₁) →
      ∀ ys, replayOk M ok i (xs ++ ys) = replayOk M₁ ok₁ (i + xs.length) ys
  | M, ok, i, [], M₁, ok₁, h, ys => by
    simp only [replayOk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | M, ok, i, s :: xs, M₁, ok₁, h, ys => by
    simp only [replayOk] at h
    obtain ⟨⟨M₂, ok₂⟩, h₁, h₂⟩ := bind_ok' h
    simp only [List.cons_append, replayOk, h₁, List.length_cons]
    show replayOk M₂ ok₂ (i + 1) (xs ++ ys) = replayOk M₁ ok₁ (i + (xs.length + 1)) ys
    rw [replayOk_append h₂ ys, show i + 1 + xs.length = i + (xs.length + 1) by omega]

/-! ## Framing `replayOk` to touched functions

Each chunk of an inline pass touches only a small subset of the module's functions (its callers and
callees).  `selectMask ms M.funcs` extracts that subset in module order, and `patchMask ms M.funcs sub'.funcs`
puts the updated subset back.  When `M`'s function names are distinct (`Nodup`), running `replayOk` on
the masked sub-module lifts directly to `M`, so chunk proof files only pass touched functions through
`decide +kernel`. -/

/-- Keep elements at positions where `mask` is `true`, preserving order. -/
def selectMask {α : Type} : List Bool → List α → List α
  | true :: ms, x :: xs => x :: selectMask ms xs
  | false :: ms, _ :: xs => selectMask ms xs
  | _, _ => []

/-- Replace elements at positions where `mask` is `true` with successive elements of `ys`,
    keeping elements at `false` positions unchanged. -/
def patchMask {α : Type} : List Bool → List α → List α → List α
  | true :: ms, _ :: xs, y :: ys => y :: patchMask ms xs ys
  | false :: ms, x :: xs, ys => x :: patchMask ms xs ys
  | _, xs, _ => xs

private theorem mem_selectMask {α : Type} : ∀ {ms : List Bool} {xs : List α} {x : α},
    x ∈ selectMask ms xs → x ∈ xs
  | [], _, _, h => by simp [selectMask] at h
  | _ :: _, [], _, h => by simp [selectMask] at h
  | true :: ms, a :: xs, x, h => by
    simp only [selectMask, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (mem_selectMask h)
  | false :: ms, a :: xs, x, h => List.mem_cons_of_mem a (mem_selectMask h)

private theorem find?_selectMask_eq : ∀ {ms : List Bool} {xs : List HFunc} {nm : String} {f : HFunc},
    (xs.map (·.name)).Nodup → (selectMask ms xs).find? (·.name == nm) = some f →
      xs.find? (·.name == nm) = some f
  | [], _, _, _, _, h => by simp [selectMask] at h
  | _ :: _, [], _, _, _, h => by simp [selectMask] at h
  | true :: ms, x :: xs, nm, f, hnd, h => by
    simp only [selectMask, List.find?_cons] at h ⊢
    cases hx : (x.name == nm)
    · simp only [hx] at h
      exact find?_selectMask_eq (List.nodup_cons.mp hnd).2 h
    · simpa [hx] using h
  | false :: ms, x :: xs, nm, f, hnd, h => by
    simp only [selectMask] at h
    have hmem : f ∈ xs := mem_selectMask (List.mem_of_find?_eq_some h)
    have hfn : f.name = nm := by simpa using List.find?_some h
    have hne : x.name ≠ nm := by
      intro heq
      have h1 : nm ∈ xs.map (·.name) := hfn ▸ List.mem_map_of_mem hmem
      rw [← heq] at h1
      exact (List.nodup_cons.mp hnd).1 h1
    have hbf : (x.name == nm) = false := beq_false_of_ne hne
    simp only [List.find?_cons, hbf]
    exact find?_selectMask_eq (List.nodup_cons.mp hnd).2 h

private theorem update_single_map (f' : HFunc) (xs : List HFunc) :
    (xs.map fun g => ([f'].find? (·.name == g.name)).getD g).map (·.name) = xs.map (·.name) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, List.find?_nil, List.cons.injEq]
    refine ⟨?_, ih⟩
    cases h : (f'.name == x.name)
    · rfl
    · simpa using h

private theorem update_single_selectMask (f' : HFunc) : ∀ (ms : List Bool) (xs : List HFunc),
    (selectMask ms xs).map (fun g => ([f'].find? (·.name == g.name)).getD g) =
      selectMask ms (xs.map fun g => ([f'].find? (·.name == g.name)).getD g)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | true :: _, [] => rfl
  | false :: _, [] => rfl
  | true :: ms, x :: xs => by
    simp only [selectMask, List.map_cons, update_single_selectMask f' ms xs]
  | false :: ms, x :: xs => by
    simp only [selectMask, List.map_cons, update_single_selectMask f' ms xs]

private theorem patchMask_selectMask_self {α : Type} : ∀ (ms : List Bool) (xs : List α),
    patchMask ms xs (selectMask ms xs) = xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | true :: _, [] => rfl
  | false :: _, [] => rfl
  | true :: ms, x :: xs => by simp [selectMask, patchMask, patchMask_selectMask_self ms xs]
  | false :: ms, x :: xs => by simp [selectMask, patchMask, patchMask_selectMask_self ms xs]

private theorem update_single_id_of_not_mem (f' : HFunc) : ∀ {xs : List HFunc},
    f'.name ∉ xs.map (·.name) →
      xs.map (fun g => ([f'].find? (·.name == g.name)).getD g) = xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (f'.name == x.name) = false := beq_false_of_ne h.1
    rw [List.map_cons, update_single_id_of_not_mem f' h.2]
    simp [hne]

private theorem patchMask_update_single (f' : HFunc) : ∀ {ms : List Bool} {xs : List HFunc},
    (xs.map (·.name)).Nodup → f'.name ∈ (selectMask ms xs).map (·.name) →
      patchMask ms xs ((selectMask ms xs).map fun g => ([f'].find? (·.name == g.name)).getD g) =
        xs.map (fun g => ([f'].find? (·.name == g.name)).getD g)
  | [], _, _, h => by simp [selectMask] at h
  | true :: _, [], _, h => by simp [selectMask] at h
  | false :: _, [], _, h => by simp [selectMask] at h
  | true :: ms, x :: xs, hnd, h => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [selectMask, List.map_cons, patchMask, List.mem_cons] at h ⊢
    rcases h with heq | hmem
    · have hnot : f'.name ∉ xs.map (·.name) := heq ▸ hx
      have hnotS : f'.name ∉ (selectMask ms xs).map (·.name) := fun hm => by
        obtain ⟨y, hy, hyn⟩ := List.mem_map.mp hm
        exact hnot (hyn ▸ List.mem_map_of_mem (mem_selectMask hy))
      rw [update_single_id_of_not_mem f' hnotS, update_single_id_of_not_mem f' hnot,
        patchMask_selectMask_self]
    · rw [patchMask_update_single f' hnd' hmem]
  | false :: ms, x :: xs, hnd, h => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [selectMask] at h
    have hnotx : f'.name ≠ x.name := by
      intro heq
      obtain ⟨y, hy, hyn⟩ := List.mem_map.mp h
      have h1 : f'.name ∈ xs.map (·.name) := hyn ▸ List.mem_map_of_mem (mem_selectMask hy)
      rw [heq] at h1
      exact hx h1
    have hbf : (f'.name == x.name) = false := beq_false_of_ne hnotx
    simp only [selectMask, patchMask, List.map_cons]
    rw [patchMask_update_single f' hnd' h]
    simp [hbf]

private theorem patchMask_patchMask {α : Type} : ∀ (ms : List Bool) (xs ys zs : List α),
    ys.length = (selectMask ms xs).length → zs.length = (selectMask ms xs).length →
      patchMask ms (patchMask ms xs ys) zs = patchMask ms xs zs
  | [], _, _, _, _, _ => rfl
  | true :: _, [], _, _, _, _ => rfl
  | false :: _, [], _, _, _, _ => rfl
  | true :: ms, x :: xs, [], _, hy, _ => by simp [selectMask] at hy
  | true :: ms, x :: xs, _ :: _, [], _, hz => by simp [selectMask] at hz
  | true :: ms, x :: xs, _ :: ys, z :: zs, hy, hz => by
    simp only [selectMask, List.length_cons, Nat.add_right_cancel_iff] at hy hz
    simp only [patchMask, patchMask_patchMask ms xs ys zs hy hz]
  | false :: ms, x :: xs, ys, zs, hy, hz => by
    simp only [selectMask] at hy hz
    simp only [patchMask, patchMask_patchMask ms xs ys zs hy hz]

private theorem replayOk_len : ∀ {M : HModule} {ok : List String} {i : Nat} {ss : List InlineSite}
    {M' : HModule} {ok' : List String},
    replayOk M ok i ss = .ok (M', ok') → M'.funcs.length = M.funcs.length
  | M, ok, i, [], M', ok', h => by
    simp only [replayOk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rfl
  | M, ok, i, s :: ss, M', ok', h => by
    simp only [replayOk] at h
    obtain ⟨⟨M₁, ok₁⟩, h₁, h₂⟩ := bind_ok' h
    have hs : ∃ M₂ ok₂, site M ok s = .ok (M₂, ok₂) ∧ M₂ = M₁ := by
      cases hsite : site M ok s with
      | error e => simp [hsite, Except.mapError] at h₁
      | ok p =>
        rcases p with ⟨M₂, ok₂⟩
        simp only [hsite, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at h₁
        exact ⟨M₂, ok₂, rfl, h₁.1⟩
    obtain ⟨M₂, ok₂, hsite, rfl⟩ := hs
    have hlen1 : M₂.funcs.length = M.funcs.length := by
      unfold site at hsite
      cases hf : M.funcN s.caller with
      | none => simp [hf] at hsite
      | some f =>
        cases hg : M.funcN s.callee with
        | none => simp [hf, hg] at hsite
        | some g =>
          simp only [hf, hg] at hsite
          obtain ⟨ok_a, _, hsite⟩ := bind_ok' hsite
          obtain ⟨ok_b, _, hsite⟩ := bind_ok' hsite
          obtain ⟨f', _, hsite⟩ := bind_ok' hsite
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hsite
          obtain ⟨rfl, -⟩ := hsite
          rw [HModule.updateF_eq]
          simp [HModule.update]
    exact (replayOk_len h₂).trans hlen1

private theorem full_name' {structs : List (String × List Ty)} {f g : HFunc} {s : InlineSite} {f' : HFunc}
    (h : full structs f g s = .ok f') : f'.name = f.name := by
  rcases s with ⟨caller, callee, block, index, shape, sblocks, svalues, cont, returns, results⟩
  unfold full at h
  obtain ⟨⟨b, pre, rs, args, post⟩, _, h⟩ := bind_ok' h
  simp only at h
  cases he : g.blocks.head? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h; simp only at h
    by_cases h1 : (args.length == g.params.length) = true
    · simp only [h1, ↓reduceIte] at h
      cases h2 : (args.zip g.params).find? (fun x => !argOkF structs f x.1 x.2.2) with
      | some _ => rw [h2] at h; cases h
      | none =>
        rw [h2] at h; simp only at h
        by_cases h3 : runsFresh (nextValFast f) svalues = true
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : runsFresh (nextBlockFast f) sblocks = true
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : runsSrcDisjoint sblocks = true
            · simp only [h5, ↓reduceIte] at h
              by_cases h6 : (decide (nextBlockFast f ≤ cont.getD 4294967295) && !inDst sblocks (cont.getD 4294967295)) = true
              · simp only [h6, ↓reduceIte] at h
                cases hE : runMap sblocks e.id with
                | none => rw [hE] at h; cases h
                | some E =>
                  rw [hE] at h; simp only at h
                  obtain ⟨copies, _, h⟩ := bind_ok' h
                  cases cont with
                  | none =>
                    simp only at h
                    by_cases hrr : (returns.isEmpty && results.isEmpty) = true
                    · simp only [hrr, ↓reduceIte, pure_bind] at h
                      cases h7 : b.term.succs.find? (fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false) with
                      | some _ => rw [h7] at h; cases h
                      | none =>
                        rw [h7] at h; simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
                        split at h
                        · split at h
                          · cases h
                          · cases h; rfl
                        · obtain ⟨blks, _, h⟩ := bind_ok' h; cases h; rfl
                    · simp only [hrr, Bool.false_eq_true, ↓reduceIte] at h; cases h
                  | some c =>
                    simp only at h
                    by_cases hrl : (results.length == rs.length) = true
                    · simp only [hrl, ↓reduceIte] at h
                      obtain ⟨rets, _, h⟩ := bind_ok' h
                      rcases rets with _ | ⟨⟨R, os⟩, _ | ⟨q, qs⟩⟩
                      · cases h
                      · simp only at h
                        split at h
                        · cases h
                        · simp only [pure_bind] at h
                          cases h7 : b.term.succs.find? (fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false) with
                          | some _ => rw [h7] at h; cases h
                          | none =>
                            rw [h7] at h; simp only [Option.isSome_some, ↓reduceIte] at h; cases h; rfl
                      · simp only at h
                        by_cases hndR : decide returns.Nodup = true
                        · simp only [hndR, ↓reduceIte] at h
                          obtain ⟨ps, _, h⟩ := bind_ok' h
                          by_cases hndP : decide ps.Nodup = true
                          · simp only [hndP, ↓reduceIte, pure_bind] at h
                            cases h7 : b.term.succs.find? (fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false) with
                            | some _ => rw [h7] at h; cases h
                            | none =>
                              rw [h7] at h; simp only [Option.isSome_some, ↓reduceIte] at h; cases h; rfl
                          · simp only [hndP, Bool.false_eq_true, ↓reduceIte] at h; cases h
                        · simp only [hndR, Bool.false_eq_true, ↓reduceIte] at h; cases h
                    · simp only [hrl, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [h6, Bool.false_eq_true, ↓reduceIte] at h; cases h
            · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem simple_name' {f g : HFunc} {s : InlineSite} {f' : HFunc}
    (h : simple f g s = .ok f') : f'.name = f.name := by
  unfold simple at h
  obtain ⟨⟨b, pre, rs, args, post⟩, _, h⟩ := bind_ok' h
  cases hgb : g.blocks with
  | nil => rw [hgb] at h; cases h
  | cons B rest =>
    cases rest with
    | cons _ _ => rw [hgb] at h; cases h
    | nil =>
      rw [hgb] at h; simp only at h
      have hfin : ∀ b' : HBlock,
          (if rs.isEmpty = true then
             pure { f with blocks := f.blocks.map fun X => if X.id == b.id then b' else X }
           else
             pure { f with blocks := f.blocks.map fun X =>
               let X := if X.id == b.id then b' else X
               ⟨X.id, X.phis.map (mapPhi (subst rs s.results)), X.body.map (HStmt.mapOps (subst rs s.results)),
                 X.term.mapOps (subst rs s.results)⟩ } : Except String HFunc) = .ok f' → f'.name = f.name := by
        intro b' hf; by_cases hrs : rs.isEmpty = true <;> simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hf <;> cases hf <;> rfl
      split at h
      · split at h
        · obtain ⟨b', _, hf⟩ := bind_ok' h; exact hfin b' hf
        · cases h
      · obtain ⟨b', _, hf⟩ := bind_ok' h; exact hfin b' hf
      · by_cases h1 : (B.term.succs.isEmpty && !(B.term matches .base (.ret _))) = true
        · simp only [h1, ↓reduceIte] at h
          by_cases h2 : b.term.succs.isEmpty = true
          · simp only [h2, ↓reduceIte] at h
            obtain ⟨b', _, hf⟩ := bind_ok' h; exact hfin b' hf
          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · cases h

private theorem rebuild_name' {structs : List (String × List Ty)} {f g : HFunc} {s : InlineSite} {f' : HFunc}
    (h : rebuild structs f g s = .ok f') : f'.name = f.name := by
  unfold rebuild at h
  split at h
  · exact full_name' h
  · obtain ⟨fT, hsT, h⟩ := bind_ok' h
    obtain ⟨_, _, h⟩ := bind_ok' h
    cases h
    exact simple_name' hsT

private theorem site_frame {M : HModule} {ms : List Bool} {ok : List String} {s : InlineSite}
    {sub₁ : HModule} {ok₁ : List String}
    (hnd : (M.funcs.map (·.name)).Nodup)
    (h : site { M with funcs := selectMask ms M.funcs } ok s = .ok (sub₁, ok₁)) :
    site M ok s = .ok ({ M with funcs := patchMask ms M.funcs sub₁.funcs }, ok₁) ∧
      sub₁ = { M with funcs := selectMask ms (patchMask ms M.funcs sub₁.funcs) } ∧
      sub₁.funcs.length = (selectMask ms M.funcs).length ∧
      (patchMask ms M.funcs sub₁.funcs).map (·.name) = M.funcs.map (·.name) := by
  unfold site at h ⊢
  simp only [HModule.funcN_eq] at h ⊢
  cases hf : ({ M with funcs := selectMask ms M.funcs } : HModule).func? s.caller with
  | none => simp [hf] at h
  | some f =>
    have hfM : M.func? s.caller = some f := find?_selectMask_eq hnd hf
    cases hg : ({ M with funcs := selectMask ms M.funcs } : HModule).func? s.callee with
    | none => simp [hf, hg] at h
    | some g =>
      have hgM : M.func? s.callee = some g := find?_selectMask_eq hnd hg
      simp only [hf, hg, hfM, hgM] at h ⊢
      obtain ⟨ok_a, he1, h⟩ := bind_ok' h
      obtain ⟨ok_b, he2, h⟩ := bind_ok' h
      obtain ⟨f', hr, h⟩ := bind_ok' h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hfn : f'.name = f.name := rebuild_name' hr
      have hmem : f'.name ∈ (selectMask ms M.funcs).map (·.name) := by
        rw [hfn]
        exact List.mem_map_of_mem (List.mem_of_find?_eq_some hf)
      let sub0 : HModule := { M with funcs := selectMask ms M.funcs }
      have hsubf : (sub0.updateF [f']).funcs =
          (selectMask ms M.funcs).map (fun g => ([f'].find? (·.name == g.name)).getD g) := by
        rw [HModule.updateF_eq]; rfl
      have hMf : (M.updateF [f']).funcs =
          M.funcs.map (fun g => ([f'].find? (·.name == g.name)).getD g) := by
        rw [HModule.updateF_eq]; rfl
      have hpatch : patchMask ms M.funcs (sub0.updateF [f']).funcs = (M.updateF [f']).funcs := by
        rw [hsubf, hMf]
        exact patchMask_update_single f' hnd hmem
      have hlen : (sub0.updateF [f']).funcs.length = (selectMask ms M.funcs).length := by
        rw [hsubf, List.length_map]
      have hMeq : M.updateF [f'] = { M with funcs := patchMask ms M.funcs (sub0.updateF [f']).funcs } := by
        rw [hpatch, HModule.updateF_eq]
        rfl
      refine ⟨?_, ?_, hlen, ?_⟩
      · simp only [he1, Bind.bind, Except.bind, he2, hr, Pure.pure, Except.pure]
        exact congrArg Except.ok (Prod.ext hMeq rfl)
      · show sub0.updateF [f'] = { M with funcs := selectMask ms (patchMask ms M.funcs (sub0.updateF [f']).funcs) }
        rw [hpatch, hMf, ← update_single_selectMask, ← hsubf, HModule.updateF_eq]
        rfl
      · show (patchMask ms M.funcs (sub0.updateF [f']).funcs).map (·.name) = M.funcs.map (·.name)
        rw [hpatch, hMf]
        exact update_single_map f' M.funcs

/-- Frame theorem for `replayOk`: running `replayOk` on the masked sub-module
    `{ M with funcs := selectMask ms M.funcs }` lifts directly to `M` whenever
    `M`'s function names are distinct, producing `{ M with funcs := patchMask ms M.funcs sub'.funcs }`. -/
theorem replayOk_frame : ∀ {M : HModule} {ms : List Bool} {ok : List String} {i : Nat}
    {ss : List InlineSite} {sub' : HModule} {ok' : List String},
    (M.funcs.map (·.name)).Nodup →
    replayOk { M with funcs := selectMask ms M.funcs } ok i ss = .ok (sub', ok') →
    replayOk M ok i ss = .ok ({ M with funcs := patchMask ms M.funcs sub'.funcs }, ok') ∧
      (patchMask ms M.funcs sub'.funcs).map (·.name) = M.funcs.map (·.name)
  | M, ms, ok, i, [], sub', ok', _, h => by
    simp only [replayOk, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [replayOk, pure, Except.pure, patchMask_selectMask_self, and_self]
  | M, ms, ok, i, s :: ss, sub', ok', hnd, h => by
    simp only [replayOk] at h ⊢
    obtain ⟨⟨sub₁, ok₁⟩, h₁, h₂⟩ := bind_ok' h
    cases hs : site { M with funcs := selectMask ms M.funcs } ok s with
    | error e => simp [hs, Except.mapError] at h₁
    | ok p =>
      rcases p with ⟨sub₁', ok₁'⟩
      simp only [hs, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at h₁
      obtain ⟨rfl, rfl⟩ := h₁
      obtain ⟨hsiteM, hsub₁, hlen₁, hnames₁⟩ := site_frame hnd hs
      let M₁ : HModule := { M with funcs := patchMask ms M.funcs sub₁'.funcs }
      have hnd₁ : (M₁.funcs.map (·.name)).Nodup := by
        show ((patchMask ms M.funcs sub₁'.funcs).map (·.name)).Nodup
        rw [hnames₁]
        exact hnd
      have hsub₁' : sub₁' = { M₁ with funcs := selectMask ms M₁.funcs } := hsub₁
      rw [hsub₁'] at h₂
      have hlen' : sub'.funcs.length = (selectMask ms M.funcs).length := by
        have hl := replayOk_len h₂
        rw [← hsub₁'] at hl
        exact hl.trans hlen₁
      obtain ⟨hrec, hrecN⟩ := replayOk_frame hnd₁ h₂
      have hpm : patchMask ms M₁.funcs sub'.funcs = patchMask ms M.funcs sub'.funcs :=
        patchMask_patchMask ms M.funcs sub₁'.funcs sub'.funcs hlen₁ hlen'
      refine ⟨?_, ?_⟩
      · simp only [hsiteM, Except.mapError]
        show replayOk M₁ ok₁' (i + 1) ss =
          .ok ({ M with funcs := patchMask ms M.funcs sub'.funcs }, ok')
        rw [hrec]
        congr 2
        show ({ M₁ with funcs := patchMask ms M₁.funcs sub'.funcs } : HModule) =
          { M with funcs := patchMask ms M.funcs sub'.funcs }
        simp only [M₁, hpm]
      · rw [← hpm, hrecN]
        exact hnames₁

/-- Distribute `List.map` across `++` when each half is already proved equal. -/
theorem map_append_eq {α β : Type} {f : α → β} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : xs₁.map f = ys₁) (h₂ : xs₂.map f = ys₂) :
    (xs₁ ++ xs₂).map f = ys₁ ++ ys₂ := by
  rw [List.map_append, h₁, h₂]

private theorem selectMask_append {α : Type} : ∀ {ms₁ ms₂ : List Bool} {xs₁ xs₂ : List α},
    ms₁.length = xs₁.length →
    selectMask (ms₁ ++ ms₂) (xs₁ ++ xs₂) = selectMask ms₁ xs₁ ++ selectMask ms₂ xs₂
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, hl => by simp at hl
  | _ :: _, _, [], _, hl => by simp at hl
  | true :: ms₁, ms₂, x :: xs₁, xs₂, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.cons_append, selectMask, selectMask_append hl]
  | false :: ms₁, ms₂, _ :: xs₁, xs₂, hl => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.cons_append, selectMask, selectMask_append hl]

private theorem patchMask_append {α : Type} : ∀ {ms₁ ms₂ : List Bool} {xs₁ xs₂ ys₁ ys₂ : List α},
    ms₁.length = xs₁.length → ys₁.length = (selectMask ms₁ xs₁).length →
    patchMask (ms₁ ++ ms₂) (xs₁ ++ xs₂) (ys₁ ++ ys₂) =
      patchMask ms₁ xs₁ ys₁ ++ patchMask ms₂ xs₂ ys₂
  | [], _, [], _, [], _, _, _ => rfl
  | [], _, [], _, _ :: _, _, _, hy => by simp [selectMask] at hy
  | [], _, _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _, [], _, _, _, hl, _ => by simp at hl
  | true :: ms₁, ms₂, x :: xs₁, xs₂, [], _, _, hy => by simp [selectMask] at hy
  | true :: ms₁, ms₂, x :: xs₁, xs₂, y :: ys₁, ys₂, hl, hy => by
    simp only [List.length_cons, selectMask, Nat.add_right_cancel_iff] at hl hy
    simp only [List.cons_append, patchMask, patchMask_append hl hy]
  | false :: ms₁, ms₂, x :: xs₁, xs₂, ys₁, ys₂, hl, hy => by
    simp only [List.length_cons, selectMask, Nat.add_right_cancel_iff] at hl hy
    simp only [List.cons_append, patchMask, patchMask_append hl hy]

/-- Balanced-append witness that `selectMask ms xs = sub` and `patchMask ms xs sub' = ys`
    with matching lengths, allowing depth-bounded `rfl` leaves in generated proof files. -/
structure MaskChunk {α : Type} (ms : List Bool) (xs ys sub sub' : List α) : Prop where
  len_ms : ms.length = xs.length
  sel : selectMask ms xs = sub
  len_sub' : sub'.length = sub.length
  pat : patchMask ms xs sub' = ys

/-- Leaf constructor for `MaskChunk` proved by definitional equality on a small slice. -/
theorem MaskChunk.of_rfl {α : Type} {ms : List Bool} {xs ys sub sub' : List α}
    (hl : ms.length = xs.length := by simp only [List.length_cons, List.length_nil])
    (hs : selectMask ms xs = sub := by rfl)
    (hy : sub'.length = sub.length := by simp only [List.length_cons, List.length_nil])
    (hp : patchMask ms xs sub' = ys := by rfl) :
    MaskChunk ms xs ys sub sub' :=
  ⟨hl, hs, hy, hp⟩

/-- Combine two `MaskChunk` witnesses across `++`. -/
theorem MaskChunk.append {α : Type} {ms₁ ms₂ : List Bool}
    {xs₁ xs₂ ys₁ ys₂ sub₁ sub₂ sub'₁ sub'₂ : List α}
    (h₁ : MaskChunk ms₁ xs₁ ys₁ sub₁ sub'₁) (h₂ : MaskChunk ms₂ xs₂ ys₂ sub₂ sub'₂) :
    MaskChunk (ms₁ ++ ms₂) (xs₁ ++ xs₂) (ys₁ ++ ys₂) (sub₁ ++ sub₂) (sub'₁ ++ sub'₂) where
  len_ms := by simp [h₁.len_ms, h₂.len_ms]
  sel := by rw [selectMask_append h₁.len_ms, h₁.sel, h₂.sel]
  len_sub' := by simp [h₁.len_sub', h₂.len_sub']
  pat := by rw [patchMask_append h₁.len_ms (h₁.sel ▸ h₁.len_sub'), h₁.pat, h₂.pat]

/-- Lift a chunk proof `replayOk sub ok i ss = .ok (sub', ok')` to full modules `M` and `M'`
    using a `MaskChunk` witness and shared header fields (`structs`, `fixedLimit`, `globals`). -/
theorem replayOk_frame_chunk {M M' sub sub' : HModule} {ms : List Bool}
    {ok ok' : List String} {i : Nat} {ss : List InlineSite}
    (hnd : (M.funcs.map (·.name)).Nodup)
    (hm : MaskChunk ms M.funcs M'.funcs sub.funcs sub'.funcs)
    (hM' : { M with funcs := M'.funcs } = M')
    (hsub : { M with funcs := sub.funcs } = sub)
    (hres : replayOk sub ok i ss = .ok (sub', ok')) :
    replayOk M ok i ss = .ok (M', ok') ∧ M'.funcs.map (·.name) = M.funcs.map (·.name) := by
  have hres' : replayOk { M with funcs := selectMask ms M.funcs } ok i ss = .ok (sub', ok') := by
    rw [hm.sel, hsub]; exact hres
  obtain ⟨hr, hn⟩ := replayOk_frame hnd hres'
  rw [hm.pat] at hr hn
  rw [hM'] at hr
  exact ⟨hr, hn⟩

/-! ## Witness-passing `DomTree` replay (`ensureWithDoms`, `replayOkWithDoms`, `ReplaySteps`) -/

/-- Like `ensure`, but verifies a precomputed dominator tree from `doms` via `hPreWith` when present,
    falling back to `hPre` otherwise. -/
def ensureWithDoms (doms : List (String × Steps.DomTree)) (ok : List String) (h : HFunc) :
    Except String (List String) :=
  if ok.any (nameEq · h.name) then pure ok
  else match doms.find? (fun p => nameEq p.1 h.name) with
    | some (_, T) =>
      if hPreWith h.skel T then pure (h.name :: ok)
      else throw s!"{h.name} failed hPreWith on supplied DomTree"
    | none =>
      if hPre h then pure (h.name :: ok)
      else throw s!"{h.name} is not in strict SSA form ({(hWhy h).getD ("", "")})"

/-- Like `site`, using `ensureWithDoms doms` to validate first-time callers and callees without
    recomputing `Steps.domTree` in the kernel. -/
def siteWithDoms (doms : List (String × Steps.DomTree)) (M : HModule) (ok : List String) (s : InlineSite) :
    Except String (HModule × List String) := do
  let some f := M.funcN s.caller | throw s!"no caller {s.caller}"
  let some g := M.funcN s.callee | throw s!"no callee {s.callee}"
  let ok ← ensureWithDoms doms ok g
  let ok ← (ensureWithDoms doms ok f).mapError (callerWhy f s)
  let f' ← rebuild M.structs f g s
  let ok' := if s.shape != .full || s.cont.isSome || noDanglingSuccs f' then ok else ok.filter (!nameEq · f.name)
  return (M.updateF [f'], ok')

/-- Like `replayOk`, using `siteWithDoms doms` for every site in the chunk. -/
def replayOkWithDoms (doms : List (String × Steps.DomTree)) :
    HModule → List String → Nat → List InlineSite → Except String (HModule × List String)
  | M, ok, _, [] => pure (M, ok)
  | M, ok, i, s :: ss => do
    let (M', ok') ← (siteWithDoms doms M ok s).mapError fun r => s!"site {i} ({s.caller} calls {s.callee}): {r}"
    replayOkWithDoms doms M' ok' (i + 1) ss

/-! ## `NatMap`-accelerated `fullFast` / `simpleFast` / `rebuildFast` -/

private def insertRun (src dst : Nat) : Nat → Steps.NatMap Nat → Steps.NatMap Nat
  | 0, m => m
  | k + 1, m => insertRun src dst k (m.insert (src + k) (dst + k))

private theorem insertRun_find? (src dst : Nat) :
    ∀ (n : Nat) (m : Steps.NatMap Nat) (x : Nat),
      (insertRun src dst n m).find? x =
        if src ≤ x ∧ x < src + n then some (dst + (x - src)) else m.find? x
  | 0, m, x => by
    simp only [insertRun, Nat.add_zero]
    rw [ite_eq_right (by omega)]
  | k + 1, m, x => by
    simp only [insertRun]
    rw [insertRun_find? src dst k (m.insert (src + k) (dst + k)) x]
    by_cases h1 : src ≤ x ∧ x < src + k
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
    · rw [ite_eq_right h1, Steps.NatMap.find?_insert]
      by_cases h2 : x = src + k
      · subst h2
        rw [ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩]
        have : src + k - src = k := by omega
        rw [this]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]

/-- Build a `NatMap` equivalent to `runMap rs` (`runMapToNatMap_find?`). -/
def runMapToNatMap (rs : List IdRun) : Steps.NatMap Nat :=
  rs.foldr (fun r m => insertRun r.src r.dst r.len m) .empty

private theorem runMapToNatMap_find? : ∀ (rs : List IdRun) (x : Nat),
    (runMapToNatMap rs).find? x = runMap rs x
  | [], x => rfl
  | r :: rs, x => by
    simp only [runMapToNatMap, List.foldr_cons, runMap, List.findSome?_cons]
    rw [insertRun_find?]
    by_cases h : r.src ≤ x ∧ x < r.src + r.len
    · have hb : (r.src ≤ x && x < r.src + r.len) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h
      rw [ite_eq_left h, ite_eq_left hb]
    · have hb : (r.src ≤ x && x < r.src + r.len) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [ite_eq_right h, hb]
      exact runMapToNatMap_find? rs x

/-- Build a `NatMap` equivalent to `(ps.zip args).find? (·.1.1 == ·)` (`argMapOf_find?`). -/
def argMapOf (ps : List (Nat × Ty)) (args : List Operand) : Steps.NatMap Operand :=
  (ps.zip args).foldr (fun p m => m.insert p.1.1 p.2) .empty

private theorem argMapOf_aux : ∀ (l : List ((Nat × Ty) × Operand)) (x : Nat),
    (l.foldr (fun p m => m.insert p.1.1 p.2) Steps.NatMap.empty).find? x =
      (l.find? (·.1.1 == x)).map (·.2)
  | [], x => rfl
  | (p, a) :: rest, x => by
    simp only [List.foldr_cons, List.find?_cons, Steps.NatMap.find?_insert]
    by_cases h : x = p.1
    · subst h; simp
    · have hne : (p.1 == x) = false := beq_false_of_ne (Ne.symm h)
      simp only [ite_eq_right h, hne]
      exact argMapOf_aux rest x

private theorem argMapOf_find? (ps : List (Nat × Ty)) (args : List Operand) (x : Nat) :
    (argMapOf ps args).find? x = ((ps.zip args).find? (·.1.1 == x)).map (·.2) :=
  argMapOf_aux (ps.zip args) x

/-- Build a `NatMap` set equivalent to `ps.any (·.1 == ·)` (`paramSetOf_find?`). -/
def paramSetOf (ps : List (Nat × Ty)) : Steps.NatMap Unit :=
  ps.foldr (fun p m => m.insert p.1 ()) .empty

private theorem paramSetOf_find? : ∀ (ps : List (Nat × Ty)) (x : Nat),
    ((paramSetOf ps).find? x).isSome = ps.any (·.1 == x)
  | [], x => rfl
  | p :: ps, x => by
    simp only [paramSetOf, List.foldr_cons, List.any_cons, Steps.NatMap.find?_insert]
    by_cases h : x = p.1
    · subst h; simp
    · have hne : (p.1 == x) = false := beq_false_of_ne (Ne.symm h)
      simp only [ite_eq_right h, hne, Bool.false_or]
      exact paramSetOf_find? ps x

/-- Direct `runMap` using `Nat.ble`/`Nat.blt` without `Decidable` overhead (`runMapFast_eq`). -/
def runMapFast : List IdRun → Nat → Option Nat
  | [], _ => none
  | r :: rs, x =>
    if Nat.ble r.src x && Nat.blt x (r.src + r.len) then some (r.dst + (x - r.src))
    else runMapFast rs x

private theorem runMapFast_eq : ∀ (rs : List IdRun) (x : Nat), runMapFast rs x = runMap rs x
  | [], _ => rfl
  | r :: rs, x => by
    simp only [runMapFast, runMap, List.findSome?_cons]
    have hcond : (Nat.ble r.src x && Nat.blt x (r.src + r.len)) = (decide (r.src ≤ x) && decide (x < r.src + r.len)) := by
      have h1 : Nat.ble r.src x = decide (r.src ≤ x) := by
        cases h : Nat.ble r.src x with
        | true => exact (decide_eq_true (Nat.ble_eq.mp h)).symm
        | false => exact (decide_eq_false (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)).symm
      have h2 : Nat.blt x (r.src + r.len) = decide (x < r.src + r.len) := by
        cases h : Nat.blt x (r.src + r.len) with
        | true => exact (decide_eq_true (Nat.blt_eq.mp h)).symm
        | false => exact (decide_eq_false (fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h)).symm
      rw [h1, h2]
    rw [hcond]
    cases (decide (r.src ≤ x) && decide (x < r.src + r.len))
    · exact runMapFast_eq rs x
    · rfl

/-- Interval binary search tree over disjoint `IdRun`s for O(log #runs) lookup without expanding `len`. -/
inductive RunTree where
  | leaf
  | node (src hi dst : Nat) (lo right : RunTree)

/-- Look up `x` in an interval BST of disjoint `IdRun`s. -/
def RunTree.find? : RunTree → Nat → Option Nat
  | .leaf, _ => none
  | .node src hi dst l r, x =>
    if Nat.blt x src then l.find? x
    else if Nat.blt x hi then some (dst + (x - src))
    else r.find? x

/-- Insert an `IdRun` into a list sorted by `src`. -/
def RunTree.insertSorted (r : IdRun) : List IdRun → List IdRun
  | [] => [r]
  | a :: as => if Nat.ble r.src a.src then r :: a :: as else a :: insertSorted r as

/-- Sort `IdRun`s by `src`. -/
def RunTree.sortRuns : List IdRun → List IdRun
  | [] => []
  | r :: rs => insertSorted r (sortRuns rs)

/-- Check that a list of `IdRun`s is sorted with strictly disjoint source intervals (`r₁.src + r₁.len ≤ r₂.src`). -/
def RunTree.isDisjointSorted : List IdRun → Bool
  | [] => true
  | [_] => true
  | r₁ :: r₂ :: rs => Nat.ble (r₁.src + r₁.len) r₂.src && isDisjointSorted (r₂ :: rs)

/-- Build a balanced `RunTree` from the first `n` elements of a sorted disjoint list of `IdRun`s. -/
def RunTree.ofSortedAux : Nat → List IdRun → RunTree × List IdRun
  | 0, xs => (.leaf, xs)
  | n + 1, xs =>
    let half := n / 2
    let (l, rem) := ofSortedAux half xs
    match rem with
    | [] => (l, [])
    | r :: rest =>
      let (rt, rem2) := ofSortedAux (n - half) rest
      (.node r.src (r.src + r.len) r.dst l rt, rem2)

/-- Build an O(log #runs) lookup function equivalent to `runMap rs` (`RunTree.lookupOf_eq`). -/
def RunTree.lookupOf (rs : List IdRun) : Nat → Option Nat :=
  let n := rs.length
  if Nat.ble n 6 then runMapFast rs
  else
    let sorted := sortRuns rs
    if isDisjointSorted sorted then
      (ofSortedAux n sorted).1.find?
    else runMapFast rs

private theorem RunTree.mem_insertSorted (r : IdRun) :
    ∀ (xs : List IdRun) (a : IdRun), a ∈ insertSorted r xs ↔ a = r ∨ a ∈ xs
  | [], a => by simp [insertSorted]
  | b :: bs, a => by
    simp only [insertSorted]
    split
    · simp
    · simp only [List.mem_cons, mem_insertSorted r bs a]
      exact ⟨fun h => by rcases h with rfl | rfl | h <;> simp [*],
             fun h => by rcases h with rfl | rfl | h <;> simp [*]⟩

private theorem RunTree.mem_sortRuns : ∀ (rs : List IdRun) (a : IdRun), a ∈ sortRuns rs ↔ a ∈ rs
  | [], _ => Iff.rfl
  | r :: rs, a => by
    simp only [sortRuns, mem_insertSorted, mem_sortRuns rs a, List.mem_cons]

private theorem RunTree.isDisjointSorted_head_le :
    ∀ {r : IdRun} {xs : List IdRun}, isDisjointSorted (r :: xs) = true →
      ∀ y ∈ xs, r.src + r.len ≤ y.src
  | _, [], _, _, hm => nomatch hm
  | r, a :: as, h, y, hy => by
    simp only [isDisjointSorted, Bool.and_eq_true, Nat.ble_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · have h2 := isDisjointSorted_head_le h.2 y hy
      omega

private theorem RunTree.isDisjointSorted_append {xs ys : List IdRun}
    (h : isDisjointSorted (xs ++ ys) = true) :
    isDisjointSorted xs = true ∧ isDisjointSorted ys = true ∧
      ∀ a ∈ xs, ∀ b ∈ ys, a.src + a.len ≤ b.src := by
  induction xs with
  | nil => exact ⟨rfl, h, fun _ hm => nomatch hm⟩
  | cons a as ih =>
    cases as with
    | nil =>
      refine ⟨rfl, ?_, fun x hx b hb => ?_⟩
      · cases ys with
        | nil => rfl
        | cons y yt =>
          simp only [List.cons_append, List.nil_append, isDisjointSorted, Bool.and_eq_true] at h
          exact h.2
      · simp only [List.mem_singleton] at hx; subst hx
        exact isDisjointSorted_head_le h b hb
    | cons a2 rest =>
      simp only [List.cons_append, isDisjointSorted, Bool.and_eq_true, Nat.ble_eq] at h
      obtain ⟨h1, h2, h3⟩ := ih h.2
      refine ⟨by simp [isDisjointSorted, h.1, h1], h2, fun x hx b hb => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact isDisjointSorted_head_le h.2 b (List.mem_append_right _ hb) |> fun hle => by omega
      · exact h3 x hx b hb

private theorem RunTree.runMap_none_of_all_out {xs : List IdRun} {x : Nat}
    (h : ∀ r ∈ xs, ¬(r.src ≤ x ∧ x < r.src + r.len)) : runMap xs x = none := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    simp only [runMap, List.findSome?_cons]
    have hr : (decide (r.src ≤ x) && decide (x < r.src + r.len)) = false := by
      have hnot := h r (List.mem_cons_self ..)
      cases h1 : decide (r.src ≤ x) with
      | false => rfl
      | true =>
        cases h2 : decide (x < r.src + r.len) with
        | false => rfl
        | true => exact absurd ⟨decide_eq_true_eq.mp h1, decide_eq_true_eq.mp h2⟩ hnot
    rw [hr]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem RunTree.runMap_eq_some_of_mem_disj {xs : List IdRun} {r : IdRun} {x : Nat}
    (hmem : r ∈ xs) (hin : r.src ≤ x ∧ x < r.src + r.len)
    (huniq : ∀ y ∈ xs, y.src ≤ x ∧ x < y.src + y.len → y.dst + (x - y.src) = r.dst + (x - r.src)) :
    runMap xs x = some (r.dst + (x - r.src)) := by
  induction xs with
  | nil => cases hmem
  | cons a as ih =>
    simp only [runMap, List.findSome?_cons]
    by_cases ha : a.src ≤ x ∧ x < a.src + a.len
    · have hba : (decide (a.src ≤ x) && decide (x < a.src + a.len)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ha
      rw [hba]
      exact congrArg some (huniq a (List.mem_cons_self ..) ha)
    · have hba : (decide (a.src ≤ x) && decide (x < a.src + a.len)) = false := by
        cases h1 : decide (a.src ≤ x) with
        | false => rfl
        | true =>
          cases h2 : decide (x < a.src + a.len) with
          | false => rfl
          | true => exact absurd ⟨decide_eq_true_eq.mp h1, decide_eq_true_eq.mp h2⟩ ha
      rw [hba]
      rcases List.mem_cons.mp hmem with rfl | hm
      · exact absurd hin ha
      · exact ih hm fun y hy => huniq y (List.mem_cons_of_mem _ hy)

private theorem RunTree.runMap_sortRuns_of_disj {rs : List IdRun}
    (hd : isDisjointSorted (sortRuns rs) = true) (x : Nat) :
    runMap (sortRuns rs) x = runMap rs x := by
  have huniq : ∀ y ∈ sortRuns rs, ∀ z ∈ sortRuns rs,
      (y.src ≤ x ∧ x < y.src + y.len) → (z.src ≤ x ∧ x < z.src + z.len) → y = z := by
    suffices ∀ {l : List IdRun}, isDisjointSorted l = true →
        ∀ y ∈ l, ∀ z ∈ l, (y.src ≤ x ∧ x < y.src + y.len) → (z.src ≤ x ∧ x < z.src + z.len) → y = z from
      this hd
    intro l
    induction l with
    | nil => intro _ _ hm; cases hm
    | cons a as ih =>
      intro hda y hy z hz hyx hzx
      have hda2 : isDisjointSorted as = true := by
        cases as with | nil => rfl | cons _ _ => exact (Bool.and_eq_true .. |>.mp hda).2
      rcases List.mem_cons.mp hy with rfl | hy'
      · rcases List.mem_cons.mp hz with rfl | hz'
        · rfl
        · have hle := isDisjointSorted_head_le hda z hz'; omega
      · rcases List.mem_cons.mp hz with rfl | hz'
        · have hle := isDisjointSorted_head_le hda y hy'; omega
        · exact ih hda2 y hy' z hz' hyx hzx
  cases h : runMap rs x with
  | none =>
    refine runMap_none_of_all_out fun r hr hin => ?_
    have hm : r ∈ rs := (mem_sortRuns rs r).mp hr
    have hsome : ∃ v, runMap rs x = some v := by
      clear h huniq hd hr
      induction rs with
      | nil => cases hm
      | cons a as ih =>
        simp only [runMap, List.findSome?_cons]
        by_cases ha : (decide (a.src ≤ x) && decide (x < a.src + a.len)) = true
        · rw [ha]; exact ⟨_, rfl⟩
        · simp only [Bool.not_eq_true] at ha; rw [ha]
          rcases List.mem_cons.mp hm with rfl | hm'
          · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha; omega
          · exact ih hm'
    obtain ⟨v, hv⟩ := hsome
    rw [hv] at h; cases h
  | some v =>
    have hex : ∃ r ∈ rs, (r.src ≤ x ∧ x < r.src + r.len) ∧ r.dst + (x - r.src) = v := by
      clear huniq hd
      induction rs with
      | nil => cases h
      | cons a as ih =>
        simp only [runMap, List.findSome?_cons] at h
        cases ha : (decide (a.src ≤ x) && decide (x < a.src + a.len)) with
        | true =>
          rw [ha] at h; cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
          exact ⟨a, List.mem_cons_self .., ha, rfl⟩
        | false =>
          rw [ha] at h
          obtain ⟨r, hr, hin, heq⟩ := ih h
          exact ⟨r, List.mem_cons_of_mem _ hr, hin, heq⟩
    obtain ⟨r, hrm, hin, rfl⟩ := hex
    refine runMap_eq_some_of_mem_disj ((mem_sortRuns rs r).mpr hrm) hin fun y hy hyx => ?_
    rw [huniq y hy r ((mem_sortRuns rs r).mpr hrm) hyx hin]

private theorem RunTree.ofSortedAux_spec :
    ∀ (n : Nat) (xs : List IdRun),
      isDisjointSorted xs = true → n ≤ xs.length →
      let (t, rem) := ofSortedAux n xs
      rem = xs.drop n ∧ ∀ x, t.find? x = runMap (xs.take n) x
  | 0, xs, _, _ => by simp [ofSortedAux, RunTree.find?, runMap]
  | n + 1, xs, hdisj, hle => by
    simp only [ofSortedAux]
    have hhalf_le : n / 2 ≤ xs.length := by omega
    have ihL := ofSortedAux_spec (n / 2) xs hdisj hhalf_le
    cases hL : ofSortedAux (n / 2) xs with
    | mk l rem =>
      rw [hL] at ihL
      dsimp only at ihL
      obtain ⟨hrem, hfindL⟩ := ihL
      have hdrop_len : 0 < (xs.drop (n / 2)).length := by simp; omega
      cases hrem_eq : rem with
      | nil => rw [hrem] at hrem_eq; rw [hrem_eq] at hdrop_len; cases hdrop_len
      | cons r rest =>
        have hxs_split : xs = xs.take (n / 2) ++ r :: rest := by
          rw [← hrem_eq, hrem, List.take_append_drop]
        have hdisj_all : isDisjointSorted (xs.take (n / 2) ++ r :: rest) = true := hxs_split ▸ hdisj
        obtain ⟨_, hdisj_rr, hlt_lr⟩ := isDisjointSorted_append hdisj_all
        have hdisj_rest : isDisjointSorted rest = true := by
          cases rest with | nil => rfl | cons _ _ => exact (Bool.and_eq_true .. |>.mp hdisj_rr).2
        have hrest_len : n - n / 2 ≤ rest.length := by
          have hlen_split := congrArg List.length hxs_split
          simp only [List.length_append, List.length_cons, List.length_take_of_le hhalf_le] at hlen_split
          omega
        have ihR := ofSortedAux_spec (n - n / 2) rest hdisj_rest hrest_len
        cases hR : ofSortedAux (n - n / 2) rest with
        | mk rt rem2 =>
          rw [hR] at ihR
          dsimp only at ihR
          obtain ⟨hrem2, hfindR⟩ := ihR
          have hdrop_n : xs.drop (n + 1) = rest.drop (n - n / 2) :=
            (congrArg (List.drop (n + 1)) hxs_split).trans <| by
              rw [List.drop_append, List.length_take_of_le hhalf_le,
                  List.drop_eq_nil_of_le (by rw [List.length_take_of_le hhalf_le]; omega), List.nil_append]
              have : n + 1 - n / 2 = (n - n / 2) + 1 := by omega
              rw [this, List.drop_succ_cons]
          have htake_n : xs.take (n + 1) = xs.take (n / 2) ++ r :: rest.take (n - n / 2) :=
            (congrArg (List.take (n + 1)) hxs_split).trans <| by
              rw [List.take_append, List.length_take_of_le hhalf_le]
              have h1 : (xs.take (n / 2)).take (n + 1) = xs.take (n / 2) :=
                List.take_of_length_le (by rw [List.length_take_of_le hhalf_le]; omega)
              have h2 : n + 1 - n / 2 = (n - n / 2) + 1 := by omega
              rw [h1, h2, List.take_succ_cons]
          dsimp only
          rw [hR]
          dsimp only
          refine ⟨hrem2.trans hdrop_n.symm, fun x => ?_⟩
          rw [htake_n]
          simp only [RunTree.find?]
          have hrun_app : ∀ (as bs : List IdRun),
              runMap (as ++ bs) x = match runMap as x with | some v => some v | none => runMap bs x := by
            intro as bs
            induction as with
            | nil => rfl
            | cons a as' ih =>
              simp only [List.cons_append, runMap, List.findSome?_cons]
              cases (decide (a.src ≤ x) && decide (x < a.src + a.len))
              · exact ih
              · rfl
          rw [hrun_app]
          by_cases hx1 : x < r.src
          · have hb1 : Nat.blt x r.src = true := Nat.blt_eq.mpr hx1
            simp only [hb1, ↓reduceIte, hfindL x]
            cases hfl : runMap (xs.take (n / 2)) x with
            | some v => rfl
            | none =>
              symm
              refine runMap_none_of_all_out fun y hy => ?_
              rcases List.mem_cons.mp hy with rfl | hy
              · omega
              · have hle_y := isDisjointSorted_head_le hdisj_rr y (List.mem_of_mem_take hy)
                omega
          · have hb1 : Nat.blt x r.src = false := by
              cases h : Nat.blt x r.src with | false => rfl | true => exact absurd (Nat.blt_eq.mp h) hx1
            simp only [hb1, Bool.false_eq_true, ↓reduceIte]
            have hnoneL : runMap (xs.take (n / 2)) x = none :=
              runMap_none_of_all_out fun y hy => by
                have := hlt_lr y hy r (List.mem_cons_self ..); omega
            rw [hnoneL]
            simp only [runMap, List.findSome?_cons]
            by_cases hx2 : x < r.src + r.len
            · have hb2 : Nat.blt x (r.src + r.len) = true := Nat.blt_eq.mpr hx2
              have hbr : (decide (r.src ≤ x) && decide (x < r.src + r.len)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
              simp only [hb2, ↓reduceIte, hbr]
            · have hb2 : Nat.blt x (r.src + r.len) = false := by
                cases h : Nat.blt x (r.src + r.len) with | false => rfl | true => exact absurd (Nat.blt_eq.mp h) hx2
              have hbr : (decide (r.src ≤ x) && decide (x < r.src + r.len)) = false := by
                rw [decide_eq_false hx2, Bool.and_false]
              simp only [hb2, Bool.false_eq_true, ↓reduceIte, hbr, hfindR x]; rfl

private theorem RunTree.sortRuns_length : ∀ (rs : List IdRun), (sortRuns rs).length = rs.length
  | [] => rfl
  | r :: rs => by
    have ins_len : ∀ (a : IdRun) (xs : List IdRun), (insertSorted a xs).length = xs.length + 1 := by
      intro a xs
      induction xs with
      | nil => rfl
      | cons b bs ih =>
        simp only [insertSorted]
        split <;> simp [ih]
    simp only [sortRuns, ins_len, sortRuns_length rs, List.length_cons]

theorem RunTree.lookupOf_eq (rs : List IdRun) (x : Nat) :
    RunTree.lookupOf rs x = runMap rs x := by
  unfold lookupOf
  dsimp only
  split
  · exact runMapFast_eq rs x
  · split
    · rename_i hdisj
      have hspec := ofSortedAux_spec rs.length (sortRuns rs) hdisj (by rw [sortRuns_length]; exact Nat.le_refl _)
      cases hpair : ofSortedAux rs.length (sortRuns rs) with
      | mk t rem =>
        rw [hpair] at hspec
        dsimp only at hspec ⊢
        rw [hspec.2 x, List.take_of_length_le (by rw [sortRuns_length]; exact Nat.le_refl _)]
        exact runMap_sortRuns_of_disj hdisj x
    · exact runMapFast_eq rs x

/-- `NatMap`- and `RunTree`-backed `sigma`. -/
def sigmaRun (am : Steps.NatMap Operand) (valL : Nat → Option Nat) : Operand → Operand
  | .var x => match am.find? x with
    | some a => a
    | none => .var ((valL x).getD x)
  | o => o

private theorem sigmaRun_eq (ps : List (Nat × Ty)) (args : List Operand) (vals : List IdRun) :
    sigmaRun (argMapOf ps args) (RunTree.lookupOf vals) = sigma ps args vals := by
  funext o
  cases o with
  | imm w v => rfl
  | var x =>
    simp only [sigmaRun, sigma, argMapOf_find?, RunTree.lookupOf_eq]
    cases (ps.zip args).find? (·.1.1 == x) <;> rfl

/-- `NatMap`-backed `sigma`. -/
def sigmaFast (am : Steps.NatMap Operand) (vm : Steps.NatMap Nat) : Operand → Operand
  | .var x => match am.find? x with
    | some a => a
    | none => .var ((vm.find? x).getD x)
  | o => o

private theorem sigmaFast_eq (ps : List (Nat × Ty)) (args : List Operand) (vals : List IdRun) :
    sigmaFast (argMapOf ps args) (runMapToNatMap vals) = sigma ps args vals := by
  funext o
  cases o with
  | imm w v => rfl
  | var x =>
    simp only [sigmaFast, sigma, argMapOf_find?, runMapToNatMap_find?]
    cases (ps.zip args).find? (·.1.1 == x) <;> rfl

/-- `NatMap`-backed `subst` avoiding per-operand `rs.zip res` list allocation. -/
def substFast (rs : List (Nat × Ty)) (res : List Operand) : Operand → Operand :=
  match rs, res with
  | [], _ => id
  | [(r, _)], [o] => fun
    | .var x => if x == r then o else .var x
    | op => op
  | _, _ =>
    let sm := argMapOf rs res
    fun
      | .var x => (sm.find? x).getD (.var x)
      | op => op

private theorem substFast_eq (rs : List (Nat × Ty)) (res : List Operand) :
    substFast rs res = subst rs res := by
  funext o
  cases rs with
  | nil =>
    cases o <;> rfl
  | cons p ps =>
    cases ps with
    | nil =>
      cases res with
      | nil => cases o <;> simp [substFast, subst, argMapOf]
      | cons a as =>
        cases as with
        | nil =>
          cases o with
          | imm _ _ => rfl
          | var x =>
            simp only [substFast, subst, List.zip_cons_cons, List.zip_nil_right, List.find?_cons, List.find?_nil]
            by_cases h : x = p.1
            · subst h; simp
            · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
        | cons _ _ =>
          cases o with
          | imm _ _ => rfl
          | var x =>
            simp only [substFast, subst, argMapOf_find?]
            cases ((p :: []).zip (a :: _ :: _)).find? (·.1.1 == x) <;> rfl
    | cons _ _ =>
      cases o with
      | imm _ _ => rfl
      | var x =>
        simp only [substFast, subst, argMapOf_find?]
        cases ((p :: _ :: _).zip res).find? (·.1.1 == x) <;> rfl

/-- `NatMap`-backed `known`. -/
def knownFast (pset : Steps.NatMap Unit) (vm : Steps.NatMap Nat) : Operand → Bool
  | .var x => (pset.find? x).isSome || (vm.find? x).isSome
  | _ => true

/-- `NatMap`-backed `defOk`. -/
def defOkFast (pset : Steps.NatMap Unit) (vm : Steps.NatMap Nat) (d : Nat) : Bool :=
  (vm.find? d).isSome && !(pset.find? d).isSome

/-- `NatMap`-backed `copyOk`. -/
def copyOkFast (pset : Steps.NatMap Unit) (vm bm : Steps.NatMap Nat) (cont : Option Nat)
    (returns : List Nat) (B : HBlock) : Bool :=
  B.phis.all (fun φ => defOkFast pset vm φ.dst && φ.incoming.all fun q => knownFast pset vm q.1 && (bm.find? q.2).isSome) &&
  B.body.all (fun s => s.dsts.all (defOkFast pset vm ·.1) && s.inst.ops.all (knownFast pset vm)) &&
  B.term.ops.all (knownFast pset vm) && B.term.succs.all (fun p => (bm.find? p).isSome) &&
  match B.term with
  | .base (.ret _) => cont.isSome && returns.contains B.id
  | _ => true

private theorem copyOkFast_eq (ps : List (Nat × Ty)) (vals blks : List IdRun) (cont : Option Nat)
    (returns : List Nat) (B : HBlock) :
    copyOkFast (paramSetOf ps) (runMapToNatMap vals) (runMapToNatMap blks) cont returns B =
      copyOk ps vals blks cont returns B := by
  have hk : knownFast (paramSetOf ps) (runMapToNatMap vals) = known ps vals := by
    funext o; cases o <;> simp [knownFast, known, paramSetOf_find?, runMapToNatMap_find?]
  have hd : defOkFast (paramSetOf ps) (runMapToNatMap vals) = defOk ps vals := by
    funext d; simp [defOkFast, defOk, paramSetOf_find?, runMapToNatMap_find?]
  simp only [copyOkFast, copyOk, hk, hd, runMapToNatMap_find?]

/-- `NatMap`-backed `fixBlockF` using `substFast` (precomputed once per site). -/
def fixBlockFast (rs : List (Nat × Ty)) (sub : Operand → Operand) (b c : Nat) (succs : List Nat) (B : HBlock) : HBlock :=
  if rs.isEmpty then
    if succs.contains B.id then { B with phis := B.phis.map (retarget b c) } else B
  else fixBlock sub b c succs B

private theorem fixBlockFast_eq (rs : List (Nat × Ty)) (res : List Operand) (b c : Nat) (succs : List Nat) :
    fixBlockFast rs (substFast rs res) b c succs = fixBlockF rs res b c succs := by
  funext B
  simp only [fixBlockFast, fixBlockF, substFast_eq]

/-- Strict boolean check that an operand's variable id (if any) is `< lim`. -/
def opLt (lim : Nat) : Operand → Bool
  | .var x => Nat.blt x lim
  | .imm _ _ => true

/-- Strict boolean check that every value id in `f` is `< lim` (`nextValFast_le_iff`).
    Avoids call-by-name `foldl max` thunk blowup in the Lean kernel (15x faster than `nextValFast`). -/
def allValLt (f : HFunc) (lim : Nat) : Bool :=
  f.params.all (fun p => Nat.blt p.1 lim) &&
  f.blocks.all fun b =>
    b.phis.all (fun φ => Nat.blt φ.dst lim && φ.incoming.all (fun q => opLt lim q.1)) &&
    b.body.all (fun s => s.dsts.all (fun d => Nat.blt d.1 lim) && s.inst.ops.all (opLt lim)) &&
    b.term.ops.all (opLt lim)

/-- Strict boolean check that every block label in `f` is `< lim` (`nextBlockFast_le_iff`).
    Avoids call-by-name `foldl max` thunk blowup in the Lean kernel (20x faster than `nextBlockFast`). -/
def allBlkLt (f : HFunc) (lim : Nat) : Bool :=
  f.blocks.all fun b =>
    Nat.blt b.id lim &&
    b.term.succs.all (fun t => Nat.blt t lim) &&
    b.phis.all fun φ => φ.incoming.all fun q => Nat.blt q.2 lim

/-- Single-pass fused freshness check: checks every value id in `f` is `< vLim` (when `some`)
    and every block id in `f` is `< bLim` in one traversal of `f.blocks`. -/
def allFreshIds (f : HFunc) (vLim : Option Nat) (bLim : Nat) : Bool :=
  match vLim with
  | none => allBlkLt f bLim
  | some vl =>
    f.params.all (fun p => Nat.blt p.1 vl) &&
    f.blocks.all fun b =>
      Nat.blt b.id bLim &&
      b.term.succs.all (fun t => Nat.blt t bLim) &&
      b.phis.all (fun φ => Nat.blt φ.dst vl && φ.incoming.all (fun q => opLt vl q.1 && Nat.blt q.2 bLim)) &&
      b.body.all (fun s => s.dsts.all (fun d => Nat.blt d.1 vl) && s.inst.ops.all (opLt vl)) &&
      b.term.ops.all (opLt vl)

private theorem foldl_max_succ_le {α : Type} (key : α → Nat) :
    ∀ (xs : List α) (m lim : Nat),
      xs.foldl (fun a x => max a (key x + 1)) m ≤ lim ↔ m ≤ lim ∧ xs.all (fun x => Nat.blt (key x) lim) = true
  | [], m, lim => by simp
  | x :: xs, m, lim => by
    simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true, Nat.blt_eq]
    rw [foldl_max_succ_le key xs]
    simp only [Nat.max_le, Nat.succ_le_iff, and_assoc]

private theorem foldl_maxOpId_le :
    ∀ (os : List Operand) (m lim : Nat),
      os.foldl maxOpId m ≤ lim ↔ m ≤ lim ∧ os.all (opLt lim) = true
  | [], m, lim => by simp
  | o :: os, m, lim => by
    simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true]
    rw [foldl_maxOpId_le os]
    cases o with
    | imm _ _ => simp [maxOpId, opLt]
    | var x =>
      simp only [maxOpId, opLt, Nat.blt_eq, Nat.max_le, Nat.succ_le_iff, and_assoc]

private theorem foldl_maxOpId_pair_le :
    ∀ (qs : List (Operand × Nat)) (m lim : Nat),
      qs.foldl (fun m q => maxOpId m q.1) m ≤ lim ↔ m ≤ lim ∧ qs.all (fun q => opLt lim q.1) = true
  | [], m, lim => by simp
  | q :: qs, m, lim => by
    simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true]
    rw [foldl_maxOpId_pair_le qs]
    cases q.1 with
    | imm _ _ => simp [maxOpId, opLt]
    | var x =>
      simp only [maxOpId, opLt, Nat.blt_eq, Nat.max_le, Nat.succ_le_iff, and_assoc]

private theorem foldl_phis_val_le :
    ∀ (ps : List Phi) (m lim : Nat),
      ps.foldl (fun m φ => φ.incoming.foldl (fun m q => maxOpId m q.1) (max m (φ.dst + 1))) m ≤ lim ↔
        m ≤ lim ∧ ps.all (fun φ => Nat.blt φ.dst lim && φ.incoming.all (fun q => opLt lim q.1)) = true
  | [], m, lim => by simp
  | φ :: ps, m, lim => by
    simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true, Nat.blt_eq]
    rw [foldl_phis_val_le ps, foldl_maxOpId_pair_le]
    simp only [Nat.max_le, Nat.succ_le_iff, and_assoc]

private theorem foldl_body_val_le :
    ∀ (ss : List HStmt) (m lim : Nat),
      ss.foldl (fun m s => s.inst.ops.foldl maxOpId (s.dsts.foldl (fun m d => max m (d.1 + 1)) m)) m ≤ lim ↔
        m ≤ lim ∧ ss.all (fun s => s.dsts.all (fun d => Nat.blt d.1 lim) && s.inst.ops.all (opLt lim)) = true
  | [], m, lim => by simp
  | s :: ss, m, lim => by
    simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true]
    rw [foldl_body_val_le ss, foldl_maxOpId_le, foldl_max_succ_le (fun d : Nat × Ty => d.1)]
    simp only [and_assoc]

private theorem foldl_blocks_val_le :
    ∀ (bs : List HBlock) (m lim : Nat),
      bs.foldl (fun m b =>
        let m := b.phis.foldl (fun m φ => φ.incoming.foldl (fun m q => maxOpId m q.1) (max m (φ.dst + 1))) m
        let m := b.body.foldl (fun m s =>
          let m := s.dsts.foldl (fun m d => max m (d.1 + 1)) m
          s.inst.ops.foldl maxOpId m) m
        b.term.ops.foldl maxOpId m) m ≤ lim ↔
      m ≤ lim ∧ bs.all (fun b =>
        b.phis.all (fun φ => Nat.blt φ.dst lim && φ.incoming.all (fun q => opLt lim q.1)) &&
        b.body.all (fun s => s.dsts.all (fun d => Nat.blt d.1 lim) && s.inst.ops.all (opLt lim)) &&
        b.term.ops.all (opLt lim)) = true
  | [], m, lim => by simp
  | b :: bs, m, lim => by
    simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true]
    rw [foldl_blocks_val_le bs, foldl_maxOpId_le, foldl_body_val_le, foldl_phis_val_le]
    simp only [and_assoc]

private theorem nextValFast_le_iff (f : HFunc) (lim : Nat) :
    nextValFast f ≤ lim ↔ allValLt f lim = true := by
  unfold nextValFast allValLt
  rw [foldl_blocks_val_le, foldl_max_succ_le (fun p : Nat × Ty => p.1)]
  simp only [Nat.zero_le, true_and, Bool.and_eq_true]

private theorem foldl_phis_blk_le :
    ∀ (ps : List Phi) (m lim : Nat),
      ps.foldl (fun m φ => φ.incoming.foldl (fun m q => max m (q.2 + 1)) m) m ≤ lim ↔
        m ≤ lim ∧ ps.all (fun φ => φ.incoming.all (fun q => Nat.blt q.2 lim)) = true
  | [], m, lim => by simp
  | φ :: ps, m, lim => by
    simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true]
    rw [foldl_phis_blk_le ps, foldl_max_succ_le (fun q : Operand × Nat => q.2)]
    simp only [and_assoc]

private theorem foldl_blocks_blk_le :
    ∀ (bs : List HBlock) (m lim : Nat),
      bs.foldl (fun m b =>
        let m := max m (b.id + 1)
        let m := b.term.succs.foldl (fun m t => max m (t + 1)) m
        b.phis.foldl (fun m φ => φ.incoming.foldl (fun m q => max m (q.2 + 1)) m) m) m ≤ lim ↔
      m ≤ lim ∧ bs.all (fun b =>
        Nat.blt b.id lim &&
        b.term.succs.all (fun t => Nat.blt t lim) &&
        b.phis.all (fun φ => φ.incoming.all (fun q => Nat.blt q.2 lim))) = true
  | [], m, lim => by simp
  | b :: bs, m, lim => by
    simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true, Nat.blt_eq]
    rw [foldl_blocks_blk_le bs, foldl_phis_blk_le, foldl_max_succ_le (fun t : Nat => t)]
    simp only [Nat.max_le, Nat.succ_le_iff, and_assoc]

private theorem nextBlockFast_le_iff (f : HFunc) (lim : Nat) :
    nextBlockFast f ≤ lim ↔ allBlkLt f lim = true := by
  unfold nextBlockFast allBlkLt
  rw [foldl_blocks_blk_le]
  simp only [Nat.zero_le, true_and]

private theorem allFreshIds_spec {f : HFunc} {vLim : Option Nat} {bLim : Nat}
    (h : allFreshIds f vLim bLim = true) :
    (∀ vl, vLim = some vl → nextValFast f ≤ vl) ∧ nextBlockFast f ≤ bLim := by
  cases vLim with
  | none =>
    exact ⟨(fun _ heq => nomatch heq), (nextBlockFast_le_iff f bLim).mpr h⟩
  | some vl =>
    unfold allFreshIds at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨fun vl' heq => ?_, (nextBlockFast_le_iff f bLim).mpr ?_⟩
    · cases heq
      apply (nextValFast_le_iff f vl).mpr
      unfold allValLt
      simp only [Bool.and_eq_true, List.all_eq_true]
      refine ⟨h.1, fun b hb => ?_⟩
      have hb' := h.2 b hb
      exact ⟨⟨fun φ hφ => ⟨(hb'.1.1.2 φ hφ).1, fun q hq => ((hb'.1.1.2 φ hφ).2 q hq).1⟩,
        hb'.1.2⟩, hb'.2⟩
    · unfold allBlkLt
      simp only [List.all_eq_true, Bool.and_eq_true]
      intro b hb
      have hb' := h.2 b hb
      exact ⟨⟨hb'.1.1.1.1, hb'.1.1.1.2⟩, fun φ hφ q hq => ((hb'.1.1.2 φ hφ).2 q hq).2⟩

private theorem runsFresh_of_zero {lo : Nat} : ∀ {rs : List IdRun},
    runsFresh 0 rs = true → (∀ r, rs.head? = some r → lo ≤ r.dst) → runsFresh lo rs = true
  | [], _, _ => rfl
  | r :: rs, h, hle => by
    simp only [runsFresh, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨hle r rfl, h.2⟩

/-- `List.mapM` specialized to `Option` (no typeclass overhead in the kernel). -/
def mapOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: as => match f a with
    | none => none
    | some b => match mapOpt f as with
      | none => none
      | some bs => some (b :: bs)

private theorem mapOpt_eq {α β : Type} {f : α → Option β} {p : α → Bool} {g : α → β}
    (h : ∀ a, f a = if p a then some (g a) else none) :
    ∀ (l : List α), mapOpt f l = if l.all p then some (l.map g) else none
  | [] => rfl
  | a :: as => by
    simp only [mapOpt, h a, List.all_cons, List.map_cons]
    cases p a with
    | false => rfl
    | true =>
      simp only [Bool.true_and, mapOpt_eq h as]
      cases as.all p <;> rfl

/-- Check and copy an operand in one pass: returns `some (σ o)` iff `known` holds. -/
def copyOpChecked (argM : Steps.NatMap Operand) (valL : Nat → Option Nat) : Operand → Option Operand
  | .var x => match argM.find? x with
    | some a => some a
    | none => match valL x with
      | some x' => some (.var x')
      | none => none
  | o => some o

/-- Check and copy an aggregate argument in one pass. -/
def copyAggArgChecked (argM : Steps.NatMap Operand) (valL : Nat → Option Nat) : AggArg → Option AggArg
  | .op o => match copyOpChecked argM valL o with | some o' => some (.op o') | none => none
  | .zero t => some (.zero t)

/-- Check and copy a base `Inst` in one pass. -/
def copyInstChecked (argM : Steps.NatMap Operand) (valL : Nat → Option Nat) : Inst → Option Inst
  | .bin op a b => match copyOpChecked argM valL a, copyOpChecked argM valL b with
    | some a', some b' => some (.bin op a' b') | _, _ => none
  | .cmp op a b => match copyOpChecked argM valL a, copyOpChecked argM valL b with
    | some a', some b' => some (.cmp op a' b') | _, _ => none
  | .isZero a => match copyOpChecked argM valL a with | some a' => some (.isZero a') | none => none
  | .not a => match copyOpChecked argM valL a with | some a' => some (.not a') | none => none
  | .neg a => match copyOpChecked argM valL a with | some a' => some (.neg a') | none => none
  | .clz a => match copyOpChecked argM valL a with | some a' => some (.clz a') | none => none
  | .ctz a => match copyOpChecked argM valL a with | some a' => some (.ctz a') | none => none
  | .ovf op a b => match copyOpChecked argM valL a, copyOpChecked argM valL b with
    | some a', some b' => some (.ovf op a' b') | _, _ => none
  | .sat op a b ty => match copyOpChecked argM valL a, copyOpChecked argM valL b with
    | some a', some b' => some (.sat op a' b' ty) | _, _ => none
  | .cast op a ty => match copyOpChecked argM valL a with | some a' => some (.cast op a' ty) | none => none
  | .select c a b => match copyOpChecked argM valL c, copyOpChecked argM valL a, copyOpChecked argM valL b with
    | some c', some a', some b' => some (.select c' a' b') | _, _, _ => none
  | .evm op args => match mapOpt (copyOpChecked argM valL) args with
    | some args' => some (.evm op args') | none => none
  | .mload a ty => match copyOpChecked argM valL a with | some a' => some (.mload a' ty) | none => none
  | .mstore a v ty => match copyOpChecked argM valL a, copyOpChecked argM valL v with
    | some a', some v' => some (.mstore a' v' ty) | _, _ => none
  | .memzero d l => match copyOpChecked argM valL d, copyOpChecked argM valL l with
    | some d', some l' => some (.memzero d' l') | _, _ => none
  | .malloc s => match copyOpChecked argM valL s with | some s' => some (.malloc s') | none => none
  | .alloca ty => some (.alloca ty)
  | .symAddr s => some (.symAddr s)
  | .symSize s => some (.symSize s)
  | .funcPtr f => some (.funcPtr f)
  | .blackBox a => match copyOpChecked argM valL a with | some a' => some (.blackBox a') | none => none
  | .insertValue a i v => match copyOpChecked argM valL a, copyOpChecked argM valL i, copyOpChecked argM valL v with
    | some a', some i', some v' => some (.insertValue a' i' v') | _, _, _ => none
  | .extractValue a i => match copyOpChecked argM valL a, copyOpChecked argM valL i with
    | some a', some i' => some (.extractValue a' i') | _, _ => none
  | .keccakWords ws => match mapOpt (copyOpChecked argM valL) ws with
    | some ws' => some (.keccakWords ws') | none => none
  | .call f args => match mapOpt (copyOpChecked argM valL) args with
    | some args' => some (.call f args') | none => none

/-- Check and copy an `HInst` in one pass. -/
def copyHInstChecked (argM : Steps.NatMap Operand) (valL : Nat → Option Nat) : HInst → Option HInst
  | .base i => match copyInstChecked argM valL i with | some i' => some (.base i') | none => none
  | .gep ty b idxs => match copyOpChecked argM valL b, mapOpt (copyOpChecked argM valL) idxs with
    | some b', some idxs' => some (.gep ty b' idxs') | _, _ => none
  | .mloadBytes a l => match copyOpChecked argM valL a, copyOpChecked argM valL l with
    | some a', some l' => some (.mloadBytes a' l') | _, _ => none
  | .truncNuw a ty => match copyOpChecked argM valL a with | some a' => some (.truncNuw a' ty) | none => none
  | .aggMake ty args => match mapOpt (copyAggArgChecked argM valL) args with
    | some args' => some (.aggMake ty args') | none => none
  | .extractConst agg k => match copyOpChecked argM valL agg with | some a' => some (.extractConst a' k) | none => none
  | .enumMake name variant args => match mapOpt (copyAggArgChecked argM valL) args with
    | some args' => some (.enumMake name variant args') | none => none
  | .enumTag a => match copyOpChecked argM valL a with | some a' => some (.enumTag a') | none => none
  | .enumIsVariant a variant => match copyOpChecked argM valL a with | some a' => some (.enumIsVariant a' variant) | none => none
  | .enumAssertVariant a variant => match copyOpChecked argM valL a with | some a' => some (.enumAssertVariant a' variant) | none => none
  | .enumExtract a variant idx => match copyOpChecked argM valL a with | some a' => some (.enumExtract a' variant idx) | none => none
  | .enumGetTag name o => match copyOpChecked argM valL o with | some o' => some (.enumGetTag name o') | none => none
  | .enumAssertVariantRef name o variant => match copyOpChecked argM valL o with | some o' => some (.enumAssertVariantRef name o' variant) | none => none
  | .enumProj name o variant idx => match copyOpChecked argM valL o with | some o' => some (.enumProj name o' variant idx) | none => none
  | .divOvf op a b => match copyOpChecked argM valL a, copyOpChecked argM valL b with
    | some a', some b' => some (.divOvf op a' b') | _, _ => none
  | .bswap a => match copyOpChecked argM valL a with | some a' => some (.bswap a') | none => none
  | .objAlloc ty => some (.objAlloc ty)
  | .objProj ty b idxs => match copyOpChecked argM valL b, mapOpt (copyOpChecked argM valL) idxs with
    | some b', some idxs' => some (.objProj ty b' idxs') | _, _ => none
  | .objIndex ty b i => match copyOpChecked argM valL b, copyOpChecked argM valL i with
    | some b', some i' => some (.objIndex ty b' i') | _, _ => none
  | .objLoad ty o => match copyOpChecked argM valL o with | some o' => some (.objLoad ty o') | none => none
  | .objStore ty o v => match copyOpChecked argM valL o, copyOpChecked argM valL v with
    | some o', some v' => some (.objStore ty o' v') | _, _ => none
  | .objStoreV ty o v => match copyOpChecked argM valL o, copyOpChecked argM valL v with
    | some o', some v' => some (.objStoreV ty o' v') | _, _ => none
  | .objMaterializeStack ty o => match copyOpChecked argM valL o with | some o' => some (.objMaterializeStack ty o') | none => none
  | .constRef ty n => some (.constRef ty n)
  | .constProj ty b idxs => match copyOpChecked argM valL b, mapOpt (copyOpChecked argM valL) idxs with
    | some b', some idxs' => some (.constProj ty b' idxs') | _, _ => none
  | .constIndex ty b i => match copyOpChecked argM valL b, copyOpChecked argM valL i with
    | some b', some i' => some (.constIndex ty b' i') | _, _ => none
  | .constLoad ty r => match copyOpChecked argM valL r with | some r' => some (.constLoad ty r') | none => none

/-- Check and copy a terminator in one pass, fusing `copyOk` and `copyTerm`. -/
def copyTermChecked (argM : Steps.NatMap Operand) (valL blkL : Nat → Option Nat)
    (cont : Option Nat) (returns : List Nat) (c bid : Nat) : HTerm → Option HTerm
  | .base (.jump d) => match blkL d with | some d' => some (.base (.jump d')) | none => none
  | .base (.br cond nz z) => match copyOpChecked argM valL cond, blkL nz, blkL z with
    | some cond', some nz', some z' => some (.base (.br cond' nz' z')) | _, _, _ => none
  | .base (.brTable sc d cs) =>
    let dOpt : Option (Option Nat) := match d with
      | none => some none
      | some d0 => match blkL d0 with | some d' => some (some d') | none => none
    match copyOpChecked argM valL sc, dOpt,
        mapOpt (fun p => match copyOpChecked argM valL p.1, blkL p.2 with
          | some o', some b' => some (o', b') | _, _ => none) cs with
    | some sc', some d', some cs' => some (.base (.brTable sc' d' cs'))
    | _, _, _ => none
  | .base (.ret os) =>
    if cont.isSome && returns.contains bid && os.all (fun o => (copyOpChecked argM valL o).isSome) then
      some (.base (.jump c))
    else none
  | .base (.evmReturn a l) => match copyOpChecked argM valL a, copyOpChecked argM valL l with
    | some a', some l' => some (.base (.evmReturn a' l')) | _, _ => none
  | .base (.evmRevert a l) => match copyOpChecked argM valL a, copyOpChecked argM valL l with
    | some a', some l' => some (.base (.evmRevert a' l')) | _, _ => none
  | .base (.evmSelfDestruct a) => match copyOpChecked argM valL a with
    | some a' => some (.base (.evmSelfDestruct a')) | none => none
  | .base .evmStop => some (.base .evmStop)
  | .base .evmInvalid => some (.base .evmInvalid)
  | .base .unreachable => some (.base .unreachable)
  | .returnCode o l => match copyOpChecked argM valL o, copyOpChecked argM valL l with
    | some o', some l' => some (.returnCode o' l') | _, _ => none
  | .revertWord s w => match copyOpChecked argM valL s, copyOpChecked argM valL w with
    | some s', some w' => some (.revertWord s' w') | _, _ => none
  | .returnWord w => match copyOpChecked argM valL w with
    | some w' => some (.returnWord w') | none => none
  | .revertBareWord w => match copyOpChecked argM valL w with
    | some w' => some (.revertBareWord w') | none => none

/-- Check and copy a callee block in a single pass, fusing `copyOk` and `copyBlock` (`copyBlockChecked_eq`). -/
def copyBlockChecked (argM : Steps.NatMap Operand) (valL blkL : Nat → Option Nat)
    (cont : Option Nat) (returns : List Nat) (c id : Nat) (B : HBlock) : Option HBlock :=
  match mapOpt (fun φ =>
      if (argM.find? φ.dst).isSome then none
      else match valL φ.dst with
        | none => none
        | some dst' => match mapOpt (fun q => match copyOpChecked argM valL q.1, blkL q.2 with
            | some o', some b' => some (o', b') | _, _ => none) φ.incoming with
          | none => none
          | some inc' => some ⟨dst', φ.ty, inc'⟩) B.phis with
  | none => none
  | some phis' =>
    match mapOpt (fun s =>
      match mapOpt (fun d =>
          if (argM.find? d.1).isSome then none
          else match valL d.1 with
            | some d' => some (d', d.2)
            | none => none) s.dsts, copyHInstChecked argM valL s.inst with
      | some dsts', some inst' => some ⟨dsts', inst'⟩
      | _, _ => none) B.body with
    | none => none
    | some body' =>
      match copyTermChecked argM valL blkL cont returns c B.id B.term with
      | none => none
      | some term' => some ⟨id, phis', body', term'⟩

private theorem argMapOf_isSome_eq : ∀ {ps : List (Nat × Ty)} {args : List Operand},
    args.length = ps.length → ∀ x, ((argMapOf ps args).find? x).isSome = ps.any (·.1 == x)
  | [], [], _, x => by simp [argMapOf]
  | p :: ps, a :: args, hlen, x => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [argMapOf_find?, List.zip_cons_cons, List.find?_cons, List.any_cons]
    cases hb : (p.1 == x) with
    | true => rfl
    | false =>
      have ih := argMapOf_isSome_eq hlen x
      simp only [argMapOf_find?] at ih
      exact ih

private theorem copyOpChecked_eq {ps : List (Nat × Ty)} {args : List Operand} {vals : List IdRun}
    (hlen : args.length = ps.length) (o : Operand) :
    copyOpChecked (argMapOf ps args) (RunTree.lookupOf vals) o =
      if known ps vals o then some (sigma ps args vals o) else none := by
  cases o with
  | imm _ _ => rfl
  | var x =>
    simp only [copyOpChecked, known, sigma, RunTree.lookupOf_eq]
    have his := argMapOf_isSome_eq hlen x
    rw [argMapOf_find?] at his ⊢
    cases hf : (ps.zip args).find? (·.1.1 == x) with
    | none =>
      rw [hf] at his
      have hps : ps.any (·.1 == x) = false := by simpa using his.symm
      simp only [hps, Bool.false_or, Option.map_none]
      cases runMap vals x <;> rfl
    | some p =>
      rw [hf] at his
      have hps : ps.any (·.1 == x) = true := by simpa using his.symm
      simp only [hps, Bool.true_or, ↓reduceIte, Option.map_some]

private theorem copyAggArgChecked_eq {ps : List (Nat × Ty)} {args : List Operand} {vals : List IdRun}
    (hlen : args.length = ps.length) (a : AggArg) :
    copyAggArgChecked (argMapOf ps args) (RunTree.lookupOf vals) a =
      if (match a.operand? with | some o => known ps vals o | none => true) then
        some (a.mapOp (sigma ps args vals))
      else none := by
  cases a with
  | zero _ => rfl
  | op o =>
    simp only [copyAggArgChecked, copyOpChecked_eq hlen, AggArg.operand?, AggArg.mapOp]
    rcases Bool.eq_false_or_eq_true (known ps vals o) with h | h <;> simp [h]

private theorem copyInstChecked_eq {ps : List (Nat × Ty)} {args : List Operand} {vals : List IdRun}
    (hlen : args.length = ps.length) (i : Inst) :
    copyInstChecked (argMapOf ps args) (RunTree.lookupOf vals) i =
      if i.args.all (known ps vals) then some (i.mapOps (sigma ps args vals)) else none := by
  cases i with
  | isZero a | not a | neg a | clz a | ctz a | cast _ a _ | mload a _ | malloc a | blackBox a =>
    simp only [copyInstChecked, Inst.args, Inst.mapOps, copyOpChecked_eq hlen,
      List.all_cons, List.all_nil, Bool.and_true]
    rcases Bool.eq_false_or_eq_true (known ps vals a) with h | h <;> simp [h]
  | bin _ a b | cmp _ a b | ovf _ a b | sat _ a b _ | mstore a b _ | memzero a b | extractValue a b =>
    simp only [copyInstChecked, Inst.args, Inst.mapOps, copyOpChecked_eq hlen,
      List.all_cons, List.all_nil, Bool.and_true]
    rcases Bool.eq_false_or_eq_true (known ps vals a) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (known ps vals b) with hb | hb <;> simp [ha, hb]
  | select a b c | insertValue a b c =>
    simp only [copyInstChecked, Inst.args, Inst.mapOps, copyOpChecked_eq hlen,
      List.all_cons, List.all_nil, Bool.and_true]
    rcases Bool.eq_false_or_eq_true (known ps vals a) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (known ps vals b) with hb | hb <;>
      rcases Bool.eq_false_or_eq_true (known ps vals c) with hc | hc <;> simp [ha, hb, hc]
  | evm _ xs | keccakWords xs | call _ xs =>
    simp only [copyInstChecked, Inst.args, Inst.mapOps, mapOpt_eq (copyOpChecked_eq hlen)]
    rcases Bool.eq_false_or_eq_true (xs.all (known ps vals)) with h | h <;> simp [h]
  | alloca _ | symAddr _ | symSize _ | funcPtr _ => rfl

private theorem copyHInstChecked_eq {ps : List (Nat × Ty)} {args : List Operand} {vals : List IdRun}
    (hlen : args.length = ps.length) (i : HInst) :
    copyHInstChecked (argMapOf ps args) (RunTree.lookupOf vals) i =
      if i.ops.all (known ps vals) then some (i.mapOps (sigma ps args vals)) else none := by
  have hall_fm : ∀ (xs : List AggArg),
      (xs.filterMap AggArg.operand?).all (known ps vals) =
        xs.all (fun a => match a.operand? with | some o => known ps vals o | none => true) := by
    intro xs; induction xs with
    | nil => rfl
    | cons a as ih =>
      cases a with
      | zero _ => simp only [List.filterMap_cons, AggArg.operand?, List.all_cons, Bool.true_and, ih]
      | op o => simp only [List.filterMap_cons, AggArg.operand?, List.all_cons, ih]
  cases i with
  | base bi =>
    simp only [copyHInstChecked, HInst.ops, HInst.mapOps, copyInstChecked_eq hlen]
    rcases Bool.eq_false_or_eq_true (bi.args.all (known ps vals)) with h | h <;> simp [h]
  | truncNuw a _ | extractConst a _ | enumTag a | enumIsVariant a _ | enumAssertVariant a _
  | enumExtract a _ _ | enumGetTag _ a | enumAssertVariantRef _ a _ | enumProj _ a _ _
  | bswap a | objLoad _ a | objMaterializeStack _ a | constLoad _ a =>
    simp only [copyHInstChecked, HInst.ops, HInst.mapOps, copyOpChecked_eq hlen,
      List.all_cons, List.all_nil, Bool.and_true]
    rcases Bool.eq_false_or_eq_true (known ps vals a) with h | h <;> simp [h]
  | mloadBytes a b | divOvf _ a b | objIndex _ a b | objStore _ a b | objStoreV _ a b | constIndex _ a b =>
    simp only [copyHInstChecked, HInst.ops, HInst.mapOps, copyOpChecked_eq hlen,
      List.all_cons, List.all_nil, Bool.and_true]
    rcases Bool.eq_false_or_eq_true (known ps vals a) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (known ps vals b) with hb | hb <;> simp [ha, hb]
  | gep _ b idxs | objProj _ b idxs | constProj _ b idxs =>
    simp only [copyHInstChecked, HInst.ops, HInst.mapOps, copyOpChecked_eq hlen,
      mapOpt_eq (copyOpChecked_eq hlen), List.all_cons]
    rcases Bool.eq_false_or_eq_true (known ps vals b) with hb | hb <;>
      rcases Bool.eq_false_or_eq_true (idxs.all (known ps vals)) with hi | hi <;> simp [hb, hi]
  | aggMake _ args | enumMake _ _ args =>
    simp only [copyHInstChecked, HInst.ops, HInst.mapOps, mapOpt_eq (copyAggArgChecked_eq hlen), hall_fm]
    rcases Bool.eq_false_or_eq_true (args.all (fun a => match a.operand? with | some o => known ps vals o | none => true)) with h | h <;> simp [h]
  | objAlloc _ | constRef _ _ => rfl

private theorem copyTermChecked_eq {ps : List (Nat × Ty)} {args : List Operand} {vals blks : List IdRun}
    (hlen : args.length = ps.length) (cont : Option Nat) (returns : List Nat) (c bid : Nat) (t : HTerm) :
    copyTermChecked (argMapOf ps args) (RunTree.lookupOf vals) (RunTree.lookupOf blks) cont returns c bid t =
      if t.ops.all (known ps vals) && t.succs.all (fun p => (runMap blks p).isSome) &&
          (match t with | .base (.ret _) => cont.isSome && returns.contains bid | _ => true) then
        some (copyTerm (sigma ps args vals) (fun x => (runMap blks x).getD x) c t)
      else none := by
  cases t with
  | base bt =>
    cases bt with
    | jump d =>
      simp only [copyTermChecked, HTerm.ops, Term.args, HTerm.succs, Term.succs, copyTerm,
        HTerm.mapOps, Term.mapOps, HTerm.relabel, RunTree.lookupOf_eq,
        List.all_nil, List.all_cons, Bool.true_and, Bool.and_true]
      cases runMap blks d <;> rfl
    | br cond nz z =>
      simp only [copyTermChecked, HTerm.ops, Term.args, HTerm.succs, Term.succs, copyTerm,
        HTerm.mapOps, Term.mapOps, HTerm.relabel, copyOpChecked_eq hlen,
        RunTree.lookupOf_eq, List.all_cons, List.all_nil, Bool.and_true]
      rcases Bool.eq_false_or_eq_true (known ps vals cond) with hc | hc <;>
        cases runMap blks nz <;> cases runMap blks z <;> simp [hc]
    | brTable sc d cs =>
      have hall_cs : (cs.all (fun p => known ps vals p.1 && (runMap blks p.2).isSome)) =
          (cs.all (known ps vals ∘ Prod.fst) && cs.all ((fun p => (runMap blks p).isSome) ∘ Prod.snd)) := by
        induction cs with
        | nil => rfl
        | cons p ps' ih =>
          simp only [List.all_cons, ih]
          rcases Bool.eq_false_or_eq_true (known ps vals p.1) with h1 | h1 <;>
            rcases Bool.eq_false_or_eq_true (runMap blks p.2).isSome with h2 | h2 <;>
            simp [Function.comp_apply, h1, h2]
      have hcs : mapOpt (fun p : Operand × Nat =>
          match copyOpChecked (argMapOf ps args) (RunTree.lookupOf vals) p.1, RunTree.lookupOf blks p.2 with
          | some o', some b' => some (o', b') | _, _ => none) cs =
          if cs.all (fun p => known ps vals p.1 && (runMap blks p.2).isSome) then
            some (cs.map fun p => (sigma ps args vals p.1, (runMap blks p.2).getD p.2))
          else none := by
        refine mapOpt_eq (fun p => ?_) cs
        simp only [copyOpChecked_eq hlen, RunTree.lookupOf_eq]
        rcases Bool.eq_false_or_eq_true (known ps vals p.1) with hp | hp <;>
          cases runMap blks p.2 <;> simp [hp]
      simp only [copyTermChecked]
      rw [hcs, hall_cs]
      simp only [HTerm.ops, Term.args, HTerm.succs, Term.succs, copyTerm,
        HTerm.mapOps, Term.mapOps, HTerm.relabel, copyOpChecked_eq hlen,
        RunTree.lookupOf_eq, List.all_cons, List.all_append, List.all_map, Bool.and_true]
      by_cases hsc : known ps vals sc = true
      · simp only [hsc, ↓reduceIte, Bool.true_and]
        cases d with
        | none =>
          simp only [Option.toList_none, List.all_nil, Bool.true_and, Option.map_none, List.map_map, Function.comp_def]
          rcases Bool.eq_false_or_eq_true (cs.all (fun x => known ps vals x.1)) with h1 | h1 <;>
            rcases Bool.eq_false_or_eq_true (cs.all (fun x => (runMap blks x.2).isSome)) with h2 | h2 <;>
            simp [h1, h2]
        | some d0 =>
          simp only [Option.toList_some, List.all_cons, List.all_nil, Bool.and_true, Option.map_some, List.map_map, Function.comp_def]
          cases hd0 : runMap blks d0 with
          | none => simp
          | some d' =>
            simp only [Option.getD_some, Option.isSome_some, Bool.true_and]
            rcases Bool.eq_false_or_eq_true (cs.all (fun x => known ps vals x.1)) with h1 | h1 <;>
              rcases Bool.eq_false_or_eq_true (cs.all (fun x => (runMap blks x.2).isSome)) with h2 | h2 <;>
              simp [h1, h2]
      · simp [hsc]
    | ret os =>
      have hos : os.all (fun o => (copyOpChecked (argMapOf ps args) (RunTree.lookupOf vals) o).isSome) =
          os.all (known ps vals) := by
        induction os with
        | nil => rfl
        | cons o os' ih =>
          rw [List.all_cons, List.all_cons, ih, copyOpChecked_eq hlen]
          rcases Bool.eq_false_or_eq_true (known ps vals o) with h | h <;> simp [h]
      simp only [copyTermChecked, HTerm.ops, Term.args, HTerm.succs, Term.succs, copyTerm,
        List.all_nil, Bool.and_true, hos]
      rcases Bool.eq_false_or_eq_true (os.all (known ps vals)) with h1 | h1 <;>
        cases cont.isSome <;> cases returns.contains bid <;> simp [h1]
    | evmReturn a l =>
      simp only [copyTermChecked, HTerm.ops, Term.args, HTerm.succs, Term.succs, copyTerm,
        HTerm.mapOps, Term.mapOps, HTerm.relabel, copyOpChecked_eq hlen,
        List.all_cons, List.all_nil, Bool.and_true]
      rcases Bool.eq_false_or_eq_true (known ps vals a) with ha | ha <;>
        rcases Bool.eq_false_or_eq_true (known ps vals l) with hl | hl <;> simp [ha, hl]
    | evmRevert a l =>
      simp only [copyTermChecked, HTerm.ops, Term.args, HTerm.succs, Term.succs, copyTerm,
        HTerm.mapOps, Term.mapOps, HTerm.relabel, copyOpChecked_eq hlen,
        List.all_cons, List.all_nil, Bool.and_true]
      rcases Bool.eq_false_or_eq_true (known ps vals a) with ha | ha <;>
        rcases Bool.eq_false_or_eq_true (known ps vals l) with hl | hl <;> simp [ha, hl]
    | evmSelfDestruct a =>
      simp only [copyTermChecked, HTerm.ops, Term.args, HTerm.succs, Term.succs, copyTerm,
        HTerm.mapOps, Term.mapOps, HTerm.relabel, copyOpChecked_eq hlen,
        List.all_cons, List.all_nil, Bool.and_true]
      rcases Bool.eq_false_or_eq_true (known ps vals a) with ha | ha <;> simp [ha]
    | evmStop | evmInvalid | unreachable => rfl
  | returnCode o l =>
    simp only [copyTermChecked, HTerm.ops, HTerm.succs, copyTerm, HTerm.mapOps, HTerm.relabel,
      copyOpChecked_eq hlen, List.all_cons, List.all_nil, Bool.and_true]
    rcases Bool.eq_false_or_eq_true (known ps vals o) with ho | ho <;>
      rcases Bool.eq_false_or_eq_true (known ps vals l) with hl | hl <;> simp [ho, hl]
  | revertWord s w =>
    simp only [copyTermChecked, HTerm.ops, HTerm.succs, copyTerm, HTerm.mapOps, HTerm.relabel,
      copyOpChecked_eq hlen, List.all_cons, List.all_nil, Bool.and_true]
    rcases Bool.eq_false_or_eq_true (known ps vals s) with hs | hs <;>
      rcases Bool.eq_false_or_eq_true (known ps vals w) with hw | hw <;> simp [hs, hw]
  | returnWord w =>
    simp only [copyTermChecked, HTerm.ops, HTerm.succs, copyTerm, HTerm.mapOps, HTerm.relabel,
      copyOpChecked_eq hlen, List.all_cons, List.all_nil, Bool.and_true]
    rcases Bool.eq_false_or_eq_true (known ps vals w) with hw | hw <;> simp [hw]
  | revertBareWord w =>
    simp only [copyTermChecked, HTerm.ops, HTerm.succs, copyTerm, HTerm.mapOps, HTerm.relabel,
      copyOpChecked_eq hlen, List.all_cons, List.all_nil, Bool.and_true]
    rcases Bool.eq_false_or_eq_true (known ps vals w) with hw | hw <;> simp [hw]

private theorem copyBlockChecked_eq {ps : List (Nat × Ty)} {args : List Operand} {vals blks : List IdRun}
    (hlen : args.length = ps.length) (cont : Option Nat) (returns : List Nat) (c id : Nat) (B : HBlock) :
    copyBlockChecked (argMapOf ps args) (RunTree.lookupOf vals) (RunTree.lookupOf blks) cont returns c id B =
      if copyOk ps vals blks cont returns B then
        some (copyBlock (sigma ps args vals) (fun x => (runMap vals x).getD x) (fun x => (runMap blks x).getD x) c id B)
      else none := by
  unfold copyBlockChecked copyOk copyBlock
  have hphis : mapOpt (fun φ : Phi =>
      if ((argMapOf ps args).find? φ.dst).isSome then none
      else match RunTree.lookupOf vals φ.dst with
        | none => none
        | some dst' => match mapOpt (fun q => match copyOpChecked (argMapOf ps args) (RunTree.lookupOf vals) q.1, RunTree.lookupOf blks q.2 with
            | some o', some b' => some (o', b') | _, _ => none) φ.incoming with
          | none => none
          | some inc' => some ⟨dst', φ.ty, inc'⟩) B.phis =
      if B.phis.all (fun φ => defOk ps vals φ.dst && φ.incoming.all fun q => known ps vals q.1 && (runMap blks q.2).isSome) then
        some (B.phis.map (copyPhi (sigma ps args vals) (fun x => (runMap vals x).getD x) (fun x => (runMap blks x).getD x)))
      else none := by
    refine mapOpt_eq (fun φ => ?_) B.phis
    have hinc : mapOpt (fun q : Operand × Nat =>
        match copyOpChecked (argMapOf ps args) (RunTree.lookupOf vals) q.1, RunTree.lookupOf blks q.2 with
        | some o', some b' => some (o', b') | _, _ => none) φ.incoming =
        if φ.incoming.all (fun q => known ps vals q.1 && (runMap blks q.2).isSome) then
          some (φ.incoming.map fun q => (sigma ps args vals q.1, (runMap blks q.2).getD q.2))
        else none := by
      refine mapOpt_eq (fun q => ?_) φ.incoming
      simp only [copyOpChecked_eq hlen, RunTree.lookupOf_eq]
      rcases Bool.eq_false_or_eq_true (known ps vals q.1) with hq | hq <;>
        cases runMap blks q.2 <;> simp [hq]
    rw [hinc, argMapOf_isSome_eq hlen, RunTree.lookupOf_eq]
    unfold defOk copyPhi
    dsimp only
    rcases Bool.eq_false_or_eq_true (ps.any (·.1 == φ.dst)) with hp | hp <;>
      cases runMap vals φ.dst <;>
      rcases Bool.eq_false_or_eq_true (φ.incoming.all (fun q => known ps vals q.1 && (runMap blks q.2).isSome)) with hi | hi <;>
      simp [hp, hi]
  have hbody : mapOpt (fun s : HStmt =>
      match mapOpt (fun d : Nat × Ty =>
          if ((argMapOf ps args).find? d.1).isSome then none
          else match RunTree.lookupOf vals d.1 with
            | some d' => some (d', d.2)
            | none => none) s.dsts, copyHInstChecked (argMapOf ps args) (RunTree.lookupOf vals) s.inst with
      | some dsts', some inst' => some ⟨dsts', inst'⟩
      | _, _ => none) B.body =
      if B.body.all (fun s => s.dsts.all (defOk ps vals ·.1) && s.inst.ops.all (known ps vals)) then
        some (B.body.map (copyStmt (sigma ps args vals) (fun x => (runMap vals x).getD x)))
      else none := by
    refine mapOpt_eq (fun s => ?_) B.body
    have hdsts : mapOpt (fun d : Nat × Ty =>
        if ((argMapOf ps args).find? d.1).isSome then none
        else match RunTree.lookupOf vals d.1 with
          | some d' => some (d', d.2)
          | none => none) s.dsts =
        if s.dsts.all (defOk ps vals ·.1) then
          some (s.dsts.map fun d => ((runMap vals d.1).getD d.1, d.2))
        else none := by
      refine mapOpt_eq (fun d => ?_) s.dsts
      rw [argMapOf_isSome_eq hlen, RunTree.lookupOf_eq]
      unfold defOk
      rcases Bool.eq_false_or_eq_true (ps.any (·.1 == d.1)) with hp | hp <;>
        cases runMap vals d.1 <;> simp [hp]
    rw [hdsts, copyHInstChecked_eq hlen]
    unfold copyStmt
    rcases Bool.eq_false_or_eq_true (s.dsts.all (defOk ps vals ·.1)) with hd | hd <;>
      rcases Bool.eq_false_or_eq_true (s.inst.ops.all (known ps vals)) with hi | hi <;> simp [hd, hi]
  rw [hphis, hbody, copyTermChecked_eq hlen]
  rcases Bool.eq_false_or_eq_true (B.phis.all (fun φ => defOk ps vals φ.dst && φ.incoming.all fun q => known ps vals q.1 && (runMap blks q.2).isSome)) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (B.body.all (fun s => s.dsts.all (defOk ps vals ·.1) && s.inst.ops.all (known ps vals))) with h2 | h2 <;>
    rcases Bool.eq_false_or_eq_true (B.term.ops.all (known ps vals)) with h3 | h3 <;>
    rcases Bool.eq_false_or_eq_true (B.term.succs.all (fun p => (runMap blks p).isSome)) with h4 | h4 <;>
    rcases Bool.eq_false_or_eq_true (match B.term with | .base (.ret _) => cont.isSome && returns.contains B.id | _ => true) with h5 | h5 <;>
    simp only [h1, h2, h3, h4, h5, Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- `NatMap`-accelerated `full` using strict boolean freshness (`allFreshIds`, avoiding `foldl max`
    kernel thunk blowup), interval-BST `RunTree` lookups, and single-pass `copyBlockChecked` (`fullFast_ok`). -/
def fullFast (structs : List (String × List Ty)) (f g : HFunc) (s : InlineSite) : Except String HFunc := do
  let ⟨b, pre, rs, args, post⟩ ← callAt f s
  let some e := g.blocks.head? | throw s!"{g.name} has no blocks"
  unless args.length == g.params.length do
    throw s!"the call passes {args.length} arguments, {g.name} takes {g.params.length}"
  if let some (a, p) := (args.zip g.params).find? fun (a, p) => !argOkF structs f a p.2 then
    throw s!"the argument {repr a} does not fit the parameter v{p.1}"
  unless runsFresh 0 s.values do throw "the copied values are not increasing"
  unless runsFresh 0 s.blocks do throw "the copied blocks are not increasing"
  unless runsSrcDisjoint s.blocks do throw s!"the copied blocks overlap in {g.name}"
  let c := s.cont.getD 4294967295
  unless !inDst s.blocks c do throw s!"the continuation block{c} is not fresh"
  let vLim0 : Option Nat := s.values.head?.map (·.dst)
  let bLim : Nat := match s.blocks with
    | [] => c
    | r :: _ => min r.dst c
  unless allFreshIds f vLim0 bLim do throw "the copied ids or continuation are not fresh"
  let valL := RunTree.lookupOf s.values
  let blkL := RunTree.lookupOf s.blocks
  let argM := argMapOf g.params args
  let σ := sigmaRun argM valL
  let β (x : Nat) : Nat := (blkL x).getD x
  let some E := blkL e.id | throw s!"the entry block{e.id} of {g.name} is not copied"
  let gbm := g.blockMap
  let copies ← mapE (runPairs s.blocks) fun (B, B') => do
    let some blk := gbm.find? B | throw s!"{g.name} has no block{B}"
    let some blk' := copyBlockChecked argM valL blkL s.cont s.returns c B' blk
      | throw s!"block{B} of {g.name} names an id the witness does not map, or returns where it may not"
    return blk'
  let cphis ← match s.cont with
    | none =>
      unless s.returns.isEmpty && s.results.isEmpty do throw "a callee that never returns has returns or results"
      pure []
    | some _ =>
      unless s.results.length == rs.length do throw s!"{s.results.length} results for a call with {rs.length}"
      let rets ← mapE s.returns fun R => do
        let some blk := gbm.find? R | throw s!"{g.name} has no block{R}"
        let .base (.ret os) := blk.term | throw s!"block{R} of {g.name} does not return"
        unless os.length == rs.length && (blkL R).isSome do
          throw s!"block{R} of {g.name} returns {os.length} values, or is not copied"
        return (R, os)
      match rets with
      | [] => throw "a continuation but no returning block"
      | [(_, os)] =>
        let bad := ((os.zip rs).zip s.results).findSome? fun ((o, d), r) =>
          if !argOkF structs g o d.2 then some s!"the returned {repr o} is not of the type of the result v{d.1}"
          else if r != σ o then some s!"the result v{d.1} stands for {repr r}, not {repr (σ o)}"
          else match r with
            | .var x =>
              if (vLim0.map (Nat.ble · x)).getD false || (!rs.any (·.1 == x) && blockReachable f b.id) || allValLt f x then none
              else some s!"the result v{d.1} stands for v{x}, which is not in scope at the call (S9)"
            | _ => none
        if let some r := bad then throw r
        pure []
      | _ =>
        unless decide s.returns.Nodup do throw "duplicate returning blocks"
        let ps ← mapE s.results fun r => match r with
          | .var p =>
            if ((vLim0.map (Nat.ble · p)).getD false || allValLt f p) && !inDst s.values p then pure p
            else throw s!"the result phi v{p} is not fresh"
          | _ => throw s!"the result {repr r} of several returns is not a phi"
        unless decide ps.Nodup do throw "the result phis are not distinct"
        pure ((rs.zip ps).zipIdx.map fun ((d, p), i) =>
          (⟨p, d.2, rets.map fun (R, os) => (σ (os.getD i (.imm 0 0)), β R)⟩ : Phi)).reverse
  if let some x := (if b.term.succs.isEmpty then none
      else if b.term.succs.length ≤ 4 then
        b.term.succs.find? fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false
      else
        let fbm := f.blockMap
        b.term.succs.find? fun x => ((fbm.find? x).map fun S => S.phis.any trivialPhi).getD false) then
    throw s!"block{x} has a trivial phi"
  let sub := substFast rs s.results
  let C : HBlock := ⟨c, cphis, if rs.isEmpty then post else post.map (HStmt.mapOps sub),
    if rs.isEmpty then b.term else b.term.mapOps sub⟩
  let b' : HBlock := ⟨b.id, b.phis, pre, .base (.jump E)⟩
  let fix := fixBlockFast rs sub b.id c b.term.succs
  let blocks ←
    if s.cont.isSome then
      pure (f.blocks.flatMap fun B => if B.id == b.id then fix b' :: copies ++ [C] else [fix B])
    else if b.term.succs.isEmpty then
      if f.blocks.head?.any (·.id == c) then throw "the region of the continuation holds the entry"
      else pure (f.blocks.flatMap fun B => if B.id == b.id then fix b' :: copies else [fix B])
    else
      dropRegion (f.blocks.flatMap fun B => if B.id == b.id then fix b' :: copies ++ [C] else [fix B]) c
  return { f with blocks }

private theorem find_ite_empty {α : Type} (xs : List α) (p : α → Bool) :
    (if xs.isEmpty then none else if xs.length ≤ 4 then xs.find? p else xs.find? p) = xs.find? p := by
  cases xs <;> simp

private theorem fixBlockFast_eq_subst (rs : List (Nat × Ty)) (res : List Operand) (b c : Nat) (succs : List Nat) :
    fixBlockFast rs (subst rs res) b c succs = fixBlockF rs res b c succs := by
  rw [← substFast_eq, fixBlockFast_eq]

private theorem findSome?_none_of_imp {α β : Type} {xs : List α} {f g : α → Option β}
    (himp : ∀ a ∈ xs, f a = none → g a = none) (hf : xs.findSome? f = none) :
    xs.findSome? g = none := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.findSome?_cons] at hf ⊢
    cases hfa : f a with
    | some _ => rw [hfa] at hf; cases hf
    | none =>
      rw [hfa] at hf
      rw [himp a (List.mem_cons_self ..) hfa]
      exact ih (fun x hx => himp x (List.mem_cons_of_mem _ hx)) hf

private theorem mapE_ok_imp {α β : Type} {xs : List α} {f g : α → Except String β} {ys : List β}
    (himp : ∀ a ∈ xs, ∀ b, f a = .ok b → g a = .ok b) (h : mapE xs f = .ok ys) :
    mapE xs g = .ok ys := by
  induction xs generalizing ys with
  | nil => exact h
  | cons a as ih =>
    simp only [mapE] at h ⊢
    obtain ⟨b, hfa, hrest⟩ := bind_ok' h
    obtain ⟨bs, hma, heq⟩ := bind_ok' hrest
    simp only [himp a (List.mem_cons_self ..) b hfa, Bind.bind, Except.bind,
      ih (fun x hx => himp x (List.mem_cons_of_mem _ hx)) hma]
    exact heq

private theorem fullFast_ok {structs : List (String × List Ty)} {f g : HFunc} {s : InlineSite} {f' : HFunc}
    (h : fullFast structs f g s = .ok f') : full structs f g s = .ok f' := by
  have hν : (fun x => ((runMapToNatMap s.values).find? x).getD x) = fun x => (runMap s.values x).getD x := by
    funext x; rw [runMapToNatMap_find?]
  have hβ : (fun x => ((runMapToNatMap s.blocks).find? x).getD x) = fun x => (runMap s.blocks x).getD x := by
    funext x; rw [runMapToNatMap_find?]
  have hgbm : ∀ B, g.blockMap.find? B = g.block? B := fun B => HFunc.blockMap_find? g B
  have hfbm : ∀ x, f.blockMap.find? x = f.block? x := fun x => HFunc.blockMap_find? f x
  have hbm : ∀ x, (runMapToNatMap s.blocks).find? x = runMap s.blocks x := runMapToNatMap_find? s.blocks
  have hσ := sigmaFast_eq g.params
  have hsub := substFast_eq
  have hfix := fixBlockFast_eq_subst
  unfold fullFast at h
  unfold full
  obtain ⟨⟨b, pre, rs, args, post⟩, hcall, h⟩ := bind_ok' h
  simp only [hcall, Bind.bind, Except.bind]
  cases he : g.blocks.head? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h; dsimp only at h ⊢
    by_cases hlen : (args.length == g.params.length) = true
    · simp only [hlen, ↓reduceIte] at h ⊢
      cases harg : (args.zip g.params).find? (fun x => !argOkF structs f x.1 x.2.2) with
      | some _ => rw [harg] at h; cases h
      | none =>
        rw [harg] at h; dsimp only at h ⊢
        by_cases hrv0 : runsFresh 0 s.values = true
        · simp only [hrv0, ↓reduceIte] at h
          by_cases hrb0 : runsFresh 0 s.blocks = true
          · simp only [hrb0, ↓reduceIte] at h
            by_cases hdisj : runsSrcDisjoint s.blocks = true
            · simp only [hdisj, ↓reduceIte] at h ⊢
              by_cases hcind : (!inDst s.blocks (s.cont.getD 4294967295)) = true
              · simp only [hcind, ↓reduceIte] at h
                by_cases hfresh : allFreshIds f (s.values.head?.map (·.dst))
                    (match s.blocks with | [] => s.cont.getD 4294967295 | r :: _ => min r.dst (s.cont.getD 4294967295)) = true
                · simp only [hfresh, ↓reduceIte] at h
                  obtain ⟨hvle, hble⟩ := allFreshIds_spec hfresh
                  have hrv : runsFresh (nextValFast f) s.values = true :=
                    runsFresh_of_zero hrv0 fun r hr => hvle r.dst (by simp [hr])
                  have hrb : runsFresh (nextBlockFast f) s.blocks = true :=
                    runsFresh_of_zero hrb0 fun r hr => by
                      cases hb : s.blocks with
                      | nil => rw [hb] at hr; cases hr
                      | cons r0 _ =>
                        rw [hb] at hr hble
                        simp only [List.head?_cons, Option.some.injEq] at hr
                        subst hr; exact Nat.le_trans hble (Nat.min_le_left ..)
                  have hcle : nextBlockFast f ≤ s.cont.getD 4294967295 := by
                    cases hb : s.blocks with
                    | nil => rw [hb] at hble; exact hble
                    | cons r0 _ => rw [hb] at hble; exact Nat.le_trans hble (Nat.min_le_right ..)
                  have hcfresh : (decide (nextBlockFast f ≤ s.cont.getD 4294967295) && !inDst s.blocks (s.cont.getD 4294967295)) = true := by
                    simp [hcle, hcind]
                  have hlen_eq : args.length = g.params.length := Nat.eq_of_beq_eq_true hlen
                  have hbm2 : ∀ x, RunTree.lookupOf s.blocks x = runMap s.blocks x := RunTree.lookupOf_eq s.blocks
                  have hσ2 : sigmaRun (argMapOf g.params args) (RunTree.lookupOf s.values) = sigma g.params args s.values :=
                    sigmaRun_eq g.params args s.values
                  have mapE_congr : ∀ {α β : Type} {f₁ f₂ : α → Except String β}, (∀ a, f₁ a = f₂ a) →
                      ∀ (l : List α), mapE l f₁ = mapE l f₂ := by
                    intro α β f₁ f₂ hfg l
                    induction l with
                    | nil => rfl
                    | cons a as ih => simp only [mapE, hfg a, ih]
                  have hcop_map :
                      mapE (runPairs s.blocks) (fun x => match x with | (B, B') => do
                        let some blk := g.block? B | throw s!"{g.name} has no block{B}"
                        let some blk' := copyBlockChecked (argMapOf g.params args) (RunTree.lookupOf s.values)
                            (RunTree.lookupOf s.blocks) s.cont s.returns (s.cont.getD 4294967295) B' blk
                          | throw s!"block{B} of {g.name} names an id the witness does not map, or returns where it may not"
                        return blk') =
                      mapE (runPairs s.blocks) (fun x => match x with | (B, B') => do
                        let some blk := g.block? B | throw s!"{g.name} has no block{B}"
                        unless copyOk g.params s.values s.blocks s.cont s.returns blk do
                          throw s!"block{B} of {g.name} names an id the witness does not map, or returns where it may not"
                        return copyBlock (sigma g.params args s.values) (fun x => (runMap s.values x).getD x)
                          (fun x => (runMap s.blocks x).getD x) (s.cont.getD 4294967295) B' blk) := by
                    refine mapE_congr (fun ⟨B, B'⟩ => ?_) _
                    dsimp only
                    cases g.block? B with
                    | none => rfl
                    | some blk =>
                      dsimp only
                      rw [copyBlockChecked_eq hlen_eq]
                      cases copyOk g.params s.values s.blocks s.cont s.returns blk <;> rfl
                  simp only [hrv, hrb, hcfresh, ↓reduceIte]
                  simp only [hbm2, hgbm, hfbm, hσ2, hsub, hfix, find_ite_empty] at h ⊢
                  cases hE : runMap s.blocks e.id with
                  | none => rw [hE] at h; cases h
                  | some E =>
                    rw [hE] at h; dsimp only at h ⊢
                    obtain ⟨copies, hcop, h⟩ := bind_ok' h
                    rw [hcop_map] at hcop
                    dsimp only [Bind.bind, Except.bind] at hcop ⊢
                    rw [hcop]
                    dsimp only [Bind.bind, Except.bind] at h ⊢
                    have hle_of : ∀ x, (((s.values.head?.map (·.dst)).map (Nat.ble · x)).getD false || allValLt f x) = true → nextValFast f ≤ x := by
                      intro x hx
                      simp only [Bool.or_eq_true] at hx
                      rcases hx with hx1 | hx2
                      · cases hhd : s.values.head? with
                        | none => simp [hhd] at hx1
                        | some r0 =>
                          simp only [hhd, Option.map_some, Option.getD_some, Nat.ble_eq] at hx1
                          exact Nat.le_trans (hvle r0.dst (by simp [hhd])) hx1
                      · exact (nextValFast_le_iff f x).mpr hx2
                    cases hcont : s.cont with
                    | none =>
                      simp only [hcont] at h ⊢
                      exact h
                    | some cv =>
                      simp only [hcont] at h ⊢
                      by_cases hrl : (s.results.length == rs.length) = true
                      · simp only [hrl, ↓reduceIte] at h ⊢
                        cases hrets : mapE s.returns _ with
                        | error _ => rw [hrets] at h; cases h
                        | ok rets =>
                          rw [hrets] at h
                          dsimp only at h ⊢
                          cases rets with
                          | nil => exact h
                          | cons rt rts =>
                            cases rts with
                            | nil =>
                              rcases rt with ⟨rtR, os⟩
                              dsimp only at h ⊢
                              cases hbad : ((os.zip rs).zip s.results).findSome? (fun ((o, d), r) =>
                                  if !argOkF structs g o d.2 then some s!"the returned {repr o} is not of the type of the result v{d.1}"
                                  else if r != sigma g.params args s.values o then some s!"the result v{d.1} stands for {repr r}, not {repr (sigma g.params args s.values o)}"
                                  else match r with
                                    | .var x =>
                                      if (((s.values.head?.map (·.dst)).map (Nat.ble · x)).getD false || (!rs.any (·.1 == x) && blockReachable f b.id) || allValLt f x) = true then none
                                      else some s!"the result v{d.1} stands for v{x}, which is not in scope at the call (S9)"
                                    | _ => none) with
                              | some _ => rw [hbad] at h; cases h
                              | none =>
                                rw [hbad] at h
                                have hbad2 : ((os.zip rs).zip s.results).findSome? (fun ((o, d), r) =>
                                    if !argOkF structs g o d.2 then some s!"the returned {repr o} is not of the type of the result v{d.1}"
                                    else if r != sigma g.params args s.values o then some s!"the result v{d.1} stands for {repr r}, not {repr (sigma g.params args s.values o)}"
                                    else match r with
                                      | .var x =>
                                        if (decide (nextValFast f ≤ x) || (!rs.any (·.1 == x) && blockReachable f b.id)) = true then none
                                        else some s!"the result v{d.1} stands for v{x}, which is not in scope at the call (S9)"
                                      | _ => none) = none := by
                                  refine findSome?_none_of_imp (fun item _ hitem => ?_) hbad
                                  rcases item with ⟨⟨o, d⟩, r⟩
                                  dsimp only at hitem ⊢
                                  split at hitem
                                  · cases hitem
                                  · split at hitem
                                    · cases hitem
                                    · rename_i h1 h2
                                      simp only [h1, h2]
                                      cases r with
                                      | imm _ _ => rfl
                                      | var x =>
                                        dsimp only at hitem ⊢
                                        split at hitem
                                        · rename_i hokx
                                          have hokx' : (decide (nextValFast f ≤ x) || (!rs.any (·.1 == x) && blockReachable f b.id)) = true := by
                                            simp only [Bool.or_eq_true] at hokx ⊢
                                            rcases hokx with (hx1 | hx2) | hx3
                                            · exact Or.inl (decide_eq_true (hle_of x (by simp only [hx1, Bool.true_or])))
                                            · exact Or.inr hx2
                                            · exact Or.inl (decide_eq_true (hle_of x (by simp only [hx3, Bool.or_true])))
                                          simp [hokx']
                                        · cases hitem
                                rw [hbad2]; exact h
                            | cons rt2 rts2 =>
                              by_cases hnd : decide s.returns.Nodup = true
                              · simp only [hnd, ↓reduceIte] at h ⊢
                                cases hps : (mapE s.results fun r => match r with
                                    | .var p =>
                                      if ((((s.values.head?.map (·.dst)).map (Nat.ble · p)).getD false || allValLt f p) && !inDst s.values p) = true then pure p
                                      else throw s!"the result phi v{p} is not fresh"
                                    | _ => throw s!"the result {repr r} of several returns is not a phi") with
                                | error _ => rw [hps] at h; cases h
                                | ok ps =>
                                  rw [hps] at h
                                  have hps2 : mapE s.results (fun r => match r with
                                      | .var p =>
                                        if (decide (nextValFast f ≤ p) && !inDst s.values p) = true then pure p
                                        else throw s!"the result phi v{p} is not fresh"
                                      | _ => throw s!"the result {repr r} of several returns is not a phi") = .ok ps := by
                                    refine mapE_ok_imp (fun r _ p hp => ?_) hps
                                    cases r with
                                    | imm _ _ => cases hp
                                    | var pv =>
                                      dsimp only at hp ⊢
                                      split at hp
                                      · rename_i hokp
                                        simp only [Bool.and_eq_true] at hokp
                                        have hokp' : (decide (nextValFast f ≤ pv) && !inDst s.values pv) = true := by
                                          simp [hle_of pv hokp.1, hokp.2]
                                        simp only [hokp', ↓reduceIte]
                                        exact hp
                                      · cases hp
                                  rw [hps2]
                                  exact h
                              · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h; cases h
                      · simp only [hrl, Bool.false_eq_true, ↓reduceIte] at h; cases h
                · simp only [hfresh, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hcind, Bool.false_eq_true, ↓reduceIte] at h; cases h
            · simp only [hdisj, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [hrb0, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [hrv0, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- `RunTree`-accelerated `simple` using `substFast`, `sigmaRun`, and `RunTree.lookupOf` (`simpleFast_eq`). -/
def simpleFast (f g : HFunc) (s : InlineSite) : Except String HFunc := do
  let ⟨b, pre, rs, args, post⟩ ← callAt f s
  let [B] := g.blocks | throw s!"{g.name} is not one block"
  let valL := RunTree.lookupOf s.values
  let σ := sigmaRun (argMapOf g.params args) valL
  let body := B.body.map (copyStmt σ fun x => (valL x).getD x)
  let b' : HBlock ← match s.shape, B.term with
    | .remove, .base (.ret _) =>
      unless B.body.isEmpty do throw s!"{g.name} is not a return alone"
      pure ⟨b.id, b.phis, pre ++ post, b.term⟩
    | .splice, .base (.ret _) => pure ⟨b.id, b.phis, pre ++ body ++ post, b.term⟩
    | .spliceTerm, t =>
      unless t.succs.isEmpty && !(t matches .base (.ret _)) do throw s!"{g.name} does not end in an exit"
      unless b.term.succs.isEmpty do throw s!"block{b.id} has a successor"
      pure ⟨b.id, b.phis, pre ++ body, t.mapOps σ⟩
    | _, _ => throw s!"{g.name} does not end as the shape requires"
  if rs.isEmpty then
    return { f with blocks := f.blocks.map fun X => if X.id == b.id then b' else X }
  else
    let sub := substFast rs s.results
    return { f with blocks := f.blocks.map fun X =>
      let X := if X.id == b.id then b' else X
      ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ }

private theorem simpleFast_eq (f g : HFunc) (s : InlineSite) : simpleFast f g s = simple f g s := by
  have hν : (fun x => (RunTree.lookupOf s.values x).getD x) = fun x => (runMap s.values x).getD x := by
    funext x; rw [RunTree.lookupOf_eq]
  unfold simpleFast simple
  simp only [sigmaRun_eq, hν, substFast_eq]

/-- Fast `simpleSideOk` using strict boolean freshness (`allValLt`/`allFreshIds`) and `copyOkFast`
    instead of `nextValFast`/`nextBlockFast` (`simpleSideOkFast_ok`). -/
def simpleSideOkFast (structs : List (String × List Ty)) (f g : HFunc) (s : InlineSite) : Except String Unit := do
  let ⟨b, _, rs, args, _⟩ ← callAt f s
  let [B] := g.blocks | throw s!"{g.name} is not one block"
  unless args.length == g.params.length do
    throw s!"the call passes {args.length} arguments, {g.name} takes {g.params.length}"
  if let some (a, p) := (args.zip g.params).find? fun (a, p) => !argOkF structs f a p.2 then
    throw s!"the argument {repr a} does not fit the parameter v{p.1}"
  unless runsFresh 0 s.values do throw "the copied values are not increasing"
  let vLim0 : Option Nat := s.values.head?.map (·.dst)
  let valM := runMapToNatMap s.values
  let blkM := (Steps.NatMap.empty : Steps.NatMap Nat).insert B.id 0
  let pset := paramSetOf g.params
  let (cont, returns) : Option Nat × List Nat := match B.term with
    | .base (.ret _) => (some 1, [B.id])
    | _ => (none, [])
  unless copyOkFast pset valM blkM cont returns B do
    throw s!"block{B.id} of {g.name} names an id the witness does not map, or returns where it may not"
  let σ := sigmaFast (argMapOf g.params args) valM
  match B.term with
  | .base (.ret os) =>
    unless (vLim0.map (allValLt f)).getD true do throw "the copied values are not fresh"
    unless s.results.length == rs.length do throw s!"{s.results.length} results for a call with {rs.length}"
    unless os.length == rs.length do throw s!"block{B.id} of {g.name} returns {os.length} values"
    let bad := ((os.zip rs).zip s.results).findSome? fun ((o, d), r) =>
      if !argOkF structs g o d.2 then some s!"the returned {repr o} is not of the type of the result v{d.1}"
      else if r != σ o then some s!"the result v{d.1} stands for {repr r}, not {repr (σ o)}"
      else match r with
        | .var x =>
          if (vLim0.map (Nat.ble · x)).getD false || (!rs.any (·.1 == x) && blockReachable f b.id) || allValLt f x then none
          else some s!"the result v{d.1} stands for v{x}, which is not in scope at the call (S9)"
        | _ => none
    if let some r := bad then throw r
  | _ =>
    unless allFreshIds f vLim0 4294967294 do throw "copied values or block id overflow"
    unless s.results.isEmpty do throw "a callee that never returns has returns or results"
    unless b.term.succs.isEmpty do throw s!"block{b.id} has a successor"
  if let some x := b.term.succs.find? fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false then
    throw s!"block{x} has a trivial phi"
  pure ()

private theorem copyOk_single_block_indep (ps : List (Nat × Ty)) (vals : List IdRun) (nb : Nat)
    (cont₁ cont₂ : Option Nat) (hcont : cont₁.isSome = cont₂.isSome) (returns : List Nat) (B : HBlock) :
    copyOkFast (paramSetOf ps) (runMapToNatMap vals) ((Steps.NatMap.empty : Steps.NatMap Nat).insert B.id 0) cont₁ returns B =
      copyOk ps vals [⟨B.id, nb, 1⟩] cont₂ returns B := by
  have hk : knownFast (paramSetOf ps) (runMapToNatMap vals) = known ps vals := by
    funext o; cases o <;> simp [knownFast, known, paramSetOf_find?, runMapToNatMap_find?]
  have hd : defOkFast (paramSetOf ps) (runMapToNatMap vals) = defOk ps vals := by
    funext d; simp [defOkFast, defOk, paramSetOf_find?, runMapToNatMap_find?]
  have hbm : ∀ x, (((Steps.NatMap.empty : Steps.NatMap Nat).insert B.id 0).find? x).isSome =
      (runMap [⟨B.id, nb, 1⟩] x).isSome := by
    intro x
    rw [Steps.NatMap.find?_insert]
    simp only [runMap, List.findSome?_cons, List.findSome?_nil]
    by_cases h : x = B.id
    · subst h; simp
    · have hne2 : (decide (B.id ≤ x) && decide (x < B.id + 1)) = false := by
        cases h1 : decide (B.id ≤ x) <;> cases h2 : decide (x < B.id + 1) <;> simp_all <;> omega
      simp [h, hne2, Steps.NatMap.find?_empty]
  unfold copyOkFast copyOk
  simp only [hk, hd, hbm]
  cases B.term <;> simp [hcont]

private theorem simpleSideOkFast_ok {structs : List (String × List Ty)} {f g : HFunc} {s : InlineSite}
    (h : simpleSideOkFast structs f g s = .ok ()) : simpleSideOk structs f g s = .ok () := by
  unfold simpleSideOkFast at h
  unfold simpleSideOk
  obtain ⟨⟨b, pre, rs, args, post⟩, hcall, h⟩ := bind_ok' h
  simp only [hcall, Bind.bind, Except.bind]
  cases hgb : g.blocks with
  | nil => rw [hgb] at h; cases h
  | cons B rest =>
    cases rest with
    | cons _ _ => rw [hgb] at h; cases h
    | nil =>
      rw [hgb] at h; dsimp only at h ⊢
      by_cases hlen : (args.length == g.params.length) = true
      · simp only [hlen, ↓reduceIte] at h ⊢
        cases harg : (args.zip g.params).find? (fun x => !argOkF structs f x.1 x.2.2) with
        | some _ => rw [harg] at h; cases h
        | none =>
          rw [harg] at h; dsimp only at h ⊢
          by_cases hrv0 : runsFresh 0 s.values = true
          · simp only [hrv0, ↓reduceIte] at h
            have hcont : (match B.term with | .base (.ret _) => (some 1 : Option Nat) | _ => none).isSome =
                (match B.term with | .base (.ret _) => (some (nextBlockFast f + 1) : Option Nat) | _ => none).isSome := by
              cases B.term with
              | base t => cases t <;> rfl
              | _ => rfl
            have hcopy : copyOkFast (paramSetOf g.params) (runMapToNatMap s.values)
                ((Steps.NatMap.empty : Steps.NatMap Nat).insert B.id 0)
                (match B.term with | .base (.ret _) => some 1 | _ => none)
                (match B.term with | .base (.ret _) => [B.id] | _ => []) B =
                copyOk g.params s.values [⟨B.id, nextBlockFast f, 1⟩]
                (match B.term with | .base (.ret _) => some (nextBlockFast f + 1) | _ => none)
                (match B.term with | .base (.ret _) => [B.id] | _ => []) B :=
              copyOk_single_block_indep g.params s.values (nextBlockFast f) _ _ hcont _ B
            cases hBt : B.term with
            | base bt =>
              cases bt with
              | ret os =>
                simp only [hBt] at hcopy h ⊢
                rw [hcopy] at h
                by_cases hcok : copyOk g.params s.values [⟨B.id, nextBlockFast f, 1⟩] (some (nextBlockFast f + 1)) [B.id] B = true
                · simp only [hcok, ↓reduceIte] at h
                  by_cases hvl : ((s.values.head?.map (·.dst)).map (allValLt f)).getD true = true
                  · simp only [hvl, ↓reduceIte] at h
                    have hvle : ∀ vl, s.values.head?.map (·.dst) = some vl → nextValFast f ≤ vl := by
                      intro vl heq
                      rw [heq] at hvl
                      exact (nextValFast_le_iff f vl).mpr hvl
                    have hrv : runsFresh (nextValFast f) s.values = true :=
                      runsFresh_of_zero hrv0 fun r hr => hvle r.dst (by simp [hr])
                    simp only [hrv, hcok, ↓reduceIte]
                    by_cases hrl : (s.results.length == rs.length) = true
                    · simp only [hrl, ↓reduceIte] at h ⊢
                      by_cases hol : (os.length == rs.length) = true
                      · simp only [hol, ↓reduceIte] at h ⊢
                        simp only [sigmaFast_eq] at h
                        cases hbad : ((os.zip rs).zip s.results).findSome? (fun ((o, d), r) =>
                          if !argOkF structs g o d.2 then some s!"the returned {repr o} is not of the type of the result v{d.1}"
                          else if r != sigma g.params args s.values o then some s!"the result v{d.1} stands for {repr r}, not {repr (sigma g.params args s.values o)}"
                          else match r with
                            | .var x =>
                              if ((s.values.head?.map (·.dst)).map (Nat.ble · x)).getD false || (!rs.any (·.1 == x) && blockReachable f b.id) || allValLt f x then none
                              else some s!"the result v{d.1} stands for v{x}, which is not in scope at the call (S9)"
                            | _ => none) with
                        | some _ => rw [hbad] at h; cases h
                        | none =>
                          rw [hbad] at h
                          have hbad2 : ((os.zip rs).zip s.results).findSome? (fun ((o, d), r) =>
                            if !argOkF structs g o d.2 then some s!"the returned {repr o} is not of the type of the result v{d.1}"
                            else if r != sigma g.params args s.values o then some s!"the result v{d.1} stands for {repr r}, not {repr (sigma g.params args s.values o)}"
                            else match r with
                              | .var x =>
                                if (decide (nextValFast f ≤ x) || (!rs.any (·.1 == x) && blockReachable f b.id)) = true then none
                                else some s!"the result v{d.1} stands for v{x}, which is not in scope at the call (S9)"
                              | _ => none) = none := by
                            refine findSome?_none_of_imp (fun item _ hitem => ?_) hbad
                            rcases item with ⟨⟨o, d⟩, r⟩
                            dsimp only at hitem ⊢
                            split at hitem
                            · cases hitem
                            · split at hitem
                              · cases hitem
                              · rename_i h1 h2
                                simp only [h1, h2]
                                cases r with
                                | imm _ _ => rfl
                                | var x =>
                                  dsimp only at hitem ⊢
                                  split at hitem
                                  · rename_i hokx
                                    have hokx' : (decide (nextValFast f ≤ x) || (!rs.any (·.1 == x) && blockReachable f b.id)) = true := by
                                      simp only [Bool.or_eq_true] at hokx ⊢
                                      rcases hokx with (hx1 | hx2) | hx3
                                      · cases hhd : s.values.head? with
                                        | none => simp [hhd] at hx1
                                        | some r0 =>
                                          simp only [hhd, Option.map_some, Option.getD_some, Nat.ble_eq] at hx1
                                          exact Or.inl (decide_eq_true (Nat.le_trans (hvle r0.dst (by simp [hhd])) hx1))
                                      · exact Or.inr hx2
                                      · exact Or.inl (decide_eq_true ((nextValFast_le_iff f x).mpr hx3))
                                    simp [hokx']
                                  · cases hitem
                          rw [hbad2]; exact h
                      · simp only [hol, Bool.false_eq_true, ↓reduceIte] at h; cases h
                    · simp only [hrl, Bool.false_eq_true, ↓reduceIte] at h; cases h
                  · simp only [hvl, Bool.false_eq_true, ↓reduceIte] at h; cases h
                · simp only [hcok, Bool.false_eq_true, ↓reduceIte] at h; cases h
              | _ =>
                simp only [hBt] at hcopy h ⊢
                rw [hcopy] at h
                by_cases hcok : copyOk g.params s.values [⟨B.id, nextBlockFast f, 1⟩] none [] B = true
                · simp only [hcok, ↓reduceIte] at h
                  by_cases hfr : allFreshIds f (s.values.head?.map (·.dst)) 4294967294 = true
                  · simp only [hfr, ↓reduceIte] at h
                    obtain ⟨hvle, hble⟩ := allFreshIds_spec hfr
                    have hrv : runsFresh (nextValFast f) s.values = true :=
                      runsFresh_of_zero hrv0 fun r hr => hvle r.dst (by simp [hr])
                    have hlt : nextBlockFast f < 4294967295 := by omega
                    simp only [hrv, hcok, ↓reduceIte]
                    by_cases hre : s.results.isEmpty = true
                    · simp only [hre, ↓reduceIte] at h ⊢
                      by_cases hse : b.term.succs.isEmpty = true
                      · simp only [hse, hlt, ↓reduceIte] at h ⊢; exact h
                      · simp only [hse, Bool.false_eq_true, ↓reduceIte] at h; cases h
                    · simp only [hre, Bool.false_eq_true, ↓reduceIte] at h; cases h
                  · simp only [hfr, Bool.false_eq_true, ↓reduceIte] at h; cases h
                · simp only [hcok, Bool.false_eq_true, ↓reduceIte] at h; cases h
            | _ =>
              simp only [hBt] at hcopy h ⊢
              rw [hcopy] at h
              by_cases hcok : copyOk g.params s.values [⟨B.id, nextBlockFast f, 1⟩] none [] B = true
              · simp only [hcok, ↓reduceIte] at h
                by_cases hfr : allFreshIds f (s.values.head?.map (·.dst)) 4294967294 = true
                · simp only [hfr, ↓reduceIte] at h
                  obtain ⟨hvle, hble⟩ := allFreshIds_spec hfr
                  have hrv : runsFresh (nextValFast f) s.values = true :=
                    runsFresh_of_zero hrv0 fun r hr => hvle r.dst (by simp [hr])
                  have hlt : nextBlockFast f < 4294967295 := by omega
                  simp only [hrv, hcok, ↓reduceIte]
                  by_cases hre : s.results.isEmpty = true
                  · simp only [hre, ↓reduceIte] at h ⊢
                    by_cases hse : b.term.succs.isEmpty = true
                    · simp only [hse, hlt, ↓reduceIte] at h ⊢; exact h
                    · simp only [hse, Bool.false_eq_true, ↓reduceIte] at h; cases h
                  · simp only [hre, Bool.false_eq_true, ↓reduceIte] at h; cases h
                · simp only [hfr, Bool.false_eq_true, ↓reduceIte] at h; cases h
              · simp only [hcok, Bool.false_eq_true, ↓reduceIte] at h; cases h
          · simp only [hrv0, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h; cases h

/-- `NatMap`-accelerated `rebuild` (`rebuildFast_ok`). -/
def rebuildFast (structs : List (String × List Ty)) (f g : HFunc) (s : InlineSite) : Except String HFunc :=
  match s.shape with
  | .full => fullFast structs f g s
  | _ => do
    let fT ← simpleFast f g s
    simpleSideOkFast structs f g s
    pure fT

private theorem rebuildFast_ok {structs : List (String × List Ty)} {f g : HFunc} {s : InlineSite} {f' : HFunc}
    (h : rebuildFast structs f g s = .ok f') : rebuild structs f g s = .ok f' := by
  unfold rebuildFast at h
  unfold rebuild
  cases hs : s.shape with
  | full => rw [hs] at h; exact fullFast_ok h
  | _ =>
    rw [hs] at h
    obtain ⟨fT, hfT, h⟩ := bind_ok' h
    obtain ⟨u, hok, h⟩ := bind_ok' h
    cases u
    rw [simpleFast_eq] at hfT
    simp only [hfT, Bind.bind, Except.bind, simpleSideOkFast_ok hok]
    exact h

/-- `NatMap`-accelerated `siteWithDoms` using `rebuildFast` (`siteWithDomsFast_ok`). -/
def siteWithDomsFast (doms : List (String × Steps.DomTree)) (M : HModule) (ok : List String) (s : InlineSite) :
    Except String (HModule × List String) := do
  let some f := M.funcN s.caller | throw s!"no caller {s.caller}"
  let some g := M.funcN s.callee | throw s!"no callee {s.callee}"
  let ok ← ensureWithDoms doms ok g
  let ok ← (ensureWithDoms doms ok f).mapError (callerWhy f s)
  let f' ← rebuildFast M.structs f g s
  let ok' := if s.shape != .full || s.cont.isSome || noDanglingSuccs f' then ok else ok.filter (!nameEq · f.name)
  return (M.updateF [f'], ok')

private theorem siteWithDomsFast_ok {doms : List (String × Steps.DomTree)} {M : HModule} {ok : List String}
    {s : InlineSite} {p : HModule × List String}
    (h : siteWithDomsFast doms M ok s = .ok p) : siteWithDoms doms M ok s = .ok p := by
  unfold siteWithDomsFast at h
  unfold siteWithDoms
  cases hf : M.funcN s.caller with
  | none => rw [hf] at h; cases h
  | some f =>
    rw [hf] at h; dsimp only at h ⊢
    cases hg : M.funcN s.callee with
    | none => rw [hg] at h; cases h
    | some g =>
      rw [hg] at h; dsimp only at h ⊢
      obtain ⟨ok₁, h1, h⟩ := bind_ok' h
      obtain ⟨ok₂, h2, h⟩ := bind_ok' h
      obtain ⟨f', h3, h⟩ := bind_ok' h
      simp only [h1, h2, rebuildFast_ok h3, Bind.bind, Except.bind]
      exact h

/-- `NatMap`-accelerated `replayOkWithDoms` (`replayOkWithDomsFast_ok`). -/
def replayOkWithDomsFast (doms : List (String × Steps.DomTree)) :
    HModule → List String → Nat → List InlineSite → Except String (HModule × List String)
  | M, ok, _, [] => pure (M, ok)
  | M, ok, i, s :: ss => do
    let (M', ok') ← (siteWithDomsFast doms M ok s).mapError fun r => s!"site {i} ({s.caller} calls {s.callee}): {r}"
    replayOkWithDomsFast doms M' ok' (i + 1) ss

private theorem replayOkWithDomsFast_ok (doms : List (String × Steps.DomTree)) :
    ∀ {M : HModule} {ok : List String} {i : Nat} {ss : List InlineSite} {p : HModule × List String},
      replayOkWithDomsFast doms M ok i ss = .ok p → replayOkWithDoms doms M ok i ss = .ok p
  | _, _, _, [], _, h => h
  | M, ok, i, s :: ss, p, h => by
    simp only [replayOkWithDomsFast] at h
    simp only [replayOkWithDoms]
    obtain ⟨q, h1, h2⟩ := bind_ok' h
    have hsite : siteWithDomsFast doms M ok s = .ok q := by
      cases hs : siteWithDomsFast doms M ok s with
      | error e => rw [hs] at h1; cases h1
      | ok q' => rw [hs] at h1; cases h1; rfl
    have hsite' := siteWithDomsFast_ok hsite
    simp only [hsite', Except.mapError, Bind.bind, Except.bind]
    exact replayOkWithDomsFast_ok doms h2

/-- Boolean wrapper around `replayOkWithDomsFast` for `decide +kernel`. -/
def replayOkWithDomsB (doms : List (String × Steps.DomTree)) (M : HModule) (ok : List String)
    (i : Nat) (ss : List InlineSite) (M' : HModule) (ok' : List String) : Bool :=
  match replayOkWithDomsFast doms M ok i ss with
  | .ok (m, o) => decide (m = M' ∧ o = ok')
  | .error _ => false

/-- Extract `replayOkWithDoms` equality from `replayOkWithDomsB`. -/
theorem replayOkWithDoms_of_B {doms : List (String × Steps.DomTree)} {M : HModule} {ok : List String}
    {i : Nat} {ss : List InlineSite} {M' : HModule} {ok' : List String}
    (h : replayOkWithDomsB doms M ok i ss M' ok' = true) :
    replayOkWithDoms doms M ok i ss = .ok (M', ok') := by
  unfold replayOkWithDomsB at h
  cases hr : replayOkWithDomsFast doms M ok i ss with
  | error e => simp [hr] at h
  | ok p =>
    simp only [hr, decide_eq_true_eq] at h
    rcases p with ⟨m, o⟩
    obtain ⟨rfl, rfl⟩ := h
    exact replayOkWithDomsFast_ok doms hr

private theorem siteWithDoms_len {doms : List (String × Steps.DomTree)} {M : HModule} {ok : List String}
    {s : InlineSite} {M' : HModule} {ok' : List String}
    (h : siteWithDoms doms M ok s = .ok (M', ok')) : M'.funcs.length = M.funcs.length := by
  unfold siteWithDoms at h
  cases hf : M.funcN s.caller with
  | none => simp [hf] at h
  | some f =>
    cases hg : M.funcN s.callee with
    | none => simp [hf, hg] at h
    | some g =>
      simp only [hf, hg] at h
      obtain ⟨_, _, h⟩ := bind_ok' h
      obtain ⟨_, _, h⟩ := bind_ok' h
      obtain ⟨f', _, h⟩ := bind_ok' h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      rw [HModule.updateF_eq]
      exact List.length_map ..

private theorem replayOkWithDoms_len {doms : List (String × Steps.DomTree)} :
    ∀ {M : HModule} {ok : List String} {i : Nat} {ss : List InlineSite} {M' : HModule} {ok' : List String},
    replayOkWithDoms doms M ok i ss = .ok (M', ok') → M'.funcs.length = M.funcs.length
  | _, _, _, [], _, _, h => by
    simp only [replayOkWithDoms, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; rfl
  | M, ok, i, s :: ss, M', ok', h => by
    simp only [replayOkWithDoms] at h
    obtain ⟨⟨M₁, ok₁⟩, h₁, h₂⟩ := bind_ok' h
    cases hs : siteWithDoms doms M ok s with
    | error _ => simp [hs, Except.mapError] at h₁
    | ok p =>
      rcases p with ⟨M₁', ok₁'⟩
      simp only [hs, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at h₁
      obtain ⟨rfl, rfl⟩ := h₁
      exact (replayOkWithDoms_len h₂).trans (siteWithDoms_len hs)

private theorem siteWithDoms_frame {doms : List (String × Steps.DomTree)} {M : HModule} {ms : List Bool}
    {ok : List String} {s : InlineSite} {sub₁ : HModule} {ok₁ : List String}
    (hnd : (M.funcs.map (·.name)).Nodup)
    (h : siteWithDoms doms { M with funcs := selectMask ms M.funcs } ok s = .ok (sub₁, ok₁)) :
    siteWithDoms doms M ok s = .ok ({ M with funcs := patchMask ms M.funcs sub₁.funcs }, ok₁) ∧
      sub₁ = { M with funcs := selectMask ms (patchMask ms M.funcs sub₁.funcs) } ∧
      sub₁.funcs.length = (selectMask ms M.funcs).length ∧
      (patchMask ms M.funcs sub₁.funcs).map (·.name) = M.funcs.map (·.name) := by
  unfold siteWithDoms at h ⊢
  simp only [HModule.funcN_eq] at h ⊢
  cases hf : ({ M with funcs := selectMask ms M.funcs } : HModule).func? s.caller with
  | none => simp [hf] at h
  | some f =>
    have hfM : M.func? s.caller = some f := find?_selectMask_eq hnd hf
    cases hg : ({ M with funcs := selectMask ms M.funcs } : HModule).func? s.callee with
    | none => simp [hf, hg] at h
    | some g =>
      have hgM : M.func? s.callee = some g := find?_selectMask_eq hnd hg
      simp only [hf, hg, hfM, hgM] at h ⊢
      obtain ⟨ok_a, he1, h⟩ := bind_ok' h
      obtain ⟨ok_b, he2, h⟩ := bind_ok' h
      obtain ⟨f', hr, h⟩ := bind_ok' h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hfn : f'.name = f.name := rebuild_name' hr
      have hmem : f'.name ∈ (selectMask ms M.funcs).map (·.name) := by
        rw [hfn]
        exact List.mem_map_of_mem (List.mem_of_find?_eq_some hf)
      let sub0 : HModule := { M with funcs := selectMask ms M.funcs }
      have hsubf : (sub0.updateF [f']).funcs =
          (selectMask ms M.funcs).map (fun g => ([f'].find? (·.name == g.name)).getD g) := by
        rw [HModule.updateF_eq]; rfl
      have hMf : (M.updateF [f']).funcs =
          M.funcs.map (fun g => ([f'].find? (·.name == g.name)).getD g) := by
        rw [HModule.updateF_eq]; rfl
      have hpatch : patchMask ms M.funcs (sub0.updateF [f']).funcs = (M.updateF [f']).funcs := by
        rw [hsubf, hMf]
        exact patchMask_update_single f' hnd hmem
      have hlen : (sub0.updateF [f']).funcs.length = (selectMask ms M.funcs).length := by
        rw [hsubf, List.length_map]
      have hMeq : M.updateF [f'] = { M with funcs := patchMask ms M.funcs (sub0.updateF [f']).funcs } := by
        rw [hpatch, HModule.updateF_eq]
        rfl
      refine ⟨?_, ?_, hlen, ?_⟩
      · simp only [he1, Bind.bind, Except.bind, he2, hr, Pure.pure, Except.pure]
        exact congrArg Except.ok (Prod.ext hMeq rfl)
      · show sub0.updateF [f'] = { M with funcs := selectMask ms (patchMask ms M.funcs (sub0.updateF [f']).funcs) }
        rw [hpatch, hMf, ← update_single_selectMask, ← hsubf, HModule.updateF_eq]
        rfl
      · show (patchMask ms M.funcs (sub0.updateF [f']).funcs).map (·.name) = M.funcs.map (·.name)
        rw [hpatch, hMf]
        exact update_single_map f' M.funcs

/-- Frame theorem for `replayOkWithDoms` on masked sub-modules. -/
theorem replayOkWithDoms_frame {doms : List (String × Steps.DomTree)} :
    ∀ {M : HModule} {ms : List Bool} {ok : List String} {i : Nat}
    {ss : List InlineSite} {sub' : HModule} {ok' : List String},
    (M.funcs.map (·.name)).Nodup →
    replayOkWithDoms doms { M with funcs := selectMask ms M.funcs } ok i ss = .ok (sub', ok') →
    replayOkWithDoms doms M ok i ss = .ok ({ M with funcs := patchMask ms M.funcs sub'.funcs }, ok') ∧
      (patchMask ms M.funcs sub'.funcs).map (·.name) = M.funcs.map (·.name)
  | M, ms, ok, i, [], sub', ok', _, h => by
    simp only [replayOkWithDoms, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [replayOkWithDoms, pure, Except.pure, patchMask_selectMask_self, and_self]
  | M, ms, ok, i, s :: ss, sub', ok', hnd, h => by
    simp only [replayOkWithDoms] at h ⊢
    obtain ⟨⟨sub₁, ok₁⟩, h₁, h₂⟩ := bind_ok' h
    cases hs : siteWithDoms doms { M with funcs := selectMask ms M.funcs } ok s with
    | error e => simp [hs, Except.mapError] at h₁
    | ok p =>
      rcases p with ⟨sub₁', ok₁'⟩
      simp only [hs, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at h₁
      obtain ⟨rfl, rfl⟩ := h₁
      obtain ⟨hsiteM, hsub₁, hlen₁, hnames₁⟩ := siteWithDoms_frame hnd hs
      let M₁ : HModule := { M with funcs := patchMask ms M.funcs sub₁'.funcs }
      have hnd₁ : (M₁.funcs.map (·.name)).Nodup := by
        show ((patchMask ms M.funcs sub₁'.funcs).map (·.name)).Nodup
        rw [hnames₁]
        exact hnd
      have hsub₁' : sub₁' = { M₁ with funcs := selectMask ms M₁.funcs } := hsub₁
      rw [hsub₁'] at h₂
      have hlen' : sub'.funcs.length = (selectMask ms M.funcs).length := by
        have hl := replayOkWithDoms_len h₂
        rw [← hsub₁'] at hl
        exact hl.trans hlen₁
      obtain ⟨hrec, hrecN⟩ := replayOkWithDoms_frame hnd₁ h₂
      have hpm : patchMask ms M₁.funcs sub'.funcs = patchMask ms M.funcs sub'.funcs :=
        patchMask_patchMask ms M.funcs sub₁'.funcs sub'.funcs hlen₁ hlen'
      refine ⟨?_, ?_⟩
      · simp only [hsiteM, Except.mapError]
        show replayOkWithDoms doms M₁ ok₁' (i + 1) ss =
          .ok ({ M with funcs := patchMask ms M.funcs sub'.funcs }, ok')
        rw [hrec]
        congr 2
        rw [hpm]
      · rw [← hpm, hrecN]
        exact hnames₁

/-- Lift a chunk proof `replayOkWithDoms doms sub ok i ss = .ok (sub', ok')` to full modules `M` and `M'`. -/
theorem replayOkWithDoms_frame_chunk {doms : List (String × Steps.DomTree)} {M M' sub sub' : HModule}
    {ms : List Bool} {ok ok' : List String} {i : Nat} {ss : List InlineSite}
    (hnd : (M.funcs.map (·.name)).Nodup)
    (hm : MaskChunk ms M.funcs M'.funcs sub.funcs sub'.funcs)
    (hM' : { M with funcs := M'.funcs } = M')
    (hsub : { M with funcs := sub.funcs } = sub)
    (hres : replayOkWithDoms doms sub ok i ss = .ok (sub', ok')) :
    replayOkWithDoms doms M ok i ss = .ok (M', ok') ∧ M'.funcs.map (·.name) = M.funcs.map (·.name) := by
  have hres' : replayOkWithDoms doms { M with funcs := selectMask ms M.funcs } ok i ss = .ok (sub', ok') := by
    rw [hm.sel, hsub]; exact hres
  obtain ⟨hr, hn⟩ := replayOkWithDoms_frame hnd hres'
  rw [hm.pat] at hr hn
  rw [hM'] at hr
  exact ⟨hr, hn⟩

/-- A sequence of `replayOkWithDoms` chunks stepping from `(M₀, ok₀)` to `(M₁, ok₁)`, each chunk
    carrying its own local `DomTree` witness list. -/
inductive ReplaySteps : HModule → List String → HModule → List String → Prop where
  | nil (M : HModule) (ok : List String) : ReplaySteps M ok M ok
  | step {M₀ M₁ : HModule} {ok₀ ok₁ : List String} {doms : List (String × Steps.DomTree)}
      {i : Nat} {ss : List InlineSite}
      (h : replayOkWithDoms doms M₀ ok₀ i ss = .ok (M₁, ok₁)) : ReplaySteps M₀ ok₀ M₁ ok₁
  | trans {M₀ M₁ M₂ : HModule} {ok₀ ok₁ ok₂ : List String}
      (h₁ : ReplaySteps M₀ ok₀ M₁ ok₁) (h₂ : ReplaySteps M₁ ok₁ M₂ ok₂) : ReplaySteps M₀ ok₀ M₂ ok₂

/-! ## Positional `List Bool` `ok` mask for fast chunk framing

Replacing `ok : List String` (160+ long function names) with a positional `ok : List Bool` mask
aligned with `M.funcs` lets each inline chunk frame `ok` via `selectMask`/`patchMask` down to
2–10 booleans, eliminating O(|M|) string scanning in `ensure` and ~0.8 s per chunk of `List String`
equality checking in `decide +kernel`. -/

/-- Find a function by name in `fs` together with its positional index starting from `off`. -/
def findFuncIdx (nm : String) : Nat → List HFunc → Option (Nat × HFunc)
  | _, [] => none
  | off, f :: fs => if nameEq f.name nm then some (off, f) else findFuncIdx nm (off + 1) fs

/-- Set position `idx` of a `List Bool` to `v`. -/
def setBoolAt : Nat → Bool → List Bool → List Bool
  | _, _, [] => []
  | 0, v, _ :: bs => v :: bs
  | n + 1, v, b :: bs => b :: setBoolAt n v bs

/-- Replace the function at position `idx` in `fs` with `f'`. -/
def setFuncAt : Nat → HFunc → List HFunc → List HFunc
  | _, _, [] => []
  | 0, f', _ :: fs => f' :: fs
  | n + 1, f', f :: fs => f :: setFuncAt n f' fs

/-- Verify or record `hPre` for function `h` at position `idx` in `ok : List Bool`, using `doms` when present. -/
def ensureMaskWithDoms (doms : List (String × Steps.DomTree)) (ok : List Bool) (idx : Nat) (h : HFunc) :
    Except String (List Bool) :=
  if ok.getD idx false then pure ok
  else match doms.find? (fun p => nameEq p.1 h.name) with
    | some (_, T) =>
      if hPreWith h.skel T then pure (setBoolAt idx true ok)
      else throw s!"{h.name} fails hPreWith"
    | none =>
      if hPre h then pure (setBoolAt idx true ok)
      else throw s!"{h.name} is not in strict SSA form"

/-- Single-site inline step with positional `ok : List Bool` mask and precomputed `doms`. -/
def siteMaskWithDoms (doms : List (String × Steps.DomTree)) (M : HModule) (ok : List Bool) (s : InlineSite) :
    Except String (HModule × List Bool) := do
  let some (ci, f) := findFuncIdx s.caller 0 M.funcs | throw s!"no caller {s.caller}"
  let some (gi, g) := findFuncIdx s.callee 0 M.funcs | throw s!"no callee {s.callee}"
  let ok ← ensureMaskWithDoms doms ok gi g
  let ok ← ensureMaskWithDoms doms ok ci f
  let f' ← rebuild M.structs f g s
  let ok' := if s.shape != .full || s.cont.isSome || noDanglingSuccs f' then ok else setBoolAt ci false ok
  return ({ M with funcs := setFuncAt ci f' M.funcs }, ok')

/-- Fast `siteMaskWithDoms` using `rebuildFast` (`siteMaskWithDomsFast_ok`). -/
def siteMaskWithDomsFast (doms : List (String × Steps.DomTree)) (M : HModule) (ok : List Bool) (s : InlineSite) :
    Except String (HModule × List Bool) := do
  let some (ci, f) := findFuncIdx s.caller 0 M.funcs | throw s!"no caller {s.caller}"
  let some (gi, g) := findFuncIdx s.callee 0 M.funcs | throw s!"no callee {s.callee}"
  let ok ← ensureMaskWithDoms doms ok gi g
  let ok ← ensureMaskWithDoms doms ok ci f
  let f' ← rebuildFast M.structs f g s
  let ok' := if s.shape != .full || s.cont.isSome || noDanglingSuccs f' then ok else setBoolAt ci false ok
  return ({ M with funcs := setFuncAt ci f' M.funcs }, ok')

/-- Replay sites with positional `ok : List Bool` mask and precomputed `doms`. -/
def replayMaskWithDoms (doms : List (String × Steps.DomTree)) :
    HModule → List Bool → Nat → List InlineSite → Except String (HModule × List Bool)
  | M, ok, _, [] => pure (M, ok)
  | M, ok, i, s :: ss => do
    let (M', ok') ← (siteMaskWithDoms doms M ok s).mapError fun r => s!"site {i} ({s.caller} calls {s.callee}): {r}"
    replayMaskWithDoms doms M' ok' (i + 1) ss

/-- Fast `replayMaskWithDoms` using `siteMaskWithDomsFast` (`replayMaskWithDomsFast_ok`). -/
def replayMaskWithDomsFast (doms : List (String × Steps.DomTree)) :
    HModule → List Bool → Nat → List InlineSite → Except String (HModule × List Bool)
  | M, ok, _, [] => pure (M, ok)
  | M, ok, i, s :: ss => do
    let (M', ok') ← (siteMaskWithDomsFast doms M ok s).mapError fun r => s!"site {i} ({s.caller} calls {s.callee}): {r}"
    replayMaskWithDomsFast doms M' ok' (i + 1) ss

/-- Boolean wrapper around `replayMaskWithDomsFast` for `decide +kernel`, comparing only `funcs` and `ok`. -/
def replayMaskWithDomsB (doms : List (String × Steps.DomTree)) (M : HModule) (ok : List Bool)
    (i : Nat) (ss : List InlineSite) (M' : HModule) (ok' : List Bool) : Bool :=
  match replayMaskWithDomsFast doms M ok i ss with
  | .ok (m, o) => (m.funcs == M'.funcs) && (o == ok')
  | .error _ => false

private theorem siteMaskWithDomsFast_ok {doms : List (String × Steps.DomTree)} {M : HModule} {ok : List Bool}
    {s : InlineSite} {p : HModule × List Bool}
    (h : siteMaskWithDomsFast doms M ok s = .ok p) : siteMaskWithDoms doms M ok s = .ok p := by
  unfold siteMaskWithDomsFast at h
  unfold siteMaskWithDoms
  cases hf : findFuncIdx s.caller 0 M.funcs with
  | none => rw [hf] at h; cases h
  | some p1 =>
    rw [hf] at h; dsimp only at h ⊢
    cases hg : findFuncIdx s.callee 0 M.funcs with
    | none => rw [hg] at h; cases h
    | some p2 =>
      rw [hg] at h; dsimp only at h ⊢
      obtain ⟨ok₁, h1, h⟩ := bind_ok' h
      obtain ⟨ok₂, h2, h⟩ := bind_ok' h
      obtain ⟨f', h3, h⟩ := bind_ok' h
      simp only [h1, h2, rebuildFast_ok h3, Bind.bind, Except.bind]
      exact h

private theorem replayMaskWithDomsFast_ok (doms : List (String × Steps.DomTree)) :
    ∀ {M : HModule} {ok : List Bool} {i : Nat} {ss : List InlineSite} {p : HModule × List Bool},
      replayMaskWithDomsFast doms M ok i ss = .ok p → replayMaskWithDoms doms M ok i ss = .ok p
  | _, _, _, [], _, h => h
  | M, ok, i, s :: ss, p, h => by
    simp only [replayMaskWithDomsFast] at h
    simp only [replayMaskWithDoms]
    obtain ⟨q, h1, h2⟩ := bind_ok' h
    have hsite : siteMaskWithDomsFast doms M ok s = .ok q := by
      cases hs : siteMaskWithDomsFast doms M ok s with
      | error _ => rw [hs] at h1; cases h1
      | ok q' => rw [hs] at h1; cases h1; rfl
    simp only [siteMaskWithDomsFast_ok hsite, Except.mapError, Bind.bind, Except.bind]
    exact replayMaskWithDomsFast_ok doms h2

private theorem siteMaskWithDoms_fields {doms : List (String × Steps.DomTree)} {M : HModule} {ok : List Bool}
    {s : InlineSite} {M' : HModule} {ok' : List Bool}
    (h : siteMaskWithDoms doms M ok s = .ok (M', ok')) :
    M'.structs = M.structs ∧ M'.fixedLimit = M.fixedLimit ∧ M'.globals = M.globals := by
  unfold siteMaskWithDoms at h
  cases hf : findFuncIdx s.caller 0 M.funcs with
  | none => rw [hf] at h; cases h
  | some p1 =>
    rw [hf] at h; dsimp only at h
    cases hg : findFuncIdx s.callee 0 M.funcs with
    | none => rw [hg] at h; cases h
    | some p2 =>
      rw [hg] at h; dsimp only at h
      obtain ⟨_, _, h⟩ := bind_ok' h
      obtain ⟨_, _, h⟩ := bind_ok' h
      obtain ⟨_, _, h⟩ := bind_ok' h
      cases h; exact ⟨rfl, rfl, rfl⟩

private theorem replayMaskWithDoms_fields (doms : List (String × Steps.DomTree)) :
    ∀ {M : HModule} {ok : List Bool} {i : Nat} {ss : List InlineSite} {M' : HModule} {ok' : List Bool},
      replayMaskWithDoms doms M ok i ss = .ok (M', ok') →
        M'.structs = M.structs ∧ M'.fixedLimit = M.fixedLimit ∧ M'.globals = M.globals
  | _, _, _, [], _, _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | M, ok, i, s :: ss, M', ok', h => by
    simp only [replayMaskWithDoms] at h
    obtain ⟨⟨M₁, ok₁⟩, h1, h2⟩ := bind_ok' h
    have hsite : siteMaskWithDoms doms M ok s = .ok (M₁, ok₁) := by
      cases hs : siteMaskWithDoms doms M ok s with
      | error _ => rw [hs] at h1; cases h1
      | ok q' => rw [hs] at h1; cases h1; rfl
    obtain ⟨hs1, hl1, hg1⟩ := siteMaskWithDoms_fields hsite
    obtain ⟨hs2, hl2, hg2⟩ := replayMaskWithDoms_fields doms h2
    exact ⟨hs2.trans hs1, hl2.trans hl1, hg2.trans hg1⟩

/-- Extract `replayMaskWithDoms` equality from `replayMaskWithDomsB`, given unchanged module headers. -/
theorem replayMaskWithDoms_of_B {doms : List (String × Steps.DomTree)} {M : HModule} {ok : List Bool}
    {i : Nat} {ss : List InlineSite} {M' : HModule} {ok' : List Bool}
    (hM' : { M with funcs := M'.funcs } = M')
    (h : replayMaskWithDomsB doms M ok i ss M' ok' = true) :
    replayMaskWithDoms doms M ok i ss = .ok (M', ok') := by
  unfold replayMaskWithDomsB at h
  cases hr : replayMaskWithDomsFast doms M ok i ss with
  | error _ => simp [hr] at h
  | ok p =>
    simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
    rcases p with ⟨m, o⟩
    obtain ⟨hf, rfl⟩ := h
    have hr' := replayMaskWithDomsFast_ok doms hr
    obtain ⟨hs, hl, hg⟩ := replayMaskWithDoms_fields doms hr'
    have hm : m = M' := by
      rw [← hM']
      cases m; cases M
      simp only at hs hl hg hf
      subst hs; subst hl; subst hg; subst hf; rfl
    rw [hm] at hr'
    exact hr'

private inductive MaskPos : List Bool → Nat → Nat → Prop where
  | here (ms : List Bool) : MaskPos (true :: ms) 0 0
  | stepT {ms : List Bool} {si fi : Nat} (h : MaskPos ms si fi) : MaskPos (true :: ms) (si + 1) (fi + 1)
  | stepF {ms : List Bool} {si fi : Nat} (h : MaskPos ms si fi) : MaskPos (false :: ms) si (fi + 1)

private theorem MaskPos.getD_eq {ms : List Bool} {si fi : Nat} (h : MaskPos ms si fi) :
    ∀ (ok : List Bool), (selectMask ms ok).getD si false = ok.getD fi false := by
  induction h with
  | here ms => intro ok; cases ok <;> rfl
  | stepT _ ih => intro ok; cases ok with | nil => rfl | cons b bs => exact ih bs
  | stepF _ ih => intro ok; cases ok with | nil => rfl | cons b bs => exact ih bs

private theorem MaskPos.patch_setBool {ms : List Bool} {si fi : Nat} (h : MaskPos ms si fi) (v : Bool) :
    ∀ (ok : List Bool), patchMask ms ok (setBoolAt si v (selectMask ms ok)) = setBoolAt fi v ok := by
  induction h with
  | here ms =>
    intro ok; cases ok with
    | nil => rfl
    | cons b bs => simp only [selectMask, setBoolAt, patchMask, patchMask_selectMask_self]
  | stepT _ ih =>
    intro ok; cases ok with
    | nil => rfl
    | cons b bs => simp only [selectMask, setBoolAt, patchMask, ih bs]
  | stepF _ ih =>
    intro ok; cases ok with
    | nil => rfl
    | cons b bs => simp only [selectMask, setBoolAt, patchMask, ih bs]

private theorem MaskPos.select_setBool {ms : List Bool} {si fi : Nat} (h : MaskPos ms si fi) (v : Bool) :
    ∀ (ok : List Bool), selectMask ms (setBoolAt fi v ok) = setBoolAt si v (selectMask ms ok) := by
  induction h with
  | here ms => intro ok; cases ok <;> rfl
  | stepT _ ih => intro ok; cases ok with | nil => rfl | cons b bs => simp only [setBoolAt, selectMask, ih bs]
  | stepF _ ih =>
    intro ok; cases ok with
    | nil => rename_i si' _ _; cases si' <;> rfl
    | cons b bs => simp only [setBoolAt, selectMask, ih bs]

private theorem MaskPos.patch_setFunc {ms : List Bool} {si fi : Nat} (h : MaskPos ms si fi) (f' : HFunc) :
    ∀ (fs : List HFunc), patchMask ms fs (setFuncAt si f' (selectMask ms fs)) = setFuncAt fi f' fs := by
  induction h with
  | here ms =>
    intro fs; cases fs with
    | nil => rfl
    | cons x xs => simp only [selectMask, setFuncAt, patchMask, patchMask_selectMask_self]
  | stepT _ ih =>
    intro fs; cases fs with
    | nil => rfl
    | cons x xs => simp only [selectMask, setFuncAt, patchMask, ih xs]
  | stepF _ ih =>
    intro fs; cases fs with
    | nil => rfl
    | cons x xs => simp only [selectMask, setFuncAt, patchMask, ih xs]

private theorem MaskPos.select_setFunc {ms : List Bool} {si fi : Nat} (h : MaskPos ms si fi) (f' : HFunc) :
    ∀ (fs : List HFunc), selectMask ms (setFuncAt fi f' fs) = setFuncAt si f' (selectMask ms fs) := by
  induction h with
  | here ms => intro fs; cases fs <;> rfl
  | stepT _ ih => intro fs; cases fs with | nil => rfl | cons x xs => simp only [setFuncAt, selectMask, ih xs]
  | stepF _ ih =>
    intro fs; cases fs with
    | nil => rename_i si' _ _; cases si' <;> rfl
    | cons x xs => simp only [setFuncAt, selectMask, ih xs]

private theorem findFuncIdx_shift (nm : String) : ∀ (off : Nat) (fs : List HFunc) (i : Nat) (f : HFunc),
    findFuncIdx nm off fs = some (i, f) ↔ ∃ j, i = off + j ∧ findFuncIdx nm 0 fs = some (j, f)
  | off, [], i, f => by simp [findFuncIdx]
  | off, x :: xs, i, f => by
    simp only [findFuncIdx, Nat.zero_add]
    by_cases h : nameEq x.name nm = true
    · simp only [h, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨0, by omega, rfl, rfl⟩
      · rintro ⟨j, rfl, rfl, rfl⟩; exact ⟨by omega, rfl⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [findFuncIdx_shift nm (off + 1) xs i f]
      constructor
      · rintro ⟨j, rfl, hj⟩
        exact ⟨j + 1, by omega, (findFuncIdx_shift nm 1 xs (j + 1) f).mpr ⟨j, by omega, hj⟩⟩
      · rintro ⟨k, rfl, hk⟩
        obtain ⟨j, rfl, hj⟩ := (findFuncIdx_shift nm 1 xs k f).mp hk
        exact ⟨j, by omega, hj⟩

private theorem findFuncIdx_mem {nm : String} : ∀ {off : Nat} {fs : List HFunc} {i : Nat} {f : HFunc},
    findFuncIdx nm off fs = some (i, f) → f ∈ fs ∧ f.name = nm
  | _, [], _, _, h => by cases h
  | off, x :: xs, i, f, h => by
    simp only [findFuncIdx] at h
    split at h
    · rename_i hne
      cases h
      exact ⟨List.mem_cons_self .., beq_iff_eq.mp (nameEq_eq x.name nm ▸ hne)⟩
    · obtain ⟨hm, hn⟩ := findFuncIdx_mem h
      exact ⟨List.mem_cons_of_mem _ hm, hn⟩

private theorem findFuncIdx_getElem? {nm : String} : ∀ {off : Nat} {fs : List HFunc} {i : Nat} {f : HFunc},
    findFuncIdx nm off fs = some (i, f) → off ≤ i ∧ fs[i - off]? = some f ∧ f.name = nm
  | _, [], _, _, h => by cases h
  | off, x :: xs, i, f, h => by
    simp only [findFuncIdx] at h
    split at h
    · rename_i hne
      cases h
      exact ⟨Nat.le_refl _, by simp, beq_iff_eq.mp (nameEq_eq x.name nm ▸ hne)⟩
    · obtain ⟨hle, hg, hn⟩ := findFuncIdx_getElem? h
      refine ⟨by omega, ?_, hn⟩
      have heq : i - off = (i - (off + 1)) + 1 := by omega
      rw [heq]; exact hg

private theorem findFuncIdx_selectMask (nm : String) : ∀ {ms : List Bool} {fs : List HFunc} {si : Nat} {f : HFunc},
    (fs.map (·.name)).Nodup → findFuncIdx nm 0 (selectMask ms fs) = some (si, f) →
      ∃ fi, MaskPos ms si fi ∧ findFuncIdx nm 0 fs = some (fi, f)
  | [], _, _, _, _, h => by simp [selectMask, findFuncIdx] at h
  | _ :: _, [], _, _, _, h => by simp [selectMask, findFuncIdx] at h
  | true :: ms, x :: xs, si, f, hnd, h => by
    simp only [selectMask, findFuncIdx] at h ⊢
    by_cases hx : nameEq x.name nm = true
    · simp only [hx, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, MaskPos.here ms, rfl, rfl⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨j, rfl, hj⟩ := (findFuncIdx_shift nm 1 (selectMask ms xs) si f).mp h
      obtain ⟨fi, hmp, hfi⟩ := findFuncIdx_selectMask nm (List.nodup_cons.mp hnd).2 hj
      rw [Nat.add_comm 1 j]
      exact ⟨fi + 1, MaskPos.stepT hmp, (findFuncIdx_shift nm 1 xs (fi + 1) f).mpr ⟨fi, by omega, hfi⟩⟩
  | false :: ms, x :: xs, si, f, hnd, h => by
    simp only [selectMask] at h
    obtain ⟨hm, hfn⟩ := findFuncIdx_mem h
    have hmem : f ∈ xs := mem_selectMask hm
    have hne : x.name ≠ nm := by
      intro heq
      have h1 : nm ∈ xs.map (·.name) := hfn ▸ List.mem_map_of_mem hmem
      rw [← heq] at h1
      exact (List.nodup_cons.mp hnd).1 h1
    have hbf : nameEq x.name nm = false := by
      cases hq : nameEq x.name nm with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp (nameEq_eq x.name nm ▸ hq)) hne
    simp only [findFuncIdx, hbf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fi, hmp, hfi⟩ := findFuncIdx_selectMask nm (List.nodup_cons.mp hnd).2 h
    exact ⟨fi + 1, MaskPos.stepF hmp, (findFuncIdx_shift nm 1 xs (fi + 1) f).mpr ⟨fi, by omega, hfi⟩⟩

private theorem setBoolAt_length : ∀ (i : Nat) (v : Bool) (bs : List Bool), (setBoolAt i v bs).length = bs.length
  | 0, _, [] => rfl
  | _ + 1, _, [] => rfl
  | 0, _, _ :: _ => rfl
  | n + 1, v, _ :: bs => congrArg Nat.succ (setBoolAt_length n v bs)

private theorem setFuncAt_length : ∀ (i : Nat) (f' : HFunc) (fs : List HFunc), (setFuncAt i f' fs).length = fs.length
  | 0, _, [] => rfl
  | _ + 1, _, [] => rfl
  | 0, _, _ :: _ => rfl
  | n + 1, f', _ :: fs => congrArg Nat.succ (setFuncAt_length n f' fs)

private theorem setFuncAt_map_name : ∀ {i : Nat} {f f' : HFunc} {fs : List HFunc},
    fs[i]? = some f → f'.name = f.name → (setFuncAt i f' fs).map (·.name) = fs.map (·.name)
  | _, _, _, [], h, _ => by simp at h
  | 0, _, f', x :: xs, h, hn => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [setFuncAt, hn]
  | n + 1, f, f', x :: xs, h, hn => by
    simp only [List.getElem?_cons_succ] at h
    simp only [setFuncAt, List.map_cons, setFuncAt_map_name h hn]

private theorem ensureMaskWithDoms_len {doms : List (String × Steps.DomTree)} {ok a : List Bool}
    {idx : Nat} {fn : HFunc} (he : ensureMaskWithDoms doms ok idx fn = .ok a) : a.length = ok.length := by
  unfold ensureMaskWithDoms at he
  split at he
  · cases he; rfl
  · split at he <;> split at he <;> cases he <;> exact setBoolAt_length ..

private theorem ensureMaskWithDoms_frame {doms : List (String × Steps.DomTree)} {ms : List Bool}
    {ok subOk₁ : List Bool} {si fi : Nat} {h : HFunc}
    (hmp : MaskPos ms si fi)
    (he : ensureMaskWithDoms doms (selectMask ms ok) si h = .ok subOk₁) :
    ∃ ok₁, ensureMaskWithDoms doms ok fi h = .ok ok₁ ∧
      subOk₁ = selectMask ms ok₁ ∧ ok₁ = patchMask ms ok subOk₁ := by
  unfold ensureMaskWithDoms at he ⊢
  rw [hmp.getD_eq ok] at he
  by_cases hg : ok.getD fi false = true
  · simp only [hg, ↓reduceIte] at he ⊢
    cases he
    exact ⟨ok, rfl, rfl, (patchMask_selectMask_self ms ok).symm⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte] at he ⊢
    cases hf : doms.find? (fun p => nameEq p.1 h.name) with
    | some p =>
      rw [hf] at he; dsimp only at he ⊢
      by_cases hp : hPreWith h.skel p.2 = true
      · simp only [hp, ↓reduceIte] at he ⊢
        cases he
        exact ⟨setBoolAt fi true ok, rfl, (hmp.select_setBool true ok).symm, (hmp.patch_setBool true ok).symm⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at he; cases he
    | none =>
      rw [hf] at he; dsimp only at he ⊢
      by_cases hp : hPre h = true
      · simp only [hp, ↓reduceIte] at he ⊢
        cases he
        exact ⟨setBoolAt fi true ok, rfl, (hmp.select_setBool true ok).symm, (hmp.patch_setBool true ok).symm⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at he; cases he

private theorem siteMaskWithDoms_len {doms : List (String × Steps.DomTree)} {M : HModule} {ok : List Bool}
    {s : InlineSite} {M' : HModule} {ok' : List Bool}
    (h : siteMaskWithDoms doms M ok s = .ok (M', ok')) :
    M'.funcs.length = M.funcs.length ∧ ok'.length = ok.length := by
  unfold siteMaskWithDoms at h
  cases hf : findFuncIdx s.caller 0 M.funcs with
  | none => rw [hf] at h; cases h
  | some p1 =>
    rw [hf] at h; dsimp only at h
    cases hg : findFuncIdx s.callee 0 M.funcs with
    | none => rw [hg] at h; cases h
    | some p2 =>
      rw [hg] at h; dsimp only at h
      obtain ⟨ok₁, h1, h⟩ := bind_ok' h
      obtain ⟨ok₂, h2, h⟩ := bind_ok' h
      obtain ⟨f', _, h⟩ := bind_ok' h
      cases h
      have hl1 : ok₁.length = ok.length := ensureMaskWithDoms_len h1
      have hl2 : ok₂.length = ok₁.length := ensureMaskWithDoms_len h2
      refine ⟨setFuncAt_length .., ?_⟩
      split
      · exact hl2.trans hl1
      · exact (setBoolAt_length ..).trans (hl2.trans hl1)

private theorem replayMaskWithDoms_len {doms : List (String × Steps.DomTree)} :
    ∀ {M : HModule} {ok : List Bool} {i : Nat} {ss : List InlineSite} {M' : HModule} {ok' : List Bool},
      replayMaskWithDoms doms M ok i ss = .ok (M', ok') →
        M'.funcs.length = M.funcs.length ∧ ok'.length = ok.length
  | _, _, _, [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | M, ok, i, s :: ss, M', ok', h => by
    simp only [replayMaskWithDoms] at h
    obtain ⟨⟨M₁, ok₁⟩, h1, h2⟩ := bind_ok' h
    have hsite : siteMaskWithDoms doms M ok s = .ok (M₁, ok₁) := by
      cases hs : siteMaskWithDoms doms M ok s with
      | error _ => rw [hs] at h1; cases h1
      | ok q => rw [hs] at h1; cases h1; rfl
    obtain ⟨hf1, ho1⟩ := siteMaskWithDoms_len hsite
    obtain ⟨hf2, ho2⟩ := replayMaskWithDoms_len h2
    exact ⟨hf2.trans hf1, ho2.trans ho1⟩

private theorem siteMaskWithDoms_frame {doms : List (String × Steps.DomTree)} {M : HModule} {ms ok : List Bool}
    {s : InlineSite} {sub₁ : HModule} {subOk₁ : List Bool}
    (hnd : (M.funcs.map (·.name)).Nodup)
    (h : siteMaskWithDoms doms { M with funcs := selectMask ms M.funcs } (selectMask ms ok) s = .ok (sub₁, subOk₁)) :
    siteMaskWithDoms doms M ok s = .ok ({ M with funcs := patchMask ms M.funcs sub₁.funcs }, patchMask ms ok subOk₁) ∧
      sub₁ = { M with funcs := selectMask ms (patchMask ms M.funcs sub₁.funcs) } ∧
      subOk₁ = selectMask ms (patchMask ms ok subOk₁) ∧
      sub₁.funcs.length = (selectMask ms M.funcs).length ∧
      subOk₁.length = (selectMask ms ok).length ∧
      (patchMask ms M.funcs sub₁.funcs).map (·.name) = M.funcs.map (·.name) := by
  unfold siteMaskWithDoms at h ⊢
  cases hf : findFuncIdx s.caller 0 (selectMask ms M.funcs) with
  | none => rw [hf] at h; cases h
  | some p1 =>
    rcases p1 with ⟨sci, f⟩
    obtain ⟨fci, hmpc, hfc⟩ := findFuncIdx_selectMask s.caller hnd hf
    cases hg : findFuncIdx s.callee 0 (selectMask ms M.funcs) with
    | none => rw [hf, hg] at h; cases h
    | some p2 =>
      rcases p2 with ⟨sgi, g⟩
      obtain ⟨fgi, hmpg, hfg⟩ := findFuncIdx_selectMask s.callee hnd hg
      simp only [hf, hg, hfc, hfg] at h ⊢
      obtain ⟨subOk_a, he1, h⟩ := bind_ok' h
      obtain ⟨ok_a, he1M, hsa, hpa⟩ := ensureMaskWithDoms_frame hmpg he1
      rw [hsa] at h
      obtain ⟨subOk_b, he2, h⟩ := bind_ok' h
      obtain ⟨ok_b, he2M, hsb, hpb⟩ := ensureMaskWithDoms_frame hmpc he2
      obtain ⟨f', hr, h⟩ := bind_ok' h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hfn : f'.name = f.name := rebuild_name' hr
      have hget := (findFuncIdx_getElem? hfc).2.1
      simp only [Nat.sub_zero] at hget
      have hpf : patchMask ms M.funcs (setFuncAt sci f' (selectMask ms M.funcs)) = setFuncAt fci f' M.funcs :=
        hmpc.patch_setFunc f' M.funcs
      have hsf : selectMask ms (setFuncAt fci f' M.funcs) = setFuncAt sci f' (selectMask ms M.funcs) :=
        hmpc.select_setFunc f' M.funcs
      have hok_a_len : subOk_a.length = (selectMask ms ok).length :=
        ensureMaskWithDoms_len he1
      have hok_b_len : subOk_b.length = (selectMask ms ok).length := by
        have hlen2 : subOk_b.length = (selectMask ms ok_a).length := ensureMaskWithDoms_len he2
        rw [← hsa] at hlen2
        exact hlen2.trans hok_a_len
      have hpatch_b : patchMask ms ok subOk_b = ok_b := by
        rw [hpb, hpa]
        exact (patchMask_patchMask ms ok subOk_a subOk_b hok_a_len hok_b_len).symm
      have hcond : ∀ cond : Bool,
          patchMask ms ok (if cond = true then subOk_b else setBoolAt sci false subOk_b) =
            (if cond = true then ok_b else setBoolAt fci false ok_b) ∧
          (if cond = true then subOk_b else setBoolAt sci false subOk_b) =
            selectMask ms (if cond = true then ok_b else setBoolAt fci false ok_b) ∧
          (if cond = true then subOk_b else setBoolAt sci false subOk_b).length = (selectMask ms ok).length := by
        intro cond
        cases cond with
        | true => exact ⟨by simpa using hpatch_b, by simpa using hsb, by simpa using hok_b_len⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hp2 : patchMask ms ok_b (setBoolAt sci false (selectMask ms ok_b)) = setBoolAt fci false ok_b :=
            hmpc.patch_setBool false ok_b
          have hlen2 : (setBoolAt sci false subOk_b).length = (selectMask ms ok).length :=
            (setBoolAt_length ..).trans hok_b_len
          refine ⟨?_, ?_, hlen2⟩
          · rw [← hsb] at hp2
            rw [← hpatch_b] at hp2
            rw [patchMask_patchMask ms ok subOk_b (setBoolAt sci false subOk_b) hok_b_len hlen2] at hp2
            rw [hpatch_b] at hp2
            exact hp2
          · rw [hmpc.select_setBool false ok_b, ← hsb]
      obtain ⟨hpo, hso, hlo⟩ := hcond (s.shape != .full || s.cont.isSome || noDanglingSuccs f')
      refine ⟨?_, ?_, ?_, setFuncAt_length .., hlo, ?_⟩
      · simp only [he1M, he2M, hr, Bind.bind, Except.bind, Pure.pure, Except.pure, hpf, hpo]
      · simp only [hpf, hsf]
      · rw [hpo]; exact hso
      · rw [hpf]; exact setFuncAt_map_name hget hfn

/-- Frame theorem for `replayMaskWithDoms` on masked sub-modules and masked `ok : List Bool`. -/
theorem replayMaskWithDoms_frame {doms : List (String × Steps.DomTree)} :
    ∀ {M : HModule} {ms ok : List Bool} {i : Nat}
    {ss : List InlineSite} {sub' : HModule} {subOk' : List Bool},
    (M.funcs.map (·.name)).Nodup →
    replayMaskWithDoms doms { M with funcs := selectMask ms M.funcs } (selectMask ms ok) i ss = .ok (sub', subOk') →
    replayMaskWithDoms doms M ok i ss =
        .ok ({ M with funcs := patchMask ms M.funcs sub'.funcs }, patchMask ms ok subOk') ∧
      (patchMask ms M.funcs sub'.funcs).map (·.name) = M.funcs.map (·.name)
  | M, ms, ok, i, [], sub', subOk', _, h => by
    simp only [replayMaskWithDoms, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [replayMaskWithDoms, pure, Except.pure, patchMask_selectMask_self, and_self]
  | M, ms, ok, i, s :: ss, sub', subOk', hnd, h => by
    simp only [replayMaskWithDoms] at h ⊢
    obtain ⟨⟨sub₁, subOk₁⟩, h₁, h₂⟩ := bind_ok' h
    cases hs : siteMaskWithDoms doms { M with funcs := selectMask ms M.funcs } (selectMask ms ok) s with
    | error _ => simp [hs, Except.mapError] at h₁
    | ok p =>
      rcases p with ⟨sub₁', subOk₁'⟩
      simp only [hs, Except.mapError, Except.ok.injEq, Prod.mk.injEq] at h₁
      obtain ⟨rfl, rfl⟩ := h₁
      obtain ⟨hsiteM, hsub₁, hsubOk₁, hlen₁, hoklen₁, hnames₁⟩ := siteMaskWithDoms_frame hnd hs
      let M₁ : HModule := { M with funcs := patchMask ms M.funcs sub₁'.funcs }
      let ok₁ : List Bool := patchMask ms ok subOk₁'
      have hnd₁ : (M₁.funcs.map (·.name)).Nodup := by
        show ((patchMask ms M.funcs sub₁'.funcs).map (·.name)).Nodup
        rw [hnames₁]; exact hnd
      have hsub₁' : sub₁' = { M₁ with funcs := selectMask ms M₁.funcs } := hsub₁
      rw [hsub₁', hsubOk₁] at h₂
      obtain ⟨hlf, hlo⟩ := replayMaskWithDoms_len h₂
      have hlen' : sub'.funcs.length = (selectMask ms M.funcs).length := by
        rw [← hsub₁'] at hlf; exact hlf.trans hlen₁
      have hoklen' : subOk'.length = (selectMask ms ok).length := by
        rw [← hsubOk₁] at hlo; exact hlo.trans hoklen₁
      obtain ⟨hrec, hrecN⟩ := replayMaskWithDoms_frame hnd₁ h₂
      have hpm : patchMask ms M₁.funcs sub'.funcs = patchMask ms M.funcs sub'.funcs :=
        patchMask_patchMask ms M.funcs sub₁'.funcs sub'.funcs hlen₁ hlen'
      have hpo : patchMask ms ok₁ subOk' = patchMask ms ok subOk' :=
        patchMask_patchMask ms ok subOk₁' subOk' hoklen₁ hoklen'
      refine ⟨?_, ?_⟩
      · simp only [hsiteM, Except.mapError]
        show replayMaskWithDoms doms M₁ ok₁ (i + 1) ss =
          .ok ({ M with funcs := patchMask ms M.funcs sub'.funcs }, patchMask ms ok subOk')
        rw [hrec, hpm, hpo]
      · rw [← hpm, hrecN]
        exact hnames₁

/-- Lift a chunk proof `replayMaskWithDoms doms sub subOk i ss = .ok (sub', subOk')` to full modules `(M, ok)` and `(M', ok')`. -/
theorem replayMaskWithDoms_frame_chunk {doms : List (String × Steps.DomTree)} {M M' sub sub' : HModule}
    {ms ok ok' subOk subOk' : List Bool} {i : Nat} {ss : List InlineSite}
    (hnd : (M.funcs.map (·.name)).Nodup)
    (hm : MaskChunk ms M.funcs M'.funcs sub.funcs sub'.funcs)
    (hok : MaskChunk ms ok ok' subOk subOk')
    (hM' : { M with funcs := M'.funcs } = M')
    (hsub : { M with funcs := sub.funcs } = sub)
    (hres : replayMaskWithDoms doms sub subOk i ss = .ok (sub', subOk')) :
    replayMaskWithDoms doms M ok i ss = .ok (M', ok') ∧ M'.funcs.map (·.name) = M.funcs.map (·.name) := by
  have hres' : replayMaskWithDoms doms { M with funcs := selectMask ms M.funcs } (selectMask ms ok) i ss = .ok (sub', subOk') := by
    rw [hm.sel, hok.sel, hsub]; exact hres
  obtain ⟨hr, hn⟩ := replayMaskWithDoms_frame hnd hres'
  rw [hm.pat, hok.pat] at hr
  rw [hm.pat] at hn
  rw [hM'] at hr
  exact ⟨hr, hn⟩

/-- A sequence of `replayMaskWithDoms` chunks stepping from `(M₀, ok₀)` to `(M₁, ok₁)`, each chunk
    carrying its own local `DomTree` witness list and positional `ok : List Bool` mask. -/
inductive ReplayMaskSteps : HModule → List Bool → HModule → List Bool → Prop where
  | nil (M : HModule) (ok : List Bool) : ReplayMaskSteps M ok M ok
  | step {M₀ M₁ : HModule} {ok₀ ok₁ : List Bool} {doms : List (String × Steps.DomTree)}
      {i : Nat} {ss : List InlineSite}
      (h : replayMaskWithDoms doms M₀ ok₀ i ss = .ok (M₁, ok₁)) : ReplayMaskSteps M₀ ok₀ M₁ ok₁
  | trans {M₀ M₁ M₂ : HModule} {ok₀ ok₁ ok₂ : List Bool}
      (h₁ : ReplayMaskSteps M₀ ok₀ M₁ ok₁) (h₂ : ReplayMaskSteps M₁ ok₁ M₂ ok₂) : ReplayMaskSteps M₀ ok₀ M₂ ok₂

/-- If every element of `bs` is `false`, then `bs.getD i false = false` for all `i`. -/
theorem all_false_getD {bs : List Bool} (h : bs.all (· == false) = true) (i : Nat) :
    bs.getD i false = false := by
  rw [List.getD_eq_getElem?_getD]
  cases hg : bs[i]? with
  | none => rfl
  | some b =>
    have hb := List.all_eq_true.mp h b (List.mem_of_getElem? hg)
    simpa using hb

end Fe.Sonatina.Stage3.Place.Inline
