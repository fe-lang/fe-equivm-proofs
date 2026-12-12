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

end Fe.Sonatina.Stage3.Place.Inline
