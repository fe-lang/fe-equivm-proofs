import Fe.Sonatina.Stage3.Steps.Group

/-!
# The inliner's checker: the caller after a site, computed (`s4/inline`)

The module optimizer's `inline` pass inlines call sites one after another, each into the module as the sites before it
left it (the callee is the module's function at that point, which an earlier site may have changed).  The record of the
pass (sidecar version 14) lists, per site, the witness the compiler's rebuild rule needs (`OptFacts.InlineSite`): where
the call is, how the callee's blocks and values are renamed in their copy, the block that takes the rest of the call's
block, the callee's returning blocks and what each result of the call stands for.  The checker does not compare a given
caller after the site with anything: it computes it from the witness (`full`), and replays the sites in order on the
module before the pass (`replay`); the functions the pass lists must then be, by name, those of the replayed module
(`secOk`).

`full f g s` is the rebuild rule (`s4/modsteps/HANDOFF-RUST.md`, "The format") on `HFunc`, for a site of shape `full`:

1. the call's block `b` keeps its phis and the statements before the call, then jumps to the copy of the callee's entry;
2. after `b` come the copies of the callee's blocks, in the order of the witness: each block with its phi results and
   statement results renamed (`VALUES`), its block references renamed (`BLOCKS`), each parameter read as the call's
   argument, and a `return` made a jump to the continuation block `C`;
3. after the copies comes `C`: with two or more returning blocks, a phi per result of the call (last result first) over
   the returned operands; then the statements after the call and `b`'s terminator; the blocks that followed `b` follow
   `C`;
4. in the phis of `C`'s successors, the incoming block `b` becomes `C`;
5. a callee that never returns (no `CONT`): `C` and the blocks only it reaches are deleted, with the phi operands they
   gave to reachable blocks;
6. every reference to a result of the call is replaced by what it stands for (with a `CONT`): a copied value, a phi of
   `C`, or (a stable result) the argument or immediate the callee returns.

What it tests (the side conditions of `s4/inline/DESIGN.md` §3.5, with S11 of `HANDOFF.md`): the statement is a call of
the callee (S1); the caller and the callee are in strict SSA form (`hPre`, S2 and S11: every argument is bound at the
call); the arguments match the parameters in number and type (S3, S4); the new ids are fresh, above every id the caller
mentions, and distinct (S5); each copied `return` returns as many operands as the call has results, of their types (S3,
S6), and a single return's results are the copies of its operands (S7); a result that stands for a value of the caller
(a stable result: the callee returns a parameter, read as the argument) names one in scope at the call (S9); no phi is left
trivial (S10).

A site of a simple shape (`remove`, `splice`, `splice_term`: a callee of one block, whose copy replaces the call) is
computed by its own rule (`simple`) and accepted if it is the full form of the same site (`fullOf`: the callee's block
and the continuation at spare ids) with those two blocks merged into the call's block (`checkMergeH`).
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.Early.Head Fe.Sonatina.Stage3.Place.Group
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

/-- The ids the runs map, each with its target, in order. -/
def runPairs (rs : List IdRun) : List (Nat × Nat) :=
  rs.flatMap fun r => (List.range r.len).map fun i => (r.src + i, r.dst + i)

/-- The smallest value id above every one the function mentions. -/
def nextVal (f : HFunc) : Nat := f.ids.foldl (fun m x => max m (x + 1)) 0

/-- Every block id the function mentions: its blocks', its terminators' targets, its phis' incoming blocks. -/
def blockLabels (f : HFunc) : List Nat :=
  f.blocks.flatMap fun b => b.id :: b.term.succs ++ b.phis.flatMap fun φ => φ.incoming.map (·.2)

/-- The smallest block id above every one the function mentions. -/
def nextBlock (f : HFunc) : Nat := (blockLabels f).foldl (fun m x => max m (x + 1)) 0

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

/-- The caller after a site of shape `full`, from the caller `f` and the callee `g` as the module has them when the
    site is inlined (`structs`: the module's struct types).  An error says which side condition fails. -/
def full (structs : List (String × List Ty)) (f g : HFunc) (s : InlineSite) : Except String HFunc := do
  let ⟨b, pre, rs, args, post⟩ ← callAt f s
  let some e := g.blocks.head? | throw s!"{g.name} has no blocks"
  -- S3, S4: the arguments fit the parameters
  unless args.length == g.params.length do
    throw s!"the call passes {args.length} arguments, {g.name} takes {g.params.length}"
  let fd := f.decls
  if let some (a, p) := (args.zip g.params).find? fun (a, p) => !argOk structs fd a p.2 then
    throw s!"the argument {repr a} does not fit the parameter v{p.1}"
  -- S5: the new ids are fresh and distinct
  let nv := nextVal f
  let nb := nextBlock f
  unless runsFresh nv s.values do throw s!"the copied values are not fresh above v{nv} and increasing"
  unless runsFresh nb s.blocks do throw s!"the copied blocks are not fresh above block{nb} and increasing"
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
        let gd := g.decls
        let F := f.skel
        let bad := ((os.zip rs).zip s.results).findSome? fun ((o, d), r) =>
          if !argOk structs gd o d.2 then some s!"the returned {repr o} is not of the type of the result v{d.1}"
          else if r != σ o then some s!"the result v{d.1} stands for {repr r}, not {repr (σ o)}"
          else match r with
            | .var x =>
              if nv ≤ x || Steps.useOk (Steps.defsOf F) (Steps.domTree F) b.id pre.length (.var x) then none
              else some s!"the result v{d.1} stands for v{x}, which is not in scope at the call (S9)"
            | _ => none
        if let some r := bad then throw r
        pure []
      | _ =>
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
  let C : HBlock := ⟨c, cphis, post.map (HStmt.mapOps sub), b.term.mapOps sub⟩
  let b' : HBlock := ⟨b.id, b.phis, pre, .base (.jump E)⟩
  let fix := fixBlock sub b.id c b.term.succs
  let blocks := f.blocks.flatMap fun B => if B.id == b.id then fix b' :: copies ++ [C] else [fix B]
  let blocks ← if s.cont.isSome then pure blocks else dropRegion blocks c
  return { f with blocks }

/-! ## The simple shapes -/

/-- The witness of shape `full` a site of a simple shape is checked through: the callee's one block copied at the spare
    id `nextBlock f`, and if it returns, the continuation at the next id. -/
def fullOf (f g : HFunc) (s : InlineSite) : InlineSite :=
  let nb := nextBlock f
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
  let sub := subst rs s.results
  return { f with blocks := f.blocks.map fun X =>
    let X := if X.id == b.id then b' else X
    ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ }

/-- The caller after a site: a full one by `full`; a simple one by its rule (`simple`), accepted if it is the full form
    (`full` of `fullOf`) with the copied block and the continuation merged into the call's block (`checkMergeH`). -/
def rebuild (structs : List (String × List Ty)) (f g : HFunc) (s : InlineSite) : Except String HFunc :=
  match s.shape with
  | .full => full structs f g s
  | _ => do
    let fT ← simple f g s
    let fF ← full structs f g (fullOf f g s)
    unless checkMergeH fF fT do throw "the caller is not the full form with the callee's block merged into the call's"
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

/-- One site on the running module `M`: the caller after it put in place of the caller, and the names of the functions
    whose current version `hPre` accepts (the caller's is dropped: it changed). -/
def site (M : HModule) (ok : List String) (s : InlineSite) : Except String (HModule × List String) := do
  let some f := M.funcN s.caller | throw s!"no caller {s.caller}"
  let some g := M.funcN s.callee | throw s!"no callee {s.callee}"
  let ok ← ensure ok g
  let ok ← (ensure ok f).mapError (callerWhy f s)
  let f' ← rebuild M.structs f g s
  return (M.updateF [f'], ok.filter (!nameEq · f.name))

/-- The sites in order, on the running module; an error names the site's index, caller and callee. -/
def replay : HModule → List String → Nat → List InlineSite → Except String HModule
  | M, _, _, [] => pure M
  | M, ok, i, s :: ss => do
    let (M', ok') ← (site M ok s).mapError fun r => s!"site {i} ({s.caller} calls {s.callee}): {r}"
    replay M' ok' (i + 1) ss

/-- The section after the pass, `S`, from the functions the pass lists (`L`, as they stood before it), the ones the next
    `dead_func_elim` drops (`D`, as they stood before this pass) and the sites: no dropped name is in `S`; every site's
    caller is listed; the sites replayed on the section before the pass give a module whose function of each listed name
    `S` has is `S`'s. -/
def secWhy (S : HSection) (L D : List HFunc) (ss : List InlineSite) : Option String :=
  if !Prune.secCheck S D then some "a dropped function is still in the object after the pass" else
  match ss.find? fun s => !(L ++ D).any (nameEq ·.name s.caller) with
  | some s => some s!"the caller {s.caller} is not listed"
  | none =>
    match replay ((Prune.addFuncs S D).module.updateF L) [] 0 ss with
    | .error r => some r
    | .ok M => (L.find? fun f => !(S.module.funcN f.name).all fun f' => decide (M.funcN f.name = some f')).map
        fun f => s!"{f.name}: the replay does not give the function after the pass"

/-- `secWhy` has nothing to say. -/
def secOk (S : HSection) (L D : List HFunc) (ss : List InlineSite) : Bool := (secWhy S L D ss).isNone

/-- The pass's step: one `inline` step listing the callers (both sections alike), the dropped functions, no added one. -/
def stepWhy (h : H.Object) : Group.Step → Option (String × String)
  | .unread r => some ("", r)
  | .step ⟨[s], D, A⟩ =>
    if !A.isEmpty then some ("", "the pass adds a function")
    else if s.kind != "inline" then some ("", s!"a step of kind {s.kind}")
    else match secWhy h.runtime s.changed.runtime D.runtime s.facts.sites with
      | some r => some ("runtime", r)
      | none =>
        if decide (h.init.module = h.runtime.module) && decide (s.changed.init = s.changed.runtime) &&
            decide (D.init = D.runtime) then none
        else (secWhy h.init s.changed.init D.init s.facts.sites).map ("init", ·)
  | .step _ => some ("", "not one step")

end Fe.Sonatina.Stage3.Place.Inline
