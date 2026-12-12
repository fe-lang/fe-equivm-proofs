import Fe.Sonatina.Cfg.AdceAllocCheck
import Fe.Sonatina.Cfg.CollapseCheck

/-!
# Lightweight `AdceNorm` checker definitions

Pure executable definitions for `AdceNorm.checkFunc`, with no dependency on `H.Sem`, `EVMLean`,
or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg.AdceNorm

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps
open Fe.Sonatina.Cfg.AdceAlloc

/-- The output's block of the id. -/
def outBlock (f' : HFunc) (id : Nat) : Option HBlock := f'.blocks.find? (·.id == id)

/-- Where a slot of a terminator goes, through the blocks the output lacks that are empty `jump`s. -/
def skip (g f' : HFunc) : Nat → Nat → Nat
  | 0, d => d
  | n + 1, d =>
    match outBlock f' d, g.block? d with
    | none, some r =>
      if r.phis.isEmpty && r.body.isEmpty then
        match r.term with
        | .base (.jump d₂) => skip g f' n d₂
        | _ => d
      else d
    | _, _ => d

/-- The block a branch of `b` collapses to, if every target ends at one block. -/
def collapseTo (g f' : HFunc) (b : HBlock) : Option Nat :=
  let n := g.blocks.length
  match b.term with
  | .base (.br _ nz z) =>
    let x := skip g f' n nz
    if skip g f' n z == x then some x else none
  | .base (.brTable _ (some d₀) cases) =>
    let x := skip g f' n d₀
    if cases.all fun k => skip g f' n k.2 == x then some x else none
  | _ => none

/-- The block's branch is one the pass collapsed: the block is one the output lacks, or the output ends it
    in a jump. -/
def collapseHint (f' : HFunc) (b : HBlock) : Bool :=
  match outBlock f' b.id with
  | none => true
  | some b' => match b'.term with
    | .base (.jump _) => true
    | _ => false

def isBranchTerm : HTerm → Bool
  | .base (.br ..) | .base (.brTable ..) => true
  | _ => false

/-- The block `b`'s branch is collapsed: the block `b` branches, the pass collapsed it, and its targets end
    at one block. -/
def collapsible (g f' : HFunc) (b : HBlock) : Option Nat :=
  if isBranchTerm b.term && collapseHint f' b then collapseTo g f' b else none

/-- Fast `skip` using precomputed block maps `B` and `B'`. -/
private def skipM (B B' : NatMap HBlock) : Nat → Nat → Nat
  | 0, d => d
  | n + 1, d =>
    match B'.find? d, B.find? d with
    | none, some r =>
      if r.phis.isEmpty && r.body.isEmpty then
        match r.term with
        | .base (.jump d₂) => skipM B B' n d₂
        | _ => d
      else d
    | _, _ => d

/-- Fast `collapsible` using precomputed block maps `B`, `B'` and block count `n`. -/
private def collapsibleM (B B' : NatMap HBlock) (n : Nat) (b : HBlock) : Option Nat :=
  let hint := match B'.find? b.id with
    | none => true
    | some b' => match b'.term with | .base (.jump _) => true | _ => false
  if !isBranchTerm b.term || !hint then none
  else match b.term with
    | .base (.br _ nz z) =>
      let x := skipM B B' n nz
      if skipM B B' n z == x then some x else none
    | .base (.brTable _ (some d₀) cases) =>
      let x := skipM B B' n d₀
      if cases.all fun k => skipM B B' n k.2 == x then some x else none
    | _ => none

/-- `g` with the branches that the output has as jumps, and those of the blocks it lacks, made jumps where
    their targets end at one block; `none` if there is none. -/
def collapseStep? (g f' : HFunc) : Option HFunc :=
  let B := g.blockMap
  let B' := f'.blockMap
  let n := g.blocks.length
  let ts := g.blocks.map (collapsibleM B B' n)
  if ts.any Option.isSome then
    some { g with blocks := (g.blocks.zip ts).map fun (b, t) =>
      match t with
      | some x => { b with term := .base (.jump x) }
      | none => b }
  else none

def isAllocStmt (s : HStmt) : Bool :=
  match s.inst with
  | .base (.alloca _) | .base (.malloc _) | .objAlloc _ => true
  | _ => false

/-- The statements of `g`'s block, each with whether it is a candidate for removal: the output's block
    `o` has the others, in order, matched by their results (as `AdceH.mergeOk` matches them, but not
    comparing the statements: the hop does); an `alloca` stays. -/
def classify : List HStmt → List HStmt → List (HStmt × Bool)
  | [], _ => []
  | s :: ss, [] => (s, !s.dsts.isEmpty && !isAllocStmt s) :: classify ss []
  | s :: ss, t :: ts =>
    if s.dsts == t.dsts then (s, false) :: classify ss ts
    else (s, !s.dsts.isEmpty && !isAllocStmt s) :: classify ss (t :: ts)

/-- A phi the output's block lacks (the output has no such block: `none`). -/
def candPhi (b' : Option HBlock) (φ : Phi) : Bool :=
  match b' with
  | none => true
  | some o => !o.phis.any (·.dst == φ.dst)

def usedIds (os : List Operand) : List Nat := os.flatMap Operand.ids

/-- Add the candidates' results among `xs`. -/
def addC (cands : NatMap Unit) (K : NatMap Unit × Bool) (xs : List Nat) : NatMap Unit × Bool :=
  xs.foldl (fun (K : NatMap Unit × Bool) x =>
    if (cands.find? x).isSome && (K.1.find? x).isNone then (K.1.insert x (), true) else K) K

/-- Linear-time BFS worklist closure over candidate dependencies `adj`. -/
private def keepBfs (cands : NatMap Unit) (adj : NatMap (List Nat)) :
    Nat → List Nat → NatMap Unit → NatMap Unit
  | 0, _, K => K
  | _, [], K => K
  | fuel + 1, d :: q, K =>
    match adj.find? d with
    | none => keepBfs cands adj fuel q K
    | some deps =>
      let (K', q') := deps.foldl (fun (K, q) u =>
        if (cands.find? u).isSome && (K.find? u).isNone then (K.insert u (), u :: q) else (K, q)) (K, q)
      keepBfs cands adj fuel q' K'

/-- The candidates' results that must stay defined: those the terminators and the phis that stay name, and
    those that a candidate whose result stays names, to a fixpoint.  (A statement that stays names no
    candidate, if the output is a function: a candidate is not defined there.) -/
def keepFix (cands : NatMap Unit) (cl : List (List Nat × List Nat)) (_fuel : Nat) (K : NatMap Unit) : NatMap Unit :=
  let adj : NatMap (List Nat) := cl.foldl (fun m (ds, uses) =>
    if uses.isEmpty then m
    else ds.foldl (fun m d => m.insert d (uses ++ (m.find? d).getD [])) m) .empty
  let initQ : List Nat := cl.foldl (fun q (ds, _) =>
    ds.foldl (fun q d => if (K.find? d).isSome then d :: q else q) q) []
  let maxWork := cl.foldl (fun a (ds, _) => a + ds.length) 0 + 1
  keepBfs cands adj maxWork initQ K

/-- `baseKeep` using a precomputed output block map `B'`. -/
private def baseKeepM (cands : NatMap Unit) (g : HFunc) (B' : NatMap HBlock) : NatMap Unit :=
  (g.blocks.foldl (fun K b =>
    let b' := B'.find? b.id
    let K := addC cands K (usedIds b.term.ops)
    b.phis.foldl (fun K φ =>
      if candPhi b' φ then K else addC cands K (φ.incoming.flatMap (·.1.ids))) K)
    (NatMap.empty, false)).1

def baseKeep (cands : NatMap Unit) (g f' : HFunc) : NatMap Unit := baseKeepM cands g f'.blockMap

/-- The number of statements and phis. -/
def size (g : HFunc) : Nat := g.blocks.foldl (fun n b => n + b.body.length + b.phis.length) 0

/-- `c` without the statements and phis the output lacks and nothing left names; `none` if there is
    none. -/
def deadStep? (c f' : HFunc) : Option HFunc :=
  let B' := f'.blockMap
  let info := c.blocks.map fun b =>
    let b' := B'.find? b.id
    (b, b', classify b.body ((b'.map (·.body)).getD []))
  let cl := info.reverse.flatMap fun (b, b', cs) =>
    (cs.reverse.filterMap fun (s, k) => if k then some (s.dsts.map (·.1), usedIds s.inst.ops) else none) ++
    b.phis.filterMap fun φ =>
      if candPhi b' φ then some ([φ.dst], φ.incoming.flatMap (·.1.ids)) else none
  let cands : NatMap Unit := cl.foldl (fun m x => x.1.foldl (fun m d => m.insert d ()) m) .empty
  let K := keepFix cands cl (cl.length + 1) (baseKeepM cands c B')
  let d : HFunc := { c with blocks := info.map fun (b, b', cs) =>
    { b with
      phis := b.phis.filter fun φ => !candPhi b' φ || (K.find? φ.dst).isSome
      body :=
        let ret := cs.filterMap fun (s, k) => if !k || s.dsts.any (fun d => (K.find? d.1).isSome) then some s else none
        let o := (b'.map (·.body)).getD []
        if ret.map (·.dsts) == o.map (·.dsts) then o else ret } }
  if size d < size c then some d else none

/-- The output with the statements of `g`: what the last hop (the removal of dead `alloca`s) takes as its
    input. -/
def plus (g f' : HFunc) : HFunc :=
  let B := g.blockMap
  { f' with blocks := f'.blocks.map fun b' => match B.find? b'.id with
    | some b => { b' with body := b.body }
    | none => b' }

/-- Some `alloca` of `g` has a result the output does not define. -/
def hasDeadAlloc (g f' : HFunc) : Bool :=
  let B' := f'.blockMap
  g.blocks.any fun b => b.body.any fun s =>
    isAllocStmt s && !((B'.find? b.id).any fun o => o.body.any (·.dsts == s.dsts))

/-- The end: the output is `g` without its empty blocks and, if `g` has dead `alloca`s, which `AdceAlloc`
    removes, without them.  (`hasDeadAlloc` only chooses between the two checks.) -/
def finish (structs : List (String × List Ty)) (f' g : HFunc) : Bool :=
  if hasDeadAlloc g f' then AdceAlloc.checkFunc structs (plus g f') f' && checkTunnelH g (plus g f')
  else checkTunnelH g f'

/-- Rounds of one hop: a collapse of the branches that now lead to one block, else the removal of the
    statements and phis nothing names, else the end. -/
def go (structs : List (String × List Ty)) (globals : List HGlobal) (f' : HFunc) : Nat → HFunc → Bool
  | 0, _ => false
  | n + 1, g =>
    match collapseStep? g f' with
    | some c => Collapse.checkFunc g c && go structs globals f' n c
    | none =>
      match deadStep? g f' with
      | some d => AdceH.checkFunc structs globals g d && go structs globals f' n d
      | none => finish structs f' g

/-- The check of the pass `evm_legalize_adce` on one function: `f'` is `f` with dead statements, phis and
    `alloca`s removed, the blocks they empty removed and the branches that lead to one block made jumps. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  go structs globals f' (2 * f.blocks.length + 3) f

/-- `go` using supplied witness dominator trees `doms` (one per `deadStep?` round; falls back to `AdceH.checkFunc` when exhausted). -/
def goWithDom (structs : List (String × List Ty)) (globals : List HGlobal) (f' : HFunc) :
    List Steps.DomTree → Nat → HFunc → Bool
  | _, 0, _ => false
  | doms, n + 1, g =>
    match collapseStep? g f' with
    | some c => Collapse.checkFunc g c && goWithDom structs globals f' doms n c
    | none =>
      match deadStep? g f' with
      | some d =>
        match doms with
        | T :: rest => AdceH.checkFuncWithDom structs globals T g d && goWithDom structs globals f' rest n d
        | [] => AdceH.checkFunc structs globals g d && goWithDom structs globals f' [] n d
      | none => finish structs f' g

/-- Witness-passing `AdceNorm` check: supplies precomputed dominator trees `doms` for the `AdceH` rounds. -/
def checkFuncWithDom (structs : List (String × List Ty)) (globals : List HGlobal) (doms : List Steps.DomTree)
    (f f' : HFunc) : Bool :=
  goWithDom structs globals f' doms (2 * f.blocks.length + 3) f

end Fe.Sonatina.Cfg.AdceNorm
