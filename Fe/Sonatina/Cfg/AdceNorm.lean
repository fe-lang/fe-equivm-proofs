import Fe.Sonatina.Cfg.AdceAllocVia
import Fe.Sonatina.Cfg.CollapseSim

/-!
# The dead code elimination pass `evm_legalize_adce` in one check (`s3/adce3`)

`AdceSolver::run_dce` and the `CfgCleanup` that ends it do four things at once: they remove dead statements
and phis, remove dead `alloca`s, retarget the edges into the dead blocks, and make a `br` or `br_table`
whose targets became one block a `jump` (`modify_branch`, `replace_succ_allow_existing_pred`).  The hops
that check each of them are proved:

* `AdceH.checkFunc` (`Rel.eqSub`): dead statements and phis removed, the blocks, terminators and
  `alloca`s kept;
* `Collapse.checkFunc` (`Rel.eq`): a branch whose targets reach one block through empty blocks is a `jump`
  to it;
* `checkTunnelH` (`Rel.eq`): the empty blocks the output lacks are removed, the edges into them
  retargeted;
* `AdceAlloc.checkFunc` (`Rel.injLeSub`): dead `alloca`s and `evm_malloc`s removed.

`checkFunc structs globals f f'` runs them in rounds, each one hop, from the input `f` to an intermediate function `g`
that the output is the removal of the empty blocks and the dead `alloca`s and `evm_malloc`s of.  A round collapses the
branches that the output has as jumps, or that lie in a block it lacks, whose targets reach one block now
(`collapseStep?`); if there is none, it removes the statements and phis that the output does not define and
nothing left names (`deadStep?`); if there is none, it ends (`finish`).  The functions between the hops are
inferred from the pair, untrusted; every hop is checked by its own proved checker, and the soundness of the
whole is their composition (`FuncSim.trans_eqWith`, `FuncSim.trans_inj_eq`).  A region the pass removes, a
dead diamond or a chain of `br_table`s, takes a round per level: the branch of the innermost block collapses
and its statements go, then the block that branched to it collapses, and so on; a pair with no collapse is
the one round of `AdceVia`.

`finish`: the output is `g` without its empty blocks (`checkTunnelH g f'`) and, if `g` has dead `alloca`s, also
without them (`AdceAlloc.checkFunc`, at the injection).  `alloca`s and `evm_malloc`s stay in the intermediate functions until
then, because removing one needs the injection (`Rel.injLeSub`), which does not compose with another injection
hop; so a removed block that has an allocation is refused.  The cost the kernel pays on a pair with no collapse
is `AdceH.checkFunc`'s (`hPre` and the merge of the statements) and `checkTunnelH`'s, as `AdceVia`'s, plus
the inference, which compares the statements by their results and no further.
-/

namespace Fe.Sonatina.Cfg.AdceNorm

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps
open Fe.Sonatina.Cfg.AdceAlloc

/-! ## The functions between the hops (untrusted) -/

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

/-- `g` with the branches that the output has as jumps, and those of the blocks it lacks, made jumps where
    their targets end at one block; `none` if there is none. -/
def collapseStep? (g f' : HFunc) : Option HFunc :=
  if g.blocks.any fun b => (collapsible g f' b).isSome then
    some { g with blocks := g.blocks.map fun b =>
      match collapsible g f' b with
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

/-- The candidates' results that must stay defined: those the terminators and the phis that stay name, and
    those that a candidate whose result stays names, to a fixpoint.  (A statement that stays names no
    candidate, if the output is a function: a candidate is not defined there.) -/
def keepFix (cands : NatMap Unit) (cl : List (List Nat × List Nat)) : Nat → NatMap Unit → NatMap Unit
  | 0, K => K
  | n + 1, K =>
    let r := cl.foldl (fun (K : NatMap Unit × Bool) c =>
      if c.1.any (fun d => (K.1.find? d).isSome) then addC cands K c.2 else K) (K, false)
    if r.2 then keepFix cands cl n r.1 else r.1

def baseKeep (cands : NatMap Unit) (g f' : HFunc) : NatMap Unit :=
  (g.blocks.foldl (fun K b =>
    let b' := outBlock f' b.id
    let K := addC cands K (usedIds b.term.ops)
    b.phis.foldl (fun K φ =>
      if candPhi b' φ then K else addC cands K (φ.incoming.flatMap (·.1.ids))) K)
    (NatMap.empty, false)).1

/-- The number of statements and phis. -/
def size (g : HFunc) : Nat := g.blocks.foldl (fun n b => n + b.body.length + b.phis.length) 0

/-- `c` without the statements and phis the output lacks and nothing left names; `none` if there is
    none. -/
def deadStep? (c f' : HFunc) : Option HFunc :=
  let info := c.blocks.map fun b =>
    let b' := outBlock f' b.id
    (b, b', classify b.body ((b'.map (·.body)).getD []))
  let cl := info.reverse.flatMap fun (b, b', cs) =>
    (cs.reverse.filterMap fun (s, k) => if k then some (s.dsts.map (·.1), usedIds s.inst.ops) else none) ++
    b.phis.filterMap fun φ =>
      if candPhi b' φ then some ([φ.dst], φ.incoming.flatMap (·.1.ids)) else none
  let cands : NatMap Unit := cl.foldl (fun m x => x.1.foldl (fun m d => m.insert d ()) m) .empty
  let K := keepFix cands cl (cl.length + 1) (baseKeep cands c f')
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
  { f' with blocks := f'.blocks.map fun b' => match g.blocks.find? (·.id == b'.id) with
    | some b => { b' with body := b.body }
    | none => b' }

/-! ## The check -/

/-- Some `alloca` of `g` has a result the output does not define. -/
def hasDeadAlloc (g f' : HFunc) : Bool :=
  g.blocks.any fun b => b.body.any fun s =>
    isAllocStmt s && !((outBlock f' b.id).any fun o => o.body.any (·.dsts == s.dsts))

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

/-! ## Soundness -/

theorem finish_sound {structs : List (String × List Ty)} {f' g : HFunc}
    (h : finish structs f' g = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) :
    FuncSim (HLang c I) (Rel.injLeSub c I) f' g := by
  unfold finish at h
  split at h
  · simp only [Bool.and_eq_true] at h
    exact FuncSim.trans_inj_eq (AdceAlloc.checkFunc_sound h.1 c I hc) (tunnelH_funcSim h.2 c I)
  · exact FuncSim.trans_inj_eq (FuncSim.refl (fundInjLeSub c I) f') (tunnelH_funcSim h c I)

theorem go_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f' : HFunc}
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    ∀ (n : Nat) (g : HFunc), go structs globals f' n g = true → FuncSim (HLang c I) (Rel.injLeSub c I) f' g
  | 0, _, h => by simp [go] at h
  | n + 1, g, h => by
    unfold go at h
    rcases hcol : collapseStep? g f' with _ | c'
    · rw [hcol] at h
      simp only at h
      rcases hd : deadStep? g f' with _ | d
      · rw [hd] at h
        exact finish_sound h c I hc
      · rw [hd] at h
        simp only [Bool.and_eq_true] at h
        exact FuncSim.trans_inj_eq (go_sound c I hc hg n d h.2) (AdceH.checkFunc_sound h.1 c I hc hg)
    · rw [hcol] at h
      simp only [Bool.and_eq_true] at h
      exact FuncSim.trans_inj_eq (go_sound c I hc hg n c' h.2) (Collapse.collapse_funcSim h.1 c I)

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.injLeSub c I) f' f :=
  go_sound c I hc hg _ _ h

end Fe.Sonatina.Cfg.AdceNorm
