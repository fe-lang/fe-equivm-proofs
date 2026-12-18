import Fe.Sonatina.Link2.Ops
import Fe.Sonatina.Link2.Entry
import Fe.Sonatina.Link2.Obj
import Fe.Sonatina.Link2.MapEntry
import Fe.Sonatina.Link2.LibFunc
import Fe.Sonatina.Link2.DynStringLit
import Fe.Sonatina.Link2.SolSlotWrite

/-!
# The checker of one U function against one normalized body (`s4/link2/POC-PLAN.md` §3.1, tips T2c, T4c7)

The per-function checker `checkFn P U fns r` (a `Bool`; `shapeOf` computes what it accepts), the records `fns` those
of the functions `r`'s calls name, and `checkFns P U fs`, every record of `fs` accepted with `fs`.  Its soundness is
`checkFn_sound` (`Link2/FuncSim.lean`).  This file has `shapeOf`, and what each of its parts checks as propositions
(`ChainFacts`, `ShapeFacts`); `Link2/Checker.lean` has `checkFn` and what an accepted function's runs must give.

What `checkFn` accepts (slice S1's shapes, then tips T4c's; later tips add cases):
- `r` names a U function of `U` and a body of `P` (`r.func?`), whose entry is A7's (`entryOk`);
- U's first block is the prologue: no phi, no instruction but dead objects (`deadObjs`: `obj.alloc`s whose results
  are no parameter and no operand reads; the entry block's base binds them, `proAbs`), a `jump` to the U block that
  carries the body's entry block; no slot object in the plan (`r.prologue`), no helper block, no U phi, no edge or side
  block;
- the N blocks the checker reads from the entry (`blocksOf`, C11a, `Link2/Blocks.lean`), each carried by one U block
  (`r.blocks`) with no phi, of no parameter, whose terminator emits no instruction (`r.terms`): the plan's ranges cut
  the U block's instructions, in order, into one range of at most one instruction per statement it carries
  (`segsOf`, `carried`), and each statement with its range is a template's (`stmtOk`: A1–A5 and folds, `tmplOk`; C3's
  comparisons and C7's aggregates, `opOk`; C1's calls of bodies, `callOk`, the callee's record in `fns`; the slot
  templates, `slotOk`), from the block's base (`mkBlock`);
- the entry block's base is weaker than the entry's checker state (`entryAbs`), and each block's terminator is checked
  against its U block's, every edge with it (`blkTermOk`, `edgeOk`).  The bases are the finder's (`blocksOf`), which
  nothing trusts.

`checkFnB` (`Link2/Checker.lean`) accepts a function read so (`shapeOfB`), or by one of two other checks.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp IRes TRes
  ExecBody ExecBlocks ExecFunc BOut FOut)

/-! ## The checker -/

/-- The body of a function, if it has one. -/
def _root_.Fe.IR.Func.body? (func : Func) : Option Body :=
  match func.kind with
  | .body _ _ _ _ b => some b
  | .intrinsic .. => none

theorem body?_some {func : Func} {b : Body} (h : func.body? = some b) :
    ∃ owner proj dimpl res, func.kind = .body owner proj dimpl res b := by
  unfold Func.body? at h
  split at h
  · next owner proj dimpl res b' hk => cases h; exact ⟨owner, proj, dimpl, res, hk⟩
  · cases h

/-- The block a terminator jumps to, if it is a `jump`. -/
def jump? : HTerm → Option Nat
  | .base (.jump d) => some d
  | _ => none

theorem jump?_some {t : HTerm} {d : Nat} (h : jump? t = some d) : t = .base (.jump d) := by
  unfold jump? at h
  split at h
  · cases h; rfl
  · cases h

/-- Whether a U terminator is a function return. -/
def isRetTerm : HTerm → Bool
  | .base (.ret _) => true
  | _ => false

/-- Whether a U function has no return terminator in any block (so every terminating run halts). -/
def noRetU (f : HFunc) : Bool :=
  f.blocks.all fun b => !isRetTerm b.term

/-- Backward reachability loop for `canReachRet`, stopping as soon as no new block is added. -/
def canReachRetLoop (f : HFunc) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc =>
    let added := f.blocks.filter fun b => !acc.contains b.id && b.term.succs.any acc.contains
    if added.isEmpty then acc
    else canReachRetLoop f n (added.map (·.id) ++ acc)

/-- The U block ids of `f` from which a `.base (.ret _)` terminator is syntactically reachable. -/
def canReachRet (f : HFunc) : List Nat :=
  let init : List Nat := f.blocks.filterMap fun b => if isRetTerm b.term then some b.id else none
  if init.isEmpty then init else canReachRetLoop f f.blocks.length init

/-- Whether a U instruction touches heap memory, storage, logs, or external calls (so a returning function
    executing it is excluded from `zeroRetSyms`). -/
def instHasHeapOrEffect : HInst → Bool
  | .base (.malloc _) | .base (.mstore ..) | .base (.mload ..) | .base (.memzero ..) | .mloadBytes .. => true
  | .base (.evm op _) => match op with
    | .calldataCopy | .codeCopy | .extCodeCopy | .returnDataCopy | .mload | .mstore | .mstore8 | .mcopy
    | .sload | .sstore | .tload | .tstore | .keccak256 | .log _
    | .create | .create2 | .call | .staticCall | .delegateCall | .callCode => true
    | _ => false
  | _ => false

/-- Greatest-fixpoint loop for `pureRetSyms`, stopping at the first step that removes no function. -/
def pureRetSymsLoop (info : List (String × List String)) : Nat → List String → List String
  | 0, cur => cur
  | n + 1, cur =>
    let next := info.filterMap fun (sym, cs) =>
      if cur.contains sym && cs.all cur.contains then some sym else none
    if next.length == cur.length then cur else pureRetSymsLoop info n next

/-- Greatest fixpoint over `U.funcs`: functions with no heap/effect instruction and no call outside the set on any
    path to a `.ret` terminator (functions with `noRetU` have empty `canReachRet` and are always kept). -/
def pureRetSyms (U : HModule) : List String :=
  let info := U.funcs.filterMap fun f =>
    let reach := canReachRet f
    if reach.isEmpty then some (f.name, ([] : List String))
    else
      let hasEff := f.blocks.any fun b => reach.contains b.id && b.body.any (fun st => instHasHeapOrEffect st.inst)
      if hasEff then none
      else
        let calls := f.blocks.flatMap fun b =>
          if reach.contains b.id then
            b.body.filterMap fun st => match st.inst with
              | .base (.call h _) => some h
              | _ => none
          else []
        some (f.name, calls)
  pureRetSymsLoop info info.length (info.map (·.1))

/-- The statements of an N block from position `pos` of the U block `bu`'s instructions `body` on, each with the U
    instructions its one range carries (at most one), the ranges in order and to the end of `body`. -/
def segsOf (r : FnRec) (bu : Nat) (body : List HStmt) : List Statement → Nat → Option (List (Statement × List HStmt))
  | [], pos => if pos = body.length then some [] else none
  | st :: sts, pos =>
    match r.stmts.lookup st.id with
    | some [⟨b', a, z⟩] =>
      if b' = bu ∧ a = pos ∧ pos ≤ z ∧ z ≤ body.length then
        (segsOf r bu body sts z).map ((st, (body.drop pos).take (z - pos)) :: ·)
      else none
    | _ => none

/-- Non-walk statement kinds (0, 1, or 2 U instructions): templates, ops, budgeted calls (`callOkB`), slots, objects,
    and 0-instruction promoted `DynString` drops (`dynStringDropOk`). -/
def stmtNonWalkOk (B : Budgets) (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs) (st : Statement)
    (seg : List HStmt) (structs : List (String × List Fe.Sonatina.Ty) := []) (zeroRet : List String := []) : Option Abs :=
  match seg with
  | [] | [_] | [_, _] =>
    match tmplOk P b r a st seg with
    | some a' => some a'
    | none =>
      match opOk P b r a st seg with
      | some a' => some a'
      | none =>
        match callOkBZ zeroRet B (budgetOf B r.symbol) P fns b r a st seg (!B.isEmpty) with
        | some a' => some a'
        | none =>
          match slotOk P b r a st seg with
          | some a' => some a'
          | none =>
            match objOk structs P b r a st seg with
            | some a' => some a'
            | none => if seg.isEmpty then DynString.dynStringDropOk P b r a st else none
  | _ => none

/-- Budgeted statement checker: non-walk statement kinds, then compositional `.storage`/`.transient` path walk
    (`statePathOk`, any length `≥ 1`), then `DynString` literal allocation (`dynStringLitStmtOk`). -/
def stmtOkB (B : Budgets) (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs) (st : Statement)
    (seg : List HStmt) (structs : List (String × List Fe.Sonatina.Ty) := []) (zeroRet : List String := []) : Option Abs :=
  match stmtNonWalkOk B P fns b r a st seg structs zeroRet with
  | some a' => some a'
  | none =>
    match statePathOk B (budgetOf B r.symbol) P fns b r a st seg with
    | some a' => some a'
    | none => DynString.dynStringLitStmtOk B (budgetOf B r.symbol) structs P b r a st seg

/-- The checker's statement kinds at zero budget (`B := []`). -/
def stmtOk (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs) (st : Statement) (seg : List HStmt)
    (structs : List (String × List Fe.Sonatina.Ty) := []) : Option Abs :=
  stmtOkB [] P fns b r a st seg structs

/-- The statements with their ranges, each accepted by `stmtOkB B`, from the checker's state `a`. -/
def segsOkB (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (fns : List FnRec) (b : Body)
    (r : FnRec) (a : Abs) (segs : List (Statement × List HStmt)) (zeroRet : List String := []) : Option Abs :=
  match segs with
  | [] => some a
  | (st, seg) :: rest =>
    match stmtOkB B P fns b r a st seg structs zeroRet with
    | some a' => segsOkB B structs P fns b r a' rest zeroRet
    | none => none

/-- The statements with their ranges, each a template's, from the checker's state `a` at zero budget (`B := []`). -/
def segsOk (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (fns : List FnRec) (b : Body) (r : FnRec)
    (a : Abs) (segs : List (Statement × List HStmt)) : Option Abs :=
  segsOkB [] structs P fns b r a segs

/-! ## Blocks -/

/-- The checker's reading of the N block `n` from the state `base`: the one U block that carries it (`r.blocks`),
    its phis and parameters matching `r.phis` and `base` (`blockPhisOk`), no instruction of its terminator in the plan
    (`r.terms`), its statements with their ranges (`segsOf`, `carried`), each a template's from `base` on (`segsOk`),
    the state after them. -/
def mkBlock (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (body : Body) (r : FnRec) (n : BlockId) (base : Abs) : Option BlockSh :=
  match r.blocks.lookup n with
  | some [u] =>
    (f.block? u).bind fun bU =>
    (body.blocks[n]?).bind fun blkN =>
    if blockPhisOk body r n u blkN bU base = true ∧ (r.terms.lookup n).all List.isEmpty = true then
      (segsOf r u bU.body (carried blkN bU.term) 0).bind fun segs =>
      (segsOkB B structs P fns body r base segs).map fun exit => ⟨n, u, blkN, bU, base, segs, exit⟩
    else none
  | _ => none

/-- What `mkBlock` checks of a block, as propositions. -/
structure BlockFacts (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc)
    (fns : List FnRec) (body : Body) (r : FnRec) (bs : BlockSh) : Prop where
  bU : f.block? bs.u = some bs.bU
  blkN : body.blocks[bs.n]? = some bs.blkN
  phisOk : blockPhisOk body r bs.n bs.u bs.blkN bs.bU bs.base = true
  segs : segsOf r bs.u bs.bU.body (carried bs.blkN bs.bU.term) 0 = some bs.segs
  segsOk : segsOkB B structs P fns body r bs.base bs.segs = some bs.exit

theorem mkBlock_facts {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {n : BlockId} {base : Abs} {bs : BlockSh}
    (h : mkBlock B structs P f fns body r n base = some bs) : BlockFacts B structs P f fns body r bs := by
  unfold mkBlock at h
  split at h
  · next u hl =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨bU, hbU, blkN, hblkN, h⟩ := h
    split at h
    · next hc =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨segs, hsegs, exit, hexit, rfl⟩ := h
      exact ⟨hbU, hblkN, hc.1, hsegs, hexit⟩
    · cases h
  · cases h

/-! ## Chains of U blocks (C5) -/

/-- Read zero- or one-instruction statements from `sts` starting at `pos` inside an intermediate U block `bu`
    until reaching the `splitStmt` whose range ends at `body.length`. -/
def takeStagePrefix (r : FnRec) (bu : Nat) (body : List HStmt) :
    List Statement → Nat → Option (List (Statement × List HStmt) × Statement × List Statement)
  | [], _ => none
  | st :: rest, pos =>
    match r.stmts.lookup st.id with
    | some [⟨b', a, z⟩] =>
      if b' = bu ∧ a = pos ∧ a ≤ z ∧ z < body.length then
        (takeStagePrefix r bu body rest z).map fun (pre, sp, rem) =>
          ((st, (body.drop a).take (z - a)) :: pre, sp, rem)
      else if b' = bu ∧ a = pos ∧ (a + 1 = body.length ∨ a + 2 = body.length) ∧ z = body.length then
        some ([], st, rest)
      else none
    | some [⟨b', a, z⟩, _] =>
      if b' = bu ∧ a = pos ∧ a + 1 = body.length ∧ z = body.length then
        some ([], st, rest)
      else none
    | _ => none

theorem takeStagePrefix_spec {r : FnRec} {bu : Nat} {body : List HStmt} :
    ∀ {sts : List Statement} {pos : Nat} {pre : List (Statement × List HStmt)} {sp : Statement} {rem : List Statement},
    takeStagePrefix r bu body sts pos = some (pre, sp, rem) →
    sts = pre.map (·.1) ++ sp :: rem ∧
      ((∃ i1, body[body.length - 1]? = some i1 ∧ body.drop pos = pre.flatMap (·.2) ++ [i1] ∧
          ∀ b' a z, r.stmts.lookup sp.id = some [⟨b', a, z⟩] → z - a = 1) ∨
       (∃ i0 i1, 2 ≤ body.length ∧ body[body.length - 2]? = some i0 ∧ body[body.length - 1]? = some i1 ∧
          body.drop pos = pre.flatMap (·.2) ++ [i0, i1] ∧
          ∃ b' a z, r.stmts.lookup sp.id = some [⟨b', a, z⟩] ∧ z - a = 2))
  | [], _, _, _, _, h => by simp [takeStagePrefix] at h
  | st :: rest, pos, pre, sp, rem, h => by
    simp only [takeStagePrefix] at h
    split at h
    · next b' a z hl =>
      split at h
      · next hc =>
        obtain ⟨-, rfl, haz, hlt⟩ := hc
        cases hp : takeStagePrefix r bu body rest z with
        | none => rw [hp] at h; cases h
        | some res =>
          rw [hp] at h
          rcases res with ⟨pre', sp', rem'⟩
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨h1, hdisj⟩ := takeStagePrefix_spec hp
          refine ⟨by simp [h1], ?_⟩
          have hd : body.drop z = (body.drop a).drop (z - a) := by rw [List.drop_drop]; congr 1; omega
          rcases hdisj with ⟨i1, hi1, h3, hsz⟩ | ⟨i0, i1, hb2, hi0, hi1, h3, hsz⟩
          · exact .inl ⟨i1, hi1, by simp only [List.flatMap_cons, List.append_assoc]; rw [← h3, hd, List.take_append_drop], hsz⟩
          · exact .inr ⟨i0, i1, hb2, hi0, hi1, by simp only [List.flatMap_cons, List.append_assoc]; rw [← h3, hd, List.take_append_drop], hsz⟩
      · split at h
        · next hc =>
          obtain ⟨-, rfl, ha, hz⟩ := hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          rcases ha with ha1 | ha2
          · have hlt : a < body.length := by omega
            refine ⟨rfl, .inl ⟨body[a], ?_, ?_, fun _ _ _ h' => ?_⟩⟩
            · simp [show body.length - 1 = a by omega, List.getElem?_eq_getElem hlt]
            · simp only [List.flatMap_nil, List.nil_append]
              rw [List.drop_eq_getElem_cons hlt, List.drop_of_length_le (by omega)]
            · rw [hl] at h'; cases h'; omega
          · have hlt0 : a < body.length := by omega
            have hlt1 : a + 1 < body.length := by omega
            refine ⟨rfl, .inr ⟨body[a], body[a + 1], by omega, ?_, ?_, ?_,
              b', a, z, hl, by omega⟩⟩
            · simp [show body.length - 2 = a by omega, List.getElem?_eq_getElem hlt0]
            · simp [show body.length - 1 = a + 1 by omega, List.getElem?_eq_getElem hlt1]
            · simp only [List.flatMap_nil, List.nil_append]
              rw [List.drop_eq_getElem_cons hlt0, List.drop_eq_getElem_cons hlt1, List.drop_of_length_le (by omega)]
        · cases h
    · next b' a z _ hl =>
      split at h
      · next hc =>
        obtain ⟨-, rfl, ha, -⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hlt : a < body.length := by omega
        refine ⟨rfl, .inl ⟨body[a], ?_, ?_, fun _ _ _ h' => by rw [hl] at h'; cases h'⟩⟩
        · simp [show body.length - 1 = a by omega, List.getElem?_eq_getElem hlt]
        · simp only [List.flatMap_nil, List.nil_append]
          rw [List.drop_eq_getElem_cons hlt, List.drop_of_length_le (by omega)]
      · cases h
    · cases h

/-- Read one intermediate split stage from `(u, bU, pos, a, sts)` transitioning to `uNext`. -/
def readStage (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (b : Body) (r : FnRec) (u : Nat) (bU : HBlock) (pos : Nat) (a : Abs) (sts : List Statement) (uNext : Nat)
    (zeroRet : List String := []) :
    Option (SplitStage × List Statement) :=
  (takeStagePrefix r u bU.body sts pos).bind fun (preSegs, sp, remSts) =>
  (segsOkB B structs P fns b r a preSegs zeroRet).bind fun preExit =>
  (f.block? uNext).bind fun bUNext =>
  (bU.body[bU.body.length - 1]?).bind fun i1 =>
  if bUNext.phis.isEmpty then
    match r.stmts.lookup sp.id with
    | some [⟨_, a1, z1⟩] =>
      if z1 - a1 = 1 then
        (match sp.kind with
         | .checkIndex _ _ => splitCheckIndexOk P r bU uNext preExit sp i1 none
         | _ => splitCheckedOk P b r bU uNext preExit sp i1).map fun (kind, postExit) =>
          (⟨u, bU, pos, a, preSegs, preExit, sp, kind, uNext, 0, postExit⟩, remSts)
      else if z1 - a1 = 2 then
        if 2 ≤ bU.body.length then
          (bU.body[bU.body.length - 2]?).bind fun i0 =>
          (splitCheckIndexOk P r bU uNext preExit sp i0 (some i1)).map fun (kind, postExit) =>
            (⟨u, bU, pos, a, preSegs, preExit, sp, kind, uNext, 0, postExit⟩, remSts)
        else none
      else none
    | some [_, ⟨bu2, a2, z2⟩] =>
      if bu2 = uNext ∧ a2 = 0 ∧ z2 = 1 then
        (bUNext.body[0]?).bind fun i2 =>
        (splitDivRemOk P b r bU uNext preExit sp i1 i2).map fun (kind, postExit) =>
          (⟨u, bU, pos, a, preSegs, preExit, sp, kind, uNext, 1, postExit⟩, remSts)
      else if a2 = 0 ∧ z2 = 1 ∧ r.sides.lookup bu2 = some (.stmt sp.id) then
        (f.block? bu2).bind fun bMid =>
        (splitDivCheckedOk P b r bU bu2 bMid uNext preExit sp i1).map fun (kind, postExit) =>
          (⟨u, bU, pos, a, preSegs, preExit, sp, kind, uNext, 0, postExit⟩, remSts)
      else none
    | _ => none
  else none

/-- Extract a 1-instruction `enum.tag` terminator prefix at the end of `exitBU.body`, or `some none` when `r.terms`
    for `n` is empty. -/
def termTagOf (r : FnRec) (n : BlockId) (exitU : Nat) (exitBU : HBlock) :
    Option (Option (Nat × Fe.Sonatina.Ty × Nat)) :=
  if (r.terms.lookup n).all List.isEmpty then some none
  else match r.terms.lookup n with
    | some [⟨b', a', z'⟩] =>
      if b' = exitU ∧ z' = exitBU.body.length ∧ a' + 1 = z' then
        match exitBU.body[a']? with
        | some ⟨[(tv, ty)], .enumTag (.var u)⟩ => some (some (tv, ty, u))
        | _ => none
      else none
    | _ => none

/-- Read the stages and final tail of a U-block chain from `(u, bU, pos, a, sts)` across `rest`. -/
def readStages (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (b : Body) (r : FnRec) (u : Nat) (bU : HBlock) (pos : Nat) (a : Abs) (sts : List Statement)
    (restUs : List Nat) (zeroRet : List String := []) (tailCut : Nat := 0) :
    Option (List SplitStage × Nat × HBlock × Nat × Abs × List (Statement × List HStmt) × Abs) :=
  match restUs with
  | [] =>
    let tailBody := if tailCut = 0 then bU.body else bU.body.take (bU.body.length - tailCut)
    (segsOf r u tailBody sts pos).bind fun tailSegs =>
    (segsOkB B structs P fns b r a tailSegs zeroRet).map fun exit =>
      ([], u, bU, pos, a, tailSegs, exit)
  | uNext :: rest =>
    (readStage B structs P f fns b r u bU pos a sts uNext zeroRet).bind fun (stg, remSts) =>
    (f.block? uNext).bind fun bUNext =>
    (readStages B structs P f fns b r uNext bUNext stg.nextPos stg.postExit remSts rest zeroRet tailCut).map
      fun (stages, exitU, exitBU, tailOffset, tailBase, tailSegs, exit) =>
        (stg :: stages, exitU, exitBU, tailOffset, tailBase, tailSegs, exit)

/-- Read an N block `n` from state `base` as a chain of U blocks (`r.blocks.lookup n`), or as a message-bearing
    `fail (.assert (some msg))` revert block (`assertMsgBlockOk`). -/
def mkChain (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (body : Body) (r : FnRec) (n : BlockId) (base : Abs) (zeroRet : List String := []) : Option ChainSh :=
  match r.blocks.lookup n with
  | some (u0 :: rest) =>
    match (u0 :: rest).getLast? with
    | some exitU =>
      (f.block? u0).bind fun entryBU =>
      (f.block? exitU).bind fun exitBU =>
      (body.blocks[n]?).bind fun blkN =>
      if blockPhisOk body r n u0 blkN entryBU base = true then
        match termTagOf r n exitU exitBU with
        | some termTag? =>
          let tailCut := if termTag?.isSome then 1 else 0
          (readStages B structs P f fns body r u0 entryBU 0 base (carried blkN exitBU.term) rest zeroRet tailCut).bind
            fun (stages, exitU', exitBU', tailOffset, tailBase, tailSegs, exit) =>
            if exitU' == exitU then
              some ⟨n, u0, exitU, blkN, entryBU, exitBU', base, stages, tailOffset, tailBase, tailSegs, exit, none, termTag?⟩
            else none
        | none =>
          if !B.isEmpty ∧ rest = [] ∧ blkN.statements.isEmpty then
            match blkN.terminator with
            | .fail (.assert (some msg)) =>
              (assertMsgBlockOk msg entryBU).map fun allocLen =>
                ⟨n, u0, u0, blkN, entryBU, entryBU, base, [], 0, base, [],
                  { base with spent := base.spent + Fe.Sonatina.H.align32 allocLen }, some allocLen, none⟩
            | _ => none
          else none
      else none
    | none => none
  | _ => none

/-- Inductive linkage invariant across the stages of a chain down to `(exitU, exitBU, tailOffset, tailBase, tailSegs, exit)`. -/
def ChainLinked (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc)
    (fns : List FnRec) (body : Body) (r : FnRec) (exitU : Nat) (exitBU : HBlock) (tailOffset : Nat) (tailBase : Abs)
    (tailSegs : List (Statement × List HStmt)) (exit : Abs) (zeroRet : List String := [])
    (tailCut : Nat := 0) :
    List SplitStage → Nat → HBlock → Nat → Abs → List Statement → Prop
  | [], u, bU, pos, a, sts =>
    u = exitU ∧ bU = exitBU ∧ pos = tailOffset ∧ a = tailBase ∧ f.block? exitU = some exitBU ∧
      segsOf r exitU (if tailCut = 0 then exitBU.body else exitBU.body.take (exitBU.body.length - tailCut)) sts tailOffset =
        some tailSegs ∧
      segsOkB B structs P fns body r tailBase tailSegs zeroRet = some exit
  | stg :: suf, u, bU, pos, a, sts =>
    stg.u = u ∧ stg.bU = bU ∧ stg.startPos = pos ∧ stg.base = a ∧ f.block? stg.u = some stg.bU ∧
      segsOkB B structs P fns body r stg.base stg.preSegs zeroRet = some stg.preExit ∧
      stg.bU.body.drop stg.startPos = stg.preSegs.flatMap (·.2) ++ stg.tailInsts ∧
      SplitStageOk P body r stg ∧
      ∃ remSts bUNext, sts = stg.preSegs.map (·.1) ++ stg.splitStmt :: remSts ∧
        f.block? stg.nextU = some bUNext ∧ bUNext.phis = [] ∧
        (match stg.nextHeadInst? with
         | some i => bUNext.body[0]? = some i ∧ stg.nextPos = 1
         | none => stg.nextPos = 0) ∧
        (match stg.kind with
         | .divChecked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ midU _ bMid => f.block? midU = some bMid
         | _ => True) ∧
        ChainLinked B structs P f fns body r exitU exitBU tailOffset tailBase tailSegs exit zeroRet tailCut suf stg.nextU bUNext
          stg.nextPos stg.postExit remSts

/-- What `mkChain` checks of an N block's U-block chain, as propositions. -/
structure ChainFacts (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc)
    (fns : List FnRec) (body : Body) (r : FnRec) (cs : ChainSh) (zeroRet : List String := []) : Prop where
  entryBU : f.block? cs.u = some cs.entryBU
  exitBU : f.block? cs.exitU = some cs.exitBU
  blkN : body.blocks[cs.n]? = some cs.blkN
  phisOk : blockPhisOk body r cs.n cs.u cs.blkN cs.entryBU cs.base = true
  termTagOk : ∀ tv ty u, cs.termTag? = some (tv, ty, u) →
    0 < cs.exitBU.body.length ∧ cs.exitBU.body[cs.exitBU.body.length - 1]? = some ⟨[(tv, ty)], .enumTag (.var u)⟩
  assertOrLinked :
    (∃ allocLen msg, cs.assertMsgAlloc? = some allocLen ∧ cs.termTag? = none ∧ cs.stages = [] ∧ cs.u = cs.exitU ∧
      cs.entryBU = cs.exitBU ∧ cs.blkN.statements = #[] ∧ cs.blkN.terminator = .fail (.assert (some msg)) ∧
      assertMsgBlockOk msg cs.entryBU = some allocLen ∧
      cs.exit = { cs.base with spent := cs.base.spent + Fe.Sonatina.H.align32 allocLen }) ∨
    (cs.assertMsgAlloc? = none ∧
      ChainLinked B structs P f fns body r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit zeroRet
        (if cs.termTag?.isSome then 1 else 0) cs.stages cs.u cs.entryBU 0 cs.base (carried cs.blkN cs.exitBU.term))

theorem readStage_facts {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {b : Body} {r : FnRec} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement}
    {uNext : Nat} {stg : SplitStage} {remSts : List Statement} {zeroRet : List String} (hbU : f.block? u = some bU)
    (h : readStage B structs P f fns b r u bU pos a sts uNext zeroRet = some (stg, remSts)) :
    stg.u = u ∧ stg.bU = bU ∧ stg.startPos = pos ∧ stg.base = a ∧ stg.nextU = uNext ∧ f.block? stg.u = some stg.bU ∧
      segsOkB B structs P fns b r stg.base stg.preSegs zeroRet = some stg.preExit ∧
      stg.bU.body.drop stg.startPos = stg.preSegs.flatMap (·.2) ++ stg.tailInsts ∧
      SplitStageOk P b r stg ∧
      ∃ bUNext, sts = stg.preSegs.map (·.1) ++ stg.splitStmt :: remSts ∧
        f.block? stg.nextU = some bUNext ∧ bUNext.phis = [] ∧
        (match stg.nextHeadInst? with
         | some i => bUNext.body[0]? = some i ∧ stg.nextPos = 1
         | none => stg.nextPos = 0) ∧
        (match stg.kind with
         | .divChecked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ midU _ bMid => f.block? midU = some bMid
         | _ => True) := by
  unfold readStage at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨⟨preSegs, sp, rem'⟩, htake, preExit, hpreOk, bUNext, hbUNext, i1, hi1, h⟩ := h
  obtain ⟨hsts, hdisj⟩ := takeStagePrefix_spec htake
  split at h
  · next hphis =>
    have hphis' : bUNext.phis = [] := List.isEmpty_iff.mp hphis
    split at h
    · next bu1 a1 z1 hlsp =>
      split at h
      · next hlen1 =>
        rcases hdisj with ⟨i1', hi1', hdrop, -⟩ | ⟨-, -, -, -, -, -, b', a', z', hl', hsz⟩
        · rw [hi1] at hi1'; cases hi1'
          simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨⟨kind, postExit⟩, hsp, rfl, rfl⟩ := h
          cases hsk : sp.kind with
          | checkIndex index_n array_n =>
            simp only [hsk] at hsp
            obtain ⟨_, index', array', _, _, len', _, bits', cop', lhs', rhs', _, z1c, z1tc, z2c?, panicU', pot',
              _, hti_eq, _, _, _, _, _, _, _, hz2p, hki⟩ := splitCheckIndexOk_spec hsp
            cases z2c?
            · obtain ⟨-, -, hpe_eq⟩ := hz2p
              cases hki
              have hti : SplitStage.tailInsts
                  ⟨u, bU, pos, a, preSegs, preExit, sp,
                    .checkIndex bits' len' index' array' cop' lhs' rhs' z1c z1tc none panicU' pot', uNext, 0, postExit⟩ = [i1] := by
                simp [SplitStage.tailInsts, SplitStage.tailInst, SplitStage.tailInst2?, hti_eq]
              refine ⟨rfl, rfl, rfl, rfl, rfl, hbU, hpreOk, by simpa [hti] using hdrop, ?_,
                bUNext, hsts, hbUNext, hphis', ?_, ?_⟩
              · dsimp only [SplitStageOk, SplitStage.tailInst, SplitStage.tailInst2?]
                rw [← hti_eq]; exact hsp
              · simp [SplitStage.nextHeadInst?]
              · simp
            · cases hz2p.1
          | _ =>
            simp only [hsk] at hsp
            obtain ⟨_, v_c, op_c, x_c, y_c, z, zt, ovf, ovft, oop, ox, oy, _, bits', sg', panicU',
              _, hi1_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hki, -⟩ := splitCheckedOk_spec hsp
            cases hki
            have hti : SplitStage.tailInsts
                ⟨u, bU, pos, a, preSegs, preExit, sp,
                  .checkedArith op_c oop bits' sg' x_c.value y_c.value ox oy v_c z ovf zt ovft panicU', uNext, 0, postExit⟩ = [i1] := by
              simp [SplitStage.tailInsts, SplitStage.tailInst, SplitStage.tailInst2?, hi1_eq]
            refine ⟨rfl, rfl, rfl, rfl, rfl, hbU, hpreOk, by simpa [hti] using hdrop, ?_,
              bUNext, hsts, hbUNext, hphis', ?_, ?_⟩
            · dsimp only [SplitStageOk, SplitStage.tailInst, SplitStage.tailInst2?]
              rw [← hi1_eq]; simpa [hsk] using hsp
            · simp [SplitStage.nextHeadInst?]
            · simp
        · rw [hl'] at hlsp; cases hlsp; omega
      · split at h
        · next hlen2 =>
          split at h
          · rcases hdisj with ⟨-, -, -, hsz⟩ | ⟨i0', i1', _, hi0', hi1', hdrop, -⟩
            · exact absurd (hsz _ _ _ hlsp) (by omega)
            · obtain ⟨i0, hi0, h⟩ := Option.bind_eq_some_iff.mp h
              rw [hi0] at hi0'; cases hi0'
              rw [hi1] at hi1'; cases hi1'
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
              obtain ⟨⟨kind, postExit⟩, hsp, rfl, rfl⟩ := h
              obtain ⟨_, index', array', _, _, len', _, bits', cop', lhs', rhs', _, z1c, z1tc, z2c?, panicU', pot',
                _, hti_eq, _, _, _, _, _, _, _, hz2p, hki⟩ := splitCheckIndexOk_spec hsp
              cases z2c? with
              | none => cases hz2p.1
              | some pz =>
                rcases pz with ⟨z2c, z2tc⟩
                obtain ⟨hi1_eq, -, -, -, -⟩ := hz2p
                cases hki
                have hti2 : SplitStage.tailInst2?
                    ⟨u, bU, pos, a, preSegs, preExit, sp,
                      .checkIndex bits' len' index' array' cop' lhs' rhs' z1c z1tc (some (z2c, z2tc)) panicU' pot',
                      uNext, 0, postExit⟩ = some i1 := by
                  simp [SplitStage.tailInst2?, ← hi1_eq]
                have hti : SplitStage.tailInsts
                    ⟨u, bU, pos, a, preSegs, preExit, sp,
                      .checkIndex bits' len' index' array' cop' lhs' rhs' z1c z1tc (some (z2c, z2tc)) panicU' pot',
                      uNext, 0, postExit⟩ = [i0', i1] := by
                  simp [SplitStage.tailInsts, SplitStage.tailInst, hti2, hti_eq]
                refine ⟨rfl, rfl, rfl, rfl, rfl, hbU, hpreOk, by simpa [hti] using hdrop, ?_,
                  bUNext, hsts, hbUNext, hphis', ?_, ?_⟩
                · dsimp only [SplitStageOk]
                  have ht1 : SplitStage.tailInst
                      ⟨u, bU, pos, a, preSegs, preExit, sp,
                        .checkIndex bits' len' index' array' cop' lhs' rhs' z1c z1tc (some (z2c, z2tc)) panicU' pot',
                        uNext, 0, postExit⟩ = i0' := by
                    simp [SplitStage.tailInst, hti_eq]
                  rw [ht1, hti2]; exact hsp
                · simp [SplitStage.nextHeadInst?]
                · simp
          · cases h
        · cases h
    · next _ bu2 a2 z2 hlsp =>
      rcases hdisj with ⟨i1', hi1', hdrop, -⟩ | ⟨-, -, -, -, -, -, b', a', z', hl', -⟩
      · rw [hi1] at hi1'; cases hi1'
        split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
          obtain ⟨i2, hi2, ⟨kind, postExit⟩, hsp, rfl, rfl⟩ := h
          obtain ⟨_, v', op', x', y', fz, fzt, a0, b0, z, zt, bop, ox, oy, _, bits', sg', panicU',
            _, hi1_eq, hi2_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hki, -⟩ := splitDivRemOk_spec hsp
          cases hki
          have hti : SplitStage.tailInsts
              ⟨u, bU, pos, a, preSegs, preExit, sp,
                .divRem op' bop bits' sg' x'.value y'.value ox oy v' fz z fzt zt a0 b0 panicU', uNext, 1, postExit⟩ = [i1] := by
            simp [SplitStage.tailInsts, SplitStage.tailInst, SplitStage.tailInst2?, hi1_eq]
          refine ⟨rfl, rfl, rfl, rfl, rfl, hbU, hpreOk, by simpa [hti] using hdrop, ?_,
            bUNext, hsts, hbUNext, hphis', ?_, ?_⟩
          · dsimp only [SplitStageOk, SplitStage.tailInst]; refine ⟨i2, ?_⟩; rw [← hi1_eq]; exact hsp
          · simp [SplitStage.nextHeadInst?, ← hi2_eq, hi2]
          · simp
        · split at h
          · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
            obtain ⟨bMid, hbMid, ⟨kind, postExit⟩, hsp, rfl, rfl⟩ := h
            obtain ⟨_, v', x', y', fz, fzt, a0, b0, z, zt, ovf, ovft, dop, ox, oy, _, bits', sg', panicZeroU', panicOvfU',
              _, hi1_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hki, -⟩ :=
              splitDivCheckedOk_spec hsp
            cases hki
            have hti : SplitStage.tailInsts
                ⟨u, bU, pos, a, preSegs, preExit, sp,
                  .divChecked bits' sg' x'.value y'.value ox oy v' fz z ovf fzt zt ovft a0 b0 panicZeroU' bu2 panicOvfU' bMid,
                  uNext, 0, postExit⟩ = [i1] := by
              simp [SplitStage.tailInsts, SplitStage.tailInst, SplitStage.tailInst2?, hi1_eq]
            refine ⟨rfl, rfl, rfl, rfl, rfl, hbU, hpreOk, by simpa [hti] using hdrop, ?_,
              bUNext, hsts, hbUNext, hphis', ?_, ?_⟩
            · dsimp only [SplitStageOk, SplitStage.tailInst]; rw [← hi1_eq]; exact hsp
            · simp [SplitStage.nextHeadInst?]
            · simpa using hbMid
          · cases h
      · rw [hl'] at hlsp; cases hlsp
    · cases h
  · cases h

theorem readStages_facts {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {b : Body} {r : FnRec} {zeroRet : List String} {tailCut : Nat} :
    ∀ {rest : List Nat} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement}
      {stages : List SplitStage} {exitU : Nat} {exitBU : HBlock} {tailOffset : Nat} {tailBase : Abs}
      {tailSegs : List (Statement × List HStmt)} {exit : Abs},
    f.block? u = some bU →
    readStages B structs P f fns b r u bU pos a sts rest zeroRet tailCut =
      some (stages, exitU, exitBU, tailOffset, tailBase, tailSegs, exit) →
    f.block? exitU = some exitBU ∧
      ChainLinked B structs P f fns b r exitU exitBU tailOffset tailBase tailSegs exit zeroRet tailCut stages u bU pos a sts
  | [], u, bU, pos, a, sts, stages, exitU, exitBU, tailOffset, tailBase, tailSegs, exit, hbU, h => by
    simp only [readStages, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨ts, hts, ex, hex, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hbU, rfl, rfl, rfl, rfl, hbU, hts, hex⟩
  | uNext :: rest, u, bU, pos, a, sts, stages, exitU, exitBU, tailOffset, tailBase, tailSegs, exit, hbU, h => by
    simp only [readStages, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨p, hst, bUNext, hbUNext, res', hrest, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rcases p with ⟨stg, remSts⟩
    rcases res' with ⟨stgs', eU', eBU', tOff', tB', tS', ex'⟩
    dsimp only at hbUNext hrest
    obtain ⟨hu, hbU', hpos, ha, hnu, hfb, hpreOk, hdrop, hspOk, bUN', hsts, hbUN', hphis', hnh, hmid⟩ :=
      readStage_facts hbU hst
    rw [hnu, hbUNext] at hbUN'
    cases hbUN'
    obtain ⟨heBU, hlink⟩ := readStages_facts hbUNext hrest
    refine ⟨heBU, hu, hbU', hpos, ha, hfb, hpreOk, hdrop, hspOk, remSts, bUNext,
      hsts, ?_, hphis', hnh, hmid, ?_⟩
    · dsimp only; rw [hnu]; exact hbUNext
    · dsimp only; rw [hnu]; exact hlink

private theorem termTagOf_some {r : FnRec} {n : BlockId} {exitU : Nat} {exitBU : HBlock}
    {tv : Nat} {ty : Fe.Sonatina.Ty} {u : Nat} (h : termTagOf r n exitU exitBU = some (some (tv, ty, u))) :
    0 < exitBU.body.length ∧ exitBU.body[exitBU.body.length - 1]? = some ⟨[(tv, ty)], .enumTag (.var u)⟩ := by
  unfold termTagOf at h
  split at h
  · cases h
  · split at h
    · next b' a' z' _ =>
      split at h
      · next hc =>
        obtain ⟨rfl, hz, ha⟩ := hc
        split at h
        · next tv' ty' u' hget =>
          cases h
          exact ⟨by omega, by simpa [show exitBU.body.length - 1 = a' by omega] using hget⟩
        · cases h
      · cases h
    · cases h

theorem mkChain_facts {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {n : BlockId} {base : Abs} {cs : ChainSh} {zeroRet : List String}
    (h : mkChain B structs P f fns body r n base zeroRet = some cs) :
    ChainFacts B structs P f fns body r cs zeroRet := by
  unfold mkChain at h
  split at h
  · next u0 rest hl =>
    split at h
    · next exitU hlast =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨entryBU, hentryBU, exitBU, hexitBU, blkN, hblkN, h⟩ := h
      split at h
      · next hphis =>
        cases htt : termTagOf r n exitU exitBU with
        | some tt =>
          simp only [htt] at h
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨stages, exitU', exitBU', tOff, tBase, tSegs, exit⟩, hrs, h⟩ := h
          split at h
          · next heq =>
            cases h
            have huEq : exitU' = exitU := beq_iff_eq.mp heq
            subst huEq
            obtain ⟨heBU, hlink⟩ := readStages_facts hentryBU hrs
            rw [heBU] at hexitBU
            cases hexitBU
            refine ⟨hentryBU, heBU, hblkN, hphis, fun tv ty u hEq => ?_, .inr ⟨rfl, hlink⟩⟩
            subst hEq
            exact termTagOf_some htt
          · cases h
        | none =>
          simp only [htt] at h
          split at h
          · next hc2 =>
            obtain ⟨_, hrest, hemp⟩ := hc2
            cases hterm : blkN.terminator with
            | fail reason =>
              cases reason with
              | assert msg? =>
                cases msg? with
                | none => simp [hterm] at h
                | some msg =>
                  simp only [hterm, Option.map_eq_some_iff] at h
                  obtain ⟨allocLen, hokA, rfl⟩ := h
                  exact ⟨hentryBU, hentryBU, hblkN, hphis, (fun _ _ _ hc => by cases hc),
                    .inl ⟨allocLen, msg, rfl, rfl, rfl, rfl, rfl, Array.isEmpty_iff.mp hemp, hterm, hokA, rfl⟩⟩
            | _ => simp [hterm] at h
          · cases h
      · cases h
    · cases h
  · cases h

/-! ## The finder (untrusted) -/

/-- The N blocks the checker reads, depth first from `n` (at most `fuel` deep) after those of `acc` (the blocks seen,
    the blocks finished): each before the blocks it leads to, but along a back edge (reverse postorder). -/
def order (next : BlockId → List BlockId) : Nat → BlockId → List BlockId × List BlockId → List BlockId × List BlockId
  | 0, _, acc => acc
  | fuel + 1, n, (seen, post) =>
    if seen.contains n then (seen, post)
    else
      let acc := (next n).foldl (fun acc m => order next fuel m acc) (n :: seen, post)
      (acc.1, n :: acc.2)

/-- The blocks the N block `n` leads to, by its terminator against its exit U block's. -/
def nextOf (f : HFunc) (body : Body) (r : FnRec) (n : BlockId) : List BlockId :=
  match r.blocks.lookup n, body.blocks[n]? with
  | some us, some blkN =>
    match us.getLast? with
    | some uExit => ((f.block? uExit).map fun bU => termSuccs blkN.terminator bU.term).getD []
    | none => []
  | _, _ => []

/-- The meet of two checker states: the values both define with the same class, the U values both bind, and the
    slots both keep alike. -/
def Abs.meet (a a' : Abs) : Abs :=
  let dN' := a.dN.filter fun p => a.cls p.1 == some p.2 && a'.cls p.1 == some p.2
  let sl := SlotAbs.meet a.slots a'.slots
  { dN := dN'
    dU := a.dU.filter a'.dU.contains
    slots := { sl with extSnaps := sl.extSnaps.filter fun v =>
      (dN'.lookup v).isSome && (a.dN.countP (·.1 == v) == 1) && (a'.dN.countP (·.1 == v) == 1) }
    written := a.written.filter a'.written.contains
    spent := max a.spent a'.spent
    tags := a.tags.filter a'.tags.contains }

/-- Compatibility `baseOf` for single-block shapes (`scripts/Link2Census.lean`). -/
def baseOf (blks : List BlockSh) (n : BlockId) (init : Option Abs) : Abs :=
  ((blks.filter fun bs => (termSuccs bs.blkN.terminator bs.bU.term).contains n).foldl
    (fun acc bs => some ((acc.map (·.meet bs.exit)).getD bs.exit)) init).getD default

/-- The exit state along the edge from `cs` to `n`: adds `(u, variant)` to `tags` when `cs` ends in a `matchEnum`
    whose only edge to `n` is a single case for `variant`. -/
def edgeExitFor (cs : ChainSh) (n : BlockId) : Abs :=
  match cs.termTag?, cs.blkN.terminator with
  | some (_, _, u), .matchEnum _ _ cases def_ =>
    if def_.map (·.block) == some n then cs.exit
    else match cases.toList.filter (·.target.block == n) with
      | [c] => { cs.exit with tags := (u, c.variant) :: cs.exit.tags }
      | _ => cs.exit
  | _, _ => cs.exit

/-- The base of the N block `n`: the meet of `init` and the edge exits of the chains of `blks` that lead to it. -/
def chainBaseOf (blks : List ChainSh) (n : BlockId) (init : Option Abs) : Abs :=
  ((blks.filter fun cs => (termSuccs cs.blkN.terminator cs.exitBU.term).contains n).foldl
    (fun acc cs =>
      let ex := edgeExitFor cs n
      some ((acc.map (·.meet ex)).getD ex)) init).getD default

/-- The post-phi base of N block `n` from `blks` and `init` (untrusted finder). -/
def phiBaseOf (P : Program) (f : HFunc) (body : Body) (r : FnRec) (blks : List ChainSh) (n : BlockId)
    (init : Option Abs) : Abs :=
  let pre := chainBaseOf blks n init
  match r.blocks.lookup n, body.blocks[n]? with
  | some (u :: _), some blkN =>
    match f.block? u with
    | some bU =>
      if bU.phis.isEmpty && blkN.params.isEmpty then pre
      else
        let preds := blks.filter fun cs => (termSuccs cs.blkN.terminator cs.exitBU.term).contains n
        let edgesTo (cs : ChainSh) : List Successor :=
          match cs.blkN.terminator, cs.exitBU.term with
          | .goto t, _ => if t.block == n then [t] else []
          | .branch _ t e, .base (.br (.imm _ x) _ _) =>
            let s := if x != 0 then t else e
            if s.block == n then [s] else []
          | .branch _ t e, _ => (if t.block == n then [t] else []) ++ (if e.block == n then [e] else [])
          | _, _ => []
        let inEdges := preds.flatMap fun cs => (edgesTo cs).map (cs, ·)
        let ps := blkN.params.toList
        let dsts := phiDsts bU
        let sroots := phiSlotRoots r bU
        let dN0 := pre.dN.filter fun p => !ps.contains p.1
        let dU0 := pre.dU.filter fun k => !dsts.contains k
        let slots0 := pre.slots.slots.filter fun e => !sroots.contains e.1
        let paramCls (v : ValueId) (j : Nat) : Option Class :=
          if (r.val v).isNone then some .erased
          else (inEdges.findSome? fun (cs, t) =>
            (t.args[j]?).bind fun arg => cs.exit.cls arg.value) <|> valClass P body v
        let dN1 := (ps.zipIdx).foldl (fun acc (v, j) =>
          match paramCls v j with
          | some c => (v, c) :: acc
          | none => acc) dN0
        let dU1 := dsts ++ dU0
        let slotCls (root : RootId) : Option Class :=
          preds.findSome? fun cs => (cs.exit.slots.slots.lookup root).map (·.2)
        let slots1 := (bU.phis.zipIdx).foldl (fun acc (phi, idx) =>
          match r.phis.lookup (u, idx) with
          | some (.slot root) =>
            match slotCls root with
            | some c => (root, .var phi.dst, c) :: acc.filter (·.1 != root)
            | none => acc
          | _ => acc) slots0
        { dN := dN1
          dU := dU1
          slots := { slots := slots1, extSnaps := pre.slots.extSnaps.filter fun v => !ps.contains v && (dN1.lookup v).isSome }
          written := pre.written.filter fun w => !dsts.contains w.1
          spent := pre.spent
          tags := pre.tags.filter fun t => !dsts.contains t.1 }
    | none => pre
  | _, _ => pre

private def refineStep (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc)
    (fns : List FnRec) (body : Body) (r : FnRec) (a0 : Abs) (blks : List ChainSh) (zeroRet : List String := []) :
    Option (List ChainSh × Bool) :=
  (blks.map (·.n)).foldlM (fun (cur, changed) n =>
    let init := if n = body.entry then some a0 else none
    let base' := phiBaseOf P f body r cur n init
    match cur.find? (·.n == n) with
    | some cs =>
      if base' == cs.base then some (cur, changed)
      else (mkChain B structs P f fns body r n base' zeroRet).map fun cs' =>
        (cur.map (fun x => if x.n == n then cs' else x), true)
    | none => none) (blks, false)

private def refineChains (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc)
    (fns : List FnRec) (body : Body) (r : FnRec) (a0 : Abs) (fuel : Nat) (blks : List ChainSh)
    (zeroRet : List String := []) : Option (List ChainSh) :=
  match fuel with
  | 0 => some blks
  | fuel + 1 => do
    let (blks', changed) ← refineStep B structs P f fns body r a0 blks zeroRet
    if changed then refineChains B structs P f fns body r a0 fuel blks' zeroRet else some blks'

/-- The chains the checker reads from the entry, each from its base, `a0` the entry's state: the finder's, which
    nothing trusts (`chainTermOk` checks every edge). -/
def chainsOf (B : Budgets) (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (body : Body) (r : FnRec) (a0 : Abs) (zeroRet : List String := []) : Option (List ChainSh) := do
  let ns := (order (nextOf f body r) (body.blocks.size + 1) body.entry ([], [])).2
  let blks ← ns.foldlM
    (fun blks n => (mkChain B structs P f fns body r n
      (phiBaseOf P f body r blks n (if n = body.entry then some a0 else none)) zeroRet).map (blks ++ [·])) []
  refineChains B structs P f fns body r a0 (blks.length + 2) blks zeroRet

private theorem refineStep_facts {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {a0 : Abs} {zeroRet : List String} :
    ∀ {blks cur' : List ChainSh} {changed : Bool},
    (∀ cs ∈ blks, ChainFacts B structs P f fns body r cs zeroRet) →
    refineStep B structs P f fns body r a0 blks zeroRet = some (cur', changed) →
    ∀ cs ∈ cur', ChainFacts B structs P f fns body r cs zeroRet := by
  intro blks cur' changed hblks h
  unfold refineStep at h
  suffices H : ∀ (ns : List BlockId) (cur : List ChainSh) (ch : Bool),
      (∀ cs ∈ cur, ChainFacts B structs P f fns body r cs zeroRet) →
      ns.foldlM (fun (cur, changed) n =>
        let init := if n = body.entry then some a0 else none
        let base' := phiBaseOf P f body r cur n init
        match cur.find? (·.n == n) with
        | some cs =>
          if base' == cs.base then some (cur, changed)
          else (mkChain B structs P f fns body r n base' zeroRet).map fun cs' =>
            (cur.map (fun x => if x.n == n then cs' else x), true)
        | none => none) (cur, ch) = some (cur', changed) →
      ∀ cs ∈ cur', ChainFacts B structs P f fns body r cs zeroRet from
    H (blks.map (·.n)) blks false hblks h
  intro ns
  induction ns with
  | nil =>
    intro cur ch hcur h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hcur
  | cons n ns ih =>
    intro cur ch hcur h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨cur₁, ch₁⟩, hstep, hrest⟩ := h
    apply ih cur₁ ch₁ _ hrest
    cases hfind : cur.find? (·.n == n) with
    | none => simp [hfind] at hstep
    | some cs =>
      simp only [hfind] at hstep
      by_cases hbe : phiBaseOf P f body r cur n (if n = body.entry then some a0 else none) == cs.base
      · simp only [hbe, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        exact hcur
      · simp only [hbe, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hstep
        obtain ⟨cs', hcs', hpair⟩ := hstep
        cases hpair
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        split
        · exact mkChain_facts hcs'
        · exact hcur y hy

private theorem refineChains_facts {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program}
    {f : HFunc} {fns : List FnRec} {body : Body} {r : FnRec} {a0 : Abs} {zeroRet : List String} :
    ∀ (fuel : Nat) {blks blks' : List ChainSh},
    (∀ cs ∈ blks, ChainFacts B structs P f fns body r cs zeroRet) →
    refineChains B structs P f fns body r a0 fuel blks zeroRet = some blks' →
    ∀ cs ∈ blks', ChainFacts B structs P f fns body r cs zeroRet
  | 0, blks, blks', hblks, h => by
    simp only [refineChains, Option.some.injEq] at h
    exact h ▸ hblks
  | fuel + 1, blks, blks', hblks, h => by
    simp only [refineChains, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨cur', ch⟩, hstep, hrest⟩ := h
    have hcur' := refineStep_facts hblks hstep
    split at hrest
    · exact refineChains_facts fuel hcur' hrest
    · cases hrest; exact hcur'

theorem chainsOf_facts {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {a0 : Abs} {blks : List ChainSh} {zeroRet : List String}
    (h : chainsOf B structs P f fns body r a0 zeroRet = some blks) :
    ∀ cs ∈ blks, ChainFacts B structs P f fns body r cs zeroRet := by
  unfold chainsOf at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨blks0, hinit, href⟩ := h
  refine refineChains_facts (blks0.length + 2) ?_ href
  generalize (order (nextOf f body r) (body.blocks.size + 1) body.entry ([], [])).2 = ns at hinit
  suffices H : ∀ (ns : List BlockId) (acc : List ChainSh),
      (∀ cs ∈ acc, ChainFacts B structs P f fns body r cs zeroRet) →
      ns.foldlM (fun blks n => (mkChain B structs P f fns body r n (phiBaseOf P f body r blks n
        (if n = body.entry then some a0 else none)) zeroRet).map (blks ++ [·])) acc = some blks0 →
      ∀ cs ∈ blks0, ChainFacts B structs P f fns body r cs zeroRet from
    H ns [] (fun _ h => absurd h List.not_mem_nil) hinit
  intro ns
  induction ns with
  | nil =>
    intro acc hacc h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    exact h ▸ hacc
  | cons n ns ih =>
    intro acc hacc h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨acc', ⟨cs, hcs, rfl⟩, h⟩ := h
    refine ih _ (fun cs' hm => ?_) h
    rcases List.mem_append.mp hm with hm | hm
    · exact hacc cs' hm
    · rw [List.mem_singleton.mp hm]
      exact mkChain_facts hcs

/-! ## The prologue -/

/-- An operand of `blk` (a phi's, an instruction's, a terminator's) reads the U value `z`. -/
def readsBlock (blk : HBlock) (z : Nat) : Bool :=
  blk.phis.any (·.incoming.any (·.1 == .var z)) || blk.body.any (·.inst.args.contains (.var z)) ||
    blk.term.skel.args.contains (.var z)

/-- An operand of `blks` reads the U value `z`. -/
def readsIn (blks : List HBlock) (z : Nat) : Bool :=
  blks.any (readsBlock · z)

/-- An operand of `f` (a phi's, an instruction's, a terminator's) reads the U value `z`. -/
def reads (f : HFunc) (z : Nat) : Bool :=
  readsIn f.blocks z

/-- The prologue's instructions, each an `obj.alloc` of one result that is no U parameter and that no operand of
    `blks` reads: their results. -/
def deadObjsIn (f : HFunc) (blks : List HBlock) : List HStmt → Option (List Nat)
  | [] => some []
  | ⟨[(z, _)], .objAlloc _⟩ :: is =>
    if z ∉ f.params.map (·.1) ∧ readsIn blks z = false then (deadObjsIn f blks is).map (z :: ·) else none
  | _ => none

/-- The prologue's instructions, each an `obj.alloc` of one result that is no U parameter and that no operand of `f`
    reads: their results. -/
def deadObjs (f : HFunc) : List HStmt → Option (List Nat) :=
  deadObjsIn f f.blocks

/-- The U blocks of `f` reached/checked by `chains`, `r.helpers`, and `r.sides`. -/
def liveUBlocks (f : HFunc) (r : FnRec) (chains : List ChainSh) : List HBlock :=
  (chains.flatMap fun cs => cs.entryBU :: cs.exitBU :: cs.stages.map (·.bU)) ++
    r.helpers.filterMap (fun (u, _) => f.block? u) ++
    r.sides.filterMap (fun (u, _) => f.block? u)

/-- The checker's state at the start of the body's entry block: `entryAbs`, the dead objects' results bound too, so
    that no template binds them again. -/
def proAbs (P : Program) (b : Body) (r : FnRec) (f : HFunc) (zs : List Nat) (allowCap : Bool := false) : Abs :=
  { entryAbsB allowCap P b r f.params with dU := zs ++ (entryAbsB allowCap P b r f.params).dU }

/-- What `deadObjsIn` accepts of a nonempty prologue, as propositions. -/
theorem deadObjsIn_cons {f : HFunc} {blks : List HBlock} {i : HStmt} {is : List HStmt} {zs : List Nat}
    (h : deadObjsIn f blks (i :: is) = some zs) :
    ∃ z t ty zs', i = ⟨[(z, t)], .objAlloc ty⟩ ∧ z ∉ f.params.map (·.1) ∧ deadObjsIn f blks is = some zs' ∧
      zs = z :: zs' := by
  obtain ⟨dsts, inst⟩ := i
  rcases dsts with _ | ⟨⟨z, t⟩, _ | ⟨_, _⟩⟩
  · rw [deadObjsIn.eq_def] at h
    simp at h
  · cases inst
    case objAlloc ty =>
      simp only [deadObjsIn] at h
      split at h
      · next hc =>
        obtain ⟨zs', hzs, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨z, t, ty, zs', rfl, hc.1, hzs, rfl⟩
      · cases h
    all_goals
      rw [deadObjsIn.eq_def] at h
      simp at h
  · rw [deadObjsIn.eq_def] at h
    simp at h

/-- What `deadObjs` accepts of a nonempty prologue, as propositions. -/
theorem deadObjs_cons {f : HFunc} {i : HStmt} {is : List HStmt} {zs : List Nat}
    (h : deadObjs f (i :: is) = some zs) :
    ∃ z t ty zs', i = ⟨[(z, t)], .objAlloc ty⟩ ∧ z ∉ f.params.map (·.1) ∧ deadObjs f is = some zs' ∧
      zs = z :: zs' :=
  deadObjsIn_cons h

/-- The prologue's dead objects' results are no U parameters. -/
theorem deadObjsIn_params {f : HFunc} {blks : List HBlock} :
    ∀ {body : List HStmt} {zs : List Nat}, deadObjsIn f blks body = some zs → ∀ k ∈ f.params.map (·.1), k ∉ zs
  | [], zs, h, k, _ => by
    simp only [deadObjsIn, Option.some.injEq] at h
    subst h
    simp
  | _ :: _, _, h, k, hk => by
    obtain ⟨z, t, ty, zs', -, hz, hd', rfl⟩ := deadObjsIn_cons h
    intro hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hz hk
    · exact deadObjsIn_params hd' k hk hm

/-- The prologue's dead objects' results are no U parameters. -/
theorem deadObjs_params {f : HFunc} {body : List HStmt} {zs : List Nat}
    (h : deadObjs f body = some zs) : ∀ k ∈ f.params.map (·.1), k ∉ zs :=
  deadObjsIn_params h

/-- A run of the prologue's dead objects: it goes on, the environment the same but at their results, the world and
    the heap requests the same. -/
theorem deadObjsIn_run {S : HSection} {I : ExecutionEnv} {f : HFunc} {blks : List HBlock} :
    ∀ {body : List HStmt} {zs : List Nat} {env : HEnv} {hs : Fe.Sonatina.H.State} {out : BOut},
    deadObjsIn f blks body = some zs → ExecBody S I env body hs out →
    ∃ env' hs', out = .cont env' hs' ∧ (∀ k, k ∉ zs → env'[k]? = env[k]?) ∧ hs'.world = hs.world ∧
      hs'.heapReq = hs.heapReq ∧ hs.blocks.size ≤ hs'.blocks.size ∧
      (∀ b, b < hs.blocks.size → hs'.blocks[b]? = hs.blocks[b]?)
  | [], _, _, _, _, _, hb => by
    cases hb
    exact ⟨_, _, rfl, fun _ _ => rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩
  | _ :: _, _, env, hs, _, hd, hb => by
    obtain ⟨z, t, ty, zs', rfl, -, hd', rfl⟩ := deadObjsIn_cons hd
    cases hb with
    | objAlloc hsi hn ha hf hbv hr =>
      obtain ⟨env'', hs'', rfl, hag, hw, hh, hsz, hbl⟩ := deadObjsIn_run hd' hr
      have henv := bindVals_one hbv
      subst henv
      simp only [Fe.Sonatina.H.State.allocObj, Array.size_push] at hsz hbl
      refine ⟨env'', hs'', rfl, fun k hk => ?_, hw, hh, Nat.le_trans (Nat.le_succ _) hsz, fun b hlt => ?_⟩
      · rw [hag k (fun h => hk (List.mem_cons_of_mem _ h))]
        exact insert_ne fun he => hk (by subst he; exact List.mem_cons_self)
      · exact (hbl b (by omega)).trans (by simp [Array.getElem?_push_lt hlt])
    | step hi => simp [stepInst] at hi
    | exit hi => simp [stepInst] at hi
    | ub hi => simp [stepInst] at hi
    | alloca hsi => cases hsi
    | malloc hsi => cases hsi
    | exhausted hsi => cases hsi
    | call hsi => cases hsi
    | callHalt hsi => cases hsi

/-- A run of the prologue's dead objects: it goes on, the environment the same but at their results, the world and
    the heap requests the same. -/
theorem deadObjs_run {S : HSection} {I : ExecutionEnv} {f : HFunc} {body : List HStmt} {zs : List Nat}
    {env : HEnv} {hs : Fe.Sonatina.H.State} {out : BOut} (hd : deadObjs f body = some zs)
    (hb : ExecBody S I env body hs out) :
    ∃ env' hs', out = .cont env' hs' ∧ (∀ k, k ∉ zs → env'[k]? = env[k]?) ∧ hs'.world = hs.world ∧
      hs'.heapReq = hs.heapReq ∧ hs.blocks.size ≤ hs'.blocks.size ∧
      (∀ b, b < hs.blocks.size → hs'.blocks[b]? = hs.blocks[b]?) :=
  deadObjsIn_run hd hb

/-- `Inv` under an environment that agrees with `env` on the U values bound, more U values bound (`zs`: the prologue's
    dead objects). -/
theorem Inv.bindDead {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env env' : HEnv} {a : Abs} {zs : List Nat} (h : Inv G s base P b r fr env a)
    (hag : ∀ k ∈ a.dU, env'[k]? = env[k]?) : Inv G s base P b r fr env' { a with dU := zs ++ a.dU } :=
  ⟨h.work, h.pending, h.borrows, h.sessions,
    fun v c hv => (h.vals v c hv).imp fun _ hx => ⟨hx.1, by rw [bind_evalOp_agree (h.rho v c hv) hag]; exact hx.2⟩,
    fun v c hv k hk => List.mem_append_right _ (h.rho v c hv k hk), h.roots.agree fun j hj => hag j (h.varsIn j hj),
    fun j hj => List.mem_append_right _ (h.varsIn j hj), h.body, h.flags, h.envSize, h.baseLe,
    fun k off len hw => let ⟨hk', hwr⟩ := h.written k off len hw
      ⟨List.mem_append_right _ hk', fun blk o he => hwr blk o (by rwa [← hag k hk'])⟩,
    h.spent, h.extIn, h.extSnaps,
    fun u k ht => let ⟨hu, tb, hs', he⟩ := h.tags u k ht
      ⟨List.mem_append_right _ hu, tb, hs', by rwa [hag u hu]⟩⟩

/-! ## The function -/

/-- What the checker reads off a function it accepts. -/
structure Shape where
  f : HFunc
  fid : FuncId
  body : Body
  pro : HBlock
  zs : List Nat
  chains : List ChainSh

/-- Exit-block view of a function's chains (preserving `Shape.blks` for tests). -/
def Shape.blks (sh : Shape) : List BlockSh := sh.chains.map (·.exitBlockSh)

/-- The checker's reading of the plan `r` of a U function of `U` against the program `P`, the records of its callees in
    `fns` (see the header). -/
def shapeOfB (B : Budgets) (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec)
    (zeroRet : List String := []) : Option Shape :=
  (U.func? r.symbol).bind fun f =>
  r.func?.bind fun fid =>
  (P.funcs[fid]?).bind fun func =>
  func.body?.bind fun body =>
  f.blocks.head?.bind fun pro =>
  (deadObjsIn f [] pro.body).bind fun zs =>
  (jump? pro.term).bind fun u0 =>
  (chainsOf B U.structs P f fns body r (proAbs P body r f zs (!B.isEmpty)) zeroRet).bind fun chains =>
  (chains.find? (·.n == body.entry)).bind fun b0 =>
  if entryOk P body r f.params = true ∧ pro.phis = [] ∧ r.prologue = [] ∧
      helpersOk f r.helpers = true ∧ r.edges = [] ∧
      r.sides.all (fun s => (chains.flatMap (·.usedSides)).contains s) = true ∧
      deadObjsIn f (liveUBlocks f r chains) pro.body = some zs ∧
      b0.u = u0 ∧ b0.entryBU.phis.isEmpty = true ∧ b0.blkN.params.isEmpty = true ∧
      Abs.le r (headAbsChain b0) (proAbs P body r f zs (!B.isEmpty)) = true ∧
      chains.all (chainTermOk P body U r chains) = true ∧
      chains.all (fun cs => decide (cs.exit.spent ≤ budgetOf B r.symbol)) = true ∧
      (!zeroRet.contains r.symbol || chains.all (fun cs => !isRetTerm cs.exitBU.term || cs.exit.spent == 0)) = true then
    some ⟨f, fid, body, pro, zs, chains⟩
  else none

/-- Zero-budget `shapeOf` (`B := []`). -/
def shapeOf (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Option Shape :=
  shapeOfB [] P U fns r

/-- What `shapeOfB` checks, as propositions. -/
structure ShapeFacts (B : Budgets) (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) (sh : Shape)
    (zeroRet : List String := []) : Prop where
  func : U.func? r.symbol = some sh.f
  fid : r.func? = some sh.fid
  body : ∃ func, P.funcs[sh.fid]? = some func ∧ func.body? = some sh.body
  entry : entryOk P sh.body r sh.f.params = true
  pro : sh.f.blocks.head? = some sh.pro
  proPhis : sh.pro.phis = []
  proBody : deadObjsIn sh.f [] sh.pro.body = some sh.zs
  helpers : helpersOk sh.f r.helpers = true
  b0 : ∃ b0 ∈ sh.chains, b0.n = sh.body.entry ∧ sh.pro.term = .base (.jump b0.u) ∧
    b0.entryBU.phis = [] ∧ b0.blkN.params = #[] ∧
    Abs.le r (headAbsChain b0) (proAbs P sh.body r sh.f sh.zs (!B.isEmpty)) = true
  chains : ∀ cs ∈ sh.chains, ChainFacts B U.structs P sh.f fns sh.body r cs zeroRet
  terms : ∀ cs ∈ sh.chains, chainTermOk P sh.body U r sh.chains cs = true
  spentLe : ∀ cs ∈ sh.chains, cs.exit.spent ≤ budgetOf B r.symbol
  zeroRetOk : zeroRet.contains r.symbol = true → ∀ cs ∈ sh.chains, isRetTerm cs.exitBU.term = true → cs.exit.spent = 0

theorem shapeFacts {B : Budgets} {P : Program} {U : HModule} {fns : List FnRec} {r : FnRec} {sh : Shape}
    {zeroRet : List String}
    (h : shapeOfB B P U fns r zeroRet = some sh) : ShapeFacts B P U fns r sh zeroRet := by
  simp only [shapeOfB, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, fid, hfid, func, hfunc, body, hbody, pro, hpro, zs, hzs, u0, hj, chains, hchains, b0, hb0, h⟩ := h
  split at h
  · next hc =>
    cases h
    obtain ⟨he, hpp, -, hhelp, -, -, -, hu, hb0p, hb0a, hle, ht, hsp, hzr⟩ := hc
    have hn : b0.n = body.entry := by simpa using List.find?_some hb0
    refine ⟨hf, hfid, ⟨func, hfunc, hbody⟩, he, hpro, hpp, hzs, hhelp,
      ⟨b0, List.mem_of_find?_eq_some hb0, hn, by rw [jump?_some hj, hu],
        List.isEmpty_iff.mp hb0p, Array.isEmpty_iff.mp hb0a, hle⟩,
      chainsOf_facts hchains, List.all_eq_true.mp ht,
      fun cs hcs => of_decide_eq_true (List.all_eq_true.mp hsp cs hcs), ?_⟩
    intro hz cs hcs hrt
    simp only [hz, Bool.not_true, Bool.false_or, List.all_eq_true] at hzr
    have hc := hzr cs hcs
    simp only [hrt, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
    exact hc
  · cases h

/-! ## Facts of the checker's pieces -/

theorem segsOf_spec {r : FnRec} {bu : Nat} {body : List HStmt} :
    ∀ {sts : List Statement} {pos : Nat} {segs : List (Statement × List HStmt)},
    segsOf r bu body sts pos = some segs →
    segs.map (·.1) = sts ∧ body.drop pos = segs.flatMap (·.2)
  | [], pos, segs, h => by
    simp only [segsOf] at h
    split at h
    · next hp => cases h; subst hp; simp
    · cases h
  | st :: sts, pos, segs, h => by
    simp only [segsOf] at h
    split at h
    · next b' a z hl =>
      split at h
      · next hc =>
        obtain ⟨-, -, hpz, hz⟩ := hc
        cases hs : segsOf r bu body sts z with
        | none => rw [hs] at h; cases h
        | some segs' =>
          rw [hs] at h
          cases h
          obtain ⟨h1, h3⟩ := segsOf_spec hs
          refine ⟨by simp [h1], ?_⟩
          simp only [List.flatMap_cons, ← h3]
          have hd : body.drop z = (body.drop pos).drop (z - pos) := by
            rw [List.drop_drop]
            congr 1
            omega
          rw [hd, List.take_append_drop]
      · cases h
    · cases h

theorem segsOf_pos_le {r : FnRec} {bu : Nat} {body : List HStmt} :
    ∀ {sts : List Statement} {pos : Nat} {segs : List (Statement × List HStmt)},
    segsOf r bu body sts pos = some segs → pos ≤ body.length
  | [], pos, _, h => by
    simp only [segsOf] at h
    split at h
    · next hp => omega
    · cases h
  | _ :: _, pos, _, h => by
    simp only [segsOf] at h
    split at h
    · split at h
      · next hc => omega
      · cases h
    · cases h

theorem segsOf_spec_tag {r : FnRec} {bu : Nat} {body : List HStmt} {iTag : HStmt}
    {sts : List Statement} {pos : Nat} {segs : List (Statement × List HStmt)}
    (hlast : body[body.length - 1]? = some iTag) (hlen : 0 < body.length)
    (h : segsOf r bu (body.take (body.length - 1)) sts pos = some segs) :
    segs.map (·.1) = sts ∧ body.drop pos = segs.flatMap (·.2) ++ [iTag] := by
  obtain ⟨hm, hd⟩ := segsOf_spec h
  have hpos : pos ≤ body.length - 1 := by
    have := segsOf_pos_le h
    simpa [List.length_take, Nat.min_eq_left (Nat.sub_le _ _)] using this
  refine ⟨hm, ?_⟩
  have hsplit : body = body.take (body.length - 1) ++ [iTag] := by
    have hlt : body.length - 1 < body.length := by omega
    have hdrop : body.drop (body.length - 1) = [iTag] := by
      rw [List.drop_eq_getElem_cons hlt]
      have hge : body[body.length - 1] = iTag := by
        rw [List.getElem?_eq_getElem hlt] at hlast; exact Option.some.inj hlast
      rw [hge, List.drop_of_length_le (by omega)]
    conv_lhs => rw [← List.take_append_drop (body.length - 1) body, hdrop]
  conv_lhs => rw [hsplit]
  rw [List.drop_append_of_le_length (by simp [List.length_take]; omega), hd]

theorem segsOk_append {B : Budgets} {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {fns : List FnRec}
    {b : Body} {r : FnRec} {zeroRet : List String} :
    ∀ {pre : List (Statement × List HStmt)} {x : Statement × List HStmt} {post : List (Statement × List HStmt)}
      {a a' : Abs},
    segsOkB B structs P fns b r a (pre ++ x :: post) zeroRet = some a' →
    ∃ a₁ a₂, segsOkB B structs P fns b r a pre zeroRet = some a₁ ∧
      stmtOkB B P fns b r a₁ x.1 x.2 structs zeroRet = some a₂ ∧
      segsOkB B structs P fns b r a₂ post zeroRet = some a'
  | [], ⟨st, seg⟩, post, a, a', h => by
    simp only [List.nil_append, segsOkB] at h
    split at h
    · next a₂ hp => exact ⟨a, a₂, rfl, hp, h⟩
    · cases h
  | ⟨st, seg⟩ :: pre, x, post, a, a', h => by
    simp only [List.cons_append, segsOkB] at h
    split at h
    · next a₀ hp =>
      obtain ⟨a₁, a₂, h1, h2, h3⟩ := segsOk_append h
      exact ⟨a₁, a₂, by simp only [segsOkB, hp]; exact h1, h2, h3⟩
    · cases h

/-- The first U instruction of the ranges, its statement's remaining instructions, and the 0-inst statements before it. -/
theorem segs_split : ∀ {segs : List (Statement × List HStmt)} {i : HStmt} {rest : List HStmt},
    i :: rest = segs.flatMap (·.2) →
    ∃ pre st tail post,
      segs = pre ++ (st, i :: tail) :: post ∧ (∀ x ∈ pre, x.2 = []) ∧ rest = tail ++ post.flatMap (·.2)
  | [], _, _, h => by simp at h
  | ⟨st, seg⟩ :: segs, i, rest, h => by
    cases seg with
    | nil =>
      simp only [List.flatMap_cons, List.nil_append] at h
      obtain ⟨pre, st', tail, post, rfl, hpre, hr⟩ := segs_split h
      refine ⟨(st, []) :: pre, st', tail, post, rfl, fun x hx => ?_, hr⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hpre x hx
    | cons j seg' =>
      simp only [List.flatMap_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], st, seg', segs, rfl, by simp, rfl⟩

theorem segs_nil : ∀ {segs : List (Statement × List HStmt)}, [] = segs.flatMap (·.2) → ∀ x ∈ segs, x.2 = []
  | [], _ => by simp
  | ⟨st, seg⟩ :: segs, h => by
    simp only [List.flatMap_cons] at h
    have h' := List.append_eq_nil_iff.mp h.symm
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h'.1
    · exact segs_nil h'.2.symm x hx

end Fe.Link2
