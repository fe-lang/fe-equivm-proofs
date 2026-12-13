import Fe.Sonatina.Link2.Call
import Fe.Sonatina.Link2.Ops
import Fe.Sonatina.Link2.Entry
import Fe.Sonatina.Link2.Blocks
import Fe.Sonatina.Link2.Obj

/-!
# `funcSim`: one U function simulates one normalized body (`s4/link2/POC-PLAN.md` §3.1, tips T2c, T4c7)

The per-function checker `checkFn P U fns r` (a `Bool`; `shapeOf` computes what it accepts), the records `fns` those
of the functions `r`'s calls name, and `checkFns P U fs`, every record of `fs` accepted with `fs`.  Its soundness
`checkFn_sound`, through `funcSim`, proved by mutual induction on H's derivations (`ExecFunc.rec`): a callee's run is a
part of its caller's, so the induction gives the callee's simulation at each call (C1), whatever calls whom among the
records, recursion included; a run that does not end has no derivation and nothing to simulate.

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

`funcSim`: every H run of the function, on U values `ArgsRel` relates to a spec call's arguments, from a state `StRel`
relates to the spec's, is matched by the spec: a return by the call's return (`ReturnsTo`) of a related value with
`StRel` kept, in a ghost world as large and cells that keep the caller's (`CellsKeep`), a halt by an exit of the call
(`ExitsWith`) it matches (`OutMatches`: never `ub`, never `exhausted`).  The caller's frames `rest` are any: the call's
steps run above them; a halt asks them to be quiet (`Quiet`), as `ReturnWord`'s unwind through them needs.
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

/-- The statements of an N block from position `pos` of the U block `bu`'s instructions `body` on, each with the U
    instructions its one range carries (at most one), the ranges in order and to the end of `body`. -/
def segsOf (r : FnRec) (bu : Nat) (body : List HStmt) : List Statement → Nat → Option (List (Statement × List HStmt))
  | [], pos => if pos = body.length then some [] else none
  | st :: sts, pos =>
    match r.stmts.lookup st.id with
    | some [⟨b', a, z⟩] =>
      if b' = bu ∧ a = pos ∧ pos ≤ z ∧ z ≤ pos + 2 then
        (segsOf r bu body sts z).map ((st, (body.drop pos).take (z - pos)) :: ·)
      else none
    | _ => none

/-- The checker's statement kinds: the statement `st` against the U instructions `seg` that carry it, from the checker's
    state `a` before it: the state after it, if a template accepts the pair (A1–A5 and folds, then the templates of one
    pure instruction, then C1's calls, whose callees' records `fns` holds, then the slot templates). -/
def stmtOk (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs) (st : Statement) (seg : List HStmt)
    (structs : List (String × List Fe.Sonatina.Ty) := []) : Option Abs :=
  match tmplOk P b r a st seg with
  | some a' => some a'
  | none =>
    match opOk P b r a st seg with
    | some a' => some a'
    | none =>
      match callOk P fns b r a st seg with
      | some a' => some a'
      | none =>
        match slotOk P b r a st seg with
        | some a' => some a'
        | none => objOk structs P b r a st seg

/-- The statements with their ranges, each a template's, from the checker's state `a`: the state after them. -/
def segsOk (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) :
    Abs → List (Statement × List HStmt) → Option Abs
  | a, [] => some a
  | a, (st, seg) :: rest =>
    match stmtOk P fns b r a st seg structs with
    | some a' => segsOk structs P fns b r a' rest
    | none => none

/-! ## Blocks -/

/-- The checker's reading of the N block `n` from the state `base`: the one U block that carries it (`r.blocks`),
    its phis and parameters matching `r.phis` and `base` (`blockPhisOk`), no instruction of its terminator in the plan
    (`r.terms`), its statements with their ranges (`segsOf`, `carried`), each a template's from `base` on (`segsOk`),
    the state after them. -/
def mkBlock (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec) (body : Body)
    (r : FnRec) (n : BlockId) (base : Abs) : Option BlockSh :=
  match r.blocks.lookup n with
  | some [u] =>
    (f.block? u).bind fun bU =>
    (body.blocks[n]?).bind fun blkN =>
    if blockPhisOk body r n u blkN bU base = true ∧ (r.terms.lookup n).all List.isEmpty = true then
      (segsOf r u bU.body (carried blkN bU.term) 0).bind fun segs =>
      (segsOk structs P fns body r base segs).map fun exit => ⟨n, u, blkN, bU, base, segs, exit⟩
    else none
  | _ => none

/-- What `mkBlock` checks of a block, as propositions. -/
structure BlockFacts (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (body : Body) (r : FnRec) (bs : BlockSh) : Prop where
  bU : f.block? bs.u = some bs.bU
  blkN : body.blocks[bs.n]? = some bs.blkN
  phisOk : blockPhisOk body r bs.n bs.u bs.blkN bs.bU bs.base = true
  segs : segsOf r bs.u bs.bU.body (carried bs.blkN bs.bU.term) 0 = some bs.segs
  segsOk : segsOk structs P fns body r bs.base bs.segs = some bs.exit

theorem mkBlock_facts {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc} {fns : List FnRec}
    {body : Body} {r : FnRec} {n : BlockId} {base : Abs} {bs : BlockSh}
    (h : mkBlock structs P f fns body r n base = some bs) : BlockFacts structs P f fns body r bs := by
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
      if b' = bu ∧ a = pos ∧ a ≤ z ∧ z ≤ a + 2 ∧ z < body.length then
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
    sts = pre.map (·.1) ++ sp :: rem ∧ (∀ x ∈ pre, x.2.length ≤ 2) ∧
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
        obtain ⟨-, rfl, haz, hle, hlt⟩ := hc
        cases hp : takeStagePrefix r bu body rest z with
        | none => rw [hp] at h; cases h
        | some res =>
          rw [hp] at h
          rcases res with ⟨pre', sp', rem'⟩
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨h1, h2, hdisj⟩ := takeStagePrefix_spec hp
          refine ⟨by simp [h1], ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · simp only [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
            · exact h2 x hx
          · have hd : body.drop z = (body.drop a).drop (z - a) := by rw [List.drop_drop]; congr 1; omega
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
            refine ⟨rfl, (fun _ hx => by cases hx), .inl ⟨body[a], ?_, ?_, fun _ _ _ h' => ?_⟩⟩
            · simp [show body.length - 1 = a by omega, List.getElem?_eq_getElem hlt]
            · simp only [List.flatMap_nil, List.nil_append]
              rw [List.drop_eq_getElem_cons hlt, List.drop_of_length_le (by omega)]
            · rw [hl] at h'; cases h'; omega
          · have hlt0 : a < body.length := by omega
            have hlt1 : a + 1 < body.length := by omega
            refine ⟨rfl, (fun _ hx => by cases hx), .inr ⟨body[a], body[a + 1], by omega, ?_, ?_, ?_,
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
        refine ⟨rfl, (fun _ hx => by cases hx), .inl ⟨body[a], ?_, ?_, fun _ _ _ h' => by rw [hl] at h'; cases h'⟩⟩
        · simp [show body.length - 1 = a by omega, List.getElem?_eq_getElem hlt]
        · simp only [List.flatMap_nil, List.nil_append]
          rw [List.drop_eq_getElem_cons hlt, List.drop_of_length_le (by omega)]
      · cases h
    · cases h

/-- Read one intermediate split stage from `(u, bU, pos, a, sts)` transitioning to `uNext`. -/
def readStage (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec) (b : Body)
    (r : FnRec) (u : Nat) (bU : HBlock) (pos : Nat) (a : Abs) (sts : List Statement) (uNext : Nat) :
    Option (SplitStage × List Statement) :=
  (takeStagePrefix r u bU.body sts pos).bind fun (preSegs, sp, remSts) =>
  (segsOk structs P fns b r a preSegs).bind fun preExit =>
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

/-- Read the stages and final tail of a U-block chain from `(u, bU, pos, a, sts)` across `rest`. -/
def readStages (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec) (b : Body)
    (r : FnRec) (u : Nat) (bU : HBlock) (pos : Nat) (a : Abs) (sts : List Statement) :
    List Nat → Option (List SplitStage × Nat × HBlock × Nat × Abs × List (Statement × List HStmt) × Abs)
  | [] =>
    (segsOf r u bU.body sts pos).bind fun tailSegs =>
    (segsOk structs P fns b r a tailSegs).map fun exit =>
      ([], u, bU, pos, a, tailSegs, exit)
  | uNext :: rest =>
    (readStage structs P f fns b r u bU pos a sts uNext).bind fun (stg, remSts) =>
    (f.block? uNext).bind fun bUNext =>
    (readStages structs P f fns b r uNext bUNext stg.nextPos stg.postExit remSts rest).map
      fun (stages, exitU, exitBU, tailOffset, tailBase, tailSegs, exit) =>
        (stg :: stages, exitU, exitBU, tailOffset, tailBase, tailSegs, exit)

/-- Read an N block `n` from state `base` as a chain of U blocks (`r.blocks.lookup n`). -/
def mkChain (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec) (body : Body)
    (r : FnRec) (n : BlockId) (base : Abs) : Option ChainSh :=
  match r.blocks.lookup n with
  | some (u0 :: rest) =>
    match (u0 :: rest).getLast? with
    | some exitU =>
      (f.block? u0).bind fun entryBU =>
      (f.block? exitU).bind fun exitBU =>
      (body.blocks[n]?).bind fun blkN =>
      if blockPhisOk body r n u0 blkN entryBU base = true ∧ (r.terms.lookup n).all List.isEmpty = true then
        (readStages structs P f fns body r u0 entryBU 0 base (carried blkN exitBU.term) rest).bind
          fun (stages, exitU', exitBU', tailOffset, tailBase, tailSegs, exit) =>
          if exitU' == exitU then
            some ⟨n, u0, exitU, blkN, entryBU, exitBU', base, stages, tailOffset, tailBase, tailSegs, exit⟩
          else none
      else none
    | none => none
  | _ => none

/-- Inductive linkage invariant across the stages of a chain down to `(exitU, exitBU, tailOffset, tailBase, tailSegs, exit)`. -/
def ChainLinked (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (body : Body) (r : FnRec) (exitU : Nat) (exitBU : HBlock) (tailOffset : Nat) (tailBase : Abs)
    (tailSegs : List (Statement × List HStmt)) (exit : Abs) :
    List SplitStage → Nat → HBlock → Nat → Abs → List Statement → Prop
  | [], u, bU, pos, a, sts =>
    u = exitU ∧ bU = exitBU ∧ pos = tailOffset ∧ a = tailBase ∧ f.block? exitU = some exitBU ∧
      segsOf r exitU exitBU.body sts tailOffset = some tailSegs ∧
      segsOk structs P fns body r tailBase tailSegs = some exit
  | stg :: suf, u, bU, pos, a, sts =>
    stg.u = u ∧ stg.bU = bU ∧ stg.startPos = pos ∧ stg.base = a ∧ f.block? stg.u = some stg.bU ∧
      (∀ x ∈ stg.preSegs, x.2.length ≤ 2) ∧
      segsOk structs P fns body r stg.base stg.preSegs = some stg.preExit ∧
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
        ChainLinked structs P f fns body r exitU exitBU tailOffset tailBase tailSegs exit suf stg.nextU bUNext
          stg.nextPos stg.postExit remSts

/-- What `mkChain` checks of an N block's U-block chain, as propositions. -/
structure ChainFacts (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (body : Body) (r : FnRec) (cs : ChainSh) : Prop where
  entryBU : f.block? cs.u = some cs.entryBU
  exitBU : f.block? cs.exitU = some cs.exitBU
  blkN : body.blocks[cs.n]? = some cs.blkN
  phisOk : blockPhisOk body r cs.n cs.u cs.blkN cs.entryBU cs.base = true
  linked : ChainLinked structs P f fns body r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit
    cs.stages cs.u cs.entryBU 0 cs.base (carried cs.blkN cs.exitBU.term)

theorem readStage_facts {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc} {fns : List FnRec}
    {b : Body} {r : FnRec} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement} {uNext : Nat}
    {stg : SplitStage} {remSts : List Statement} (hbU : f.block? u = some bU)
    (h : readStage structs P f fns b r u bU pos a sts uNext = some (stg, remSts)) :
    stg.u = u ∧ stg.bU = bU ∧ stg.startPos = pos ∧ stg.base = a ∧ stg.nextU = uNext ∧ f.block? stg.u = some stg.bU ∧
      (∀ x ∈ stg.preSegs, x.2.length ≤ 2) ∧
      segsOk structs P fns b r stg.base stg.preSegs = some stg.preExit ∧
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
  obtain ⟨hsts, hlen, hdisj⟩ := takeStagePrefix_spec htake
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
              refine ⟨rfl, rfl, rfl, rfl, rfl, hbU, hlen, hpreOk, by simpa [hti] using hdrop, ?_,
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
            refine ⟨rfl, rfl, rfl, rfl, rfl, hbU, hlen, hpreOk, by simpa [hti] using hdrop, ?_,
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
                refine ⟨rfl, rfl, rfl, rfl, rfl, hbU, hlen, hpreOk, by simpa [hti] using hdrop, ?_,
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
          refine ⟨rfl, rfl, rfl, rfl, rfl, hbU, hlen, hpreOk, by simpa [hti] using hdrop, ?_,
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
            refine ⟨rfl, rfl, rfl, rfl, rfl, hbU, hlen, hpreOk, by simpa [hti] using hdrop, ?_,
              bUNext, hsts, hbUNext, hphis', ?_, ?_⟩
            · dsimp only [SplitStageOk, SplitStage.tailInst]; rw [← hi1_eq]; exact hsp
            · simp [SplitStage.nextHeadInst?]
            · simpa using hbMid
          · cases h
      · rw [hl'] at hlsp; cases hlsp
    · cases h
  · cases h

theorem readStages_facts {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc} {fns : List FnRec}
    {b : Body} {r : FnRec} :
    ∀ {rest : List Nat} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement}
      {stages : List SplitStage} {exitU : Nat} {exitBU : HBlock} {tailOffset : Nat} {tailBase : Abs}
      {tailSegs : List (Statement × List HStmt)} {exit : Abs},
    f.block? u = some bU →
    readStages structs P f fns b r u bU pos a sts rest =
      some (stages, exitU, exitBU, tailOffset, tailBase, tailSegs, exit) →
    f.block? exitU = some exitBU ∧
      ChainLinked structs P f fns b r exitU exitBU tailOffset tailBase tailSegs exit stages u bU pos a sts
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
    obtain ⟨hu, hbU', hpos, ha, hnu, hfb, hlen, hpreOk, hdrop, hspOk, bUN', hsts, hbUN', hphis', hnh, hmid⟩ :=
      readStage_facts hbU hst
    rw [hnu, hbUNext] at hbUN'
    cases hbUN'
    obtain ⟨heBU, hlink⟩ := readStages_facts hbUNext hrest
    refine ⟨heBU, hu, hbU', hpos, ha, hfb, hlen, hpreOk, hdrop, hspOk, remSts, bUNext,
      hsts, ?_, hphis', hnh, hmid, ?_⟩
    · dsimp only; rw [hnu]; exact hbUNext
    · dsimp only; rw [hnu]; exact hlink

theorem mkChain_facts {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc} {fns : List FnRec}
    {body : Body} {r : FnRec} {n : BlockId} {base : Abs} {cs : ChainSh}
    (h : mkChain structs P f fns body r n base = some cs) : ChainFacts structs P f fns body r cs := by
  unfold mkChain at h
  split at h
  · next u0 rest hl =>
    split at h
    · next exitU hlast =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨entryBU, hentryBU, exitBU, hexitBU, blkN, hblkN, h⟩ := h
      split at h
      · next hc =>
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
          exact ⟨hentryBU, heBU, hblkN, hc.1, hlink⟩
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
  { dN := a.dN.filter fun p => a.cls p.1 == some p.2 && a'.cls p.1 == some p.2
    dU := a.dU.filter a'.dU.contains
    slots := SlotAbs.meet a.slots a'.slots
    written := a.written.filter a'.written.contains
    spent := max a.spent a'.spent }

/-- Compatibility `baseOf` for single-block shapes (`scripts/Link2Census.lean`). -/
def baseOf (blks : List BlockSh) (n : BlockId) (init : Option Abs) : Abs :=
  ((blks.filter fun bs => (termSuccs bs.blkN.terminator bs.bU.term).contains n).foldl
    (fun acc bs => some ((acc.map (·.meet bs.exit)).getD bs.exit)) init).getD default

/-- The base of the N block `n`: the meet of `init` and the exits of the chains of `blks` that lead to it. -/
def chainBaseOf (blks : List ChainSh) (n : BlockId) (init : Option Abs) : Abs :=
  ((blks.filter fun cs => (termSuccs cs.blkN.terminator cs.exitBU.term).contains n).foldl
    (fun acc cs => some ((acc.map (·.meet cs.exit)).getD cs.exit)) init).getD default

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
        { dN := dN1, dU := dU1, slots := ⟨slots1⟩, written := pre.written.filter fun w => !dsts.contains w.1, spent := pre.spent }
    | none => pre
  | _, _ => pre

private def refineStep (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (body : Body) (r : FnRec) (a0 : Abs) (blks : List ChainSh) : Option (List ChainSh × Bool) :=
  (blks.map (·.n)).foldlM (fun (cur, changed) n =>
    let init := if n = body.entry then some a0 else none
    let base' := phiBaseOf P f body r cur n init
    match cur.find? (·.n == n) with
    | some cs =>
      if base' == cs.base then some (cur, changed)
      else (mkChain structs P f fns body r n base').map fun cs' =>
        (cur.map (fun x => if x.n == n then cs' else x), true)
    | none => none) (blks, false)

private def refineChains (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec)
    (body : Body) (r : FnRec) (a0 : Abs) : Nat → List ChainSh → Option (List ChainSh)
  | 0, blks => some blks
  | fuel + 1, blks => do
    let (blks', changed) ← refineStep structs P f fns body r a0 blks
    if changed then refineChains structs P f fns body r a0 fuel blks' else some blks'

/-- The chains the checker reads from the entry, each from its base, `a0` the entry's state: the finder's, which
    nothing trusts (`chainTermOk` checks every edge). -/
def chainsOf (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec) (body : Body)
    (r : FnRec) (a0 : Abs) : Option (List ChainSh) := do
  let ns := (order (nextOf f body r) (body.blocks.size + 1) body.entry ([], [])).2
  let blks ← ns.foldlM
    (fun blks n => (mkChain structs P f fns body r n
      (phiBaseOf P f body r blks n (if n = body.entry then some a0 else none))).map (blks ++ [·])) []
  refineChains structs P f fns body r a0 (blks.length + 2) blks

private theorem refineStep_facts {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {a0 : Abs} :
    ∀ {blks cur' : List ChainSh} {changed : Bool},
    (∀ cs ∈ blks, ChainFacts structs P f fns body r cs) →
    refineStep structs P f fns body r a0 blks = some (cur', changed) →
    ∀ cs ∈ cur', ChainFacts structs P f fns body r cs := by
  intro blks cur' changed hblks h
  unfold refineStep at h
  suffices H : ∀ (ns : List BlockId) (cur : List ChainSh) (ch : Bool),
      (∀ cs ∈ cur, ChainFacts structs P f fns body r cs) →
      ns.foldlM (fun (cur, changed) n =>
        let init := if n = body.entry then some a0 else none
        let base' := phiBaseOf P f body r cur n init
        match cur.find? (·.n == n) with
        | some cs =>
          if base' == cs.base then some (cur, changed)
          else (mkChain structs P f fns body r n base').map fun cs' =>
            (cur.map (fun x => if x.n == n then cs' else x), true)
        | none => none) (cur, ch) = some (cur', changed) →
      ∀ cs ∈ cur', ChainFacts structs P f fns body r cs from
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

private theorem refineChains_facts {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {a0 : Abs} :
    ∀ (fuel : Nat) {blks blks' : List ChainSh},
    (∀ cs ∈ blks, ChainFacts structs P f fns body r cs) →
    refineChains structs P f fns body r a0 fuel blks = some blks' →
    ∀ cs ∈ blks', ChainFacts structs P f fns body r cs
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

theorem chainsOf_facts {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc} {fns : List FnRec}
    {body : Body} {r : FnRec} {a0 : Abs} {blks : List ChainSh}
    (h : chainsOf structs P f fns body r a0 = some blks) : ∀ cs ∈ blks, ChainFacts structs P f fns body r cs := by
  unfold chainsOf at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨blks0, hinit, href⟩ := h
  refine refineChains_facts (blks0.length + 2) ?_ href
  generalize (order (nextOf f body r) (body.blocks.size + 1) body.entry ([], [])).2 = ns at hinit
  suffices H : ∀ (ns : List BlockId) (acc : List ChainSh), (∀ cs ∈ acc, ChainFacts structs P f fns body r cs) →
      ns.foldlM (fun blks n => (mkChain structs P f fns body r n (phiBaseOf P f body r blks n
        (if n = body.entry then some a0 else none))).map (blks ++ [·])) acc = some blks0 →
      ∀ cs ∈ blks0, ChainFacts structs P f fns body r cs from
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
def proAbs (P : Program) (b : Body) (r : FnRec) (f : HFunc) (zs : List Nat) : Abs :=
  { entryAbs P b r f.params with dU := zs ++ (entryAbs P b r f.params).dU }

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
    h.spent⟩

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
def shapeOf (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Option Shape :=
  (U.func? r.symbol).bind fun f =>
  r.func?.bind fun fid =>
  (P.funcs[fid]?).bind fun func =>
  func.body?.bind fun body =>
  f.blocks.head?.bind fun pro =>
  (deadObjsIn f [] pro.body).bind fun zs =>
  (jump? pro.term).bind fun u0 =>
  (chainsOf U.structs P f fns body r (proAbs P body r f zs)).bind fun chains =>
  (chains.find? (·.n == body.entry)).bind fun b0 =>
  if entryOk P body r f.params = true ∧ pro.phis = [] ∧ r.prologue = [] ∧
      helpersOk f r.helpers = true ∧ r.edges = [] ∧
      r.sides.all (fun s => (chains.flatMap (·.usedSides)).contains s) = true ∧
      deadObjsIn f (liveUBlocks f r chains) pro.body = some zs ∧
      b0.u = u0 ∧ b0.entryBU.phis.isEmpty = true ∧ b0.blkN.params.isEmpty = true ∧
      Abs.le r (headAbsChain b0) (proAbs P body r f zs) = true ∧
      chains.all (chainTermOk P U r chains) = true ∧
      chains.all (·.exit.spent == 0) = true then
    some ⟨f, fid, body, pro, zs, chains⟩
  else none

/-- The per-function checker: the plan `r` of a U function of `U` against the program `P`, the records of its callees
    in `fns`. -/
def checkFn (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Bool := (shapeOf P U fns r).isSome

/-- The checker over a set of records: each accepted, its callees' records in the set. -/
def checkFns (P : Program) (U : HModule) (fs : List FnRec) : Bool := fs.all (checkFn P U fs)

/-- The U functions the function `g` of `U` calls. -/
def callsOf (U : HModule) (g : String) : List String :=
  match U.func? g with
  | some f => f.blocks.flatMap fun blk => blk.body.filterMap fun st => match st.inst with
    | .base (.call h _) => some h
    | _ => none
  | none => []

/-- The records of `fns` reachable from the U functions `todo` through U's calls, after those of `acc`, layer by layer,
    in at most the given number of layers. -/
def recsReach (U : HModule) (fns : List FnRec) : Nat → List String → List FnRec → List FnRec
  | 0, _, acc => acc
  | n + 1, todo, acc =>
    let new := (todo.filterMap (recOf fns)).filter fun r => !acc.any (·.symbol == r.symbol)
    if new.isEmpty then acc else recsReach U fns n (new.flatMap fun r => callsOf U r.symbol) (acc ++ new)

/-- The records the checker reads with `r`: `r`, then the records of `fns` its calls reach. -/
def closure (U : HModule) (fns : List FnRec) (r : FnRec) : List FnRec :=
  recsReach U fns (fns.length + 1) (callsOf U r.symbol) [r]

theorem mem_recsReach {U : HModule} {fns : List FnRec} {r : FnRec} :
    ∀ {n : Nat} {todo : List String} {acc : List FnRec}, r ∈ acc → r ∈ recsReach U fns n todo acc
  | 0, _, _, h => h
  | n + 1, todo, acc, h => by
    simp only [recsReach]
    split
    · exact h
    · exact mem_recsReach (List.mem_append_left _ h)

theorem mem_closure (U : HModule) (fns : List FnRec) (r : FnRec) : r ∈ closure U fns r :=
  mem_recsReach List.mem_cons_self

/-- What `shapeOf` checks, as propositions. -/
structure ShapeFacts (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) (sh : Shape) : Prop where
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
    Abs.le r (headAbsChain b0) (proAbs P sh.body r sh.f sh.zs) = true
  chains : ∀ cs ∈ sh.chains, ChainFacts U.structs P sh.f fns sh.body r cs
  terms : ∀ cs ∈ sh.chains, chainTermOk P U r sh.chains cs = true
  spentZero : ∀ cs ∈ sh.chains, cs.exit.spent = 0

theorem shapeFacts {P : Program} {U : HModule} {fns : List FnRec} {r : FnRec} {sh : Shape}
    (h : shapeOf P U fns r = some sh) : ShapeFacts P U fns r sh := by
  simp only [shapeOf, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, fid, hfid, func, hfunc, body, hbody, pro, hpro, zs, hzs, u0, hj, chains, hchains, b0, hb0, h⟩ := h
  split at h
  · next hc =>
    cases h
    obtain ⟨he, hpp, -, hhelp, -, -, -, hu, hb0p, hb0a, hle, ht, hsp⟩ := hc
    have hn : b0.n = body.entry := by simpa using List.find?_some hb0
    exact ⟨hf, hfid, ⟨func, hfunc, hbody⟩, he, hpro, hpp, hzs, hhelp,
      ⟨b0, List.mem_of_find?_eq_some hb0, hn, by rw [jump?_some hj, hu],
        List.isEmpty_iff.mp hb0p, Array.isEmpty_iff.mp hb0a, hle⟩,
      chainsOf_facts hchains, List.all_eq_true.mp ht,
      fun cs hcs => beq_iff_eq.mp (List.all_eq_true.mp hsp cs hcs)⟩
  · cases h

/-! ## Facts of the checker's pieces -/

theorem segsOf_spec {r : FnRec} {bu : Nat} {body : List HStmt} :
    ∀ {sts : List Statement} {pos : Nat} {segs : List (Statement × List HStmt)},
    segsOf r bu body sts pos = some segs →
    segs.map (·.1) = sts ∧ (∀ x ∈ segs, x.2.length ≤ 2) ∧ body.drop pos = segs.flatMap (·.2)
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
          obtain ⟨h1, h2, h3⟩ := segsOf_spec hs
          refine ⟨by simp [h1], ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · simp only [List.length_take]; exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
            · exact h2 x hx
          · simp only [List.flatMap_cons, ← h3]
            have hd : body.drop z = (body.drop pos).drop (z - pos) := by
              rw [List.drop_drop]
              congr 1
              omega
            rw [hd, List.take_append_drop]
      · cases h
    · cases h

theorem segsOk_append {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {fns : List FnRec} {b : Body}
    {r : FnRec} :
    ∀ {pre : List (Statement × List HStmt)} {x : Statement × List HStmt} {post : List (Statement × List HStmt)}
      {a a' : Abs},
    segsOk structs P fns b r a (pre ++ x :: post) = some a' →
    ∃ a₁ a₂, segsOk structs P fns b r a pre = some a₁ ∧ stmtOk P fns b r a₁ x.1 x.2 structs = some a₂ ∧
      segsOk structs P fns b r a₂ post = some a'
  | [], ⟨st, seg⟩, post, a, a', h => by
    simp only [List.nil_append, segsOk] at h
    split at h
    · next a₂ hp => exact ⟨a, a₂, rfl, hp, h⟩
    · cases h
  | ⟨st, seg⟩ :: pre, x, post, a, a', h => by
    simp only [List.cons_append, segsOk] at h
    split at h
    · next a₀ hp =>
      obtain ⟨a₁, a₂, h1, h2, h3⟩ := segsOk_append h
      exact ⟨a₁, a₂, by simp only [segsOk, hp]; exact h1, h2, h3⟩
    · cases h

/-- The first U instruction of the ranges, and the statements with no instruction before it. -/
theorem segs_split : ∀ {segs : List (Statement × List HStmt)} {i : HStmt} {rest : List HStmt},
    i :: rest = segs.flatMap (·.2) → (∀ x ∈ segs, x.2.length ≤ 2) →
    ∃ pre st post,
      (segs = pre ++ (st, [i]) :: post ∧ (∀ x ∈ pre, x.2 = []) ∧ rest = post.flatMap (·.2)) ∨
      (∃ i2, segs = pre ++ (st, [i, i2]) :: post ∧ (∀ x ∈ pre, x.2 = []) ∧ rest = i2 :: post.flatMap (·.2))
  | [], _, _, h, _ => by simp at h
  | ⟨st, seg⟩ :: segs, i, rest, h, hl => by
    cases seg with
    | nil =>
      simp only [List.flatMap_cons, List.nil_append] at h
      obtain ⟨pre, st', post, hcase⟩ := segs_split h (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      rcases hcase with ⟨rfl, hpre, hr⟩ | ⟨i2, rfl, hpre, hr⟩
      · refine ⟨(st, []) :: pre, st', post, .inl ⟨rfl, fun x hx => ?_, hr⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact hpre x hx
      · refine ⟨(st, []) :: pre, st', post, .inr ⟨i2, rfl, fun x hx => ?_, hr⟩⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rfl
        · exact hpre x hx
    | cons j seg' =>
      have hlen := hl _ List.mem_cons_self
      cases seg' with
      | nil =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], st, segs, .inl ⟨rfl, by simp, rfl⟩⟩
      | cons k seg'' =>
        cases seg'' with
        | nil =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], st, segs, .inr ⟨k, rfl, by simp, rfl⟩⟩
        | cons => simp at hlen

theorem segs_nil : ∀ {segs : List (Statement × List HStmt)}, [] = segs.flatMap (·.2) → ∀ x ∈ segs, x.2 = []
  | [], _ => by simp
  | ⟨st, seg⟩ :: segs, h => by
    simp only [List.flatMap_cons] at h
    have h' := List.append_eq_nil_iff.mp h.symm
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h'.1
    · exact segs_nil h'.2.symm x hx

/-! ## The statement kinds' soundness -/

section Stmt

variable {P : Program} {fns : List FnRec} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame}
  {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}

/-- A statement no U instruction carries: `Sim`. -/
theorem stmt0_sound {structs : List (String × List Fe.Sonatina.Ty)} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    (hok : stmtOk P fns b r a st [] structs = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st) (hrel : StRel G s w hs) :
    Sim P host I base b r rest G s w fr a' 1 (.cont env hs) := by
  unfold stmtOk at hok
  split at hok
  · next a₁ ht => cases hok; exact tmpl0_sound ht hinv hat hrel
  · rw [opOk_nil, callOk_nil] at hok
    dsimp only at hok
    split at hok
    · next a₁ hs0 => cases hok; exact slot0_sound hs0 hinv hat hrel
    · exact obj0_sound hok hinv hat hrel

/-- A statement one U instruction carries, other than a call: `Sim` of the instruction's run. -/
theorem stmt1_sound {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection}
    {i : HStmt} {o : BOut} (hok : stmtOk P fns b r a st [i] S.module.structs = some a')
    (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 o := by
  unfold stmtOk at hok
  split at hok
  · next a₁ ht => cases hok; exact tmpl1_sound ht hinv hat hrel hrun
  · split at hok
    · next a₁ ho => cases hok; exact op1_sound ho hinv hat hrel hrun
    · split at hok
      · next a₁ hc =>
        obtain ⟨i', g, ops, -, -, -, -, -, -, hseg, hinst, -⟩ := callOk_cases hc
        cases hseg
        exact absurd hinst (hrun.noCall g ops)
      · split at hok
        · next a₁ hs1 => cases hok; exact slot1_sound hs1 hinv hat hrel hrun
        · exact obj1_sound hok hinv hat hrel hrun

/-- A statement one U instruction carries, a call: C1's. -/
theorem stmt1_call {structs : List (String × List Fe.Sonatina.Ty)} {i : HStmt} {g : String}
    {ops : List Fe.Sonatina.Operand} (hok : stmtOk P fns b r a st [i] structs = some a')
    (hsi : i.inst = .base (.call g ops)) : callOk P fns b r a st [i] = some a' := by
  unfold stmtOk at hok
  split at hok
  · next a₁ ht => exact absurd hsi (tmpl1_noCall ht g ops)
  · split at hok
    · next a₁ ho => exact absurd hsi (op1_noCall ho g ops)
    · split at hok
      · next a₁ hc => cases hok; exact hc
      · split at hok
        · next a₁ hs1 => exact absurd hsi (slot1_noCall hs1 g ops)
        · exact absurd hsi (obj1_noCall hok g ops)

/-- A statement two U instructions carry: `opOk`'s, `slotOk`'s, or `objOk`'s. -/
theorem stmt2_cases {structs : List (String × List Fe.Sonatina.Ty)} {i1 i2 : HStmt}
    (hok : stmtOk P fns b r a st [i1, i2] structs = some a') :
    opOk P b r a st [i1, i2] = some a' ∨
      (opOk P b r a st [i1, i2] = none ∧ slotOk P b r a st [i1, i2] = some a') ∨
      (opOk P b r a st [i1, i2] = none ∧ slotOk P b r a st [i1, i2] = none ∧
        objOk structs P b r a st [i1, i2] = some a') := by
  have htmpl : tmplOk P b r a st [i1, i2] = none := by
    unfold tmplOk
    split <;> try rfl
    · simp [loadOk]
    · simp [storeOk]
    · simp [envOk]
  have hcall : callOk P fns b r a st [i1, i2] = none := by simp [callOk]
  unfold stmtOk at hok
  rw [htmpl] at hok
  dsimp only at hok
  split at hok
  · next a₁ ho => cases hok; exact .inl ho
  · next hno =>
    rw [hcall] at hok
    dsimp only at hok
    split at hok
    · next a₁ hslot => cases hok; exact .inr (.inl ⟨hno, hslot⟩)
    · next hns => exact .inr (.inr ⟨hno, hns, hok⟩)

theorem stmt2_i1_pure {structs : List (String × List Fe.Sonatina.Ty)} {i1 i2 : HStmt}
    (hok : stmtOk P fns b r a st [i1, i2] structs = some a') :
    (∃ z1 cop ox oy, i1 = ⟨[(z1, .int 1)], .base (.cmp cop ox oy)⟩) ∨
      (∃ u1 ty1 a1 a2, i1 = ⟨[(u1, ty1)], .base (.bin .add a1 a2)⟩) ∨
      (∃ p pty baseTy op k, i1 = ⟨[(p, pty)], .objProj baseTy op [.imm 256 k]⟩) := by
  rcases stmt2_cases hok with ho | ⟨-, hs⟩ | ⟨-, -, hobj⟩
  · exact .inl (op2_isCmp ho)
  · exact .inr (.inl (slot2_i1_add hs))
  · exact .inr (.inr (obj2_i1_proj hobj))

theorem stmt2_step1 {S : HSection} {I : ExecutionEnv} {i1 i2 : HStmt} {hs hs' : Fe.Sonatina.H.State}
    {env env' : HEnv} {vals : List Fe.Sonatina.H.Val}
    (hok : stmtOk P fns b r a st [i1, i2] S.module.structs = some a') (hinv : Inv G s base P b r fr env a)
    (hrel : StRel G s w hs)
    (hstep : stepInst S.ctx I env hs i1.inst = .ok vals hs')
    (hbv : bindVals S.module.structs env i1.dsts vals = some env') :
    hs' = hs ∧
      ((∃ h2 : HeadOp2, h2.inst = i2 ∧ h2.st = st ∧ h2.preExit = a ∧ h2.postExit = a' ∧
          h2.Valid P b r fr env' ∧ Inv G s base P b r fr env' h2.midAbs) ∨
        (∃ s2 : HeadSlot2, s2.inst = i2 ∧ s2.st = st ∧ s2.preExit = a ∧ s2.postExit = a' ∧
          s2.Valid P b r fr env' ∧ Inv G s base P b r fr env' s2.midAbs) ∨
        (∃ o2 : HeadObj2, o2.inst = i2 ∧ o2.st = st ∧ o2.preExit = a ∧ o2.postExit = a' ∧
          o2.Valid S.module.structs P b r G s fr env' ∧ Inv G s base P b r fr env' o2.midAbs)) := by
  rcases stmt2_cases hok with ho | ⟨-, hslot⟩ | ⟨-, -, hobj⟩
  · obtain ⟨rfl, h2⟩ := op2_step1 ho hinv hstep hbv
    exact ⟨rfl, .inl h2⟩
  · obtain ⟨rfl, s2⟩ := slot2_step1 hslot hinv hstep hbv
    exact ⟨rfl, .inr (.inl s2)⟩
  · obtain ⟨rfl, o2⟩ := obj2_step1 hobj hinv hrel hstep hbv
    exact ⟨rfl, .inr (.inr o2)⟩

theorem stmt2_noHalt {S : HSection} {I : ExecutionEnv} {i1 i2 : HStmt} {hs : Fe.Sonatina.H.State}
    {out : Fe.Sonatina.H.Outcome} (hok : stmtOk P fns b r a st [i1, i2] S.module.structs = some a')
    (hinv : Inv G s base P b r fr env a) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i1 (.halt out)) : False := by
  rcases stmt2_cases hok with ho | ⟨-, hslot⟩ | ⟨-, -, hobj⟩
  · exact op2_noHalt ho hinv hrun
  · exact slot2_noHalt hslot hinv hrun
  · exact obj2_noHalt hobj hinv hrel hrun

end Stmt

/-! ## Runs of statements -/

variable {P : Program} {fns : List FnRec} {regionLen : Nat} {creations : List (String × ByteArray)}
  {I : ExecutionEnv}

/-- Statements of the block `blk` from the frame's on: `segs`'s, in order. -/
def Aligned (blk : Block) (fr : Frame) (segs : List (Statement × List HStmt)) : Prop :=
  ∀ (j : Nat) (st : Statement), (segs.map (·.1))[j]? = some st → blk.statements[fr.stmt + j]? = some st

theorem Aligned.at {blk : Block} {fr : Frame} {segs : List (Statement × List HStmt)} {j : Nat} {st : Statement}
    (hal : Aligned blk fr segs) (hj : (segs.map (·.1))[j]? = some st) : blk.statements[fr.stmt + j]? = some st :=
  hal j st hj

/-- The statements no U instruction carries: `Sim`. -/
theorem segs0_run {structs : List (String × List Fe.Sonatina.Ty)} {base : Nat} {b : Body} {r : FnRec} {blk : Block}
    {env : HEnv} {rest : List Frame} {hs : Fe.Sonatina.H.State} {host : Fe.Host.Host Env World} :
    ∀ {segs : List (Statement × List HStmt)} {a a' : Abs} {G : W} {s : InterpState} {w : World} {fr : Frame},
    (∀ x ∈ segs, x.2 = []) → segsOk structs P fns b r a segs = some a' → Aligned blk fr segs →
    b.blocks[fr.block]? = some blk → Inv G s base P b r fr env a → StRel G s w hs →
    Sim P host I base b r rest G s w fr a' segs.length (.cont env hs)
  | [], a, a', G, s, w, fr, _, h, _, _, hinv, hrel => by
    simp only [segsOk, Option.some.injEq] at h
    subst h
    exact Sim.refl hinv hrel
  | ⟨st, seg⟩ :: segs, a, a', G, s, w, fr, h0, h, hal, hb, hinv, hrel => by
    have hseg : seg = [] := h0 _ List.mem_cons_self
    subst hseg
    simp only [segsOk] at h
    split at h
    · next a₁ hp =>
      have hat : AtStmt fr blk st := hinv.atStmt hb (by simpa using hal 0 st (by simp))
      rw [List.length_cons, Nat.add_comm]
      refine Sim.bind (stmt0_sound hp hinv hat hrel) ?_
      intro G₁ s₁ w₁ fr₁ _ _ hb₁ hst₁ hinv₁ hrel₁
      have hal₁ : Aligned blk fr₁ segs := by
        intro j st' hj
        have := hal (j + 1) st' (by simpa using hj)
        rw [hst₁, show fr.stmt + 1 + j = fr.stmt + (j + 1) by omega]
        exact this
      exact segs0_run (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) h hal₁ (hb₁ ▸ hb) hinv₁ hrel₁
    · cases h

/-- The statements before, at and after the first U instruction, aligned with the block. -/
theorem aligned_split {blk : Block} {fr : Frame} {pre post : List (Statement × List HStmt)} {st : Statement}
    {seg : List HStmt} (h : Aligned blk fr (pre ++ (st, seg) :: post)) :
    Aligned blk fr pre ∧ blk.statements[fr.stmt + pre.length]? = some st ∧
      ∀ fr' : Frame, fr'.stmt = fr.stmt + pre.length + 1 → Aligned blk fr' post := by
  refine ⟨fun j st' hj => h j st' ?_, h pre.length st (by simp), fun fr' hst j st' hj => ?_⟩
  · simp only [List.map_append, List.map_cons]
    rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
    exact hj
  · have hlen : (pre.map (·.1)).length = pre.length := by simp
    have := h (pre.length + 1 + j) st' (by
      simp only [List.map_append, List.map_cons]
      rw [List.getElem?_append_right (by omega), hlen,
        show pre.length + 1 + j - pre.length = j + 1 by omega, List.getElem?_cons_succ]
      exact hj)
    rw [hst, show fr.stmt + pre.length + 1 + j = fr.stmt + (pre.length + 1 + j) by omega]
    exact this

/-- Post-condition of running a segment list optionally headed by a `HeadDiv` instruction and optionally tailed by
    a `SplitStage` check (`SplitTarget`). -/
def BodyPost (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (base : Nat) (b : Body) (r : FnRec)
    (blk : Block) (tail : Option SplitStage) (rest : List Frame) (G : W) (s : InterpState) (w : World) (fr : Frame)
    (a : Abs) (n : Nat) : BOut → Prop
  | .cont env hs =>
    ∃ G' s' w' fr', G ≤ G' ∧ CellsKeep base s s' G G' ∧
      Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧ fr'.block = fr.block ∧ fr'.stmt = fr.stmt + n ∧
      Inv G' s' base P b r fr' env a ∧ StRel G' s' w' hs ∧
      (∀ stg, tail = some stg →
        AtStmt fr' blk stg.splitStmt ∧
        (∀ dest, stepTerm I env hs stg.bU.term = .goto dest → SplitTarget P host I base b r rest G' s' w' fr' env stg dest) ∧
        (∀ vals, stepTerm I env hs stg.bU.term ≠ .ret vals) ∧
        (∀ out, stepTerm I env hs stg.bU.term ≠ .halt out))
  | .halt out =>
    ∃ e, (∃ m s' w', Steps P host I ⟨fr :: rest⟩ s w m s' w' ∧ StepExits P host I m s' w' e) ∧ OutMatches out e

theorem BodyPost.toSim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame} {a : Abs}
    {n : Nat} {o : BOut} (h : BodyPost P host I base b r blk none rest G s w fr a n o) :
    Sim P host I base b r rest G s w fr a n o := by
  cases o with
  | cont env hs =>
    obtain ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel, -⟩ := h
    exact ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel⟩
  | halt out => exact h

theorem BodyPost.ofSim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame} {a : Abs}
    {n : Nat} {o : BOut} (h : Sim P host I base b r rest G s w fr a n o) :
    BodyPost P host I base b r blk none rest G s w fr a n o := by
  cases o with
  | cont env hs =>
    obtain ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel⟩ := h
    exact ⟨G', s', w', fr', hG, hk, hst, hb, hn, hinv, hrel, fun _ h => by cases h⟩
  | halt out => exact h

theorem BodyPost.halt {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {tail : Option SplitStage} {rest : List Frame} {G : W} {s : InterpState} {w : World}
    {fr : Frame} {a₁ a₂ : Abs} {n₁ n₂ : Nat} {out : Fe.Sonatina.H.Outcome}
    (h : Sim P host I base b r rest G s w fr a₁ n₁ (.halt out)) :
    BodyPost P host I base b r blk tail rest G s w fr a₂ n₂ (.halt out) := h

theorem Sim.bind_post {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {base : Nat} {b : Body}
    {r : FnRec} {blk : Block} {tail : Option SplitStage} {rest : List Frame} {G : W} {s : InterpState} {w : World}
    {fr : Frame} {a₁ a₂ : Abs} {n₁ n₂ : Nat} {env₁ : HEnv} {hs₁ : Fe.Sonatina.H.State} {o : BOut}
    (h₁ : Sim P host I base b r rest G s w fr a₁ n₁ (.cont env₁ hs₁))
    (h₂ : ∀ {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame}, G ≤ G₁ → CellsKeep base s s₁ G G₁ →
      Steps P host I ⟨fr :: rest⟩ s w ⟨fr₁ :: rest⟩ s₁ w₁ → fr₁.block = fr.block → fr₁.stmt = fr.stmt + n₁ →
      Inv G₁ s₁ base P b r fr₁ env₁ a₁ → StRel G₁ s₁ w₁ hs₁ →
      BodyPost P host I base b r blk tail rest G₁ s₁ w₁ fr₁ a₂ n₂ o) :
    BodyPost P host I base b r blk tail rest G s w fr a₂ (n₁ + n₂) o := by
  obtain ⟨G₁, s₁, w₁, fr₁, hG₁, hk₁, hst₁, hb₁, hn₁, hinv₁, hrel₁⟩ := h₁
  have hrest := h₂ hG₁ hk₁ hst₁ hb₁ hn₁ hinv₁ hrel₁
  cases o with
  | cont env hs =>
    obtain ⟨G₂, s₂, w₂, fr₂, hG₂, hk₂, hst₂, hb₂, hn₂, hinv₂, hrel₂, htail⟩ := hrest
    exact ⟨G₂, s₂, w₂, fr₂, W.le_trans hG₁ hG₂, hk₁.trans hk₂ hG₁.2.2.2.1, hst₁.trans hst₂, hb₂.trans hb₁,
      by rw [hn₂, hn₁, Nat.add_assoc], hinv₂, hrel₂, htail⟩
  | halt out =>
    obtain ⟨e, ⟨m, s₂, w₂, hst₂, hx⟩, hm⟩ := hrest
    exact ⟨e, ⟨m, s₂, w₂, hst₁.trans hst₂, hx⟩, hm⟩

inductive BodyHead where
  | nil
  | div (hd : HeadDiv)
  | op2 (h2 : HeadOp2)
  | slot2 (s2 : HeadSlot2)
  | obj2 (o2 : HeadObj2)
  | split2 (sp2 : HeadSplit2)

def tailInsts : BodyHead → Option SplitStage → List HStmt
  | .split2 _, _ => []
  | _, none => []
  | _, some stg => stg.tailInsts

@[simp]
def BodyHead.ofDiv : Option HeadDiv → BodyHead
  | none => .nil
  | some hd => .div hd

@[simp]
theorem tailInsts_ofDiv (hd : Option HeadDiv) (t : Option SplitStage) :
    tailInsts (BodyHead.ofDiv hd) t = match t with | none => [] | some stg => stg.tailInsts := by
  cases hd <;> cases t <;> rfl

@[simp]
theorem tailInsts_nil_eq (t : Option SplitStage) :
    tailInsts .nil t = match t with | none => [] | some stg => stg.tailInsts := by
  cases t <;> rfl

@[simp]
theorem tailInsts_div (hd : HeadDiv) (t : Option SplitStage) : tailInsts (.div hd) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_op2 (h2 : HeadOp2) (t : Option SplitStage) : tailInsts (.op2 h2) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_slot2 (s2 : HeadSlot2) (t : Option SplitStage) : tailInsts (.slot2 s2) t = tailInsts .nil t := by
  cases t <;> rfl

@[simp]
theorem tailInsts_obj2 (o2 : HeadObj2) (t : Option SplitStage) : tailInsts (.obj2 o2) t = tailInsts .nil t := by
  cases t <;> rfl

def segsAtStmt0 (fr : Frame) : BodyHead → Nat
  | .nil => fr.stmt
  | .div _ => fr.stmt + 1
  | .op2 _ => fr.stmt + 1
  | .slot2 _ => fr.stmt + 1
  | .obj2 _ => fr.stmt + 1
  | .split2 _ => fr.stmt

@[simp]
theorem segsAtStmt0_nil (fr : Frame) : segsAtStmt0 fr .nil = fr.stmt := rfl

@[simp]
theorem segsAtStmt0_ofDiv (fr : Frame) (hd : Option HeadDiv) :
    segsAtStmt0 fr (BodyHead.ofDiv hd) = match hd with | none => fr.stmt | some _ => fr.stmt + 1 := by
  cases hd <;> rfl

def segsStepCount (segs : List (Statement × List HStmt)) : BodyHead → Nat
  | .nil => segs.length
  | .div _ => 1 + segs.length
  | .op2 _ => 1 + segs.length
  | .slot2 _ => 1 + segs.length
  | .obj2 _ => 1 + segs.length
  | .split2 _ => segs.length

@[simp]
theorem segsStepCount_nil (segs : List (Statement × List HStmt)) : segsStepCount segs .nil = segs.length := rfl

@[simp]
theorem segsStepCount_ofDiv (segs : List (Statement × List HStmt)) (hd : Option HeadDiv) :
    segsStepCount segs (BodyHead.ofDiv hd) = match hd with | none => segs.length | some _ => 1 + segs.length := by
  cases hd <;> rfl

@[simp]
def bodyHeadInsts : BodyHead → List HStmt → List HStmt
  | .nil, rest => rest
  | .div hd, rest => hd.inst :: rest
  | .op2 h2, rest => h2.inst :: rest
  | .slot2 s2, rest => s2.inst :: rest
  | .obj2 o2, rest => o2.inst :: rest
  | .split2 sp2, rest => sp2.inst :: rest

def segsBaseInv (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (r : FnRec) (blk : Block)
    (G : W) (s : InterpState) (base : Nat) (fr : Frame) (env : HEnv) (a : Abs) : BodyHead → Prop
  | .nil => Inv G s base P b r fr env a
  | .div hd => Inv G s base P b r fr env hd.preExit ∧ hd.postExit = a ∧ hd.Valid P b r fr env ∧ AtStmt fr blk hd.st
  | .op2 h2 => Inv G s base P b r fr env h2.midAbs ∧ h2.postExit = a ∧ h2.Valid P b r fr env ∧ AtStmt fr blk h2.st
  | .slot2 s2 => Inv G s base P b r fr env s2.midAbs ∧ s2.postExit = a ∧ s2.Valid P b r fr env ∧ AtStmt fr blk s2.st
  | .obj2 o2 => Inv G s base P b r fr env o2.midAbs ∧ o2.postExit = a ∧ o2.Valid structs P b r G s fr env ∧ AtStmt fr blk o2.st
  | .split2 sp2 => sp2.Valid P b r fr env ∧ Inv G s base P b r fr env sp2.stg.preExit ∧ AtStmt fr blk sp2.stg.splitStmt

/-- What a run of statements of an accepted stage or chain tail gives the spec: the motive of `ExecBody`. -/
def BodyMotive (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (fns : List FnRec) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (env : HEnv) (stmts : List HStmt)
    (hs : Fe.Sonatina.H.State) (o : BOut) : Prop :=
  (stmts = [] → o = .cont env hs) ∧
  ∀ (b : Body) (r : FnRec) (blk : Block) (head : BodyHead) (segs : List (Statement × List HStmt))
    (tail : Option SplitStage) (a a' : Abs) (base : Nat) (G : W) (s : InterpState) (w : World)
    (fr : Frame) (rest : List Frame),
    stmts = bodyHeadInsts head (segs.flatMap (·.2) ++ tailInsts head tail) →
    (∀ x ∈ segs, x.2.length ≤ 2) → segsOk structs P fns b r a segs = some a' →
    (∀ j st, (segs.map (·.1))[j]? = some st → blk.statements[segsAtStmt0 fr head + j]? = some st) →
    (∀ stg, tail = some stg → SplitStageOk P b r stg ∧ stg.preExit = a' ∧
      blk.statements[fr.stmt + segsStepCount segs head]? = some stg.splitStmt) →
    (∀ sp2, head = .split2 sp2 → segs = [] ∧ tail = some sp2.stg) →
    b.blocks[fr.block]? = some blk →
    segsBaseInv structs P b r blk G s base fr env a head → StRel G s w hs →
    (∀ out, o = .halt out → Quiet rest) →
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (segsStepCount segs head) o

theorem body_split_cont {structs : List (String × List Fe.Sonatina.Ty)} {b : Body} {r : FnRec} {blk : Block}
    {head : BodyHead} {segs : List (Statement × List HStmt)} {tail : Option SplitStage} {a a' : Abs} {base : Nat}
    {G : W} {s : InterpState} {w : World} {fr : Frame} {rest : List Frame} {env env' : HEnv}
    {hs hs' : Fe.Sonatina.H.State} {i : HStmt} {is : List HStmt} {o : BOut}
    (hst : i :: is = bodyHeadInsts head (segs.flatMap (·.2) ++ tailInsts head tail))
    (hl : ∀ x ∈ segs, x.2.length ≤ 2) (hok : segsOk structs P fns b r a segs = some a')
    (hal : ∀ j st, (segs.map (·.1))[j]? = some st → blk.statements[segsAtStmt0 fr head + j]? = some st)
    (htail : ∀ stg, tail = some stg → SplitStageOk P b r stg ∧ stg.preExit = a' ∧
      blk.statements[fr.stmt + segsStepCount segs head]? = some stg.splitStmt)
    (hsp2 : ∀ sp2, head = .split2 sp2 → segs = [] ∧ tail = some sp2.stg)
    (hb : b.blocks[fr.block]? = some blk)
    (hbi : segsBaseInv structs P b r blk G s base fr env a head) (hrel : StRel G s w hs)
    (h_head : ∀ hd : HeadDiv, head = .div hd → i = hd.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr hd.postExit 1 (.cont env' hs'))
    (h_head2 : ∀ h2 : HeadOp2, head = .op2 h2 → i = h2.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr h2.postExit 1 (.cont env' hs'))
    (h_headS2 : ∀ s2 : HeadSlot2, head = .slot2 s2 → i = s2.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr s2.postExit 1 (.cont env' hs'))
    (h_headO2 : ∀ o2 : HeadObj2, head = .obj2 o2 → i = o2.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr o2.postExit 1 (.cont env' hs'))
    (h_headSp2 : ∀ sp2 : HeadSplit2, head = .split2 sp2 → i = sp2.inst → is = [] →
      sp2.Valid P b r fr env → Inv G s base P b r fr env sp2.stg.preExit → AtStmt fr blk sp2.stg.splitStmt →
      StRel G s w hs →
      o = .cont env' hs' ∧ StRel G s w hs' ∧ Inv G s base P b r fr env' sp2.stg.preExit ∧
        (∀ dest, stepTerm I env' hs' sp2.stg.bU.term = .goto dest →
          SplitTarget P (specHost regionLen creations) I base b r rest G s w fr env' sp2.stg dest) ∧
        (∀ vals, stepTerm I env' hs' sp2.stg.bU.term ≠ .ret vals) ∧
        (∀ out, stepTerm I env' hs' sp2.stg.bU.term ≠ .halt out))
    (h_segs : ∀ {a₁ a₂ : Abs} {st : Statement} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtOk P fns b r a₁ st [i] structs = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st →
      StRel G₁ s₁ w₁ hs → Sim P (specHost regionLen creations) I base b r rest G₁ s₁ w₁ fr₁ a₂ 1 (.cont env' hs'))
    (h_segs2 : ∀ {a₁ a₂ : Abs} {st : Statement} {i2 : HStmt} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtOk P fns b r a₁ st [i, i2] structs = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st →
      StRel G₁ s₁ w₁ hs →
      hs' = hs ∧
        ((∃ h2 : HeadOp2, h2.inst = i2 ∧ h2.st = st ∧ h2.preExit = a₁ ∧ h2.postExit = a₂ ∧
            h2.Valid P b r fr₁ env' ∧ Inv G₁ s₁ base P b r fr₁ env' h2.midAbs) ∨
          (∃ s2 : HeadSlot2, s2.inst = i2 ∧ s2.st = st ∧ s2.preExit = a₁ ∧ s2.postExit = a₂ ∧
            s2.Valid P b r fr₁ env' ∧ Inv G₁ s₁ base P b r fr₁ env' s2.midAbs) ∨
          (∃ o2 : HeadObj2, o2.inst = i2 ∧ o2.st = st ∧ o2.preExit = a₁ ∧ o2.postExit = a₂ ∧
            o2.Valid structs P b r G₁ s₁ fr₁ env' ∧ Inv G₁ s₁ base P b r fr₁ env' o2.midAbs)))
    (h_tail : ∀ stg : SplitStage, head = .nil → tail = some stg → stg.tailInst2? = none →
      segs.flatMap (·.2) = [] → i = stg.tailInst → is = [] →
      (∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → o = .cont env' hs' ∧ Inv G₁ s₁ base P b r fr₁ env' stg.preExit ∧
          StRel G₁ s₁ w₁ hs' ∧
          (∀ dest, stepTerm I env' hs' stg.bU.term = .goto dest →
            SplitTarget P (specHost regionLen creations) I base b r rest G₁ s₁ w₁ fr₁ env' stg dest) ∧
          (∀ vals, stepTerm I env' hs' stg.bU.term ≠ .ret vals) ∧
          (∀ out, stepTerm I env' hs' stg.bU.term ≠ .halt out)))
    (h_tail2 : ∀ stg : SplitStage, ∀ i2 : HStmt, head = .nil → tail = some stg →
      stg.tailInst2? = some i2 → segs.flatMap (·.2) = [] → i = stg.tailInst → is = [i2] →
      (∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → hs' = hs ∧
          ∃ sp2 : HeadSplit2, sp2.stg = stg ∧ sp2.inst = i2 ∧ sp2.Valid P b r fr₁ env' ∧
            Inv G₁ s₁ base P b r fr₁ env' stg.preExit))
    (ih : BodyMotive structs P fns regionLen creations I env' is hs' o)
    (hq : ∀ out, o = .halt out → Quiet rest) :
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (segsStepCount segs head) o := by
  cases head with
  | div hd =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨hinv, rfl, hval, hat⟩ := hbi
    have hsim := h_head hd rfl rfl
    simp only [segsStepCount]
    refine Sim.bind_post hsim ?_
    intro G₂ s₂ w₂ fr₂ _ _ _ hb₂ hn₂ hinv₂ hrel₂
    simpa [segsStepCount] using ih.2 b r blk .nil segs tail hd.postExit a' base G₂ s₂ w₂ fr₂ rest (by simp) hl hok
      (fun j st hj => by rw [segsAtStmt0, hn₂]; exact hal j st hj)
      (fun stg hts => by
        obtain ⟨h1, h2, h3⟩ := htail stg hts
        exact ⟨h1, h2, by simpa [segsStepCount, hn₂, Nat.add_assoc] using h3⟩)
      (fun _ h => by cases h) (by rw [hb₂]; exact hb) hinv₂ hrel₂ hq
  | op2 h2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨hinv, rfl, hval, hat⟩ := hbi
    have hsim := h_head2 h2 rfl rfl
    simp only [segsStepCount]
    refine Sim.bind_post hsim ?_
    intro G₂ s₂ w₂ fr₂ _ _ _ hb₂ hn₂ hinv₂ hrel₂
    simpa [segsStepCount] using ih.2 b r blk .nil segs tail h2.postExit a' base G₂ s₂ w₂ fr₂ rest (by simp) hl hok
      (fun j st hj => by rw [segsAtStmt0, hn₂]; exact hal j st hj)
      (fun stg hts => by
        obtain ⟨h1, h2', h3⟩ := htail stg hts
        exact ⟨h1, h2', by simpa [segsStepCount, hn₂, Nat.add_assoc] using h3⟩)
      (fun _ h => by cases h) (by rw [hb₂]; exact hb) hinv₂ hrel₂ hq
  | slot2 s2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨hinv, rfl, hval, hat⟩ := hbi
    have hsim := h_headS2 s2 rfl rfl
    simp only [segsStepCount]
    refine Sim.bind_post hsim ?_
    intro G₂ s₂ w₂ fr₂ _ _ _ hb₂ hn₂ hinv₂ hrel₂
    simpa [segsStepCount] using ih.2 b r blk .nil segs tail s2.postExit a' base G₂ s₂ w₂ fr₂ rest (by simp) hl hok
      (fun j st hj => by rw [segsAtStmt0, hn₂]; exact hal j st hj)
      (fun stg hts => by
        obtain ⟨h1, h2', h3⟩ := htail stg hts
        exact ⟨h1, h2', by simpa [segsStepCount, hn₂, Nat.add_assoc] using h3⟩)
      (fun _ h => by cases h) (by rw [hb₂]; exact hb) hinv₂ hrel₂ hq
  | obj2 o2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨hinv, rfl, hval, hat⟩ := hbi
    have hsim := h_headO2 o2 rfl rfl
    simp only [segsStepCount]
    refine Sim.bind_post hsim ?_
    intro G₂ s₂ w₂ fr₂ _ _ _ hb₂ hn₂ hinv₂ hrel₂
    simpa [segsStepCount] using ih.2 b r blk .nil segs tail o2.postExit a' base G₂ s₂ w₂ fr₂ rest (by simp) hl hok
      (fun j st hj => by rw [segsAtStmt0, hn₂]; exact hal j st hj)
      (fun stg hts => by
        obtain ⟨h1, h2', h3⟩ := htail stg hts
        exact ⟨h1, h2', by simpa [segsStepCount, hn₂, Nat.add_assoc] using h3⟩)
      (fun _ h => by cases h) (by rw [hb₂]; exact hb) hinv₂ hrel₂ hq
  | split2 sp2 =>
    obtain ⟨rfl, rfl⟩ := hsp2 sp2 rfl
    simp only [bodyHeadInsts, tailInsts, List.flatMap_nil, List.nil_append, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    obtain ⟨hval, hinv, hat⟩ := hbi
    obtain ⟨_, heq_a, -⟩ := htail sp2.stg rfl
    obtain ⟨ho, hrel', hinv', hgt, hret, hhalt⟩ := h_headSp2 sp2 rfl rfl rfl hval hinv hat hrel
    rw [ho]
    exact ⟨G, s, w, fr, W.le_refl G, CellsKeep.refl base s G, .refl _ _ _, rfl, by simp [segsStepCount],
      heq_a ▸ hinv', hrel', fun stg' hts => by cases hts; exact ⟨hat, hgt, hret, hhalt⟩⟩
  | nil =>
    dsimp only [bodyHeadInsts] at hst
    cases hfm : segs.flatMap (·.2) with
    | nil =>
      cases tail with
      | none => simp [tailInsts, hfm] at hst
      | some stg =>
        cases hi2 : stg.tailInst2? with
        | none =>
          simp only [tailInsts, SplitStage.tailInsts, hi2, Option.toList_none, hfm, List.nil_append,
            List.cons.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨_, heq_a, hsp⟩ := htail stg rfl
          have h0 := segs_nil hfm.symm
          have hal' : Aligned blk fr segs := hal
          have hsim0 : Sim P (specHost regionLen creations) I base b r rest G s w fr a' segs.length (.cont env hs) :=
            segs0_run h0 hok hal' hb hbi hrel
          obtain ⟨G₁, s₁, w₁, fr₁, hG₁, hk₁, hst₁, hb₁, hn₁, hinv₁, hrel₁⟩ := hsim0
          have hat₁ : AtStmt fr₁ blk stg.splitStmt := hinv₁.atStmt (hb₁ ▸ hb) (by simpa [segsStepCount, hn₁] using hsp)
          obtain ⟨ho, hinv₁', hrel', hgt, hret, hhalt⟩ :=
            h_tail stg rfl rfl hi2 hfm rfl rfl G₁ s₁ w₁ fr₁ (heq_a ▸ hinv₁) hat₁ hrel₁
          rw [ho]
          refine ⟨G₁, s₁, w₁, fr₁, hG₁, hk₁, hst₁, hb₁, by simpa [segsStepCount] using hn₁, heq_a ▸ hinv₁', hrel', ?_⟩
          intro stg' hts
          cases hts
          exact ⟨hat₁, hgt, hret, hhalt⟩
        | some i2 =>
          simp only [tailInsts, SplitStage.tailInsts, hi2, Option.toList_some, hfm, List.nil_append,
            List.cons.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨hok_s, heq_a, hsp⟩ := htail stg rfl
          have h0 := segs_nil hfm.symm
          have hal' : Aligned blk fr segs := hal
          have hsim0 : Sim P (specHost regionLen creations) I base b r rest G s w fr a' segs.length (.cont env hs) :=
            segs0_run h0 hok hal' hb hbi hrel
          obtain ⟨G₁, s₁, w₁, fr₁, hG₁, hk₁, hst₁, hb₁, hn₁, hinv₁, hrel₁⟩ := hsim0
          have hat₁ : AtStmt fr₁ blk stg.splitStmt := hinv₁.atStmt (hb₁ ▸ hb) (by simpa [segsStepCount, hn₁] using hsp)
          obtain ⟨rfl, sp2, hstg_eq, hi2_eq, hval2, hinv₁'⟩ :=
            h_tail2 stg i2 rfl rfl hi2 hfm rfl rfl G₁ s₁ w₁ fr₁ (heq_a ▸ hinv₁) hat₁ hrel₁
          have hpost2 := ih.2 b r blk (.split2 sp2) [] (some sp2.stg) stg.preExit stg.preExit base G₁ s₁ w₁ fr₁ rest
            (by simp [bodyHeadInsts, tailInsts, hi2_eq]) (fun _ hx => by cases hx) rfl
            (fun _ _ hj => by cases hj)
            (fun stg' hts => by
              cases hts
              exact ⟨hstg_eq ▸ hok_s, congrArg SplitStage.preExit hstg_eq, (by rw [hstg_eq]; simpa [segsStepCount, hn₁] using hsp)⟩)
            (fun sp2' hspEq => by cases hspEq; exact ⟨rfl, rfl⟩)
            (hb₁ ▸ hb) ⟨hval2, hstg_eq ▸ hinv₁', hstg_eq ▸ hat₁⟩ hrel₁ hq
          rw [hstg_eq] at hpost2
          rcases o with ⟨env'', hs''⟩ | out
          · obtain ⟨G₂, s₂, w₂, fr₂, hG₂, hk₂, hst₂, hb₂, hn₂, hinv₂, hrel₂, htail₂⟩ := hpost2
            exact ⟨G₂, s₂, w₂, fr₂, W.le_trans hG₁ hG₂, hk₁.trans hk₂ hG₁.2.2.2.1, hst₁.trans hst₂, hb₂.trans hb₁,
              by simp [segsStepCount, hn₁, hn₂], heq_a ▸ hinv₂, hrel₂, htail₂⟩
          · obtain ⟨e, ⟨m, s₂, w₂, hst₂, hx⟩, hm⟩ := hpost2
            exact ⟨e, ⟨m, s₂, w₂, hst₁.trans hst₂, hx⟩, hm⟩
    | cons i' is' =>
      rw [hfm, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      obtain ⟨pre, st, post, hcase⟩ := segs_split hfm.symm hl
      rcases hcase with ⟨rfl, hpre, his⟩ | ⟨i2, rfl, hpre, his⟩
      · obtain ⟨a₁, a₂, hp1, hp2, hp3⟩ := segsOk_append hok
        have hal' : Aligned blk fr (pre ++ (st, [i]) :: post) := hal
        obtain ⟨halp, hstm, halq⟩ := aligned_split hal'
        have hlen : (pre ++ (st, [i]) :: post).length = pre.length + (1 + post.length) := by
          simp only [List.length_append, List.length_cons]; omega
        simp only [segsStepCount]
        rw [hlen]
        refine Sim.bind_post (segs0_run hpre hp1 halp hb hbi hrel) ?_
        intro G₁ s₁ w₁ fr₁ _ _ _ hb₁ hn₁ hinv₁ hrel₁
        have hat₁ : AtStmt fr₁ blk st := hinv₁.atStmt (hb₁ ▸ hb) (hn₁ ▸ hstm)
        refine Sim.bind_post (h_segs hp2 hinv₁ hat₁ hrel₁) ?_
        intro G₂ s₂ w₂ fr₂ _ _ _ hb₂ hn₂ hinv₂ hrel₂
        simpa [segsStepCount] using ih.2 b r blk .nil post tail a₂ a' base G₂ s₂ w₂ fr₂ rest (by simp [his])
          (fun x hx => hl x (by simp [hx])) hp3
          (fun j st' hj => halq fr₂ (by rw [hn₂, hn₁]) j st' hj)
          (fun stg hts => by
            obtain ⟨h1, h2, h3⟩ := htail stg hts
            refine ⟨h1, h2, ?_⟩
            simp only [segsStepCount, hn₂, hn₁, List.length_append, List.length_cons] at h3 ⊢
            rw [show fr.stmt + pre.length + 1 + post.length = fr.stmt + (pre.length + (post.length + 1)) by omega]
            exact h3)
          (fun _ h => by cases h) (by rw [hb₂, hb₁]; exact hb) hinv₂ hrel₂ hq
      · obtain ⟨a₁, a₂, hp1, hp2, hp3⟩ := segsOk_append hok
        have hal' : Aligned blk fr (pre ++ (st, [i, i2]) :: post) := hal
        obtain ⟨halp, hstm, halq⟩ := aligned_split hal'
        have hlen : (pre ++ (st, [i, i2]) :: post).length = pre.length + (1 + post.length) := by
          simp only [List.length_append, List.length_cons]; omega
        simp only [segsStepCount]
        rw [hlen]
        refine Sim.bind_post (segs0_run hpre hp1 halp hb hbi hrel) ?_
        intro G₁ s₁ w₁ fr₁ _ _ _ hb₁ hn₁ hinv₁ hrel₁
        have hat₁ : AtStmt fr₁ blk st := hinv₁.atStmt (hb₁ ▸ hb) (hn₁ ▸ hstm)
        rcases h_segs2 hp2 hinv₁ hat₁ hrel₁ with
          ⟨rfl, ⟨h2, rfl, rfl, rfl, rfl, hval2, hinv2⟩ | ⟨s2, rfl, rfl, rfl, rfl, hval2, hinv2⟩ |
            ⟨o2, rfl, rfl, rfl, rfl, hval2, hinv2⟩⟩
        · simpa [segsStepCount] using ih.2 b r blk (.op2 h2) post tail h2.postExit a' base G₁ s₁ w₁ fr₁ rest
            (by simp [his]) (fun x hx => hl x (by simp [hx])) hp3
            (fun j st' hj => by simpa [segsAtStmt0, Frame.succ] using halq fr₁.succ (by simp [Frame.succ, hn₁]) j st' hj)
            (fun stg hts => by
              obtain ⟨h1, h2', h3⟩ := htail stg hts
              refine ⟨h1, h2', ?_⟩
              simp only [segsStepCount, hn₁, List.length_append, List.length_cons] at h3 ⊢
              rw [show fr.stmt + pre.length + (1 + post.length) = fr.stmt + (pre.length + (post.length + 1)) by omega]
              exact h3)
            (fun _ h => by cases h) (by rw [hb₁]; exact hb) ⟨hinv2, rfl, hval2, hat₁⟩ hrel₁ hq
        · simpa [segsStepCount] using ih.2 b r blk (.slot2 s2) post tail s2.postExit a' base G₁ s₁ w₁ fr₁ rest
            (by simp [his]) (fun x hx => hl x (by simp [hx])) hp3
            (fun j st' hj => by simpa [segsAtStmt0, Frame.succ] using halq fr₁.succ (by simp [Frame.succ, hn₁]) j st' hj)
            (fun stg hts => by
              obtain ⟨h1, h2', h3⟩ := htail stg hts
              refine ⟨h1, h2', ?_⟩
              simp only [segsStepCount, hn₁, List.length_append, List.length_cons] at h3 ⊢
              rw [show fr.stmt + pre.length + (1 + post.length) = fr.stmt + (pre.length + (post.length + 1)) by omega]
              exact h3)
            (fun _ h => by cases h) (by rw [hb₁]; exact hb) ⟨hinv2, rfl, hval2, hat₁⟩ hrel₁ hq
        · simpa [segsStepCount] using ih.2 b r blk (.obj2 o2) post tail o2.postExit a' base G₁ s₁ w₁ fr₁ rest
            (by simp [his]) (fun x hx => hl x (by simp [hx])) hp3
            (fun j st' hj => by simpa [segsAtStmt0, Frame.succ] using halq fr₁.succ (by simp [Frame.succ, hn₁]) j st' hj)
            (fun stg hts => by
              obtain ⟨h1, h2', h3⟩ := htail stg hts
              refine ⟨h1, h2', ?_⟩
              simp only [segsStepCount, hn₁, List.length_append, List.length_cons] at h3 ⊢
              rw [show fr.stmt + pre.length + (1 + post.length) = fr.stmt + (pre.length + (post.length + 1)) by omega]
              exact h3)
            (fun _ h => by cases h) (by rw [hb₁]; exact hb) ⟨hinv2, rfl, hval2, hat₁⟩ hrel₁ hq

theorem body_split_halt {structs : List (String × List Fe.Sonatina.Ty)} {b : Body} {r : FnRec} {blk : Block}
    {head : BodyHead} {segs : List (Statement × List HStmt)} {tail : Option SplitStage} {a a' : Abs} {base : Nat}
    {G : W} {s : InterpState} {w : World} {fr : Frame} {rest : List Frame} {out : Fe.Sonatina.H.Outcome}
    {i : HStmt} {is : List HStmt}
    (hst : i :: is = bodyHeadInsts head (segs.flatMap (·.2) ++ tailInsts head tail))
    (hl : ∀ x ∈ segs, x.2.length ≤ 2) (hok : segsOk structs P fns b r a segs = some a')
    (hal : ∀ j st, (segs.map (·.1))[j]? = some st → blk.statements[segsAtStmt0 fr head + j]? = some st)
    (htail : ∀ stg, tail = some stg → SplitStageOk P b r stg ∧ stg.preExit = a' ∧
      blk.statements[fr.stmt + segsStepCount segs head]? = some stg.splitStmt)
    (hsp2 : ∀ sp2, head = .split2 sp2 → segs = [] ∧ tail = some sp2.stg)
    (hb : b.blocks[fr.block]? = some blk)
    (hbi : segsBaseInv structs P b r blk G s base fr env a head) (hrel : StRel G s w hs)
    (h_head : ∀ hd : HeadDiv, head = .div hd → i = hd.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr hd.postExit 1 (.halt out))
    (h_head2 : ∀ h2 : HeadOp2, head = .op2 h2 → i = h2.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr h2.postExit 1 (.halt out))
    (h_headS2 : ∀ s2 : HeadSlot2, head = .slot2 s2 → i = s2.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr s2.postExit 1 (.halt out))
    (h_headO2 : ∀ o2 : HeadObj2, head = .obj2 o2 → i = o2.inst →
      Sim P (specHost regionLen creations) I base b r rest G s w fr o2.postExit 1 (.halt out))
    (h_headSp2 : ∀ sp2 : HeadSplit2, head = .split2 sp2 → i = sp2.inst →
      sp2.Valid P b r fr env → Inv G s base P b r fr env sp2.stg.preExit → AtStmt fr blk sp2.stg.splitStmt →
      StRel G s w hs → False)
    (h_segs : ∀ {a₁ a₂ : Abs} {st : Statement} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtOk P fns b r a₁ st [i] structs = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ → AtStmt fr₁ blk st →
      StRel G₁ s₁ w₁ hs → Sim P (specHost regionLen creations) I base b r rest G₁ s₁ w₁ fr₁ a₂ 1 (.halt out))
    (h_segs2 : ∀ {a₁ a₂ : Abs} {st : Statement} {i2 : HStmt} {G₁ : W} {s₁ : InterpState} {w₁ : World} {fr₁ : Frame},
      stmtOk P fns b r a₁ st [i, i2] structs = some a₂ → Inv G₁ s₁ base P b r fr₁ env a₁ → StRel G₁ s₁ w₁ hs → False)
    (h_tail : ∀ stg : SplitStage, head = .nil → tail = some stg → stg.tailInst2? = none → i = stg.tailInst →
      ∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → False)
    (h_tail2 : ∀ stg : SplitStage, ∀ i2 : HStmt, head = .nil → tail = some stg →
      stg.tailInst2? = some i2 → i = stg.tailInst →
      ∀ G₁ s₁ w₁ fr₁, Inv G₁ s₁ base P b r fr₁ env stg.preExit → AtStmt fr₁ blk stg.splitStmt →
        StRel G₁ s₁ w₁ hs → False) :
    BodyPost P (specHost regionLen creations) I base b r blk tail rest G s w fr a' (segsStepCount segs head) (.halt out) := by
  cases head with
  | div hd =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact BodyPost.halt (h_head hd rfl rfl)
  | op2 h2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact BodyPost.halt (h_head2 h2 rfl rfl)
  | slot2 s2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact BodyPost.halt (h_headS2 s2 rfl rfl)
  | obj2 o2 =>
    simp only [bodyHeadInsts, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact BodyPost.halt (h_headO2 o2 rfl rfl)
  | split2 sp2 =>
    obtain ⟨rfl, rfl⟩ := hsp2 sp2 rfl
    simp only [bodyHeadInsts, tailInsts, List.flatMap_nil, List.nil_append, List.cons.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    exact False.elim (h_headSp2 sp2 rfl rfl hbi.1 hbi.2.1 hbi.2.2 hrel)
  | nil =>
    dsimp only [bodyHeadInsts] at hst
    cases hfm : segs.flatMap (·.2) with
    | nil =>
      cases tail with
      | none => simp [tailInsts, hfm] at hst
      | some stg =>
        cases hi2 : stg.tailInst2? with
        | none =>
          simp only [tailInsts, SplitStage.tailInsts, hi2, Option.toList_none, hfm, List.nil_append,
            List.cons.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨_, heq_a, hsp⟩ := htail stg rfl
          have h0 := segs_nil hfm.symm
          obtain ⟨G₁, s₁, w₁, fr₁, _, _, _, hb₁, hn₁, hinv₁, hrel₁⟩ :=
            segs0_run (host := specHost regionLen creations) (I := I) (rest := rest) h0 hok hal hb hbi hrel
          have hat₁ : AtStmt fr₁ blk stg.splitStmt := hinv₁.atStmt (hb₁ ▸ hb) (by simpa [segsStepCount, hn₁] using hsp)
          exact False.elim (h_tail stg rfl rfl hi2 rfl G₁ s₁ w₁ fr₁ (heq_a ▸ hinv₁) hat₁ hrel₁)
        | some i2 =>
          simp only [tailInsts, SplitStage.tailInsts, hi2, Option.toList_some, hfm, List.nil_append,
            List.cons.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          obtain ⟨_, heq_a, hsp⟩ := htail stg rfl
          have h0 := segs_nil hfm.symm
          obtain ⟨G₁, s₁, w₁, fr₁, _, _, _, hb₁, hn₁, hinv₁, hrel₁⟩ :=
            segs0_run (host := specHost regionLen creations) (I := I) (rest := rest) h0 hok hal hb hbi hrel
          have hat₁ : AtStmt fr₁ blk stg.splitStmt := hinv₁.atStmt (hb₁ ▸ hb) (by simpa [segsStepCount, hn₁] using hsp)
          exact False.elim (h_tail2 stg i2 rfl rfl hi2 rfl G₁ s₁ w₁ fr₁ (heq_a ▸ hinv₁) hat₁ hrel₁)
    | cons i' is' =>
      rw [hfm, List.cons_append, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      obtain ⟨pre, st, post, hcase⟩ := segs_split hfm.symm hl
      rcases hcase with ⟨rfl, hpre, his⟩ | ⟨i2, rfl, hpre, his⟩
      · obtain ⟨a₁, a₂, hp1, hp2, hp3⟩ := segsOk_append hok
        have hal' : Aligned blk fr (pre ++ (st, [i]) :: post) := hal
        obtain ⟨halp, hstm, _⟩ := aligned_split hal'
        have hlen : (pre ++ (st, [i]) :: post).length = pre.length + (1 + post.length) := by
          simp only [List.length_append, List.length_cons]; omega
        simp only [segsStepCount]
        rw [hlen]
        refine Sim.bind_post (segs0_run hpre hp1 halp hb hbi hrel) ?_
        intro G₁ s₁ w₁ fr₁ _ _ _ hb₁ hn₁ hinv₁ hrel₁
        exact BodyPost.halt (h_segs hp2 hinv₁ (hinv₁.atStmt (hb₁ ▸ hb) (hn₁ ▸ hstm)) hrel₁)
      · obtain ⟨a₁, a₂, hp1, hp2, hp3⟩ := segsOk_append hok
        have hal' : Aligned blk fr (pre ++ (st, [i, i2]) :: post) := hal
        obtain ⟨halp, hstm, _⟩ := aligned_split hal'
        obtain ⟨G₁, s₁, w₁, fr₁, _, _, _, _, _, hinv₁, hrel₁⟩ :=
          segs0_run (host := specHost regionLen creations) (I := I) (rest := rest) hpre hp1 halp hb hbi hrel
        exact False.elim (h_segs2 hp2 hinv₁ hrel₁)

/-- Linkage helpers for chains in `BlocksMotive`. -/
theorem stageStmtCount_eq_length : ∀ stgs : List SplitStage,
    (stgs.flatMap fun s => s.preSegs.map (·.1) ++ [s.splitStmt]).length =
      (stgs.map fun s => s.preSegs.length + 1).sum
  | [] => by simp
  | s :: stgs => by
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, List.length_nil,
      Nat.zero_add, List.map_cons, List.sum_cons, stageStmtCount_eq_length stgs]

def stageStmtCount (stgs : List SplitStage) : Nat := (stgs.map fun s => s.preSegs.length + 1).sum

theorem stageStmtCount_snoc (pre : List SplitStage) (stg : SplitStage) :
    stageStmtCount (pre ++ [stg]) = stageStmtCount pre + (stg.preSegs.length + 1) := by
  simp [stageStmtCount, List.sum_append]

theorem ChainLinked.sts_eq {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc} {fns : List FnRec}
    {body : Body} {r : FnRec} {exitU : Nat} {exitBU : HBlock} {tailOffset : Nat} {tailBase : Abs}
    {tailSegs : List (Statement × List HStmt)} {exit : Abs} :
    ∀ {suf : List SplitStage} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement},
    ChainLinked structs P f fns body r exitU exitBU tailOffset tailBase tailSegs exit suf u bU pos a sts →
    sts = (suf.flatMap fun s => s.preSegs.map (·.1) ++ [s.splitStmt]) ++ tailSegs.map (·.1)
  | [], _, _, _, _, _, h => (segsOf_spec h.2.2.2.2.2.1).1.symm
  | stg :: suf, _, _, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, _, _, _, remSts, _, hsts, _, _, _, _, hlink⟩ := h
    simp [hsts, ChainLinked.sts_eq hlink]

theorem ChainLinked.block? {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc} {fns : List FnRec}
    {body : Body} {r : FnRec} {exitU : Nat} {exitBU : HBlock} {tailOffset : Nat} {tailBase : Abs}
    {tailSegs : List (Statement × List HStmt)} {exit : Abs} :
    ∀ {suf : List SplitStage} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement},
    ChainLinked structs P f fns body r exitU exitBU tailOffset tailBase tailSegs exit suf u bU pos a sts →
    f.block? u = some bU
  | [], _, _, _, _, _, h => h.1 ▸ h.2.1 ▸ h.2.2.2.2.1
  | _ :: _, _, _, _, _, _, h => h.1 ▸ h.2.1 ▸ h.2.2.2.2.1

theorem ChainFacts.stmtList_eq {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc}
    {fns : List FnRec} {body : Body} {r : FnRec} {cs : ChainSh}
    (F : ChainFacts structs P f fns body r cs) : cs.stmtList = carried cs.blkN cs.exitBU.term :=
  (ChainLinked.sts_eq F.linked).symm

theorem ChainFacts.sts_drop {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {f : HFunc} {fns : List FnRec}
    {body : Body} {r : FnRec} {cs : ChainSh} (F : ChainFacts structs P f fns body r cs)
    {pre suf : List SplitStage} {u : Nat} {bU : HBlock} {pos : Nat} {a : Abs} {sts : List Statement}
    (hpp : pre ++ suf = cs.stages)
    (hl : ChainLinked structs P f fns body r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit suf u bU
      pos a sts) :
    ∀ j st, sts[j]? = some st → cs.blkN.statements[stageStmtCount pre + j]? = some st := by
  intro j st hj
  have hc : carried cs.blkN cs.exitBU.term =
      (pre.flatMap fun s => s.preSegs.map (·.1) ++ [s.splitStmt]) ++ sts := by
    rw [← F.stmtList_eq]
    unfold ChainSh.stmtList
    rw [← hpp, List.flatMap_append, List.append_assoc, ChainLinked.sts_eq hl]
  have hlen : (pre.flatMap fun s => s.preSegs.map (·.1) ++ [s.splitStmt]).length = stageStmtCount pre :=
    stageStmtCount_eq_length pre
  apply carried_get (t := cs.exitBU.term)
  rw [hc, List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  exact hj

/-- Chain continuation state inside `BlocksMotive` for suffix `suf` of `cs.stages`. -/
def ChainCont (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec) (b : Body)
    (r : FnRec) (G : W) (s : InterpState) (base : Nat) (fr : Frame) (env : HEnv) (id : Nat) (cs : ChainSh) : Prop :=
  ∃ pre, ∃ suf, ∃ hd : Option HeadDiv, ∃ u bU pos a sts,
    pre ++ suf = cs.stages ∧
    ChainLinked structs P f fns b r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit
      suf u bU pos a sts ∧
    id = u ∧ fr.block = cs.n ∧ bU.phis = [] ∧
    fr.stmt + (if hd.isSome then 1 else 0) = stageStmtCount pre ∧
    match hd with
    | none => pos = 0 ∧ Inv G s base P b r fr env a
    | some d => pos = 1 ∧ d.u = u ∧ d.postExit = a ∧ Inv G s base P b r fr env d.preExit ∧
      d.Valid P b r fr env ∧ AtStmt fr cs.blkN d.st ∧ bU.body[0]? = some d.inst

/-- Middle-block state for `divChecked` inside `BlocksMotive`. -/
def DivMidAt (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (f : HFunc) (fns : List FnRec) (b : Body)
    (r : FnRec) (G : W) (s : InterpState) (base : Nat) (fr : Frame) (env : HEnv) (id : Nat) (cs : ChainSh) : Prop :=
  ∃ pre, ∃ stg, ∃ suf, ∃ dm : DivMid, ∃ remSts bUNext,
    pre ++ stg :: suf = cs.stages ∧
    ChainLinked structs P f fns b r cs.exitU cs.exitBU cs.tailOffset cs.tailBase cs.tailSegs cs.exit
      (stg :: suf) stg.u stg.bU stg.startPos stg.base (stg.preSegs.map (·.1) ++ stg.splitStmt :: remSts) ∧
    id = dm.midU ∧ f.block? dm.midU = some dm.bMid ∧
    dm.nextU = stg.nextU ∧ dm.st = stg.splitStmt ∧ dm.preExit = stg.preExit ∧ dm.postExit = stg.postExit ∧
    stg.nextPos = 0 ∧ bUNext.phis = [] ∧ f.block? stg.nextU = some bUNext ∧
    fr.block = cs.n ∧ fr.stmt = stageStmtCount pre + stg.preSegs.length ∧
    AtStmt fr cs.blkN dm.st ∧ Inv G s base P b r fr env dm.preExit ∧ dm.Valid P b r fr env

/-- What a run of an accepted function from its prologue, chain entry/continuation, `divChecked` middle block, or
    helper block gives the spec: the motive of `ExecBlocks`. -/
def BlocksMotive (P : Program) (S : HSection) (fns : List FnRec) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (f : HFunc) (env : HEnv) (prev : Option Nat) (id : Nat)
    (hs : Fe.Sonatina.H.State) (o : FOut) : Prop :=
  ∀ (r : FnRec) (sh : Shape) (base : Nat) (G : W) (s : InterpState) (w : World) (fr : Frame) (rest : List Frame),
    shapeOf P S.module fns r = some sh → f = sh.f →
    ((id = sh.pro.id ∧ fr.block = sh.body.entry ∧ fr.stmt = 0 ∧
        Inv G s base P sh.body r fr env (entryAbs P sh.body r sh.f.params)) ∨
      (∃ cs ∈ sh.chains, id = cs.u ∧ fr.block = cs.n ∧ fr.stmt = 0 ∧
        ∀ env₁, Fe.Sonatina.H.enter S.module.structs env prev cs.entryBU = some env₁ →
          Inv G s base P sh.body r fr env₁ (headAbsChain cs)) ∨
      (∃ cs ∈ sh.chains, ChainCont S.module.structs P sh.f fns sh.body r G s base fr env id cs) ∨
      (∃ cs ∈ sh.chains, DivMidAt S.module.structs P sh.f fns sh.body r G s base fr env id cs) ∨
      (∃ hk, r.helpers.lookup id = some hk ∧ HelperExit P (specHost regionLen creations) I ⟨fr :: rest⟩ s w hk)) →
    StRel G s w hs →
    (∀ vals hs', o = .ret vals hs' → ∃ v G' s' w' fr', G ≤ G' ∧ G'.spent = 0 ∧ CellsKeep base s s' G G' ∧
        Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧ AtReturn fr' v ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → Quiet rest → ∃ e, (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
        m s' w' ∧ StepExits P (specHost regionLen creations) I m s' w' e) ∧ OutMatches out e)

/-- What a run of an accepted function from its entry gives the spec: the motive of `ExecFunc`. -/
def FuncMotive (P : Program) (S : HSection) (fns : List FnRec) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (g : String) (vs : List Fe.Sonatina.H.Val)
    (hs : Fe.Sonatina.H.State) (o : FOut) : Prop :=
  ∀ (r : FnRec) (sh : Shape) (G : W) (s : InterpState) (w : World) (args : Array Value) (effects : Array (Nat × Ref))
    (rest : List Frame),
    shapeOf P S.module fns r = some sh → g = r.symbol → ArgsRel G s r args effects vs → StRel G s w hs →
    (∀ vals hs', o = .ret vals hs' → ∃ G' v s' w', G ≤ G' ∧ G'.spent = G.spent ∧ CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I sh.fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → Quiet rest → ∃ e, ExitsWith P (specHost regionLen creations) I sh.fid args effects rest s w e ∧
        OutMatches out e)

private theorem divMid_phis {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {dm : DivMid}
    (h : dm.Valid P b r fr env) : dm.bMid.phis = [] := by
  rcases h.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmPhis, -⟩
  exact hmPhis

private theorem divMid_panic {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {dm : DivMid}
    (h : dm.Valid P b r fr env) : r.helpers.lookup dm.panicOvfU = some (.panic 0x11) := by
  rcases h.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpan, -⟩
  exact hpan

private theorem stageStmtCount_eq_stmtList_len (stages : List SplitStage)
    (tailSegs : List (Statement × List HStmt)) :
    stageStmtCount stages + tailSegs.length =
      (stages.flatMap (fun s => s.preSegs.map (·.1) ++ [s.splitStmt]) ++ tailSegs.map (·.1)).length := by
  induction stages with
  | nil => simp [stageStmtCount]
  | cons s rest ih =>
    simp only [stageStmtCount, List.map_cons, List.sum_cons, List.flatMap_cons,
      List.length_append, List.length_map, List.length_cons, List.length_nil]
    simp only [stageStmtCount, List.length_append, List.length_map] at ih
    omega

private theorem chain_nil_body_eq {hd : Option HeadDiv} {bU : HBlock} {pos : Nat}
    {segs : List (Statement × List HStmt)} (hflat : bU.body.drop pos = segs.flatMap (·.2))
    (h0 : hd = none → pos = 0)
    (h1 : ∀ d, hd = some d → pos = 1 ∧ bU.body[0]? = some d.inst) :
    bU.body = bodyHeadInsts (BodyHead.ofDiv hd) (segs.flatMap (·.2)) := by
  cases hd with
  | none => rw [h0 rfl, List.drop_zero] at hflat; exact hflat
  | some d =>
    obtain ⟨hp, hi0⟩ := h1 d rfl
    cases hb : bU.body with
    | nil => rw [hb] at hi0; cases hi0
    | cons i0 is0 =>
      rw [hb] at hi0; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi0
      rw [hb, hp, List.drop_succ_cons, List.drop_zero] at hflat
      rw [hi0, hflat]; rfl

private theorem chain_cons_body_eq {hd : Option HeadDiv} {stg : SplitStage}
    (hdrop : stg.bU.body.drop stg.startPos = stg.preSegs.flatMap (·.2) ++ stg.tailInsts)
    (h0 : hd = none → stg.startPos = 0)
    (h1 : ∀ d, hd = some d → stg.startPos = 1 ∧ stg.bU.body[0]? = some d.inst) :
    stg.bU.body = bodyHeadInsts (BodyHead.ofDiv hd) (stg.preSegs.flatMap (·.2) ++ stg.tailInsts) := by
  cases hd with
  | none => rw [h0 rfl, List.drop_zero] at hdrop; exact hdrop
  | some d =>
    obtain ⟨hp, hi0⟩ := h1 d rfl
    cases hb : stg.bU.body with
    | nil => rw [hb] at hi0; cases hi0
    | cons i0 is0 =>
      rw [hb] at hi0; simp only [List.getElem?_cons_zero, Option.some.injEq] at hi0
      rw [hb, hp, List.drop_succ_cons, List.drop_zero] at hdrop
      rw [hi0, hdrop]; rfl

theorem enter_noPhis {structs : List (String × List Fe.Sonatina.Ty)} {env : HEnv} {prev : Option Nat} {b : HBlock}
    (hp : b.phis = []) : Fe.Sonatina.H.enter structs env prev b = some env := by
  simp [Fe.Sonatina.H.enter, hp, bindVals]

theorem block?_head {f : HFunc} {e : HBlock} (h : f.blocks.head? = some e) : f.block? e.id = some e := by
  obtain ⟨name, params, rets, blocks⟩ := f
  cases blocks with
  | nil => cases h
  | cons e' bs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simp [HFunc.block?]

/-- A callee's return, by the induction's hypothesis for its run: what C1's soundness needs (`CalleeRet`). -/
theorem calleeRet {S : HSection} {g : String} {vs vals : List Fe.Sonatina.H.Val} {hs hs' : Fe.Sonatina.H.State}
    {G : W} {s : InterpState} {w : World} (hall : checkFns P S.module fns = true)
    (ih : FuncMotive P S fns regionLen creations I g vs hs (.ret vals hs')) (hrel : StRel G s w hs) :
    CalleeRet P (specHost regionLen creations) I fns g vs G s w vals hs' := by
  intro r' hrec
  obtain ⟨sh, hsh⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall r' (recOf_mem hrec))
  have F := shapeFacts hsh
  obtain ⟨func, hfunc, hbody⟩ := F.body
  obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hbody
  exact ⟨sh.fid, func, owner, proj, dimpl, res, sh.body, F.fid, hfunc, hk, fun argv effects rest hargs =>
    (ih r' sh G s w argv effects rest hsh (recOf_symbol hrec).symm hargs hrel).1 vals hs' rfl⟩

/-- A callee's halt, by the induction's hypothesis for its run (`CalleeHalt`). -/
theorem calleeHalt {S : HSection} {g : String} {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State}
    {o : Fe.Sonatina.H.Outcome} {G : W} {s : InterpState} {w : World} (hall : checkFns P S.module fns = true)
    (ih : FuncMotive P S fns regionLen creations I g vs hs (.halt o)) (hrel : StRel G s w hs) :
    CalleeHalt P (specHost regionLen creations) I fns g vs G s w o := by
  intro r' hrec
  obtain ⟨sh, hsh⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall r' (recOf_mem hrec))
  have F := shapeFacts hsh
  obtain ⟨func, hfunc, hbody⟩ := F.body
  obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hbody
  exact ⟨sh.fid, func, owner, proj, dimpl, res, sh.body, F.fid, hfunc, hk, fun argv effects rest hargs hq =>
    (ih r' sh G s w argv effects rest hsh (recOf_symbol hrec).symm hargs hrel).2 o rfl hq⟩

/-- **`funcSim`, by mutual induction on H's derivations**: a run of a function `checkFn` accepts, a run of its blocks
    from its prologue or its one block, and a run of that block's statements from a statement boundary, each give the
    spec's steps (`FuncMotive`, `BlocksMotive`, `BodyMotive`), every record of `fns` accepted with `fns` (`checkFns`).
    A call's callee runs in a part of the caller's derivation, so its hypothesis is the induction's, whatever calls
    whom among `fns`. -/
theorem funcSim_all {P : Program} {fns : List FnRec} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {S : HSection} {g : String} {vs : List Fe.Sonatina.H.Val} {st : Fe.Sonatina.H.State}
    {out : FOut} (hall : checkFns P S.module fns = true) (h : ExecFunc S I g vs st out) :
    FuncMotive P S fns regionLen creations I g vs st out := by
  refine ExecFunc.rec
    (motive_1 := fun env stmts hs o _ => BodyMotive S.module.structs P fns regionLen creations I env stmts hs o)
    (motive_2 := fun f env prev id hs o _ => BlocksMotive P S fns regionLen creations I f env prev id hs o)
    (motive_3 := fun g vs hs o _ => FuncMotive P S fns regionLen creations I g vs hs o)
    ?nil ?step ?exit ?ub ?alloca ?objAlloc ?malloc ?exhausted ?call ?callHalt ?goto ?ret ?halt ?bodyHalt ?mk h
  case nil =>
    intro env hs
    refine ⟨fun _ => rfl, ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hl hok hal htail hsp2 hb hbi hrel _
    cases head with
    | div hd => cases hst
    | op2 h2 => cases hst
    | slot2 s2 => cases hst
    | obj2 o2 => cases hst
    | split2 sp2 => cases hst
    | nil =>
      cases tail with
      | some stg =>
        have hne := stg.tailInsts_ne_nil
        simp only [tailInsts] at hst
        cases hfm : segs.flatMap (·.2) ++ stg.tailInsts with
        | nil => exact absurd (List.append_eq_nil_iff.mp hfm).2 hne
        | cons _ _ => rw [hfm] at hst; cases hst
      | none =>
        simp only [tailInsts, List.append_nil] at hst
        exact BodyPost.ofSim (segs0_run (segs_nil hst) hok hal hb hbi hrel)
  case step =>
    intro env env' i is hs hs' vals o hi hbv _ ih
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hl hok hal htail hsp2 hb hbi hrel hq
    refine body_split_cont hst hl hok hal htail hsp2 hb hbi hrel
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv))
      (fun sp2 hh heqi his hval hinv hat hrel' => by
        obtain ⟨-, hcc⟩ := HeadSplit2.step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel'
          (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv)
        obtain ⟨hr1, hinv1', hg1, hnr1, hnh1⟩ := hcc env' hs' rfl
        exact ⟨ih.1 his, hr1, hinv1', hg1, hnr1, hnh1⟩)
      (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁ (.step hi hbv))
      (fun h1 hinv₁ _ hrel₁ => stmt2_step1 h1 hinv₁ hrel₁ hi hbv)
      (fun stg hh ht ht2 hfm heqi his G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
        have hokS := (htail stg ht).1
        have hsp := splitTail_step (host := specHost regionLen creations) (rest := rest) hokS ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.step (S := S) (I := I) hi hbv)
        obtain ⟨-, hcc⟩ := hsp
        obtain ⟨hr1, hinv1', hg1, hnr1, hnh1⟩ := hcc env' hs' rfl
        exact ⟨ih.1 his, hinv1', hr1, hg1, hnr1, hnh1⟩)
      (fun stg i2 hh ht hi2 hfm heqi his G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
        have hokS := (htail stg ht).1
        rw [heqi] at hi hbv
        exact splitCheckIndex2_step1 hokS hi2 hinv₁ hi hbv) ih hq
  case exit =>
    intro env i is hs e hi
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hl hok hal htail hsp2 hb hbi hrel _
    exact body_split_halt hst hl hok hal htail hsp2 hb hbi hrel
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi))
      (fun sp2 hh heqi hval hinv hat hrel' =>
        (HeadSplit2.step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel'
          (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi)).1 _ rfl)
      (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁ (.exit hi))
      (fun h1 hinv₁ hrel₁ => stmt2_noHalt h1 hinv₁ hrel₁ (.exit hi))
      (fun stg hh ht ht2 heqi G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ =>
        (splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.exit (S := S) (I := I) hi)).1 _ rfl)
      (fun stg i2 hh ht hi2 heqi G₁ s₁ w₁ fr₁ _ _ _ => by
        obtain ⟨_, _, cop', lhs', rhs', htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hi
        simp only [Fe.Sonatina.H.stepInst] at hi
        rcases he1 : evalOp env lhs' with _ | v1
        · rw [he1] at hi; simp at hi
        · rw [he1] at hi
          by_cases hs1 : v1.isScalar
          · simp only [hs1, ↓reduceIte] at hi
            rcases he2 : evalOp env rhs' with _ | v2
            · rw [he2] at hi; simp at hi
            · rw [he2] at hi
              by_cases hs2 : v2.isScalar
              · simp only [hs2, ↓reduceIte] at hi
                by_cases hbits : v1.bits = v2.bits <;> simp [hbits] at hi
              · simp [hs2] at hi
          · simp [hs1] at hi)
  case ub =>
    intro env i is hs hi
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hl hok hal htail hsp2 hb hbi hrel _
    exact body_split_halt hst hl hok hal htail hsp2 hb hbi hrel
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi))
      (fun sp2 hh heqi hval hinv hat hrel' =>
        (HeadSplit2.step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel'
          (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi)).1 _ rfl)
      (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁ (.ub hi))
      (fun h1 hinv₁ hrel₁ => stmt2_noHalt h1 hinv₁ hrel₁ (.ub hi))
      (fun stg hh ht ht2 heqi G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ =>
        (splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.ub (S := S) (I := I) hi)).1 _ rfl)
      (fun stg i2 hh ht hi2 heqi G₁ s₁ w₁ fr₁ _ _ _ => by
        obtain ⟨_, _, cop', lhs', rhs', htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hi
        simp only [Fe.Sonatina.H.stepInst] at hi
        rcases he1 : evalOp env lhs' with _ | v1
        · rw [he1] at hi; simp at hi
        · rw [he1] at hi
          by_cases hs1 : v1.isScalar
          · simp only [hs1, ↓reduceIte] at hi
            rcases he2 : evalOp env rhs' with _ | v2
            · rw [he2] at hi; simp at hi
            · rw [he2] at hi
              by_cases hs2 : v2.isScalar
              · simp only [hs2, ↓reduceIte] at hi
                by_cases hbits : v1.bits = v2.bits <;> simp [hbits] at hi
              · simp [hs2] at hi
          · simp [hs1] at hi)
  case alloca =>
    intro env env' i is hs ty n addr fresh o hsi hn ha hf hbv _ ih
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hl hok hal htail hsp2 hb hbi hrel hq
    refine body_split_cont hst hl hok hal htail hsp2 hb hbi hrel
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.alloca (S := S) (I := I) hsi hn ha hf hbv))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.alloca (S := S) (I := I) hsi hn ha hf hbv))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.alloca (S := S) (I := I) hsi hn ha hf hbv))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.alloca (S := S) (I := I) hsi hn ha hf hbv))
      (fun sp2 _ heqi _ _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁ (.alloca hsi hn ha hf hbv))
      (fun h1 _ _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg hh ht ht2 hfm heqi his G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
        obtain ⟨-, hcc⟩ := splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.alloca (S := S) (I := I) hsi hn ha hf hbv)
        obtain ⟨hr1, hinv1', hg1, hnr1, hnh1⟩ := hcc env' (hs.alloc .alloca n addr fresh) rfl
        exact ⟨ih.1 his, hinv1', hr1, hg1, hnr1, hnh1⟩)
      (fun stg i2 _ ht hi2 _ heqi _ _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi) ih hq
  case objAlloc =>
    intro env env' i is hs ty n addr fresh o hsi hn ha hf hbv _ ih
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hl hok hal htail hsp2 hb hbi hrel hq
    refine body_split_cont hst hl hok hal htail hsp2 hb hbi hrel
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.objAlloc (S := S) (I := I) hsi hn ha hf hbv))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.objAlloc (S := S) (I := I) hsi hn ha hf hbv))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.objAlloc (S := S) (I := I) hsi hn ha hf hbv))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.objAlloc (S := S) (I := I) hsi hn ha hf hbv))
      (fun sp2 _ heqi _ _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁ (.objAlloc hsi hn ha hf hbv))
      (fun h1 _ _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg hh ht ht2 hfm heqi his G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
        obtain ⟨-, hcc⟩ := splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.objAlloc (S := S) (I := I) hsi hn ha hf hbv)
        obtain ⟨hr1, hinv1', hg1, hnr1, hnh1⟩ := hcc env' (hs.allocObj n addr fresh) rfl
        exact ⟨ih.1 his, hinv1', hr1, hg1, hnr1, hnh1⟩)
      (fun stg i2 _ ht hi2 _ heqi _ _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi) ih hq
  case malloc =>
    intro env env' i is hs op v addr fresh o hsi hv hsc hbud ha hf hbv _ ih
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hl hok hal htail hsp2 hb hbi hrel hq
    refine body_split_cont hst hl hok hal htail hsp2 hb hbi hrel
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.malloc (S := S) (I := I) hsi hv hsc hbud ha hf hbv))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.malloc (S := S) (I := I) hsi hv hsc hbud ha hf hbv))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.malloc (S := S) (I := I) hsi hv hsc hbud ha hf hbv))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.malloc (S := S) (I := I) hsi hv hsc hbud ha hf hbv))
      (fun sp2 _ heqi _ _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁ (.malloc hsi hv hsc hbud ha hf hbv))
      (fun h1 _ _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg hh ht ht2 hfm heqi his G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ => by
        obtain ⟨-, hcc⟩ := splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.malloc (S := S) (I := I) hsi hv hsc hbud ha hf hbv)
        obtain ⟨hr1, hinv1', hg1, hnr1, hnh1⟩ := hcc env'
          { hs.alloc .malloc (hs.word v) addr fresh with
            heapReq := hs.heapReq + Fe.Sonatina.H.align32 (hs.word v) } rfl
        exact ⟨ih.1 his, hinv1', hr1, hg1, hnr1, hnh1⟩)
      (fun stg i2 _ ht hi2 _ heqi _ _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi) ih hq
  case exhausted =>
    intro env i is hs op v hsi hv hsc hbud
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hl hok hal htail hsp2 hb hbi hrel _
    exact body_split_halt hst hl hok hal htail hsp2 hb hbi hrel
      (fun hd hh heqi => by
        subst hh
        exact headDiv_step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exhausted (S := S) (I := I) hsi hv hsc hbud))
      (fun h2 hh heqi => by
        subst hh
        exact HeadOp2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exhausted (S := S) (I := I) hsi hv hsc hbud))
      (fun s2 hh heqi => by
        subst hh
        exact HeadSlot2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exhausted (S := S) (I := I) hsi hv hsc hbud))
      (fun o2 hh heqi => by
        subst hh
        exact HeadObj2.step hbi.1 hbi.2.2.1 hbi.2.2.2 hrel
          (by rw [← heqi]; exact InstRun.exhausted (S := S) (I := I) hsi hv hsc hbud))
      (fun sp2 _ heqi _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun h1 hinv₁ hat hrel₁ => stmt1_sound h1 hinv₁ hat hrel₁ (InstRun.exhausted (S := S) hsi hv hsc hbud))
      (fun h1 _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg hh ht ht2 heqi G₁ s₁ w₁ fr₁ hinv₁ hat₁ hrel₁ =>
        (splitTail_step (host := specHost regionLen creations) (rest := rest) (htail stg ht).1 ht2 hinv₁ hat₁ hrel₁
          (by rw [← heqi]; exact InstRun.exhausted (S := S) (I := I) hsi hv hsc hbud)).1 _ rfl)
      (fun stg i2 _ ht hi2 heqi _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi)
  case call =>
    intro env env' i is hs hs' callee args vs vals o hsi ha _ hbv _ ihc ih
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hl hok hal htail hsp2 hb hbi hrel hq
    refine body_split_cont hst hl hok hal htail hsp2 hb hbi hrel
      (fun hd _ heqi => by rw [heqi] at hsi; simp [HeadDiv.inst] at hsi)
      (fun h2 _ heqi => by rw [heqi] at hsi; simp [HeadOp2.inst] at hsi)
      (fun s2 _ heqi => by rw [heqi] at hsi; cases hsk : s2.kind <;> simp [HeadSlot2.inst, hsk] at hsi)
      (fun o2 _ heqi => by rw [heqi] at hsi; simp [HeadObj2.inst] at hsi)
      (fun sp2 _ heqi _ _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun h1 hinv₁ hat hrel₁ => call_sound (stmt1_call h1 hsi) hinv₁ hat hsi ha (calleeRet hall ihc hrel₁) hbv)
      (fun h1 _ _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg _ _ _ _ heqi _ _ _ _ _ _ _ _ => by
        rw [heqi] at hsi
        rcases stg with ⟨_, _, _, _, _, _, _, k, _, _, _⟩
        cases k <;> simp [SplitStage.tailInst] at hsi)
      (fun stg i2 _ ht hi2 _ heqi _ _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi) ih hq
  case callHalt =>
    intro env i is hs callee args vs o hsi ha _ ihc
    refine ⟨fun h => (by cases h), ?_⟩
    intro b r blk head segs tail a a' base G s w fr rest hst hl hok hal htail hsp2 hb hbi hrel hq
    exact body_split_halt hst hl hok hal htail hsp2 hb hbi hrel
      (fun hd _ heqi => by rw [heqi] at hsi; simp [HeadDiv.inst] at hsi)
      (fun h2 _ heqi => by rw [heqi] at hsi; simp [HeadOp2.inst] at hsi)
      (fun s2 _ heqi => by rw [heqi] at hsi; cases hsk : s2.kind <;> simp [HeadSlot2.inst, hsk] at hsi)
      (fun o2 _ heqi => by rw [heqi] at hsi; simp [HeadObj2.inst] at hsi)
      (fun sp2 _ heqi _ _ _ _ => by rw [heqi] at hsi; simp [HeadSplit2.inst] at hsi)
      (fun h1 hinv₁ hat hrel₁ => callHalt_sound (stmt1_call h1 hsi) hinv₁ hat hsi ha (calleeHalt hall ihc hrel₁)
        (hq _ rfl))
      (fun h1 _ _ => by rcases stmt2_i1_pure h1 with ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, heqi⟩ | ⟨_, _, _, _, _, heqi⟩ <;> (rw [heqi] at hsi; simp at hsi))
      (fun stg _ _ _ heqi _ _ _ _ _ _ _ => by
        rw [heqi] at hsi
        rcases stg with ⟨_, _, _, _, _, _, _, k, _, _, _⟩
        cases k <;> simp [SplitStage.tailInst] at hsi)
      (fun stg i2 _ ht hi2 heqi _ _ _ _ _ _ _ => by
        obtain ⟨_, _, _, _, _, htiEq⟩ := splitCheckIndex2_i1_cmp (htail stg ht).1 hi2
        rw [heqi, htiEq] at hsi; simp at hsi)
  case goto =>
    intro f env env₁ env₂ prev id dest hs hs₂ blk o hb he hbody ht hr ihb ihr r sh base G s w fr rest hsh hf hpre
      hrel
    have F := shapeFacts hsh
    subst hf
    rcases hpre with ⟨rfl, hentry, hst0, hinv⟩ | ⟨cs, hcs, rfl, hblk, hst0, hinv⟩ |
        ⟨cs, hcs, hcc⟩ | ⟨cs, hcs, hdm⟩ | ⟨hk, hlook, hx⟩
    · rw [block?_head F.pro] at hb
      cases hb
      rw [enter_noPhis F.proPhis] at he
      cases he
      obtain ⟨env', hs', hout, hag, hw, hh, hsz, hbl⟩ := deadObjsIn_run F.proBody hbody
      cases hout
      obtain ⟨b0, hb0, hn0, hterm, hb0p, -, hle⟩ := F.b0
      rw [hterm] at ht
      simp only [stepTerm, TRes.goto.injEq] at ht
      subst ht
      have hrel' : StRel G s w hs₂ := hrel.keepBlocks hw hh hsz hbl
      exact ihr r sh base G s w fr rest hsh rfl
        (.inr (.inl ⟨b0, hb0, rfl, hentry.trans hn0.symm, hst0, fun env₁ he₁ => by
          rw [enter_noPhis hb0p] at he₁
          cases he₁
          exact (hinv.bindDead fun k hk => hag k (deadObjsIn_params F.proBody k hk)).weaken hle⟩)) hrel'
    · have CF := F.chains cs hcs
      rw [CF.entryBU] at hb
      cases hb
      have hInv1 := hinv env₁ he
      cases hstgs : cs.stages with
      | nil =>
        have hlink := CF.linked; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨hu_eq, hbU_eq, hto, hb_eq, -, hts, htok⟩ := hlink
        rw [hbU_eq] at ht
        obtain ⟨hmap, hlen, hflat⟩ := segsOf_spec hts
        have hflat' : cs.entryBU.body = cs.tailSegs.flatMap (·.2) := by
          simpa [← hto, ← hbU_eq] using hflat
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          exact CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN .nil cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by simpa [tailInsts] using hflat') hlen htok hal (fun _ h => by cases h)
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [← hb_eq]; exact hInv1) hrel (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        obtain ⟨h1, h2, h3⟩ := stepTerm_goto ht
        have heq_len : fr'.stmt = cs.blkN.statements.size := by
          have hst_len := CF.stmtList_eq
          rw [carried_eq h1 h2 h3] at hst_len
          have hlen_stmt := congrArg List.length hst_len
          simp only [ChainSh.stmtList, Array.length_toList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, hstgs] at hlen_stmt
          rw [hst₁, hst0]; simpa [segsStepCount, stageStmtCount] using hlen_stmt
        have hat : AtTerm fr' cs.blkN := ⟨hinv'.body ▸ hinv'.flags, hinv'.body ▸ hb'.symm ▸ hblk ▸ CF.blkN,
          Array.getElem?_eq_none (Nat.le_of_eq heq_len.symm), hinv'.work⟩
        obtain ⟨ct, hct, fr'', hdu, hblk'', hst'', hstep, hinvT⟩ :=
          chain_term_goto (host := specHost regionLen creations) (rest := rest) (w := w')
            (F.terms cs hcs) (fun ct hct => ⟨(F.chains ct hct).blkN, (F.chains ct hct).phisOk⟩) hat hinv' ht
        subst hdu
        obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr'' rest hsh rfl
          (.inr (.inl ⟨ct, hct, rfl, hblk'', hst'', fun env₁ h => hinvT S.module.structs env₁ (by rw [← hu_eq]; exact h)⟩)) hrel'
        refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
        · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
          exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk' hG.2.2.2.1, hsteps.trans (.step hstep hsteps'),
            hatr, hv, hrel''⟩
        · obtain ⟨e, ⟨m, s'', w'', hst''', hx⟩, hm⟩ := hhalt out heq hq
          exact ⟨e, ⟨m, s'', w'', hsteps.trans (.step hstep hst'''), hx⟩, hm⟩
      | cons stg suf' =>
        have hlink := CF.linked; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨hu_eq, hbU_eq, hpos_eq, hb_eq, -, hlen, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          hbUNext, hphis', hnh, hmid, hlink'⟩ := hlink
        have hbU_body : stg.bU.body = stg.preSegs.flatMap (·.2) ++ stg.tailInsts := by
          rw [← hdrop, hpos_eq]; simp
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          apply CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs .nil]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          rw [hst0]
          apply CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN .nil stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by rw [hbU_eq] at hbU_body; simpa [tailInsts] using hbU_body) hlen hpreOk hal htail
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [hb_eq]; exact hInv1) hrel (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel', hspTgt⟩ := hpost
        obtain ⟨hat₁, hgt, -, -⟩ := hspTgt stg rfl
        have htgt := hgt dest (by rw [hbU_eq]; exact ht)
        rcases htgt with ⟨hk', hlook, hx⟩ | hm
        · obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl
            (.inr (.inr (.inr (.inr ⟨hk', hlook, hx⟩)))) hrel'
          refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
          · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
            exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
          · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
            exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
        · cases hkS : stg.kind with
          | checkedArith | checkIndex =>
            simp only [hkS] at hm
            obtain ⟨rfl, fr₂, hsteps₂, hb₂, hn₂, hinv₂⟩ := hm
            have hnh' : stg.nextPos = 0 := by simpa [SplitStage.nextHeadInst?, hkS] using hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr₂ rest hsh rfl
              (.inr (.inr (.inl ⟨cs, hcs, [stg], suf', none, stg.nextU, bUNext, stg.nextPos,
                stg.postExit, remSts, by simpa using hstgs.symm, hlink', rfl, hb₂.trans (hb'.trans hblk), hphis',
                by rw [hn₂, hst₁, segsStepCount, hst0]; simp [stageStmtCount], hnh', hinv₂⟩))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1,
                (hsteps.trans hsteps₂).trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', (hsteps.trans hsteps₂).trans hst''', hx'⟩, hm⟩
          | divRem =>
            simp only [hkS] at hm
            obtain ⟨hd', rfl, hu_eq, hst_eq, hpe_eq, hpo_eq, hnh_inst, hinv_pre, hval'⟩ := hm
            simp only [hnh_inst] at hnh
            obtain ⟨hb0, hnp1⟩ := hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl
              (.inr (.inr (.inl ⟨cs, hcs, [stg], suf', some hd', stg.nextU, bUNext, stg.nextPos,
                stg.postExit, remSts, by simpa using hstgs.symm, hlink', rfl, hb'.trans hblk, hphis',
                by rw [hst₁, segsStepCount, hst0]; simp [stageStmtCount],
                hnp1, hu_eq, hpo_eq, hpe_eq ▸ hinv', hval', hst_eq ▸ hat₁, hb0⟩))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
          | divChecked =>
            simp only [hkS] at hm
            obtain ⟨dm, rfl, hmu, hbm, hnu, hst_eq, hpe_eq, hpo_eq, hinv_pre, hval'⟩ := hm
            have hbMid : sh.f.block? dm.midU = some dm.bMid := by simpa [hkS, hmu, hbm] using hmid
            have hnp0 : stg.nextPos = 0 := by simpa [SplitStage.nextHeadInst?, hkS] using hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl
              (.inr (.inr (.inr (.inl ⟨cs, hcs, [], stg, suf', dm, remSts, bUNext, by simpa using hstgs.symm,
                ⟨rfl, rfl, rfl, rfl, hu_eq ▸ hbU_eq ▸ CF.entryBU, hlen, hpreOk, hdrop, hspOk, remSts, bUNext,
                  rfl, hbUNext, hphis', hnh, hmid, hlink'⟩,
                rfl, hbMid, hnu, hst_eq, hpe_eq, hpo_eq, hnp0, hphis', hbUNext,
                hb'.trans hblk, by rw [hst₁, segsStepCount, hst0]; simp [stageStmtCount],
                hst_eq ▸ hat₁, hpe_eq ▸ hinv', hval'⟩)))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
    · -- ChainCont (case 3): identical to ChainEntry except bU.phis = []
      obtain ⟨pre, suf, hd, u, bU, pos, a, sts, hpp, hlink, rfl, hblk, hphis, hst0, hhd⟩ := hcc
      have CF := F.chains cs hcs
      rw [hlink.block?] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      have hlink0 := hlink
      cases suf with
      | nil =>
        obtain ⟨rfl, rfl, rfl, rfl, _, hts, htok⟩ := hlink
        obtain ⟨hmap, hlen, hflat⟩ := segsOf_spec hts
        have hbody_eq := chain_nil_body_eq (hd := hd) hflat
          (fun h => by rw [h] at hhd; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv S.module.structs P sh.body r cs.blkN G s base fr env cs.tailBase (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          exact CF.sts_drop hpp hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hlen htok hal (fun _ h => by cases h)
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        obtain ⟨h1, h2, h3⟩ := stepTerm_goto ht
        have heq_len : fr'.stmt = cs.blkN.statements.size := by
          have hst_len := CF.stmtList_eq
          rw [carried_eq h1 h2 h3] at hst_len
          have hlen_stmt := congrArg List.length hst_len
          simp only [ChainSh.stmtList, Array.length_toList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, ← hpp] at hlen_stmt
          have hst_sum : fr.stmt + segsStepCount cs.tailSegs (BodyHead.ofDiv hd) = stageStmtCount pre + cs.tailSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [hst₁, hst_sum]
          simpa [stageStmtCount] using hlen_stmt
        have hat : AtTerm fr' cs.blkN := ⟨hinv'.body ▸ hinv'.flags, hinv'.body ▸ hb'.symm ▸ hblk ▸ CF.blkN,
          Array.getElem?_eq_none (Nat.le_of_eq heq_len.symm), hinv'.work⟩
        obtain ⟨ct, hct, fr'', hdu, hblk'', hst'', hstep, hinvT⟩ :=
          chain_term_goto (host := specHost regionLen creations) (rest := rest) (w := w')
            (F.terms cs hcs) (fun ct hct => ⟨(F.chains ct hct).blkN, (F.chains ct hct).phisOk⟩) hat hinv' ht
        subst hdu
        obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr'' rest hsh rfl
          (.inr (.inl ⟨ct, hct, rfl, hblk'', hst'', hinvT S.module.structs⟩)) hrel'
        refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
        · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
          exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk' hG.2.2.2.1, hsteps.trans (.step hstep hsteps'),
            hatr, hv, hrel''⟩
        · obtain ⟨e, ⟨m, s'', w'', hst''', hx⟩, hm⟩ := hhalt out heq hq
          exact ⟨e, ⟨m, s'', w'', hsteps.trans (.step hstep hst'''), hx⟩, hm⟩
      | cons stg suf' =>
        obtain ⟨rfl, rfl, hpos_eq, rfl, hfb, hlen, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          hbUNext, hphis', hnh, hmid, hlink'⟩ := hlink
        have hbody_eq := chain_cons_body_eq (hd := hd) hdrop
          (fun h => by rw [h] at hhd; rw [hpos_eq]; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨by rw [hpos_eq]; exact hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv S.module.structs P sh.body r cs.blkN G s base fr env stg.base (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          apply CF.sts_drop hpp hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd)]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          have : fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd) = stageStmtCount pre + stg.preSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [this]
          apply CF.sts_drop hpp hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hlen hpreOk hal htail
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel', hspTgt⟩ := hpost
        obtain ⟨hat₁, hgt, -, -⟩ := hspTgt stg rfl
        have htgt := hgt dest ht
        have hst₁' : fr'.stmt = stageStmtCount pre + stg.preSegs.length := by
          cases hd <;> simp [segsStepCount] at hst0 hst₁ <;> omega
        rcases htgt with ⟨hk', hlook, hx⟩ | hm
        · obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl
            (.inr (.inr (.inr (.inr ⟨hk', hlook, hx⟩)))) hrel'
          refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
          · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
            exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
          · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
            exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
        · cases hkS : stg.kind with
          | checkedArith | checkIndex =>
            simp only [hkS] at hm
            obtain ⟨rfl, fr₂, hsteps₂, hb₂, hn₂, hinv₂⟩ := hm
            have hnh' : stg.nextPos = 0 := by simpa [SplitStage.nextHeadInst?, hkS] using hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr₂ rest hsh rfl
              (.inr (.inr (.inl ⟨cs, hcs, pre ++ [stg], suf', none, stg.nextU, bUNext, stg.nextPos,
                stg.postExit, remSts, by simpa using hpp, hlink', rfl, hb₂.trans (hb'.trans hblk), hphis',
                by rw [hn₂, hst₁', stageStmtCount_snoc]; simp [Nat.add_assoc], hnh', hinv₂⟩))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1,
                (hsteps.trans hsteps₂).trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', (hsteps.trans hsteps₂).trans hst''', hx'⟩, hm⟩
          | divRem =>
            simp only [hkS] at hm
            obtain ⟨hd', rfl, hu_eq, hst_eq, hpe_eq, hpo_eq, hnh_inst, hinv_pre, hval'⟩ := hm
            simp only [hnh_inst] at hnh
            obtain ⟨hb0, hnp1⟩ := hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl
              (.inr (.inr (.inl ⟨cs, hcs, pre ++ [stg], suf', some hd', stg.nextU, bUNext, stg.nextPos,
                stg.postExit, remSts, by simpa using hpp, hlink', rfl, hb'.trans hblk, hphis',
                by rw [hst₁', stageStmtCount_snoc]; simp [Nat.add_assoc],
                hnp1, hu_eq, hpo_eq, hpe_eq ▸ hinv', hval', hst_eq ▸ hat₁, hb0⟩))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
          | divChecked =>
            simp only [hkS] at hm
            obtain ⟨dm, rfl, hmu, hbm, hnu, hst_eq, hpe_eq, hpo_eq, hinv_pre, hval'⟩ := hm
            have hbMid : sh.f.block? dm.midU = some dm.bMid := by simpa [hkS, hmu, hbm] using hmid
            have hnp0 : stg.nextPos = 0 := by simpa [SplitStage.nextHeadInst?, hkS] using hnh
            obtain ⟨hret, hhalt⟩ := ihr r sh base G' s' w' fr' rest hsh rfl
              (.inr (.inr (.inr (.inl ⟨cs, hcs, pre, stg, suf', dm, remSts, bUNext, hpp,
                ⟨rfl, rfl, rfl, rfl, hfb, hlen, hpreOk, hdrop, hspOk, remSts, bUNext,
                  rfl, hbUNext, hphis', hnh, hmid, hlink'⟩,
                rfl, hbMid, hnu, hst_eq, hpe_eq, hpo_eq, hnp0, hphis', hbUNext,
                hb'.trans hblk, hst₁', hst_eq ▸ hat₁, hpe_eq ▸ hinv', hval'⟩)))) hrel'
            refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
            · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk'', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
              exact ⟨v, G'', s'', w'', fr'', W.le_trans hG hG', hsp', hk.trans hk'' hG.2.2.2.1, hsteps.trans hsteps', hatr, hv, hrel''⟩
            · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
              exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
    · -- DivMidAt (case 4)
      obtain ⟨pre, stg, suf, dm, remSts, bUNext, hpp, hlink, rfl, hbMid, hnu, hst_eq, hpe_eq, hpo_eq,
        hnp0, hphis, hbUNext, hblk, hfr_stmt, hat, hinv, hval⟩ := hdm
      rw [hbMid] at hb; cases hb
      have hmPhis : dm.bMid.phis = [] := divMid_phis hval
      rw [enter_noPhis hmPhis] at he; cases he
      obtain ⟨_, hcont⟩ := divMid_step hinv hval hat hrel hbody
      obtain ⟨hrel₂, hgt, -, -⟩ := hcont env₂ hs₂ rfl
      rcases hgt dest ht with ⟨rfl, hx⟩ | ⟨rfl, fr', hsteps, hb', hn', hinv'⟩
      · have hpan := divMid_panic hval
        exact ihr r sh base G s w fr rest hsh rfl (.inr (.inr (.inr (.inr ⟨.panic 0x11, hpan, hx⟩)))) hrel₂
      · obtain ⟨_, _, _, _, _, _, _, _, _, remSts', bUNext', hsts', hbUNext', hphis', _, _, hlink'⟩ := hlink
        rw [hbUNext] at hbUNext'; cases hbUNext'
        obtain ⟨hret, hhalt⟩ := ihr r sh base G s w fr' rest hsh rfl
          (.inr (.inr (.inl ⟨cs, hcs, pre ++ [stg], suf, none, stg.nextU, bUNext, stg.nextPos, stg.postExit,
            remSts', by simpa using hpp, hlink', hnu, hb'.trans hblk, hphis,
            by simp [hn', hfr_stmt, stageStmtCount_snoc, Nat.add_assoc], hnp0, hpo_eq ▸ hinv'⟩))) hrel₂
        refine ⟨fun vals hs'' heq => ?_, fun out heq hq => ?_⟩
        · obtain ⟨v, G'', s'', w'', fr'', hG', hsp', hk', hsteps', hatr, hv, hrel''⟩ := hret vals hs'' heq
          exact ⟨v, G'', s'', w'', fr'', hG', hsp', hk', hsteps.trans hsteps', hatr, hv, hrel''⟩
        · obtain ⟨e, ⟨m, s'', w'', hst''', hx'⟩, hm⟩ := hhalt out heq hq
          exact ⟨e, ⟨m, s'', w'', hsteps.trans hst''', hx'⟩, hm⟩
    · -- Helper block (case 5)
      obtain ⟨bH, hbH, hphis, hbody_nil, hterm⟩ := helpersOk_lookup F.helpers hlook
      rw [hbH] at hb; cases hb
      exact absurd ht ((helperTerm_noGoto (I := I) (env := env₂) (hs := hs₂) hterm).1 dest)
  case ret =>
    intro f env env₁ env₂ prev id hs hs₂ blk vals hb he hbody ht ihb r sh base G s w fr rest hsh hf hpre hrel
    have F := shapeFacts hsh
    subst hf
    refine ⟨fun vals' hs' heq => ?_, fun out heq _ => (by cases heq)⟩
    cases heq
    rcases hpre with ⟨rfl, -, -, -⟩ | ⟨cs, hcs, rfl, hblk, hst0, hinv⟩ |
        ⟨cs, hcs, hcc⟩ | ⟨cs, hcs, hdm⟩ | ⟨hk, hlook, hx⟩
    · rw [block?_head F.pro] at hb; cases hb
      obtain ⟨b0, -, -, hterm, -⟩ := F.b0
      rw [hterm] at ht; simp [stepTerm] at ht
    · have CF := F.chains cs hcs
      rw [CF.entryBU] at hb; cases hb
      have hInv1 := hinv env₁ he
      cases hstgs : cs.stages with
      | nil =>
        have hlink := CF.linked; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hto, hb_eq, -, hts, htok⟩ := hlink
        rw [hbU_eq] at ht
        obtain ⟨hmap, hlen, hflat⟩ := segsOf_spec hts
        have hflat' : cs.entryBU.body = cs.tailSegs.flatMap (·.2) := by
          simpa [← hto, ← hbU_eq] using hflat
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          exact CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN .nil cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by simpa [tailInsts] using hflat') hlen htok hal (fun _ h => by cases h)
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [← hb_eq]; exact hInv1) hrel (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        obtain ⟨ops, hU⟩ := stepTerm_ret ht
        have heq_len : fr'.stmt = cs.blkN.statements.size := by
          have hst_len := CF.stmtList_eq
          rw [carried_eq (by rw [hU]; intro _ _ h; cases h) (by rw [hU]; intro _ _ h; cases h)
            (by rw [hU]; intro _ h; cases h)] at hst_len
          have hlen_stmt := congrArg List.length hst_len
          simp only [ChainSh.stmtList, Array.length_toList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, hstgs] at hlen_stmt
          rw [hst₁, hst0]; simpa [segsStepCount, stageStmtCount] using hlen_stmt
        have hat : AtTerm fr' cs.blkN := ⟨hinv'.body ▸ hinv'.flags, hinv'.body ▸ hb'.symm ▸ hblk ▸ CF.blkN,
          Array.getElem?_eq_none (Nat.le_of_eq heq_len.symm), hinv'.work⟩
        obtain ⟨v, hret, hv⟩ := term_sound (chain_term_ret (F.terms cs hcs) ht) hinv'
          (by rw [hb', hblk]; exact CF.blkN) hat.stmt ht
        exact ⟨v, G', s', w', fr', hG, Nat.le_zero.mp (F.spentZero cs hcs ▸ hinv'.spent), hk, hsteps, hret, hv, hrel'⟩
      | cons stg suf' =>
        have hlink := CF.linked; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hpos_eq, hb_eq, -, hlen, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbU_body : stg.bU.body = stg.preSegs.flatMap (·.2) ++ stg.tailInsts := by
          rw [← hdrop, hpos_eq]; simp
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          apply CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs .nil]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          rw [hst0]
          apply CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN .nil stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by rw [hbU_eq] at hbU_body; simpa [tailInsts] using hbU_body) hlen hpreOk hal htail
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [hb_eq]; exact hInv1) hrel (fun _ h => by cases h)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hspTgt⟩ := hpost
        exact absurd (by rw [hbU_eq]; exact ht) ((hspTgt stg rfl).2.2.1 vals)
    · obtain ⟨pre, suf, hd, u, bU, pos, a, sts, hpp, hlink, rfl, hblk, hphis, hst0, hhd⟩ := hcc
      have CF := F.chains cs hcs
      rw [hlink.block?] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      have hlink0 := hlink
      cases suf with
      | nil =>
        obtain ⟨rfl, rfl, rfl, rfl, -, hts, htok⟩ := hlink
        obtain ⟨hmap, hlen, hflat⟩ := segsOf_spec hts
        have hbody_eq := chain_nil_body_eq (hd := hd) hflat
          (fun h => by rw [h] at hhd; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv S.module.structs P sh.body r cs.blkN G s base fr env cs.tailBase (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          exact CF.sts_drop hpp hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hlen htok hal (fun _ h => by cases h)
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        obtain ⟨ops, hU⟩ := stepTerm_ret ht
        have heq_len : fr'.stmt = cs.blkN.statements.size := by
          have hst_len := CF.stmtList_eq
          rw [carried_eq (by rw [hU]; intro _ _ h; cases h) (by rw [hU]; intro _ _ h; cases h)
            (by rw [hU]; intro _ h; cases h)] at hst_len
          have hlen_stmt := congrArg List.length hst_len
          simp only [ChainSh.stmtList, Array.length_toList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, ← hpp] at hlen_stmt
          have hst_sum : fr.stmt + segsStepCount cs.tailSegs (BodyHead.ofDiv hd) = stageStmtCount pre + cs.tailSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [hst₁, hst_sum]
          simpa [stageStmtCount] using hlen_stmt
        have hat : AtTerm fr' cs.blkN := ⟨hinv'.body ▸ hinv'.flags, hinv'.body ▸ hb'.symm ▸ hblk ▸ CF.blkN,
          Array.getElem?_eq_none (Nat.le_of_eq heq_len.symm), hinv'.work⟩
        obtain ⟨v, hret, hv⟩ := term_sound (chain_term_ret (F.terms cs hcs) ht) hinv'
          (by rw [hb', hblk]; exact CF.blkN) hat.stmt ht
        exact ⟨v, G', s', w', fr', hG, Nat.le_zero.mp (F.spentZero cs hcs ▸ hinv'.spent), hk, hsteps, hret, hv, hrel'⟩
      | cons stg suf' =>
        obtain ⟨rfl, rfl, hpos_eq, rfl, -, hlen, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbody_eq := chain_cons_body_eq (hd := hd) hdrop
          (fun h => by rw [h] at hhd; rw [hpos_eq]; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨by rw [hpos_eq]; exact hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv S.module.structs P sh.body r cs.blkN G s base fr env stg.base (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          apply CF.sts_drop hpp hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd)]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          have : fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd) = stageStmtCount pre + stg.preSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [this]
          apply CF.sts_drop hpp hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hlen hpreOk hal htail
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel (fun _ h => by cases h)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hspTgt⟩ := hpost
        exact absurd ht ((hspTgt stg rfl).2.2.1 vals)
    · obtain ⟨_, _, _, dm, _, _, _, _, rfl, hbMid, _, _, _, _, _, _, _, _, _, hat, hinv, hval⟩ := hdm
      rw [hbMid] at hb; cases hb
      rw [enter_noPhis (divMid_phis hval)] at he; cases he
      exact absurd ht (((divMid_step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel hbody).2 env₂ hs₂ rfl).2.2.1 vals)
    · obtain ⟨bH, hbH, hphis, -, hterm⟩ := helpersOk_lookup F.helpers hlook
      rw [hbH] at hb; cases hb
      exact absurd ht ((helperTerm_noGoto (I := I) (env := env₂) (hs := hs₂) hterm).2 vals)
  case halt =>
    intro f env env₁ env₂ prev id hs hs₂ blk o hb he hbody ht ihb r sh base G s w fr rest hsh hf hpre hrel
    have F := shapeFacts hsh
    subst hf
    refine ⟨fun vals hs' heq => (by cases heq), fun out heq hq => ?_⟩
    cases heq
    rcases hpre with ⟨rfl, -, -, -⟩ | ⟨cs, hcs, rfl, hblk, hst0, hinv⟩ |
        ⟨cs, hcs, hcc⟩ | ⟨cs, hcs, hdm⟩ | ⟨hk, hlook, hx⟩
    · rw [block?_head F.pro] at hb; cases hb
      obtain ⟨b0, -, -, hterm, -⟩ := F.b0
      rw [hterm] at ht; simp [stepTerm] at ht
    · have CF := F.chains cs hcs
      rw [CF.entryBU] at hb; cases hb
      have hInv1 := hinv env₁ he
      cases hstgs : cs.stages with
      | nil =>
        have hlink := CF.linked; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hto, hb_eq, -, hts, htok⟩ := hlink
        rw [hbU_eq] at hbody ht
        obtain ⟨hmap, hlen, hflat⟩ := segsOf_spec hts
        have hflat' : cs.entryBU.body = cs.tailSegs.flatMap (·.2) := by
          simpa [← hto, ← hbU_eq] using hflat
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          exact CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN .nil cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by simpa [tailInsts] using hflat') hlen htok hal (fun _ h => by cases h)
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [← hb_eq]; exact hInv1) hrel (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        have hlen_eq : fr'.stmt = (carried cs.blkN cs.exitBU.term).length := by
          have hlen_stmt := congrArg List.length CF.stmtList_eq
          simp only [ChainSh.stmtList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, hstgs] at hlen_stmt
          rw [hst₁, hst0]; simpa [segsStepCount, stageStmtCount] using hlen_stmt
        obtain ⟨e, ⟨m, s'', w'', hst'', hx⟩, hm⟩ := chain_term_halt (host := specHost regionLen creations)
          (rest := rest) (w := w') (F.terms cs hcs) hbody ht hinv' (by rw [hb', hblk]; exact CF.blkN)
          hlen_eq hq hrel'
        exact ⟨e, ⟨m, s'', w'', hsteps.trans hst'', hx⟩, hm⟩
      | cons stg suf' =>
        have hlink := CF.linked; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hpos_eq, hb_eq, -, hlen, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbU_body : stg.bU.body = stg.preSegs.flatMap (·.2) ++ stg.tailInsts := by
          rw [← hdrop, hpos_eq]; simp
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          apply CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs .nil]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          rw [hst0]
          apply CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN .nil stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by rw [hbU_eq] at hbU_body; simpa [tailInsts] using hbU_body) hlen hpreOk hal htail
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [hb_eq]; exact hInv1) hrel (fun _ h => by cases h)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hspTgt⟩ := hpost
        exact absurd (by rw [hbU_eq]; exact ht) ((hspTgt stg rfl).2.2.2 o)
    · obtain ⟨pre, suf, hd, u, bU, pos, a, sts, hpp, hlink, rfl, hblk, hphis, hst0, hhd⟩ := hcc
      have CF := F.chains cs hcs
      rw [hlink.block?] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      have hlink0 := hlink
      cases suf with
      | nil =>
        obtain ⟨rfl, rfl, rfl, rfl, -, hts, htok⟩ := hlink
        obtain ⟨hmap, hlen, hflat⟩ := segsOf_spec hts
        have hbody_eq := chain_nil_body_eq (hd := hd) hflat
          (fun h => by rw [h] at hhd; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv S.module.structs P sh.body r cs.blkN G s base fr env cs.tailBase (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          exact CF.sts_drop hpp hlink0 j st (by rw [← hmap]; exact hj)
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hlen htok hal (fun _ h => by cases h)
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel (fun _ h => by cases h)
        obtain ⟨G', s', w', fr', hG, hk, hsteps, hb', hst₁, hinv', hrel'⟩ := hpost.toSim
        have hlen_eq : fr'.stmt = (carried cs.blkN cs.exitBU.term).length := by
          have hlen_stmt := congrArg List.length CF.stmtList_eq
          simp only [ChainSh.stmtList] at hlen_stmt
          rw [← stageStmtCount_eq_stmtList_len, ← hpp, List.append_nil] at hlen_stmt
          have hst_sum : fr.stmt + segsStepCount cs.tailSegs (BodyHead.ofDiv hd) = stageStmtCount pre + cs.tailSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [hst₁, hst_sum]
          exact hlen_stmt
        obtain ⟨e, ⟨m, s'', w'', hst'', hx⟩, hm⟩ := chain_term_halt (host := specHost regionLen creations)
          (rest := rest) (w := w') (F.terms cs hcs) hbody ht hinv' (by rw [hb', hblk]; exact CF.blkN)
          hlen_eq hq hrel'
        exact ⟨e, ⟨m, s'', w'', hsteps.trans hst'', hx⟩, hm⟩
      | cons stg suf' =>
        obtain ⟨rfl, rfl, hpos_eq, rfl, -, hlen, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbody_eq := chain_cons_body_eq (hd := hd) hdrop
          (fun h => by rw [h] at hhd; rw [hpos_eq]; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨by rw [hpos_eq]; exact hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv S.module.structs P sh.body r cs.blkN G s base fr env stg.base (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          apply CF.sts_drop hpp hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd)]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          have : fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd) = stageStmtCount pre + stg.preSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [this]
          apply CF.sts_drop hpp hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        have hpost := ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hlen hpreOk hal htail
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel (fun _ h => by cases h)
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hspTgt⟩ := hpost
        exact absurd ht ((hspTgt stg rfl).2.2.2 o)
    · obtain ⟨_, _, _, dm, _, _, _, _, rfl, hbMid, _, _, _, _, _, _, _, _, _, hat, hinv, hval⟩ := hdm
      rw [hbMid] at hb; cases hb
      rw [enter_noPhis (divMid_phis hval)] at he; cases he
      exact absurd ht (((divMid_step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel hbody).2 env₂ hs₂ rfl).2.2.2 o)
    · obtain ⟨bH, hbH, hphis, hbody_nil, hterm⟩ := helpersOk_lookup F.helpers hlook
      rw [hbH] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      rw [hbody_nil] at hbody; cases hbody
      obtain ⟨o', ho', hm⟩ := helper_stepTerm (I := I) (env := env) (hs := hs) hterm
      rw [ho'] at ht; cases ht
      exact ⟨hk.specExit, ⟨_, s, w, .refl _ _ _, hx⟩, hm⟩
  case bodyHalt =>
    intro f env env₁ prev id hs blk o hb he hbody ihb r sh base G s w fr rest hsh hf hpre hrel
    have F := shapeFacts hsh
    subst hf
    refine ⟨fun vals hs' heq => (by cases heq), fun out heq hq => ?_⟩
    cases heq
    rcases hpre with ⟨rfl, -, -, -⟩ | ⟨cs, hcs, rfl, hblk, hst0, hinv⟩ |
        ⟨cs, hcs, hcc⟩ | ⟨cs, hcs, hdm⟩ | ⟨hk, hlook, _⟩
    · rw [block?_head F.pro] at hb; cases hb
      rw [enter_noPhis F.proPhis] at he; cases he
      obtain ⟨_, _, hout, -⟩ := deadObjsIn_run F.proBody hbody
      cases hout
    · have CF := F.chains cs hcs
      rw [CF.entryBU] at hb; cases hb
      have hInv1 := hinv env₁ he
      cases hstgs : cs.stages with
      | nil =>
        have hlink := CF.linked; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hto, hb_eq, -, hts, htok⟩ := hlink
        obtain ⟨hmap, hlen, hflat⟩ := segsOf_spec hts
        have hflat' : cs.entryBU.body = cs.tailSegs.flatMap (·.2) := by
          simpa [← hto, ← hbU_eq] using hflat
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          exact CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 j st (by rw [← hmap]; exact hj)
        exact (ihb.2 sh.body r cs.blkN .nil cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by simpa [tailInsts] using hflat') hlen htok hal (fun _ h => by cases h)
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [← hb_eq]; exact hInv1) hrel (fun _ _ => hq)).toSim
      | cons stg suf' =>
        have hlink := CF.linked; rw [hstgs] at hlink; have hlink0 := hlink
        obtain ⟨-, hbU_eq, hpos_eq, hb_eq, -, hlen, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbU_body : stg.bU.body = stg.preSegs.flatMap (·.2) ++ stg.tailInsts := by
          rw [← hdrop, hpos_eq]; simp
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr .nil + j]? = some st := fun j st hj => by
          rw [segsAtStmt0, hst0]
          apply CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs .nil]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          rw [hst0]
          apply CF.sts_drop (pre := []) (by simpa using hstgs.symm) hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        exact ihb.2 sh.body r cs.blkN .nil stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by rw [hbU_eq] at hbU_body; simpa [tailInsts] using hbU_body) hlen hpreOk hal htail
          (fun _ h => by cases h) (by rw [hblk]; exact CF.blkN) (by rw [hb_eq]; exact hInv1) hrel (fun _ _ => hq)
    · obtain ⟨pre, suf, hd, u, bU, pos, a, sts, hpp, hlink, rfl, hblk, hphis, hst0, hhd⟩ := hcc
      have CF := F.chains cs hcs
      rw [hlink.block?] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      have hlink0 := hlink
      cases suf with
      | nil =>
        obtain ⟨rfl, rfl, rfl, rfl, -, hts, htok⟩ := hlink
        obtain ⟨hmap, hlen, hflat⟩ := segsOf_spec hts
        have hbody_eq := chain_nil_body_eq (hd := hd) hflat
          (fun h => by rw [h] at hhd; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv S.module.structs P sh.body r cs.blkN G s base fr env cs.tailBase (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (cs.tailSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          exact CF.sts_drop hpp hlink0 j st (by rw [← hmap]; exact hj)
        exact (ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) cs.tailSegs none cs.tailBase cs.exit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hlen htok hal (fun _ h => by cases h)
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel (fun _ _ => hq)).toSim
      | cons stg suf' =>
        obtain ⟨rfl, rfl, hpos_eq, rfl, -, hlen, hpreOk, hdrop, hspOk, remSts, bUNext, hsts_eq,
          _, _, _, _, _⟩ := hlink
        have hbody_eq := chain_cons_body_eq (hd := hd) hdrop
          (fun h => by rw [h] at hhd; rw [hpos_eq]; exact hhd.1)
          (fun d h => by rw [h] at hhd; exact ⟨by rw [hpos_eq]; exact hhd.1, hhd.2.2.2.2.2.2⟩)
        have hbi : segsBaseInv S.module.structs P sh.body r cs.blkN G s base fr env stg.base (BodyHead.ofDiv hd) := by
          cases hd with
          | none => exact hhd.2
          | some d => exact ⟨hhd.2.2.2.1, hhd.2.2.1, hhd.2.2.2.2.1, hhd.2.2.2.2.2.1⟩
        have hal : ∀ j st, (stg.preSegs.map (·.1))[j]? = some st →
            cs.blkN.statements[segsAtStmt0 fr (BodyHead.ofDiv hd) + j]? = some st := fun j st hj => by
          have : segsAtStmt0 fr (BodyHead.ofDiv hd) = stageStmtCount pre := by
            cases hd <;> simp [segsAtStmt0] at hst0 ⊢ <;> exact hst0
          rw [this]
          apply CF.sts_drop hpp hlink0 j st
          rw [hsts_eq, List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this)]
          exact hj
        have htail : ∀ stg', some stg = some stg' → SplitStageOk P sh.body r stg' ∧ stg'.preExit = stg.preExit ∧
            cs.blkN.statements[fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd)]? = some stg'.splitStmt := by
          rintro stg' h_eq; cases h_eq
          refine ⟨hspOk, rfl, ?_⟩
          have : fr.stmt + segsStepCount stg.preSegs (BodyHead.ofDiv hd) = stageStmtCount pre + stg.preSegs.length := by
            cases hd <;> simp [segsStepCount] at hst0 ⊢ <;> omega
          rw [this]
          apply CF.sts_drop hpp hlink0 stg.preSegs.length stg.splitStmt
          simp [hsts_eq]
        exact ihb.2 sh.body r cs.blkN (BodyHead.ofDiv hd) stg.preSegs (some stg) stg.base stg.preExit base G s w fr rest
          (by cases hd <;> simpa [tailInsts] using hbody_eq) hlen hpreOk hal htail
          (fun _ h => by cases hd <;> cases h) (by rw [hblk]; exact CF.blkN) hbi hrel (fun _ _ => hq)
    · obtain ⟨_, _, _, dm, _, _, _, _, rfl, hbMid, _, _, _, _, _, _, _, _, _, hat, hinv, hval⟩ := hdm
      rw [hbMid] at hb; cases hb
      rw [enter_noPhis (divMid_phis hval)] at he; cases he
      exact False.elim ((divMid_step (host := specHost regionLen creations) (rest := rest) hinv hval hat hrel hbody).1 o rfl)
    · obtain ⟨bH, hbH, hphis, hbody_nil, -⟩ := helpersOk_lookup F.helpers hlook
      rw [hbH] at hb; cases hb
      rw [enter_noPhis hphis] at he; cases he
      rw [hbody_nil] at hbody; cases hbody
  case mk =>
    intro name vs hs f e env o hf he hp hr ihr r sh G s w args effects rest hsh hg ha hrel
    have F := shapeFacts hsh
    subst hg
    rw [F.func] at hf
    cases hf
    rw [F.pro] at he
    cases he
    obtain ⟨func, hfunc, hbody⟩ := F.body
    obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hbody
    obtain ⟨fr₀, G₀, s₀, w₀, hent, hG₀, hk₀, hblk, hst0, hinv, hrel₀⟩ :=
      enter_sound (host := specHost regionLen creations) (I := I) hfunc hk F.entry (ha.forCall hs.heapReq) hp hrel.forCall rfl
    obtain ⟨hret, hhalt⟩ := ihr r sh s.cells.size G₀ s₀ w₀ fr₀ rest hsh rfl (.inl ⟨rfl, hblk, hst0, hinv⟩) hrel₀
    refine ⟨fun vals hs' heq => ?_, fun out heq hq => ?_⟩
    · obtain ⟨v, G_out, s', w', fr', hG, hsp_out, hk', hsteps, hatr, hv, hrel'⟩ := hret vals hs' heq
      have hGall : G.forCall G.frozen hs.heapReq ≤ G_out := W.le_trans hG₀ hG
      refine ⟨G.afterCall G_out, v, s', w',
        ⟨hGall.1, hGall.2.1, hGall.2.2.1, rfl, rfl, Nat.le_add_right _ _, hGall.2.2.2.2.2.2⟩,
        by simp [W.afterCall, hsp_out], hk₀.trans hk' hG₀.2.2.2.1,
        ⟨fr₀, s₀, w₀, fr', hent, hsteps, hatr⟩,
        ValRel.worldFields (G := G_out) (G' := G.afterCall G_out) rfl rfl hGall.2.2.2.1.symm rfl _ hv,
        hrel.afterCall hrel' hGall.2.2.2.2.1 hGall.2.2.2.1⟩
    · obtain ⟨e, ⟨m, s', w', hsteps, hx⟩, hm⟩ := hhalt out heq hq
      exact ⟨e, .inr ⟨fr₀, s₀, w₀, m, s', w', hent, hsteps, hx⟩, hm⟩

/-! ## The statements -/

/-- One U function simulates one normalized body (§3.1): every run of the function `r.symbol` of any section whose
    module is `U`, on U values related to a spec call's arguments, from related states, is matched by fe-spec's call of
    the body `f` on the EVM host, under any caller frames `rest`: a return by the call's return of a related value, in a
    ghost world as large, the cells there were before the call kept, the states related after; a halt, under quiet
    caller frames (`Quiet`), by an exit of the call it matches (never `ub`, never `exhausted`). -/
def FuncSim (P : Program) (U : HModule) (r : FnRec) : Prop :=
  ∀ (S : HSection), S.module = U → ∀ (f : FuncId), r.func? = some f →
  ∀ (regionLen : Nat) (creations : List (String × ByteArray)) (I : ExecutionEnv) (vs : List Fe.Sonatina.H.Val)
    (st : Fe.Sonatina.H.State) (out : FOut), ExecFunc S I r.symbol vs st out →
  ∀ (W : W) (s : InterpState) (w : World) (args : Array Value) (effects : Array (Nat × Ref)) (rest : List Frame),
    ArgsRel W s r args effects vs → StRel W s w st →
    (∀ vals st', out = .ret vals st' → ∃ W' v s' w', W ≤ W' ∧ CellsKeep s.cells.size s s' W W' ∧
        ReturnsTo P (specHost regionLen creations) I f args effects rest s w v s' w' ∧
        ValRel W' s' r.ret v vals.head? ∧ StRel W' s' w' st') ∧
    (∀ o, out = .halt o → Quiet rest → ∃ e, ExitsWith P (specHost regionLen creations) I f args effects rest s w e ∧
        OutMatches o e)

/-- **`funcSim`**: the function a plan `checkFn` accepts simulates its body, every record of `fns` accepted with
    `fns`. -/
theorem funcSim {P : Program} {S : HSection} {fns : List FnRec} {r : FnRec} {f : FuncId}
    (hall : checkFns P S.module fns = true) (hc : checkFn P S.module fns r = true) (hf : r.func? = some f)
    {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {vs : List Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {out : FOut} (h : ExecFunc S I r.symbol vs st out) {G : W} {s : InterpState}
    {w : World} {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (ha : ArgsRel G s r args effects vs) (hs : StRel G s w st) :
    (∀ vals st', out = .ret vals st' → ∃ G' v s' w', G ≤ G' ∧ CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I f args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' st') ∧
    (∀ o, out = .halt o → Quiet rest → ∃ e, ExitsWith P (specHost regionLen creations) I f args effects rest s w e ∧
        OutMatches o e) := by
  obtain ⟨sh, hsh⟩ := Option.isSome_iff_exists.mp hc
  have hfid : f = sh.fid := by
    rw [(shapeFacts hsh).fid] at hf
    exact (Option.some.inj hf).symm
  subst hfid
  have hres := funcSim_all (regionLen := regionLen) (creations := creations) hall h r sh G s w args effects rest hsh rfl ha hs
  exact ⟨fun vals st' heq => let ⟨G', v, s', w', hG, _, hk, hret, hv, hrel⟩ := hres.1 vals st' heq; ⟨G', v, s', w', hG, hk, hret, hv, hrel⟩, hres.2⟩

/-- **The checker's soundness**: each plan of a set `checkFns` accepts is a simulation (`FuncSim`). -/
theorem checkFn_sound {P : Program} {U : HModule} {fs : List FnRec} {r : FnRec} (hc : checkFns P U fs = true)
    (hr : r ∈ fs) : FuncSim P U r := by
  intro S hS f hf regionLen creations I vs st out h W s w args effects rest ha hs
  subst hS
  exact funcSim hc (List.all_eq_true.mp hc r hr) hf h ha hs

end Fe.Link2
