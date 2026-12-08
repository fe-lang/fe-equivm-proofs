import Fe.Sonatina.Link2.Entry

/-!
# `funcSim`: one U function simulates one normalized body (`s4/link2/POC-PLAN.md` §3.1, tip T2c)

The per-function checker `checkFn P U r` (a `Bool`; `shapeOf` computes what it accepts) and its soundness
`checkFn_sound`, through `funcSim`, proved by mutual induction on H's derivations (`ExecFunc.rec`).

What `checkFn` accepts in tip T2 (slice S1's shapes; later tips add cases):
- `r` names a U function of `U` and a body of `P` (`r.func?`), whose entry is A7's (`entryOk`);
- U's first block is the prologue: no phi, no instruction (no slot object yet), a `jump` to the one U block that carries
  the body's entry block (`r.blocks`), which has no phi; no helper block, no U phi;
- the plan's ranges cut that U block's instructions, in order, into one range of at most one instruction per statement
  of the entry block (`segsOf`), and each statement with its range is a template's (`stmtOk`, A1–A5, from the inputs'
  values and the parameters on);
- the block's terminator is a `return` against U's (`termOk`, A6).

`funcSim`: every H run of the function, on U values `ArgsRel` relates to a spec call's arguments, from a state `StRel`
relates to the spec's, is matched by the spec: a return by the call's return (`ReturnsTo`) of a related value with
`StRel` kept, a halt by an exit of the call (`ExitsWith`) it matches (`OutMatches`: never `ub`, never `exhausted`).
The caller's frames `rest` are any: the call's steps run above them.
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
      if b' = bu ∧ a = pos ∧ pos ≤ z ∧ z ≤ pos + 1 then
        (segsOf r bu body sts z).map ((st, (body.drop pos).take (z - pos)) :: ·)
      else none
    | _ => none

/-- The statements with their ranges, each a template's, from the N values `dN` defined and the U values `dU` bound:
    those after them. -/
def segsOk (P : Program) (b : Body) (r : FnRec) :
    List ValueId → List Nat → List (Statement × List HStmt) → Option (List ValueId × List Nat)
  | dN, dU, [] => some (dN, dU)
  | dN, dU, (st, seg) :: rest =>
    match stmtOk P b r dN dU st seg with
    | some p => segsOk P b r p.1 p.2 rest
    | none => none

/-- What the checker reads off a function it accepts. -/
structure Shape where
  f : HFunc
  fid : FuncId
  body : Body
  pro : HBlock
  bUid : Nat
  bU : HBlock
  blkN : Block
  segs : List (Statement × List HStmt)
  dN : List ValueId
  dU : List Nat

/-- The checker's reading of the plan `r` of a U function of `U` against the program `P` (see the header). -/
def shapeOf (P : Program) (U : HModule) (r : FnRec) : Option Shape :=
  (U.func? r.symbol).bind fun f =>
  r.func?.bind fun fid =>
  (P.funcs[fid]?).bind fun func =>
  func.body?.bind fun body =>
  f.blocks.head?.bind fun pro =>
  (jump? pro.term).bind fun bUid =>
  (f.block? bUid).bind fun bU =>
  (body.blocks[body.entry]?).bind fun blkN =>
  (segsOf r bUid bU.body blkN.statements.toList 0).bind fun segs =>
  (segsOk P body r (inputTargets body) (f.params.map (·.1)) segs).bind fun d =>
  if entryOk P body r f.params = true ∧ pro.phis = [] ∧ pro.body.isEmpty = true ∧ r.prologue = [] ∧
      r.helpers = [] ∧ r.phis = [] ∧ r.blocks = [(body.entry, [bUid])] ∧ bU.phis = [] ∧
      termOk P body r d.1 blkN.terminator bU.term = true then
    some ⟨f, fid, body, pro, bUid, bU, blkN, segs, d.1, d.2⟩
  else none

/-- The per-function checker: the plan `r` of a U function of `U` against the program `P`. -/
def checkFn (P : Program) (U : HModule) (r : FnRec) : Bool := (shapeOf P U r).isSome

/-- What `shapeOf` checks, as propositions. -/
structure ShapeFacts (P : Program) (U : HModule) (r : FnRec) (sh : Shape) : Prop where
  func : U.func? r.symbol = some sh.f
  fid : r.func? = some sh.fid
  body : ∃ func, P.funcs[sh.fid]? = some func ∧ func.body? = some sh.body
  entry : entryOk P sh.body r sh.f.params = true
  pro : sh.f.blocks.head? = some sh.pro
  proPhis : sh.pro.phis = []
  proBody : sh.pro.body = []
  proTerm : sh.pro.term = .base (.jump sh.bUid)
  bU : sh.f.block? sh.bUid = some sh.bU
  bUPhis : sh.bU.phis = []
  blkN : sh.body.blocks[sh.body.entry]? = some sh.blkN
  segs : segsOf r sh.bUid sh.bU.body sh.blkN.statements.toList 0 = some sh.segs
  segsOk : segsOk P sh.body r (inputTargets sh.body) (sh.f.params.map (·.1)) sh.segs = some (sh.dN, sh.dU)
  term : termOk P sh.body r sh.dN sh.blkN.terminator sh.bU.term = true

theorem shapeFacts {P : Program} {U : HModule} {r : FnRec} {sh : Shape} (h : shapeOf P U r = some sh) :
    ShapeFacts P U r sh := by
  simp only [shapeOf, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, fid, hfid, func, hfunc, body, hbody, pro, hpro, bUid, hj, bU, hbU, blkN, hblkN, segs, hsegs,
    d, hd, h⟩ := h
  split at h
  · next hc =>
    cases h
    obtain ⟨he, hpp, hpb, -, -, -, -, hbp, ht⟩ := hc
    exact ⟨hf, hfid, ⟨func, hfunc, hbody⟩, he, hpro, hpp, by simpa using hpb, jump?_some hj, hbU, hbp, hblkN,
      hsegs, hd, ht⟩
  · cases h

/-! ## Facts of the checker's pieces -/

theorem segsOf_spec {r : FnRec} {bu : Nat} {body : List HStmt} :
    ∀ {sts : List Statement} {pos : Nat} {segs : List (Statement × List HStmt)},
    segsOf r bu body sts pos = some segs →
    segs.map (·.1) = sts ∧ (∀ x ∈ segs, x.2.length ≤ 1) ∧ body.drop pos = segs.flatMap (·.2)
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

theorem segsOk_append {P : Program} {b : Body} {r : FnRec} :
    ∀ {pre : List (Statement × List HStmt)} {x : Statement × List HStmt} {post : List (Statement × List HStmt)}
      {dN dN' : List ValueId} {dU dU' : List Nat},
    segsOk P b r dN dU (pre ++ x :: post) = some (dN', dU') →
    ∃ dN₁ dU₁ dN₂ dU₂, segsOk P b r dN dU pre = some (dN₁, dU₁) ∧ stmtOk P b r dN₁ dU₁ x.1 x.2 = some (dN₂, dU₂) ∧
      segsOk P b r dN₂ dU₂ post = some (dN', dU')
  | [], ⟨st, seg⟩, post, dN, dN', dU, dU', h => by
    simp only [List.nil_append, segsOk] at h
    split at h
    · next p hp => exact ⟨dN, dU, p.1, p.2, rfl, hp, h⟩
    · cases h
  | ⟨st, seg⟩ :: pre, x, post, dN, dN', dU, dU', h => by
    simp only [List.cons_append, segsOk] at h
    split at h
    · next p hp =>
      obtain ⟨dN₁, dU₁, dN₂, dU₂, h1, h2, h3⟩ := segsOk_append h
      exact ⟨dN₁, dU₁, dN₂, dU₂, by simp only [segsOk, hp]; exact h1, h2, h3⟩
    · cases h

/-- The first U instruction of the ranges, and the statements with no instruction before it. -/
theorem segs_split : ∀ {segs : List (Statement × List HStmt)} {i : HStmt} {rest : List HStmt},
    i :: rest = segs.flatMap (·.2) → (∀ x ∈ segs, x.2.length ≤ 1) →
    ∃ pre st post, segs = pre ++ (st, [i]) :: post ∧ (∀ x ∈ pre, x.2 = []) ∧ rest = post.flatMap (·.2)
  | [], _, _, h, _ => by simp at h
  | ⟨st, seg⟩ :: segs, i, rest, h, hl => by
    cases seg with
    | nil =>
      simp only [List.flatMap_cons, List.nil_append] at h
      obtain ⟨pre, st', post, rfl, hpre, hr⟩ := segs_split h (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      refine ⟨(st, []) :: pre, st', post, rfl, ?_, hr⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hpre x hx
    | cons j seg' =>
      have hlen := hl _ List.mem_cons_self
      cases seg' with
      | nil =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[], st, segs, rfl, by simp, rfl⟩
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

/-! ## Runs of statements no instruction carries -/

variable {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}

/-- Statements of the block `blk` from the frame's on: `segs`'s, in order. -/
def Aligned (blk : Block) (fr : Frame) (segs : List (Statement × List HStmt)) : Prop :=
  ∀ (j : Nat) (st : Statement), (segs.map (·.1))[j]? = some st → blk.statements[fr.stmt + j]? = some st

theorem segs0_run {W : W} {s : InterpState} {b : Body} {r : FnRec} {blk : Block} {env : HEnv} {rest : List Frame}
    {w : World} {host : Fe.Host.Host Env World} :
    ∀ {segs : List (Statement × List HStmt)} {dN dN' : List ValueId} {dU dU' : List Nat} {fr : Frame},
    (∀ x ∈ segs, x.2 = []) → segsOk P b r dN dU segs = some (dN', dU') → Aligned blk fr segs →
    b.blocks[fr.block]? = some blk → Inv W s P b r fr env dN dU →
    ∃ fr', Steps P host I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧ fr'.block = fr.block ∧
      fr'.stmt = fr.stmt + segs.length ∧ Inv W s P b r fr' env dN' dU'
  | [], dN, dN', dU, dU', fr, _, h, _, _, hinv => by
    simp only [segsOk, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fr, .refl _ _ _, rfl, rfl, hinv⟩
  | ⟨st, seg⟩ :: segs, dN, dN', dU, dU', fr, h0, h, hal, hb, hinv => by
    have hseg : seg = [] := h0 _ List.mem_cons_self
    subst hseg
    simp only [segsOk] at h
    split at h
    · next p hp =>
      have hat : AtStmt fr blk st := hinv.atStmt hb (by simpa using hal 0 st (by simp))
      obtain ⟨fr₁, hs₁, hb₁, hst₁, hinv₁⟩ := stmt0_sound (host := host) (rest := rest) (w := w) hp hinv hat
      have hal₁ : Aligned blk fr₁ segs := by
        intro j st' hj
        have := hal (j + 1) st' (by simpa using hj)
        rw [hst₁, show fr.stmt + 1 + j = fr.stmt + (j + 1) by omega]
        exact this
      obtain ⟨fr', hs', hb', hst', hinv'⟩ :=
        segs0_run (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) h hal₁ (hb₁ ▸ hb) hinv₁
      exact ⟨fr', .step hs₁ hs', hb'.trans hb₁, by rw [hst', hst₁]; simp; omega, hinv'⟩
    · cases h

/-- The first U instruction of the ranges of an accepted statement list is an EVM operation (A1, A2). -/
theorem firstInst_evm {b : Body} {r : FnRec} {segs : List (Statement × List HStmt)} {i : HStmt} {rest : List HStmt}
    {dN dN' : List ValueId} {dU dU' : List Nat} (hst : i :: rest = segs.flatMap (·.2))
    (hl : ∀ x ∈ segs, x.2.length ≤ 1) (hok : segsOk P b r dN dU segs = some (dN', dU')) :
    ∃ eop args, i.inst = .base (.evm eop args) := by
  obtain ⟨pre, st, post, rfl, -, -⟩ := segs_split hst hl
  obtain ⟨_, _, _, _, -, h2, -⟩ := segsOk_append hok
  exact stmt1_inst h2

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

/-- The run of an accepted statement list up to its first U instruction: the statements no instruction carries, then
    the statement that instruction starts. -/
theorem split_run {W : W} {s : InterpState} {b : Body} {r : FnRec} {blk : Block} {env : HEnv} {rest : List Frame}
    {w : World} {segs : List (Statement × List HStmt)} {i : HStmt} {is : List HStmt} {dN dN' : List ValueId}
    {dU dU' : List Nat} {fr : Frame}
    (hst : i :: is = segs.flatMap (·.2)) (hl : ∀ x ∈ segs, x.2.length ≤ 1)
    (hok : segsOk P b r dN dU segs = some (dN', dU')) (hal : Aligned blk fr segs)
    (hb : b.blocks[fr.block]? = some blk) (hinv : Inv W s P b r fr env dN dU) :
    ∃ pre st post dN₁ dU₁ dN₂ dU₂ fr₁, segs = pre ++ (st, [i]) :: post ∧ is = post.flatMap (·.2) ∧
      stmtOk P b r dN₁ dU₁ st [i] = some (dN₂, dU₂) ∧ segsOk P b r dN₂ dU₂ post = some (dN', dU') ∧
      Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr₁ :: rest⟩ s w ∧ fr₁.block = fr.block ∧
      fr₁.stmt = fr.stmt + pre.length ∧ Inv W s P b r fr₁ env dN₁ dU₁ ∧ AtStmt fr₁ blk st ∧
      (∀ fr' : Frame, fr'.stmt = fr.stmt + pre.length + 1 → Aligned blk fr' post) := by
  obtain ⟨pre, st, post, rfl, hpre, his⟩ := segs_split hst hl
  obtain ⟨dN₁, dU₁, dN₂, dU₂, h1, h2, h3⟩ := segsOk_append hok
  obtain ⟨halp, hstm, halq⟩ := aligned_split hal
  obtain ⟨fr₁, hs₁, hb₁, hst₁, hinv₁⟩ := segs0_run (host := specHost regionLen creations) (I := I) (rest := rest)
    (w := w) hpre h1 halp hb hinv
  refine ⟨pre, st, post, dN₁, dU₁, dN₂, dU₂, fr₁, rfl, his, h2, h3, hs₁, hb₁, hst₁, hinv₁, ?_, halq⟩
  exact hinv₁.atStmt (hb₁ ▸ hb) (hst₁ ▸ hstm)

/-- What a run of statements of an accepted block gives the spec: the motive of `ExecBody` in `funcSim`. -/
def BodyMotive (P : Program) (regionLen : Nat) (creations : List (String × ByteArray)) (I : ExecutionEnv)
    (env : HEnv) (stmts : List HStmt) (hs : Fe.Sonatina.H.State) (o : BOut) : Prop :=
  ∀ (b : Body) (r : FnRec) (blk : Block) (segs : List (Statement × List HStmt)) (dN dN' : List ValueId)
    (dU dU' : List Nat) (W : W) (s : InterpState) (w : World) (fr : Frame) (rest : List Frame),
    stmts = segs.flatMap (·.2) → (∀ x ∈ segs, x.2.length ≤ 1) → segsOk P b r dN dU segs = some (dN', dU') →
    Aligned blk fr segs → b.blocks[fr.block]? = some blk → Inv W s P b r fr env dN dU → StRel W s w hs →
    (∀ env' hs', o = .cont env' hs' → ∃ fr' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
        ⟨fr' :: rest⟩ s w' ∧ fr'.block = fr.block ∧ fr'.stmt = fr.stmt + segs.length ∧
        Inv W s P b r fr' env' dN' dU' ∧ StRel W s w' hs') ∧
    (∀ out, o = .halt out → ∃ e, (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s' w' ∧
        StepExits P (specHost regionLen creations) I m s' w' e) ∧ OutMatches out e)

/-- What a run of an accepted function from its prologue or its block gives the spec: the motive of `ExecBlocks`. -/
def BlocksMotive (P : Program) (S : HSection) (regionLen : Nat) (creations : List (String × ByteArray))
    (I : ExecutionEnv) (f : HFunc) (env : HEnv) (id : Nat) (hs : Fe.Sonatina.H.State) (o : FOut) : Prop :=
  ∀ (r : FnRec) (sh : Shape) (W : W) (s : InterpState) (w : World) (fr : Frame) (rest : List Frame),
    shapeOf P S.module r = some sh → f = sh.f → (id = sh.pro.id ∨ id = sh.bUid) →
    fr.block = sh.body.entry → fr.stmt = 0 →
    Inv W s P sh.body r fr env (inputTargets sh.body) (sh.f.params.map (·.1)) → StRel W s w hs →
    (∀ vals hs', o = .ret vals hs' → ∃ v fr' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
        ⟨fr' :: rest⟩ s w' ∧ AtReturn fr' v ∧ ValRel W s r.ret v vals.head? ∧ StRel W s w' hs') ∧
    (∀ out, o = .halt out → ∃ e, (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s' w' ∧
        StepExits P (specHost regionLen creations) I m s' w' e) ∧ OutMatches out e)

/-- What a run of an accepted function gives the spec: the motive of `ExecFunc`. -/
def FuncMotive (P : Program) (S : HSection) (regionLen : Nat) (creations : List (String × ByteArray))
    (I : ExecutionEnv) (g : String) (vs : List Fe.Sonatina.H.Val) (hs : Fe.Sonatina.H.State) (o : FOut) : Prop :=
  ∀ (r : FnRec) (sh : Shape) (W : W) (s : InterpState) (w : World) (args : Array Value) (effects : Array (Nat × Ref))
    (rest : List Frame),
    shapeOf P S.module r = some sh → g = r.symbol → ArgsRel W s r args effects vs → StRel W s w hs →
    (∀ vals hs', o = .ret vals hs' → ∃ W' v s' w', W ≤ W' ∧
        ReturnsTo P (specHost regionLen creations) I sh.fid args effects rest s w v s' w' ∧
        ValRel W' s' r.ret v vals.head? ∧ StRel W' s' w' hs') ∧
    (∀ out, o = .halt out → ∃ e, ExitsWith P (specHost regionLen creations) I sh.fid args effects rest s w e ∧
        OutMatches out e)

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

/-- **`funcSim`, by mutual induction on H's derivations**: a run of a function `checkFn` accepts, a run of its blocks
    from its prologue or its one block, and a run of that block's statements from a statement boundary, each give the
    spec's steps (`FuncMotive`, `BlocksMotive`, `BodyMotive`). -/
theorem funcSim_all {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {S : HSection} {g : String} {vs : List Fe.Sonatina.H.Val} {st : Fe.Sonatina.H.State}
    {out : FOut} (h : ExecFunc S I g vs st out) : FuncMotive P S regionLen creations I g vs st out := by
  refine ExecFunc.rec
    (motive_1 := fun env stmts hs o _ => BodyMotive P regionLen creations I env stmts hs o)
    (motive_2 := fun f env _ id hs o _ => BlocksMotive P S regionLen creations I f env id hs o)
    (motive_3 := fun g vs hs o _ => FuncMotive P S regionLen creations I g vs hs o)
    ?nil ?step ?exit ?ub ?alloca ?objAlloc ?malloc ?exhausted ?call ?callHalt ?goto ?ret ?halt ?bodyHalt ?mk h
  case nil =>
    intro env hs b r blk segs dN dN' dU dU' W s w fr rest hst hl hok hal hb hinv hrel
    obtain ⟨fr', hsteps, hb', hst', hinv'⟩ := segs0_run (host := specHost regionLen creations) (I := I) (rest := rest)
      (w := w) (segs_nil hst) hok hal hb hinv
    refine ⟨fun env' hs' he => ?_, fun out he => (by cases he)⟩
    cases he
    exact ⟨fr', w, hsteps, hb', hst', hinv', hrel⟩
  case step =>
    intro env env' i is hs hs' vals o hi hbv hr ih b r blk segs dN dN' dU dU' W s w fr rest hst hl hok hal hb hinv hrel
    obtain ⟨pre, st, post, dN₁, dU₁, dN₂, dU₂, fr₁, rfl, his, h2, h3, hs₁, hb₁, hst₁, hinv₁, hat, halq⟩ :=
      split_run (regionLen := regionLen) (creations := creations) (I := I) (rest := rest) (w := w) hst hl hok hal hb hinv
    obtain ⟨fr₂, w₂, hs₂, hb₂, hst₂, hinv₂, hrel₂⟩ := stmt1_step (rest := rest) h2 hinv₁ hat hrel hi hbv
    have hl' : ∀ x ∈ post, x.2.length ≤ 1 := fun x hx => hl x (by simp [hx])
    obtain ⟨hc, hh⟩ := ih b r blk post dN₂ dN' dU₂ dU' W s w₂ fr₂ rest his hl' h3
      (halq fr₂ (by rw [hst₂, hst₁])) (by rw [hb₂, hb₁]; exact hb) hinv₂ hrel₂
    refine ⟨fun env'' hs'' he => ?_, fun out he => ?_⟩
    · obtain ⟨fr', w', hs', hb', hst', hinv', hrel'⟩ := hc env'' hs'' he
      refine ⟨fr', w', hs₁.trans (hs₂.trans hs'), hb'.trans (hb₂.trans hb₁), ?_, hinv', hrel'⟩
      rw [hst', hst₂, hst₁]
      simp only [List.length_append, List.length_cons]
      omega
    · obtain ⟨e, ⟨m, s', w', hs', hx⟩, hm⟩ := hh out he
      exact ⟨e, ⟨m, s', w', hs₁.trans (hs₂.trans hs'), hx⟩, hm⟩
  case exit =>
    intro env i is hs e hi b r blk segs dN dN' dU dU' W s w fr rest hst hl hok hal hb hinv hrel
    obtain ⟨pre, st, post, dN₁, dU₁, dN₂, dU₂, fr₁, rfl, his, h2, h3, hs₁, hb₁, hst₁, hinv₁, hat, halq⟩ :=
      split_run (regionLen := regionLen) (creations := creations) (I := I) (rest := rest) (w := w) hst hl hok hal hb hinv
    obtain ⟨e', ⟨m, s', w', hs', hx⟩, hrel'⟩ := stmt1_exit (rest := rest) (w := w) h2 hinv₁ hat hi
    refine ⟨fun env' hs' he => (by cases he), fun out he => ?_⟩
    cases he
    exact ⟨e', ⟨m, s', w', hs₁.trans hs', hx⟩, ⟨e, rfl, hrel'⟩⟩
  case ub =>
    intro env i is hs hi b r blk segs dN dN' dU dU' W s w fr rest hst hl hok hal hb hinv hrel
    obtain ⟨pre, st, post, dN₁, dU₁, dN₂, dU₂, fr₁, rfl, his, h2, h3, hs₁, hb₁, hst₁, hinv₁, hat, halq⟩ :=
      split_run (regionLen := regionLen) (creations := creations) (I := I) (rest := rest) (w := w) hst hl hok hal hb hinv
    exact absurd hi (stmt1_noUb h2 hinv₁)
  case alloca =>
    intro env env' i is hs ty n addr fresh o hsi _ _ _ _ _ _ b r blk segs dN dN' dU dU' W s w fr rest hst hl hok
    obtain ⟨eop, args, he⟩ := firstInst_evm hst hl hok
    rw [he] at hsi; cases hsi
  case objAlloc =>
    intro env env' i is hs ty n addr fresh o hsi _ _ _ _ _ _ b r blk segs dN dN' dU dU' W s w fr rest hst hl hok
    obtain ⟨eop, args, he⟩ := firstInst_evm hst hl hok
    rw [he] at hsi; cases hsi
  case malloc =>
    intro env env' i is hs a v addr fresh o hsi _ _ _ _ _ _ _ _ b r blk segs dN dN' dU dU' W s w fr rest hst hl hok
    obtain ⟨eop, args, he⟩ := firstInst_evm hst hl hok
    rw [he] at hsi; cases hsi
  case exhausted =>
    intro env i is hs a v hsi _ _ _ b r blk segs dN dN' dU dU' W s w fr rest hst hl hok
    obtain ⟨eop, args, he⟩ := firstInst_evm hst hl hok
    rw [he] at hsi; cases hsi
  case call =>
    intro env env' i is hs hs' callee args vs vals o hsi _ _ _ _ _ _ b r blk segs dN dN' dU dU' W s w fr rest hst hl
      hok
    obtain ⟨eop, args', he⟩ := firstInst_evm hst hl hok
    rw [he] at hsi; cases hsi
  case callHalt =>
    intro env i is hs callee args vs o hsi _ _ _ b r blk segs dN dN' dU dU' W s w fr rest hst hl hok
    obtain ⟨eop, args', he⟩ := firstInst_evm hst hl hok
    rw [he] at hsi; cases hsi
  case goto =>
    intro f env env₁ env₂ prev id dest hs hs₂ blk o hb he hbody ht hr _ ihr r sh W s w fr rest hsh hf hid hentry
      hst0 hinv hrel
    have F := shapeFacts hsh
    subst hf
    rcases hid with rfl | rfl
    · rw [block?_head F.pro] at hb
      cases hb
      rw [enter_noPhis F.proPhis] at he
      cases he
      rw [F.proBody] at hbody
      cases hbody
      rw [F.proTerm] at ht
      simp only [stepTerm, TRes.goto.injEq] at ht
      subst ht
      exact ihr r sh W s w fr rest hsh rfl (.inr rfl) hentry hst0 hinv hrel
    · rw [F.bU] at hb
      cases hb
      exact absurd ht ((term_ret_only F.term).1 dest)
  case ret =>
    intro f env env₁ env₂ prev id hs hs₂ blk vals hb he hbody ht ihb r sh W s w fr rest hsh hf hid hentry hst0 hinv
      hrel
    have F := shapeFacts hsh
    subst hf
    refine ⟨fun vals' hs' heq => ?_, fun out heq => (by cases heq)⟩
    cases heq
    rcases hid with rfl | rfl
    · rw [block?_head F.pro] at hb
      cases hb
      rw [F.proTerm] at ht
      simp [stepTerm] at ht
    · rw [F.bU] at hb
      cases hb
      rw [enter_noPhis F.bUPhis] at he
      cases he
      obtain ⟨hmap, hlen, hflat⟩ := segsOf_spec F.segs
      have hal : Aligned sh.blkN fr sh.segs := by
        intro j st hj
        rw [hst0, Nat.zero_add]
        rw [hmap] at hj
        simpa using hj
      have hbl : sh.body.blocks[fr.block]? = some sh.blkN := by rw [hentry]; exact F.blkN
      obtain ⟨hc, -⟩ := ihb sh.body r sh.blkN sh.segs _ _ _ _ W s w fr rest (by simpa using hflat) hlen F.segsOk hal
        hbl hinv hrel
      obtain ⟨fr', w', hsteps, hb', hst', hinv', hrel'⟩ := hc _ _ rfl
      have hend : sh.blkN.statements[fr'.stmt]? = none := by
        rw [hst', hst0, Nat.zero_add, ← List.length_map (f := (·.1)), hmap]
        simp
      obtain ⟨v, hret, hv⟩ := term_sound F.term hinv' (by rw [hb']; exact hbl) hend ht
      exact ⟨v, fr', w', hsteps, hret, hv, hrel'⟩
  case halt =>
    intro f env env₁ env₂ prev id hs hs₂ blk o hb he hbody ht ihb r sh W s w fr rest hsh hf hid hentry hst0 hinv hrel
    have F := shapeFacts hsh
    subst hf
    rcases hid with rfl | rfl
    · rw [block?_head F.pro] at hb
      cases hb
      rw [F.proTerm] at ht
      simp [stepTerm] at ht
    · rw [F.bU] at hb
      cases hb
      exact absurd ht ((term_ret_only F.term).2 o)
  case bodyHalt =>
    intro f env env₁ prev id hs blk o hb he hbody ihb r sh W s w fr rest hsh hf hid hentry hst0 hinv hrel
    have F := shapeFacts hsh
    subst hf
    refine ⟨fun vals hs' heq => (by cases heq), fun out heq => ?_⟩
    cases heq
    rcases hid with rfl | rfl
    · rw [block?_head F.pro] at hb
      cases hb
      rw [F.proBody] at hbody
      cases hbody
    · rw [F.bU] at hb
      cases hb
      rw [enter_noPhis F.bUPhis] at he
      cases he
      obtain ⟨hmap, hlen, hflat⟩ := segsOf_spec F.segs
      have hal : Aligned sh.blkN fr sh.segs := by
        intro j st hj
        rw [hst0, Nat.zero_add]
        rw [hmap] at hj
        simpa using hj
      have hbl : sh.body.blocks[fr.block]? = some sh.blkN := by rw [hentry]; exact F.blkN
      exact (ihb sh.body r sh.blkN sh.segs _ _ _ _ W s w fr rest (by simpa using hflat) hlen F.segsOk hal hbl hinv
        hrel).2 _ rfl
  case mk =>
    intro name vs hs f e env o hf he hp hr ihr r sh W s w args effects rest hsh hg ha hrel
    have F := shapeFacts hsh
    subst hg
    rw [F.func] at hf
    cases hf
    rw [F.pro] at he
    cases he
    obtain ⟨func, hfunc, hbody⟩ := F.body
    obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hbody
    obtain ⟨fr₀, hent, hblk, hst0, hinv⟩ := enter_sound (host := specHost regionLen creations) (I := I) (w := w)
      hfunc hk F.entry ha hp
    obtain ⟨hret, hhalt⟩ := ihr r sh W s w fr₀ rest hsh rfl (.inl rfl) hblk hst0 hinv hrel
    refine ⟨fun vals hs' heq => ?_, fun out heq => ?_⟩
    · obtain ⟨v, fr', w', hsteps, hatr, hv, hrel'⟩ := hret vals hs' heq
      exact ⟨W, v, s, w', W.le_refl, ⟨fr₀, s, w, fr', hent, hsteps, hatr⟩, hv, hrel'⟩
    · obtain ⟨e, ⟨m, s', w', hsteps, hx⟩, hm⟩ := hhalt out heq
      exact ⟨e, .inr ⟨fr₀, s, w, m, s', w', hent, hsteps, hx⟩, hm⟩

/-! ## The statements -/

/-- One U function simulates one normalized body (§3.1): every run of the function `r.symbol` of any section whose
    module is `U`, on U values related to a spec call's arguments, from related states, is matched by fe-spec's call of
    the body `f` on the EVM host, under any caller frames `rest`: a return by the call's return of a related value, the
    states related after; a halt by an exit of the call it matches (never `ub`, never `exhausted`). -/
def FuncSim (P : Program) (U : HModule) (r : FnRec) : Prop :=
  ∀ (S : HSection), S.module = U → ∀ (f : FuncId), r.func? = some f →
  ∀ (regionLen : Nat) (creations : List (String × ByteArray)) (I : ExecutionEnv) (vs : List Fe.Sonatina.H.Val)
    (st : Fe.Sonatina.H.State) (out : FOut), ExecFunc S I r.symbol vs st out →
  ∀ (W : W) (s : InterpState) (w : World) (args : Array Value) (effects : Array (Nat × Ref)) (rest : List Frame),
    ArgsRel W s r args effects vs → StRel W s w st →
    (∀ vals st', out = .ret vals st' → ∃ W' v s' w', W ≤ W' ∧
        ReturnsTo P (specHost regionLen creations) I f args effects rest s w v s' w' ∧
        ValRel W' s' r.ret v vals.head? ∧ StRel W' s' w' st') ∧
    (∀ o, out = .halt o → ∃ e, ExitsWith P (specHost regionLen creations) I f args effects rest s w e ∧
        OutMatches o e)

/-- **`funcSim`**: the function a plan `checkFn` accepts simulates its body. -/
theorem funcSim {P : Program} {S : HSection} {r : FnRec} {f : FuncId} (hc : checkFn P S.module r = true)
    (hf : r.func? = some f) {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {vs : List Fe.Sonatina.H.Val} {st : Fe.Sonatina.H.State} {out : FOut} (h : ExecFunc S I r.symbol vs st out)
    {W : W} {s : InterpState} {w : World} {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (ha : ArgsRel W s r args effects vs) (hs : StRel W s w st) :
    (∀ vals st', out = .ret vals st' → ∃ W' v s' w', W ≤ W' ∧
        ReturnsTo P (specHost regionLen creations) I f args effects rest s w v s' w' ∧
        ValRel W' s' r.ret v vals.head? ∧ StRel W' s' w' st') ∧
    (∀ o, out = .halt o → ∃ e, ExitsWith P (specHost regionLen creations) I f args effects rest s w e ∧
        OutMatches o e) := by
  obtain ⟨sh, hsh⟩ := Option.isSome_iff_exists.mp hc
  have hfid : f = sh.fid := by
    rw [(shapeFacts hsh).fid] at hf
    exact (Option.some.inj hf).symm
  subst hfid
  exact funcSim_all h r sh W s w args effects rest hsh rfl ha hs

/-- **The checker's soundness**: a plan `checkFn` accepts is a simulation (`FuncSim`). -/
theorem checkFn_sound {P : Program} {U : HModule} {r : FnRec} (hc : checkFn P U r = true) : FuncSim P U r := by
  intro S hS f hf regionLen creations I vs st out h W s w args effects rest ha hs
  subst hS
  exact funcSim hc hf h ha hs

end Fe.Link2
