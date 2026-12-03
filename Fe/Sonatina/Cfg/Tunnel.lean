import Fe.Sonatina.Cfg.HInst

/-!
# Removing empty blocks, once for both stages (`s3/cfgsteps`)

`CfgCleanup` removes the blocks that only forward (`optim/cfg_cleanup.rs`: `fold_trampoline_block`,
`forward_bridge_block`): a block `r` with no phi and no statement whose terminator is `jump t`.  Every
edge into it is retargeted to `t`, and the phis of `t` that took an operand from `r` take it from each
predecessor that now enters `t` there.  The check of that, written over a syntax `Y` (as `EdgeSplit.lean`'s,
of which it is the inverse): the output's blocks are blocks of the input with the same id, body and
phis' destinations and types, each terminator is the input's slot by slot (`Syn.termRel`) with each
target the one the input's reaches by empty blocks the output lacks, and the phis of every block the
output enters agree with the input's on each edge.

**The check.**  `X.chase q d`: from the block `q`, the target `d` of one of its slots in the input: if the
output has a block `d`, it is `(d, q)`; if not, `d` must be an input block with no phi and no statement
that jumps to some `d₂` (`X.tunnel`), and the chase goes on from `d` to `d₂`; it returns the first block
the output has, `t`, and `last`, the block the input enters `t` from (`q` if no block was skipped).  It
has fuel (the number of input blocks), so a cycle of empty blocks, which no output block can stand for,
finds nothing.  `X.tgt q d' d` holds if `chase q d = (d', last)` and the phis of `d'` take, from `q` in
the output and from `last` in the input, the same operand (`phisAgree`: `Steps.inc`, destination by
destination).  A block of the output is accepted if the input has a block of its id with the same
statements, phis of the same destinations and types, and a terminator `termRel (tgt q)` of it.  A
function pair is accepted if it has the same name, parameters and entry block (the entry is never
removed) and every block of the output is accepted.

**What it covers.**  Any set of removed blocks that are empty `jump`s, in any chain; a `br` or `br_table`
whose slots lead to the same block (each slot is checked by itself, the phis of the common target must
agree on each); a removed block with several predecessors (`forward_bridge_block`); a removed block that
nothing in the output enters (an unreachable block of any content is dropped, since the simulation
never reaches it).  **What it rejects**: a removed block with a phi or a statement, or that does not end
in `jump`; a chain that does not end (a cycle); an output block the input lacks, or one whose statements,
phi destinations and types, terminator's kind and operands differ; a phi operand that differs from the
input's on any edge (a predecessor that was already one of the target's, with another operand than the
removed block's: the `CfgCleanup` conflict that keeps 55 split blocks); a different entry block; a
terminator that became a `jump` (the other slots' collapse).  Anything else `CfgCleanup` does (merging a
block into its single successor, trimming after a call that does not return, folding a trivial phi,
pruning phis to predecessors) is not a removal of empty blocks and is rejected where it shows as one
of those differences.

**The proof.**  `tunnel_sim` is edge split's, reversed: the output at a block `b` entered from `q`
is the input at `b` entered from `last`; where the output goes from `b` to `t` the input goes to the
target `d` of the same slot and then through the empty blocks (`chase_run`: each is one block of the
input, which keeps the environment and the state).  Equal environments and states (`Rel.eq`), the
laws edge split needs of a language (`ESLaws`) and `TunLang`.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

variable {F B S T : Type}

/-! ## The check -/

/-- What the check reads of a pair of functions: the input's and the output's blocks by id, and the
    fuel for following empty blocks. -/
structure TCtx (Blk : Type) where
  B : Steps.NatMap Blk
  B' : Steps.NatMap Blk
  fuel : Nat

def TCtx.of (Y : Syn F B S T) (f f' : F) : TCtx B :=
  ⟨.ofListBy Y.bid (Y.blocks f), .ofListBy Y.bid (Y.blocks f'), (Y.blocks f).length⟩

/-- The destinations and types of two lists of phis are the same, in order. -/
def phisAligned : List Phi → List Phi → Bool
  | [], [] => true
  | p' :: ps', p :: ps => p'.dst == p.dst && decide (p'.ty = p.ty) && phisAligned ps' ps
  | _, _ => false

/-- Phi by phi, the first takes from the block `q` the operand the second takes from `last`. -/
def phisAgree (q last : Nat) : List Phi → List Phi → Bool
  | [], [] => true
  | p' :: ps', p :: ps => decide (Steps.inc p' q = Steps.inc p last) && phisAgree q last ps' ps
  | _, _ => false

namespace TCtx

variable (Y : Syn F B S T) (X : TCtx B)

/-- The output has a block of this id. -/
def kept (n : Nat) : Bool := (X.B'.find? n).isSome

/-- `r` is a block of the input that the output lacks, with no phi and no statement, that jumps to
    `d`. -/
def tunnel (r : Nat) : Option Nat :=
  if X.kept r then none
  else match X.B.find? r with
    | some rb =>
      if (Y.phis rb).isEmpty && (Y.body rb).isEmpty then
        match Y.succs (Y.term rb) with
        | [d] => if Y.jumpTo (Y.term rb) (· == d) then some d else none
        | _ => none
      else none
    | none => none

/-- From the block `q`, the target `d` of one of its slots in the input, through the empty blocks
    the output lacks, to the first block it has, `t`, and the block the input enters it from. -/
def chase : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | n + 1, q, d => if X.kept d then some (d, q) else (X.tunnel Y d).bind fun d₂ => chase n d d₂

/-- On the edge into `t` from the block `q` in the output, which is from `last` in the input, the
    phis of `t` take the same operands. -/
def edgeOk (q last t : Nat) : Bool :=
  match X.B'.find? t, X.B.find? t with
  | some tb', some tb => phisAgree q last (Y.phis tb') (Y.phis tb)
  | _, _ => false

/-- An output slot of the block `q` targeting `d'` where the input's targets `d`. -/
def tgt (q d' d : Nat) : Bool :=
  match X.chase Y X.fuel q d with
  | some (t, last) => t == d' && X.edgeOk Y q last t
  | none => false

/-- An output block: an input block's, with its statements and phis' destinations and types, and its
    terminator the input's slot by slot. -/
def blockOk [DecidableEq S] (b' : B) : Bool :=
  match X.B.find? (Y.bid b') with
  | some b => decide (Y.body b' = Y.body b) && phisAligned (Y.phis b') (Y.phis b) &&
    Y.termRel (X.tgt Y (Y.bid b')) (Y.term b') (Y.term b)
  | none => false

end TCtx

/-- The check of the removal of empty blocks from `f` to `f'`. -/
def checkTunnel (Y : Syn F B S T) [DecidableEq S] (f f' : F) : Bool :=
  let X := TCtx.of Y f f'
  Y.name f' == Y.name f && decide (Y.params f' = Y.params f) &&
    (match (Y.blocks f).head?, (Y.blocks f').head? with
      | some e, some e' => Y.bid e == Y.bid e'
      | _, _ => false) &&
    (Y.blocks f').all (X.blockOk Y)

/-! ## What the check says -/

section spec

variable {Y : Syn F B S T} {X : TCtx B}

theorem phisAligned_dsts :
    ∀ {ps' ps : List Phi}, phisAligned ps' ps = true →
      ps'.map (fun phi => (phi.dst, phi.ty)) = ps.map (fun phi => (phi.dst, phi.ty))
  | [], [], _ => rfl
  | p' :: ps', p :: ps, h => by
    simp only [phisAligned, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [List.map_cons, h.1.1, h.1.2, phisAligned_dsts h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [phisAligned] at h

theorem phisAgree_forall₂ {q last : Nat} :
    ∀ {ps' ps : List Phi}, phisAgree q last ps' ps = true →
      List.Forall₂ (fun p' p => Steps.inc p' q = Steps.inc p last) ps' ps
  | [], [], _ => .nil
  | p' :: ps', p :: ps, h => by
    simp only [phisAgree, Bool.and_eq_true, decide_eq_true_eq] at h
    exact .cons h.1 (phisAgree_forall₂ h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [phisAgree] at h

theorem phisAligned_length :
    ∀ {ps' ps : List Phi}, phisAligned ps' ps = true → ps'.length = ps.length := fun h => by
  simpa using congrArg List.length (phisAligned_dsts h)

theorem tunnel_spec {r d : Nat} (h : X.tunnel Y r = some d) :
    X.kept r = false ∧ ∃ rb, X.B.find? r = some rb ∧ Y.phis rb = [] ∧ Y.body rb = [] ∧
      Y.jumpTo (Y.term rb) (· == d) = true := by
  unfold TCtx.tunnel at h
  by_cases hk : X.kept r = true
  · simp only [hk, ↓reduceIte] at h; cases h
  simp only [hk] at h
  refine ⟨by simpa using hk, ?_⟩
  rcases hf : X.B.find? r with _ | rb
  · rw [hf] at h; cases h
  rw [hf] at h
  simp only at h
  by_cases he : ((Y.phis rb).isEmpty && (Y.body rb).isEmpty) = true
  · simp only [he, ↓reduceIte] at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at he
    refine ⟨rb, rfl, he.1, he.2, ?_⟩
    rcases hs : Y.succs (Y.term rb) with _ | ⟨d₂, _ | ⟨_, _⟩⟩
    all_goals rw [hs] at h
    · cases h
    · simp only at h
      by_cases hj : Y.jumpTo (Y.term rb) (· == d₂) = true
      · simp only [hj, ↓reduceIte] at h
        cases h
        exact hj
      · simp only [hj] at h; cases h
    · cases h
  · simp only [he] at h; cases h

theorem chase_kept :
    ∀ {n q d t last : Nat}, X.chase Y n q d = some (t, last) → X.kept t = true
  | 0, _, _, _, _, h => by cases h
  | n + 1, q, d, t, last, h => by
    unfold TCtx.chase at h
    by_cases hk : X.kept d = true
    · simp only [hk, ↓reduceIte] at h
      cases h
      exact hk
    · simp only [hk] at h
      rcases ht : X.tunnel Y d with _ | d₂
      · rw [ht] at h; cases h
      · rw [ht] at h
        exact chase_kept (n := n) h

theorem tgt_spec {q d' d : Nat} (h : X.tgt Y q d' d = true) :
    ∃ last, X.chase Y X.fuel q d = some (d', last) ∧ X.edgeOk Y q last d' = true := by
  unfold TCtx.tgt at h
  rcases hc : X.chase Y X.fuel q d with _ | ⟨t, last⟩
  · rw [hc] at h; cases h
  · rw [hc] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, he⟩ := h
    exact ⟨last, rfl, he⟩

theorem blockOk_spec [DecidableEq S] {b' : B} (h : X.blockOk Y b' = true) :
    ∃ b, X.B.find? (Y.bid b') = some b ∧ Y.body b' = Y.body b ∧
      phisAligned (Y.phis b') (Y.phis b) = true ∧
      Y.termRel (X.tgt Y (Y.bid b')) (Y.term b') (Y.term b) = true := by
  unfold TCtx.blockOk at h
  rcases hf : X.B.find? (Y.bid b') with _ | b
  · rw [hf] at h; cases h
  · rw [hf] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨b, rfl, h.1.1, h.1.2, h.2⟩

end spec

/-! ## Laws -/

/-- What the removal needs of a language beyond edge split's: binding nothing keeps the environment, and
    a `jump` always goes to its target in the same state. -/
structure TunLang {Y : Syn F B S T} (L : Lang Y) : Prop where
  bindV_nil : ∀ e, L.bindV e [] [] = some e
  jump : ∀ {t : T} {k : Nat → Bool}, Y.jumpTo t k = true →
    ∃ d, k d = true ∧ ∀ e st, L.term e st t (.goto d st)

/-! ## Soundness -/

namespace TCtx

variable {Y : Syn F B S T} {X : TCtx B}

theorem find_B (f f' : F) (id : Nat) : (TCtx.of Y f f').B.find? id = Y.block? f id := by
  simp only [TCtx.of, Steps.NatMap.find?_ofListBy, Syn.block?]

theorem find_B' (f f' : F) (id : Nat) : (TCtx.of Y f f').B'.find? id = Y.block? f' id := by
  simp only [TCtx.of, Steps.NatMap.find?_ofListBy, Syn.block?]

/-- Running through the empty blocks of a chase: from the block `last` entering `t`, the input's runs
    are the runs from the target `d` of the slot the block `q` took. -/
theorem chase_run {L : Lang Y} (hL : TunLang L) {C : CallRel L} {f f' : F}
    (hX : X = TCtx.of Y f f') :
    ∀ {n q d t last : Nat}, X.chase Y n q d = some (t, last) →
      ∀ (e : L.Env) (st : L.St) {o : L.FO}, ExecBlocksO L C f (e, some last, t, st) o →
        ExecBlocksO L C f (e, some q, d, st) o
  | 0, _, _, _, _, h => by cases h
  | n + 1, q, d, t, last, h => by
    intro e st o ho
    unfold TCtx.chase at h
    by_cases hk : X.kept d = true
    · simp only [hk, ↓reduceIte] at h
      cases h
      exact ho
    · simp only [hk] at h
      rcases hd : X.tunnel Y d with _ | d₂
      · rw [hd] at h; simp at h
      rw [hd] at h
      simp only [Option.bind_some] at h
      obtain ⟨-, rb, hrb, hph, hbd, hj⟩ := tunnel_spec hd
      obtain ⟨d₃, hd₃, hterm⟩ := hL.jump hj
      simp only [beq_iff_eq] at hd₃
      subst hd₃
      have hb : Y.block? f d = some rb := by rw [← find_B f f' d, ← hX]; exact hrb
      have he : L.enter e (some q) rb = some e := by
        unfold Lang.enter
        rw [hph]
        simpa using hL.bindV_nil e
      have hbody : ExecBodyO L C e (Y.body rb) st (.cont e st) := by rw [hbd]; exact .nil
      exact .next (.goto hb he hbody (hterm e st)) (chase_run hL hX h e st ho)

end TCtx

/-- Equal environments, states and outcomes relate every outcome to itself. -/
theorem Rel.eqWith_fres_refl {Y : Syn F B S T} {L : Lang Y} {E : L.Env → L.Env → Prop}
    {ρ : Unit} (o : L.FO) : (Rel.eqWith L E).fres ρ o o := by
  cases o with
  | ret vs st => exact ⟨(), trivial, Rel.forall₂_eq vs, rfl⟩
  | halt x => exact rfl

/-- Entering the output's block and the input's, with the phis aligned and, from the blocks that stand
    for each other, taking the same operands, gives the same environment. -/
theorem enter_agree {Y : Syn F B S T} {L : Lang Y} {ob bb : B} {p' p : Option Nat} {e : L.Env}
    (hal : phisAligned (Y.phis ob) (Y.phis bb) = true)
    (hprev : (p' = none ∧ p = none) ∨ ∃ q last, p' = some q ∧ p = some last ∧
      phisAgree q last (Y.phis ob) (Y.phis bb) = true) :
    L.enter e p bb = L.enter e p' ob := by
  have key : ∀ {ps' ps : List Phi},
      List.Forall₂ (fun p₁ p₂ => (p' >>= Steps.inc p₁) = (p >>= Steps.inc p₂)) ps' ps →
      ps'.mapM (fun φ => p' >>= Steps.inc φ >>= L.evalOp e) =
        ps.mapM (fun φ => p >>= Steps.inc φ >>= L.evalOp e) := by
    intro ps' ps h
    induction h with
    | nil => rfl
    | cons hp _ ih => simp only [List.mapM_cons, hp, ih]
  have hF : List.Forall₂ (fun p₁ p₂ => (p' >>= Steps.inc p₁) = (p >>= Steps.inc p₂))
      (Y.phis ob) (Y.phis bb) := by
    rcases hprev with ⟨rfl, rfl⟩ | ⟨q, last, rfl, rfl, hag⟩
    · rw [List.forall₂_iff_zip]
      exact ⟨phisAligned_length hal, fun _ => rfl⟩
    · exact (phisAgree_forall₂ hag).imp fun _ _ h => h
  unfold Lang.enter
  rw [key hF, phisAligned_dsts hal]

section sim

variable {Y : Syn F B S T} [DecidableEq S]

/-- Removing empty blocks is a refinement, from equal arguments and states, with calls related by
    equality, where the laws hold. -/
theorem tunnel_sim {L : Lang Y} {f f' : F} (hc : checkTunnel Y f f' = true) (hL : TunLang L)
    {C' C : CallRel L} (hC : CallLe (Rel.eq L) C' C) (hw : ESLaws L (Rel.eq L) C f fun _ => True)
    {args : List L.V} {st : L.St} {o' : L.FO} (h : ExecFuncO L C' f' args st o') :
    ∃ o, ExecFuncO L C f args st o ∧ ((∃ x, o = .halt x ∧ L.Excuse x) ∨ o' = o) := by
  simp only [checkTunnel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hc
  obtain ⟨⟨⟨_, hparams⟩, hentry⟩, hblocks⟩ := hc
  generalize hX : TCtx.of Y f f' = X at hblocks
  have fB : ∀ id, X.B.find? id = Y.block? f id := fun id => by rw [← hX]; exact TCtx.find_B f f' id
  have fB' : ∀ id, X.B'.find? id = Y.block? f' id := fun id => by
    rw [← hX]; exact TCtx.find_B' f f' id
  -- The simulation: the output at a block, entered from `q`, is the input at it, entered from `last`.
  let Q : L.BState → L.BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    e = e' ∧ st = st' ∧ b = b' ∧
      ((p' = none ∧ p = none) ∨ ∃ q last, p' = some q ∧ p = some last ∧ X.edgeOk Y q last b = true)
  have sim : Sim L C' C f' f Q Eq := by
    rintro ⟨e', p', b', st₁'⟩ ⟨e, p, b, st₁⟩ n' ⟨rfl, rfl, rfl, hprev⟩ h₁
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    have hobid : Y.bid ob = b := by simpa using List.find?_some hob
    have hok := hblocks ob (List.mem_of_find?_eq_some hob)
    obtain ⟨bb, hbb, hbody, hal, hterm⟩ := blockOk_spec hok
    rw [hobid] at hbb hterm
    have hbb' : Y.block? f b = some bb := by rw [← fB]; exact hbb
    have hob' : X.B'.find? b = some ob := by rw [fB']; exact hob
    -- the phis of the two blocks take the same operands
    have hprev' : (p' = none ∧ p = none) ∨ ∃ q last, p' = some q ∧ p = some last ∧
        phisAgree q last (Y.phis ob) (Y.phis bb) = true := by
      rcases hprev with h | ⟨q, last, rfl, rfl, hag⟩
      · exact .inl h
      · refine .inr ⟨q, last, rfl, rfl, ?_⟩
        simpa [TCtx.edgeOk, hob', hbb] using hag
    have he₁ : L.enter e p bb = some e₁' := by rw [enter_agree hal hprev']; exact he₁'
    rcases hrest with ⟨x', hbody', rfl⟩ | ⟨e₂', st₂', r', hbody', ht', rfl⟩
    · rw [hbody] at hbody'
      obtain ⟨bo, hbo, hbr⟩ := hbody'.fund (Rel.eq_fund L) hC () e₁' st₁ rfl rfl
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb' he₁ hbo)⟩
      cases bo with
      | cont _ _ => simp [Rel.bres] at hbr
      | halt x =>
        have hx : x' = x := hbr
        subst hx
        exact .inr ⟨_, .done (.bodyHalt hbb' he₁ hbo), rfl⟩
    · rw [hbody] at hbody'
      obtain ⟨bo, hbo, hbr⟩ := hbody'.fund (Rel.eq_fund L) hC () e₁' st₁ rfl rfl
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb' he₁ hbo)⟩
      cases bo with
      | halt x => simp [Rel.bres] at hbr
      | cont e₂ st₂ =>
        obtain ⟨ρ₂, -, he₂, hst₂⟩ := hbr
        obtain ⟨r, hr, hrr⟩ := hw.term trivial hbb' he₁ hbo hterm he₂ hst₂ ht'
        cases r' with
        | goto d' st₃' =>
          cases r with
          | goto d st₃ =>
            obtain ⟨htg, ρ₃, -, hst₃⟩ := hrr
            obtain ⟨last, hch, hedge⟩ := tgt_spec htg
            have hee : e₂' = e₂ := he₂
            have hss : st₃' = st₃ := hst₃
            subst hee hss
            exact .inr ⟨(e₂', some last, d', st₃'), ⟨rfl, rfl, rfl, .inr ⟨b, last, rfl, rfl, hedge⟩⟩,
              fun o ho => .next (.goto hbb' he₁ hbo hr) (TCtx.chase_run hL hX.symm hch _ _ ho)⟩
          | ret _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | ret vs' st₃' =>
          cases r with
          | ret vs st₃ =>
            obtain ⟨ρ₃, -, hvs, hst₃⟩ := hrr
            have hvs' := Rel.eqWith_vals hvs
            have hss : st₃' = st₃ := hst₃
            subst hvs' hss
            exact .inr ⟨_, .done (.ret hbb' he₁ hbo hr), rfl⟩
          | goto _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | halt x' =>
          cases r with
          | halt x =>
            have hx : x' = x := hrr
            subst hx
            exact .inr ⟨_, .done (.halt hbb' he₁ hbo hr), rfl⟩
          | goto _ _ => exact hrr.elim
          | ret _ _ => exact hrr.elim
  -- The entry.
  obtain ⟨e₀', env', he₀', hp', hr'⟩ := h
  rcases hh : (Y.blocks f).head? with _ | e₀
  · rw [hh] at hentry; simp at hentry
  rw [hh, he₀'] at hentry
  simp only [beq_iff_eq] at hentry
  rw [hparams] at hp'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env', none, Y.bid e₀, st)
    ⟨rfl, rfl, hentry, .inl ⟨rfl, rfl⟩⟩
  exact ⟨o, ⟨e₀, env', hh, hp', ho⟩, hor⟩

/-- Where the laws hold for every call relation, an accepted removal of empty blocks is a `FuncSim`
    at equality. -/
theorem tunnel_funcSim {L : Lang Y} {f f' : F} (hc : checkTunnel Y f f' = true) (hL : TunLang L)
    (hw : ∀ C, ESLaws L (Rel.eq L) C f fun _ => True) : FuncSim L (Rel.eq L) f' f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain rfl := Rel.eqWith_vals ha
  obtain rfl : st' = st := hs
  obtain ⟨o, ho, hor⟩ := tunnel_sim hc hL hC (hw C) h
  refine ⟨o, ho, ?_⟩
  rcases hor with hx | rfl
  · exact .inl hx
  · exact .inr (Rel.eqWith_fres_refl _)

end sim

/-! ## H -/

open Ethereum

/-- H's removal of empty blocks: the generic check at H's syntax. -/
def checkTunnelH (f f' : H.HFunc) : Bool := checkTunnel hSyn f f'

theorem tunLangH (c : H.Ctx) (I : ExecutionEnv) : TunLang (HLang c I) where
  bindV_nil e := by simp [H.bindVals]
  jump {t k} h := by
    cases t with
    | base t =>
      cases t with
      | jump d =>
        refine ⟨d, h, fun e st => ?_⟩
        change hTRes st (H.stepTerm I e st (.base (.jump d))) = some (.goto d st)
        simp [H.stepTerm, hTRes]
      | _ => cases h
    | _ => cases h

/-- An accepted removal of empty blocks at H is a `FuncSim` at equality, in every context. -/
theorem tunnelH_funcSim {f f' : H.HFunc} (hc : checkTunnelH f f' = true) (c : H.Ctx)
    (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.eq _) f' f :=
  tunnel_funcSim hc (tunLangH c I) fun C => esLawsH c I C f

end Fe.Sonatina.Cfg
