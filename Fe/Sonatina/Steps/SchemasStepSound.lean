import Fe.Sonatina.Steps.GvnInv

/-!
# `sccp_fold`, `known_bits_simplify` (without demand rounds) and `scalar_canonicalize`: the facts

What the simulation on `ExecSp` (`SpillSchemas.lean`) rests on.  The output has the input's blocks; the simulation (`RS`) relates the output and the input at
the same block entered from the same block, the output's environment binding less (`EnvSub`)
and only output values (`DomSub`).  Each side carries its own definedness invariant and L2
(`BlockInv`, `BlockPure`, on its own dominator tree), and the input the known bits (`KBHolds`),
SCCP's constants (`CHolds`), for `sccp_fold` executability and the folded phis (`TPI`), and in the
`gvn` mode of `gvn_rewrite` GVN's classes and the inserted phis' terms (`GInv`, `PInv`,
`GvnInv.lean`; the step's soundness is `GvnRewriteSound.lean`).

In a block the output's lines are the input's less the deleted ones (`BF`): a kept statement,
phi operand or terminator reads `σ v` where the input reads `v`, and the two have one value at
that point (`alias_use`), so they step together; a deleted statement steps on the input alone
(pure, total, its result no output value); a statement replaced in place (`sccp_fold`'s
`is_zero`, every `scalar_canonicalize` rewrite) computes the input's word by its schema.
-/

namespace Fe.Sonatina.Steps.Schemas

open Ethereum Fe Fe.EVM Fe.Sonatina.Steps

variable {sig : Sigs} {syms : List String}

/-! ## Lemmas -/

theorem _root_.Fe.Sonatina.Inst.args_mapOps (g : Operand → Operand) (i : Inst) :
    (i.mapOps g).args = i.args.map g := by
  cases i <;> simp [Inst.mapOps, Inst.args]

theorem _root_.Fe.Sonatina.Term.succs_mapOps (g : Operand → Operand) (t : Fe.Sonatina.Term) :
    (t.mapOps g).succs = t.succs := by
  cases t <;> simp [Fe.Sonatina.Term.mapOps, Term.succs]

theorem inc_mapPhi (σ : NatMap Operand) (φ : Phi) (q : Nat) :
    inc (mapPhi σ φ) q = (inc φ q).map (subst σ) := by
  unfold inc mapPhi
  simp only [List.find?_map]
  rw [Option.map_map, Option.map_map]
  rfl

/-- Every tree ancestor of an edge's target is reachable, when those of its source are. -/
theorem ancReach_edge {g : Func} (hv : (domTree g).valid g = true) {p d : Nat}
    (hp : AncReach (domTree g) p) (hedge : Edge g p d) : AncReach (domTree g) d := by
  intro a ha
  rcases DomTree.anc_of_edge hv (hp p .refl) hedge ha with rfl | ha'
  · exact (DomTree.valid_edge hv (hp p .refl) hedge).1
  · exact hp a ha'

/-- At the entry, every tree ancestor is reachable. -/
theorem ancReach_entry {g : Func} (hv : (domTree g).valid g = true) {e : Block}
    (he : g.blocks.head? = some e) : AncReach (domTree g) e.id := by
  intro a ha
  rcases ha.inv with rfl | ⟨i, hi, _⟩
  · exact (DomTree.valid_entry hv he).1
  · rw [(DomTree.valid_entry hv he).2] at hi; cases hi

/-- A reachable block without an immediate dominator is the entry, which has no phis. -/
theorem phis_nil_of_root {g : Func} (hwf : g.wf sig syms = true) (hv : (domTree g).valid g = true)
    {b : Nat} {blk : Block} (hb : g.block? b = some blk)
    (hr : ((domTree g).reach.find? b).isSome = true) (hroot : (domTree g).idom.find? b = none) :
    blk.phis = [] := by
  have hmem := List.mem_of_find?_eq_some hb
  have hid : blk.id = b := by simpa using List.find?_some hb
  rcases hh : g.blocks.head? with _ | e
  · simp [DomTree.valid, hh] at hv
  have hv' := hv
  simp only [DomTree.valid, hh, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Option.isNone_iff_eq_none, beq_iff_eq] at hv'
  rcases hv'.1.2 blk hmem with h | ⟨h, _⟩
  · rw [hid, hr] at h; cases h
  rcases h with h | h
  · have hemem : e ∈ g.blocks := List.mem_of_mem_head? hh
    have := block?_of_mem (Func.wf_ids hwf) hemem
    rw [← h, hid, hb] at this
    cases this
    exact entry_phis hwf hh
  · rw [hid, hroot] at h; cases h

/-- The point at the end of the block a block state was entered from. -/
theorem sidePt_prev {g : Func} (hwf : g.wf sig syms = true) (hv : (domTree g).valid g = true)
    (hs : ssa g (domTree g) = true) {env : Env} {p b : Nat}
    (hi : BlockInv g (domTree g) (env, some p, b)) (hp : BlockPure g (domTree g) (env, some p, b))
    (hanc : AncReach (domTree g) p) {pblk : Block} (hpb : g.block? p = some pblk) :
    SidePt sig syms g env p pblk.body.length := by
  obtain ⟨hw, hpar, _, _, _, hdefs⟩ := hi
  refine ⟨hwf, hv, hs, ⟨pblk, hpb⟩, ⟨hw, fun v hd => ?_⟩, hp pblk hpb, hanc⟩
  rcases hd with hpv | ⟨blk', hb', hph | ⟨j, _, s', hs', hv'⟩⟩ | ⟨d, _, ha, hdef⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpv
    exact hpar q hq
  · exact hdefs p v .refl ⟨blk', hb', Or.inl hph⟩
  · exact hdefs p v .refl ⟨blk', hb', Or.inr ⟨s', List.mem_of_getElem? hs', hv'⟩⟩
  · exact hdefs d v ha hdef

/-- A phi's operand from a reachable predecessor dominates the end of the predecessor. -/
theorem domAt_of_phiUse {g : Func} (hwf : g.wf sig syms = true) {T : DomTree}
    {p : Nat} {pblk : Block} (hpb : g.block? p = some pblk) {v : Nat}
    (h : phiUseOk (defsOf g) T p (.var v) = true) : DomAt g T p pblk.body.length v := by
  rcases phiUseOk_sound (Func.wf_ids hwf) h with hp | ⟨d, ha, hdef⟩
  · exact Or.inl hp
  · by_cases hdp : d = p
    · subst hdp
      obtain ⟨blk', hb', hph | ⟨s', hs', hv'⟩⟩ := hdef
      · exact Or.inr (Or.inl ⟨blk', hb', Or.inl hph⟩)
      · rw [hpb] at hb'; cases hb'
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hs'
        exact Or.inr (Or.inl ⟨pblk, hpb, Or.inr ⟨j, (List.getElem?_eq_some_iff.mp hj).1, s', hj, hv'⟩⟩)
    · exact Or.inr (Or.inr ⟨d, hdp, ha, hdef⟩)

/-- At the entry, the trivial-phi invariant has nothing to hold. -/
theorem tpi_root {f : Func} {X : StepCtx} (hwf : f.wf sig syms = true) (hv : (domTree f).valid f = true)
    {e : Block} (he : f.blocks.head? = some e) (env : Env) : TPI X f env e.id := by
  intro v x _ B hB ha
  have hBe : B = e.id := by
    rcases ha.inv with h | ⟨i, hi, _⟩
    · exact h
    · rw [(DomTree.valid_entry hv he).2] at hi; cases hi
  subst hBe
  rcases mem_defList hB with ⟨h, _⟩ | ⟨b', hb', φ, hφ, h, rfl⟩ | ⟨_, _, _, _, _, h, _⟩
  · cases h
  · have hemem : e ∈ f.blocks := List.mem_of_mem_head? he
    have h1 := block?_of_mem (Func.wf_ids hwf) hb'
    have h2 := block?_of_mem (Func.wf_ids hwf) hemem
    rw [Def.phi.inj h, h1] at h2
    cases h2
    rw [entry_phis hwf he] at hφ
    cases hφ
  · cases h

theorem enterOpt_nil {env : Env} {prev : Option Nat} {blk : Block} (h : blk.phis = []) :
    enterOpt env prev blk = some env := by
  simp [enterOpt, h]

/-- Entering a block whose kept phis read values equal to the input's: the output's environment
    still binds less, and only output values. -/
theorem enter_sub {f' : Func} {σ : NatMap Operand} {env' env : Env} (hsub : EnvSub env' env)
    (hds : DomSub f' env') {ib ob : Block} (hob : ob ∈ f'.blocks) {q : Nat}
    (hS : Sub (fun φ φ' => φ' = mapPhi σ φ ∧ ∀ o, inc φ q = some o → opVal env (subst σ o) = opVal env o)
      (fun φ => (defsOf f').find? φ.dst = none) ib.phis ob.phis)
    (hnd : (ib.phis.map (·.dst)).Nodup) {e₁' e₁ : Env} (he' : enterOpt env' (some q) ob = some e₁')
    (he : enterOpt env (some q) ib = some e₁) : EnvSub e₁' e₁ ∧ DomSub f' e₁' := by
  obtain ⟨vals', hF2', hlen', rfl⟩ := enterOpt_spec he'
  obtain ⟨vals, hF2, hlen, rfl⟩ := enterOpt_spec he
  refine ⟨fun k v hk => ?_, fun k hk => ?_⟩
  · rcases fold_get_cases _ _ _ _ hk with ⟨x, hx, hxk, hxv⟩ | ⟨henv, hkn⟩
    · obtain ⟨φ', hφ', hx1, hgv⟩ := zip_map_forall₂ hF2' hx
      obtain ⟨φ, hφ, rfl, hal⟩ := hS.mem_right φ' hφ'
      simp only [Option.bind_eq_bind, Option.bind_some] at hgv
      obtain ⟨o', hinc', hov'⟩ := Option.bind_eq_some_iff.mp hgv
      rw [inc_mapPhi] at hinc'
      obtain ⟨o, hinc, rfl⟩ := Option.map_eq_some_iff.mp hinc'
      have hov := (hal o hinc) ▸ hsub.opVal hov'
      obtain ⟨o2, v2, hinc2, hov2, hget⟩ := enter_val hF2 hlen hnd hφ
      rw [hinc] at hinc2
      cases hinc2
      rw [hov] at hov2
      cases hov2
      rw [← hxk, hx1, hxv, hx1]
      exact hget
    · rw [fold_get_not _ _ _ ?_]
      · exact hsub k v henv
      rw [enter_keys hlen]
      intro hkm
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hkm
      rcases hS.mem_left φ hφ with hdel | ⟨φ', hφ', rfl, _⟩
      · have := hds φ.dst (by rw [henv]; rfl)
        rw [hdel] at this; cases this
      · apply hkn
        rw [enter_keys hlen']
        exact List.mem_map.mpr ⟨_, hφ', rfl⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    rcases fold_get_cases _ _ _ _ hv with ⟨x, hx, hxk, _⟩ | ⟨henv, _⟩
    · obtain ⟨φ', hφ', hx1, _⟩ := zip_map_forall₂ hF2' hx
      rw [← hxk, hx1]
      exact defsOf_isSome (phi_def hob hφ')
    · exact hds k (by rw [henv]; rfl)

/-- A pure instruction's statement other than `clz` runs to its word. -/
theorem runStmtO_pure_of {o : Oracle} {c : Ctx} {env : Env} {st : Stmt} {p : PureInst}
    (hp : pureInst? st.inst = some p) (hc : noClz p = true) {xs : List Nat}
    (hargs : ArgsAre env p.args xs) : runStmtO o c env st = pure [.int p.bits (p.evalOn xs)] := by
  have hrun : runStmtO o c env st = runInst c env st.inst := by
    unfold runStmtO
    split
    · next heq => rw [heq] at hp; simp [pureInst?] at hp
    · rfl
  rw [hrun, ← pureInst?_toInst hp]
  exact Schemas.runInst_pure (noClz_ne hc) hargs

theorem returns_pure_val {α : Type} {P : α → Prop} {a : α} {x : FeM α} (hx : x = pure a)
    (h : Returns P x) : P a :=
  h default someWorld a someWorld (by rw [hx]; rfl)

/-! ## The simulation -/

section sim

variable {m : Mode} {f : Func} {s : FuncSnap} {F : StepFacts} {pairs : List (Line × Line)}
  {deleted : List Line} {σ : NatMap Operand}

/-- What the simulation uses: the check's facts, the input well formed, SCCP's facts in
    `sccp_fold`. -/
structure SF (sig : Sigs) (syms : List String) (m : Mode) (f : Func) (s : FuncSnap)
    (F : StepFacts) (pairs : List (Line × Line)) (deleted : List Line) (σ : NatMap Operand) :
    Prop where
  A : AF m f s F pairs deleted σ
  wf : f.wf sig syms = true
  mode : m.Ok
  sccp : m = .sccp → SccpSpec f (ctxOf m f s F)

variable (Sf : SF sig syms m f s F pairs deleted σ)
include Sf

theorem SF.hv : (domTree f).valid f = true := by
  have := Sf.A.ssaIn; simp only [ssaOk, Bool.and_eq_true] at this; exact this.1

theorem SF.hs : ssa f (domTree f) = true := by
  have := Sf.A.ssaIn; simp only [ssaOk, Bool.and_eq_true] at this; exact this.2

theorem SF.hv' : (domTree s.func).valid s.func = true := by
  have := Sf.A.ssaOut; simp only [ssaOk, Bool.and_eq_true] at this; exact this.1

theorem SF.hs' : ssa s.func (domTree s.func) = true := by
  have := Sf.A.ssaOut; simp only [ssaOk, Bool.and_eq_true] at this; exact this.2

theorem SF.wf' : s.func.wf sig syms = true := Sf.A.wf' Sf.wf

theorem SF.cs_empty (h : m ≠ .sccp) : (ctxOf m f s F).cs = .empty := by
  rcases Sf.mode with rfl | rfl | rfl | ⟨_, _, rfl⟩
  · rfl
  · exact absurd rfl h
  · rfl
  · rfl

/-- GVN's certificate, which the check checks. -/
theorem SF.cert {cls : List (Nat × Operand)} {pts : List (Nat × Nat × Term)} (hm : m = .gvn cls pts) :
    (ctxOf m f s F).clsOk cls = true ∧ (ctxOf m f s F).ptOk pts = true := by
  have := Sf.A.cert
  rw [hm] at this ⊢
  simpa [Mode.certOk] using this

omit Sf in
/-- The input's invariants at point `(b, k)`. -/
structure InPt (sig : Sigs) (syms : List String) (m : Mode) (f : Func) (s : FuncSnap)
    (F : StepFacts) (c : Ctx) (e : Env) (b k : Nat) : Prop where
  side : SidePt sig syms f e b k
  kb : KBHolds (ctxOf m f s F).K e
  cs : CHolds (ctxOf m f s F).cs e
  sc : m = .sccp → ((ctxOf m f s F).E.find? b).isSome = true ∧ TPI (ctxOf m f s F) f e b
  gv : ∀ cls pts, m = .gvn cls pts → GInv f cls e b k ∧ PInv f pts e b k
  sy : SymInv c f e

omit Sf in
/-- The relation at a point: the input at `(b, k)`, the output at `(b, k')`. -/
def Mid (sig : Sigs) (syms : List String) (m : Mode) (f : Func) (s : FuncSnap) (F : StepFacts)
    (c : Ctx) (e' e : Env) (b k k' : Nat) : Prop :=
  EnvSub e' e ∧ DomSub s.func e' ∧ InPt sig syms m f s F c e b k ∧ SidePt sig syms s.func e' b k'

/-- The certificate's justifications hold at a point of the input. -/
theorem SF.gvn_entry (c : Ctx) {e : Env} {b k : Nat} (H : InPt sig syms m f s F c e b k) :
    ∀ cls pts, m = .gvn cls pts → ∀ v y, DomAt f (domTree f) b k v → y.wf = true →
      entryGvn (ctxOf m f s F) cls pts v y = true → opVal e y = opVal e (.var v) := by
  intro cls pts hm v y hv hyw h
  obtain ⟨hc, hp⟩ := Sf.cert hm
  exact entryGvn_sound rfl rfl rfl rfl (Sf.cs_empty (by rw [hm]; exact fun h => Mode.noConfusion h))
    hc hp c H.side H.kb (H.gv cls pts hm).1 (H.gv cls pts hm).2 hv hyw h

/-- An operand a kept statement reads has one value on both sides. -/
theorem SF.stmt_alias (c : Ctx) {e' e : Env} {b k k' : Nat} (hm : Mid sig syms m f s F c e' e b k k')
    {ib ob : Block} (hib : f.block? b = some ib) (hob : s.func.block? b = some ob) {st : Stmt}
    (hst : ib.body[k]? = some st) (hst' : ob.body[k']? = some (st.mapOps (subst σ)))
    (hp : (Line.stmt st, Line.stmt (st.mapOps (subst σ))) ∈ pairs) :
    ∀ a ∈ st.inst.args, opVal e (subst σ a) = opVal e a := by
  obtain ⟨hes, _, H, H'⟩ := hm
  have hobm := List.mem_of_find?_eq_some hob
  intro a ha
  have ha' : subst σ a ∈ (st.mapOps (subst σ)).inst.args := by
    simp only [Stmt.mapOps, Inst.args_mapOps]; exact List.mem_map_of_mem ha
  refine alias_use Sf.A Sf.mode H.side H' hes c H.kb H.cs (fun h => (H.sc h).2) (Sf.gvn_entry c H)
    (fun v hv => ?_) ((opsWf_block Sf.A.opsWf' hobm).2.1 _ (List.mem_of_getElem? hst') _ ha')
    (fun w hw => ?_) (fun v x hv hx => Sf.A.keys _ hp v (hv ▸ ha) x hx)
  · subst hv; exact stmt_operand Sf.wf Sf.hs hib H.side.reach hst ha
  · exact stmt_operand Sf.wf' Sf.hs' hob H'.reach hst' (hw ▸ ha')

/-- A statement keeps the input's invariants. -/
theorem SF.in_step (c : Ctx) {e : Env} {b k : Nat} (H : InPt sig syms m f s F c e b k) {ib : Block}
    (hib : f.block? b = some ib) {st : Stmt} (hst : ib.body[k]? = some st) {vals : List Val}
    (hiv : IntVals vals) (hpv : st.inst.pure = true → pureVals e st.inst = some vals)
    (hl : st.dsts.length = vals.length)
    (hsv : st.inst.isSym = true → ∃ sv, symVal c st.inst = some sv ∧ vals = [sv])
    (hkb : KBHolds (ctxOf m f s F).K ((st.dsts.zip vals).foldl bindStep e)) :
    InPt sig syms m f s F c ((st.dsts.zip vals).foldl bindStep e) b (k + 1) := by
  have S' : SidePt sig syms f ((st.dsts.zip vals).foldl bindStep e) b (k + 1) :=
    ⟨Sf.wf, Sf.hv, Sf.hs, H.side.blk, point_succ' Sf.wf hib hst H.side.pi hiv hl,
      pureInv_stmt Sf.wf Sf.hv Sf.hs hib H.side.reach hst H.side.pu hpv hl, H.side.anc⟩
  refine ⟨S', hkb,
    ?_, fun h => ⟨(H.sc h).1, tpi_stmt rfl rfl Sf.hv Sf.hs hib H.side.reach hst (H.sc h).2 _
      fun y hy => (List.of_mem_zip hy).1⟩, fun cls pts hm =>
      ⟨ginv_stmt rfl rfl rfl Sf.wf Sf.hs rfl (Sf.cert hm).1 c H.side (H.gv cls pts hm).1 H.sy hib hst
          hl hsv S' hkb,
        pinv_stmt rfl rfl Sf.wf Sf.hs (Sf.cert hm).2 H.side (H.gv cls pts hm).2 hib hst vals⟩,
      symInv_stmt H.side.uniq H.sy hib hst hsv⟩
  by_cases hms : m = .sccp
  · exact cholds_stmt rfl rfl (Sf.sccp hms) H.side c H.kb H.cs (H.sc hms).1 hib hst hpv hl
  · rw [Sf.cs_empty hms]; exact cholds_empty _

omit Sf in
/-- A statement keeps a side's invariants. -/
theorem SidePt.step {g : Func} {e : Env} {b k : Nat} (H : SidePt sig syms g e b k) {blk : Block}
    (hb : g.block? b = some blk) {st : Stmt} (hst : blk.body[k]? = some st) {vals : List Val}
    (hiv : IntVals vals) (hpv : st.inst.pure = true → pureVals e st.inst = some vals)
    (hl : st.dsts.length = vals.length) :
    SidePt sig syms g ((st.dsts.zip vals).foldl bindStep e) b (k + 1) :=
  ⟨H.wf, H.valid, H.ssa, H.blk, point_succ' H.wf hb hst H.pi hiv hl,
    pureInv_stmt H.wf H.valid H.ssa hb H.reach hst H.pu hpv hl, H.anc⟩

omit Sf in
theorem domSub_step {f' : Func} {e' : Env} (hds : DomSub f' e') {ob : Block} (hob : ob ∈ f'.blocks)
    {st : Stmt} (hst : st ∈ ob.body) (vals : List Val) :
    DomSub f' ((st.dsts.zip vals).foldl bindStep e') := fun k hk => by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
  rcases fold_get_cases _ _ _ _ hv with ⟨x, hx, rfl, _⟩ | ⟨he, _⟩
  · exact out_stmt_def hob hst (List.of_mem_zip hx).1
  · exact hds k (by rw [he]; rfl)

omit Sf in
/-- A symbol instruction runs to its value; any other, to anything. -/
theorem returns_symv {o : Oracle} (c : Ctx) (e : Env) (st : Stmt) :
    Returns (fun vals => st.inst.isSym = true → ∃ sv, symVal c st.inst = some sv ∧ vals = [sv])
      (runStmtO o c e st) := by
  by_cases h : st.inst.isSym = true
  · exact Returns.mono (returns_sym c e h) fun _ hv _ => hv
  · exact fun _ _ _ _ _ h' => absurd h' h

omit Sf in
theorem pure_of_isSym {i : Inst} (h : i.isSym = true) : i.pure = false := by
  cases i <;> simp_all [Inst.isSym, Inst.pure]

omit Sf in
/-- A symbol instruction of a well-formed statement, in a context with the section's symbols,
    runs to its value, a word, and leaves the world as it was. -/
theorem runStmtO_sym {o : Oracle} {c : Ctx} (e : Env) (hc : c.Has syms) {st : Stmt} {n : Nat}
    (hw : st.inst.wf sig syms n = true) (h : st.inst.isSym = true) :
    ∃ sv x, symVal c st.inst = some sv ∧ runStmtO o c e st = pure [sv] ∧ sv = .int 256 x := by
  rcases st with ⟨dsts, inst⟩
  cases inst <;> simp only [Inst.isSym, Bool.false_eq_true] at h
  case symAddr x =>
    simp only [Inst.wf, Bool.and_eq_true, List.contains_iff_mem] at hw
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hc _ hw.2)
    exact ⟨.int 256 p.1, p.1, by simp [symVal, hp], by simp [runStmtO, runInst, hp]; try rfl, rfl⟩
  case symSize x =>
    simp only [Inst.wf, Bool.and_eq_true, List.contains_iff_mem] at hw
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hc _ hw.2)
    exact ⟨.int 256 p.2, p.2, by simp [symVal, hp], by simp [runStmtO, runInst, hp]; try rfl, rfl⟩
  case funcPtr x =>
    simp only [Inst.wf, Bool.and_eq_true, List.contains_iff_mem] at hw
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hc _ hw.2)
    exact ⟨.int 256 p.1, p.1, by simp [symVal, hp], by simp [runStmtO, runInst, hp]; try rfl, rfl⟩

omit Sf in
theorem isSym_pure {i : Inst} {p : PureInst} (h : pureInst? i = some p) : i.isSym = false := by
  cases i <;> simp_all [pureInst?, Inst.isSym]

omit Sf in
theorem envSub_bind1 {e' e : Env} (h : EnvSub e' e) (d : Nat × Ty) {v' v : Val}
    (hv : v'.as d.2 = v.as d.2) :
    EnvSub (([d].zip [v']).foldl bindStep e') (([d].zip [v]).foldl bindStep e) := by
  intro k w hk
  simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, bindStep,
    env_insert_get] at hk ⊢
  split at hk
  · rw [if_pos ‹_›, ← hv]; exact hk
  · rw [if_neg ‹_›]; exact h k w hk

omit Sf in
theorem drop_cons_spec {α : Type} {l rest : List α} {a : α} {k : Nat} (h : l.drop k = a :: rest) :
    k < l.length ∧ l[k]? = some a ∧ l.drop (k + 1) = rest := by
  have hlt : k < l.length := by
    rcases Nat.lt_or_ge k l.length with h' | h'
    · exact h'
    · rw [List.drop_eq_nil_of_le h'] at h; cases h
  rw [List.drop_eq_getElem_cons hlt] at h
  simp only [List.cons.injEq] at h
  exact ⟨hlt, by rw [List.getElem?_eq_getElem hlt, h.1], h.2⟩

omit Sf in
/-- The simulation: the same block entered from the same block, with both sides' invariants. -/
def RS (m : Mode) (f : Func) (s : FuncSnap) (F : StepFacts) (c : Ctx) (s' s0 : BState) : Prop :=
  s'.2 = s0.2 ∧ EnvSub s'.1 s0.1 ∧ DomSub s.func s'.1 ∧ SymInv c f s0.1 ∧
  BlockInv f (domTree f) s0 ∧ BlockPure f (domTree f) s0 ∧ KBHolds (ctxOf m f s F).K s0.1 ∧
  CHolds (ctxOf m f s F).cs s0.1 ∧ AncReach (domTree f) s0.2.2 ∧
  BlockInv s.func (domTree s.func) s' ∧ BlockPure s.func (domTree s.func) s' ∧
  AncReach (domTree s.func) s0.2.2 ∧
  (∀ p, s0.2.1 = some p → AncReach (domTree f) p ∧ AncReach (domTree s.func) p ∧
    (m = .sccp → edgeExec (ctxOf m f s F).inB (ctxOf m f s F).E (ctxOf m f s F).dead p s0.2.2 = true ∧
      TPI (ctxOf m f s F) f s0.1 p) ∧
    (∀ cls pts, m = .gvn cls pts → ∀ pblk, f.block? p = some pblk →
      GInv f cls s0.1 p pblk.body.length ∧ PInv f pts s0.1 p pblk.body.length)) ∧
  (m = .sccp → ((ctxOf m f s F).E.find? s0.2.2).isSome = true)

omit Sf in
theorem Sub.mono_mem {α β : Type} {K K' : α → β → Prop} {Dl Dl' : α → Prop} :
    ∀ {l : List α} {l' : List β}, (∀ a ∈ l, ∀ b ∈ l', K a b → K' a b) → (∀ a ∈ l, Dl a → Dl' a) →
      Sub K Dl l l' → Sub K' Dl' l l'
  | _, _, _, _, .nil => .nil
  | _, _, hK, hD, .keep h hs => .keep (hK _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) h)
      (Sub.mono_mem (fun a ha b hb => hK a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
        (fun a ha => hD a (List.mem_cons_of_mem _ ha)) hs)
  | _, _, hK, hD, .drop h hs => .drop (hD _ (List.mem_cons_self ..) h)
      (Sub.mono_mem (fun a ha b hb => hK a (List.mem_cons_of_mem _ ha) b hb)
        (fun a ha => hD a (List.mem_cons_of_mem _ ha)) hs)

omit Sf in
theorem Sub.nil_left {α β : Type} {K : α → β → Prop} {Dl : α → Prop} :
    ∀ {l' : List β}, Sub K Dl [] l' → l' = []
  | _, .nil => rfl

omit Sf in
/-- A reachable block without an immediate dominator is the entry. -/
theorem root_is_entry {g : Func} (hv : (domTree g).valid g = true) {b : Nat} {blk : Block}
    (hb : g.block? b = some blk) (hr : ((domTree g).reach.find? b).isSome = true)
    (hroot : (domTree g).idom.find? b = none) : ∃ e, g.blocks.head? = some e ∧ b = e.id := by
  have hmem := List.mem_of_find?_eq_some hb
  have hid : blk.id = b := by simpa using List.find?_some hb
  cases h0 : g.blocks.head? with
  | none => rw [List.head?_eq_none_iff] at h0; rw [h0] at hmem; cases hmem
  | some e0 =>
    refine ⟨e0, rfl, ?_⟩
    have hv' := hv
    simp only [DomTree.valid, h0, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Option.isNone_iff_eq_none, beq_iff_eq] at hv'
    rcases hv'.1.2 blk hmem with h1 | ⟨h1 | h1, _⟩
    · rw [hid, hr] at h1; cases h1
    · rw [← hid, h1]
    · rw [hid, hroot] at h1; cases h1

/-- Entering the block of a related state. -/
theorem SF.enter_approx (c : Ctx) {env' env : Env} {prev : Option Nat} {b : Nat}
    (hR : RS m f s F c (env', prev, b) (env, prev, b)) {ib ob : Block}
    (hib : f.block? b = some ib) (hob : s.func.block? b = some ob) (B : BF pairs deleted ib ob) :
    Approx (fun e₁' e₁ => Mid sig syms m f s F c e₁' e₁ b 0 0) (enter env' prev ob) (enter env prev ib) := by
  obtain ⟨_, hes, hds, hsy, hbi, hbp, hkb, hcs, hanc, hbi', hbp', hanc', hprev, hexb⟩ := hR
  simp only at hes hds hsy hbi hbp hkb hcs hanc hbi' hbp' hanc' hprev hexb
  have hmem := List.mem_of_find?_eq_some hib
  have hobm := List.mem_of_find?_eq_some hob
  have hid : ib.id = b := by simpa using List.find?_some hib
  have hid' : ob.id = b := by simpa using List.find?_some hob
  have hU := UniqueDefs.of_ssa Sf.hs
  rw [enter_eq, enter_eq]
  refine Approx.lift fun e₁' he₁' => ?_
  -- the input enters, and the output binds less
  obtain ⟨e₁, he₁, hes₁, hds₁, hcs₁, htpi₁, hgv₁⟩ : ∃ e₁, enterOpt env prev ib = some e₁ ∧
      EnvSub e₁' e₁ ∧ DomSub s.func e₁' ∧ CHolds (ctxOf m f s F).cs e₁ ∧
      (m = .sccp → TPI (ctxOf m f s F) f e₁ b) ∧
      (∀ cls pts, m = .gvn cls pts → GInv f cls e₁ b 0 ∧ PInv f pts e₁ b 0) := by
    cases prev with
    | none =>
      have hph := phis_nil_of_root Sf.wf Sf.hv hib hbi.2.2.1 hbi.2.2.2
      have hph' : ob.phis = [] := by
        have := B.phis; rw [hph] at this; exact this.nil_left
      rw [enterOpt_nil hph'] at he₁'
      cases he₁'
      refine ⟨env, enterOpt_nil hph, hes, hds, hcs, fun _ => ?_, fun cls pts hm =>
        ⟨ginv_root rfl Sf.hs (Sf.cert hm).1 env hbi.2.2.2 hib hph,
          pinv_root rfl Sf.hs (Sf.cert hm).2 env hbi.2.2.2 hib hph⟩⟩
      obtain ⟨e0, he0, rfl⟩ := root_is_entry Sf.hv hib hbi.2.2.1 hbi.2.2.2
      exact tpi_root Sf.wf Sf.hv he0 env
    | some q =>
      obtain ⟨e₁, he₁⟩ := enter_total Sf.wf Sf.hs hbi hib
      obtain ⟨hancq, hancq', hsq, hgq⟩ := hprev q rfl
      have hqr := hbi.2.2.2.1
      obtain ⟨qblk, hqb, _⟩ := hbi.2.2.2.2.1
      have hqr' := hbi'.2.2.2.1
      obtain ⟨qblk', hqb', _⟩ := hbi'.2.2.2.2.1
      have SP := sidePt_prev Sf.wf Sf.hv Sf.hs hbi hbp hancq hqb
      have SP' := sidePt_prev Sf.wf' Sf.hv' Sf.hs' hbi' hbp' hancq' hqb'
      have hssa := (ssa_block Sf.hs hmem (hid ▸ hbi.2.2.1)).1
      have hssa' := (ssa_block Sf.hs' hobm (hid' ▸ hbi'.2.2.1)).1
      have hS : Sub (fun φ φ' => φ' = mapPhi σ φ ∧ ∀ o, inc φ q = some o →
          opVal env (subst σ o) = opVal env o) (fun φ => (defsOf s.func).find? φ.dst = none)
          ib.phis ob.phis := by
        refine Sub.mono_mem (fun φ hφ φ' hφ' hp => ⟨Sf.A.phi hp, fun o hinc => ?_⟩)
          (fun φ _ hd => Sf.A.fresh _ (List.mem_flatMap.mpr ⟨_, hd, List.mem_singleton_self _⟩))
          B.phis
        have hφe := Sf.A.phi hp
        have hin := inc_mem hinc
        have hin' : (subst σ o, q) ∈ φ'.incoming := by
          rw [hφe]; exact List.mem_map.mpr ⟨(o, q), hin, rfl⟩
        exact alias_use Sf.A Sf.mode SP SP' hes c hkb hcs (fun h => (hsq h).2)
          (fun cls pts hm v y hv hyw h => entryGvn_sound rfl rfl rfl rfl
            (Sf.cs_empty (by rw [hm]; exact fun h => Mode.noConfusion h)) (Sf.cert hm).1 (Sf.cert hm).2
            c SP hkb (hgq cls pts hm qblk hqb).1 (hgq cls pts hm qblk hqb).2 hv hyw h)
          (fun v hv => domAt_of_phiUse Sf.wf hqb (hv ▸ hssa φ hφ _ hin hqr))
          ((opsWf_block Sf.A.opsWf' hobm).1 φ' hφ' _ hin')
          (fun w hw => domAt_of_phiUse Sf.wf' hqb' (hw ▸ hssa' φ' hφ' _ hin' hqr'))
          (fun v x hv hx => Sf.A.keys _ hp v (by
            simp only [lineOps]; exact List.mem_map.mpr ⟨(o, q), hin, by rw [hv]⟩) x hx)
      obtain ⟨hs₁, hd₁⟩ := enter_sub hes hds hobm hS (hU.phis hmem) he₁' he₁
      refine ⟨e₁, he₁, hs₁, hd₁, ?_, fun h => ?_, fun cls pts hm => ?_⟩
      · by_cases hms : m = .sccp
        · exact cholds_enter rfl rfl (Sf.sccp hms) Sf.wf Sf.hs hbi.1 hcs (hexb hms) (hsq hms).1 hib he₁
        · rw [Sf.cs_empty hms]; exact cholds_empty _
      · exact tpi_enter rfl rfl rfl Sf.wf Sf.hv Sf.hs hbi (hsq h).2 (hsq h).1 hib he₁
      · have hW₁ : Words f e₁ b 0 := words_of_point (returns_lift_some (P := PointInv f (domTree f) b 0)
          (by rw [← he₁, ← enter_eq]; exact point_zero Sf.wf Sf.hv hbi hib))
        exact ⟨ginv_enter rfl rfl rfl Sf.wf Sf.hs (Sf.cert hm).1 hbi hqb SP (hgq cls pts hm qblk hqb).1
            hib he₁,
          pinv_enter rfl rfl rfl Sf.wf Sf.hs rfl (Sf.cs_empty (by rw [hm]; exact fun h => Mode.noConfusion h))
            (Sf.cert hm).2 c hbi hqb SP hkb (hgq cls pts hm qblk hqb).2 hib he₁ hW₁⟩
  refine ⟨e₁, he₁, hes₁, hds₁, ⟨⟨Sf.wf, Sf.hv, Sf.hs, ⟨ib, hib⟩,
      returns_lift_some (P := PointInv f (domTree f) b 0)
        (by rw [← he₁, ← enter_eq]; exact point_zero Sf.wf Sf.hv hbi hib),
      returns_lift_some (P := PureInv f (domTree f) b 0)
        (by rw [← he₁, ← enter_eq]; exact pureInv_enter Sf.wf Sf.hv Sf.hs hbi hbp hib), hanc⟩,
    returns_lift_some (P := KBHolds (ctxOf m f s F).K)
      (by rw [← he₁, ← enter_eq]; exact kb_enter Sf.wf Sf.hs Sf.A.kb hbi.1 hkb hib),
    hcs₁, fun h => ⟨hexb h, htpi₁ h⟩, hgv₁, by
      obtain ⟨vals, _, _, rfl⟩ := enterOpt_spec he₁
      exact symInv_enter hU hsy hib vals⟩, ⟨Sf.wf', Sf.hv', Sf.hs', ⟨ob, hob⟩,
      returns_lift_some (P := PointInv s.func (domTree s.func) b 0)
        (by rw [← he₁', ← enter_eq]; exact point_zero Sf.wf' Sf.hv' hbi' hob),
      returns_lift_some (P := PureInv s.func (domTree s.func) b 0)
        (by rw [← he₁', ← enter_eq]; exact pureInv_enter Sf.wf' Sf.hv' Sf.hs' hbi' hbp' hob),
      hanc'⟩⟩

end sim

end Fe.Sonatina.Steps.Schemas
