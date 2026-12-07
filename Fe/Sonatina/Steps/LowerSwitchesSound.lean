import Fe.Sonatina.Steps.SpillStepSound

/-!
# `lower_switches` on `ExecSp`

The simulation (`LSCtx.R`, with the input's `BlockInv`): the output at an input block `b`,
entered from `p'`, is the input at `b` entered from the block `p'` stands for (`lab`: itself,
or a leaf's switch); the output at a node `n` of the tree of the switch of block `r`, on the
interval `[a, b)`, is the input entering `t` from `r`, where the input's scrutinee `v` lies in
`[a, b)` and `t` is the input table's target for `v`.  The output's environment agrees with the
input's on every value the input mentions (`Agree`); it also binds the trees' fresh `lt`
results.

A block of the input steps with the input's: its statements in an environment that agrees
(`ExecSpBody.agree`, then the statements the two share by `ExecSpBody.refl_inv`, with the input's
point invariant: `ls_body`).  A lowered switch's block then runs the output's `lt` and `br` to a
node of an interval holding `v`, where the input's table goes to `t`: the havocs around the `lt`
are the input's at the end of its statements (`ExecSpBody.havoc_end`), and its `br_table` runs
at that world.  A node steps alone, the input staying where it is: an internal node binds its
`lt` and narrows the interval, a leaf goes to the table's target for `v`, which on its interval
is the input's (`leafOk_sel`), and arrives as from `r`; the node's havocs are the input's before
the block it is related to (`ExecSpBlocks.havoc_front`).
-/

namespace Fe.Sonatina.Steps

open Ethereum Fe Fe.EVM

/-! ## The values the input mentions -/

namespace LSCtx

/-- `o` is an immediate or a value the input mentions. -/
def inV (X : LSCtx) (o : Operand) : Prop := ∀ u, o = .var u → (X.V.find? u).isSome = true

/-- The environments agree on every value the input mentions. -/
def Agree (X : LSCtx) (env' env : Env) : Prop :=
  ∀ k, (X.V.find? k).isSome = true → env'[k]? = env[k]?

variable {X : LSCtx}

theorem Agree.opVal {env' env : Env} (h : X.Agree env' env) {o : Operand} (ho : X.inV o) :
    opVal env' o = opVal env o := by
  cases o with
  | var u => exact h u (ho u rfl)
  | imm => rfl

theorem Agree.fold {env' env : Env} (h : X.Agree env' env) :
    ∀ l : List ((Nat × Ty) × Val), X.Agree (l.foldl bindStep env') (l.foldl bindStep env)
  | [] => h
  | x :: l => by
    rw [List.foldl_cons, List.foldl_cons]
    refine Agree.fold (fun k hk => ?_) l
    unfold bindStep
    rw [env_insert_get, env_insert_get]
    split
    · rfl
    · exact h k hk

theorem Agree.insert_fresh {env' env : Env} (h : X.Agree env' env) {d : Nat}
    (hd : X.fresh d = true) (v : Val) : X.Agree (env'.insert d v) env := fun k hk => by
  rw [env_insert_get]
  split
  · next e =>
    subst e
    rw [LSCtx.fresh, Option.isNone_iff_eq_none] at hd
    rw [hd] at hk
    cases hk
  · exact h k hk

end LSCtx

theorem LSCtx.of_V {f f' : Func} {u : Nat} (h : u ∈ funcVars f) :
    ((LSCtx.of f f').V.find? u).isSome = true := by
  show ((NatMap.ofList ((funcVars f).map (·, ()))).find? u).isSome = true
  rw [NatMap.find?_ofList, List.lookup_isSome_iff]
  exact ⟨(u, ()), List.mem_map_of_mem h, by simp⟩

theorem LSCtx.of_B (f f' : Func) (id : Nat) : (LSCtx.of f f').B.find? id = f.block? id := by
  show (NatMap.ofListBy (·.id) f.blocks).find? id = _
  rw [NatMap.find?_ofListBy]; rfl

theorem LSCtx.of_B' (f f' : Func) (id : Nat) : (LSCtx.of f f').B'.find? id = f'.block? id := by
  show (NatMap.ofListBy (·.id) f'.blocks).find? id = _
  rw [NatMap.find?_ofListBy]; rfl

theorem opVar_mem {o : Operand} {u : Nat} {l : List Operand} (ho : o ∈ l) (hu : o = .var u) :
    u ∈ l.filterMap opVar :=
  List.mem_filterMap.mpr ⟨o, ho, by rw [hu]; rfl⟩

theorem vars_stmt {f : Func} {b : Block} (hb : b ∈ f.blocks) {s : Stmt} (hs : s ∈ b.body)
    {o : Operand} (ho : o ∈ s.inst.args) {u : Nat} (hu : o = .var u) : u ∈ funcVars f := by
  unfold funcVars
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, ?_⟩)
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, ?_⟩))
  exact List.mem_append_right _ (opVar_mem ho hu)

theorem vars_term {f : Func} {b : Block} (hb : b ∈ f.blocks) {o : Operand} (ho : o ∈ b.term.args)
    {u : Nat} (hu : o = .var u) : u ∈ funcVars f := by
  unfold funcVars
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_append_right _
    (opVar_mem ho hu)⟩)

theorem vars_phi {f : Func} {b : Block} (hb : b ∈ f.blocks) {φ : Phi} (hφ : φ ∈ b.phis)
    {p : Operand × Nat} (hp : p ∈ φ.incoming) {u : Nat} (hu : p.1 = .var u) : u ∈ funcVars f := by
  unfold funcVars
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, ?_⟩)
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨φ, hφ, ?_⟩))
  exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨p, hp, by rw [hu]; rfl⟩)

/-! ## Runs in agreeing environments -/

theorem mapM_congr' {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {F G : α → m β} :
    ∀ {l : List α}, (∀ a ∈ l, F a = G a) → l.mapM F = l.mapM G
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..),
      mapM_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

section congr

variable {env' env : Env}

theorem ev_congr_env {o : Operand} (h : opVal env' o = opVal env o) :
    evalOperand env' o = evalOperand env o ∧ evalInt env' o = evalInt env o ∧
      evalWord env' o = evalWord env o := by
  have hi : evalInt env' o = evalInt env o := by
    rw [evalInt_eq, evalInt_eq]; unfold intVal; rw [h]
  exact ⟨by rw [evalOperand_eq, evalOperand_eq, h], hi, by unfold evalWord; rw [hi]⟩

theorem runInst_congr (c : Ctx) (i : Inst) (h : ∀ o ∈ i.args, opVal env' o = opVal env o) :
    runInst c env' i = runInst c env i := by
  have E := fun o ho => ev_congr_env (env' := env') (env := env) (o := o) (h o ho)
  cases i
  case evm op args =>
    simp only [runInst]
    rw [mapM_congr' (l := args) fun o ho => (E o ho).2.2]
  case keccakWords ws =>
    simp only [runInst]
    rw [mapM_congr' (l := ws) fun o ho => (E o ho).2.2]
  case call => rfl
  case select c a b =>
    simp only [Inst.args, List.forall_mem_cons] at E
    simp only [runInst, E.1.2.1]
    congr 1; funext x; rcases x with ⟨_, n⟩
    cases hc : (n != 0) <;> simp only [Bool.false_eq_true, ↓reduceIte, E.2.1.1, E.2.2.1]
  all_goals simp only [Inst.args, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true] at E
  all_goals simp only [runInst, evalPair, E]

/-- A terminator's result with its environment replaced. -/
def Next.reenv (e : Env) : Next → Next
  | .goto _ d => .goto e d
  | .done v => .done v

theorem runTerm_congr (t : Term) (h : ∀ o ∈ t.args, opVal env' o = opVal env o) :
    runTerm env' t = runTerm env t >>= fun n => pure (n.reenv env') := by
  have E := fun o ho => ev_congr_env (env' := env') (env := env) (o := o) (h o ho)
  cases t
  case jump d => simp only [runTerm, pure_bind, Next.reenv]
  case br cnd nz z =>
    have Ec := E cnd (by simp [Term.args])
    simp only [runTerm, Ec.2.1, bind_assoc, pure_bind, Next.reenv]
  case brTable sc d cs =>
    have Es := E sc (List.mem_cons_self ..)
    have Ec : ∀ c ∈ cs, evalInt env' c.1 = evalInt env c.1 := fun c hc =>
      (E c.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem hc))).2.1
    simp only [runTerm, Es.2.1, bind_assoc]
    congr 1; funext x; rcases x with ⟨_, v⟩
    dsimp only
    congr 1
    · apply mapM_congr'
      rintro ⟨o, dest⟩ hc
      have := Ec _ hc
      dsimp only at this ⊢
      rw [this]
    · funext vals
      split
      · simp only [pure_bind, Next.reenv]
      · rfl
  case ret vs =>
    simp only [runTerm, bind_assoc, pure_bind, Next.reenv]
    rw [mapM_congr' (l := vs) fun o ho => (E o ho).1]
  case evmReturn a l =>
    have Ea := E a (by simp [Term.args])
    have El := E l (by simp [Term.args])
    simp only [runTerm, Ea.2.2, El.2.2, bind_assoc]
    congr 1
  case evmRevert a l =>
    have Ea := E a (by simp [Term.args])
    have El := E l (by simp [Term.args])
    simp only [runTerm, Ea.2.2, El.2.2, bind_assoc]
    congr 1
  case evmSelfDestruct a =>
    have Ea := E a (by simp [Term.args])
    simp only [runTerm, Ea.2.2, bind_assoc]
    congr 1; funext x; congr 1; funext e; exact e.elim
  case evmStop =>
    simp only [runTerm, bind_assoc]
    congr 1; funext e; exact e.elim
  case evmInvalid =>
    simp only [runTerm, bind_assoc]
    congr 1; funext e; exact e.elim
  case unreachable =>
    simp only [runTerm, bind_assoc]
    congr 1; funext e; exact e.elim

/-- A terminator run in an agreeing environment: its targets and values are the input's. -/
theorem approx_runTerm_agree {t : Term} (h : ∀ o ∈ t.args, opVal env' o = opVal env o)
    (he : EnvInt env) :
    Approx (fun n' n => match n', n with
      | .goto e' d', .goto e d => e' = env' ∧ e = env ∧ d' = d ∧ d ∈ t.succs
      | .done v', .done v => v' = v
      | _, _ => False) (runTerm env' t) (runTerm env t) := by
  rw [runTerm_congr t h]
  conv => rhs; rw [← bind_pure (runTerm env t)]
  refine Approx.bind (Approx.strengthen (Approx.runTerm env t) (returns_runTerm he t))
    fun n' n ⟨e, hn⟩ => ?_
  subst e
  refine Approx.pure ?_
  cases n' with
  | goto e d => obtain ⟨rfl, hd⟩ := hn; exact ⟨rfl, rfl, rfl, hd⟩
  | done v => rfl

end congr

/-! ## Statements in agreeing environments -/

/-- Two outcomes of statements alike: environments that agree, at one world, or one exit. -/
def AgreeOut (X : LSCtx) : Except (Exit World) (Env × World) → Except (Exit World) (Env × World) →
    Prop
  | .ok (a₁, w₁), .ok (a, w₂) => X.Agree a₁ a ∧ w₁ = w₂
  | .error x₁, .error x => x₁ = x
  | _, _ => False

/-- Statements run from agreeing environments, with the same calls and worlds, to agreeing
    environments. -/
theorem ExecSpBody.agree {X : LSCtx} {E : SpEnv} {Cl : SpCallRel} {fn : String} {inh : List Nat}
    {sl : Bool} {e₁ : Env} {ss : List Stmt} {w : World} {out₁ : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl fn inh sl e₁ ss w out₁) (hv : ∀ s ∈ ss, ∀ a ∈ s.inst.args, X.inV a) :
    ∀ e, X.Agree e₁ e → ∃ out, ExecSpBody E Cl fn inh sl e ss w out ∧ AgreeOut X out₁ out :=
  match D with
  | .nil => fun e ha => ⟨_, .nil, ha, rfl⟩
  | .havoc hh h => fun e ha => by
    obtain ⟨out, hout, hres⟩ := ExecSpBody.agree h hv e ha
    exact ⟨out, .havoc hh hout, hres⟩
  | .step (s := s) hc hr hk hb hs' hsl h => fun e ha => by
    have hs := hv s (List.mem_cons_self ..)
    rw [runInst_congr E.c s.inst fun o ho => ha.opVal (hs o ho)] at hr
    obtain ⟨hl, hfold, -⟩ := bind_ok_spec hb
    obtain ⟨out, hout, hres⟩ := ExecSpBody.agree h (fun s' hs' => hv s' (List.mem_cons_of_mem _ hs'))
      _ (hfold ▸ ha.fold _)
    exact ⟨out, .step hc hr hk (bind_exec_of hl) hs' hsl hout, hres⟩
  | .exit (s := s) hc hr => fun e ha => by
    rw [runInst_congr E.c s.inst fun o ho => ha.opVal (hv s (List.mem_cons_self ..) o ho)] at hr
    exact ⟨_, .exit hc hr, rfl⟩
  | .clobber (s := s) hc hr hk => fun e ha => by
    rw [runInst_congr E.c s.inst fun o ho => ha.opVal (hv s (List.mem_cons_self ..) o ho)] at hr
    exact ⟨_, .clobber hc hr hk, rfl⟩
  | .call (s := s) (args := args) hi ha' hws hdis hg hb hs' hsl h => fun e ha => by
    have hs := hv s (List.mem_cons_self ..)
    simp only [hi, Inst.args] at hs
    rw [mapM_congr' fun a hm => (ev_congr_env (ha.opVal (hs a hm))).1] at ha'
    obtain ⟨hl, hfold, -⟩ := bind_ok_spec hb
    obtain ⟨out, hout, hres⟩ := ExecSpBody.agree h (fun s' hs' => hv s' (List.mem_cons_of_mem _ hs'))
      _ (hfold ▸ ha.fold _)
    exact ⟨out, .call hi ha' hws hdis hg (bind_exec_of hl) hs' hsl hout, hres⟩
  | .callExit (s := s) (args := args) hi ha' hws hdis hg => fun e ha => by
    have hs := hv s (List.mem_cons_self ..)
    simp only [hi, Inst.args] at hs
    rw [mapM_congr' fun a hm => (ev_congr_env (ha.opVal (hs a hm))).1] at ha'
    exact ⟨_, .callExit hi ha' hws hdis hg, rfl⟩

theorem forall₂_with_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      List.Forall₂ (fun a b => R a b ∧ b ∈ l₂) l₁ l₂
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons ⟨h, List.mem_cons_self ..⟩
      ((forall₂_with_mem t).imp fun _ _ ⟨h₁, h₂⟩ => ⟨h₁, List.mem_cons_of_mem _ h₂⟩)

namespace LSCtx

variable {X : LSCtx}

theorem phisOk_forall₂ {b : Nat} :
    ∀ {ps' ps : List Phi}, X.phisOk b ps' ps = true →
      List.Forall₂ (fun p' p => X.phiOk b p' p = true) ps' ps
  | [], [], _ => .nil
  | p' :: ps', p :: ps, h => by
    simp only [LSCtx.phisOk, Bool.and_eq_true] at h
    exact .cons h.1 (phisOk_forall₂ h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [LSCtx.phisOk] at h

theorem phisOk_dsts {b : Nat} :
    ∀ {ps' ps : List Phi}, X.phisOk b ps' ps = true →
      ps'.map (fun phi => (phi.dst, phi.ty)) = ps.map (fun phi => (phi.dst, phi.ty))
  | [], [], _ => rfl
  | p' :: ps', p :: ps, h => by
    simp only [LSCtx.phisOk, LSCtx.phiOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [List.map_cons, h.1.1.1.1, h.1.1.1.2, phisOk_dsts h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [LSCtx.phisOk] at h

/-- Entering a block whose phis the check accepts, in an agreeing environment, approximates
    entering the input's from the block its predecessor stands for. -/
theorem approx_enter {b : Nat} {b' bb : Block} (h : X.phisOk b b'.phis bb.phis = true)
    (hin : ∀ φ ∈ bb.phis, ∀ p ∈ φ.incoming, X.inV p.1) {env' env : Env} (ha : X.Agree env' env)
    (prev' : Option Nat) :
    Approx X.Agree (enter env' prev' b') (enter env (prev'.bind X.lab) bb) := by
  unfold enter
  rw [phisOk_dsts h]
  refine Approx.bind (R := List.Forall₂ Eq) (Approx.mapM_rel (P := fun p' p =>
      X.phiOk b p' p = true ∧ p ∈ bb.phis) ?_ ?_) fun vals' vals hv => ?_
  · intro p' p ⟨hp, hpm⟩
    simp only [LSCtx.phiOk, Bool.and_eq_true, List.all_eq_true] at hp
    obtain ⟨⟨_, hinc⟩, _⟩ := hp
    cases prev' with
    | none => exact Approx.stuck _
    | some q' =>
      dsimp only [Option.bind]
      rcases hf : p'.incoming.find? (·.2 == q') with _ | ⟨o, q''⟩
      · rw [hf]; exact Approx.stuck _
      rw [hf]
      have hq : q'' = q' := by simpa using List.find?_some hf
      subst hq
      have hl := hinc _ (List.mem_of_find?_eq_some hf)
      simp only at hl
      rcases hlab : X.lab q'' with _ | q
      · rw [hlab] at hl; cases hl
      rw [hlab] at hl
      dsimp only
      simp only [decide_eq_true_eq] at hl
      unfold inc at hl
      rcases hg : p.incoming.find? (·.2 == q) with _ | ⟨o', q₂⟩
      · rw [hg] at hl; cases hl
      rw [hg] at hl
      rw [hg]
      simp only [Option.map_some, Option.some.injEq] at hl
      subst hl
      dsimp only
      rw [(ev_congr_env (ha.opVal (hin p hpm _ (List.mem_of_find?_eq_some hg)))).1]
      exact Approx.evalOperand (EnvSub.refl env) _
  · exact forall₂_with_mem (phisOk_forall₂ h)
  · rw [List.forall₂_eq_eq_eq] at hv
    subst hv
    refine Approx.mono (bind_rel env' env _ _) fun a' a ⟨_, h₁, h₂⟩ => ?_
    subst h₁ h₂
    exact ha.fold _

theorem pivot?_spec {s : Operand} {st : Stmt} {c : Operand} {k : Nat}
    (h : X.pivot? s st c = some k) :
    ∃ d, st = ⟨[(d, .int 256)], .cmp .lt s (.imm 256 k)⟩ ∧ c = .var d ∧ X.fresh d = true := by
  rcases st with ⟨dsts, inst⟩
  unfold LSCtx.pivot? at h
  split at h
  · next d ty s' bits k' hd hi =>
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨rfl, rfl, rfl, rfl, hf⟩ := hc
      simp only at hd hi
      subst hd hi
      exact ⟨d, rfl, rfl, hf⟩
    · cases h
  · cases h

end LSCtx

/-! ## Tables on intervals -/

theorem look_some {cs : List (Operand × Nat)} {k t : Nat} (h : look cs k = some t) :
    ∃ c ∈ cs, c.1.immVal? = some k ∧ c.2 = t := by
  unfold look at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc, rfl⟩

/-- On its interval, a leaf's table goes where the input's does. -/
theorem leafOk_sel {a b v : Nat} {cs cs' : List (Operand × Nat)} (h : leafOk a b cs cs' = true)
    (hav : a ≤ v) (hvb : v < b) (D : Nat) :
    (look cs' v <|> some D) = some ((look cs v).getD D) := by
  simp only [leafOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h₁, h₂⟩ := h
  cases hl : look cs v with
  | some t =>
    obtain ⟨c, hc, hk, rfl⟩ := look_some hl
    have := h₂ c hc
    rw [hk] at this
    simp only [hav, hvb, and_self, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq] at this
    rw [this]; rfl
  | none =>
    cases hl' : look cs' v with
    | none => rfl
    | some t' =>
      obtain ⟨c, hc, hk, rfl⟩ := look_some hl'
      have := h₁ c hc
      rw [hk] at this
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      rw [hl] at this
      cases this.2

theorem mapM_pure {α β : Type} {F : α → FeM β} {g : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, F a = pure (g a)) → l.mapM F = pure (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (List.mem_cons_self ..),
      mapM_pure fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp only [pure_bind, List.map_cons]

theorem find_keys (v : Nat) : ∀ {cs : List (Operand × Nat)}, (∀ c ∈ cs, c.1.immVal?.isSome = true) →
    ((cs.map fun c => ((c.1.immVal?).getD 0, c.2)).find? (·.1 == v)).map (·.2) = look cs v
  | [], _ => rfl
  | c :: cs, h => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (h c (List.mem_cons_self ..))
    have ih := find_keys v (cs := cs) fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold look at ih ⊢
    simp only [List.map_cons, List.find?_cons, hk, Option.getD_some]
    by_cases hkv : k = v
    · subst hkv; simp
    · have : (k == v) = false := by simpa using hkv
      have h' : (some k == some v) = false := by simpa using hkv
      simp only [this, h']
      exact ih

/-- A table of immediate keys, its scrutinee an integer, goes to its target for the
    scrutinee's value. -/
theorem runTerm_table {env : Env} {sc : Operand} {d : Option Nat} {cs : List (Operand × Nat)}
    {bits v : Nat} (hs : intVal env sc = some (bits, v))
    (hk : ∀ c ∈ cs, c.1.immVal?.isSome = true) {t : Nat} (ht : (look cs v <|> d) = some t) :
    runTerm env (.brTable sc d cs) = pure (.goto env t) := by
  simp only [runTerm, evalInt_eq, hs, lift, pure_bind]
  rw [mapM_pure (g := fun c => ((c.1.immVal?).getD 0, c.2)) fun c hc => ?_]
  · simp only [pure_bind, find_keys v hk, ht]
  · rcases c with ⟨o, dest⟩
    obtain ⟨k, hk'⟩ := Option.isSome_iff_exists.mp (hk _ hc)
    cases o with
    | var => cases hk'
    | imm b k₀ =>
      simp only [Operand.immVal?, Option.some.injEq] at hk'
      subst hk'
      simp only [intVal, opVal, pure_bind, Option.getD_some, Operand.immVal?]

theorem intVal_lt {env : Env} (hw : EnvW env) {o : Operand} (ho : o.wf = true) {bits n : Nat}
    (h : intVal env o = some (bits, n)) : n < 2 ^ 256 := by
  cases o with
  | var u =>
    simp only [intVal, opVal] at h
    rcases hu : env[u]? with _ | val
    · rw [hu] at h; cases h
    obtain ⟨m, hm, rfl⟩ := hw u val hu
    rw [hu] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ hm
  | imm b k =>
    simp only [Operand.wf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ho
    simp only [intVal, opVal, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ ho.2

theorem enter_nil {env : Env} {prev : Option Nat} {b : Block} (h : b.phis = []) :
    enter env prev b = pure env := by
  simp [Fe.Sonatina.enter, h, Fe.Sonatina.bind]

/-! ## A tree node's `lt` and `br` -/

/-- An internal node's `lt`, run on its own. -/
theorem lt_run (o : Oracle) (c : Ctx) (env : Env) (d : Nat) (sc : Operand) (k v : Nat)
    (hs : intVal env sc = some (256, v)) :
    runBodyO o c env [⟨[(d, .int 256)], .cmp .lt sc (.imm 256 k)⟩] =
      pure (env.insert d (.int 256 (if v < k then 1 else 0))) := by
  have h1 : evalInt env sc = pure (256, v) := by rw [evalInt_eq, hs]; rfl
  have h2 : evalInt env (.imm 256 k) = pure (256, k) := rfl
  have hb : (bool (decide (v < k))).as (.int 256) = .int 256 (if v < k then 1 else 0) := by
    by_cases hvk : v < k <;> simp [hvk, bool, Val.as, Ty.bits]
  simp only [runBodyO, runStmtO, runInst, evalPair, h1, h2, pure_bind, beq_self_eq_true,
    ↓reduceIte, CmpOp.eval, Fe.Sonatina.bind, List.length_cons, List.length_nil,
    List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil, hb, map_pure,
    bind_pure_comp]

/-- An internal node's `br` on its `lt`'s result. -/
theorem br_run (env : Env) (d x lo hi : Nat) :
    runTerm (env.insert d (.int 256 x)) (.br (.var d) lo hi) =
      pure (.goto (env.insert d (.int 256 x)) (if x != 0 then lo else hi)) := by
  have h3 : evalInt (env.insert d (.int 256 x)) (.var d) = pure (256, x) := by
    rw [evalInt_eq]; simp [intVal, opVal]; rfl
  simp only [runTerm, h3, pure_bind]

/-- A derivation over the `lt` of a tree node: a slot havoc (one of the reserve where none may
    follow a statement), and the comparison bound. -/
theorem ExecSpBody.lt_inv {E : SpEnv} {Cl : SpCallRel} {fn : String} {inh : List Nat} {sl : Bool}
    {env : Env} {d : Nat} {sc : Operand} {k v : Nat} (hs : intVal env sc = some (256, v))
    {w : World} {out : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl fn inh sl env [⟨[(d, .int 256)], .cmp .lt sc (.imm 256 k)⟩] w out) :
    ∃ w₂, SlotHavoc E fn inh w w₂ ∧ (sl = false → Havoc (E.Res fn) inh w w₂) ∧
      out = .ok (env.insert d (.int 256 (if v < k then 1 else 0)), w₂) := by
  obtain ⟨w1, env1, hv, hvr, hrun, D'⟩ := ExecSpBody.pure_prefix (constO []) sl
    [⟨[(d, .int 256)], .cmp .lt sc (.imm 256 k)⟩] [] env w out (by simp [Inst.pure]) D
  obtain ⟨w2, hv2, rfl⟩ := ExecSpBody.nil_inv D'
  have h := hrun w
  rw [lt_run (constO []) E.c env d sc k v hs, Fe.M.exec_pure] at h
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  exact ⟨w2, hv.trans hv2.slot, fun h0 => (hvr h0).trans hv2, rfl⟩

/-! ## The simulation -/

namespace LSCtx

/-- The simulation relation: the output at an input block, entered from a block standing for
    the input's predecessor; or the output at a tree node, on an interval holding the input's
    scrutinee, where the input enters the table's target from the switch's block. -/
def R (X : LSCtx) (s' s : BState) : Prop :=
  X.Agree s'.1 s.1 ∧
  ((X.orig s'.2.2 = true ∧ s.2.2 = s'.2.2 ∧ s'.2.1.bind X.lab = s.2.1) ∨
   (∃ r sc D cs fuel a b v, X.nodeOk r sc D cs fuel a b s'.2.2 = true ∧ s.2.1 = some r ∧
     X.inV sc ∧ intVal s.1 sc = some (256, v) ∧ a ≤ v ∧ v < b ∧ s.2.2 = (look cs v).getD D))

end LSCtx

/-- A block's statements, run by the output in an environment that agrees with the input's on the
    values the input mentions, are matched by the input's from a related world, which keep the
    input's point invariant. -/
theorem ls_body {sig : Sigs} {syms : List String} {f : Func} {T : DomTree} {X : LSCtx}
    {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl) (hwf : f.wf sig syms = true)
    {b : Nat} {bb : Block} (hbb : f.block? b = some bb)
    (hin : ∀ s ∈ bb.body, ∀ a ∈ s.inst.args, X.inV a) {fn' fn : String}
    (hfn : fn' = fn) {inh : List Nat} {env₁' env₁ : Env} (ha : X.Agree env₁' env₁)
    (hpi : PointInv f T b 0 env₁) {w' w : World} (hw : WRel w' w)
    {out' : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl' fn' inh true env₁' bb.body w' out') :
    ∃ out, ExecSpBody E Cl fn inh true env₁ bb.body w out ∧
      SpResV (fun a' a => X.Agree a' a ∧ PointInv f T b bb.body.length a) out' out := by
  obtain ⟨out₂, D₂, hag⟩ := ExecSpBody.agree D hin env₁ ha
  let Inv : List Stmt → Env → Prop := fun ss e =>
    ∃ k, bb.body.drop k = ss ∧ k ≤ bb.body.length ∧ PointInv f T b k e
  have hstep : ∀ s ss e vals, Inv (s :: ss) e → IntVals vals → s.dsts.length = vals.length →
      Inv ss ((s.dsts.zip vals).foldl bindStep e) := by
    rintro s ss e vals ⟨k, hk, hkle, hp⟩ hv hl
    have hlt : k < bb.body.length := by
      rcases Nat.lt_or_ge k bb.body.length with h | h
      · exact h
      · rw [List.drop_eq_nil_of_le h] at hk; cases hk
    have hsk : bb.body[k]? = some s := by
      rw [List.drop_eq_getElem_cons hlt] at hk
      simp only [List.cons.injEq] at hk
      rw [List.getElem?_eq_getElem hlt, hk.1]
    have hdk : bb.body.drop (k + 1) = ss := by
      rw [List.drop_eq_getElem_cons hlt] at hk
      simp only [List.cons.injEq] at hk
      exact hk.2
    exact ⟨k + 1, hdk, by omega, point_succ' hwf hbb hsk hp hv hl⟩
  obtain ⟨out, hout, hres⟩ := ExecSpBody.refl_inv hcall Inv (fun _ _ ⟨_, _, _, hp⟩ => hp.1.int)
    hstep D₂ (Func.machine_block (Func.wf_machine hwf) hbb) w hw ⟨0, rfl, Nat.zero_le _, hpi⟩
  refine ⟨out, ExecSpBody.rename (congrArg E.Res hfn) (congrArg E.Slots hfn) hout, ?_⟩
  rcases hres with rfl | hres
  · exact SpResV.panic _
  right
  rcases out' with x' | ⟨a', w₁'⟩ <;> rcases out₂ with x₂ | ⟨a₂, w₂⟩ <;>
    rcases out with x | ⟨a, w₃⟩ <;> simp only [AgreeOut] at hag <;> simp only at hres ⊢
  · rw [hag]; exact hres
  · obtain ⟨hag1, rfl⟩ := hag
    obtain ⟨⟨rfl, k, hk, hkle, hp⟩, hw₃⟩ := hres
    have : k = bb.body.length := by have := List.drop_eq_nil_iff.mp hk; omega
    subst this
    exact ⟨⟨hag1, hp⟩, hw₃⟩

/-- The simulation of a switch lowering against `ExecSp`. -/
theorem lowerSwitches_sim_sp {sig : Sigs} {syms : List String} {f f' : Func}
    (hwf : f.wf sig syms = true) (hname : f'.name = f.name) (hv : (domTree f).valid f = true)
    (hs : ssa f (domTree f) = true)
    (hblocks : ∀ b' ∈ f'.blocks, (LSCtx.of f f').blockOk b' = true) {E : SpEnv}
    {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl) :
    SimSp E Cl' Cl f' f (fun s' s => (LSCtx.of f f').R s' s ∧ BlockInv f (domTree f) s) := by
  let X := LSCtx.of f f'
  let T := domTree f
  have hm := Func.wf_machine hwf
  have hinStmt : ∀ {b : Block}, b ∈ f.blocks → ∀ st ∈ b.body, ∀ a ∈ st.inst.args, X.inV a :=
    fun hb st hst a ha u hu => LSCtx.of_V (vars_stmt hb hst ha hu)
  have hinTerm : ∀ {b : Block}, b ∈ f.blocks → ∀ a ∈ b.term.args, X.inV a :=
    fun hb a ha u hu => LSCtx.of_V (vars_term hb ha hu)
  have hinPhi : ∀ {b : Block}, b ∈ f.blocks → ∀ φ ∈ b.phis, ∀ p ∈ φ.incoming, X.inV p.1 :=
    fun hb φ hφ p hp u hu => LSCtx.of_V (vars_phi hb hφ hp hu)
  rintro ⟨env', prev', b'⟩ ⟨env, prev, b⟩ ⟨⟨ha, hR⟩, hinv⟩ inh w' w hw r'
    ⟨ob, env₁', hob, he', w₀', hs₀', out, hbody', hterm'⟩
  simp only at ha hR hinv hob he' ⊢
  rw [hname] at hs₀' hterm'
  have hobid : ob.id = b' := by simpa using List.find?_some hob
  have hok := hblocks ob (List.mem_of_find?_eq_some hob)
  rcases hR with ⟨horig, hbe, hprev⟩ | ⟨r, sc, D, cs, fuel, a, bnd, v, hnode, hprev, hsc, hvv,
    hav, hvb, ht⟩
  · -- an input block of the output
    subst hbe
    obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp horig
    have hbb' : f.block? b = some bb := by rw [← LSCtx.of_B f f']; exact hbb
    have hbbm := List.mem_of_find?_eq_some hbb'
    have hreach : (T.reach.find? b).isSome = true := hinv.2.2.1
    simp only [LSCtx.blockOk, hobid] at hok
    rw [show X.B.find? b = some bb from hbb] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨hphis, hrest⟩ := hok
    obtain ⟨e₁, hen, hae₁⟩ := enter_of_approx (LSCtx.approx_enter hphis (hinPhi hbbm) ha prev') hw he'
    rw [hprev] at hen
    have hpi₀ : PointInv f T b 0 e₁ := (point_zero hwf hv hinv hbb') E.I w e₁ w hen
    obtain ⟨w₀, hs₀, hw₀⟩ := WRel.havoc hw hs₀'
    split at hrest
    · -- an unchanged block
      next hterm =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrest
      obtain ⟨hbody, hsuccs⟩ := hrest
      have hsfe : ob.slotFree = bb.slotFree := Block.slotFree_eq hbody (by rw [hterm])
      rw [hbody] at hbody'
      obtain ⟨out_in, hbody_in, hres'⟩ := ls_body hcall hwf hbb' (hinStmt hbbm) hname hae₁ hpi₀ hw₀
        hbody'
      rcases out with ex | ⟨e₂', w₂''⟩
      · simp only at hterm'
        subst hterm'
        rcases hres' with rfl | hres'
        · exact Or.inl (.bodyExit hbb' hen hs₀ hbody_in)
        · rcases out_in with ey | ⟨a, wa⟩
          · exact Or.inr ⟨ey, .bodyExit hbb' hen hs₀ hbody_in, hres'⟩
          · exact hres'.elim
      · simp only at hterm'
        rcases hres' with rfl | hres'
        · exact Or.inl (.bodyExit hbb' hen hs₀ hbody_in)
        rcases out_in with ey | ⟨e₂, w₂''i⟩
        · exact hres'.elim
        obtain ⟨⟨ha₂, hpi₂⟩, hw₂''⟩ := hres'
        obtain ⟨w₂', hs₂', hsf', hterm'⟩ := hterm'
        obtain ⟨w₂, hs₂, hsf, hw₂⟩ := WRel.slotHavoc (fun h => by rw [hsfe]; exact h) hw₂'' hs₂'
          hsf'
        rw [hterm] at hterm'
        have ht := approx_runTerm_agree (fun a hx => ha₂.opVal (hinTerm hbbm a hx)) hpi₂.1.int
          E.I w₂' w₂ hw₂
        rw [hterm'] at ht
        rcases r' with ex | ⟨n', w₁'⟩
        · rcases hx : (runTerm e₂ bb.term).exec E.I w₂ with _ | (ey | ⟨n, w₃⟩) <;> rw [hx] at ht
          · exact ht.elim
          · exact Or.inr ⟨ey, .termExit hbb' hen hs₀ hbody_in hs₂ hsf hx, ht⟩
          · exact ht.elim
        · rcases hx : (runTerm e₂ bb.term).exec E.I w₂ with _ | (ey | ⟨n, w₃⟩) <;> rw [hx] at ht
          · exact ht.elim
          · exact ht.elim
          obtain ⟨hn, hw₃⟩ := ht
          obtain ⟨rfl, hnok⟩ := runTerm_okQ e₂ bb.term E.I w₂ n w₃ hx
          have hok := (returns_runTerm hpi₂.1.int bb.term) E.I _ _ _ hx
          right
          cases n' with
          | goto e₃ d' =>
            cases n with
            | goto e₄ d =>
              simp only at hn
              obtain ⟨rfl, rfl, rfl, hd⟩ := hn
              refine ⟨(e₄, some b, d'), w₃, fun out h => .goto hbb' hen hs₀ hbody_in hs₂ hsf hx h,
                ⟨⟨ha₂, Or.inl ⟨hsuccs _ (hterm ▸ hd), rfl, ?_⟩⟩,
                  blockInv_of_point hv hbb' hreach hpi₂ hd⟩, hw₃⟩
              simp [LSCtx.lab, horig]
            | done v => exact hn.elim
          | done v' =>
            cases n with
            | goto e₄ d => exact hn.elim
            | done v =>
              simp only at hn
              subst hn
              exact ⟨w₃, .done hbb' hen hs₀ hbody_in hs₂ hsf hx, hw₃, hok⟩
    · -- a lowered switch
      next hterm =>
      unfold LSCtx.rootOk at hrest
      split at hrest
      · next sc D cs st cnd lo hi hbt hlast hbt' =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hrest
        obtain ⟨⟨⟨hcs, hD⟩, hbody⟩, hrest⟩ := hrest
        split at hrest
        · next k hpiv =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
          obtain ⟨⟨⟨hk0, hk1⟩, hlo⟩, hhi⟩ := hrest
          obtain ⟨d, rfl, rfl, hfresh⟩ := LSCtx.pivot?_spec hpiv
          have hsfb : bb.slotFree = slAfter true bb.body := by
            simp [Block.slotFree, slAfter, hbt, Term.memFree]
          have hsfo : ob.slotFree = bb.slotFree := by
            rw [hsfb]
            simp [Block.slotFree, slAfter, hbody, hbt', Term.memFree, Stmt.slotWrite, Inst.memDest]
          rw [hbody] at hbody'
          obtain ⟨mid, D₁, hmid⟩ := ExecSpBody.split hbody'
          obtain ⟨out_in, hbody_in, hres'⟩ := ls_body hcall hwf hbb' (hinStmt hbbm) hname hae₁ hpi₀
            hw₀ D₁
          rcases mid with ex | ⟨e₂', w₂'⟩
          · simp only at hmid
            subst hmid
            simp only at hterm'
            subst hterm'
            rcases hres' with rfl | hres'
            · exact Or.inl (.bodyExit hbb' hen hs₀ hbody_in)
            · rcases out_in with ey | ⟨a, wa⟩
              · exact Or.inr ⟨ey, .bodyExit hbb' hen hs₀ hbody_in, hres'⟩
              · exact hres'.elim
          · simp only at hmid
            rcases hres' with rfl | hres'
            · exact Or.inl (.bodyExit hbb' hen hs₀ hbody_in)
            rcases out_in with ey | ⟨e₂, w₂⟩
            · exact hres'.elim
            obtain ⟨⟨ha₂, hpi₂⟩, hw₂⟩ := hres'
            have hsc : sc ∈ bb.term.args := by rw [hbt]; exact List.mem_cons_self ..
            obtain ⟨v, hvv⟩ := term_defined hwf hs hbb' hreach hpi₂ sc hsc
            have hvlt : v < 2 ^ 256 :=
              intVal_lt hpi₂.1 ((Func.wf_operands hwf hbbm).2.2 sc hsc) hvv
            have hv' : intVal e₂' sc = some (256, v) := by
              unfold intVal; rw [ha₂.opVal (hinTerm hbbm sc hsc)]; exact hvv
            obtain ⟨w₃', hvh, hvhr, rfl⟩ := ExecSpBody.lt_inv hv' hmid
            rw [hname] at hvh hvhr
            simp only at hterm'
            obtain ⟨w₄', hs₂', hsf', hterm'⟩ := hterm'
            rw [hbt'] at hterm'
            rw [br_run] at hterm'
            simp only [Fe.M.exec_pure, Option.some.injEq] at hterm'
            subst hterm'
            obtain ⟨w₄, hvh', hvhr', hw₃⟩ := WRel.havoc_c (c := bb.slotFree) hw₂ (hvh.trans hs₂')
              fun h => by
                rw [hsf' (by rw [hsfo]; exact h)]
                exact hvhr (by rw [← hsfb]; exact h)
            obtain ⟨w₃, hbody_in', hs₂, hsf⟩ := ExecSpBody.term_front hbody_in hvh' hvhr'
            have hkeys : ∀ c ∈ cs, c.1.immVal?.isSome = true := fun c hc => (hcs c hc).2
            have hx : (runTerm e₂ bb.term).exec E.I w₄ =
                some (.ok (.goto e₂ ((look cs v).getD D), w₄)) := by
              rw [hbt, runTerm_table hvv hkeys (t := (look cs v).getD D)
                (by cases look cs v <;> rfl), Fe.M.exec_pure]
            have hok := (returns_runTerm hpi₂.1.int bb.term) E.I _ _ _ hx
            right
            by_cases hvk : v < k
            · simp only [hvk, ↓reduceIte]
              exact ⟨(e₂, some b, (look cs v).getD D), w₄,
                fun out h => .goto hbb' hen hs₀ hbody_in' hs₂ hsf hx h,
                ⟨⟨ha₂.insert_fresh hfresh _, Or.inr ⟨b, sc, D, cs, X.fuel, 0, k, v, hobid ▸ hlo, rfl,
                  hinTerm hbbm sc hsc, hvv, Nat.zero_le _, hvk, rfl⟩⟩,
                  blockInv_of_point hv hbb' hreach hpi₂ hok.2⟩, hw₃⟩
            · simp only [hvk, ↓reduceIte]
              exact ⟨(e₂, some b, (look cs v).getD D), w₄,
                fun out h => .goto hbb' hen hs₀ hbody_in' hs₂ hsf hx h,
                ⟨⟨ha₂.insert_fresh hfresh _, Or.inr ⟨b, sc, D, cs, X.fuel, k, 2 ^ 256, v,
                  hobid ▸ hhi, rfl, hinTerm hbbm sc hsc, hvv, Nat.le_of_not_lt hvk, hvlt, rfl⟩⟩,
                  blockInv_of_point hv hbb' hreach hpi₂ hok.2⟩, hw₃⟩
        · cases hrest
      · cases hrest
  · -- a tree node
    cases fuel with
    | zero => simp [LSCtx.nodeOk] at hnode
    | succ fuel =>
    unfold LSCtx.nodeOk at hnode
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnode
    obtain ⟨hnew, hnode⟩ := hnode
    rcases hfind : X.B'.find? b' with _ | nb
    · rw [hfind] at hnode; cases hnode
    rw [hfind] at hnode
    have hnb : f'.block? b' = some nb := by rw [← LSCtx.of_B' f f']; exact hfind
    rw [hnb] at hob
    cases hob
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hnode
    obtain ⟨hph, hnode⟩ := hnode
    have henter : env₁' = env' := by
      rw [enter_nil hph, Fe.M.exec_pure] at he'
      simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at he'
      exact he'.1.symm
    subst henter
    have hv' : intVal env₁' sc = some (256, v) := by
      unfold intVal; rw [ha.opVal hsc]; exact hvv
    split at hnode
    · -- a leaf
      next sc' D' cs' hbo htm =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hnode
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hD⟩, hcs'⟩, hlab⟩, hleaf⟩, _⟩ := hnode
      have hsel := leafOk_sel hleaf hav hvb D'
      have hkeys : ∀ c ∈ cs', c.1.immVal?.isSome = true := fun c hc => by
        simp only [leafOk, Bool.and_eq_true, List.all_eq_true] at hleaf
        have := hleaf.1 c hc
        revert this; cases c.1.immVal? <;> simp
      rw [hbo] at hbody'
      obtain ⟨w₁, hvh, rfl⟩ := ExecSpBody.nil_inv hbody'
      rw [hname] at hvh
      simp only at hterm'
      obtain ⟨w₂', hs₂', -, hterm'⟩ := hterm'
      rw [htm, runTerm_table hv' hkeys hsel, Fe.M.exec_pure, Option.some.injEq] at hterm'
      subst hterm'
      obtain ⟨wi, hvi, hw1⟩ := WRel.havoc hw ((hs₀'.trans hvh.slot).trans hs₂')
      right
      refine ⟨(env, prev, b), wi, fun out h => ExecSpBlocks.havoc_front hvi h,
        ⟨⟨ha, Or.inl ⟨?_, ht, ?_⟩⟩, hinv⟩, hw1⟩
      · show X.orig ((look cs v).getD D') = true
        rcases hl' : look cs' v with _ | t'
        · rw [hl'] at hsel
          have e : some D' = some ((look cs v).getD D') := hsel
          rw [← Option.some.inj e]; exact hD
        · rw [hl'] at hsel
          have e : some t' = some ((look cs v).getD D') := hsel
          obtain ⟨cc, hcc, _, hc2⟩ := look_some hl'
          rw [← Option.some.inj e, ← hc2]; exact hcs' cc hcc
      · simp only [Option.bind_some]; rw [hlab, hprev]
    · -- an internal node
      next st cnd lo hi hbo htm =>
      split at hnode
      · next k hpiv =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hnode
        obtain ⟨⟨_, hlo⟩, hhi⟩ := hnode
        obtain ⟨d, rfl, rfl, hfresh⟩ := LSCtx.pivot?_spec hpiv
        rw [hbo] at hbody'
        obtain ⟨w₂, hvh, -, rfl⟩ := ExecSpBody.lt_inv hv' hbody'
        rw [hname] at hvh
        simp only at hterm'
        obtain ⟨w₂', hs₂', -, hterm'⟩ := hterm'
        rw [htm, br_run, Fe.M.exec_pure, Option.some.injEq] at hterm'
        subst hterm'
        obtain ⟨wi, hvi, hw1⟩ := WRel.havoc hw ((hs₀'.trans hvh).trans hs₂')
        right
        by_cases hvk : v < k
        · simp only [hvk, ↓reduceIte]
          exact ⟨(env, prev, b), wi, fun out h => ExecSpBlocks.havoc_front hvi h,
            ⟨⟨ha.insert_fresh hfresh _, Or.inr ⟨r, sc, D, cs, fuel, a, k, v, hlo, hprev, hsc, hvv, hav,
              hvk, ht⟩⟩, hinv⟩, hw1⟩
        · simp only [hvk, ↓reduceIte]
          exact ⟨(env, prev, b), wi, fun out h => ExecSpBlocks.havoc_front hvi h,
            ⟨⟨ha.insert_fresh hfresh _, Or.inr ⟨r, sc, D, cs, fuel, k, bnd, v, hhi, hprev, hsc, hvv,
              Nat.le_of_not_lt hvk, hvb, ht⟩⟩, hinv⟩, hw1⟩
      · cases hnode
    · cases hnode

/-- A `lower_switches` step the checker accepts: the output is simulated by the well-formed
    input. -/
theorem lowerSwitches_funcSim {sig : Sigs} {syms : List String} {f : Func}
    {ids : Option (List (List Nat))} {s : FuncSnap} (hwf : f.wf sig syms = true)
    (h : checkLowerSwitches f ids s = true) (E : SpEnv) (hname : s.func.name = f.name) :
    ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSp E Cl' Cl s.func f R := by
  unfold checkLowerSwitches at h
  rcases ids with _ | ids
  · simp at h
  rcases he : f.blocks.head? with _ | e
  · simp [he] at h
  rcases he' : s.func.blocks.head? with _ | e'
  · simp [he, he'] at h
  simp only [he, he', Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hparams⟩, hentry⟩, hv⟩, hs⟩, hblocks⟩, _⟩, _⟩ := h
  have horig : (LSCtx.of f s.func).orig e.id = true := by
    show ((LSCtx.of f s.func).B.find? e.id).isSome = true
    rw [LSCtx.of_B]
    unfold Func.block?
    exact List.find?_isSome.mpr ⟨e, List.mem_of_mem_head? he, by simp⟩
  refine ⟨fun s' s₀ => (LSCtx.of f s.func).R s' s₀ ∧ BlockInv f (domTree f) s₀,
    fun Cl' Cl hcall => ⟨hparams, lowerSwitches_sim_sp hwf hname hv hs hblocks hcall,
      fun entry' he'' => ?_⟩⟩
  rw [he'] at he''
  cases he''
  refine ⟨e, he, fun args hargs I w w₁ env hb => ⟨⟨fun _ _ => rfl, Or.inl ⟨?_, hentry.symm, rfl⟩⟩,
    (entry_inv hwf hv he hargs) I w env w₁ hb⟩⟩
  rw [hentry]; exact horig

theorem lowerSwitches_stepSp : StepSp .lowerSwitches :=
  StepSp.of_func fun _ _ _ E _ _ _ _ _ hw h hname => by
    obtain ⟨R, hR⟩ := lowerSwitches_funcSim hw
      (by simp only [checkFunc, Bool.and_eq_true] at h; exact h.2) E hname
    exact ⟨R, fun Cl' Cl hcl _ => hR Cl' Cl hcl⟩

theorem lowerSwitches_stepSound : StepSound .lowerSwitches :=
  stepSound_of_stepSp lowerSwitches_stepSp

end Fe.Sonatina.Steps
