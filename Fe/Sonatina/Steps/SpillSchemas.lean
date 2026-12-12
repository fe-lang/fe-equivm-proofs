import Fe.Sonatina.Steps.SpillStepSound
import Fe.Sonatina.Steps.SchemasStepSound

/-!
# `sccp_fold`, `known_bits_simplify` and `scalar_canonicalize` on `ExecSp`

The output has the input's blocks; the simulation (`RS`, `SchemasStepSound.lean`) relates the output
and the input at the same block entered from the same block, with both sides' invariants and the
input's facts of the mode (known bits, SCCP's constants, GVN's classes).  In a block the output's
lines are the input's less the deleted ones: a kept statement reads `σ v` where the input reads `v`,
the two of one value there (`alias_use`), so both step (`ExecSpBody.step_map`; a call's results by
`CallLift`, and every fact about every oracle's run of the statement holds of them); a deleted
statement steps on the input alone (pure and total, or a symbol instruction in a context with the
symbol), leaving the world as it was; a statement replaced in place computes the input's word by its
schema.  The `gvn` mode is `gvn_rewrite`'s (`GvnRewriteSound.lean`).
-/

namespace Fe.Sonatina.Steps.Schemas

open Ethereum Fe Fe.EVM Fe.Sonatina.Steps

variable {sig : Sigs} {syms : List String}

/-- A statement of a schema operation writes no memory. -/
theorem slotWrite_pureInst {s : Stmt} {p : PureInst} (h : pureInst? s.inst = some p) :
    s.slotWrite = false := by
  have hi := pureInst?_toInst h
  unfold Stmt.slotWrite
  rw [← hi]
  rcases p with ⟨o, a⟩ | ⟨o, a, b⟩ | ⟨o, a, b, c⟩ <;> cases o <;> rfl

/-- A statement a step may delete writes no memory. -/
theorem slotWrite_deletableIn {m : Mode} {s : Stmt} (h : deletableIn m (.stmt s) = true) :
    s.slotWrite = false := by
  simp only [deletableIn, deletable, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨-, h⟩ | ⟨-, -, h⟩
  · cases hp : pureInst? s.inst with
    | none => rw [hp] at h; cases h
    | some p => exact slotWrite_pureInst hp
  · unfold Stmt.slotWrite
    cases hi : s.inst <;> rw [hi] at h <;> simp_all [Inst.isSym, Inst.memDest]

/-- Statements related as `Sub` relates them, kept ones writing at an immediate address below
    `64` where the input's do and deleted ones not at all: the input writes there where the output
    does. -/
theorem Sub.slot {K : Stmt → Stmt → Prop} {Dl : Stmt → Prop}
    (hK : ∀ a b, K a b → a.slotWrite = true → b.slotWrite = true)
    (hD : ∀ a, Dl a → a.slotWrite = false) :
    ∀ {l l' : List Stmt}, Sub K Dl l l' → l.any Stmt.slotWrite = true → l'.any Stmt.slotWrite = true
  | _, _, .nil, h => h
  | _, _, .keep hk hs, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h ⊢
    exact h.imp (hK _ _ hk) (Sub.slot hK hD hs)
  | _, _, .drop hd hs, h => by
    simp only [List.any_cons, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [hD _ hd] at h; cases h
    · exact Sub.slot hK hD hs h

section sim

variable {m : Mode} {f : Func} {s : FuncSnap} {F : StepFacts} {pairs : List (Line × Line)}
  {deleted : List Line} {σ : NatMap Operand}

variable (Sf : SF sig syms m f s F pairs deleted σ)
include Sf

/-- A kept statement against the input's. -/
theorem SF.keep_sp {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl) {fn : String}
    {inh : List Nat} {sl : Bool} {b : Nat} {ib ob : Block} (hib : f.block? b = some ib)
    (hob : s.func.block? b = some ob) {Q : Env → Env → Prop} {is os : List Stmt} {st : Stmt}
    {k k' : Nat} {e' e : Env} (hsk : ib.body[k]? = some st)
    (hsk' : ob.body[k']? = some (st.mapOps (subst σ)))
    (hp : (Line.stmt st, Line.stmt (st.mapOps (subst σ))) ∈ pairs)
    (hm : Mid sig syms m f s F E.c e' e b k k')
    (ih : ∀ e₁' e₁, Mid sig syms m f s F E.c e₁' e₁ b (k + 1) (k' + 1) → ∀ w' w, WRel w' w →
      ∀ out', ExecSpBody E Cl' fn inh (sl && !(st.mapOps (subst σ)).slotWrite) e₁' os w' out' →
        ∃ out, ExecSpBody E Cl fn inh (sl && !(st.mapOps (subst σ)).slotWrite) e₁ is w out ∧
          SpResV Q out' out)
    {w' w : World} (hw : WRel w' w) {out' : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl' fn inh sl e' (st.mapOps (subst σ) :: os) w' out') :
    ∃ out, ExecSpBody E Cl fn inh sl e (st :: is) w out ∧ SpResV Q out' out := by
  have hal := Sf.stmt_alias E.c hm hib hob hsk hsk' hp
  obtain ⟨hes, hds, H, H'⟩ := hm
  have hobm := List.mem_of_find?_eq_some hob
  have hsob := List.mem_of_getElem? hsk'
  have hmach : st.inst.machine = true :=
    Func.machine_block (Func.wf_machine Sf.wf) hib st (List.mem_of_getElem? hsk)
  have hmach' : (st.mapOps (subst σ)).inst.machine = true :=
    Func.machine_block Sf.A.machine' hob _ hsob
  refine ExecSpBody.step_map hcall (fun _ _ => rfl) hes H.side.pi.1.int hmach hmach' hal
    (fun vals w₂' w₂ out'' hiv hl hret hret' hw₂ D'' => ?_) hw D
  obtain ⟨-, hpv⟩ := hret _ fun o hoi => returns_runStmtO_pure hoi E.c H.side.pi.1.int hmach
  have hkbv := hret _ fun o _ =>
    kb_stmt_step Sf.wf Sf.hs Sf.A.kb hib H.side.reach hsk H.side.pi H.kb (o := o) (c := E.c)
  have hsvv := hret _ fun o _ => returns_symv (o := o) E.c e st
  obtain ⟨-, hpv'⟩ := hret' _ fun o hoi => returns_runStmtO_pure hoi E.c H'.pi.1.int hmach'
  exact ih _ _ ⟨EnvSub.fold hes _, domSub_step hds hobm hsob vals,
    Sf.in_step E.c H hib hsk hiv hpv hl hsvv (hkbv hl), H'.step hob hsk' hiv hpv' hl⟩
    w₂' w₂ hw₂ out'' D''

/-- A deleted statement: the input steps alone, leaving the world as it was. -/
theorem SF.del_sp {E : SpEnv} {Cl' Cl : SpCallRel} {fn : String} {inh : List Nat} {sl : Bool}
    (hc : m.symDel = true → E.c.Has syms) {b : Nat} {ib : Block} (hib : f.block? b = some ib)
    {Q : Env → Env → Prop} {is os : List Stmt} {st : Stmt} {k k' : Nat} {e' e : Env}
    (hsk : ib.body[k]? = some st) (hdel : Line.stmt st ∈ deleted)
    (hm : Mid sig syms m f s F E.c e' e b k k')
    (ih : ∀ e₁, Mid sig syms m f s F E.c e' e₁ b (k + 1) k' → ∀ w' w, WRel w' w →
      ∀ out', ExecSpBody E Cl' fn inh sl e' os w' out' →
        ∃ out, ExecSpBody E Cl fn inh sl e₁ is w out ∧ SpResV Q out' out)
    {w' w : World} (hw : WRel w' w) {out' : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl' fn inh sl e' os w' out') :
    ∃ out, ExecSpBody E Cl fn inh sl e (st :: is) w out ∧ SpResV Q out' out := by
  obtain ⟨hes, hds, H, H'⟩ := hm
  have hsw := slotWrite_deletableIn (Sf.A.deletable _ hdel)
  have hd := Sf.A.deletable _ hdel
  simp only [deletableIn, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
  have hmem := List.mem_of_find?_eq_some hib
  have hsm := List.mem_of_getElem? hsk
  -- the input's result binds no value of the output
  have hsub : ∀ vals, EnvSub e' ((st.dsts.zip vals).foldl bindStep e) := fun vals x v hx => by
    rw [fold_get_not _ _ _ ?_]
    · exact hes x v hx
    intro hxm
    have hxd : x ∈ st.dsts.map (·.1) := by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hxm
      exact List.mem_map_of_mem (List.of_mem_zip hz).1
    have hfr := Sf.A.fresh x (List.mem_flatMap.mpr ⟨_, hdel, hxd⟩)
    have := hds x (by rw [hx]; rfl)
    rw [hfr] at this; cases this
  rcases hd with hd | ⟨hsd, hlen, hsym⟩
  swap
  · -- a symbol instruction: the context has its symbol
    have hiw : st.inst.wf sig syms st.dsts.length = true := by
      have hw := Sf.wf
      unfold Func.wf at hw
      simp only [Bool.and_eq_true, List.all_eq_true] at hw
      exact (hw.2 ib hmem).1.2 st hsm
    obtain ⟨sv, x, hsv, hrun, hsvx⟩ := runStmtO_sym (o := constO []) e (hc hsd) hiw hsym
    have hnc : ∀ g args, st.inst ≠ .call g args := fun g args h => by
      rw [h] at hsym; simp [Inst.isSym] at hsym
    have hx : (runInst E.c e st.inst).exec E.I w = some (.ok ([sv], w)) := by
      rw [← runStmtO_inst (o := constO []) hnc, hrun]; simp only [Fe.M.exec_pure]
    have hkb := returns_pure_val hrun
      (kb_stmt_step Sf.wf Sf.hs Sf.A.kb hib H.side.reach hsk H.side.pi H.kb (o := constO []) (c := E.c))
    obtain ⟨out, hout, hres⟩ := ih _ ⟨hsub _, hds, Sf.in_step E.c H hib hsk
      (by simp [IntVals, hsvx, Val.isInt]) (fun h => by rw [pure_of_isSym hsym] at h; cases h)
      (by rw [hlen]; rfl) (fun _ => ⟨sv, hsv, rfl⟩) (hkb (by rw [hlen]; rfl)), H'⟩ w' w hw out' D
    exact ⟨out, ExecSpBody.cons_quiet hnc hx (by rw [hlen]; rfl)
      (by rw [hsw, Bool.not_false, Bool.and_true]; exact hout), hres⟩
  simp only [Schemas.deletable, Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨hlen, hd⟩ := hd
  rcases hp : pureInst? st.inst with _ | p
  · rw [hp] at hd; cases hd
  have hc : noClz p = true := by
    rw [hp] at hd
    rcases p with ⟨o1, a⟩ | _ | _
    · cases o1 <;> simp_all [noClz]
    · rfl
    · rfl
  obtain ⟨xs, hargs, _⟩ := termOf_ok (ε := e) (e := e)
    (G := unfold (.ofListBy (·.id) f.blocks) (defsOf f) (ctxOf m f s F).cs 0) (p := p) fun a ha => by
      have ha' : a ∈ st.inst.args := by rw [pureInst?_args hp]; exact ha
      exact H.side.unfold_sound (EnvSub.refl e) E.c H.cs 0 a
        ((Func.wf_operands Sf.wf hmem).2.1 st hsm a ha')
        fun w hw => by subst hw; exact stmt_operand Sf.wf Sf.hs hib H.side.reach hsk ha'
  have hrun := runStmtO_pure_of (o := constO []) (c := E.c) hp hc hargs
  have hnc : ∀ g args, st.inst ≠ .call g args := fun g args h => by
    rw [h] at hp; simp [pureInst?] at hp
  have hx : (runInst E.c e st.inst).exec E.I w =
      some (.ok ([.int p.bits (p.evalOn xs)], w)) := by
    rw [← runStmtO_inst (o := constO []) hnc, hrun]; simp only [Fe.M.exec_pure]
  have hpv : st.inst.pure = true → pureVals e st.inst = some [.int p.bits (p.evalOn xs)] :=
    fun _ => pureVals_of (c := E.c) hp hc hargs
  have hkb := returns_pure_val hrun
    (kb_stmt_step Sf.wf Sf.hs Sf.A.kb hib H.side.reach hsk H.side.pi H.kb (o := constO []) (c := E.c))
  obtain ⟨out, hout, hres⟩ := ih _ ⟨hsub _, hds, Sf.in_step E.c H hib hsk
    (by simp [IntVals, Val.isInt]) hpv (by rw [hlen]; rfl)
    (fun h => by rw [isSym_pure hp] at h; cases h) (hkb (by rw [hlen]; rfl)), H'⟩ w' w hw out' D
  exact ⟨out, ExecSpBody.cons_quiet hnc hx (by rw [hlen]; rfl)
    (by rw [hsw, Bool.not_false, Bool.and_true]; exact hout), hres⟩

/-- A statement replaced in place (`sccp_fold`'s `is_zero`, a `scalar_canonicalize` rewrite):
    both pure, its schema gives the input's word. -/
theorem SF.repl_sp {E : SpEnv} {Cl' Cl : SpCallRel} {fn : String} {inh : List Nat} {sl : Bool}
    {b : Nat}
    {ib ob : Block} (hib : f.block? b = some ib) (hob : s.func.block? b = some ob)
    {Q : Env → Env → Prop} {is os : List Stmt} {st st' : Stmt} {k k' : Nat} {e' e : Env}
    (hsk : ib.body[k]? = some st) (hsk' : ob.body[k']? = some st')
    (hr : replaceOk m (ctxOf m f s F) st st' = true) (hm : Mid sig syms m f s F E.c e' e b k k')
    (ih : ∀ e₁' e₁, Mid sig syms m f s F E.c e₁' e₁ b (k + 1) (k' + 1) → ∀ w' w, WRel w' w →
      ∀ out', ExecSpBody E Cl' fn inh sl e₁' os w' out' →
        ∃ out, ExecSpBody E Cl fn inh sl e₁ is w out ∧ SpResV Q out' out)
    {w' w : World} (hw : WRel w' w) {out' : Except (Exit World) (Env × World)}
    (D : ExecSpBody E Cl' fn inh sl e' (st' :: os) w' out') :
    ∃ out, ExecSpBody E Cl fn inh sl e (st :: is) w out ∧ SpResV Q out' out := by
  obtain ⟨hes, hds, H, H'⟩ := hm
  obtain ⟨hdsts, p, p', G, d', hp, hc, hp', hc', hG, hce⟩ := replaceOk_spec hr
  have hsw := slotWrite_pureInst hp
  have hsw' := slotWrite_pureInst hp'
  have hmem := List.mem_of_find?_eq_some hib
  have hsm := List.mem_of_getElem? hsk
  have hobm := List.mem_of_find?_eq_some hob
  have hsm' := List.mem_of_getElem? hsk'
  -- the input's statement and its term
  obtain ⟨xs, hargs, hok⟩ := termOf_ok (ε := e) (e := e) (G := G) (p := p) fun a ha => by
    have ha' : a ∈ st.inst.args := by rw [pureInst?_args hp]; exact ha
    have hw := (Func.wf_operands Sf.wf hmem).2.1 st hsm a ha'
    have hd : ∀ w, a = .var w → DomAt f (domTree f) b k w := fun w hw => by
      subst hw; exact stmt_operand Sf.wf Sf.hs hib H.side.reach hsk ha'
    rcases hG with ⟨d, rfl⟩ | rfl
    · exact H.side.unfold_sound (EnvSub.refl e) E.c H.cs d a hw hd
    · exact H.side.unfoldStop_sound (EnvSub.refl e) E.c H.cs _ 3 a hw hd
  -- the output's statement and its term
  obtain ⟨xs', hargs', hok'⟩ := termOf_ok (ε := e') (e := e)
    (G := unfold (.ofListBy (·.id) s.func.blocks) (defsOf s.func) (ctxOf m f s F).cs d')
    (p := p') fun a ha => by
      have ha' : a ∈ st'.inst.args := by rw [pureInst?_args hp']; exact ha
      exact H'.unfold_sound hes E.c H.cs d' _ ((opsWf_block Sf.A.opsWf' hobm).2.1 st' hsm' _ ha')
        fun w hw => by subst hw; exact stmt_operand Sf.wf' Sf.hs' hob H'.reach hsk' ha'
  have hf : FactsOn (kbOf (ctxOf m f s F).K) (envWord e)
      [termOf G p, termOf (unfold (.ofListBy (·.id) s.func.blocks) (defsOf s.func)
        (ctxOf m f s F).cs d') p'] := factsOn_env H.kb fun a ha => by
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · exact hok.2 a ha
    · exact hok'.2 a ha
  have heq : (termOf G p).eval (envWord e) = (termOf (unfold (.ofListBy (·.id) s.func.blocks)
      (defsOf s.func) (ctxOf m f s F).cs d') p').eval (envWord e) := checkExact_sound hce hf
  rw [hok.1, hok'.1] at heq
  -- both run, to the same word, and leave the world as it was
  have hnc : ∀ g args, st.inst ≠ .call g args := fun g args h => by
    rw [h] at hp; simp [pureInst?] at hp
  have hnc' : ∀ g args, st'.inst ≠ .call g args := fun g args h => by
    rw [h] at hp'; simp [pureInst?] at hp'
  have hx : ∀ w₀, (runInst E.c e st.inst).exec E.I w₀ =
      some (.ok ([.int p.bits (p.evalOn xs)], w₀)) := fun w₀ => by
    rw [← runStmtO_inst (o := constO []) hnc, runStmtO_pure_of hp hc hargs]
    simp only [Fe.M.exec_pure]
  have hx' : ∀ w₀, (runInst E.c e' st'.inst).exec E.I w₀ =
      some (.ok ([.int p'.bits (p'.evalOn xs')], w₀)) := fun w₀ => by
    rw [← runStmtO_inst (o := constO []) hnc', runStmtO_pure_of hp' hc' hargs']
    simp only [Fe.M.exec_pure]
  obtain ⟨w1, hv, hcase⟩ := ExecSpBody.cons_nc D hnc'
  obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
  rcases hcase with ⟨vals, w2, w2', env₂', hr', -, hb', hs', hsl', D'⟩ | ⟨ex, hr', -⟩ |
    ⟨vals, w2, hr', hnk, -⟩
  · rw [hsw', Bool.not_false, Bool.and_true] at hsl' D'
    rw [hx' w1] at hr'
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    obtain ⟨hl, rfl, -⟩ := bind_ok_spec hb'
    obtain ⟨w2i, hs₂, hsl₂, hw2⟩ := WRel.slotHavoc id hw1 hs' hsl'
    rw [← hdsts] at hl D'
    rcases hdd : st.dsts with _ | ⟨d1, _ | ⟨d2, rest⟩⟩ <;> rw [hdd] at hl
    · simp at hl
    swap
    · simp at hl
    rw [hdd] at D'
    have hty : d1.2 = .int 256 :=
      ((Func.wf_words Sf.wf).2 ib hmem).2 st hsm d1 (by rw [hdd]; exact List.mem_singleton_self _)
    have hlt := evalOn_lt' hargs
    have hlt' := evalOn_lt' hargs'
    have hin := Sf.in_step E.c H hib hsk (vals := [.int p.bits (p.evalOn xs)])
      (by simp [IntVals, Val.isInt]) (fun _ => pureVals_of (c := E.c) hp hc hargs) (by rw [hdd]; rfl)
      (fun h => by rw [isSym_pure hp] at h; cases h)
      (returns_pure_val (runStmtO_pure_of (o := constO []) (c := E.c) hp hc hargs)
        (kb_stmt_step Sf.wf Sf.hs Sf.A.kb hib H.side.reach hsk H.side.pi H.kb (o := constO [])
          (c := E.c)) (by rw [hdd]; rfl))
    rw [hdd] at hin
    have hds' := domSub_step hds hobm hsm' [Val.int p'.bits (p'.evalOn xs')]
    rw [← hdsts, hdd] at hds'
    have hst' := H'.step hob hsk' (vals := [.int p'.bits (p'.evalOn xs')])
      (by simp [IntVals, Val.isInt]) (fun _ => pureVals_of (c := E.c) hp' hc' hargs')
      (by rw [← hdsts, hdd]; rfl)
    rw [← hdsts, hdd] at hst'
    obtain ⟨out, hout, hres⟩ := ih _ _
      ⟨envSub_bind1 hes d1 (by rw [hty, Val.as_word hlt, Val.as_word hlt', heq]), hds', hin, hst'⟩
      w2' w2i hw2 out' D'
    exact ⟨out, .havoc hvi (.step hnc (hx w1i) (Kept.refl _ _) (bind_exec_of (by rw [hdd]; rfl))
      hs₂ (by rw [hsw, Bool.not_false, Bool.and_true]; exact hsl₂)
      (by rw [hsw, Bool.not_false, Bool.and_true, hdd]; exact hout)), hres⟩
  · rw [hx' w1] at hr'; cases hr'
  · rw [hx' w1] at hr'
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact absurd (Kept.refl _ _) hnk

/-- An output block's statements against the input block's, from points `k` and `k'`. -/
theorem SF.body_sp {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl) {fn : String}
    {inh : List Nat} (hc : m.symDel = true → E.c.Has syms) {b : Nat} {ib ob : Block}
    (hib : f.block? b = some ib) (hob : s.func.block? b = some ob) :
    ∀ {is os : List Stmt}, Sub (fun st st' => (Line.stmt st, Line.stmt st') ∈ pairs)
      (fun st => Line.stmt st ∈ deleted) is os →
    ∀ (k k' : Nat) (e' e : Env) (sl : Bool), ib.body.drop k = is → ob.body.drop k' = os →
      k ≤ ib.body.length → k' ≤ ob.body.length → Mid sig syms m f s F E.c e' e b k k' →
      ∀ w' w, WRel w' w → ∀ out', ExecSpBody E Cl' fn inh sl e' os w' out' →
        ∃ out, ExecSpBody E Cl fn inh sl e is w out ∧
          SpResV (fun e₂' e₂ => Mid sig syms m f s F E.c e₂' e₂ b ib.body.length ob.body.length)
            out' out
  | _, _, .nil, k, k', e', e, _, hd, hd', _, _, hm, w', w, hw, out', D => by
    have h1 : k = ib.body.length := by have := List.drop_eq_nil_iff.mp hd; omega
    have h2 : k' = ob.body.length := by have := List.drop_eq_nil_iff.mp hd'; omega
    subst h1 h2
    obtain ⟨w1, hv, rfl⟩ := ExecSpBody.nil_inv D
    obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
    exact ⟨_, .havoc hvi .nil, Or.inr ⟨hm, hw1⟩⟩
  | _, _, .keep (a := st) (b := st') hp hS, k, k', e', e, sl, hd, hd', _, _, hm, w', w, hw, out',
      D => by
    obtain ⟨hlt, hsk, hdk⟩ := drop_cons_spec hd
    obtain ⟨hlt', hsk', hdk'⟩ := drop_cons_spec hd'
    rcases Sf.A.stmt hp with rfl | ⟨_, hr⟩
    · exact Sf.keep_sp hcall hib hob hsk hsk' hp hm (fun e₁' e₁ hm₁ =>
        SF.body_sp hcall hc hib hob hS (k + 1) (k' + 1) e₁' e₁ _ hdk hdk' (by omega) (by omega)
          hm₁) hw D
    · exact Sf.repl_sp hib hob hsk hsk' hr hm (fun e₁' e₁ hm₁ =>
        SF.body_sp hcall hc hib hob hS (k + 1) (k' + 1) e₁' e₁ _ hdk hdk' (by omega) (by omega)
          hm₁) hw D
  | _, _, .drop (a := st) hdel hS, k, k', e', e, sl, hd, hd', _, hk', hm, w', w, hw, out', D => by
    obtain ⟨hlt, hsk, hdk⟩ := drop_cons_spec hd
    exact Sf.del_sp hc hib hsk hdel hm (fun e₁ hm₁ =>
      SF.body_sp hcall hc hib hob hS (k + 1) k' e' e₁ _ hdk hd' (by omega) hk' hm₁) hw D

/-- The terminators, from the ends of the two blocks. -/
theorem SF.term_sp {E : SpEnv} {Cl : SpCallRel} {inh : List Nat} {b : Nat} {ib ob : Block}
    (hib : f.block? b = some ib) (hob : s.func.block? b = some ob) (B : BF pairs deleted ib ob)
    {e' e : Env} {w' w : World} (hw : WRel w' w)
    (hm : Mid sig syms m f s F E.c e' e b ib.body.length ob.body.length)
    {r' : Except (Exit World) (Next × World)} (hr' : (runTerm e' ob.term).exec E.I w' = some r') :
    SimOut (RS m f s F E.c) b (AfterTerm E Cl f inh b ib e w)
      (AfterTermR E Cl f inh b ib e w) r' := by
  obtain ⟨hes, hds, H, H'⟩ := hm
  have hmem := List.mem_of_find?_eq_some hib
  have hobm := List.mem_of_find?_eq_some hob
  have hid : ib.id = b := by simpa using List.find?_some hib
  have hid' : ob.id = b := by simpa using List.find?_some hob
  have ht := Sf.A.term B.term
  have hssa := (ssa_block Sf.hs hmem (hid ▸ H.side.reach)).2.2
  have hssa' := (ssa_block Sf.hs' hobm (hid' ▸ H'.reach)).2.2
  -- the terminators read the same values
  have hal : ∀ a ∈ ib.term.args, opVal e (subst σ a) = opVal e a := by
    intro a ha
    have ha' : subst σ a ∈ ob.term.args := by
      rw [ht, Term.args_mapOps]; exact List.mem_map_of_mem ha
    refine alias_use Sf.A Sf.mode H.side H' hes E.c H.kb H.cs (fun h => (H.sc h).2)
      (Sf.gvn_entry E.c H) (fun v hv => ?_) ((opsWf_block Sf.A.opsWf' hobm).2.2 _ ha')
      (fun w hw => ?_) (fun v x hv hx => Sf.A.keys _ B.term v (hv ▸ ha) x hx)
    · subst hv
      have := hssa _ ha
      rw [hid] at this
      exact useOkE_sound_of_check (Func.wf_ids Sf.wf) (ssa_euler Sf.hs) this
    · have := hssa' _ (hw ▸ ha')
      rw [hid'] at this
      exact useOkE_sound_of_check (Func.wf_ids Sf.wf') (ssa_euler Sf.hs') this
  have hdef := term_defined Sf.wf Sf.hs hib H.side.reach H.side.pi
  have hrt : runTerm e ob.term = runTerm e ib.term := by rw [ht]; exact runTerm_mapOps _ hal
  have hdef' : ∀ op ∈ ob.term.args, ∃ v, intVal e op = some v := by
    intro op hop
    rw [ht, Term.args_mapOps] at hop
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hop
    obtain ⟨n, hn⟩ := hdef a ha
    exact ⟨(256, n), by unfold intVal; rw [hal a ha]; exact hn⟩
  have happ := approx_runTerm (· == ·) hes ob.term ob.term (termRel_refl _) hdef'
  rw [hrt] at happ
  have hwfT : ib.term.wf f.rets.length = true := by
    have hw := Sf.wf
    unfold Func.wf at hw
    simp only [Bool.and_eq_true, List.all_eq_true] at hw
    exact (hw.2 ib hmem).2
  refine SimOut.of_term hw happ H.side.pi.1.int (runTerm_slot H.cs hwfT hdef)
    (fun d' d hdd hslot hd w₃ => ?_) hr'
  simp only [beq_iff_eq] at hdd
  subst hdd
  obtain ⟨k, hk, hks⟩ := hslot
  have hd' : d' ∈ ob.term.succs := by rw [ht, Term.succs_mapOps]; exact hd
  have hex : m = .sccp → ((ctxOf m f s F).E.find? d').isSome = true ∧
      edgeExec (ctxOf m f s F).inB (ctxOf m f s F).E (ctxOf m f s F).dead b d' = true :=
    fun h => exec_next (Sf.sccp h) rfl hib (H.sc h).1 hk hks
  refine ⟨(e, some b, d'), .refl _ _, rfl, hes, hds, H.sy,
    blockInv_of_point Sf.hv hib H.side.reach H.side.pi hd,
    fun pblk hp => by rw [hib] at hp; cases hp; exact H.side.pu, H.kb, H.cs,
    ancReach_edge Sf.hv H.side.anc ⟨ib, hib, hd⟩,
    blockInv_of_point Sf.hv' hob H'.reach H'.pi hd',
    fun pblk hp => by rw [hob] at hp; cases hp; exact H'.pu,
    ancReach_edge Sf.hv' H'.anc ⟨ob, hob, hd'⟩,
    fun p hp => ?_, fun h => (hex h).1⟩
  simp only [Option.some.injEq] at hp
  subst hp
  exact ⟨H.side.anc, H'.anc, fun h => ⟨(hex h).2, (H.sc h).2⟩, fun cls pts hm pblk hpb => by
    rw [hib] at hpb; cases hpb; exact H.gv cls pts hm⟩

/-- `RS` is a simulation of the input by the output. -/
theorem SF.sim_sp {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl)
    (hc : m.symDel = true → E.c.Has syms) : SimSpR E Cl' Cl s.func f (RS m f s F E.c) := by
  rintro ⟨env', prev', b⟩ ⟨env, prev, b₀⟩ hR inh w' w hw r'
    ⟨ob, env₁', hob, he', w₀', hs₀', out', hbody', hterm'⟩
  have hbb := hR.1
  simp only [Prod.mk.injEq] at hbb
  obtain ⟨rfl, rfl⟩ := hbb
  simp only at hob he' hbody' hterm' ⊢
  obtain ⟨ib, hib, B⟩ := Sf.A.block hob
  obtain ⟨e₁, hex, hm⟩ := enter_of_approx (Sf.enter_approx E.c hR hib hob B) hw he'
  rw [Sf.A.name] at hs₀'
  obtain ⟨w₀, hs₀, hw₀⟩ := WRel.havoc hw hs₀'
  obtain ⟨out, hbody_in, hres⟩ := Sf.body_sp hcall hc hib hob B.body 0 0 env₁' e₁ true rfl rfl
    (Nat.zero_le _) (Nat.zero_le _) hm w₀' w₀ hw₀ out'
    (ExecSpBody.rename (congrArg E.Res Sf.A.name) (congrArg E.Slots Sf.A.name) hbody')
  have hsf : ib.slotFree = false → ob.slotFree = false := fun h => by
    unfold Block.slotFree at h ⊢
    rw [Sf.A.term B.term, Term.memFree_mapOps]
    cases hi : ib.body.any Stmt.slotWrite
    · rw [hi] at h; simp only [Bool.not_false, Bool.true_and] at h; simp [h]
    · have := Sub.slot (fun a b hk hsw => by
          rcases Sf.A.stmt hk with rfl | ⟨_, hr⟩
          · exact Stmt.slotWrite_mapOps (fun _ _ => rfl) hsw
          · obtain ⟨-, p, -, -, -, hp, -⟩ := replaceOk_spec hr
            rw [slotWrite_pureInst hp] at hsw; cases hsw)
        (fun a hd => slotWrite_deletableIn (Sf.A.deletable _ hd)) B.body hi
      simp [this]
  exact SimOut.of_body (fun ob out hb ha => spFrom_of_body hib hex hs₀ hb ha)
    (fun ob t w₁ hb ha => reach_of_body hib hex hs₀ hb ha) hbody_in hres hsf
    (by rcases out' with _ | ⟨_, _⟩ <;> exact Sf.A.name ▸ hterm')
    fun e₂' e₂ w₂' w₂ r' hm₂ hw₂ hr' => Sf.term_sp hib hob B hw₂ hm₂ hr'

/-- The output function is simulated by the input function from the entry. -/
theorem SF.funcSim (E : SpEnv) (hc : m.symDel = true → E.c.Has syms) :
    ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSpR E Cl' Cl s.func f R := by
  refine ⟨RS m f s F E.c, fun Cl' Cl hcall => ⟨Sf.A.params, Sf.sim_sp hcall hc,
    fun e' he' => ?_⟩⟩
  -- the entries have one id
  obtain ⟨e, he, hid⟩ : ∃ e, f.blocks.head? = some e ∧ e'.id = e.id := by
    cases hf : f.blocks with
    | nil =>
      have := Sf.A.len; rw [hf] at this
      cases hg : s.func.blocks with
      | nil => rw [hg] at he'; cases he'
      | cons _ _ => rw [hg] at this; simp at this
    | cons x l =>
      refine ⟨x, rfl, ?_⟩
      have := Sf.A.ids
      rw [hf] at this
      cases hg : s.func.blocks with
      | nil => rw [hg] at he'; cases he'
      | cons y l' =>
        rw [hg] at this he'
        simp only [List.head?_cons, Option.some.injEq] at he'
        subst he'
        simp only [List.map_cons, List.cons.injEq] at this
        exact this.1.symm
  refine ⟨e, he, fun args hargs I w w₁ env hb => ?_⟩
  have hU := UniqueDefs.of_ssa Sf.hs
  have hi := (entry_inv Sf.wf Sf.hv he hargs) I w env w₁ hb
  have hi' : BlockInv s.func (domTree s.func) (env, none, e.id) := by
    have := entry_inv Sf.wf' Sf.hv' he' hargs
    rw [Sf.A.params, hid] at this
    exact this I w env w₁ hb
  have hfold := ((returns_bind {} f.params args) I w env w₁ hb).2
  rw [hid]
  refine ⟨rfl, EnvSub.refl _, fun k hk => ?_, by rw [hfold]; exact symInv_params hU E.c args, hi,
    trivial, ?_, ?_, ancReach_entry Sf.hv he, hi', trivial, ?_, (fun p hp => by cases hp),
    fun h => ?_⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
    rw [hfold] at hv
    rcases fold_get_cases _ _ _ _ hv with ⟨x, hx, rfl, _⟩ | ⟨he₀, _⟩
    · exact defsOf_isSome (param_def (Sf.A.params ▸ (List.of_mem_zip hx).1))
    · simp at he₀
  · -- the parameters have no claims
    intro v n hvn
    rw [hfold] at hvn
    rcases fold_get_cases _ _ _ _ hvn with ⟨x, hx, rfl, _⟩ | ⟨he₀, _⟩
    · have := kb_param Sf.A.kb (defsOf_find hU (param_def (List.of_mem_zip hx).1))
      show (kbOf (kbMap F) x.1.1).Sat n
      rw [this]
      exact sat_unknown n
    · simp at he₀
  · intro v c0 n hcv hvn
    by_cases hms : m = .sccp
    · rw [hfold] at hvn
      rcases fold_get_cases _ _ _ _ hvn with ⟨x, hx, rfl, _⟩ | ⟨he₀, _⟩
      · have hcl := (Sf.sccp hms).claims _ c0 hcv
        have hp : (ctxOf m f s F).inD.find? x.1.1 = some .param :=
          defsOf_find hU (param_def (List.of_mem_zip hx).1)
        rw [hp] at hcl
        cases hcl
      · simp at he₀
    · rw [Sf.cs_empty hms] at hcv; simp at hcv
  · rw [← hid]
    exact ancReach_entry Sf.hv' he'
  · have := (Sf.sccp h).closed
    unfold execClosed at this
    simp only [Bool.and_eq_true, Option.any_eq_true] at this
    rw [he] at this
    simpa using this.1

end sim

/-! ## The step kinds -/

/-- The shared check accepting a step, in any mode, with SCCP's facts in SCCP mode, in a context
    with the section's symbols where the mode deletes symbol instructions: the output function is
    simulated by the well-formed input function. -/
theorem aliasReject_funcSim {m : Mode} (hm : m.Ok) {f : Func}
    {ids : Option (List (List Nat))} {s : FuncSnap} {F : StepFacts} (hwf : f.wf sig syms = true)
    (h : aliasReject m f ids s F = none) (hsc : m = .sccp → SccpSpec f (ctxOf m f s F))
    (E : SpEnv) (hc : m.symDel = true → E.c.Has syms) :
    ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSpR E Cl' Cl s.func f R := by
  obtain ⟨_, pairs, deleted, σ, _, A⟩ := aliasReject_spec h
  exact SF.funcSim (sig := sig) (syms := syms) ⟨A, hwf, hm, hsc⟩ E hc

theorem knownBitsSimplify_funcSim {f : Func} {ids : Option (List (List Nat))} {s : FuncSnap}
    {F : StepFacts} (hwf : f.wf sig syms = true) (h : checkKnownBitsSimplify f ids s F = true)
    (E : SpEnv) : ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSpR E Cl' Cl s.func f R := by
  unfold checkKnownBitsSimplify kbsReject kbsRejectWith at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · exact aliasReject_funcSim (Or.inl rfl) hwf (Option.isNone_iff_eq_none.mp h)
      (fun h => by cases h) E (fun h => by cases h)
  · simp [demandRounds] at h

theorem sccpFold_funcSim {f : Func} {ids : Option (List (List Nat))} {s : FuncSnap}
    {F : StepFacts} (hwf : f.wf sig syms = true) (h : checkSccpFold f ids s F = true)
    (E : SpEnv) : ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSpR E Cl' Cl s.func f R := by
  unfold checkSccpFold sccpReject at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  next hs =>
  simp only [Bool.not_eq_true, Bool.not_eq_false'] at hs
  exact aliasReject_funcSim (Or.inr (Or.inl rfl)) hwf (Option.isNone_iff_eq_none.mp h)
    (fun _ => sccpSpec_of hs) E (fun h => by cases h)

theorem scalarCanonicalize_funcSim {f : Func} {ids : Option (List (List Nat))} {s : FuncSnap}
    {F : StepFacts} (hwf : f.wf sig syms = true) (h : checkScalarCanonicalize f ids s F = true)
    (E : SpEnv) (hc : E.c.Has syms) :
    ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSpR E Cl' Cl s.func f R := by
  unfold checkScalarCanonicalize scalarReject at h
  split at h
  · cases h
  split at h
  · cases h
  exact aliasReject_funcSim (Or.inr (Or.inr (Or.inl rfl))) hwf (Option.isNone_iff_eq_none.mp h)
    (fun h => by cases h) E fun _ => hc

theorem knownBitsSimplify_stepSp : StepSp .knownBitsSimplify :=
  StepSp.of_func fun _ _ _ E _ _ _ _ _ hw h _ => by
    obtain ⟨R, hR⟩ := knownBitsSimplify_funcSim hw (by simpa only [checkFunc] using h) E
    exact ⟨R, fun Cl' Cl hcl _ => (hR Cl' Cl hcl).funcSimSp⟩

theorem sccpFold_stepSp : StepSp .sccpFold :=
  StepSp.of_func fun _ _ _ E _ _ _ _ _ hw h _ => by
    obtain ⟨R, hR⟩ := sccpFold_funcSim hw (by simpa only [checkFunc] using h) E
    exact ⟨R, fun Cl' Cl hcl _ => (hR Cl' Cl hcl).funcSimSp⟩

theorem scalarCanonicalize_stepSp : StepSp .scalarCanonicalize :=
  StepSp.of_func fun _ _ _ E _ _ _ _ hE hw h _ => by
    obtain ⟨R, hR⟩ := scalarCanonicalize_funcSim hw (by simpa only [checkFunc] using h) E hE
    exact ⟨R, fun Cl' Cl hcl _ => (hR Cl' Cl hcl).funcSimSp⟩

theorem knownBitsSimplify_stepSound : StepSound .knownBitsSimplify :=
  stepSound_of_stepSp knownBitsSimplify_stepSp

theorem sccpFold_stepSound : StepSound .sccpFold := stepSound_of_stepSp sccpFold_stepSp

theorem scalarCanonicalize_stepSound : StepSound .scalarCanonicalize :=
  stepSound_of_stepSp scalarCanonicalize_stepSp

end Fe.Sonatina.Steps.Schemas
