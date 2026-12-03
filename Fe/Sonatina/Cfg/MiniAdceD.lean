import Fe.Sonatina.Cfg.DefinedH
import Fe.Sonatina.Cfg.MiniAdce

/-!
# A second mini-ADCE, on the definedness layer (`Cfg/DefinedH.lean`)

`Cfg/MiniAdce.lean` removes a dead `trunc_nuw a T` whose operand `a` is an immediate or defined by
a statement earlier in the same block, so that the input is not stuck at it.  This one removes the
same statements with `a` any operand, and asks of the input only `hPre f = true`: the input's run
reaches the removed statement with the operand bound, by the definedness invariant
(`DefinedH.stmt_uses` at `DefinedH.execBody_inv` of the statements before it).

A test of the interface, not a pass to ship.  The proof is `Cfg/MiniAdce.lean`'s (`rm_body`,
`rm_sim`) with one more fact carried by the simulation relation: `DefinedH.BlockInv` of the
input's block state, kept by `DefinedH.oneBlock_inv` on the block the input runs.  What the
removal needed of the layer, in the order the proof calls it: `entry_inv` (the entry state),
`point_zero` (the point after the block's phis), `execBody_inv` (to the point before the removed
statement), `stmt_uses` (its operand evaluates), `oneBlock_inv` (the next block state).
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- The removable statement: `trunc_nuw a T` for any operand `a`, `T` an integer value type, its
    one value declared `T`. -/
def deadHD (s : H.HStmt) : Prop :=
  ∃ a n d, s.inst = .truncNuw a (.int n) ∧ H.Ty.value (.int n) = true ∧ s.dsts = [(d, .int n)]

/-- `f'` is `f` with dead statements removed, and `f` passes the definedness check. -/
structure RmSpecD (f' f : H.HFunc) : Prop where
  pre : hPre f = true
  rm : RmSpec hSyn (fun _ => deadHD) f' f
  /-- A dead `trunc_nuw`'s operand is a value `f` declares at a scalar type (an aggregate operand
      is stuck, not `ub`: removing the statement would not refine). -/
  scalar : ∀ b ∈ f.blocks, ∀ s ∈ b.body, deadHD s → ∀ a n, s.inst = .truncNuw a (.int n) →
    ∀ v, a = .var v → ∃ ty, f.Decl v ty ∧ H.Ty.value ty = true

/-- A dead `trunc_nuw`, whose operands evaluate: a value that fits, or `ub`. -/
theorem deadHD_run {c : H.Ctx} {I : ExecutionEnv} {s : H.HStmt} {e : H.HEnv} {st : H.State}
    (hd : deadHD s) (hx : ∀ o ∈ s.inst.args, ∃ v, H.evalOp e o = some v ∧ v.isScalar = true) :
    (∃ vs e₂, HStep c I e st s (.ok vs st) ∧ H.bindVals c.structs e s.dsts vs = some e₂) ∨
      ∃ x, HStep c I e st s (.halt x) ∧ (x = .ub ∨ x = .exhausted) := by
  obtain ⟨a, n, d, hi, hv, hds⟩ := hd
  obtain ⟨x, hx, hsc⟩ := hx a (by simp [hi, H.HInst.args, H.HInst.skel, Inst.args])
  by_cases hpn : x.isPtr = true ∧ n < 256
  · refine .inr ⟨.ub, .ub ?_, .inl rfl⟩
    rw [hi, H.stepInst_truncNuw hx hsc hv, if_pos hpn]
  by_cases hlt : st.word x < 2 ^ n
  · refine .inl ⟨[.int n (st.word x)], e.insert d (.int n (st.word x)), .ok ?_, ?_⟩
    · rw [hi, H.stepInst_truncNuw hx hsc hv, if_neg hpn, if_pos hlt]
    · rw [hds]
      simp [H.bindVals, H.Val.fitsIn, hlt]
  · refine .inr ⟨.ub, .ub ?_, .inl rfl⟩
    rw [hi, H.stepInst_truncNuw hx hsc hv, if_neg hpn, if_neg hlt]

/-- A block's statements with one removed, from related environments and states: the input's run
    relates or excuses.  As `rm_body`, with the input's operand bound by the invariant at the
    point before the removed statement. -/
theorem rmD_body {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)}
    (hC : CallLe (Rel.eqSub (HLang c I)) C' C) {f f' : H.HFunc} (hP : hPre f = true) {b : Nat}
    {bb : H.HBlock} (hbb : f.block? b = some bb) (hr : (f.dom.reach.find? b).isSome = true)
    {body' : List H.HStmt} (hbody : RmBody hSyn (fun _ => deadHD) f' body' bb.body)
    (hdef : ∀ s ∈ body', ∀ d ∈ hSyn.dsts s, Defines hSyn f' d.1)
    {ρ : (Rel.eqSub (HLang c I)).W} {e' e : (HLang c I).Env} {st' st : (HLang c I).St}
    (he : (Rel.eqSub (HLang c I)).env ρ e' e) (hst : (Rel.eqSub (HLang c I)).st ρ st' st)
    (hscl : ∀ s ∈ bb.body, deadHD s → ∀ a n, s.inst = .truncNuw a (.int n) →
      ∀ v, a = .var v → ∃ ty, f.Decl v ty ∧ H.Ty.value ty = true)
    (hod : OutDef hSyn f' e') (hpi : DefinedH.PointInv f c.structs b 0 e) {bo' : (HLang c I).BO}
    (h : ExecBodyO (HLang c I) C' e' body' st' bo') :
    ∃ bo, ExecBodyO (HLang c I) C e bb.body st bo ∧ (Rel.eqSub (HLang c I)).bref ρ bo' bo := by
  have hF := fundH c I
  rcases hbody with rfl | ⟨pre, s, post, h1, rfl, hd, hfresh⟩
  · exact h.fund hF hC ρ e st he hst
  rcases ExecBodyO.split h with ⟨x', rfl, h₁⟩ | ⟨e₃', st₃', h₁, h₂⟩
  · obtain ⟨bo, hbo, hbr⟩ := h₁.fund hF hC ρ e st he hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact ⟨_, by rw [h1]; exact hbo.append_halt, .inl ⟨x, rfl, hx⟩⟩
    cases bo with
    | cont _ _ => exact hbr.elim
    | halt x => exact ⟨_, by rw [h1]; exact hbo.append_halt, .inr hbr⟩
  · obtain ⟨bo, hbo, hbr⟩ := h₁.fund hF hC ρ e st he hst
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact ⟨_, by rw [h1]; exact hbo.append_halt, .inl ⟨x, rfl, hx⟩⟩
    cases bo with
    | halt x => exact hbr.elim
    | cont e₃ st₃ =>
      obtain ⟨ρ₂, hle₂, he₃, hst₃⟩ := hbr
      have hod₃ : OutDef hSyn f' e₃' :=
        OutDef.body (rmLawsH c I) h₁ (fun s hs => hdef s (List.mem_append_left _ hs)) hod
      -- the input is at the point before the removed statement, where its operands are bound
      have hpi₃ : DefinedH.PointInv f c.structs b pre.length e₃ := DefinedH.prefix_inv hP hbb h1 hbo hpi
      have hs : bb.body[pre.length]? = some s := by rw [h1]; simp
      have hx := DefinedH.stmt_uses hP hbb hr hs hpi₃
      obtain ⟨a₀, n₀, d₀, hi₀, hv₀, hds₀⟩ := hd
      have hs_mem : s ∈ bb.body := List.mem_of_getElem? hs
      rcases deadHD_run (c := c) (I := I) (st := st₃) ⟨a₀, n₀, d₀, hi₀, hv₀, hds₀⟩
        (fun o ho => by
          obtain ⟨val, hval, hfit⟩ := hx o ho
          refine ⟨val, hval, ?_⟩
          have ho' : o = a₀ := by
            simpa [hi₀, H.HInst.args, H.HInst.skel, Inst.args] using ho
          subst ho'
          cases o with
          | imm b v => simp only [H.evalOp, Option.some.injEq] at hval; subst hval; rfl
          | var v =>
            obtain ⟨ty, hdecl, hty⟩ := hscl s hs_mem ⟨_, n₀, d₀, hi₀, hv₀, hds₀⟩ _ n₀ hi₀ v rfl
            have := hfit v ty rfl hdecl
            rw [H.Val.fitsIn_eq_fits_of_value hty] at this
            exact H.Val.isScalar_of_fits this) with
        ⟨vs, e₄, hs₄, hb₄⟩ | ⟨x, hs₄, hx⟩
      · -- The input binds the removed values, which the output never binds.
        have he₄ : (Rel.eqSub (HLang c I)).env ρ₂ e₃' e₄ := (rmLawsH c I).env_frame he₃ fun k v' hk => by
          have hkd : k ∉ (hSyn.dsts s).map (·.1) := fun hm => by
            obtain ⟨d, hd', rfl⟩ := List.mem_map.mp hm
            rw [hod₃ _ (hfresh d hd')] at hk
            cases hk
          exact (rmLawsH c I).frame hb₄ k hkd
        obtain ⟨bo, hbo₂, hbr₂⟩ := h₂.fund hF hC ρ₂ e₄ st₃ he₄ hst₃
        exact ⟨bo, by rw [h1]; exact hbo.append (.step hs₄ hb₄ hbo₂),
          Rel.bref_weaken hle₂ hbr₂⟩
      · -- The input's removed statement halts with an excuse.
        exact ⟨_, by rw [h1]; exact hbo.append (.halt hs₄), .inl ⟨x, rfl, hx⟩⟩


/-- The removal is a refinement, parametric in the calls. -/
theorem rmD_sim {c : H.Ctx} {I : ExecutionEnv} {f' f : H.HFunc} (hs : RmSpecD f' f) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  intro C C' hC ρ args' args st' st o' ha hst ⟨e₀', env', he₀', hp', hr'⟩
  have hF := fundH c I
  have hL := rmLawsH c I
  have hdefB : ∀ b ∈ hSyn.blocks f', (∀ φ ∈ hSyn.phis b, Defines hSyn f' φ.dst) ∧
      ∀ s ∈ hSyn.body b, ∀ d ∈ hSyn.dsts s, Defines hSyn f' d.1 := fun b hb =>
    ⟨fun φ hφ => .inr ⟨b, hb, .inl (List.mem_map_of_mem hφ)⟩,
     fun s hs d hd => .inr ⟨b, hb, .inr ⟨s, hs, List.mem_map_of_mem hd⟩⟩⟩
  let Q : (HLang c I).BState → (HLang c I).BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    p' = p ∧ b' = b ∧ OutDef hSyn f' e' ∧ DefinedH.BlockInv f c.structs e p b ∧
      ∃ ρ', (Rel.eqSub (HLang c I)).le ρ ρ' ∧ (Rel.eqSub (HLang c I)).env ρ' e' e ∧
        (Rel.eqSub (HLang c I)).st ρ' st' st
  have sim : Sim (HLang c I) C' C f' f Q ((Rel.eqSub (HLang c I)).fres ρ) := by
    rintro ⟨e', p, id, st₁'⟩ ⟨e, p₀, id₀, st₁⟩ n' ⟨hp, hid, hod, hbi, ρ₁, hle, he, hst₁⟩ h₁
    subst p₀
    subst id₀
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, -, hph, htm, hbody⟩ := rm_find hs.rm.blocks hob
    have hobm := List.mem_of_find?_eq_some hob
    have he₁'' : (HLang c I).enter e' p bb = some e₁' := by
      unfold Lang.enter at he₁' ⊢
      rw [← hph]
      exact he₁'
    obtain ⟨e₁, he₁, hr₁⟩ := hF.enter he p bb he₁''
    have hpi := DefinedH.point_zero hs.pre hbi hbb he₁
    have hod₁ : OutDef hSyn f' e₁' := by
      unfold Lang.enter at he₁'
      rcases hm : (hSyn.phis ob).mapM (fun φ => p >>= Steps.inc φ >>= (HLang c I).evalOp e') with _ | vs
      · rw [hm] at he₁'; cases he₁'
      rw [hm] at he₁'
      refine OutDef.bind hL hod (fun d hd => ?_) he₁'
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      exact (hdefB ob hobm).1 φ hφ
    rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
    · obtain ⟨bo, hbo, hbr⟩ := rmD_body hC hs.pre hbb hbi.reach hbody (hdefB ob hobm).2 hr₁ hst₁ (hs.scalar bb (List.mem_of_find?_eq_some hbb)) hod₁
        hpi hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases bo with
      | cont _ _ => exact hbr.elim
      | halt x => exact .inr ⟨_, .done (.bodyHalt hbb he₁ hbo), hbr⟩
    · obtain ⟨bo, hbo, hbr⟩ := rmD_body hC hs.pre hbb hbi.reach hbody (hdefB ob hobm).2 hr₁ hst₁ (hs.scalar bb (List.mem_of_find?_eq_some hbb)) hod₁
        hpi hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases bo with
      | halt x => exact hbr.elim
      | cont e₂ st₂ =>
        obtain ⟨ρ₂, hle₂, he₂, hst₂⟩ := hbr
        rw [htm] at ht'
        obtain ⟨r, hr, hrr⟩ := hF.term he₂ hst₂ ht'
        have hod₂ : OutDef hSyn f' e₂' := OutDef.body hL hb' (hdefB ob hobm).2 hod₁
        cases r' with
        | goto d' st₃' =>
          cases r with
          | goto d st₃ =>
            obtain ⟨hdd, ρ₃, hle₃, hst₃⟩ := hrr
            subst hdd
            exact .inr ⟨_, ⟨rfl, rfl, hod₂, DefinedH.oneBlock_inv hs.pre hbi (.goto hbb he₁ hbo hr),
              ρ₃, (Rel.eqSub (HLang c I)).le_trans hle ((Rel.eqSub (HLang c I)).le_trans hle₂ hle₃),
              hF.env_mono hle₃ he₂, hst₃⟩, fun o ho => .next (.goto hbb he₁ hbo hr) ho⟩
          | ret _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | ret vs' st₃' =>
          cases r with
          | ret vs st₃ =>
            obtain ⟨ρ₃, hle₃, hvs, hst₃⟩ := hrr
            exact .inr ⟨_, .done (.ret hbb he₁ hbo hr), ρ₃,
              (Rel.eqSub (HLang c I)).le_trans hle ((Rel.eqSub (HLang c I)).le_trans hle₂ hle₃),
              hvs, hst₃⟩
          | goto _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | halt x' =>
          cases r with
          | halt x => exact .inr ⟨_, .done (.halt hbb he₁ hbo hr), hrr⟩
          | goto _ _ => exact hrr.elim
          | ret _ _ => exact hrr.elim
  -- The entry.
  have hod₀ : OutDef hSyn f' env' :=
    OutDef.bind hL (fun k _ => by simp) (fun d hd => .inl (List.mem_map_of_mem hd)) hp'
  rw [hs.rm.params] at hp'
  obtain ⟨env, hp, henv⟩ := hF.bindV (hF.env_empty ρ) ha hp'
  obtain ⟨e₀, hh, hid⟩ := rm_head hs.rm.blocks he₀'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env, none, hSyn.bid e₀, st)
    ⟨rfl, hid, hod₀, DefinedH.entry_inv hs.pre hh hp, ρ, (Rel.eqSub (HLang c I)).le_refl ρ, henv, hst⟩
  exact ⟨o, ⟨e₀, env, hh, hp, ho⟩, hor⟩

/-- The test at module level: a section whose functions are those of another, each with dead
    `trunc_nuw`s removed from a function that passes the definedness check, refines it.  Where a
    removed `trunc_nuw` is `ub` in the input, the input's run halts `ub` there (`rmD_body`); where
    that is in a callee, the input's caller halts `ub` at the call. -/
theorem rmD_stepRefines {S S' : H.HSection} (hentry : S'.entry = S.entry)
    (hsym : S'.symbols = S.symbols) (hstr : S'.module.structs = S.module.structs)
    (hglob : S'.module.globals = S.module.globals)
    (hf : ∀ g f', S'.module.func? g = some f' →
      ∃ f, S.module.func? g = some f ∧ RmSpecD f' f) :
    H.StepRefines S S' :=
  stepRefinesH_of_funcSim (R := fun _ => Rel.eqSub _) (fun _ => ())
    (fun _ args _ => ⟨Rel.forall₂_eq args, rfl⟩)
    (fun _ _ _ h => by rw [← Rel.eqWith_fres h, fIn_fOut]) hentry hsym hstr hglob
    fun g f' hg => by
    obtain ⟨f, hfS, hs⟩ := hf g f' hg
    exact ⟨f, hfS, fun I => rmD_sim hs _⟩

end Fe.Sonatina.Cfg
