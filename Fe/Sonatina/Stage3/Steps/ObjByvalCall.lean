import Fe.Sonatina.Stage3.Steps.ObjByvalExec

/-!
# A call of a function with a plan (`s3/s4b`)

The window of a call of a planned function: the allocations of the hidden outputs, the copies of the
by-value arguments, the new call, and the loads of the used hidden outputs.  `win_pcall` runs the output's
window against the input's call, through the convention `byvalConv` and `injW_call_conv_before`: the input's
call returns the results the output loads, the world has grown and the caller's blocks `S` are as they were.
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- What the loads after a call say of the aliases they name. -/
theorem resultStmts_facts (cx : Cx) :
    ∀ (dm : List ((Nat × Ty) × RetMode)) (ds' os ls : List Nat) (lds : List HStmt) (al : List (Nat × Nat))
      (us : List Nat), cx.resultStmts dm ds' os ls = some (lds, al, us) →
      (∀ p ∈ al, cx.ren.lookup p.1 = some p.2) ∧ (∀ d ∈ dm.map (·.1.1), d ∈ al.map (·.1) ∨ d ∈ us) ∧
      (∀ d ∈ us, cx.ren.lookup d = none) ∧ (∀ x ∈ ds' ++ ls, x ∈ al.map (·.2)) ∧
      (∀ p ∈ al, p.1 ∈ dm.map (·.1.1))
  | [], ds', os, ls, lds, al, us, h => by
    cases ds' <;> cases os <;> cases ls <;> simp [Cx.resultStmts] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | ((d, Td), .direct T) :: dm, ds', os, ls, lds, al, us, h => by
    cases ds' with
    | nil => simp [Cx.resultStmts] at h
    | cons d' ds'' =>
      simp only [Cx.resultStmts] at h
      split at h
      · rename_i hlook
        obtain ⟨⟨ss₀, al₀, us₀⟩, h₀, h⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨f1, f2, f3, f4, f5⟩ := resultStmts_facts cx dm ds'' os ls _ al₀ us₀ h₀
        have hl : cx.ren.lookup d = some d' := by simpa using hlook
        refine ⟨?_, ?_, f3, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hl
          · exact f1 p hp
        · intro x hx
          simp only [List.map_cons, List.mem_cons] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inl (Or.inl rfl)
          · rcases f2 x hx with h | h
            · exact Or.inl (Or.inr h)
            · exact Or.inr h
        · intro x hx
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
          simp only [List.map_cons, List.mem_cons]
          rcases hx with rfl | hx | hx
          · exact Or.inl rfl
          · exact Or.inr (f4 x (List.mem_append.mpr (Or.inl hx)))
          · exact Or.inr (f4 x (List.mem_append.mpr (Or.inr hx)))
        · intro p hp
          simp only [List.map_cons, List.mem_cons]
          rcases List.mem_cons.mp hp with rfl | hp
          · exact Or.inl rfl
          · exact Or.inr (f5 p hp)
      · simp at h
  | ((d, Td), .out T) :: dm, ds', os, ls, lds, al, us, h => by
    cases os with
    | nil => simp [Cx.resultStmts] at h
    | cons o os' =>
      simp only [Cx.resultStmts] at h
      by_cases hu : cx.used.contains d = true
      · rw [if_pos hu] at h
        cases ls with
        | nil => simp at h
        | cons l ls' =>
          simp only at h
          split at h
          · rename_i hlook
            obtain ⟨⟨ss₀, al₀, us₀⟩, h₀, h⟩ := Option.map_eq_some_iff.mp h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨f1, f2, f3, f4, f5⟩ := resultStmts_facts cx dm ds' os' ls' _ al₀ us₀ h₀
            have hl : cx.ren.lookup d = some l := by simpa using hlook
            refine ⟨?_, ?_, f3, ?_, ?_⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hl
              · exact f1 p hp
            · intro x hx
              simp only [List.map_cons, List.mem_cons] at hx ⊢
              rcases hx with rfl | hx
              · exact Or.inl (Or.inl rfl)
              · rcases f2 x hx with h | h
                · exact Or.inl (Or.inr h)
                · exact Or.inr h
            · intro x hx
              simp only [List.mem_append, List.mem_cons] at hx
              simp only [List.map_cons, List.mem_cons]
              rcases hx with hx | rfl | hx
              · exact Or.inr (f4 x (List.mem_append.mpr (Or.inl hx)))
              · exact Or.inl rfl
              · exact Or.inr (f4 x (List.mem_append.mpr (Or.inr hx)))
            · intro p hp
              simp only [List.map_cons, List.mem_cons]
              rcases List.mem_cons.mp hp with rfl | hp
              · exact Or.inl rfl
              · exact Or.inr (f5 p hp)
          · simp at h
      · rw [if_neg hu] at h
        split at h
        · rename_i hnone
          obtain ⟨⟨ss₀, al₀, us₀⟩, h₀, h⟩ := Option.map_eq_some_iff.mp h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨f1, f2, f3, f4, f5⟩ := resultStmts_facts cx dm ds' os' ls _ al₀ us₀ h₀
          have hl : cx.ren.lookup d = none := by simpa using hnone
          refine ⟨f1, ?_, ?_, f4, fun p hp => ?_⟩
          · intro x hx
            simp only [List.map_cons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact Or.inr (List.mem_cons_self ..)
            · rcases f2 x hx with h | h
              · exact Or.inl h
              · exact Or.inr (List.mem_cons_of_mem _ h)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hl
            · exact f3 x hx
          · simp only [List.map_cons, List.mem_cons]
            exact Or.inr (f5 p hp)
        · simp at h


/-- The calling conventions of a section: those of the plans, the identity for the other functions. -/
def kOf (sigMap : List (String × SigPlan)) (c : H.Ctx) (I : ExecutionEnv) (g : String) :
    Conv (Rel2.injW c c I) :=
  match sigMap.lookup g with
  | some gp => byvalConv c I gp
  | none => Conv.id (Rel2.injW c c I)

/-- The types a plan passes by object span some cells. -/
def PlanOk (structs : List (String × List Ty)) (gp : SigPlan) : Prop :=
  (∀ T ∈ gp.outTys, ∃ n, H.sizeOf structs sizeFuel T = some n ∧ 0 < n ∧ Ty.vType structs sizeFuel T = true) ∧
  (∀ T, ArgMode.byval T ∈ gp.args → ∃ n, H.sizeOf structs sizeFuel T = some n ∧ 0 < n ∧
    Ty.vType structs sizeFuel T = true)

theorem hpos_of_planOk {structs : List (String × List Ty)} {gp : SigPlan} (h : PlanOk structs gp)
    {args : List Operand} (hl : args.length = gp.args.length) :
    ∀ p ∈ args.zip gp.args, ∀ T, p.2 = .byval T → ∃ n, H.sizeOf structs sizeFuel T = some n ∧ 0 < n ∧
      Ty.vType structs sizeFuel T = true := by
  intro p hp T hT
  exact h.2 T (by rw [← hT]; exact (List.of_mem_zip hp).2)

theorem outTys_zip_map (os : List Nat) (Ts : List Ty) (h : os.length = Ts.length) :
    (os.zip Ts).map (·.1) = os := by
  simp [List.map_fst_zip, h]

theorem nodup4 {a b c d : List Nat} (h : (a ++ b ++ c ++ d).Nodup) :
    a.Nodup ∧ b.Nodup ∧ c.Nodup ∧ d.Nodup ∧ (∀ x ∈ a, x ∉ b) ∧ (∀ x ∈ a, x ∉ c) ∧ (∀ x ∈ a, x ∉ d) ∧
      (∀ x ∈ b, x ∉ c) ∧ (∀ x ∈ b, x ∉ d) ∧ (∀ x ∈ c, x ∉ d) := by
  simp only [List.nodup_append] at h
  obtain ⟨⟨⟨ha, hb, hab⟩, hc, habc⟩, hd, habcd⟩ := h
  refine ⟨ha, hb, hc, hd, fun x hx hxb => hab x hx x hxb rfl,
    fun x hx hxc => habc x (List.mem_append.mpr (Or.inl hx)) x hxc rfl,
    fun x hx hxd => habcd x (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx)))) x hxd rfl,
    fun x hx hxc => habc x (List.mem_append.mpr (Or.inr hx)) x hxc rfl,
    fun x hx hxd => habcd x (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hx)))) x hxd rfl,
    fun x hx hxd => habcd x (List.mem_append.mpr (Or.inr hx)) x hxd rfl⟩

theorem nodup3 {a b c : List Nat} (ha : a.Nodup) (hb : b.Nodup) (hc : c.Nodup) (hab : ∀ x ∈ a, x ∉ b)
    (hac : ∀ x ∈ a, x ∉ c) (hbc : ∀ x ∈ b, x ∉ c) : (a ++ b ++ c).Nodup := by
  simp only [List.nodup_append]
  refine ⟨⟨ha, hb, fun x hx y hy e => hab x hx (e ▸ hy)⟩, hc, fun x hx y hy e => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · exact hac x hx (e ▸ hy)
  · exact hbc x hx (e ▸ hy)

theorem mapM_var_of_forall₂ {env : HEnv} :
    ∀ {os : List Nat} {bbs : List Nat},
      List.Forall₂ (fun o bb => env[o]? = some (H.Val.ptr bb 0)) os bbs →
      (os.map Operand.var).mapM (H.evalOp env) = some (bbs.map fun bb => H.Val.ptr bb 0)
  | _, _, .nil => rfl
  | _, _, .cons h hs => by
    simp only [List.map_cons, List.mapM_cons]
    have : H.evalOp env (.var _) = some _ := h
    rw [this, mapM_var_of_forall₂ hs]
    rfl

theorem foldl_insert_spec :
    ∀ (ds : List (Nat × Ty)) (vs : List H.Val) (env : HEnv), vs.length = ds.length →
      (ds.map (·.1)).Nodup →
      (∀ x, x ∉ ds.map (·.1) → ((ds.zip vs).foldl (fun e x => e.insert x.1.1 x.2) env)[x]? = env[x]?) ∧
      List.Forall₂ (fun d v => ((ds.zip vs).foldl (fun e x => e.insert x.1.1 x.2) env)[d.1]? = some v) ds vs
  | [], [], _, _, _ => ⟨fun _ _ => rfl, .nil⟩
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | d :: ds, v :: vs, env, hl, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.foldl_cons]
    obtain ⟨f1, f2⟩ := foldl_insert_spec ds vs (env.insert d.1 v) (by simpa using hl) hnd.2
    refine ⟨fun x hx => ?_, .cons ?_ ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at hx
      rw [f1 x hx.2, insert_get, if_neg (fun e => hx.1 e.symm)]
    · rw [f1 d.1 hnd.1, insert_get, if_pos rfl]
    · exact f2

theorem retsRel_length {structs : List (String × List Ty)} {inj : Inj} {st' : H.State} :
    ∀ {ms : List RetMode} {bs : List Nat} {vs' vs : List H.Val}, RetsRel structs inj st' ms bs vs' vs →
      vs.length = ms.length
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .direct _ hr => by simp [retsRel_length hr]
  | _, _, _, _, .out _ hr => by simp [retsRel_length hr]

/-- A call of a function with a plan, from the window to the return: the output's run is answered by the
    input's call, with the world grown and the caller's blocks `S` untouched. -/
theorem win_pcall {c : H.Ctx} {I : ExecutionEnv} {C' C : CallRel (HLang c I)}
    {sigMap : List (String × SigPlan)} (hC : CallLeConv (kOf sigMap c I) C' C) (cx : Cx)
    (hcs : cx.structs = c.structs) {s : HStmt} {g : String} {args : List Operand} {gp : SigPlan} {h : CallHint}
    {out rest : List HStmt} {a : Nat} {zs us : List Nat}
    (hg : sigMap.lookup g = some gp) (hplan : PlanOk c.structs gp)
    (hwin : cx.callWin s g args gp h out = .ok (rest, a, zs, us)) (hzn : zs.Nodup)
    {env' : HEnv} {st' st : H.State} {w : InjW} (hs : StRelW w st' st) {S : List Nat}
    (hSb : ∀ b ∈ S, b < st'.blocks.size ∧ w.inj.map b = none ∧ w.priv b = none)
    {vs ys : List H.Val} (hys : List.Forall₂ (fun a y => H.evalOp env' (cx.rn a) = some y) args ys)
    (hrel : List.Forall₂ (ValRel w.inj) ys vs)
    (hfr : ∀ a ∈ args, ∀ x ∈ (cx.rn a).ids, x ∉ h.os ++ h.cs)
    {bo : (HLang c I).BO} (hrun : ExecBodyO (HLang c I) C' env' out st' bo) :
    (∃ x, (HLang c I).Excuse x ∧ C g vs st (.halt x)) ∨ (∃ x, bo = .halt x ∧ C g vs st (.halt x)) ∨
    ∃ (rs : List H.Val) (st₁ : H.State) (w₁ : InjW) (env₃ : HEnv) (st₁' : H.State) (lds : List HStmt)
      (al : List (Nat × Nat)),
      C g vs st (.ret rs st₁) ∧ InjW.le w w₁ ∧ w₁.priv = w.priv ∧ StRelW w₁ st₁' st₁ ∧
      (∀ b ∈ S, st₁'.blocks[b]? = st'.blocks[b]? ∧ w₁.inj.map b = none) ∧
      (∀ x, x ∉ zs → env₃[x]? = env'[x]?) ∧
      cx.resultStmts (s.dsts.zip gp.rets) h.ds' h.os h.ls = some (lds, al, us) ∧
      H.Val.fitsEach c.structs rs (s.dsts.map (·.2)) = true ∧ rs.length = s.dsts.length ∧
      (∀ p ∈ al, ∀ v, ((s.dsts.map (·.1)).zip rs).lookup p.1 = some v →
        ∃ v', env₃[p.2]? = some v' ∧ ValRel w₁.inj v' v) ∧
      ExecBodyO (HLang c I) C' env₃ rest st₁' bo := by
  obtain ⟨cps, newArgs, lds, al, hcp, hres, hout, hzs, -, hdt, hargl, hosl, hdsl, hdsn, hI2, -⟩ :=
    callWin_spec hwin
  rw [hcs] at hcp
  subst hout hzs
  obtain ⟨hnos, hncs, hnds, hnls, hosc, hosd, hosl', hcsd, hcsl, hdsl'⟩ := nodup4 hzn
  have hl₁1 : (h.os.zip gp.outTys).map (·.1) = h.os := outTys_zip_map _ _ hosl
  have hl₁2 : (h.os.zip gp.outTys).map (·.2) = gp.outTys := by
    simp [List.map_snd_zip, hosl]
  have hl₁n : (h.os.zip gp.outTys).length = h.os.length := by simp [hosl]
  -- the allocations of the hidden outputs
  have hrun₁ : ExecBodyO (HLang c I) C' env' ((h.os.zip gp.outTys).map (fun p => allocStmt p.1 p.2) ++
      (cps ++ (⟨h.ds'.zip gp.outRetTys, .base (.call g (h.os.map Operand.var ++ newArgs))⟩ ::
        (lds ++ rest)))) st' bo := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrun
  obtain ⟨env₁, st₁, hsz₁, hold₁, hw₁, hh₁, henv₁, hfresh, hrel₁, hexec₁⟩ :=
    exec_allocs (h.os.zip gp.outTys) _ env' st' bo (by rw [hl₁1]; exact hnos) hrun₁
  have hs₁ : StRelW w st₁ st := hrel₁ w st hs
  -- the copies of the by-value arguments, at the world the call is made at
  set ρ : InjW := w.freeze st' st S with hρdef
  have hys₁ : List.Forall₂ (fun p y => H.evalOp env₁ (cx.rn p.1) = some y) (args.zip gp.args) ys :=
    forall₂_zip_fst (P := fun a y => H.evalOp env₁ (cx.rn a) = some y) hargl.symm
      (forall₂_imp_mem hys fun a ha y h' => by
        show H.evalOp env₁ (cx.rn a) = some y
        rw [← h']
        exact evalOp_agree fun x hx => henv₁ x (by
          rw [hl₁1]; exact fun hm => hfr a ha x hx (List.mem_append.mpr (Or.inl hm))))
  have hρ' : ∀ b, st₁.blocks.size ≤ b → ρ.inj.map b = none ∧ ρ.priv b = none := by
    intro b hb
    refine ⟨StRelW.map_none_ge hs₁ hb, ?_⟩
    show (if b ∈ S then st'.blocks[b]? else w.priv b) = none
    by_cases hbS : b ∈ S
    · exact absurd (hSb b hbS).1 (by omega)
    · rw [if_neg hbS]
      exact StRelW.priv_none_ge hs (by omega)
  obtain ⟨env₂, st₂, vsn, bs, hsz₂, hold₂, hw₂, hh₂, henv₂, hs₂, hmap, hargs, hbs, hnd, hexec₂⟩ :=
    exec_copies cx.rn (args.zip gp.args) h.cs cps newArgs ys vs
      (⟨h.ds'.zip gp.outRetTys, .base (.call g (h.os.map Operand.var ++ newArgs))⟩ :: (lds ++ rest))
      env₁ st₁ bo w ρ st rfl (by show st'.blocks.size ≤ st₁.blocks.size; omega) hρ' hcp hncs
      (fun p hp x hx hxc => hfr p.1 (List.of_mem_zip hp).1 x hx (List.mem_append.mpr (Or.inr hxc)))
      (hpos_of_planOk hplan hargl) hys₁ hrel hs₁ hexec₁
  -- the new call
  obtain ⟨hFS1, hFS2⟩ := freshFrom_spec (h.os.zip gp.outTys) st'.blocks.size hfresh
  rw [hl₁1, hl₁n] at hFS1
  rw [hl₁2, hl₁n] at hFS2
  have hos₂ : List.Forall₂ (fun o bb => env₂[o]? = some (H.Val.ptr bb 0)) h.os
      (outBlocks st'.blocks.size h.os.length) :=
    forall₂_imp_mem hFS1 fun o ho bb hb => by rw [henv₂ o (hosc o ho)]; exact hb
  obtain ⟨vsc, hvsc, hcallres⟩ := ConvTests.execBodyO_call.mp hexec₂
  rw [List.mapM_append, mapM_var_of_forall₂ hos₂, hmap] at hvsc
  simp only [Option.bind_some, Option.pure_def] at hvsc
  have hvsc' : vsc = (outBlocks st'.blocks.size h.os.length).map (fun bb => H.Val.ptr bb 0) ++ vsn :=
    (Option.some.inj hvsc).symm
  have hdl : s.dsts.length = gp.rets.length := by
    have := congrArg List.length hdt
    simpa [SigPlan.inRets] using this
  have hsame : ∀ b ∈ S, st₂.blocks[b]? = st'.blocks[b]? := fun b hb =>
    (hold₂ b (by have := (hSb b hb).1; omega)).trans (hold₁ b (hSb b hb).1)
  have hpre : (kOf sigMap c I g).pre ρ ⟨vsc, st₂, vs, st⟩ := by
    simp only [kOf, hg, byvalConv]
    refine ⟨StRelW.freeze_before hs hs₂ hSb (by omega) hsame, outBlocks st'.blocks.size h.os.length, vsn,
      bs, hvsc', ?_, ?_, ?_⟩
    · refine forall₂_imp_mem hFS2 fun bb hbb T hT => ?_
      have hbb' := mem_outBlocks.mp hbb
      obtain ⟨blk, hblk, hfb⟩ := hT
      refine ⟨by show st'.blocks.size ≤ bb; omega, StRelW.map_none_ge hs (by omega), ?_,
        blk, by rw [hold₂ bb (by omega)]; exact hblk, hfb⟩
      show (if bb ∈ S then st'.blocks[bb]? else w.priv bb) = none
      rw [if_neg (fun hbS => by have := (hSb bb hbS).1; omega)]
      exact StRelW.priv_none_ge hs (by omega)
    · have := List.map_snd_zip (l₁ := args) (l₂ := gp.args) (by omega)
      rw [this] at hargs
      exact hargs
    · refine List.nodup_append.mpr ⟨outBlocks_nodup _ _, hnd, fun x hx y hy hxy => ?_⟩
      have h1 := mem_outBlocks.mp hx
      have h2 := hbs y hy
      omega
  -- the call is answered by the input's
  rcases hcallres with ⟨rs', st₃, env₃, hc', hbind, hrest⟩ | ⟨x, hc', rfl⟩
  · obtain ⟨o, hCo, hres'⟩ := injW_call_conv_before hC hs hSb hpre hc'
    rcases hres' with ⟨x, rfl, hx⟩ | hconv
    · exact Or.inl ⟨x, hx, hCo⟩
    · cases o with
      | halt x => exact hconv.elim
      | ret rs st₄ =>
        obtain ⟨ρ₁, hle₁, hrv, hle₂, hpr, hs₄, hf1, hf2, hfin⟩ := hconv
        simp only [kOf, hg, byvalConv] at hrv
        obtain ⟨outBs₁, rest₁, hargs₁, hlen₁, hrets⟩ := hrv
        have hlen : (outBs₁.map (fun bb => H.Val.ptr bb 0)).length =
            ((outBlocks st'.blocks.size h.os.length).map (fun bb => H.Val.ptr bb 0)).length := by
          simp [hlen₁, outBlocks_length, hosl]
        obtain ⟨h1, -⟩ := List.append_inj (hargs₁.symm.trans hvsc') hlen
        have heq : outBs₁ = outBlocks st'.blocks.size h.os.length :=
          List.map_injective_iff.mpr (fun a b hab => by simpa using hab) h1
        subst heq
        obtain ⟨hlr, hfit⟩ := bindVals_fitsEach hbind
        obtain ⟨-, -, hbenv⟩ := Cfg.AdceH.bindVals_iff.mp hbind
        have hdd : ((h.ds'.zip gp.outRetTys).map (·.1)) = h.ds' := List.map_fst_zip (by omega)
        have hddt : ((h.ds'.zip gp.outRetTys).map (·.2)) = gp.outRetTys := List.map_snd_zip (by omega)
        obtain ⟨f1, f2⟩ := foldl_insert_spec (h.ds'.zip gp.outRetTys) rs' env₂ hlr (by rw [hdd]; exact hnds)
        rw [← hbenv] at f1 f2
        have hds₃ : List.Forall₂ (fun d' v' => env₃[d']? = some v') h.ds' rs' := by
          have := (List.forall₂_map_left_iff (f := fun p : Nat × Ty => p.1)
            (R := fun d' v' => env₃[d']? = some v')).mpr f2
          rwa [hdd] at this
        have hos₃ : List.Forall₂ (fun o bb => env₃[o]? = some (H.Val.ptr bb 0)) h.os
            (outBlocks st'.blocks.size h.os.length) :=
          forall₂_imp_mem hos₂ fun o ho bb hb => by
            rw [f1 o (by rw [hdd]; exact hosd o ho)]; exact hb
        have hdn' : ((s.dsts.zip gp.rets).map (·.1.1)) = s.dsts.map (·.1) := by
          have h0 := List.map_fst_zip (l₁ := s.dsts) (l₂ := gp.rets) (by omega)
          calc ((s.dsts.zip gp.rets).map (·.1.1))
              = ((s.dsts.zip gp.rets).map Prod.fst).map (fun d => d.1) := by rw [List.map_map]; rfl
            _ = s.dsts.map (·.1) := by rw [h0]
        have hdn : ((s.dsts.zip gp.rets).map (·.1.1)).Nodup := by rw [hdn']; exact hdsn
        have hrl : ((s.dsts.zip gp.rets).map (·.2)) = gp.rets := List.map_snd_zip (by omega)
        rw [← hrl] at hrets
        obtain ⟨env₄, hexec₄, henv₄, hdom₄, halias₄⟩ := exec_results cx ρ₁.inj st₃ (s.dsts.zip gp.rets)
          h.ds' h.os h.ls lds al us _ rs' rs rest env₃ bo hdn hres hrets hos₃ hds₃
          (nodup3 hnos hnds hnls hosd hosl' hdsl') hrest
        rw [hrl] at hrets
        rw [hdn'] at halias₄
        refine Or.inr (Or.inr ⟨rs, st₄, ρ₁.unfreeze w, env₄, st₃, lds, al, hCo, hle₂, hpr, hs₄,
          fun b hb => hfin b hb, ?_, hres, ?_, ?_, halias₄, hexec₄⟩)
        · intro x hx
          simp only [List.mem_append, not_or] at hx
          rw [henv₄ x hx.2, f1 x (by rw [hdd]; exact hx.1.2), henv₂ x hx.1.1.2, henv₁ x (by rw [hl₁1]; exact hx.1.1.1)]
        · rw [hdt]
          refine retsRel_fitsEach hrets ?_
          have : H.Val.fitsEach c.structs rs' gp.outRetTys = true := by rw [← hddt]; exact hfit
          exact this
        · have := retsRel_length hrets
          omega
  · obtain ⟨o, hCo, hres'⟩ := injW_call_conv_before hC hs hSb hpre hc'
    rcases hres' with ⟨x₁, rfl, hx⟩ | hconv
    · exact Or.inl ⟨x₁, hx, hCo⟩
    · cases o with
      | ret rs st₄ => exact hconv.elim
      | halt x₂ =>
        have : x = x₂ := hconv
        subst this
        exact Or.inr (Or.inl ⟨x, rfl, hCo⟩)

end Fe.Sonatina.Stage3.Place.ObjByval
