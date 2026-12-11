import Fe.Sonatina.Stage3.Steps.InlineOut
import Fe.Sonatina.Stage3.Steps.MemLegInv
import Fe.Sonatina.Cfg.AdceHSim

/-!
# The copy of the callee against the callee (`s4/inline`)

Inside the copied region the output runs the callee's blocks, renamed: a parameter is read as the call's argument, a value
of the callee as its copy (`sigma`), a block as its copy.  The callee itself runs alongside, in its own environment `eg`,
on the same state.  `CopyEnv eg e'` relates them one way: a value the callee binds is the output's value of its copy.  The
callee is in strict SSA form (`hPre g`), so every operand it reads is bound in `eg` (`DefinedH.PointInv`), and the output
reads the same value: the copied statements run as the callee's (`copyBody`), and so do the phis (`copyEnter`) and the
terminator (`copyTermStep`).  The copy binds fresh ids only (at least `nv`), so the output keeps its values below `nv`
(`Keep`).
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open OptFacts (IdRun InlineSite InlineShape)

/-! ## Facts of `hPre` -/

/-- A function `hPreWith` accepts declares each value once. -/
theorem hPre_decls_nodup {f : HFunc} {T : Steps.DomTree} (h : hPreWith f.skel T = true) : (f.decls.map (·.1)).Nodup := by
  unfold HFunc.decls
  rw [declTypes_keys]
  exact Steps.UniqueDefs.of_ssa (hPreWith_ssa h)

/-- Its parameters are distinct. -/
theorem hPre_params_nodup {f : HFunc} {T : Steps.DomTree} (h : hPreWith f.skel T = true) : (f.params.map (·.1)).Nodup := by
  have hn := hPre_decls_nodup h
  unfold HFunc.decls H.Parse.declTypes at hn
  rw [List.map_append] at hn
  exact (List.nodup_append.mp hn).1

/-! ## The relation -/

/-- The callee's values, read in the copy where the output has them: a value the callee binds is the output's value of what
    it stands for in the copy. -/
def CopyEnv (ps : List (Nat × Ty)) (args : List Operand) (vals : List IdRun) (eg e' : H.HEnv) : Prop :=
  ∀ y v, known ps vals (.var y) = true → eg[y]? = some v → H.evalOp e' (sigma ps args vals (.var y)) = some v

/-- The output's values below `nv` are those of `e'`. -/
def Keep (nv : Nat) (e' e₂' : H.HEnv) : Prop := ∀ y, y < nv → e₂'[y]? = e'[y]?

theorem Keep.refl (nv : Nat) (e' : H.HEnv) : Keep nv e' e' := fun _ _ => rfl

theorem Keep.trans {nv : Nat} {e₁ e₂ e₃ : H.HEnv} (h₁ : Keep nv e₁ e₂) (h₂ : Keep nv e₂ e₃) : Keep nv e₁ e₃ :=
  fun y hy => (h₂ y hy).trans (h₁ y hy)

section copy

variable {ps : List (Nat × Ty)} {args : List Operand} {vals : List IdRun} {nv : Nat}

/-- The renaming of a copied value. -/
abbrev nu (vals : List IdRun) (x : Nat) : Nat := (runMap vals x).getD x

theorem sigma_var (y : Nat) : sigma ps args vals (.var y) =
    match (ps.zip args).find? (·.1.1 == y) with
    | some (_, a) => a
    | none => .var ((runMap vals y).getD y) := rfl

theorem sigma_imm (n v : Nat) : sigma ps args vals (.imm n v) = .imm n v := rfl

/-- A value the copy defines, read in the copy: its copy. -/
theorem sigma_def {d : Nat} (hd : defOk ps vals d = true) :
    sigma ps args vals (.var d) = .var (nu vals d) := by
  rw [sigma_var]
  unfold defOk at hd
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hd
  have : (ps.zip args).find? (·.1.1 == d) = none := by
    rw [List.find?_eq_none]
    intro q hq hqd
    have hqd' : q.1.1 = d := by simpa using hqd
    have : ps.any (·.1 == d) = true := List.any_eq_true.mpr ⟨q.1, (List.of_mem_zip hq).1, by simp [hqd']⟩
    rw [hd.2] at this; cases this
  rw [this]

/-- A parameter has an argument, when there are as many of each. -/
theorem zip_left_mem {α β : Type} {l : List α} {r : List β} (hl : l.length = r.length) {a : α} (ha : a ∈ l) :
    ∃ b, (a, b) ∈ l.zip r := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  refine ⟨r[i]'(hl ▸ hi), ?_⟩
  have : (l.zip r)[i]'(by simp [hl] at hi ⊢; omega) = (l[i], r[i]'(hl ▸ hi)) := List.getElem_zip
  rw [← this]
  exact List.getElem_mem _

/-- What a known variable stands for in the copy: an argument, or its copy. -/
theorem sigma_cases (hl : ps.length = args.length) {y : Nat} (hk : known ps vals (.var y) = true) :
    (∃ a ∈ args, sigma ps args vals (.var y) = a) ∨
      (∃ z, runMap vals y = some z ∧ sigma ps args vals (.var y) = .var z) := by
  rw [sigma_var]
  cases hf : (ps.zip args).find? (·.1.1 == y) with
  | some q =>
    left
    exact ⟨q.2, (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2, rfl⟩
  | none =>
    right
    simp only [known, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hk
    rcases hk with ⟨p, hp, rfl⟩ | hk
    · obtain ⟨a, ha⟩ := zip_left_mem hl hp
      exact absurd hf (by rw [List.find?_eq_none]; push_neg; exact ⟨(p, a), ha, by simp⟩)
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hk
      exact ⟨z, hz, by simp only [hz, Option.getD_some]⟩

/-- The copy's renaming is injective on copied values. -/
theorem nu_inj (hfresh : runsFresh nv vals = true) {x y : Nat} (hx : (runMap vals x).isSome = true)
    (hy : (runMap vals y).isSome = true) (h : nu vals x = nu vals y) : x = y := by
  obtain ⟨zx, hzx⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨zy, hzy⟩ := Option.isSome_iff_exists.mp hy
  simp only [nu, hzx, hzy, Option.getD_some] at h
  subst h
  exact runMap_inj hfresh hzx hzy

theorem nu_lo (hfresh : runsFresh nv vals = true) {x : Nat} (hx : (runMap vals x).isSome = true) :
    nv ≤ nu vals x := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hx
  simp only [nu, hz, Option.getD_some]
  exact runMap_lo hfresh hz

theorem defOk_mapped {d : Nat} (h : defOk ps vals d = true) : (runMap vals d).isSome = true := by
  unfold defOk at h; simp only [Bool.and_eq_true] at h; exact h.1

/-- Binding values at copied definitions keeps `CopyEnv`. -/
theorem CopyEnv.bind (hl : ps.length = args.length) (hfresh : runsFresh nv vals = true)
    (hargs : ∀ a ∈ args, ∀ x ∈ a.ids, x < nv) {eg e' : H.HEnv} (hc : CopyEnv ps args vals eg e')
    {ds : List (Nat × Ty)} (hds : ∀ d ∈ ds, defOk ps vals d.1 = true) {vs : List H.Val} (hlv : ds.length = vs.length) :
    CopyEnv ps args vals (bindEnv eg ds vs) (bindEnv e' (ds.map fun d => (nu vals d.1, d.2)) vs) := by
  have hinj : ∀ x ∈ ds.map (·.1), ∀ y ∈ ds.map (·.1), nu vals x = nu vals y → x = y := by
    intro x hx y hy h
    obtain ⟨dx, hdx, rfl⟩ := List.mem_map.mp hx
    obtain ⟨dy, hdy, rfl⟩ := List.mem_map.mp hy
    exact nu_inj hfresh (defOk_mapped (hds dx hdx)) (defOk_mapped (hds dy hdy)) h
  intro y v hk hv
  by_cases hy : y ∈ ds.map (·.1)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hy
    rw [sigma_def (hds d hd)]
    exact (bindEnv_map hlv hinj hy).trans hv
  · rw [bindEnv_other hy] at hv
    have h₀ := hc y v hk hv
    rw [evalOp_bindEnv_other]
    · exact h₀
    · intro x hx hxd
      rw [List.map_map] at hxd
      obtain ⟨d, hd, hdx⟩ := List.mem_map.mp hxd
      simp only [Function.comp_apply] at hdx
      have hlo : nv ≤ x := hdx ▸ nu_lo hfresh (defOk_mapped (hds d hd))
      rcases sigma_cases hl hk with ⟨a, ha, he⟩ | ⟨z, hz, he⟩
      · rw [he] at hx
        have := hargs a ha x hx
        omega
      · rw [he] at hx
        simp only [Operand.ids, List.mem_singleton] at hx
        subst hx
        have : nu vals y = nu vals d.1 := by simp only [nu, hz, Option.getD_some]; exact hdx.symm
        exact hy (by rw [nu_inj hfresh (by simp [hz]) (defOk_mapped (hds d hd)) this]; exact List.mem_map_of_mem hd)

/-- Binding fresh ids keeps the values below `nv`. -/
theorem Keep.bind {e' : H.HEnv} {ds : List (Nat × Ty)} (hds : ∀ d ∈ ds, nv ≤ d.1) (vs : List H.Val) :
    Keep nv e' (bindEnv e' ds vs) := by
  intro y hy
  refine bindEnv_other fun h => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  have := hds d hd
  omega

theorem entry_aux {e' : H.HEnv} : ∀ (ps : List (Nat × Ty)) (args : List Operand) (vs : List H.Val) (E : H.HEnv),
    (ps.map (·.1)).Nodup → ps.length = args.length → args.mapM (H.evalOp e') = some vs →
    ∀ y v, y ∈ ps.map (·.1) → (bindEnv E ps vs)[y]? = some v →
      ∃ q, (ps.zip args).find? (·.1.1 == y) = some q ∧ H.evalOp e' q.2 = some v
  | [], _, _, _, _, _, _, _, _, hy, _ => nomatch hy
  | p :: ps, [], _, _, _, hl, _, _, _, _, _ => by simp at hl
  | p :: ps, a :: args, vs, E, hn, hl, ha, y, v, hy, hv => by
    rw [List.mapM_cons] at ha
    obtain ⟨w, hw, ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨ws, hws, ha⟩ := Option.bind_eq_some_iff.mp ha
    simp only [Option.pure_def, Option.some.injEq] at ha
    subst ha
    rw [List.map_cons, List.nodup_cons] at hn
    have hb : bindEnv E (p :: ps) (w :: ws) = bindEnv (E.insert p.1 w) ps ws := rfl
    rw [hb] at hv
    by_cases hpy : p.1 = y
    · subst hpy
      rw [bindEnv_other hn.1, insert_get, if_pos rfl] at hv
      cases hv
      exact ⟨(p, a), by simp, hw⟩
    · have hy' : y ∈ ps.map (·.1) := by
        rcases List.mem_cons.mp (List.map_cons .. ▸ hy) with h | h
        · exact absurd h.symm hpy
        · exact h
      obtain ⟨q, hq, hqv⟩ := entry_aux ps args ws _ hn.2 (by simpa using hl) hws y v hy' hv
      exact ⟨q, by simp [List.find?_cons, hpy, hq], hqv⟩

/-- At the copy's entry: the parameters bound to the arguments' values, which the output's environment has. -/
theorem CopyEnv.entry (hn : (ps.map (·.1)).Nodup) (hl : ps.length = args.length) {e' : H.HEnv} {vs : List H.Val}
    (ha : args.mapM (H.evalOp e') = some vs) : CopyEnv ps args vals (bindEnv {} ps vs) e' := by
  intro y v _ hv
  by_cases hy : y ∈ ps.map (·.1)
  · obtain ⟨q, hq, hqv⟩ := entry_aux ps args vs {} hn hl ha y v hy hv
    rw [sigma_var, hq]
    exact hqv
  · rw [bindEnv_other hy] at hv
    simp at hv

/-- What a known operand reads in the copy, where the callee binds it: the callee's value. -/
theorem copy_agree {eg e' : H.HEnv} (hc : CopyEnv ps args vals eg e') {o : Operand} (hk : known ps vals o = true)
    {v : H.Val} (hv : H.evalOp eg o = some v) : H.evalOp e' (sigma ps args vals o) = some v := by
  cases o with
  | var y => exact hc y v hk hv
  | imm n w => rw [sigma_imm]; exact hv

/-- A statement steps by its instruction only. -/
theorem hstep_inst {c : H.Ctx} {I : Ethereum.ExecutionEnv} {e : H.HEnv} {st : H.State} {s s' : HStmt}
    (hs : s'.inst = s.inst) {r : SRes H.Val H.State H.Outcome} (h : HStep c I e st s r) : HStep c I e st s' r := by
  cases h with
  | ok hi => exact .ok (hs ▸ hi)
  | exit hi => exact .exit (hs ▸ hi)
  | ub hi => exact .ub (hs ▸ hi)
  | alloca hi hn ha hf => exact .alloca (hs ▸ hi) hn ha hf
  | objAlloc hi hn ha hf => exact .objAlloc (hs ▸ hi) hn ha hf
  | malloc hi hv hsc hbud ha hf => exact .malloc (hs ▸ hi) hv hsc hbud ha hf
  | exhausted hi hv hsc hbud => exact .exhausted (hs ▸ hi) hv hsc hbud

/-- `bindVals` succeeds on keys with the same types, whatever the keys and the environment. -/
theorem bindVals_types {structs : List (String × List Ty)} {e e₁ : H.HEnv} {ds' ds : List (Nat × Ty)}
    {vs : List H.Val} (h : H.bindVals structs e ds' vs = some e₁) (hty : ds'.map (·.2) = ds.map (·.2)) (e₂ : H.HEnv) :
    H.bindVals structs e₂ ds vs = some (bindEnv e₂ ds vs) := by
  unfold H.bindVals at h ⊢
  split at h
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    have hlen : ds.length = ds'.length := by
      have := congrArg List.length hty; simpa using this.symm
    rw [if_pos]
    · rfl
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨hlen.trans hc.1, fun p hp => ?_⟩
    obtain ⟨i, hi, hpi⟩ := List.getElem_of_mem hp
    have hi' : i < (ds'.zip vs).length := by simp [List.length_zip] at hi ⊢; omega
    have hq := hc.2 _ (List.getElem_mem hi')
    rw [← hpi]
    simp only [List.getElem_zip] at hq ⊢
    have hty' := congrArg (·[i]?) hty
    simp only [List.getElem?_map] at hty'
    have hi₁ : i < ds.length := by simp [List.length_zip] at hi; omega
    have hi₂ : i < ds'.length := by omega
    rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] at hty'
    simp only [Option.map_some, Option.some.injEq] at hty'
    rw [← hty']
    exact hq
  · cases h

theorem call_of_inst {g : Operand → Operand} {s s' : HStmt} (hs : s'.inst = s.inst.mapOps g) {n : String}
    {as : List Operand} (h : hSyn.call? s' = some (n, as)) :
    ∃ as₀, s.inst = .base (.call n as₀) ∧ as = as₀.map g := by
  have h' : hSyn.call? (HStmt.mapOps g s) = some (n, as) := by
    simp only [hSyn, HStmt.mapOps] at h ⊢; rw [← hs]; exact h
  exact call_mapOps h'

/-! ## The copied blocks -/

variable {cx : H.Ctx} {I : Ethereum.ExecutionEnv}

/-- How a copied run of statements ends against the callee's: the callee's excuse, the same halt, or both go on with the
    relation kept, the output's values below `nv` kept, and the callee's invariant at the end. -/
def CopyRes (ps : List (Nat × Ty)) (args : List Operand) (vals : List IdRun) (nv : Nat) (g : HFunc)
    (Tg : Steps.DomTree) (B n : Nat) (e' : H.HEnv) (o' o : (HLang cx I).BO) : Prop :=
  (∃ x, o = .halt x ∧ (HLang cx I).Excuse x) ∨ (∃ x, o' = .halt x ∧ o = .halt x) ∨
    ∃ e₂' eg₂ st₂, o' = .cont e₂' st₂ ∧ o = .cont eg₂ st₂ ∧ CopyEnv ps args vals eg₂ e₂' ∧ Keep nv e' e₂' ∧
      PointInvW g Tg cx.structs B n eg₂

/-- The copied statements of a block of the callee run as the callee's, from the point before statement `k`. -/
theorem copyBody {C' C : CallRel (HLang cx I)} (hC : CallLe (Rel.eq (HLang cx I)) C' C) {g : HFunc} {Tg : Steps.DomTree}
    (hpg : hPreWith g.skel Tg = true) (hl : g.params.length = args.length) (hfresh : runsFresh nv vals = true)
    (hargs : ∀ a ∈ args, ∀ x ∈ a.ids, x < nv) {B : Nat} {blk : HBlock} (hb : g.block? B = some blk)
    (hr : (Tg.reach.find? B).isSome = true)
    (hok : ∀ s ∈ blk.body, (∀ d ∈ s.dsts, defOk g.params vals d.1 = true) ∧
      ∀ o ∈ s.inst.ops, known g.params vals o = true) :
    ∀ (l : List HStmt) (k : Nat), blk.body.drop k = l → ∀ {eg e' : (HLang cx I).Env} {st : (HLang cx I).St}
      {o' : (HLang cx I).BO}, PointInvW g Tg cx.structs B k eg → CopyEnv g.params args vals eg e' →
      ExecBodyO (HLang cx I) C' e' (l.map (copyStmt (sigma g.params args vals) (nu vals))) st o' →
      ∃ o, ExecBodyO (HLang cx I) C eg l st o ∧ CopyRes g.params args vals nv g Tg B (k + l.length) e' o' o
  | [], k, _, eg, e', st, o', hpi, hc, h => by
    generalize hl' : ([] : List HStmt).map (copyStmt (sigma g.params args vals) (nu vals)) = l' at h
    cases h with
    | nil => exact ⟨_, .nil, .inr (.inr ⟨_, _, _, rfl, rfl, hc, Keep.refl _ _, by simpa using hpi⟩)⟩
    | _ => simp at hl'
  | s :: rest, k, hd, eg, e', st, o', hpi, hc, h => by
    have hs : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest := by rw [← List.drop_drop, hd]; rfl
    have hsm : s ∈ blk.body := List.mem_of_getElem? hs
    obtain ⟨hdsts, hops⟩ := hok s hsm
    have huse := stmt_usesW hpg hb hr hs hpi
    have hag : ∀ o ∈ s.inst.ops, H.evalOp e' (sigma g.params args vals o) = H.evalOp eg o := by
      intro o ho
      obtain ⟨v, hv, -⟩ := huse o (by rw [← MemLeg.HInst.ops_eq_args]; exact ho)
      rw [hv]; exact copy_agree hc (hops o ho) hv
    have hinst : (copyStmt (sigma g.params args vals) (nu vals) s).inst =
        (HStmt.mapOps (sigma g.params args vals) s).inst := rfl
    have hdk : ∀ d ∈ (copyStmt (sigma g.params args vals) (nu vals) s).dsts, nv ≤ d.1 := by
      intro d hd
      obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
      exact nu_lo hfresh (defOk_mapped (hdsts d₀ hd₀))
    have hty : (copyStmt (sigma g.params args vals) (nu vals) s).dsts.map (·.2) = s.dsts.map (·.2) := by
      simp [copyStmt, List.map_map, Function.comp_def]
    generalize hl' : (s :: rest).map (copyStmt (sigma g.params args vals) (nu vals)) = l' at h
    cases h with
    | nil => simp at hl'
    | step hst hbv hr' =>
      simp only [List.map_cons, List.cons.injEq] at hl'
      obtain ⟨rfl, rfl⟩ := hl'
      have hst' := hstep_mapOps hag (hstep_inst hinst.symm hst)
      have hlen := bindVals_length hbv
      obtain ⟨rfl, -⟩ := bindVals_any hbv e'
      have hbg := bindVals_types hbv hty eg
      have hpi' := point_succW hpg hb hs hpi hbg
      have hc' := CopyEnv.bind hl hfresh hargs hc hdsts (by simpa [hSyn, copyStmt] using hlen)
      obtain ⟨o, ho, hres⟩ := copyBody hC hpg hl hfresh hargs hb hr hok rest (k + 1) hd' hpi' hc' hr'
      refine ⟨o, .step hst' hbg ho, ?_⟩
      rcases hres with h | h | ⟨e₂', eg₂, st₂, h₁, h₂, h₃, h₄, h₅⟩
      · exact .inl h
      · exact .inr (.inl h)
      · refine .inr (.inr ⟨e₂', eg₂, st₂, h₁, h₂, h₃, (Keep.bind hdk _).trans h₄, ?_⟩)
        simpa [Nat.add_assoc, Nat.add_comm 1] using h₅
    | halt hst =>
      simp only [List.map_cons, List.cons.injEq] at hl'
      obtain ⟨rfl, rfl⟩ := hl'
      exact ⟨_, .halt (hstep_mapOps hag (hstep_inst hinst.symm hst)), .inr (.inl ⟨_, rfl, rfl⟩)⟩
    | call hcall ha hcc hbv hr' =>
      simp only [List.map_cons, List.cons.injEq] at hl'
      obtain ⟨rfl, rfl⟩ := hl'
      obtain ⟨as₀, hi, rfl⟩ := call_of_inst hinst hcall
      have hops' : ∀ o ∈ as₀, H.evalOp e' (sigma g.params args vals o) = H.evalOp eg o :=
        fun o ho => hag o (by simp [hi, HInst.ops, Inst.args, ho])
      have ha' : as₀.mapM (H.evalOp eg) = some _ := (mapM_agree _ _ _ as₀ hops').symm.trans ha
      obtain ⟨oc, hoc, hr''⟩ := hC () _ _ _ _ _ _ (Rel.forall₂_eq _) rfl hcc
      have hcall' : hSyn.call? s = some (_, as₀) := hSyn_call.mpr hi
      rcases Rel.eqWith_ref.1 hr'' with ⟨x, rfl, hx⟩ | rfl
      · exact ⟨_, .callHalt hcall' ha' hoc, .inl ⟨x, rfl, hx⟩⟩
      · have hlen := bindVals_length hbv
        obtain ⟨rfl, -⟩ := bindVals_any hbv e'
        have hbg := bindVals_types hbv hty eg
        have hpi' := point_succW hpg hb hs hpi hbg
        have hc' := CopyEnv.bind hl hfresh hargs hc hdsts (by simpa [hSyn, copyStmt] using hlen)
        obtain ⟨o, ho, hres⟩ := copyBody hC hpg hl hfresh hargs hb hr hok rest (k + 1) hd' hpi' hc' hr'
        refine ⟨o, .call hcall' ha' hoc hbg ho, ?_⟩
        rcases hres with h | h | ⟨e₂', eg₂, st₂, h₁, h₂, h₃, h₄, h₅⟩
        · exact .inl h
        · exact .inr (.inl h)
        · refine .inr (.inr ⟨e₂', eg₂, st₂, h₁, h₂, h₃, (Keep.bind hdk _).trans h₄, ?_⟩)
          simpa [Nat.add_assoc, Nat.add_comm 1] using h₅
    | callHalt hcall ha hcc =>
      simp only [List.map_cons, List.cons.injEq] at hl'
      obtain ⟨rfl, rfl⟩ := hl'
      obtain ⟨as₀, hi, rfl⟩ := call_of_inst hinst hcall
      have hops' : ∀ o ∈ as₀, H.evalOp e' (sigma g.params args vals o) = H.evalOp eg o :=
        fun o ho => hag o (by simp [hi, HInst.ops, Inst.args, ho])
      have ha' : as₀.mapM (H.evalOp eg) = some _ := (mapM_agree _ _ _ as₀ hops').symm.trans ha
      obtain ⟨oc, hoc, hr''⟩ := hC () _ _ _ _ _ _ (Rel.forall₂_eq _) rfl hcc
      have hcall' : hSyn.call? s = some (_, as₀) := hSyn_call.mpr hi
      rcases Rel.eqWith_ref.1 hr'' with ⟨x, rfl, hx⟩ | rfl
      · exact ⟨_, .callHalt hcall' ha' hoc, .inl ⟨x, rfl, hx⟩⟩
      · exact ⟨_, .callHalt hcall' ha' hoc, .inr (.inl ⟨_, rfl, rfl⟩)⟩

theorem bindVals_nil (structs : List (String × List Ty)) (e : H.HEnv) : H.bindVals structs e [] [] = some e := by
  simp [H.bindVals]

/-- The copy of a phi takes, from the copy of `q₀`, the copy of what the phi takes from `q₀`. -/
theorem inc_copyPhi {nb : Nat} {blks : List IdRun} (hbf : runsFresh nb blks = true) {σ : Operand → Operand}
    {ν : Nat → Nat} {φ : Phi} (hφ : ∀ q ∈ φ.incoming, (runMap blks q.2).isSome = true) {q₀ : Nat}
    (hq₀ : (runMap blks q₀).isSome = true) :
    Steps.inc (copyPhi σ ν (nu blks) φ) (nu blks q₀) = (Steps.inc φ q₀).map σ := by
  unfold Steps.inc copyPhi
  simp only [List.find?_map, Option.map_map]
  have hf : List.find? ((fun x : Operand × Nat => x.2 == nu blks q₀) ∘ fun q => (σ q.1, nu blks q.2)) φ.incoming =
      List.find? (fun x => x.2 == q₀) φ.incoming := by
    apply List.find?_congr
    intro q hq
    simp only [Function.comp_apply]
    by_cases h : q.2 = q₀
    · simp [h]
    · have : nu blks q.2 ≠ nu blks q₀ := fun he => h (nu_inj hbf (hφ q hq) hq₀ he)
      simp [h, this]
  rw [hf]
  rfl

/-- Entering a copied block, from the copy of the callee's previous block (or from the call's block into the copy of the
    entry), as the callee enters the block. -/
theorem copyEnter {g : HFunc} {Tg : Steps.DomTree} (hpg : hPreWith g.skel Tg = true) (hl : g.params.length = args.length)
    (hfresh : runsFresh nv vals = true) (hargs : ∀ a ∈ args, ∀ x ∈ a.ids, x < nv) {nb : Nat} {blks : List IdRun}
    (hbf : runsFresh nb blks = true) {B : Nat} {blk : HBlock} (hb : g.block? B = some blk)
    (hok : ∀ φ ∈ blk.phis, defOk g.params vals φ.dst = true ∧
      ∀ q ∈ φ.incoming, known g.params vals q.1 = true ∧ (runMap blks q.2).isSome = true)
    {q prev' : Option Nat} {eg e' e₁' : H.HEnv} (hinv : BlockInvW g Tg cx.structs eg q B)
    (hq : (q = none ∧ blk.phis = []) ∨ ∃ q₀, q = some q₀ ∧ (runMap blks q₀).isSome = true ∧ prev' = some (nu blks q₀))
    (hc : CopyEnv g.params args vals eg e') {c id : Nat}
    (h : (HLang cx I).enter e' prev'
      (copyBlock (sigma g.params args vals) (nu vals) (nu blks) c id blk) = some e₁') :
    ∃ eg₁, (HLang cx I).enter eg q blk = some eg₁ ∧ CopyEnv g.params args vals eg₁ e₁' ∧ Keep nv e' e₁' ∧
      PointInvW g Tg cx.structs B 0 eg₁ := by
  rcases hq with ⟨rfl, hph⟩ | ⟨q₀, rfl, hq₀, rfl⟩
  · have he' : (HLang cx I).enter e' prev' (copyBlock (sigma g.params args vals) (nu vals) (nu blks) c id blk) =
        some e' := by
      simp [Lang.enter, hSyn, copyBlock, hph, bindVals_nil]
    rw [he'] at h
    cases h
    have heg : (HLang cx I).enter eg none blk = some eg := by simp [Lang.enter, hSyn, hph, bindVals_nil]
    exact ⟨eg, heg, hc, Keep.refl _ _, point_zeroW hpg hinv hb heg⟩
  · unfold Lang.enter at h
    simp only [hSyn, copyBlock] at h
    obtain ⟨vs, hvs, hbind⟩ := Option.bind_eq_some_iff.mp h
    have hvs' : blk.phis.mapM (fun φ => some q₀ >>= Steps.inc φ >>= H.evalOp eg) = some vs := by
      refine mapM_map_imp _ _ _ blk.phis (fun φ hφ v hv => ?_) hvs
      obtain ⟨o, ho, w, hw, -⟩ := phi_operandW hpg hinv hb φ hφ
      simp only [Option.bind_eq_bind, Option.bind_some] at hv ⊢
      rw [inc_copyPhi hbf (fun q hq => ((hok φ hφ).2 q hq).2) hq₀, ho] at hv
      simp only [Option.map_some, Option.bind_some] at hv
      have hk : known g.params vals o = true := ((hok φ hφ).2 _ (Steps.inc_mem ho)).1
      rw [copy_agree hc hk hw] at hv
      rw [ho]
      simpa using hv.symm ▸ hw
    have hds : (blk.phis.map (copyPhi (sigma g.params args vals) (nu vals) (nu blks))).map (fun φ => (φ.dst, φ.ty)) =
        (blk.phis.map fun φ => (φ.dst, φ.ty)).map fun d => (nu vals d.1, d.2) := by
      simp [List.map_map, Function.comp_def, copyPhi]
    rw [hds] at hbind
    have hlen := bindVals_length hbind
    obtain ⟨rfl, -⟩ := bindVals_any hbind e'
    have hbg := bindVals_types (ds := blk.phis.map fun φ => (φ.dst, φ.ty)) hbind
      (by simp [List.map_map, Function.comp_def]) eg
    have heg : (HLang cx I).enter eg (some q₀) blk = some (bindEnv eg (blk.phis.map fun φ => (φ.dst, φ.ty)) vs) := by
      unfold Lang.enter
      simp only [hSyn]
      rw [hvs']
      exact hbg
    have hdo : ∀ d ∈ blk.phis.map (fun φ => (φ.dst, φ.ty)), defOk g.params vals d.1 = true := by
      intro d hd
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      exact (hok φ hφ).1
    refine ⟨_, heg, CopyEnv.bind hl hfresh hargs hc hdo (by simpa using hlen), Keep.bind (fun d hd => ?_) _,
      point_zeroW hpg hinv hb heg⟩
    obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
    exact nu_lo hfresh (defOk_mapped (hdo d₀ hd₀))

theorem mapM_isSome_of {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) → (l.mapM f).isSome = true
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (mapM_isSome_of (l := l) fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    rw [List.mapM_cons, hb, hbs]
    rfl

/-- A terminator's result with its target renamed. -/
def relabelR (β : Nat → Nat) : TRes H.Val H.State H.Outcome → TRes H.Val H.State H.Outcome
  | .goto d st => .goto (β d) st
  | r => r

theorem hTRes_relabel {st : H.State} {x : H.TRes} {β : Nat → Nat} {r' : TRes H.Val H.State H.Outcome}
    (h : hTRes st (x.relabel β) = some r') : ∃ r, hTRes st x = some r ∧ r' = relabelR β r := by
  cases x <;> simp [H.TRes.relabel, hTRes] at h ⊢ <;> subst h <;> rfl

/-- The copied terminator against the callee's: a `return` becomes a jump to `c` (the callee returns the copies' values),
    any other goes where the callee's goes, renamed, or ends as it does. -/
theorem copyTermStep {g : HFunc} {Tg : Steps.DomTree} (hpg : hPreWith g.skel Tg = true) {B : Nat} {blk : HBlock}
    (hb : g.block? B = some blk) (hr : (Tg.reach.find? B).isSome = true) {eg e' : H.HEnv}
    (hpi : PointInvW g Tg cx.structs B blk.body.length eg)
    (hok : ∀ o ∈ blk.term.ops, known g.params vals o = true) (hc : CopyEnv g.params args vals eg e')
    {blks : List IdRun} {c : Nat} {st : H.State} {r' : TRes H.Val H.State H.Outcome}
    (h : hTRes st (H.stepTerm I e' st (copyTerm (sigma g.params args vals) (nu blks) c blk.term)) = some r') :
    (∃ os vs, blk.term = .base (.ret os) ∧ r' = .goto c st ∧ hTRes st (H.stepTerm I eg st blk.term) = some (.ret vs st) ∧
      os.mapM (fun o => H.evalOp e' (sigma g.params args vals o)) = some vs) ∨
    (∃ r, (∀ os, blk.term ≠ .base (.ret os)) ∧ hTRes st (H.stepTerm I eg st blk.term) = some r ∧
      r' = relabelR (nu blks) r) := by
  have huse := term_usesW hpg hb hr hpi
  have hag : ∀ o ∈ blk.term.ops, H.evalOp e' (sigma g.params args vals o) = H.evalOp eg o := by
    intro o ho
    obtain ⟨v, hv, -⟩ := huse o (by rw [← MemLeg.HTerm.ops_eq_args]; exact ho)
    rw [hv]; exact copy_agree hc (hok o ho) hv
  by_cases hret : ∃ os, blk.term = .base (.ret os)
  · obtain ⟨os, hos⟩ := hret
    left
    rw [hos] at h hag
    simp only [copyTerm, H.stepTerm, hTRes, Option.some.injEq] at h
    have hm : os.mapM (fun o => H.evalOp e' (sigma g.params args vals o)) = os.mapM (H.evalOp eg) := by
      have := mapM_agree (fun o => H.evalOp e' (sigma g.params args vals o)) (H.evalOp eg) id os
        (fun o ho => hag o (by simpa [HTerm.ops, Term.args] using ho))
      simpa using this
    have hsome : (os.mapM (H.evalOp eg)).isSome = true := by
      refine mapM_isSome_of fun o ho => ?_
      obtain ⟨v, hv, -⟩ := huse o (by rw [← MemLeg.HTerm.ops_eq_args, hos]; simpa [HTerm.ops, Term.args] using ho)
      exact ⟨v, hv⟩
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp hsome
    refine ⟨os, vs, hos, h.symm, ?_, hm.trans hvs⟩
    rw [hos]; simp [H.stepTerm, hvs, hTRes]
  · right
    push_neg at hret
    have hct : copyTerm (sigma g.params args vals) (nu blks) c blk.term =
        (blk.term.mapOps (sigma g.params args vals)).relabel (nu blks) := by
      unfold copyTerm
      split
      · next os heq => exact absurd heq (hret os)
      · rfl
    rw [hct, H.stepTerm_relabel, stepTerm_mapOps I st _ _ hag] at h
    obtain ⟨r, hr', rfl⟩ := hTRes_relabel h
    exact ⟨r, hret, hr', rfl⟩

end copy

end Fe.Sonatina.Stage3.Place.Inline
