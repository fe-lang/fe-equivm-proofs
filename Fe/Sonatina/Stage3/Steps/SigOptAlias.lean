import Fe.Sonatina.Stage3.Steps.SigOptBase

/-!
# Forwarded result lanes: the aliases (`s3/sigopt`)

`forwarded_ret_elim` drops a result lane that every `ret` of the callee fills with one parameter, and has the callers use their own
argument where they used the result.  The input binds the result `d` of such a lane to the callee's value, which is the value of the
argument `a` at the call (the callee's convention, `planConv.rv`); the output reads `a` where the input reads `d`.  `AP` says that
at a point `d`'s definition dominates, `d` and the replacement hold one value: `KbAlias.AliasPoint`'s invariant for a replacement that
is an operand, kept through a statement (`ap_succ`), a block entry (`ap_zero`) and a block end (`ap_edge`) by the same argument, the
replacement's value being the argument's: `DomFacts.no_clobber_*` say it is not redefined while `d` is in scope.
-/

namespace Fe.Sonatina.Stage3.Place.SigOpt

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)
open Fe.Sonatina.Stage3.Place.MemLeg

/-- The replacements of the forwarded lanes. -/
abbrev fsub (P : Plans) (f : HFunc) : List (Nat × Operand) := fwdSub P (constSub P f) f

/-- At the point before statement `k` of block `b`: each replaced value in scope holds the value of its replacement. -/
def AP (f : HFunc) (σ : List (Nat × Operand)) (b k : Nat) (e : HEnv) : Prop :=
  ∀ x o, σ.lookup x = some o → DomAt f.skel f.dom b k x → ∃ v, e[x]? = some v ∧ H.evalOp e o = some v

/-- On entering a block from `prev` (before its phis): the same for the values defined in an ancestor-or-self of `prev`. -/
def APB (f : HFunc) (σ : List (Nat × Operand)) (e : HEnv) (prev : Option Nat) : Prop :=
  ∀ p, prev = some p → ∀ x o, σ.lookup x = some o → ∀ d, f.dom.Anc d p → DefinedIn f.skel d x →
    ∃ v, e[x]? = some v ∧ H.evalOp e o = some v

section als

variable {P : Plans} {f : HFunc}

/-- An entry of the forwarded replacements: the statement `ka` of block `ba` is a call whose callee forwards lane `j` from its
    argument `i`; `x` is the result `j`, `a` the argument, `o` the replacement; `o` is in scope at the call. -/
def FEntry (P : Plans) (f : HFunc) (x : Nat) (o : Operand) : Prop :=
  ∃ (ba ka : Nat) (blk : HBlock) (s : HStmt) (g : String) (as : List Operand) (p : Plan) (j i : Nat) (a : Operand)
    (d : Nat × Ty), f.block? ba = some blk ∧ blk.body[ka]? = some s ∧ callOf s = some (g, as) ∧ P.lookup g = some p ∧
    s.dsts[j]? = some d ∧ d.1 = x ∧ p.lanes[j]? = some (.fwd i) ∧ as[i]? = some a ∧ o = resolve (constSub P f) a ∧
    (∀ y, o = .var y → DomAt f.skel f.dom ba ka y)

theorem useOk_dom {f : HFunc} (hP : hPre f = true) {b k : Nat} {o : Operand}
    (h : useOk (Steps.defsOf f.skel) f.dom b k o = true) : ∀ x, o = .var x → DomAt f.skel f.dom b k x := by
  intro x hx
  subst hx
  exact Steps.useOk_sound (hPre_ids hP) h

theorem fentry_of_lookup (F : Facts P f) {x : Nat} {o : Operand} (h : (fsub P f).lookup x = some o) : FEntry P f x o := by
  have hm := lookup_mem_key h
  unfold fwdSub at hm
  obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨s, hs, hm⟩ := List.mem_flatMap.mp hm
  cases hc : callOf s with
  | none => simp [hc] at hm
  | some gas =>
    obtain ⟨g, as⟩ := gas
    simp only [hc] at hm
    cases hp : P.lookup g with
    | none => simp [hp] at hm
    | some p =>
      simp only [hp] at hm
      obtain ⟨⟨d, l⟩, hdl, hmap⟩ := List.mem_filterMap.mp hm
      cases l with
      | keep => simp at hmap
      | drop => simp at hmap
      | fwd i =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hmap
        obtain ⟨a, ha, hdx, hao⟩ := hmap
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hdl
        rw [List.getElem?_zip_eq_some] at hj
        have hbf : f.block? b.id = some b := hblock?_of_mem F.hP hb
        obtain ⟨ka, hka⟩ := List.mem_iff_getElem?.mp hs
        refine ⟨b.id, ka, b, s, g, as, p, j, i, a, d, hbf, hka, hc, hp, hj.1, hdx, hj.2, ha, hao.symm, ?_⟩
        have hfo := List.all_eq_true.mp (List.all_eq_true.mp F.fwdOk b hb) (s, ka) (List.mem_zipIdx_iff_getElem?.mpr hka)
        simp only [hc, hp] at hfo
        have hl : (PLane.fwd i) ∈ p.lanes := List.mem_of_getElem? hj.2
        have := List.all_eq_true.mp hfo _ hl
        simp only [ha] at this
        rw [← hao.symm] at this
        exact useOk_dom F.hP this

theorem stmtAt_definedIn' {F : Func} {b k v : Nat} (h : StmtAt F b k v) : DefinedIn F b v := by
  obtain ⟨blk, s, hb, hs, hv⟩ := h
  exact ⟨blk, hb, Or.inr ⟨s, List.mem_of_getElem? hs, hv⟩⟩


theorem foldl_ins_other {k : Nat} :
    ∀ (zs : List ((Nat × Ty) × H.Val)) (e : HEnv), (∀ z ∈ zs, z.1.1 ≠ k) → (zs.foldl ins e)[k]? = e[k]?
  | [], _, _ => rfl
  | z :: zs, e, h => by
    rw [List.foldl_cons, foldl_ins_other zs _ (fun z' hz' => h z' (List.mem_cons_of_mem _ hz'))]
    simp only [ins, insert_get]
    simp [h z (List.mem_cons_self ..)]

theorem foldl_nth : ∀ (ds : List (Nat × Ty)) (vs : List H.Val) (e : HEnv) (j : Nat) (d : Nat × Ty) (v : H.Val),
    (ds.map (·.1)).Nodup → ds[j]? = some d → vs[j]? = some v → ((ds.zip vs).foldl ins e)[d.1]? = some v
  | [], _, _, j, _, _, _, h, _ => by simp at h
  | d₀ :: ds, [], _, j, _, _, _, _, h => by simp at h
  | d₀ :: ds, v₀ :: vs, e, 0, d, v, hnd, hd, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd hv
    subst hd; subst hv
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [foldl_ins_other _ _ (fun z hz hzk => (List.nodup_cons.mp hnd).1
      (List.mem_map.mpr ⟨z.1, (List.of_mem_zip hz).1, hzk⟩))]
    simp [ins, insert_get]
  | d₀ :: ds, v₀ :: vs, e, j + 1, d, v, hnd, hd, hv => by
    simp only [List.getElem?_cons_succ] at hd hv
    simp only [List.zip_cons_cons, List.foldl_cons]
    exact foldl_nth ds vs _ j d v (List.nodup_cons.mp hnd).2 hd hv

theorem bind_nth {structs : List (String × List Ty)} {e e₁ : HEnv} {ds : List (Nat × Ty)} {vs : List H.Val}
    (h : H.bindVals structs e ds vs = some e₁) (hnd : (ds.map (·.1)).Nodup) {j : Nat} {d : Nat × Ty} {v : H.Val}
    (hd : ds[j]? = some d) (hv : vs[j]? = some v) : e₁[d.1]? = some v := by
  obtain ⟨-, -, rfl⟩ := AdceH.bindVals_iff.mp h
  exact foldl_nth ds vs e j d v hnd hd hv

theorem stmt_dsts_nodup_skel {F : Func} (hU : Steps.UniqueDefs F) {blk : Block} (hb : blk ∈ F.blocks)
    {j : Nat} {s : Stmt} (hs : blk.body[j]? = some s) : (s.dsts.map (·.1)).Nodup := by
  unfold Steps.UniqueDefs Steps.defList at hU
  rw [List.map_append, List.nodup_append] at hU
  have h2 := hU.2.1
  rw [List.map_flatMap, List.nodup_flatMap] at h2
  have h3 := h2.1 blk hb
  rw [List.map_append, List.nodup_append] at h3
  have h4 := h3.2.1
  rw [List.map_flatMap, List.nodup_flatMap] at h4
  have h5 := h4.1 (s, j) (List.mem_zipIdx_iff_getElem?.mpr hs)
  simpa [List.map_map, Function.comp_def] using h5

theorem stmt_dsts_nodup {f : HFunc} (hP : hPre f = true) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) {j : Nat} {s : HStmt} (hs : blk.body[j]? = some s) :
    (s.dsts.map (·.1)).Nodup := by
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hs' : blk.skel.body[j]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  exact stmt_dsts_nodup_skel (uniqueDefs_of hP) hmem hs'

/-- Entering a block: the point before its first statement. -/
theorem ap_zero (F : Facts P f) {structs : List (String × List Ty)} {env env₁ : HEnv} {prev : Option Nat} {b : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) (hi : BlockInv f structs env prev b) (ha : APB f (fsub P f) env prev)
    (he : H.enter structs env prev blk = some env₁) : AP f (fsub P f) b 0 env₁ := by
  intro x o hl hdom
  obtain ⟨ba, ka, bk, s, g, as, p, j, i, a, d, hbl, hs, hcall, hp, hdj, hdx, hlane, hai, hoa, hdo⟩ :=
    fentry_of_lookup F hl
  have hU := uniqueDefs_of F.hP
  have hSv : StmtAt f.skel ba ka x :=
    stmtAt_of_hblock hbl hs (by rw [← hdx]; exact List.mem_map_of_mem (List.mem_of_getElem? hdj))
  rcases (domAt_stmt hU hSv).mp hdom with ⟨-, hk⟩ | ⟨hne, hanc⟩
  · exact absurd hk (Nat.not_lt_zero _)
  obtain ⟨e₀, hroot, hre⟩ := root_anc F.hP hb hi.reach
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hvn : x ∉ blk.phis.map (·.dst) := fun hv => by
    obtain ⟨φ, hφ, hφv⟩ := List.mem_map.mp hv
    exact hSv.not_phi hU hmem (φ := φ) (by simpa [H.HBlock.skel] using hφ) hφv
  obtain ⟨val, hv, hx⟩ : ∃ val, env[x]? = some val ∧ H.evalOp env o = some val := by
    obtain ⟨-, -, hprev⟩ := hi
    cases prev with
    | none =>
      simp only at hprev
      rcases hanc.inv with h | ⟨i', hi', _⟩
      · exact absurd h hne
      · rw [hprev] at hi'; cases hi'
    | some p' =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      rcases Steps.DomTree.anc_of_edge (hPre_valid F.hP) hpr hedge hanc with h | hanc'
      · exact absurd h hne
      · exact ha p' rfl x o hl ba hanc' (stmtAt_definedIn' hSv)
  refine ⟨val, by rw [enter_get he x hvn]; exact hv, ?_⟩
  cases o with
  | imm b' n => simpa [H.evalOp] using hx
  | var y =>
    have hyn : y ∉ blk.phis.map (·.dst) := fun hy =>
      no_clobber_phi hU hroot hre hbs (by simpa [H.HBlock.skel] using hy) hSv hdom (hdo y rfl)
    simp only [H.evalOp] at hx ⊢
    rw [enter_get he y hyn]
    exact hx

/-- A statement of the block: from the point before it to the point after it.  `hnew`: what the statement binds to the results of a
    forwarded lane is the value of the replacement. -/
theorem ap_succ (F : Facts P f) {structs : List (String × List Ty)} {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e e₁ : HEnv}
    {vals : List H.Val} (hα : AP f (fsub P f) b k e) (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hnew : ∀ x o, (fsub P f).lookup x = some o → ∀ (j : Nat) (d : Nat × Ty), s.dsts[j]? = some d → d.1 = x →
      ∃ v, H.evalOp e o = some v ∧ vals[j]? = some v) : AP f (fsub P f) b (k + 1) e₁ := by
  intro x o hl hdom
  obtain ⟨ba, ka, bk, sv, g, as, p, j, i, a, d, hbl, hsv, hcall, hp, hdj, hdx, hlane, hai, hoa, hdo⟩ :=
    fentry_of_lookup F hl
  have hU := uniqueDefs_of F.hP
  obtain ⟨e₀, hroot, hre⟩ := root_anc F.hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  have hSv : StmtAt f.skel ba ka x :=
    stmtAt_of_hblock hbl hsv (by rw [← hdx]; exact List.mem_map_of_mem (List.mem_of_getElem? hdj))
  by_cases hvm : x ∈ s.dsts.map (·.1)
  · have hSs : StmtAt f.skel b k x := stmtAt_of_hblock hb hs hvm
    obtain ⟨rfl, rfl⟩ := hSv.unique hU hSs
    have hbk : bk = blk := by rw [hb] at hbl; exact (Option.some.inj hbl).symm
    subst hbk
    have hsv' : sv = s := by rw [hs] at hsv; exact (Option.some.inj hsv).symm
    subst hsv'
    obtain ⟨v, hev, hvj⟩ := hnew x o hl j d hdj hdx
    have hget : e₁[x]? = some v := by
      rw [← hdx]
      exact bind_nth hbv (stmt_dsts_nodup F.hP hb hs) hdj hvj
    refine ⟨v, hget, ?_⟩
    cases o with
    | imm b' n => simpa [H.evalOp] using hev
    | var y =>
      have hyn : y ∉ sv.dsts.map (·.1) := fun hym =>
        Before.irrefl ((domAt_stmt hU (stmtAt_of_hblock hb hs hym)).mp (hdo y rfl))
      simp only [H.evalOp] at hev ⊢
      rw [hframe y hyn]
      exact hev
  · have hd : DomAt f.skel f.dom b k x := (domAt_succ hbs hss hdom).resolve_right hvm
    obtain ⟨v, hx, ho⟩ := hα x o hl hd
    refine ⟨v, by rw [hframe x hvm]; exact hx, ?_⟩
    cases o with
    | imm b' n => simpa [H.evalOp] using ho
    | var y =>
      have hyn : y ∉ s.dsts.map (·.1) := fun hym =>
        no_clobber_stmt hU hroot hre hSv (stmtAt_of_hblock hb hs hym) hd (hdo y rfl)
      simp only [H.evalOp] at ho ⊢
      rw [hframe y hyn]
      exact ho

/-- The end of a block: the entry condition of its successors. -/
theorem ap_edge {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) {σ : List (Nat × Operand)} {e : HEnv}
    (hα : AP f σ b blk.body.length e) : APB f σ e (some b) := by
  intro p hp x o hl d hanc hdef
  cases hp
  exact hα x o hl (domAt_end hb hanc hdef)


theorem lookup_append {α β : Type} [BEq α] :
    ∀ (l₁ l₂ : List (α × β)) (a : α), (l₁ ++ l₂).lookup a = (l₁.lookup a).or (l₂.lookup a)
  | [], l₂, a => by simp [List.lookup]
  | (a', b') :: l₁, l₂, a => by
    simp only [List.cons_append, List.lookup]
    split
    · simp
    · exact lookup_append l₁ l₂ a

theorem lookup_sigma {x : Nat} {o : Operand} (h : (sigma P f).lookup x = some o) :
    (constSub P f).lookup x = some o ∨ ((constSub P f).lookup x = none ∧ (fsub P f).lookup x = some o) := by
  unfold sigma at h
  rw [lookup_append] at h
  cases hc : (constSub P f).lookup x with
  | none => rw [hc] at h; exact .inr ⟨rfl, by simpa using h⟩
  | some o' => rw [hc] at h; exact .inl (by simpa using h)

/-- The replaced values are the values of their replacements where they are in scope. -/
theorem sa_of (F : Facts P f) {b k : Nat} {e : HEnv} (hV : PV (constSub P f) e) (hα : AP f (fsub P f) b k e) :
    ∀ x o, (sigma P f).lookup x = some o → DomAt f.skel f.dom b k x → e[x]? = H.evalOp e o := by
  intro x o hl hdom
  rcases lookup_sigma hl with hc | ⟨-, hc⟩
  · have hx := hV x o hc
    have hi := constSub_imm F.own hc
    cases o with
    | var _ => simp [Operand.isImm] at hi
    | imm b' n => simpa [H.evalOp] using hx
  · obtain ⟨v, hx, ho⟩ := hα x o hc hdom
    rw [hx, ho]

theorem hS_stmt (F : Facts P f) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv} (hV : PV (constSub P f) e)
    (hα : AP f (fsub P f) b k e) :
    ∀ o ∈ s.inst.ops, ∀ x, o = .var x → ∀ o', (sigma P f).lookup x = some o' → e[x]? = H.evalOp e o' :=
  fun o ho x hx o' hl => sa_of F hV hα x o' hl
    (ops_domAt F.hP hb hr hs o (by rw [← HInst.ops_eq_args]; exact ho) x hx)

theorem hS_term (F : Facts P f) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} (hV : PV (constSub P f) e)
    (hα : AP f (fsub P f) b blk.body.length e) :
    ∀ o ∈ blk.term.ops, ∀ x, o = .var x → ∀ o', (sigma P f).lookup x = some o' → e[x]? = H.evalOp e o' :=
  fun o ho x hx o' hl => sa_of F hV hα x o' hl (term_ops_domAt F.hP hb hr o ho x hx)

/-- The operand a phi takes from the predecessor `p`, if it is a replaced value, has its replacement's value. -/
theorem hS_phi (F : Facts P f) {structs : List (String × List Ty)} {env : HEnv} {p b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hi : BlockInv f structs env (some p) b) (hV : PV (constSub P f) env)
    (ha : APB f (fsub P f) env (some p)) :
    ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, some p = some q.2 → ∀ x, q.1 = .var x → ∀ o', (sigma P f).lookup x = some o' →
      env[x]? = H.evalOp env o' := by
  intro φ hφ q hq hq2 x hqx o' hl
  have hq2' : q.2 = p := (Option.some.inj hq2).symm
  rcases lookup_sigma hl with hc | ⟨-, hc⟩
  · have hx := hV x o' hc
    have hio := constSub_imm F.own hc
    cases o' with
    | var _ => simp [Operand.isImm] at hio
    | imm b' n => simpa [H.evalOp] using hx
  · obtain ⟨hpar, hr, hpr, hedge, -⟩ := hi
    have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
    have hid : blk.id = b := by simpa using List.find?_some hb
    have hr' : (f.dom.reach.find? blk.skel.id).isSome = true := by simpa [H.HBlock.skel, hid] using hr
    obtain ⟨hphis, -, -⟩ := Steps.ssa_block (hPre_ssa F.hP) hmem hr'
    have hu := hphis φ (by simpa [H.HBlock.skel] using hφ) q (by simpa [H.HBlock.skel] using hq)
      (by rw [hq2']; exact hpr)
    rw [hqx] at hu
    obtain ⟨ba, ka, bk, sv, g, as, pl, j, i, a, d, hbl, hsv, hcall, hp, hdj, hdx, hlane, hai, hoa, hdo⟩ :=
      fentry_of_lookup F hc
    have hSv : StmtAt f.skel ba ka x :=
      stmtAt_of_hblock hbl hsv (by rw [← hdx]; exact List.mem_map_of_mem (List.mem_of_getElem? hdj))
    rcases Steps.phiUseOk_sound (hPre_ids F.hP) hu with hpar' | ⟨dd, hanc, hdef⟩
    · obtain ⟨pp, hpp, hppv⟩ := List.mem_map.mp hpar'
      exact absurd hppv (fun h => hSv.not_param (uniqueDefs_of F.hP) hpp h)
    · obtain ⟨v, hv, ho⟩ := ha p rfl x o' hc dd (by rw [← hq2']; exact hanc) hdef
      rw [hv, ho]

/-- The parameters of the function are bound to the call's arguments. -/
def PA (f : HFunc) (args : List H.Val) (e : HEnv) : Prop := ∀ (i : Nat) (q : Nat × Ty), f.params[i]? = some q → e[q.1]? = args[i]?

theorem pa_bind (F : Facts P f) {args : List H.Val} {structs : List (String × List Ty)} {e e₁ : HEnv}
    (hA : PA f args e) {ds : List (Nat × Ty)} {vs : List H.Val} (hb : H.bindVals structs e ds vs = some e₁)
    (hd : ∀ d ∈ ds, d.1 ∈ dstIds f) : PA f args e₁ := by
  intro i q hq
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hb
  have hqn : q.1 ∉ ds.map (·.1) := fun hm => by
    obtain ⟨d, hd', hdq⟩ := List.mem_map.mp hm
    exact F.parFresh q (List.mem_of_getElem? hq) (hdq ▸ hd d hd')
  rw [hframe q.1 hqn]
  exact hA i q hq


theorem mem_dstIds_phi' {b : HBlock} (hb : b ∈ f.blocks) {φ : Phi} (hφ : φ ∈ b.phis) : φ.dst ∈ dstIds f :=
  List.mem_flatMap.mpr ⟨b, hb, List.mem_append_left _ (List.mem_map_of_mem hφ)⟩

theorem mapM_getElem? {α β : Type} (g : α → Option β) :
    ∀ {l : List α} {vs : List β}, l.mapM g = some vs → ∀ {j : Nat} {a : α}, l[j]? = some a →
      ∃ w, vs[j]? = some w ∧ g a = some w
  | [], vs, h, j, a, hj => by simp at hj
  | x :: l, vs, h, j, a, hj => by
    obtain ⟨w₁, ws, hw₁, hws, rfl⟩ := mapM_cons_some h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact ⟨w₁, by simp, hw₁⟩
    | succ j =>
      obtain ⟨w, hw, hg⟩ := mapM_getElem? g hws (by simpa using hj)
      exact ⟨w, by simpa using hw, hg⟩

theorem nodup_idx {α β : Type} {g : α → β} :
    ∀ {l : List α}, (l.map g).Nodup → ∀ {j j' : Nat} {a a' : α}, l[j]? = some a → l[j']? = some a' → g a = g a' → j = j'
  | [], _, j, j', a, a', h, _, _ => by simp at h
  | x :: l, hnd, j, j', a, a', h, h', he => by
    have hx : g x ∉ l.map g := (List.nodup_cons.mp hnd).1
    cases j with
    | zero =>
      cases j' with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        simp only [List.getElem?_cons_succ] at h'
        exact absurd (he ▸ List.mem_map_of_mem (List.mem_of_getElem? h')) hx
    | succ j =>
      cases j' with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
        subst h'
        simp only [List.getElem?_cons_succ] at h
        exact absurd (he.symm ▸ List.mem_map_of_mem (List.mem_of_getElem? h)) hx
      | succ j' =>
        simp only [List.getElem?_cons_succ] at h h'
        exact congrArg Nat.succ (nodup_idx (List.nodup_cons.mp hnd).2 h h' he)

/-- The statement at `(b, k)` defines a forwarded value: it is a call of a callee that forwards the lane. -/
theorem fentry_here (F : Facts P f) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) {x : Nat} {o : Operand} (hl : (fsub P f).lookup x = some o)
    (hx : x ∈ s.dsts.map (·.1)) :
    ∃ (g : String) (as : List Operand) (p : Plan) (j i : Nat) (a : Operand) (d : Nat × Ty),
      callOf s = some (g, as) ∧ P.lookup g = some p ∧ s.dsts[j]? = some d ∧ d.1 = x ∧ p.lanes[j]? = some (.fwd i) ∧
      as[i]? = some a ∧ o = resolve (constSub P f) a := by
  obtain ⟨ba, ka, bk, sv, g, as, p, j, i, a, d, hbl, hsv, hcall, hp, hdj, hdx, hlane, hai, hoa, -⟩ :=
    fentry_of_lookup F hl
  have hU := uniqueDefs_of F.hP
  have hSv : StmtAt f.skel ba ka x :=
    stmtAt_of_hblock hbl hsv (by rw [← hdx]; exact List.mem_map_of_mem (List.mem_of_getElem? hdj))
  have hSs : StmtAt f.skel b k x := stmtAt_of_hblock hb hs hx
  obtain ⟨rfl, rfl⟩ := hSv.unique hU hSs
  have hbk : bk = blk := by rw [hb] at hbl; exact (Option.some.inj hbl).symm
  subst hbk
  have hsv' : sv = s := by rw [hs] at hsv; exact (Option.some.inj hsv).symm
  subst hsv'
  exact ⟨g, as, p, j, i, a, d, hcall, hp, hdj, hdx, hlane, hai, hoa⟩

/-- The replacement of a parameter-free operand, as the replaced parameters have it, has the operand's value. -/
theorem resolveC_eval (F : Facts P f) {e : HEnv} (hV : PV (constSub P f) e) (a : Operand) :
    H.evalOp e (resolve (constSub P f) a) = H.evalOp e a := by
  cases a with
  | imm b n => rfl
  | var x =>
    cases hl : (constSub P f).lookup x with
    | none => simp [resolve, hl]
    | some o' =>
      have hr : resolve (constSub P f) (.var x) = o' := by simp [resolve, hl]
      rw [hr]
      have hx := hV x o' hl
      have hi := constSub_imm F.own hl
      cases o' with
      | var _ => simp [Operand.isImm] at hi
      | imm b n =>
        simp only [H.evalOp] at hx ⊢
        exact hx.symm

theorem retCheck_fwd {f : HFunc} : ∀ {os : List Operand} {ls : List PLane} {ts : List Ty}, retCheck f os ls ts = true →
    ∀ (j i : Nat), ls[j]? = some (.fwd i) → ∃ (o : Operand) (q : Nat × Ty), os[j]? = some o ∧ f.params[i]? = some q ∧
      o = .var q.1
  | [], [], [], h, j, i, hj => by simp at hj
  | [], [], _ :: _, h, _, _, _ => by simp [retCheck] at h
  | [], _ :: _, _, h, _, _, _ => by simp [retCheck] at h
  | _ :: _, [], _, h, _, _, _ => by simp [retCheck] at h
  | _ :: _, _ :: _, [], h, _, _, _ => by simp [retCheck] at h
  | o :: os, l :: ls, t :: ts, h, j, i, hj => by
    simp only [retCheck, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      cases hq : f.params[i]? with
      | none => simp [hq] at h
      | some q =>
        simp only [hq, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨o, q, rfl, rfl, h.1.2⟩
    | succ j =>
      obtain ⟨o', q, ho, hq, hoq⟩ := retCheck_fwd h.2 j i (by simpa using hj)
      exact ⟨o', q, by simpa using ho, hq, hoq⟩

/-- A run of statements binds only the values the statements define. -/
theorem execBody_frame {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}
    {e : (HLang c I).Env} {l : List HStmt} {st : (HLang c I).St} {o : (HLang c I).BO}
    (h : ExecBodyO (HLang c I) C e l st o) {e₂ : (HLang c I).Env} {st₂ : (HLang c I).St} (ho : o = .cont e₂ st₂)
    (k : Nat) (hk : ∀ s ∈ l, k ∉ s.dsts.map (·.1)) : e₂[k]? = e[k]? := by
  induction h with
  | nil =>
    obtain ⟨rfl, rfl⟩ := BOut.cont.inj ho
    rfl
  | step hs hb hr ih =>
    rw [ih ho (fun s' hs' => hk s' (List.mem_cons_of_mem _ hs'))]
    exact (DefinedH.bindVals_get hb).1 k (hk _ (List.mem_cons_self ..))
  | halt hs => cases ho
  | call hs ha hc hb hr ih =>
    rw [ih ho (fun s' hs' => hk s' (List.mem_cons_of_mem _ hs'))]
    exact (DefinedH.bindVals_get hb).1 k (hk _ (List.mem_cons_self ..))
  | callHalt hs ha hc => cases ho

/-- Entering a block binds only its phis. -/
theorem pa_enter (F : Facts P f) {args : List H.Val} {structs : List (String × List Ty)} {e e₁ : HEnv} {prev : Option Nat}
    {b : HBlock} (hb : b ∈ f.blocks) (hA : PA f args e) (he : H.enter structs e prev b = some e₁) : PA f args e₁ := by
  intro i q hq
  have hqn : q.1 ∉ b.phis.map (·.dst) := fun hm => by
    obtain ⟨φ, hφ, hφq⟩ := List.mem_map.mp hm
    exact F.parFresh q (List.mem_of_getElem? hq) (hφq ▸ mem_dstIds_phi' hb hφ)
  rw [enter_get he q.1 hqn]
  exact hA i q hq

end als

end Fe.Sonatina.Stage3.Place.SigOpt
