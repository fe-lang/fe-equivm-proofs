import Fe.Sonatina.Stage3.Steps.ObjByvalSpec
import Fe.Sonatina.Stage3.Steps.ObjLowerInv

/-!
# Operands, phis and the hidden outputs' blocks (`s3/s4b`)

`HidInv` is what the simulation keeps of the blocks of a planned function's hidden outputs: fresh objects,
unmapped and not frozen, whatever the statements and calls do.  `stmt_ops_rel` and `term_ops_rel` relate the
operands of the input to the output's, through the aliases (`EnvB.eval_in`); `EnvB.enter` the environments
after the phis.
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc ops_domAt domAt_trans stmtAt_of_hblock)

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b, R a b
  | _, _, .nil, a, ha => by simp at ha
  | _ :: _, _ :: _, .cons h hs, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, h⟩
    · exact forall₂_mem_left hs a ha

/-! ## The blocks of the hidden outputs -/

/-- The blocks of the hidden outputs `pd` aside (a return fold's, which the root's allocation pairs), the blocks of the
    hidden outputs are fresh objects, unmapped and not frozen. -/
structure HidInv (structs : List (String × List Ty)) (pd : List Nat) (outBs : List Nat) (outTys : List Ty)
    (w : InjW) (st' : H.State) : Prop where
  fresh : List.Forall₂ (fun b T => b ∈ pd ∨ ∃ blk, st'.blocks[b]? = some blk ∧ FreshBlk structs T blk) outBs outTys
  unm : ∀ b ∈ outBs, b ∉ pd → w.inj.map b = none ∧ w.priv b = none

/-- The hidden outputs' blocks a call freezes. -/
def storedBs (pd outBs : List Nat) : List Nat := outBs.filter fun b => decide (b ∉ pd)

theorem mem_storedBs {pd outBs : List Nat} {b : Nat} : b ∈ storedBs pd outBs ↔ b ∈ outBs ∧ b ∉ pd := by
  simp [storedBs]

theorem HidInv.sizes {structs : List (String × List Ty)} {pd outBs : List Nat} {outTys : List Ty} {w : InjW}
    {st' : H.State} (h : HidInv structs pd outBs outTys w st') :
    ∀ b ∈ storedBs pd outBs, b < st'.blocks.size ∧ w.inj.map b = none ∧ w.priv b = none := by
  intro b hb
  obtain ⟨hb, hnp⟩ := mem_storedBs.mp hb
  obtain ⟨T, hT⟩ := forall₂_mem_left h.fresh b hb
  rcases hT with hp | ⟨blk, hblk, -⟩
  · exact absurd hp hnp
  · exact ⟨(Array.getElem?_eq_some_iff.mp hblk).1, (h.unm b hb hnp).1, (h.unm b hb hnp).2⟩

theorem HidInv.frame {structs : List (String × List Ty)} {pd outBs : List Nat} {outTys : List Ty} {w w₁ : InjW}
    {st' st₁' : H.State} (h : HidInv structs pd outBs outTys w st') (hpr : w₁.priv = w.priv)
    (hfr : ∀ b ∈ outBs, b ∉ pd → st₁'.blocks[b]? = st'.blocks[b]? ∧ w₁.inj.map b = none) :
    HidInv structs pd outBs outTys w₁ st₁' where
  fresh := forall₂_imp_mem h.fresh fun b hb T hT => by
    rcases hT with hp | ⟨blk, hblk, hF⟩
    · exact Or.inl hp
    · by_cases hp : b ∈ pd
      · exact Or.inl hp
      · exact Or.inr ⟨blk, by rw [(hfr b hb hp).1]; exact hblk, hF⟩
  unm := fun b hb hp => ⟨(hfr b hb hp).2, by rw [hpr]; exact (h.unm b hb hp).2⟩

theorem HidInv.frame_all {structs : List (String × List Ty)} {pd outBs : List Nat} {outTys : List Ty}
    {w w₁ : InjW} {st' st₁' : H.State} (h : HidInv structs pd outBs outTys w st') (hpr : w₁.priv = w.priv)
    (hfr : ∀ b', b' < st'.blocks.size → w.inj.map b' = none →
      st₁'.blocks[b']? = st'.blocks[b']? ∧ w₁.inj.map b' = none) :
    HidInv structs pd outBs outTys w₁ st₁' :=
  h.frame hpr fun b hb hp => hfr b (h.sizes b (mem_storedBs.mpr ⟨hb, hp⟩)).1
    (h.sizes b (mem_storedBs.mpr ⟨hb, hp⟩)).2.1

/-! ## Operands -/

theorem mem_opIds_stmt {f : HFunc} {blk : HBlock} {s : HStmt} {o : Operand} {x : Nat}
    (hb : blk ∈ f.blocks) (hs : s ∈ blk.body) (ho : o ∈ s.inst.ops) (hx : x ∈ o.ids) : x ∈ opIds f := by
  unfold opIds
  simp only [List.mem_flatMap, List.mem_append]
  exact ⟨blk, hb, Or.inl (Or.inr ⟨s, hs, o, ho, hx⟩)⟩

theorem mem_opIds_term {f : HFunc} {blk : HBlock} {o : Operand} {x : Nat}
    (hb : blk ∈ f.blocks) (ho : o ∈ blk.term.ops) (hx : x ∈ o.ids) : x ∈ opIds f := by
  unfold opIds
  simp only [List.mem_flatMap, List.mem_append]
  exact ⟨blk, hb, Or.inr ⟨o, ho, hx⟩⟩

theorem mem_opIds_phi {f : HFunc} {blk : HBlock} {φ : Phi} {q : Operand × Nat} {x : Nat}
    (hb : blk ∈ f.blocks) (hφ : φ ∈ blk.phis) (hq : q ∈ φ.incoming) (hx : x ∈ q.1.ids) : x ∈ opIds f := by
  unfold opIds
  simp only [List.mem_flatMap, List.mem_append]
  exact ⟨blk, hb, Or.inl (Or.inl ⟨φ, hφ, q, hq, hx⟩)⟩

section facts

variable {sigMap : List (String × SigPlan)} {f f' : HFunc} {cx : Cx} {a : Nat}
  {zs us : List Nat}

/-- The environments of the output and the input at the point `(b, k)` of the input. -/
abbrev EnvC (f : HFunc) (cx : Cx) (us : List Nat) (w : InjW) (b k : Nat) (env' env : HEnv) : Prop :=
  EnvB f (goneOf cx us) cx.ren cx.hints.act cx.entry w b k env' env

/-- An operand of the input, in scope, evaluates in the output's environment, renamed, to a related value. -/
theorem EnvB.eval_in {structs : List (String × List Ty)} {w : InjW} {b k : Nat} {env' env : HEnv}
    (F : FnFacts structs sigMap f f' cx a zs us)
    (hE : EnvC f cx us w b k env' env) {o : Operand}
    (hdecl : ∀ x, o = .var x → ∃ T, f.Decl x T) (hused : ∀ x, o = .var x → x ∈ opIds f)
    (hnf : ∀ x, o = .var x → x ∉ cx.hints.foldParams)
    (hact : ∀ x, o = .var x → ∀ p ∈ cx.ren, p.1 = x → (b = cx.entry → cx.hints.act p.1 ≤ k)) {v : H.Val}
    (hv : H.evalOp env o = some v) :
    ∃ v', H.evalOp env' (renOp (S11a.renId cx.ren) o) = some v' ∧ ValRel w.inj v' v :=
  hE.eval_op F.domNd (fun x hx => Or.inl (hdecl x hx)) (fun x hx hg => by
    rcases F.goneUsed x (hused x hx) hg with ⟨p, hp, hpx⟩ | hfp
    · exact List.mem_map.mpr ⟨p, hp, hpx⟩
    · exact absurd hfp (hnf x hx)) hact hv

/-- The operands of a statement of the input: evaluated, and renamed in the output. -/
theorem stmt_ops_rel {structs : List (String × List Ty)} (F : FnFacts structs sigMap f f' cx a zs us)
    {w : InjW} {env' env : HEnv} {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hpi : PointInv f structs b k env) (hE : EnvC f cx us w b k env' env)
    (hnf : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∉ cx.hints.foldParams)
    (hact : ∀ o ∈ s.inst.ops, ∀ x, o = .var x → ∀ p ∈ cx.ren, p.1 = x → (b = cx.entry → cx.hints.act p.1 ≤ k)) :
    ∀ o ∈ s.inst.ops, ∃ v v', H.evalOp env o = some v ∧
      H.evalOp env' (renOp (S11a.renId cx.ren) o) = some v' ∧ ValRel w.inj v' v := by
  intro o ho
  have ho' : o ∈ s.inst.args := by rw [← MemLeg.HInst.ops_eq_args]; exact ho
  obtain ⟨v, hv, -⟩ := stmt_uses F.hP hb hr hs hpi o ho'
  obtain ⟨v', h1, h2⟩ := hE.eval_in F (o := o) (fun x hx => ObjLower.domAt_decl (ops_domAt F.hP hb hr hs o ho' x hx))
    (fun x hx => mem_opIds_stmt (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) ho
      (by simp [Operand.ids, hx])) (fun x hx => hnf o ho x (by simp [Operand.ids, hx])) (hact o ho) hv
  exact ⟨v, v', hv, h1, h2⟩

/-- The operands of the terminator of a block of the input: evaluated, and renamed in the output. -/
theorem term_ops_rel {structs : List (String × List Ty)} (F : FnFacts structs sigMap f f' cx a zs us)
    {w : InjW} {env' env : HEnv} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hpi : PointInv f structs b blk.body.length env)
    (hE : EnvC f cx us w b blk.body.length env' env)
    (hnf : ∀ o ∈ blk.term.ops, ∀ x ∈ o.ids, x ∉ cx.hints.foldParams)
    (hact : ∀ o ∈ blk.term.ops, ∀ x, o = .var x → ∀ p ∈ cx.ren, p.1 = x →
      (b = cx.entry → cx.hints.act p.1 ≤ blk.body.length)) :
    ∀ o ∈ blk.term.ops, ∃ v v', H.evalOp env o = some v ∧
      H.evalOp env' (renOp (S11a.renId cx.ren) o) = some v' ∧ ValRel w.inj v' v := by
  intro o ho
  have ho' : o ∈ blk.term.args := by rw [← MemLeg.HTerm.ops_eq_args]; exact ho
  obtain ⟨v, hv, -⟩ := term_uses F.hP hb hr hpi o ho'
  obtain ⟨v', h1, h2⟩ := hE.eval_in F (o := o) (fun x hx => ObjLower.domAt_decl (MemLeg.term_ops_domAt F.hP hb hr o ho x hx))
    (fun x hx => mem_opIds_term (List.mem_of_find?_eq_some hb) ho (by simp [Operand.ids, hx]))
    (fun x hx => hnf o ho x (by simp [Operand.ids, hx])) (hact o ho) hv
  exact ⟨v, v', hv, h1, h2⟩

theorem inc_mapPhi (g : Operand → Operand) (φ : Phi) (p : Nat) :
    Steps.inc (mapPhi g φ) p = (Steps.inc φ p).map g := by
  unfold Steps.inc mapPhi
  simp only [find_mapPhi]
  cases φ.incoming.find? (·.2 == p) <;> simp

/-- The values the output's phis take, read in `env'`, are related to the input's, read in `env`. -/
theorem phiVals_rel {structs : List (String × List Ty)} (F : FnFacts structs sigMap f f' cx a zs us)
    {w : InjW} {env' env : HEnv} {p b : Nat} {pblk blk : HBlock} (hpb : f.block? p = some pblk)
    (hb : f.block? b = some blk) (hi : BlockInv f structs env (some p) b)
    (hE : EnvC f cx us w p pblk.body.length env' env)
    (hend : p = cx.entry → ∀ q ∈ cx.ren, cx.hints.act q.1 ≤ pblk.body.length)
    (hnfb : ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∉ cx.hints.foldParams) :
    ∀ (phis : List Phi), (∀ φ ∈ phis, φ ∈ blk.phis) → ∀ {vs' : List H.Val},
      phiVals env' (some p) (phis.map (mapPhi (renOp (S11a.renId cx.ren)))) = some vs' →
      ∃ vs, phiVals env (some p) phis = some vs ∧ List.Forall₂ (ValRel w.inj) vs' vs
  | [], _, vs', h => by
    simp [phiVals] at h
    subst h
    exact ⟨[], rfl, .nil⟩
  | φ :: phis, hsub, vs', h => by
    simp only [phiVals, List.map_cons, List.mapM_cons] at h
    rw [ObjLower.phiVal_eq_inc, inc_mapPhi] at h
    obtain ⟨o, hinc, hok⟩ := phi_operand F.hP hi hb φ (hsub φ (List.mem_cons_self ..))
    obtain ⟨v, hv, -⟩ := hok
    rw [hinc] at h
    simp only [Option.map_some, Option.bind_some] at h
    rcases hv' : H.evalOp env' (renOp (S11a.renId cx.ren) o) with _ | v'
    · rw [hv'] at h; simp at h
    rw [hv'] at h
    rcases hrest : List.mapM (phiVal env' (some p)) (List.map (mapPhi (renOp (S11a.renId cx.ren))) phis) with _ | vrest
    · rw [hrest] at h; simp at h
    rw [hrest] at h
    simp at h
    subst h
    obtain ⟨vs, hvs, hrel⟩ := phiVals_rel F hpb hb hi hE hend hnfb phis
      (fun φ' hφ' => hsub φ' (List.mem_cons_of_mem _ hφ')) (vs' := vrest) hrest
    refine ⟨v :: vs, ?_, .cons ?_ hrel⟩
    · simp only [phiVals, List.mapM_cons] at hvs ⊢
      rw [ObjLower.phiVal_eq_inc, hinc]
      simp only [Option.bind_some, hv, hvs, Option.pure_def]
      rfl
    · have hφ := hsub φ (List.mem_cons_self ..)
      have hq : (o, p) ∈ φ.incoming := Steps.inc_mem hinc
      obtain ⟨v₁, hv₁, h2⟩ := hE.eval_in F (o := o)
        (fun x hx => ObjLower.domAt_decl (ObjLower.phi_domAt F.hP hpb hi hb φ hφ (o, p) hq rfl x hx))
        (fun x hx => mem_opIds_phi (List.mem_of_find?_eq_some hb) hφ hq (by simp [Operand.ids, hx]))
        (fun x hx => hnfb φ hφ (o, p) hq x (by simp [Operand.ids, hx]))
        (fun x hx q hq' hqx he => hend he q hq') hv
      rw [hv'] at hv₁
      obtain rfl := Option.some.inj hv₁
      exact h2

/-- A value the input declares, that no alias names, is no alias's input or output. -/
theorem FnFacts.dst_ne {structs : List (String × List Ty)} (F : FnFacts structs sigMap f f' cx a zs us)
    {d : Nat} {T : Ty} (hd : f.Decl d T) (hnone : cx.ren.lookup d = none) :
    ∀ p ∈ cx.ren, d ≠ p.1 ∧ d ≠ p.2 := by
  intro p hp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := lookup_of_mem F.domNd hp
    rw [← h, hnone] at this
    cases this
  · have := F.extraFresh p.2 (F.imgExtra p hp)
    exact ObjLower.not_decl_of_lookup_none this T (h ▸ hd)

/-- Entering a block from `p`: the output's phis take the values of the input's, related, and the
    environments are related. -/
theorem EnvB.enter {structs : List (String × List Ty)} (F : FnFacts structs sigMap f f' cx a zs us)
    {w : InjW} {p b : Nat} {pblk blk ob : HBlock} {z u : List Nat} (hpb : f.block? p = some pblk)
    (hb : f.block? b = some blk) {env' env : HEnv} (hi : BlockInv f structs env (some p) b)
    (hE : EnvC f cx us w p pblk.body.length env' env)
    (hend : p = cx.entry → ∀ q ∈ cx.ren, cx.hints.act q.1 ≤ pblk.body.length)
    (hBS : BlockSpec cx false blk ob z u)
    {env₁' : HEnv} (he : H.enter structs env' (some p) ob = some env₁') :
    ∃ env₁, H.enter structs env (some p) blk = some env₁ ∧ EnvC f cx us w b 0 env₁' env₁ := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  rw [enter_phiVals] at he ⊢
  rcases hv : phiVals env' (some p) ob.phis with _ | vs'
  · rw [hv] at he; simp at he
  rw [hv] at he
  simp only [Option.bind_some] at he
  have hphis : ob.phis = blk.phis.map (mapPhi (renOp (S11a.renId cx.ren))) := hBS.phis
  rw [hphis] at hv
  obtain ⟨vs, hvs, hrel⟩ := phiVals_rel F hpb hb hi hE hend hBS.phisNf blk.phis (fun _ h => h) hv
  rw [hvs]
  simp only [Option.bind_some]
  have hds : ob.phis.map (fun φ => (φ.dst, φ.ty)) = blk.phis.map (fun φ => (φ.dst, φ.ty)) := by
    rw [hphis]; simp [mapPhi]
  rw [hds] at he
  have hbind := bindVals_rel_in (env := env) hrel he
  have hd : ∀ d ∈ blk.phis.map (fun φ => (φ.dst, φ.ty)), ∀ p ∈ cx.ren, d.1 ≠ p.1 ∧ d.1 ≠ p.2 := by
    intro d hd
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact F.dst_ne (decl_phi hmem hφ) (hBS.phisNone φ hφ)
  have hb₂ := EnvB.bind hE hrel hd he hbind
  exact ⟨_, hbind, hb₂.to_block hend b⟩

end facts

end Fe.Sonatina.Stage3.Place.ObjByval
