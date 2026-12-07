import Fe.Sonatina.Steps.GvnPruneInv
import Fe.Sonatina.Steps.PruneSound
import Fe.Sonatina.Steps.SpillCfgCleanup

/-!
# `gvn_prune` on `ExecSp`

The check runs `cfg_cleanup`'s from the pruned input `pruneFunc f dead` to the output, so the
output is simulated by the pruned input (`cc_funcSim`, no summary table, the pruned input well
formed by `pruneFunc_wf`), and the pruned input runs as the input block for block from every block
state of `gvn_prune`'s invariant `PS` (`prune_lock`): the input never takes a dead slot (`ps_live`,
on the facts of `PS`, `GvnPruneInv.lean`), so a `br` the prune turned into a `jump` goes where the
input's goes, and entering a block over a live edge reads the phi operand the prune kept.  `PS` is
kept along a derivation whose calls return integers (`ps_body`, by `ExecSpBody.inv` from `ps_stmt`),
so the two compose at those calls (`FuncSimSpR.lock`), which every lifted call is.
-/

namespace Fe.Sonatina.Steps.Schemas

open Ethereum Fe Fe.EVM Fe.Sonatina.Steps

variable {sig : Sigs} {syms : List String}

/-! ## The simulation (`PruneSound.lean`), from `gvn_prune`'s invariant -/


section sim

variable {f : Func} {X : StepCtx} {F : StepFacts} {E : NatMap Unit} {dead : List (Nat × Nat)}
  {PU : List UPred} {cls : List (Nat × Operand)} (P : PSpec sig syms f X F E dead PU cls)

include P

/-- At a block's end, the terminator's operands are defined and the slot it takes is not claimed
    dead: a `br`'s by `ps_live`, and no other terminator of an executable block has a dead slot
    (`deadOk`). -/
theorem ps_termLive {e : Env} {b : Nat} {blk : Block} (hb : f.block? b = some blk)
    (H : PPt sig syms f F E PU cls e b blk.body.length) : TermLive dead b e blk.term := by
  refine ⟨term_defined P.wf P.hs hb H.side.reach H.side.pi, fun k hk => ?_⟩
  have hib : X.inB.find? b = some blk := by rw [P.hB, NatMap.find?_ofListBy]; exact hb
  cases ht : blk.term with
  | br c nz z => rw [ht] at hk; exact ps_live P hb H (by rw [ht]; exact hk)
  | _ =>
    cases hc : dead.contains (b, k)
    · rfl
    · exfalso
      have hok := P.dok (b, k) (List.contains_iff_mem.mp hc)
      simp only [deadOk, Bool.or_eq_true] at hok
      rcases hok with hno | hok
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp H.ex
        rw [hx] at hno; cases hno
      · simp [hib, ht] at hok

/-- The block state at the entry. -/
theorem ps_entry {e : Block} (he : f.blocks.head? = some e) {args : List Val}
    (hargs : IntVals args) :
    Returns (fun env => PS sig syms f F E dead PU cls (env, none, e.id)) (bind {} f.params args) := by
  have hU := UniqueDefs.of_ssa P.hs
  refine Returns.mono (Returns.and (entry_inv P.wf P.hv he hargs) (returns_bind {} f.params args))
    fun env ⟨hbi, _, hfold⟩ => ⟨hbi, trivial, ?_, ancReach_entry P.hv he, ?_, fun p hp => by cases hp⟩
  · intro v n hvn
    rw [hfold] at hvn
    rcases fold_get_cases _ _ _ _ hvn with ⟨x, hx, rfl, _⟩ | ⟨he', _⟩
    · rw [kb_param P.kb (defsOf_find hU (param_def (List.of_mem_zip hx).1))]
      exact sat_unknown n
    · simp at he'
  · have := P.closed
    unfold execClosed at this
    simp only [Bool.and_eq_true, Option.any_eq_true] at this
    rw [he] at this
    simpa using this.1

/-- At a block's end, from a block state of the input whose calls return integers. -/
theorem ps_body {En : SpEnv} {Cl : SpCallRel} {env : Env} {prev : Option Nat} {b : Nat}
    {blk : Block} (hS : PS sig syms f F E dead PU cls (env, prev, b)) (hb : f.block? b = some blk)
    {inh : List Nat} {w w₂ : World} {e₁ e₂ : Env}
    (hen : (enter env prev blk).exec En.I w = some (.ok (e₁, w)))
    (hbody : ExecSpBody En (SpCallRel.int Cl) f.name inh true e₁ blk.body w (.ok (e₂, w₂))) :
    PPt sig syms f F E PU cls e₂ b blk.body.length :=
  ExecSpBody.inv (blk := blk) (Q := fun k e => PPt sig syms f F E PU cls e b k)
    (fun _ _ _ hst H _ hoi => ps_stmt P hoi En.c H hb hst) hbody 0 rfl (Nat.zero_le _)
    (ps_enter P hS hb En.I w e₁ w hen) e₂ w₂ rfl

/-- `gvn_prune`'s invariant is one the prune's simulation on `ExecSp` runs on, for calls that
    return integers. -/
theorem ps_sp (En : SpEnv) (Cl : SpCallRel) :
    PruneSp En (SpCallRel.int Cl) f dead (PS sig syms f F E dead PU cls) where
  root _ _ _ hS hb := phis_nil_of_root P.wf P.hv hb hS.1.2.2.1 hS.1.2.2.2
  edge _ q _ hS := by
    obtain ⟨qblk, hqb, _, qblk', kq, hqb', hkq, hnd, _⟩ := hS.2.2.2.2.2 q rfl
    rw [hqb] at hqb'
    cases hqb'
    exact ⟨qblk, kq, hqb, hkq, hnd⟩
  body _ _ _ _ _ _ _ _ _ hS hb hen hbody := ps_termLive P hb (ps_body P hS hb hen hbody)
  step s _ _ _ _ _ hS hst := by
    obtain ⟨env, prev, b⟩ := s
    obtain ⟨blk, e₁, hb, hen, w₀, hs₀, out, hbody, ht⟩ := hst
    rcases out with x | ⟨e₂, w₂⟩
    · cases ht
    obtain ⟨w₃, -, -, ht⟩ := ht
    exact ps_term P hb (ps_body P hS hb (enter_world hen) hbody) En.I w₃ _ _ ht

/-- The output of the cleanup check from the pruned input is simulated by the input. -/
theorem ps_funcSim {is : List (List Nat)} {s : FuncSnap}
    (hcfg : (pruneFunc f dead).cfgOk = true)
    (hcc : checkCfgCleanup none (pruneFunc f dead) (some is) s = true) (En : SpEnv)
    (hname : s.func.name = f.name) :
    ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSp En Cl' Cl s.func f R := by
  obtain ⟨R, hR⟩ := cc_funcSim (pruneFunc_wf P.wf hcfg) (checkCfgCleanup_facts hcc) En hname
  refine ⟨fun s' s₀ => ∃ s₁, R s' s₁ ∧ s₁ = s₀ ∧ PS sig syms f F E dead PU cls s₀,
    fun Cl' Cl hcall => ?_⟩
  refine ((((hR Cl' (SpCallRel.int Cl) hcall.int fun _ _ _ _ _ _ hn => by simp [noRet] at hn).lock
    (prune_lock (ps_sp P En Cl) P.wf) rfl fun e₁ he₁ => ?_).mono fun _ _ _ _ _ h => h.1)).funcSimSp
  rw [pruneFunc_head] at he₁
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp he₁
  exact ⟨e, he, fun args hargs I w w₁ env hb => ⟨rfl, ps_entry P he hargs I w env w₁ hb⟩⟩

end sim

/-! ## The step -/

/-- What `gvnPruneReject = none` gives. -/
theorem gvnPruneReject_spec {f : Func} {ids : Option (List (List Nat))} {s : FuncSnap}
    {F : StepFacts} (hwf : f.wf sig syms = true) (h : gvnPruneReject f ids s F = none) :
    ∃ is G, ids = some is ∧ F.gvn = some G ∧
      PSpec sig syms f (prunePrep f s F G).1 F (prunePrep f s F G).2.1 G.deadEdges
        (prunePrep f s F G).2.2.1 (prunePrep f s F G).2.2.2 ∧
      (pruneFunc f G.deadEdges).cfgOk = true ∧
      checkCfgCleanup none (pruneFunc f G.deadEdges) (some is) s = true := by
  rcases ids with _ | is
  · simp [gvnPruneReject] at h
  rcases hG : F.gvn with _ | G
  · simp [gvnPruneReject, hG] at h
  unfold gvnPruneReject at h
  simp only [hG] at h
  split at h
  · cases h
  split at h
  · cases h
  next hssa =>
  split at h
  · cases h
  next hkb =>
  split at h
  · cases h
  next hcl =>
  split at h
  · cases h
  next hsh =>
  split at h
  · cases h
  next hcert =>
  split at h
  · cases h
  next hfind =>
  split at h
  · cases h
  next hcfg =>
  split at h
  · cases h
  next hcc =>
  simp only [Bool.not_eq_true, Bool.not_eq_false'] at hssa hkb hcl hsh hcert hcfg hcc
  refine ⟨is, G, rfl, rfl, ⟨hwf, rfl, rfl, rfl, rfl, ?_, ?_, ?_, hcl, hcert, ?_, ?_⟩, hcfg, hcc⟩
  · simp only [ssaOk, Bool.and_eq_true] at hssa; exact hssa.1
  · simp only [ssaOk, Bool.and_eq_true] at hssa; exact hssa.2
  · rcases Bool.or_eq_true_iff.mp hkb with h | h
    · simp only [List.isEmpty_iff] at h
      simp [kbFactsOk, h, distinct, distinctAux]
    · exact h
  · intro bk hbk
    have := List.find?_eq_none.mp hfind bk hbk
    simpa using this
  · intro u hu
    obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hu
    exact ⟨e, he⟩

/-- A `gvn_prune` step the checker accepts: the output is simulated by the well-formed input. -/
theorem gvnPrune_funcSim {f : Func} {ids : Option (List (List Nat))} {s : FuncSnap}
    {F : StepFacts} (hwf : f.wf sig syms = true) (h : checkGvnPrune f ids s F = true) (En : SpEnv)
    (hname : s.func.name = f.name) :
    ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → FuncSimSp En Cl' Cl s.func f R := by
  unfold checkGvnPrune at h
  obtain ⟨is, G, _, _, P, hcfg, hcc⟩ := gvnPruneReject_spec hwf (Option.isNone_iff_eq_none.mp h)
  exact ps_funcSim P hcfg hcc En hname

theorem gvnPrune_stepSp : StepSp .gvnPrune :=
  StepSp.of_func fun _ _ _ E _ _ _ _ _ hw h hname => by
    obtain ⟨R, hR⟩ := gvnPrune_funcSim hw (by simpa only [checkFunc] using h) E hname
    exact ⟨R, fun Cl' Cl hcl _ => hR Cl' Cl hcl⟩

theorem gvnPrune_stepSound : StepSound .gvnPrune := stepSound_of_stepSp gvnPrune_stepSp

end Fe.Sonatina.Steps.Schemas
