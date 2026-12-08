import Fe.Sonatina.Cfg.AdceAllocSim

/-!
# Dead code elimination that also removes dead `alloca`s, `evm_malloc`s and the blocks it empties (`s3/adce2`, `s3/adcex`)

`AdceVia.checkFunc` (`Cfg/AdceVia.lean`) checks a dead code step at `Rel.eqSub`: the statements and
phis `AdceH` removes, then the empty blocks (`Cfg/Tunnel.lean`).  A step that also removes an `alloca`
no one uses (`AdceSolver` does not treat `alloca` as a live root), or an `evm_malloc` the `load_store`
pass finds dead, needs a hop at the block injection between them (`Rel.injLeSub`: the input's heap
counter may be larger, `Cfg/InjHeap.lean`):

1. `AdceH.checkFunc structs globals f g⁺`: `g⁺` is `f` with every dead statement and phi removed except the dead
   allocations (at `Rel.eqSub`);
2. `AdceAlloc.checkFunc structs g⁺ g`: `g` is `g⁺` without them (at `Rel.injLeSub`);
3. the empty blocks, as `AdceVia`: `checkTunnelH g f'` (at equality), or `g = f'` when the block list
   is the same.

`infer f f'` builds `g⁺` and `g` from the pair, untrusted.  `checkFunc_sound`: the pair is a `FuncSim`
at `Rel.injLeSub`: the hops compose by `FuncSim.trans_eq_inj` and `FuncSim.trans_inj_eq` (an
equality-relation hop on either side of the injection hop).  A pair without a dead `alloca` has
`g⁺ = g`, the middle hop is the empty check, and the pair is the one `AdceVia.checkFunc` accepts.
-/

namespace Fe.Sonatina.Cfg.AdceAlloc

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-- `FuncSim` composes through the injection: an output that equals an intermediate function
    (the relation by equality, whatever its environments), which refines the input at the injection. -/
theorem FuncSim.trans_eq_inj {c : H.Ctx} {I : ExecutionEnv}
    {E : (HLang c I).Env → (HLang c I).Env → Prop} {f' g f : HFunc}
    (h₁ : FuncSim (HLang c I) (Rel.eqWith (HLang c I) E) f' g)
    (h₂ : FuncSim (HLang c I) (Rel.injLeSub c I) g f) : FuncSim (HLang c I) (Rel.injLeSub c I) f' f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, hg, hog⟩ := h₁ C' C' (CallLe.refl_eqWith C') () args' args' st' st' o'
    (Rel.forall₂_eq _) rfl h
  obtain ⟨o, ho, hoo⟩ := h₂ C C' hC ρ args' args st' st og ha hs hg
  refine ⟨o, ho, ?_⟩
  rcases Rel.eqWith_ref.1 hog with ⟨x, rfl, hx⟩ | rfl
  · rcases hoo with hx' | hf
    · exact .inl hx'
    · cases o with
      | ret _ _ => exact hf.elim
      | halt y =>
        have : x = y := hf
        subst this
        exact .inl ⟨x, rfl, hx⟩
  · exact hoo

/-- `FuncSim` composes through the injection: an output that refines an intermediate function at the
    injection, which refines the input at equality. -/
theorem FuncSim.trans_inj_eq {c : H.Ctx} {I : ExecutionEnv}
    {E : (HLang c I).Env → (HLang c I).Env → Prop} {f' g f : HFunc}
    (h₁ : FuncSim (HLang c I) (Rel.injLeSub c I) f' g)
    (h₂ : FuncSim (HLang c I) (Rel.eqWith (HLang c I) E) g f) :
    FuncSim (HLang c I) (Rel.injLeSub c I) f' f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, hg, hog⟩ := h₁ C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨o, ho, hoo⟩ := h₂ C C (CallLe.refl_eqWith C) () args args st st og
    (Rel.forall₂_eq _) rfl hg
  refine ⟨o, ho, ?_⟩
  rcases Rel.eqWith_ref.1 hoo with hx | rfl
  · exact .inl hx
  · exact hog

/-- A dead `alloca`, `evm_malloc` or `obj.alloc`. -/
def isDeadAlloc (ids : List Nat) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(d, _)], .base (.alloca _) | [(d, _)], .base (.malloc _) | [(d, _)], .objAlloc _ => !ids.contains d
  | _, _ => false

/-- The function after the dead statements and phis other than dead `alloca`s are removed, from the
    pair. -/
def keepBlock (ids : List Nat) (b' b : HBlock) : HBlock :=
  { b with
    phis := b.phis.filter (fun φ => b'.phis.any (fun φ' => φ'.dst == φ.dst))
    body := b.body.filter (fun s => b'.body.contains s || isDeadAlloc ids s) }

def keepAllocas (f f' : HFunc) : HFunc :=
  { f with blocks := f.blocks.map fun b =>
    match f'.blocks.find? (fun b' => b'.id == b.id) with
    | some b' => keepBlock f'.ids b' b
    | none => { b with phis := [], body := [] } }

/-- The two functions the check goes through: `f` without the dead statements and phis, the dead
    `alloca`s kept, and that function without them. -/
def infer (f f' : HFunc) : HFunc × HFunc :=
  (keepAllocas f f', { keepAllocas f f' with blocks := (keepAllocas f f').blocks.map fun b =>
    { b with body := b.body.filter fun s => !isDeadAlloc f'.ids s } })

/-- The check of a dead code step that may also remove dead `alloca`s and the blocks it empties. -/
def Via.checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  AdceH.checkFunc structs globals f (infer f f').1 &&
    AdceAlloc.checkFunc structs (infer f f').1 (infer f f').2 &&
    (if f.blocks.length == f'.blocks.length then decide ((infer f f').2 = f')
      else checkTunnelH (infer f f').2 f')

/-- An accepted pair is a `FuncSim` at the block injection, in every context whose struct types are
    `structs`. -/
theorem Via.checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {f f' : HFunc} (h : Via.checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) : FuncSim (HLang c I) (Rel.injLeSub c I) f' f := by
  unfold Via.checkFunc at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  have s₁ := AdceH.checkFunc_sound h₁ c I hc hg
  have s₂ := AdceAlloc.checkFunc_sound h₂ c I hc
  have s₃ : FuncSim (HLang c I) (Rel.eqWith (HLang c I) Eq) f' (infer f f').2 := by
    split at h₃
    · have := of_decide_eq_true h₃
      rw [this]
      exact FuncSim.refl (Rel.eq_fund _) f'
    · exact tunnelH_funcSim h₃ c I
  exact FuncSim.trans_inj_eq (FuncSim.trans_eq_inj s₃ s₂) s₁

end Fe.Sonatina.Cfg.AdceAlloc
