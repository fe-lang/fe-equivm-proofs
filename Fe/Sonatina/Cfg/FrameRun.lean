import Fe.Sonatina.Cfg.PtrValidInst
import Fe.Sonatina.Cfg.InjW

/-!
# What a call keeps of the blocks it cannot reach

`FrameAt vs st rs st'`: for every set `U` of blocks of `st` that no argument points into and no cell of a block outside `U`
points into (`Val.Avoids`, `MemAvoids`), a call that returns `rs` in `st'` leaves the blocks of `U` as they were, and neither a
result nor a cell of a block outside `U` points into `U`.  `CallValid` (`PtrValidRun.lean`) carries it, and
`ExecFunc.valid_calls` proves it of the module's own runs, by the depth of the call.

This file has the definitions and a statement's frame (`HStep.frame`), from `stepInst_relW` (`InjW.lean`) at the world
`InjW.keep U n`: the identity on the blocks below `n` outside `U`.  A valid environment and valid memory that avoid `U` are
related to themselves there (`envAvoids_rel`, `StRelW.keep`), and what is related to anything at an injection that maps no
block of `U` avoids `U` (`ValRel.avoids`, `memAvoids_of_rel`).
-/

namespace Fe.Sonatina.H

open Ethereum Fe Fe.EVM Fe.Sonatina

mutual
/-- The value points into no block of `U`. -/
def Val.Avoids (U : Nat → Prop) : Val → Prop
  | .int .. => True
  | .ptr b _ => ¬ U b
  | .agg fs => Val.AvoidsAll U fs
  | .cref .. => True

/-- No value of the list points into a block of `U`. -/
def Val.AvoidsAll (U : Nat → Prop) : List Val → Prop
  | [] => True
  | v :: vs => v.Avoids U ∧ Val.AvoidsAll U vs
end

theorem Val.AvoidsAll.iff {U : Nat → Prop} : ∀ {vs : List Val}, Val.AvoidsAll U vs ↔ ∀ v ∈ vs, v.Avoids U
  | [] => by simp [Val.AvoidsAll]
  | v :: vs => by simp [Val.AvoidsAll, Val.AvoidsAll.iff (vs := vs)]

/-- The cell is no fragment of a pointer into a block of `U`. -/
def MByte.Avoids (U : Nat → Prop) : MByte → Prop
  | .frag b _ _ => ¬ U b
  | _ => True

/-- No value of the environment points into a block of `U`. -/
def EnvAvoids (U : Nat → Prop) (e : HEnv) : Prop := ∀ (x : Nat) (v : Val), e[x]? = some v → v.Avoids U

/-- No cell of a block outside `U` points into a block of `U`. -/
def MemAvoids (U : Nat → Prop) (st : State) : Prop :=
  ∀ (b : Nat) (blk : MemBlock), st.blocks[b]? = some blk → ¬ U b → ∀ c ∈ blk.bytes, c.Avoids U

theorem EnvAvoids.empty (U : Nat → Prop) : EnvAvoids U {} := by
  intro x v h
  simp at h

theorem evalOp_avoids {U : Nat → Prop} {e : HEnv} (he : EnvAvoids U e) {o : Operand} {v : Val}
    (h : evalOp e o = some v) : v.Avoids U := by
  cases o with
  | var id => exact he id v h
  | imm bits value =>
    simp only [evalOp, Option.some.injEq] at h
    subst h
    trivial

theorem mapM_evalOp_avoids {U : Nat → Prop} {e : HEnv} (he : EnvAvoids U e) {os : List Operand} {vs : List Val}
    (h : os.mapM (evalOp e) = some vs) : ∀ v ∈ vs, v.Avoids U :=
  mapM_some_forall h fun _ _ _ hv => evalOp_avoids he hv

theorem EnvAvoids.bindVals {U : Nat → Prop} {structs : List (String × List Ty)} {e e' : HEnv}
    {dsts : List (Nat × Ty)} {vals : List Val} (he : EnvAvoids U e) (hv : ∀ v ∈ vals, v.Avoids U)
    (h : H.bindVals structs e dsts vals = some e') : EnvAvoids U e' := by
  unfold H.bindVals at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    have key : ∀ (l : List ((Nat × Ty) × Val)) (e0 : HEnv), EnvAvoids U e0 → (∀ p ∈ l, p.2.Avoids U) →
        EnvAvoids U (l.foldl (fun env (p : (Nat × Ty) × Val) => env.insert p.1.1 p.2) e0) := by
      intro l
      induction l with
      | nil => intro e0 h0 _; exact h0
      | cons p l ih =>
        intro e0 h0 hl
        refine ih _ (fun y w hy => ?_) fun q hq => hl q (List.mem_cons_of_mem _ hq)
        rw [Std.TreeMap.getElem?_insert] at hy
        split at hy
        · cases hy; exact hl p (List.mem_cons_self ..)
        · exact h0 y w hy
    exact key _ e he fun p hp => hv p.2 (List.of_mem_zip hp).2
  · cases h

/-- Entering a block from an environment that avoids `U` gives one that does. -/
theorem EnvAvoids.enter {U : Nat → Prop} {structs : List (String × List Ty)} {env env₁ : HEnv} {prev : Option Nat}
    {b : HBlock} (he : EnvAvoids U env) (h : H.enter structs env prev b = some env₁) : EnvAvoids U env₁ := by
  unfold H.enter at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vals, hv, hb⟩ := h
  refine he.bindVals ?_ hb
  refine mapM_some_forall hv fun phi _ v hphi => ?_
  simp only [Option.bind_eq_some_iff] at hphi
  obtain ⟨p, -, ⟨o, k⟩, -, hev⟩ := hphi
  exact evalOp_avoids he hev

theorem MemAvoids.alloc {U : Nat → Prop} {st : State} (h : MemAvoids U st) (k : BlockKind) (n a : Nat)
    (fresh : List UInt8) : MemAvoids U (st.alloc k n a fresh) := by
  intro b blk hb hu c hc
  rw [alloc_get?] at hb
  split at hb
  · simp only [Option.some.injEq] at hb
    subst hb
    simp only [List.mem_toArray, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial
  · exact h b blk hb hu c hc

theorem MemAvoids.allocObj {U : Nat → Prop} {st : State} (h : MemAvoids U st) (n a : Nat) (fresh : List UInt8) :
    MemAvoids U (st.allocObj n a fresh) := by
  intro b blk hb hu c hc
  rw [allocObj_get?] at hb
  split at hb
  · simp only [Option.some.injEq] at hb
    subst hb
    simp only [List.mem_toArray, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial
  · exact h b blk hb hu c hc

theorem MemAvoids.heapReq {U : Nat → Prop} {st : State} (h : MemAvoids U st) (k : Nat) :
    MemAvoids U { st with heapReq := k } :=
  fun b blk hb hu c hc => h b blk hb hu c hc

end Fe.Sonatina.H

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-! ## The identity outside `U` -/

open Classical in
/-- The identity on the blocks below `n` outside `U`. -/
noncomputable def Inj.keep (U : Nat → Prop) (n : Nat) : Inj where
  map b := if b < n ∧ ¬ U b then some b else none
  inj {b₁ b₂ b} h₁ h₂ := by
    split at h₁ <;> split at h₂ <;> simp_all

theorem Inj.keep_some {U : Nat → Prop} {n b b' : Nat} (h : (Inj.keep U n).map b = some b') :
    b < n ∧ ¬ U b ∧ b' = b := by
  simp only [Inj.keep] at h
  split at h
  · next hb => exact ⟨hb.1, hb.2, (Option.some.inj h).symm⟩
  · cases h

theorem Inj.keep_of {U : Nat → Prop} {n b : Nat} (hb : b < n) (hu : ¬ U b) : (Inj.keep U n).map b = some b := by
  simp only [Inj.keep]
  rw [ite_eq_left ⟨hb, hu⟩]

theorem Inj.keep_none {U : Nat → Prop} {n b : Nat} (hu : U b) : (Inj.keep U n).map b = none := by
  cases h : (Inj.keep U n).map b with
  | none => rfl
  | some b' => exact absurd hu (Inj.keep_some h).2.1

/-- The world of a frame: `Inj.keep U n`, both watermarks `n`, nothing frozen. -/
noncomputable def InjW.keep (U : Nat → Prop) (n : Nat) : InjW := ⟨Inj.keep U n, n, n, fun _ => none⟩

/-! ## Related to itself -/

mutual
/-- A value related to any at an injection that maps no block of `U` avoids `U`. -/
theorem ValRel.avoids {U : Nat → Prop} {ρ : Inj} (hρ : ∀ {b b' : Nat}, ρ.map b = some b' → ¬ U b) :
    ∀ {v v' : H.Val}, ValRel ρ v v' → v.Avoids U
  | .int .., _, .int => trivial
  | .ptr .., _, .ptr h => hρ h
  | .agg _, _, .agg h => ValsRel.avoidsAll hρ h
  | .cref .., _, .cref => trivial

theorem ValsRel.avoidsAll {U : Nat → Prop} {ρ : Inj} (hρ : ∀ {b b' : Nat}, ρ.map b = some b' → ¬ U b) :
    ∀ {vs vs' : List H.Val}, ValsRel ρ vs vs' → H.Val.AvoidsAll U vs
  | [], _, .nil => trivial
  | _ :: _, _, .cons h hs => ⟨ValRel.avoids hρ h, ValsRel.avoidsAll hρ hs⟩
end

theorem MByteRel.avoids {U : Nat → Prop} {ρ : Inj} (hρ : ∀ {b b' : Nat}, ρ.map b = some b' → ¬ U b) :
    ∀ {c c' : H.MByte}, MByteRel ρ c c' → c.Avoids U
  | _, _, .byte => trivial
  | _, _, .frag h => hρ h
  | _, _, .unw => trivial
  | _, _, .poison => trivial

theorem keep_avoids {U : Nat → Prop} {n : Nat} {b b' : Nat} (h : (Inj.keep U n).map b = some b') : ¬ U b :=
  (Inj.keep_some h).2.1

mutual
/-- A valid value that avoids `U` is related to itself at `Inj.keep U n`. -/
theorem avoids_rel {U : Nat → Prop} {n : Nat} :
    ∀ {v : H.Val}, v.Valid n → v.Avoids U → ValRel (Inj.keep U n) v v
  | .int .., _, _ => .int
  | .ptr .., hv, ha => .ptr (Inj.keep_of hv ha)
  | .agg _, hv, ha => .agg (avoidsAll_rel hv ha)
  | .cref .., _, _ => .cref

theorem avoidsAll_rel {U : Nat → Prop} {n : Nat} :
    ∀ {vs : List H.Val}, H.Val.ValidAll n vs → H.Val.AvoidsAll U vs → ValsRel (Inj.keep U n) vs vs
  | [], _, _ => .nil
  | _ :: _, ⟨hv, hvs⟩, ⟨ha, has⟩ => .cons (avoids_rel hv ha) (avoidsAll_rel hvs has)
end

theorem mbyte_avoids_rel {U : Nat → Prop} {n : Nat} {c : H.MByte} (hv : c.Valid n) (ha : c.Avoids U) :
    MByteRel (Inj.keep U n) c c := by
  cases c with
  | byte => exact .byte
  | frag b o i => exact .frag (Inj.keep_of hv ha)
  | unw => exact .unw
  | poison => exact .poison

theorem envAvoids_rel {U : Nat → Prop} {n : Nat} {e : H.HEnv} (he : EnvValid n e) (ha : EnvAvoids U e) :
    EnvRel (Inj.keep U n) e e :=
  fun k v hk => ⟨v, hk, avoids_rel (he k v hk) (ha k v hk)⟩

/-- Valid memory that avoids `U` is related to itself at `InjW.keep U` of its block count. -/
theorem StRelW.keep {U : Nat → Prop} {st : H.State} (hm : MemValid st) (ha : MemAvoids U st) :
    StRelW (InjW.keep U st.blocks.size) st st where
  base := {
    world := rfl
    heapReq := rfl
    blocks := fun {b' b} h => by
      obtain ⟨hb, hu, rfl⟩ := Inj.keep_some h
      have hblk := Array.getElem?_eq_getElem hb
      refine ⟨_, _, hblk, hblk, ⟨rfl, rfl, rfl, fun i h' _ => ?_⟩⟩
      have hc := Array.getElem_mem h'
      exact mbyte_avoids_rel (hm _ _ hblk _ hc) (ha _ _ hblk hu _ hc) }
  nL_le := Nat.le_refl _
  nR_le := Nat.le_refl _
  priv_ok h := by cases h

/-- Memory related to itself at `Inj.keep U n`, with at most `n` blocks, avoids `U`. -/
theorem memAvoids_of_rel {U : Nat → Prop} {n : Nat} {st : H.State} (hs : StRel (Inj.keep U n) st st)
    (hn : st.blocks.size ≤ n) : MemAvoids U st := by
  intro b blk hb hu c hc
  have hbn : b < st.blocks.size := by
    by_contra h
    rw [Array.getElem?_eq_none (by omega)] at hb
    cases hb
  obtain ⟨blk₁, blk₂, h₁, h₂, hr⟩ := hs.blocks (Inj.keep_of (Nat.lt_of_lt_of_le hbn hn) hu)
  rw [hb] at h₁ h₂
  cases h₁
  cases h₂
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hc
  exact MByteRel.avoids keep_avoids (hr.bytes i hi hi)

/-! ## A statement and a call -/

/-- What a call that returns keeps of the blocks its arguments and memory do not reach: for every set `U` of blocks of `st`
    that no argument and no cell of a block outside `U` points into, the blocks of `U` are in `st'` as they were in `st`, and
    no result and no cell of a block outside `U` points into `U`. -/
def FrameAt (vs : List H.Val) (st : H.State) (rs : List H.Val) (st' : H.State) : Prop :=
  ∀ U : Nat → Prop, (∀ b, U b → b < st.blocks.size) → (∀ v ∈ vs, v.Avoids U) → MemAvoids U st →
    (∀ b, U b → st'.blocks[b]? = st.blocks[b]?) ∧ (∀ v ∈ rs, v.Avoids U) ∧ MemAvoids U st'

section run

variable {c : H.Ctx} {I : ExecutionEnv}

/-- A statement that goes on, from a valid environment and valid memory that avoid the existing blocks `U`, keeps the blocks
    of `U` and gives values and memory that avoid `U`: an allocation makes a block outside `U`, every other statement is
    related to itself at `InjW.keep U` (`stepInst_relW`, `stepInst_preserves_unmapped`). -/
theorem HStep.frame {U : Nat → Prop} {env : H.HEnv} {st st' : H.State} {s : H.HStmt} {vals : List H.Val}
    (h : HStep c I env st s (.ok vals st')) (hU : ∀ b, U b → b < st.blocks.size) (he : EnvValid st.blocks.size env)
    (hm : MemValid st) (hea : EnvAvoids U env) (hma : MemAvoids U st) :
    (∀ v ∈ vals, v.Avoids U) ∧ MemAvoids U st' ∧ ∀ b, U b → st'.blocks[b]? = st.blocks[b]? := by
  have hfresh : ¬ U st.blocks.size := fun hu => Nat.lt_irrefl _ (hU _ hu)
  cases h with
  | ok h =>
    have hs := StRelW.keep hm hma
    have hr := envAvoids_rel he hea
    have key := stepInst_relW c I hs hr s.inst
    rw [h] at key
    obtain ⟨hv, hs₁⟩ := key
    obtain ⟨hsz, hk⟩ := stepInst_preserves_unmapped c I hs hr h
    exact ⟨Val.AvoidsAll.iff.mp (ValsRel.avoidsAll keep_avoids (ValsRel.ofForall₂ hv)),
      memAvoids_of_rel hs₁.base (Nat.le_of_eq hsz), fun b hu => hk b (Inj.keep_none hu)⟩
  | alloca hs hn ha hf =>
    refine ⟨?_, hma.alloc _ _ _ _, fun b hu => alloc_get?_lt _ _ _ _ _ (hU b hu)⟩
    simp only [List.mem_singleton, forall_eq]
    exact hfresh
  | objAlloc hs hn ha hf =>
    refine ⟨?_, hma.allocObj _ _ _, fun b hu => allocObj_get?_lt _ _ _ _ (hU b hu)⟩
    simp only [List.mem_singleton, forall_eq]
    exact hfresh
  | malloc hs hv hsc hbud ha hf =>
    refine ⟨?_, (hma.alloc _ _ _ _).heapReq _, fun b hu => alloc_get?_lt _ _ _ _ _ (hU b hu)⟩
    simp only [List.mem_singleton, forall_eq]
    exact hfresh

/-- A terminator that returns, from a valid environment and valid memory that avoid `U`, returns values that avoid `U`. -/
theorem stepTerm_ret_avoids {U : Nat → Prop} {env : H.HEnv} {st : H.State} {t : H.HTerm} {vs : List H.Val}
    (he : EnvValid st.blocks.size env) (hm : MemValid st) (hea : EnvAvoids U env) (hma : MemAvoids U st)
    (h : H.stepTerm I env st t = .ret vs) : ∀ v ∈ vs, v.Avoids U := by
  have key := stepTerm_rel I (StRelW.keep hm hma).base (envAvoids_rel he hea) t
  rw [h] at key
  exact Val.AvoidsAll.iff.mp (ValsRel.avoidsAll keep_avoids (ValsRel.ofForall₂ key))

end run

end Fe.Sonatina.Cfg
