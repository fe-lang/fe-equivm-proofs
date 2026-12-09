import Fe.Sonatina.Cfg.FrameRun
import Fe.Sonatina.Cfg.InjWFrame2

/-!
# What a statement keeps of the blocks its operands cannot reach

`FrameRun.lean` frames a call (`FrameAt`) and a statement whose whole environment avoids a set `U` of blocks (`HStep.frame`).
Here are the pieces for the private roots of `load_store` (`LsFacts.PrivInv`), where only some values avoid `U` and every cell
of memory does (`MemAvoidsAll`):

* a statement whose own operands avoid `U` gives values that avoid `U`, keeps the blocks of `U`, and keeps the cells of the
  other blocks avoiding `U` (`HStep.frame_ops`: an instruction reads only its operands, `pullEnv`);
* a load from a memory whose cells all avoid `U` gives a value that avoids `U`, wherever it loads from (`State.load_avoids`,
  `State.loadTy_avoids`, `State.loadV_avoids`);
* a write of cells that avoid `U` keeps every cell avoiding `U` (`MemAvoidsAll.write`): the cells of a stored value that
  avoids `U` (`Val.cells_avoids`), plain bytes, and cells copied out of such a memory (`MByte.Avoids.init`).
-/

namespace Fe.Sonatina.H

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- No cell of any block points into a block of `U`. -/
def MemAvoidsAll (U : Nat → Prop) (st : State) : Prop :=
  ∀ (b : Nat) (blk : MemBlock), st.blocks[b]? = some blk → ∀ c ∈ blk.bytes, c.Avoids U

theorem MemAvoidsAll.memAvoids {U : Nat → Prop} {st : State} (h : MemAvoidsAll U st) : MemAvoids U st :=
  fun b blk hb _ => h b blk hb

/-! ## Changing the set -/

theorem MByte.Avoids.mono {U V : Nat → Prop} {n : Nat} (hVU : ∀ b, V b → U b ∨ n ≤ b) {c : MByte} (hv : c.Valid n)
    (h : c.Avoids U) : c.Avoids V := by
  cases c with
  | frag b _ _ =>
    intro hb
    rcases hVU b hb with hu | hn
    · exact h hu
    · exact absurd hv (by simp only [MByte.Valid]; omega)
  | _ => trivial

mutual
/-- A valid value that avoids `U` avoids every set of blocks inside `U` and the blocks from `n` on. -/
theorem Val.Avoids.mono {U V : Nat → Prop} {n : Nat} (hVU : ∀ b, V b → U b ∨ n ≤ b) :
    ∀ {v : Val}, v.Valid n → v.Avoids U → v.Avoids V
  | .int .., _, _ => trivial
  | .ptr b _, hv, h => fun hb => by
    rcases hVU b hb with hu | hn
    · exact h hu
    · exact absurd hv (by simp only [Val.Valid]; omega)
  | .agg _, hv, h => Val.AvoidsAll.mono hVU hv h
  | .cref .., _, _ => trivial

theorem Val.AvoidsAll.mono {U V : Nat → Prop} {n : Nat} (hVU : ∀ b, V b → U b ∨ n ≤ b) :
    ∀ {vs : List Val}, Val.ValidAll n vs → Val.AvoidsAll U vs → Val.AvoidsAll V vs
  | [], _, _ => trivial
  | _ :: _, ⟨hv₁, hv₂⟩, ⟨h₁, h₂⟩ => ⟨Val.Avoids.mono hVU hv₁ h₁, Val.AvoidsAll.mono hVU hv₂ h₂⟩
end

theorem MByte.Avoids.sub {U V : Nat → Prop} (hVU : ∀ b, V b → U b) {c : MByte} (h : c.Avoids U) : c.Avoids V := by
  cases c with
  | frag b _ _ => exact fun hb => h (hVU b hb)
  | _ => trivial

mutual
/-- A value that avoids `U` avoids every set of blocks inside `U`. -/
theorem Val.Avoids.sub {U V : Nat → Prop} (hVU : ∀ b, V b → U b) : ∀ {v : Val}, v.Avoids U → v.Avoids V
  | .int .., _ => trivial
  | .ptr b _, h => fun hb => h (hVU b hb)
  | .agg _, h => Val.AvoidsAll.sub hVU h
  | .cref .., _ => trivial

theorem Val.AvoidsAll.sub {U V : Nat → Prop} (hVU : ∀ b, V b → U b) :
    ∀ {vs : List Val}, Val.AvoidsAll U vs → Val.AvoidsAll V vs
  | [], _ => trivial
  | _ :: _, ⟨h₁, h₂⟩ => ⟨Val.Avoids.sub hVU h₁, Val.AvoidsAll.sub hVU h₂⟩
end

theorem MByte.avoids_of_none {U : Nat → Prop} (hU : ∀ b, ¬ U b) (c : MByte) : c.Avoids U := by
  cases c with
  | frag b _ _ => exact hU b
  | _ => trivial

mutual
/-- Every value avoids the empty set of blocks. -/
theorem Val.avoids_of_none {U : Nat → Prop} (hU : ∀ b, ¬ U b) : ∀ v : Val, v.Avoids U
  | .int .. => trivial
  | .ptr b _ => hU b
  | .agg fs => Val.avoidsAll_of_none hU fs
  | .cref .. => trivial

theorem Val.avoidsAll_of_none {U : Nat → Prop} (hU : ∀ b, ¬ U b) : ∀ vs : List Val, Val.AvoidsAll U vs
  | [] => trivial
  | v :: vs => ⟨Val.avoids_of_none hU v, Val.avoidsAll_of_none hU vs⟩
end

theorem MemAvoidsAll.mono {U V : Nat → Prop} {st : State} (hm : MemValid st)
    (hVU : ∀ b, V b → U b ∨ st.blocks.size ≤ b) (h : MemAvoidsAll U st) : MemAvoidsAll V st :=
  fun b blk hb c hc => MByte.Avoids.mono hVU (hm b blk hb c hc) (h b blk hb c hc)

/-! ## Allocations -/

theorem MemAvoidsAll.alloc {U : Nat → Prop} {st : State} (h : MemAvoidsAll U st) (k : BlockKind) (n a : Nat)
    (fresh : List UInt8) : MemAvoidsAll U (st.alloc k n a fresh) := by
  intro b blk hb c hc
  rw [alloc_get?] at hb
  split at hb
  · simp only [Option.some.injEq] at hb
    subst hb
    simp only [List.mem_toArray, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial
  · exact h b blk hb c hc

theorem MemAvoidsAll.allocObj {U : Nat → Prop} {st : State} (h : MemAvoidsAll U st) (n a : Nat) (fresh : List UInt8) :
    MemAvoidsAll U (st.allocObj n a fresh) := by
  intro b blk hb c hc
  rw [allocObj_get?] at hb
  split at hb
  · simp only [Option.some.injEq] at hb
    subst hb
    simp only [List.mem_toArray, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial
  · exact h b blk hb c hc

/-! ## Writes -/

theorem MByte.Avoids.init {U : Nat → Prop} {c : MByte} (h : c.Avoids U) : c.init.Avoids U := by
  cases c <;> simp_all [MByte.init, MByte.Avoids]

mutual
/-- The cells a value that avoids `U` is stored as avoid `U`. -/
theorem Val.cells_avoids {U : Nat → Prop} : ∀ v : Val, v.Avoids U → ∀ c ∈ v.cells, c.Avoids U
  | .int _ x, _ => by
    intro c hc
    simp only [Val.cells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    trivial
  | .ptr b o, h => by
    intro c hc
    simp only [Val.cells, List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    exact h
  | .agg fs, h => Val.cellsAll_avoids fs h
  | .cref .., _ => by simp [Val.cells]

theorem Val.cellsAll_avoids {U : Nat → Prop} : ∀ vs : List Val, Val.AvoidsAll U vs → ∀ c ∈ Val.cellsAll vs, c.Avoids U
  | [], _ => by simp [Val.cellsAll]
  | v :: vs, ⟨h1, h2⟩ => by
    intro c hc
    simp only [Val.cellsAll, List.mem_append] at hc
    rcases hc with hc | hc
    · exact Val.cells_avoids v h1 c hc
    · exact Val.cellsAll_avoids vs h2 c hc
end

theorem mem_foldl_set_avoids {U : Nat → Prop} (o : Nat) (cs : List MByte) (hcs : ∀ c ∈ cs, c.Avoids U) :
    ∀ (k : Nat) (arr : Array MByte), (∀ c ∈ arr, c.Avoids U) →
      ∀ c ∈ (cs.zipIdx k).foldl (fun a (x, j) => a.set! (o + j) x) arr, c.Avoids U := by
  induction cs with
  | nil => intro k arr harr c hc; exact harr c hc
  | cons x cs ih =>
    intro k arr harr c hc
    rw [List.zipIdx_cons, List.foldl_cons] at hc
    refine ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) (k + 1) _ ?_ c hc
    intro d hd
    have := Array.mem_or_eq_of_mem_setIfInBounds (by simpa using hd : d ∈ arr.setIfInBounds (o + k) x)
    rcases this with hd | rfl
    · exact harr d hd
    · exact hcs _ (List.mem_cons_self ..)

/-- A write of cells that avoid `U` keeps every cell avoiding `U`. -/
theorem MemAvoidsAll.write {U : Nat → Prop} {st : State} (h : MemAvoidsAll U st) (r : Range) {cs : List MByte}
    (hcs : ∀ c ∈ cs, c.Avoids U) : MemAvoidsAll U (st.write r cs) := by
  cases r with
  | empty => exact h
  | «at» b o =>
    intro b' blk hb c hc
    rw [write_blocks_get?] at hb
    cases hb' : st.blocks[b']? with
    | none => rw [hb'] at hb; cases hb
    | some blk0 =>
      rw [hb'] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      split at hb
      · subst hb
        exact mem_foldl_set_avoids o cs hcs 0 blk0.bytes (h b' blk0 hb') c hc
      · subst hb
        exact h b' blk0 hb' c hc

/-! ## Loads -/

theorem MemAvoidsAll.cellsAt {U : Nat → Prop} {st : State} (h : MemAvoidsAll U st) (b o len : Nat) :
    ∀ c ∈ st.cellsAt b o len, c.Avoids U := by
  intro c hc
  unfold State.cellsAt at hc
  cases hb : st.blocks[b]? with
  | none => rw [hb] at hc; simp at hc
  | some blk =>
    rw [hb] at hc
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨i, -, rfl⟩ := hc
    by_cases hi : o + i < blk.bytes.size
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      exact h b blk hb _ (Array.getElem_mem hi)
    · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
      trivial

theorem MemAvoidsAll.cells {U : Nat → Prop} {st : State} (h : MemAvoidsAll U st) (r : Range) (len : Nat) :
    ∀ c ∈ st.cells r len, c.Avoids U := by
  cases r with
  | empty => simp [State.cells]
  | «at» b o => exact h.cellsAt b o len

/-- The pointer a run of fragments is avoids `U`, if its cells do. -/
theorem fragsOf_avoids {U : Nat → Prop} {cs : List MByte} (h : ∀ c ∈ cs, c.Avoids U) {b o : Nat}
    (hf : fragsOf cs = some (b, o)) : ¬ U b := by
  unfold fragsOf at hf
  match cs, hf, h with
  | .frag b' o' i :: rest, hf, h =>
    simp only at hf
    split at hf
    · simp only [Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact h _ (List.mem_cons_self ..)
    · cases hf
  | .byte _ :: _, hf, _ => cases hf
  | .unw _ :: _, hf, _ => cases hf
  | .poison :: _, hf, _ => cases hf
  | [], hf, _ => cases hf

theorem State.load_avoids {U : Nat → Prop} {st : State} (h : MemAvoidsAll U st) {b o : Nat} {ty : Ty} {v : Val}
    (hl : st.load b o ty = some v) : v.Avoids U := by
  have hcs := h.cellsAt b o 32
  unfold State.load at hl
  generalize st.cellsAt b o 32 = cs at hl hcs
  simp only at hl
  cases hm : cs.mapM (fun c : MByte => c.val? st.addrOf) with
  | none => rw [hm] at hl; cases hl
  | some bs =>
    rw [hm] at hl
    simp only at hl
    cases hf : fragsOf cs with
    | none =>
      rw [hf] at hl
      split at hl <;> first
        | (split at hl <;> simp_all <;> (subst hl; trivial))
        | (simp_all <;> (subst hl; trivial))
    | some bo =>
      obtain ⟨b', o'⟩ := bo
      rw [hf] at hl
      have hb' := fragsOf_avoids hcs hf
      split at hl <;> first
        | (split at hl <;> simp_all <;> (subst hl; first | trivial | exact hb'))
        | (simp_all <;> (subst hl; first | trivial | exact hb'))

/-- The fields a fold of loads collects avoid `U` if each load's value does. -/
theorem foldlM_load_avoids {U : Nat → Prop} {tys : List Ty} {g : Nat → Ty → Option (Val × Nat)} {o : Nat}
    (hg : ∀ o' t v m, g o' t = some (v, m) → v.Avoids U) {a : List Val × Nat}
    (h : tys.foldlM (fun (acc : List Val × Nat) t =>
      (g (o + acc.2) t).bind fun x => some (acc.1 ++ [x.1], acc.2 + x.2)) ([], 0) = some a) :
    Val.AvoidsAll U a.1 := by
  rw [Val.AvoidsAll.iff]
  refine foldlM_inv (P := fun acc : List Val × Nat => ∀ x ∈ acc.1, x.Avoids U) _ ([], 0) ?_
    (by simp) a h
  intro acc t' t _ hacc hgt
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hgt
  obtain ⟨p, hp, rfl⟩ := hgt
  intro x hx
  simp only [List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact hacc x hx
  · exact hg _ t' p.1 p.2 (by simpa using hp)

theorem State.loadTy_avoids {U : Nat → Prop} {st : State} (hm : MemAvoidsAll U st) (structs : List (String × List Ty))
    (b : Nat) : ∀ (fuel o : Nat) (ty : Ty) (v : Val) (k : Nat), st.loadTy structs b fuel o ty = some (v, k) →
      v.Avoids U := by
  intro fuel
  induction fuel with
  | zero =>
    intro o ty v k h
    cases ty <;> simp [State.loadTy] at h <;> exact State.load_avoids hm h.1
  | succ fuel ih =>
    intro o ty v k h
    cases ty with
    | int bits | ptr p | objRef p =>
      all_goals (simp [State.loadTy] at h; exact State.load_avoids hm h.1)
    | _ =>
      all_goals
        simp only [State.loadTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨tys, -, a, hf, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact foldlM_load_avoids (fun o' t v m hv => ih o' t v m hv) hf

theorem State.loadV_avoids {U : Nat → Prop} {st : State} (hm : MemAvoidsAll U st) (structs : List (String × List Ty))
    (b : Nat) : ∀ (fuel o : Nat) (ty : Ty) (v : Val) (k : Nat), st.loadV structs b fuel o ty = some (v, k) →
      v.Avoids U := by
  intro fuel
  induction fuel with
  | zero =>
    intro o ty v k h
    cases ty <;> simp [State.loadV] at h <;> exact State.load_avoids hm h.2.1
  | succ fuel ih =>
    intro o ty v k h
    cases ty with
    | int bits | ptr p | objRef p =>
      all_goals (simp [State.loadV] at h; exact State.load_avoids hm h.2.1)
    | enum name =>
      simp only [State.loadV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨⟨tb, vs⟩, he, a1, ha1, h2⟩ := h
      have hta : a1.1.Avoids U := by
        split at ha1
        · simp only [Option.map_eq_some_iff] at ha1
          obtain ⟨t', ht', rfl⟩ := ha1
          exact State.load_avoids hm ht'
        · cases ha1
      split at h2
      · split at h2
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at h2
          obtain ⟨tys, -, ⟨fs, m⟩, hf, n', -, he'⟩ := h2
          simp only [Prod.mk.injEq] at he'
          obtain ⟨rfl, -⟩ := he'
          have := foldlM_load_avoids (fun o' t v m hv => ih o' t v m hv) hf
          exact ⟨hta, this, trivial⟩
        · cases h2
      · cases h2
    | _ =>
      all_goals
        simp only [State.loadV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨tys, -, a, hf, he⟩ := h
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact foldlM_load_avoids (fun o' t v m hv => ih o' t v m hv) hf

end Fe.Sonatina.H

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

variable {c : H.Ctx} {I : ExecutionEnv}

/-- `HStep.frame` with only the statement's own operands avoiding `U`, whatever else the environment holds: the instruction
    runs the same on the environment of its operands alone (`pullEnv`). -/
theorem HStep.frame_ops {U : Nat → Prop} {env : H.HEnv} {st st' : H.State} {s : H.HStmt} {vals : List H.Val}
    (h : HStep c I env st s (.ok vals st')) (hU : ∀ b, U b → b < st.blocks.size) (he : EnvValid st.blocks.size env)
    (hm : MemValid st) (hops : ∀ o ∈ s.inst.ops, ∀ v, H.evalOp env o = some v → v.Avoids U) (hma : MemAvoids U st) :
    (∀ v ∈ vals, v.Avoids U) ∧ MemAvoids U st' ∧ ∀ b, U b → st'.blocks[b]? = st.blocks[b]? := by
  have hfresh : ¬ U st.blocks.size := fun hu => Nat.lt_irrefl _ (hU _ hu)
  cases h with
  | ok hi =>
    let keys := s.inst.ops.flatMap Operand.ids
    have hkey : ∀ x ∈ keys, ∃ o ∈ s.inst.ops, o = .var x := by
      intro x hx
      obtain ⟨o, ho, hxo⟩ := List.mem_flatMap.mp hx
      cases o with
      | imm _ _ => simp [Operand.ids] at hxo
      | var y =>
        simp only [Operand.ids, List.mem_singleton] at hxo
        exact ⟨_, ho, by rw [hxo]⟩
    have hag : ∀ o ∈ s.inst.ops, H.evalOp (pullEnv keys (fun x => x) env) ((fun o => o) o) = H.evalOp env o := by
      intro o ho
      have h1 := evalOp_pull (keys := keys) (ren := fun x => x) (e := env) (o := o)
        (fun x hx => List.mem_flatMap.mpr ⟨o, ho, hx⟩)
      have h2 : renOp (fun x => x) o = o := by cases o <;> rfl
      rw [h2] at h1
      exact h1
    have heq := stepInst_mapOps c I st (fun o => o) s.inst hag
    rw [hinst_mapOps_id] at heq
    have hpv : EnvValid st.blocks.size (pullEnv keys (fun x => x) env) := by
      intro x v hx
      rw [pullEnv_get] at hx
      split at hx
      · exact he x v hx
      · cases hx
    have hpa : EnvAvoids U (pullEnv keys (fun x => x) env) := by
      intro x v hx
      rw [pullEnv_get] at hx
      split at hx
      · next hk =>
        obtain ⟨o, ho, rfl⟩ := hkey x hk
        exact hops _ ho v hx
      · cases hx
    exact HStep.frame (.ok (heq.trans hi)) hU hpv hm hpa hma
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

end Fe.Sonatina.Cfg
