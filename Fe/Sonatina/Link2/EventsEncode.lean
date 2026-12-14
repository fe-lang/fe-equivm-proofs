import Fe.Sonatina.Link2.EventsCheck

/-!
# Link 2 M4: Soundness of Event ABI payload encoding (`EventsEncode`)

Proves end-to-end simulation of the ABI encoding helper chain checked by `EventsCheck.lean`, reusing
M3's `Heap.lean` (`StRel.allocHeap`, `StRel.mstoreWord`) and `MappingSlotHelpers.lean`
(`newUninit_sound`, `memBufPtr_sound`, `step_define_*`, `steps_call_body_define`, etc.).
-/

namespace Fe.Link2.Events

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem Fe.Link2
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp IRes TRes
  ExecBody ExecBlocks ExecFunc BOut FOut MByte MemBlock align32 heapBudget)

/-! ## Section 0: Generic helpers for `simpleBody`, `uSingleBlock?`, `callArgsIs`, `projFieldIs`, and no-op `drop` -/

theorem unwrapViewTy_isSome {P : Program} {ty : TypeId}
    (h : (P.types[unwrapViewTy P ty]?).isSome = true) : (P.types[ty]?).isSome = true := by
  unfold unwrapViewTy at h
  cases ht : P.types[ty]? with
  | none => rw [ht] at h; simp [ht] at h
  | some _ => simp

theorem isPtrTy_unwrap_isSome {P : Program} {ty : TypeId}
    (h : isPtrTy P (unwrapViewTy P ty) = true) : (P.types[ty]?).isSome = true := by
  apply unwrapViewTy_isSome
  unfold isPtrTy at h
  cases ht : P.types[unwrapViewTy P ty]? <;> simp [ht] at h ⊢

theorem isIntTy_unwrap_isSome {P : Program} {ty : TypeId} {bits : Nat} {signed : Bool}
    (h : Fe.Link2.isIntTy P (unwrapViewTy P ty) bits signed = true) : (P.types[ty]?).isSome = true := by
  apply unwrapViewTy_isSome
  unfold Fe.Link2.isIntTy at h
  cases ht : P.types[unwrapViewTy P ty]? <;> simp [ht] at h ⊢

theorem isIntTy_spec {P : Program} {ty : TypeId} {bits : Nat} {signed : Bool}
    (h : Fe.Link2.isIntTy P ty bits signed = true) :
    ∃ ti, P.types[ty]? = some ti ∧ ti.kind = .int bits signed := by
  unfold Fe.Link2.isIntTy at h
  cases ht : P.types[ty]? with
  | none => simp [ht] at h
  | some ti => rw [ht] at h; exact ⟨ti, rfl, beq_iff_eq.mp h⟩

theorem array_eq_singleton {α : Type} {a : Array α} {x : α} (hsz : a.size = 1) (h0 : a[0]? = some x) :
    a = #[x] := by
  have hlen : a.toList.length = 1 := by simp [hsz]
  obtain ⟨y, hy⟩ := List.length_eq_one_iff.mp hlen
  have hy0 : a[0]? = some y := by rw [← Array.getElem?_toList, hy]; rfl
  rw [h0] at hy0; cases hy0
  have := congrArg Array.mk hy; simpa using this

theorem array_eq_pair {α : Type} {a : Array α} {x y : α} (hsz : a.size = 2)
    (h0 : a[0]? = some x) (h1 : a[1]? = some y) : a = #[x, y] := by
  cases hl : a.toList with
  | nil =>
    have hlen : a.toList.length = 2 := by simp [hsz]
    simp [hl] at hlen
  | cons a0 t1 =>
    cases t1 with
    | nil =>
      have hlen : a.toList.length = 2 := by simp [hsz]
      simp [hl] at hlen
    | cons a1 t2 =>
      cases t2 with
      | cons _ _ =>
        have hlen : a.toList.length = 2 := by simp [hsz]
        simp [hl] at hlen
      | nil =>
        have ha0 : a[0]? = some a0 := by rw [← Array.getElem?_toList, hl]; rfl
        have ha1 : a[1]? = some a1 := by rw [← Array.getElem?_toList, hl]; rfl
        rw [h0] at ha0; cases ha0
        rw [h1] at ha1; cases ha1
        have := congrArg Array.mk hl; simpa using this

theorem array_getElem?_bang {α : Type} [Inhabited α] {a : Array α} {i : Nat} (hi : i < a.size) :
    a[i]? = some a[i]! := by
  rw [Array.getElem?_eq_getElem hi]
  simp [hi]

theorem argVals_eq_0 {args : Array Fe.IR.Operand} (h : argVals args = []) : args = #[] := by
  unfold argVals at h
  cases hl : args.toList with
  | nil => have := congrArg Array.mk hl; simpa using this
  | cons _ _ => simp [hl] at h

theorem argVals_eq_1 {args : Array Fe.IR.Operand} {a0 : ValueId} (h : argVals args = [a0]) :
    ∃ u0, args = #[u0] ∧ u0.value = a0 := by
  unfold argVals at h
  cases hl : args.toList with
  | nil => simp [hl] at h
  | cons u0 rest =>
    cases rest with
    | cons _ _ => simp [hl] at h
    | nil =>
      simp [hl] at h
      exact ⟨u0, by have := congrArg Array.mk hl; simpa using this, h⟩

theorem argVals_eq_2 {args : Array Fe.IR.Operand} {a0 a1 : ValueId} (h : argVals args = [a0, a1]) :
    ∃ u0 u1, args = #[u0, u1] ∧ u0.value = a0 ∧ u1.value = a1 := by
  unfold argVals at h
  cases hl : args.toList with
  | nil => simp [hl] at h
  | cons u0 r1 =>
    cases r1 with
    | nil => simp [hl] at h
    | cons u1 r2 =>
      cases r2 with
      | cons _ _ => simp [hl] at h
      | nil =>
        simp [hl] at h
        exact ⟨u0, u1, by have := congrArg Array.mk hl; simpa using this, h.1, h.2⟩

theorem argVals_eq_3 {args : Array Fe.IR.Operand} {a0 a1 a2 : ValueId} (h : argVals args = [a0, a1, a2]) :
    ∃ u0 u1 u2, args = #[u0, u1, u2] ∧ u0.value = a0 ∧ u1.value = a1 ∧ u2.value = a2 := by
  unfold argVals at h
  cases hl : args.toList with
  | nil => simp [hl] at h
  | cons u0 r1 =>
    cases r1 with
    | nil => simp [hl] at h
    | cons u1 r2 =>
      cases r2 with
      | nil => simp [hl] at h
      | cons u2 r3 =>
        cases r3 with
        | cons _ _ => simp [hl] at h
        | nil =>
          simp [hl] at h
          exact ⟨u0, u1, u2, by have := congrArg Array.mk hl; simpa using this, h.1, h.2.1, h.2.2⟩

theorem argVals_eq_4 {args : Array Fe.IR.Operand} {a0 a1 a2 a3 : ValueId} (h : argVals args = [a0, a1, a2, a3]) :
    ∃ u0 u1 u2 u3, args = #[u0, u1, u2, u3] ∧ u0.value = a0 ∧ u1.value = a1 ∧ u2.value = a2 ∧ u3.value = a3 := by
  unfold argVals at h
  cases hl : args.toList with
  | nil => simp [hl] at h
  | cons u0 r1 =>
    cases r1 with
    | nil => simp [hl] at h
    | cons u1 r2 =>
      cases r2 with
      | nil => simp [hl] at h
      | cons u2 r3 =>
        cases r3 with
        | nil => simp [hl] at h
        | cons u3 r4 =>
          cases r4 with
          | cons _ _ => simp [hl] at h
          | nil =>
            simp [hl] at h
            exact ⟨u0, u1, u2, u3, by have := congrArg Array.mk hl; simpa using this,
              h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem callArgsIs_0 {args : Array Fe.IR.Operand} {effs : Array EffectArg}
    (h : callArgsIs args effs [] = true) : args = #[] ∧ effs = #[] := by
  unfold callArgsIs at h; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at h
  exact ⟨argVals_eq_0 h.2, h.1⟩

theorem callArgsIs_1 {args : Array Fe.IR.Operand} {effs : Array EffectArg} {a0 : ValueId}
    (h : callArgsIs args effs [a0] = true) : ∃ u0, args = #[u0] ∧ effs = #[] ∧ u0.value = a0 := by
  unfold callArgsIs at h; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨u0, hu, hv⟩ := argVals_eq_1 h.2
  exact ⟨u0, hu, h.1, hv⟩

theorem callArgsIs_2 {args : Array Fe.IR.Operand} {effs : Array EffectArg} {a0 a1 : ValueId}
    (h : callArgsIs args effs [a0, a1] = true) :
    ∃ u0 u1, args = #[u0, u1] ∧ effs = #[] ∧ u0.value = a0 ∧ u1.value = a1 := by
  unfold callArgsIs at h; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨u0, u1, hu, hv0, hv1⟩ := argVals_eq_2 h.2
  exact ⟨u0, u1, hu, h.1, hv0, hv1⟩

theorem callArgsIs_3 {args : Array Fe.IR.Operand} {effs : Array EffectArg} {a0 a1 a2 : ValueId}
    (h : callArgsIs args effs [a0, a1, a2] = true) :
    ∃ u0 u1 u2, args = #[u0, u1, u2] ∧ effs = #[] ∧ u0.value = a0 ∧ u1.value = a1 ∧ u2.value = a2 := by
  unfold callArgsIs at h; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨u0, u1, u2, hu, hv0, hv1, hv2⟩ := argVals_eq_3 h.2
  exact ⟨u0, u1, u2, hu, h.1, hv0, hv1, hv2⟩

theorem callArgsIs_4 {args : Array Fe.IR.Operand} {effs : Array EffectArg} {a0 a1 a2 a3 : ValueId}
    (h : callArgsIs args effs [a0, a1, a2, a3] = true) :
    ∃ u0 u1 u2 u3, args = #[u0, u1, u2, u3] ∧ effs = #[] ∧
      u0.value = a0 ∧ u1.value = a1 ∧ u2.value = a2 ∧ u3.value = a3 := by
  unfold callArgsIs at h; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨u0, u1, u2, u3, hu, hv0, hv1, hv2, hv3⟩ := argVals_eq_4 h.2
  exact ⟨u0, u1, u2, u3, hu, h.1, hv0, hv1, hv2, hv3⟩

theorem projFieldIs_eq {path : Array Step} {idx : Nat} (h : projFieldIs path idx = true) :
    path = #[.field idx] := by
  unfold projFieldIs at h
  cases hl : path.toList with
  | nil => simp [hl] at h
  | cons s rest =>
    cases rest with
    | cons _ _ => simp [hl] at h
    | nil =>
      cases s with
      | field j =>
        rw [hl] at h
        have hj : j = idx := by
          change ((j == idx) && true) = true at h
          exact beq_iff_eq.mp (by simpa using h)
        subst hj
        have := congrArg Array.mk hl; simpa using this
      | _ => rw [hl] at h; cases h

private theorem foldlM_indexed {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (xs : List α) (f : β → α → m β) (g : Nat → β → β) (P : β → Prop) (off : Nat)
    (hstep : ∀ (i : Nat) (x : α) (b : β), xs[i]? = some x → P b →
      f b x = pure (g (off + i) b) ∧ P (g (off + i) b))
    (b0 : β) (hp0 : P b0) :
    xs.foldlM f b0 = pure ((List.range xs.length).foldl (fun b i => g (off + i) b) b0) := by
  induction xs generalizing off b0 with
  | nil => simp
  | cons x rest ih =>
    have h0 := hstep 0 x b0 rfl hp0
    have hrest := ih (off + 1) (fun i y b hy hb => by
      have := hstep (i + 1) y b hy hb
      simpa [Nat.add_assoc, Nat.add_comm 1] using this) (g (off + 0) b0) h0.2
    simp only [List.foldlM_cons, h0.1, pure_bind, hrest, List.length_cons, List.range_succ_eq_map,
      List.foldl_cons, List.foldl_map]
    congr 1; congr 1
    funext b i
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem hblocks_step_body {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {prev : Option Nat}
    {id : Nat} {st : Fe.Sonatina.H.State} {o : FOut} {b : HBlock}
    (hb : f.block? id = some b) (hp : b.phis = []) (h : ExecBlocks S I f env prev id st o) :
    ∃ bo, ExecBody S I env b.body st bo ∧
      match bo with
      | .cont env₂ st₂ =>
        (∃ d, stepTerm I env₂ st₂ b.term = .goto d ∧ ExecBlocks S I f env₂ (some id) d st₂ o) ∨
        (∃ vals, stepTerm I env₂ st₂ b.term = .ret vals ∧ o = .ret vals st₂) ∨
        (∃ out, stepTerm I env₂ st₂ b.term = .halt out ∧ o = .halt out)
      | .halt out => o = .halt out := by
  rcases hblocks_step_noPhis hb hp h with
    ⟨env₂, st₂, d, hbd, ht, hnx⟩ | ⟨env₂, st₂, vals, hbd, ht, ho⟩ |
    ⟨env₂, st₂, out, hbd, ht, ho⟩ | ⟨out, hbd, ho⟩
  · exact ⟨.cont env₂ st₂, hbd, .inl ⟨d, ht, hnx⟩⟩
  · exact ⟨.cont env₂ st₂, hbd, .inr (.inl ⟨vals, ht, ho⟩)⟩
  · exact ⟨.cont env₂ st₂, hbd, .inr (.inr ⟨out, ht, ho⟩)⟩
  · exact ⟨.halt out, hbd, ho⟩

theorem uSingleBlock_exec {S : HSection} {I : ExecutionEnv} {gU : String}
    {params : List (Nat × Fe.Sonatina.Ty)} {b1 : HBlock}
    {vs : List Fe.Sonatina.H.Val} {st : Fe.Sonatina.H.State} {o : FOut}
    (hu : uSingleBlock? S.module gU = some (params, b1))
    (hrun : ExecFunc S I gU vs st o) :
    ∃ f env0, S.module.func? gU = some f ∧ f.params = params ∧
      (params.map (·.1) ++ b1.body.flatMap (fun s => s.dsts.map (·.1))).Nodup ∧
      f.block? b1.id = some b1 ∧ b1.phis = [] ∧
      bindVals S.module.structs {} params vs = some env0 ∧
      ExecBlocks S I f env0 (some (f.blocks.head?.getD default).id) b1.id st o := by
  unfold uSingleBlock? at hu
  cases hf : S.module.func? gU with
  | none => rw [hf] at hu; cases hu
  | some f =>
    rw [hf] at hu
    change (do
      let b0 ← f.blocks.head?
      if !b0.phis.isEmpty || !b0.body.isEmpty then none
      match b0.term with
      | .base (.jump bid) =>
        let b1 ← f.block? bid
        if !b1.phis.isEmpty then none
        if !(f.params.map (·.1) ++ f.blocks.flatMap (fun blk => blk.body.flatMap (fun s => s.dsts.map (·.1)))).Nodup then none
        pure (f.params, b1)
      | _ => none) = some (params, b1) at hu
    cases hb0 : f.blocks.head? with
    | none => rw [hb0] at hu; cases hu
    | some b0 =>
      rw [hb0] at hu
      change (if !b0.phis.isEmpty || !b0.body.isEmpty then none
        else match b0.term with
          | .base (.jump bid) => do
            let b1 ← f.block? bid
            if !b1.phis.isEmpty then none
            if !(f.params.map (·.1) ++ f.blocks.flatMap (fun blk => blk.body.flatMap (fun s => s.dsts.map (·.1)))).Nodup then none
            pure (f.params, b1)
          | _ => none) = some (params, b1) at hu
      split at hu; · cases hu
      next hne0 =>
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hne0
      split at hu; swap; · cases hu
      rename_i bid ht0
      cases hb1 : f.block? bid with
      | none => rw [hb1] at hu; cases hu
      | some b1' =>
        rw [hb1] at hu
        change (if !b1'.phis.isEmpty then none
          else if !(f.params.map (·.1) ++ f.blocks.flatMap (fun blk => blk.body.flatMap (fun s => s.dsts.map (·.1)))).Nodup then none
          else some (f.params, b1')) = some (params, b1) at hu
        split at hu; · cases hu
        next hne1 =>
        split at hu; · cases hu
        next hnodup =>
        cases hu
        have hid : b1.id = bid := by
          unfold HFunc.block? at hb1; simpa using List.find?_some hb1
        have hndAll : (f.params.map (·.1) ++ f.blocks.flatMap (fun blk => blk.body.flatMap (fun s => s.dsts.map (·.1)))).Nodup := by
          by_contra hc; exact hnodup (by simp [hc])
        have hb1Mem : b1 ∈ f.blocks := by
          unfold HFunc.block? at hb1; exact List.mem_of_find?_eq_some hb1
        have hnd' : (f.params.map (·.1) ++ b1.body.flatMap (fun s => s.dsts.map (·.1))).Nodup :=
          hndAll.sublist (List.Sublist.append (List.Sublist.refl _) (by
            obtain ⟨l1, l2, hl⟩ := List.append_of_mem hb1Mem
            rw [hl, List.flatMap_append, List.flatMap_cons]
            exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)))
        have hph1 : b1.phis = [] := List.isEmpty_iff.mp (by by_contra hc; exact hne1 (by simp [hc]))
        cases hrun with
        | mk hf' hb0' hbind hblks =>
          rw [hf] at hf'; cases hf'
          rw [hb0] at hb0'; cases hb0'
          have hb0Look := hblock_head_eq hb0
          have hph0 : b0.phis = [] := List.isEmpty_iff.mp hne0.1
          have hbd0 : b0.body = [] := List.isEmpty_iff.mp hne0.2
          obtain ⟨bo0, hbody0, hres0⟩ := hblocks_step_body hb0Look hph0 hblks
          rw [hbd0] at hbody0; have hcont := hbody_nil_eq hbody0; subst hcont
          rcases hres0 with ⟨tgt, ht, hnext⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
          · rw [ht0] at ht; simp [stepTerm] at ht; subst ht
            exact ⟨f, _, rfl, rfl, hnd', hid ▸ hb1, hph1, hbind, by simpa [hb0, hid] using hnext⟩
          · rw [ht0] at ht; simp [stepTerm] at ht
          · rw [ht0] at ht; simp [stepTerm] at ht

/-- `uSingleBlock?` guarantees that all parameter IDs and all instruction result IDs across
    every block of `f` are pairwise distinct (global SSA disjointness). -/
theorem uSingleBlock_nodupAll {U : HModule} {gU : String}
    {params : List (Nat × Fe.Sonatina.Ty)} {b1 : HBlock} {f : HFunc}
    (hu : uSingleBlock? U gU = some (params, b1)) (hf : U.func? gU = some f) :
    (params.map (·.1) ++ f.blocks.flatMap (fun blk => blk.body.flatMap (fun s => s.dsts.map (·.1)))).Nodup := by
  unfold uSingleBlock? at hu
  rw [hf] at hu
  simp only [Option.bind_eq_bind, Option.bind_some] at hu
  cases hb0 : f.blocks.head? with
  | none => simp [hb0] at hu
  | some b0 =>
    rw [hb0] at hu
    change (if !b0.phis.isEmpty || !b0.body.isEmpty then none
      else match b0.term with
        | .base (.jump bid) => do
          let b1 ← f.block? bid
          if !b1.phis.isEmpty then none
          if !(f.params.map (·.1) ++ f.blocks.flatMap (fun blk => blk.body.flatMap (fun s => s.dsts.map (·.1)))).Nodup then none
          pure (f.params, b1)
        | _ => none) = some (params, b1) at hu
    split at hu; · cases hu
    split at hu; swap; · cases hu
    rename_i bid _
    cases hb1 : f.block? bid with
    | none => rw [hb1] at hu; cases hu
    | some b1' =>
      rw [hb1] at hu
      change (if !b1'.phis.isEmpty then none
        else if !(f.params.map (·.1) ++ f.blocks.flatMap (fun blk => blk.body.flatMap (fun s => s.dsts.map (·.1)))).Nodup then none
        else some (f.params, b1')) = some (params, b1) at hu
      split at hu; · cases hu
      split at hu; · cases hu
      next hnodup =>
      cases hu
      by_contra hc; exact hnodup (by simp [hc])

theorem idWordU_sound {S : HSection} {I : ExecutionEnv} {gU : String} {v : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : idWordUOk S.module gU = true)
    (hrun : ExecFunc S I gU [v] st o) :
    o = .ret [v] st := by
  unfold idWordUOk at hok
  split at hok; swap; · cases hok
  rename_i v0 b1 hu
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨hbd, htm⟩ := hok
  split at htm; swap; · cases htm
  rename_i r hterm
  have hr : r = v0 := beq_iff_eq.mp htm
  subst r
  obtain ⟨f, env0, _, _, _, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hu hrun
  have henv0 := bindVals_empty_one hbind
  subst henv0
  obtain ⟨bo, hbody, hres⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbd] at hbody
  have hcont := hbody_nil_eq hbody; subst hcont
  have hev : evalOp ((∅ : HEnv).insert v0 v) (.var v0) = some v := by
    simp [evalOp]
  rcases hres with ⟨_, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨_, ht, _⟩
  · rw [hterm] at ht; simp [stepTerm, hev] at ht
  · rw [hterm] at ht; simp [stepTerm, hev] at ht; subst ht; exact ho
  · rw [hterm] at ht; simp [stepTerm, hev] at ht

theorem constZeroWordU_sound {S : HSection} {I : ExecutionEnv} {gU : String} {v : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : constZeroWordUOk S.module gU = true)
    (hrun : ExecFunc S I gU [v] st o) :
    o = .ret [.int 256 0] st := by
  unfold constZeroWordUOk at hok
  cases hf : S.module.func? gU with
  | none => simp [hf] at hok
  | some f =>
    rw [hf] at hok; dsimp only at hok
    cases hps : f.params with
    | nil => rw [hps] at hok; cases hok
    | cons p0 rest =>
      cases rest with
      | cons _ _ => rw [hps] at hok; cases hok
      | nil =>
        cases hb0 : f.blocks.head? with
        | none => rw [hps, hb0] at hok; cases hok
        | some b0 =>
          rw [hps, hb0] at hok; dsimp only at hok
          split at hok; · cases hok
          next hne0 =>
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hne0
          split at hok; swap; · cases hok
          rename_i bid ht0
          cases hrun with
          | mk hf' hb0' hbind hblks =>
            rw [hf] at hf'; cases hf'
            rw [hb0] at hb0'; cases hb0'
            have hb0Look := hblock_head_eq hb0
            have hph0 : b0.phis = [] := List.isEmpty_iff.mp hne0.1
            have hbd0 : b0.body = [] := List.isEmpty_iff.mp hne0.2
            obtain ⟨bo0, hbody0, hres0⟩ := hblocks_step_body hb0Look hph0 hblks
            rw [hbd0] at hbody0; have hcont := hbody_nil_eq hbody0; subst hcont
            rcases hres0 with ⟨tgt, ht, hnext⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
            · rw [ht0] at ht; simp [stepTerm] at ht; subst ht
              suffices ∀ (fuel : Nat) (id : Nat) (prev : Option Nat) (env : HEnv),
                  constZeroWordUOk.walk f fuel id = true →
                  ExecBlocks S I f env prev id st o →
                  o = .ret [.int 256 0] st from
                this 8 bid (some b0.id) _ hok hnext
              intro fuel
              induction fuel with
              | zero => intro _ _ _ hw; unfold constZeroWordUOk.walk at hw; cases hw
              | succ fuel ih =>
                intro id prev env hw hbl
                unfold constZeroWordUOk.walk at hw
                cases hblk : f.block? id with
                | none => rw [hblk] at hw; cases hw
                | some b =>
                  rw [hblk] at hw; dsimp only at hw
                  split at hw; · cases hw
                  next hph =>
                  split at hw; · cases hw
                  next hbd =>
                  have hph' : b.phis = [] := List.isEmpty_iff.mp (by by_contra hc; exact hph (by simp [hc]))
                  have hbd' : b.body = [] := List.isEmpty_iff.mp (by by_contra hc; exact hbd (by simp [hc]))
                  obtain ⟨bo', hbody', hres⟩ := hblocks_step_body hblk hph' hbl
                  rw [hbd'] at hbody'; have hcont' := hbody_nil_eq hbody'; subst hcont'
                  split at hw
                  · rename_i htm
                    rcases hres with ⟨_, ht', _⟩ | ⟨vals, ht', ho⟩ | ⟨_, ht', _⟩
                    · rw [htm] at ht'; simp [stepTerm, evalOp] at ht'
                    · rw [htm] at ht'; simp [stepTerm, evalOp] at ht'; subst ht'; exact ho
                    · rw [htm] at ht'; simp [stepTerm, evalOp] at ht'
                  · rename_i nxt htm
                    rcases hres with ⟨tgt, ht', hnx⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
                    · rw [htm] at ht'; simp [stepTerm] at ht'; subst ht'
                      exact ih nxt (some id) env hw hnx
                    · rw [htm] at ht'; simp [stepTerm] at ht'
                    · rw [htm] at ht'; simp [stepTerm] at ht'
                  · rename_i c t e htm
                    rcases hres with ⟨tgt, ht', hnx⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
                    · rw [htm] at ht'
                      simp only [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, ↓reduceIte,
                        Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, TRes.goto.injEq] at ht'
                      by_cases hc : c = 0
                      · simp [hc] at ht' hw; subst tgt; exact ih e (some id) env hw hnx
                      · have hc1 : (c != 0) = true := bne_iff_ne.mpr hc
                        simp [hc] at ht'; simp [hc1] at hw; subst tgt; exact ih t (some id) env hw hnx
                    · rw [htm] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht'
                    · rw [htm] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht'
                  · cases hw
            · rw [ht0] at ht; simp [stepTerm] at ht
            · rw [ht0] at ht; simp [stepTerm] at ht

/-- Generic entry lemma for any `simpleBody P b n capIdxs`. -/
theorem enterSimpleBody {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {n : Nat} {capIdxs : List Nat} {args : Array Value}
    {s : InterpState} {w : World}
    (hfn : bodyOf P fid = some b)
    (hsb : simpleBody P b n capIdxs = true)
    (hsz : args.size = n)
    (hcaps : ∀ i < n, capIdxs.contains i = true → ∃ r, args[i]! = .ref r) :
    EnterOk P host I fid args #[] s w
      ((List.range n).foldl (fun fr i => fr.setVal i (args[i]?.getD default)) (frame0 fid b #[] s.cells.size))
      s w := by
  unfold bodyOf nBodyOf at hfn
  cases hf : P.funcs[fid]? with
  | none => simp [hf] at hfn
  | some func =>
    rw [hf] at hfn
    cases hk : func.kind <;> simp [hk] at hfn
    rename_i owner proj dimpl res b_fn; subst b_fn
    unfold simpleBody at hsb
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at hsb
    obtain ⟨⟨⟨⟨⟨⟨hent, hpc⟩, hroots⟩, hisz⟩, hnf⟩, hvsz⟩, hinps⟩ := hsb
    have hrootsL : b.roots.toList = [] := by simp [hroots]
    let frInit := frame0 fid b #[] s.cells.size
    have hfrInit : Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[] #[] none #[] []
        ((b.drops.map (·.flags)).getD #[]) = frInit := by
      simp [frInit, frame0, rootsFrom, hrootsL]
    have hfl : (frInit.applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure frInit :=
      applyFlags_eq (fr := frInit) (simpleNoFlags_noFlags hnf) _
    have hlenIn : b.inputs.toList.length = n := by simp [hisz]
    unfold EnterOk
    simp only [enter, hf, hk, expectSome_some, pure_bind, hpc, hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      hroots, Array.mapM_empty, hfrInit, hfl, ← Array.foldlM_toList]
    rw [foldlM_indexed (m := InterpM Fe.EVM.Env World) (xs := b.inputs.toList)
      (g := fun i fr => fr.setVal i (args[i]?.getD default))
      (P := fun fr => fr.body = b ∧ fr.env.size = b.values.size) (off := 0)]
    · simp [hlenIn, frInit, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
    · intro i x fr hx ⟨hfb, hfsz⟩
      have hilt : i < n := by
        have := (List.getElem?_eq_some_iff.mp hx).1; omega
      have hitem := hinps i hilt
      have hget : b.inputs[i]? = some x := by rw [← Array.getElem?_toList]; exact hx
      rw [hget] at hitem
      cases hv : b.values[i]? with
      | none => simp [hv] at hitem
      | some vi =>
        rw [hv] at hitem
        rcases x with ⟨ik, it⟩
        cases ik <;> try (simp at hitem; done)
        rename_i idx sp sc
        cases sp <;> try (simp at hitem; done)
        cases sc <;> try (simp at hitem; done)
        cases it with
        | root _ => simp only [Bool.and_eq_true] at hitem; cases hitem.1.1.1.2
        | value iv =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hitem
        obtain ⟨⟨⟨⟨hidx, hiv⟩, _⟩, htySome⟩, hcapCond⟩ := hitem
        subst idx
        have hiv' : iv = i := beq_iff_eq.mp hiv
        subst iv
        have hltArg : i < args.size := by omega
        have hargSome : args[i]? = some (args[i]'hltArg) := Array.getElem?_eq_getElem hltArg
        have hvt : (fr.valueTy i : InterpM Fe.EVM.Env World TypeId) = pure vi.ty := by
          simp [Frame.valueTy, hfb, hv, expectSome_some]
        have hdef : i < fr.env.size := by omega
        have hmat : (materialize P vi.ty (args[i]'hltArg) : InterpM Fe.EVM.Env World Value) =
            pure (args[i]'hltArg) := by
          by_cases hcc : capIdxs.contains i = true
          · obtain ⟨r, hr⟩ := hcaps i hilt hcc
            have hEq : args[i]'hltArg = .ref r := by
              simpa [Array.getElem!_eq_getD, Array.getD, hltArg] using hr
            rw [hEq]
            obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.mp htySome
            unfold materialize
            simp only [typeInfo, hti, expectSome_some, pure_bind]
            cases ti.kind <;> rfl
          · simp only [hcc, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hcapCond
            exact materialize_nonCap htySome hcapCond
        refine ⟨?_, by simp [Frame.setVal, hfb, hfsz]⟩
        simp only [Nat.zero_add, hvt, hargSome, expectSome_some, pure_bind, Option.getD_some]
        cases ha : args[i]'hltArg with
        | ref r =>
          rw [ha] at hmat
          cases r with
          | host sp _ _ => cases sp <;> simp only [hmat, pure_bind, define_eq hdef]
          | _ => simp only [hmat, pure_bind, define_eq hdef]
        | _ =>
          rw [ha] at hmat
          simp only [hmat, pure_bind, define_eq hdef]
    · exact ⟨rfl, by simp [frInit, frame0]⟩

theorem enterSimpleBody1 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {capIdxs : List Nat} {v0 : Value} {s : InterpState} {w : World}
    (hfn : bodyOf P fid = some b) (hsb : simpleBody P b 1 capIdxs = true)
    (hcaps : ∀ i < 1, capIdxs.contains i = true → ∃ r, (#[v0] : Array Value)[i]! = .ref r) :
    EnterOk P host I fid #[v0] #[] s w
      ((frame0 fid b #[] s.cells.size).setVal 0 v0) s w := by
  have h := enterSimpleBody (host := host) (I := I) (args := #[v0]) (s := s) (w := w) hfn hsb rfl hcaps
  simpa [List.range_succ, List.range_zero] using h

theorem enterSimpleBody2 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {capIdxs : List Nat} {v0 v1 : Value} {s : InterpState} {w : World}
    (hfn : bodyOf P fid = some b) (hsb : simpleBody P b 2 capIdxs = true)
    (hcaps : ∀ i < 2, capIdxs.contains i = true → ∃ r, (#[v0, v1] : Array Value)[i]! = .ref r) :
    EnterOk P host I fid #[v0, v1] #[] s w
      (((frame0 fid b #[] s.cells.size).setVal 0 v0).setVal 1 v1) s w := by
  have h := enterSimpleBody (host := host) (I := I) (args := #[v0, v1]) (s := s) (w := w) hfn hsb rfl hcaps
  simpa [List.range_succ, List.range_zero] using h

theorem enterSimpleBody3 {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {capIdxs : List Nat} {v0 v1 v2 : Value} {s : InterpState} {w : World}
    (hfn : bodyOf P fid = some b) (hsb : simpleBody P b 3 capIdxs = true)
    (hcaps : ∀ i < 3, capIdxs.contains i = true → ∃ r, (#[v0, v1, v2] : Array Value)[i]! = .ref r) :
    EnterOk P host I fid #[v0, v1, v2] #[] s w
      ((((frame0 fid b #[] s.cells.size).setVal 0 v0).setVal 1 v1).setVal 2 v2) s w := by
  have h := enterSimpleBody (host := host) (I := I) (args := #[v0, v1, v2]) (s := s) (w := w) hfn hsb rfl hcaps
  simpa [List.range_succ, List.range_zero] using h

/-- Executing a no-op `.drop (.value v)` (where `di.parts = #[]`) takes 3 steps to `fr.succ`. -/
theorem steps_drop_noop_value {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {val : Value} {ty : TypeId}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .drop (.value v)⟩)
    (hval : fr.env[v]? = some (some val))
    (hty : fr.body.values[v]?.map (·.ty) = some ty)
    (hnoop : isNoopDrop fr.body sid = true) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  unfold isNoopDrop at hnoop
  cases hdr : fr.body.drops with
  | none => simp [hdr] at hnoop
  | some d =>
    rw [hdr] at hnoop
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hnoop
    obtain ⟨⟨_, _⟩, hfd⟩ := hnoop
    cases hfind : d.drops.find? (·.statement == sid) with
    | none => simp [hfind] at hfd
    | some di =>
      rw [hfind] at hfd
      have hemp : di.parts = #[] := Array.isEmpty_iff.mp hfd
      have hvt : (fr.valueTy v : InterpM Fe.EVM.Env World TypeId) = pure ty := by
        unfold Frame.valueTy
        cases hvi : fr.body.values[v]? with
        | none => simp [hvi] at hty
        | some vi => simp [hvi] at hty; subst hty; rfl
      have hfv : (fr.value v : InterpM Fe.EVM.Env World Value) = pure val := by
        simp [Frame.value, hval]
      let ownSelf := fr.body.values[v]?.map (·.definition) == some (.entryParam 0)
      let inDrop := match P.funcs[fr.func]? with
        | some { kind := .body _ _ dropImpl _ _, .. } => dropImpl
        | _ => false
      let fw := ownSelf && inDrop
      let fr1 := { fr with work := [.dropParts (.value val) ty [] fw, .finish] }
      let fr2 := { fr with work := [.finish] }
      have h1 : StepTo P host I ⟨fr :: rest⟩ s w ⟨fr1 :: rest⟩ s w := by
        unfold StepTo; rw [step_atStmt P _ hat]
        simp only [execStatement, statementWork, hdr, hfind, expectSome_some, map_pure, pure_bind,
          hemp, hvt, hfv]
        rfl
      have h2 : StepTo P host I ⟨fr1 :: rest⟩ s w ⟨fr2 :: rest⟩ s w := by
        unfold StepTo
        simp only [Sem.step, stepWork, fr1, hat.block, expectSome_some, pure_bind]
        rfl
      have h3 : StepTo P host I ⟨fr2 :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
        unfold StepTo
        have hnx : (fr2.next : InterpM Fe.EVM.Env World Frame) = pure fr.succ :=
          next_eq (fr := fr2) hat.flags hat.block hat.stmt
        simp only [Sem.step, stepWork, fr2, hat.block, expectSome_some, hnx, pure_bind]
        rfl
      exact .step h1 (.step h2 (.step h3 (.refl _ _ _)))

/-- `StRel.zeroMem32`: zeroing a 32-byte freshly allocated heap block via `StRel.mstoreWord (val := 0)`. -/
theorem StRel.zeroMem32 {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {e : HeapEntry} {b : Nat}
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b) (hfit : 32 ≤ e.len) :
    let w' : World := { w with memory := (⟨Array.replicate 32 0⟩ : ByteArray).write 0 w.memory e.addr 32 }
    let st' : Fe.Sonatina.H.State := st.write (.at b 0) (List.replicate 32 (MByte.byte 0))
    let G' : W := { G with written := (b, 0, 32) :: G.written }
    st.range (.ptr b 0) 32 = some (.at b 0) ∧
    e.addr + 32 ≤ w.memory.size ∧
    e.addr < UInt256.size ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    ∀ j < 32, Written G' b j := by
  have hbytes : (⟨Array.replicate 32 0⟩ : ByteArray) = Fe.Sem.natBytes 0 32 := by
    unfold Fe.Sem.natBytes; congr 1
  have hw0 : (Fe.Sonatina.H.wordBytes 0).toList = List.replicate 32 0 := by
    rw [Fe.Link2.wordBytes_eq_natBytes (by decide : 0 < 2 ^ 256), ← hbytes, ba_toList_eq_data_toList]
    simp
  have hcells : List.replicate 32 (MByte.byte 0) = (Fe.Sonatina.H.Val.int 256 0).cells := by
    simp [Fe.Sonatina.H.Val.cells, hw0]
  have hms := StRel.mstoreWord hrel he hb (o := 0) (val := 0) (by omega) (by decide)
  simpa [hbytes, hcells] using hms

/-! ## Section 1: Low-level buffer & pointer soundness -/

/-- `word_to_usize`: identity on `u256` (`n < 2^256`) on both U and N. -/
theorem wordToUsize_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    {s : InterpState} {w : World} {rest : List Frame}
    (hok : wordToUsizeOk P S.module gU gN = true) (hn : n < 2 ^ 256)
    (hrun : ExecFunc S I gU [.int 256 n] st o) :
    o = .ret [.int 256 n] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.int n] #[] rest s w (.int n) s w := by
  unfold wordToUsizeOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hu, hnOk⟩ := hok
  refine ⟨idWordU_sound hu hrun, ?_⟩
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hnOk
  | some b =>
    rw [hbN] at hnOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hnOk
    obtain ⟨⟨hsb, _⟩, hblk0⟩ := hnOk
    cases h0 : b.blocks[0]? with
    | none => simp [h0] at hblk0
    | some blk =>
      rw [h0] at hblk0
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
      obtain ⟨_, hst⟩ := hblk0
      split at hst; swap; · cases hst
      rename_i sid0 v1 sp bc args effs ro hss htm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
      obtain ⟨⟨⟨hv1lt, hca⟩, hro⟩, hbc⟩ := hst
      obtain ⟨a0, rfl, rfl, ha0⟩ := callArgsIs_1 hca
      cases hfn : P.funcs[bc]? with
      | none => simp [hfn] at hbc
      | some fn =>
        rw [hfn] at hbc; dsimp only at hbc
        split at hbc; swap; · cases hbc
        rename_i ps res tyArgs hfk
        simp only [Bool.and_eq_true, beq_iff_eq] at hbc
        obtain ⟨⟨hpsz, hresTy⟩, hp0Ty⟩ := hbc
        have hfl : NoFlags b := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
          exact simpleNoFlags_noFlags hsb.1.1.2
        have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
          (s := s) (w := w) (v0 := .int n) hbN hsb (fun _ _ h => by simp at h)
        let fr0 := (frame0 gN b #[] s.cells.size).setVal 0 (.int n)
        have hentb : b.entry = 0 := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
        have hv0lt : 0 < b.values.size := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
        have hfr0_env0 : fr0.env[0]? = some (some (.int n)) := by
          simp [fr0, Frame.setVal, frame0, hv0lt]
        have hstmts : blk.statements = #[⟨sid0, .define v1 (.call sp bc #[a0] #[])⟩] := by
          have := congrArg Array.mk hss; simpa using this
        have hat0 : AtStmt fr0 blk ⟨sid0, .define v1 (.call sp bc #[a0] #[])⟩ :=
          ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
        have hargs : (#[a0] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
            (pure #[.int n] : InterpM Fe.EVM.Env World (Array Value)) := by
          simp [Frame.value, ha0, hfr0_env0]
        have hint : (intrinsic P (specHost regionLen creations) .bitcast ps res tyArgs #[.int n] :
            InterpM Fe.EVM.Env World Value) = pure (.int n) := by
          have hps0 := array_getElem?_bang (a := ps) (i := 0) (by omega)
          have hpsEq := array_eq_singleton hpsz hps0
          have hsc := scalarArgs_1_nonRef (P := P) (host := specHost regionLen creations)
            (p0 := ps[0]!) (v0 := .int n) (by rintro ⟨_, h⟩; cases h) (isIntTy_unwrap_isSome hp0Ty)
          obtain ⟨ti1, hti1, hk1⟩ := isIntTy_spec hp0Ty
          obtain ⟨ti2, hti2, hk2⟩ := isIntTy_spec hresTy
          have hwrap : (Sem.IntTy.mk 256 false).wrap (n : Int) = n := by
            simp only [Sem.IntTy.wrap, Sem.IntTy.ofPattern, Sem.IntTy.pattern,
              Bool.false_eq_true, Bool.false_and, ↓reduceIte]
            omega
          have hcastP : Fold.castP P (unwrapViewTy P ps[0]!) res (.int n) = some (.int n) := by
            have h := (by simp [Fold.castP, Fold.castWrapP, hti1, hti2, hk1, hk2, oneField, fieldTys] :
              Fold.castP P (unwrapViewTy P ps[0]!) res (.int n) = some (.int ((Sem.IntTy.mk 256 false).wrap n)))
            rwa [hwrap] at h
          have hcast := Fold.castP_eq (ρ := Fe.EVM.Env) (σ := World) hcastP (P.types.size + 1)
          unfold intrinsic
          rw [hpsEq]
          simp only [show (#[ps[0]!].size != #[Value.int n].size) = false from rfl,
            Bool.false_eq_true, ↓reduceIte, hsc, pure_bind, expectSome_some,
            show (#[unwrapViewTy P ps[0]!])[0]? = some (unwrapViewTy P ps[0]!) from rfl,
            show (some (unwrapViewTy P ps[0]!) <|> some res) = some (unwrapViewTy P ps[0]!) from rfl,
            show (#[Value.int n])[0]? = some (.int n) from rfl, hcast]
        have hstep1 := step_call_bitcast_define (I := I) (rest := rest) (s := s) (w := w)
          hat0 hargs hfn hfk hint (by simp [fr0, Frame.setVal, frame0, hv1lt])
        refine ⟨fr0, s, w, (fr0.setVal v1 (.int n)).succ, hent0, .step hstep1 (.refl _ _ _), ?_⟩
        refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some ro,
          by simp [Frame.succ, fr0, frame0, hentb, h0],
          by simp [Frame.succ, fr0, frame0, hstmts], htm, ?_⟩
        simp [RetVal, Frame.succ, Frame.setVal, fr0, frame0, hro, hv1lt]

/-- `core::ptr::zero_bytes` on 32 bytes: zeroes both H block `b` `[0, 32)` and spec memory `[e.addr, e.addr + 32)`. -/
theorem zeroBytes32_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {e : HeapEntry} {b : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World} {rest : List Frame}
    (hok : zeroBytesOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b) (hfit : 32 ≤ e.len)
    (hrun : ExecFunc S I gU [.ptr b 0, .int 256 32] st o) :
    let w' : World := { w with memory := (⟨Array.replicate 32 0⟩ : ByteArray).write 0 w.memory e.addr 32 }
    let st' : Fe.Sonatina.H.State := st.write (.at b 0) (List.replicate 32 (MByte.byte 0))
    let G' : W := { G with written := (b, 0, 32) :: G.written }
    o = .ret [] st' ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    (∀ j < 32, Written G' b j) ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ptr e.addr, .int 32] #[] rest s w unitValue s w' := by
  unfold zeroBytesOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hu, hnOk⟩ := hok
  obtain ⟨hrange, hmemFit, haddrLt, hGle, hrel', hwr'⟩ := StRel.zeroMem32 hrel he hb hfit
  refine ⟨?_, hGle, hrel', hwr', ?_⟩
  · -- U execution
    split at hu; swap; · cases hu
    rename_i v0 v1 b1 hus
    split at hu; swap; · cases hu
    rename_i a0 a1 hbd htm
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    obtain ⟨ha0, ha1⟩ := hu; rw [ha0, ha1] at hbd
    obtain ⟨f, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
    have hv01 : v0 ≠ v1 := by
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons] at hnd
      exact fun heq => hnd.1 (Or.inl heq)
    have henv0 := bindVals_empty_two hbind
    subst henv0
    obtain ⟨bo, hbody, hres⟩ := hblocks_step_body hb1 hph1 hblks
    rw [hbd] at hbody
    let env0' : HEnv := ((∅ : HEnv).insert v0 (.ptr b 0)).insert v1 (.int 256 32)
    have hev0 : evalOp env0' (.var v0) = some (.ptr b 0) := by
      simp only [env0', evalOp]; rw [insert_ne (Ne.symm hv01)]; simp
    have hev1 : evalOp env0' (.var v1) = some (.int 256 32) := by
      simp only [env0', evalOp]; simp
    have hwb32 : st.writeBytes (.at b 0) ⟨Array.replicate 32 0⟩ =
        st.write (.at b 0) (List.replicate 32 (MByte.byte 0)) := by
      unfold Fe.Sonatina.H.State.writeBytes
      rw [ba_toList_eq_data_toList]; simp
    have hsi : stepInst S.ctx I env0' st (.base (.memzero (.var v0) (.var v1))) =
        .ok [] (st.write (.at b 0) (List.replicate 32 (MByte.byte 0))) := by
      simp only [stepInst, hev0, hev1, Fe.Sonatina.H.Val.isScalar, ↓reduceIte, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hrange]
      exact congrArg (IRes.ok []) hwb32
    obtain ⟨env1, hb1Eq, hnil⟩ := hbody_inst_ok hbody hsi
    have hcont := hbody_nil_eq hnil; subst hcont
    rcases hres with ⟨_, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨_, ht, _⟩
    · rw [htm] at ht; simp [stepTerm] at ht
    · rw [htm] at ht; simp [stepTerm] at ht; subst ht; exact ho
    · rw [htm] at ht; simp [stepTerm] at ht
  · -- N execution
    cases hbN : bodyOf P gN with
    | none => simp [hbN] at hnOk
    | some body =>
      rw [hbN] at hnOk
      simp only [Bool.and_eq_true, beq_iff_eq] at hnOk
      obtain ⟨⟨hsb, _⟩, hblk0⟩ := hnOk
      cases h0 : body.blocks[0]? with
      | none => simp [h0] at hblk0
      | some blk =>
        rw [h0] at hblk0
        simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
        obtain ⟨_, hst⟩ := hblk0
        split at hst; swap; · cases hst
        rename_i sid0 v2 sp zm args effs hss htm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
        obtain ⟨⟨hv2lt, hca⟩, hzm⟩ := hst
        obtain ⟨a0, a1, rfl, rfl, ha0, ha1⟩ := callArgsIs_2 hca
        cases hfn : P.funcs[zm]? with
        | none => simp [hfn] at hzm
        | some fn =>
          rw [hfn] at hzm; dsimp only at hzm
          split at hzm; swap; · cases hzm
          rename_i ps res tyArgs hfk
          simp only [Bool.and_eq_true, beq_iff_eq] at hzm
          obtain ⟨⟨hpsz, hp0Ty⟩, hp1Ty⟩ := hzm
          have hfl : NoFlags body := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
            exact simpleNoFlags_noFlags hsb.1.1.2
          have hent0 := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
            (s := s) (w := w) (v0 := .ptr e.addr) (v1 := .int 32) hbN hsb (fun _ _ h => by simp at h)
          let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.ptr e.addr)).setVal 1 (.int 32)
          have hentb : body.entry = 0 := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
          have hvlt : 2 ≤ body.values.size := by
            unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
          have hfr0_0 : fr0.env[0]? = some (some (.ptr e.addr)) := by
            simp [fr0, Frame.setVal, frame0, show 0 < body.values.size by omega]
          have hfr0_1 : fr0.env[1]? = some (some (.int 32)) := by
            simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
          have hstmts : blk.statements = #[⟨sid0, .define v2 (.call sp zm #[a0, a1] #[])⟩] := by
            have := congrArg Array.mk hss; simpa using this
          have hat0 : AtStmt fr0 blk ⟨sid0, .define v2 (.call sp zm #[a0, a1] #[])⟩ :=
            ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
          have hargs : (#[a0, a1] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
              (pure #[.ptr e.addr, .int 32] : InterpM Fe.EVM.Env World (Array Value)) := by
            simp [Frame.value, ha0, ha1, hfr0_0, hfr0_1]
          have hps0 := array_getElem?_bang (a := ps) (i := 0) (by omega)
          have hps1 := array_getElem?_bang (a := ps) (i := 1) (by omega)
          have hpsEq := array_eq_pair hpsz hps0 hps1
          have hsc : (scalarArgs P (specHost regionLen creations) false ps #[.ptr e.addr, .int 32] :
              InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
              pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr e.addr, .int 32]) := by
            rw [hpsEq]
            exact scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
              (p0 := ps[0]!) (p1 := ps[1]!) (v0 := .ptr e.addr) (v1 := .int 32)
              (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
              (isPtrTy_unwrap_isSome hp0Ty) (isIntTy_unwrap_isSome hp1Ty)
          have hzmExec :
              ((intrinsic P (specHost regionLen creations) (.builtin .ZeroMem) ps res tyArgs
                  #[.ptr e.addr, .int 32]).run s).run.exec I w =
              some (.ok (.ok (unitValue, s), { w with memory := (⟨Array.replicate 32 0⟩ : ByteArray).write 0 w.memory e.addr 32 })) := by
            have htw0 := toWord_ptr (P := P) (ty := unwrapViewTy P ps[0]!) (addr := e.addr) hp0Ty
            have htw1 := toWord_int (P := P) (ty := unwrapViewTy P ps[1]!) (n := 32) hp1Ty (by decide)
            change (toWord P (unwrapViewTy P ps[1]!) (.int 32) : InterpM Fe.EVM.Env World Nat) = pure 32 at htw1
            unfold intrinsic
            rw [hpsEq]
            have hsc' : (scalarArgs P (specHost regionLen creations) false #[ps[0]!, ps[1]!] #[.ptr e.addr, .int 32] :
                InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
                pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr e.addr, .int 32]) := by
              rw [← hpsEq]; exact hsc
            simp only [show (#[ps[0]!, ps[1]!].size != #[Value.ptr e.addr, Value.int 32].size) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, hsc', pure_bind, expectSome_some,
              show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[0]? = some (unwrapViewTy P ps[0]!) from rfl,
              show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[1]? = some (unwrapViewTy P ps[1]!) from rfl,
              show (some (unwrapViewTy P ps[0]!) <|> some res) = some (unwrapViewTy P ps[0]!) from rfl,
              show (#[Value.ptr e.addr, Value.int 32])[0]? = some (.ptr e.addr) from rfl,
              show (#[Value.ptr e.addr, Value.int 32])[1]? = some (.int 32) from rfl,
              htw0, htw1, liftHost, StateT.run_bind, StateT.run_pure, ExceptT.run_bind, ExceptT.run_pure,
              Fe.M.exec_bind]
            dsimp only [Fe.EVM.specHost, Fe.EVM.mstoreBytes]
            simp only [StateT.run, ExceptT.run, ExceptT.mk, UInt256.toNat_ofNat_of_lt haddrLt, unitValue, ByteArray.size, Array.size_replicate]
            rfl
          have hnh : Fe.IR.Builtin.ZeroMem ≠ .ReturnData ∧ Fe.IR.Builtin.ZeroMem ≠ .ReturnWord ∧
              Fe.IR.Builtin.ZeroMem ≠ .Stop ∧ Fe.IR.Builtin.ZeroMem ≠ .SelfDestruct ∧ Fe.IR.Builtin.ZeroMem ≠ .Clear :=
            ⟨by decide, by decide, by decide, by decide, by decide⟩
          have hstep1 := step_call_builtin_define (rest := rest) (s := s) (w := w)
            hat0 hargs hfn hfk hnh hsc hzmExec (by simp [fr0, Frame.setVal, frame0, hv2lt])
          refine ⟨fr0, s, w, (fr0.setVal v2 unitValue).succ, hent0, .step hstep1 (.refl _ _ _), ?_⟩
          refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, none,
            by simp [Frame.succ, fr0, frame0, hentb, h0],
            by simp [Frame.succ, fr0, frame0, hstmts], htm, rfl⟩

/-- `MemBuffer::new(32)`: allocates a 32-byte zeroed heap block on both U and N. -/
theorem memBufferNew32_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {st : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World} {rest : List Frame}
    (hok : memBufferNewOk P S.module gU gN = true)
    (hrel : StRel G s w st) (hbud : st.heapReq + 32 < heapBudget)
    (hrun : ExecFunc S I gU [.int 256 32] st o) :
    ∃ (b : Nat) (e : HeapEntry) (w' : World) (st' : Fe.Sonatina.H.State) (G' : W),
      o = .ret [.agg [.ptr b 0, .int 256 32, .int 256 32]] st' ∧
      e ∈ G'.heap ∧ e.block = b ∧ e.len = 32 ∧
      st'.heapReq = st.heapReq + 32 ∧
      G'.spent = G.spent + 32 ∧
      G'.objs = G.objs ∧ G'.frozen = G.frozen ∧
      (∀ k < st.blocks.size, st'.blocks[k]? = st.blocks[k]?) ∧
      G ≤ G' ∧ StRel G' s w' st' ∧
      (∀ j < 32, Written G' b j) ∧
      ReturnsTo P (specHost regionLen creations) I gN #[.int 32] #[] rest s w
        (.agg #[.ptr e.addr, .int 32, .int 32]) s w' := by
  unfold memBufferNewOk at hok
  split at hok; swap; · cases hok
  rename_i v0 b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vBuf structTy nuU a0 vPtr vBuf' zbU aP aL vBuf'' blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨⟨⟨⟨ha0, hvBuf'⟩, haP⟩, haL⟩, hvBuf''⟩, _⟩, hstN⟩ := hrest
  rw [ha0, hvBuf', haP, haL] at hbdU; rw [hvBuf''] at htmU
  split at hstN; swap; · cases hstN
  rename_i sid1 v1 sp1 nuN args1 effs1 sid2 v2 nf sidD vd sid3 v3 pv pvPath sid4 v4 sp4 zbN args4 effs4 nr hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv1lt, hv2lt⟩, hv3lt⟩, hv4lt⟩, hv10⟩, hv20⟩, hv30⟩, hv32⟩, hv42⟩,
    hnoop⟩, hca1⟩, hnf⟩, hvd⟩, hpv⟩, hpath⟩, hca4⟩, hnr⟩, hnuOk⟩, hzbOk⟩ := hstN
  have hv10 : v1 ≠ 0 := bne_iff_ne.mp hv10
  have hv20 : v2 ≠ 0 := bne_iff_ne.mp hv20
  have hv30 : v3 ≠ 0 := bne_iff_ne.mp hv30
  have hv32 : v3 ≠ v2 := bne_iff_ne.mp hv32
  have hv42 : v4 ≠ v2 := bne_iff_ne.mp hv42
  obtain ⟨na0, rfl, rfl, hna0⟩ := callArgsIs_1 hca1
  obtain ⟨np, nl, rfl, rfl, hnp, hnl⟩ := callArgsIs_2 hca4
  have hpvPath := projFieldIs_eq hpath; subst hpvPath
  have hnuBodySome : (nBodyOf P nuN).isSome = true := by
    unfold newUninitOk Fe.Link2.newUninitOk at hnuOk
    cases h : nBodyOf P nuN <;> simp [h] at hnuOk ⊢
  have hzbBodySome : (nBodyOf P zbN).isSome = true := by
    unfold zeroBytesOk bodyOf at hzbOk
    cases h : nBodyOf P zbN <;> simp [h] at hzbOk ⊢
  -- U execution
  obtain ⟨fU, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have hvBuf0 : vBuf ≠ v0 := by
    simp only [hbdU, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.1 (Or.inl h.symm)
  have hvPtr0 : vPtr ≠ v0 := by
    simp only [hbdU, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.1 (Or.inr (Or.inl h.symm))
  have hvPtrBuf : vPtr ≠ vBuf := by
    simp only [hbdU, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.2.1 (Or.inl h.symm)
  have henv0 := bindVals_empty_one hbind; subst henv0
  obtain ⟨boU, hbodyU, hresU⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbdU] at hbodyU
  have halign32 : align32 32 = 32 := by decide
  let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.int 32)
  rcases hbody_call_step (vs := [.int 256 32]) hbodyU (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
    ⟨vals1, st1, env1, hcallNu, hbind1, hbody2⟩ | ⟨out, hcallNu, _⟩
  swap
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hretNu, _, _⟩ :=
      newUninit_sound (P := P) (regionLen := regionLen) (creations := creations)
        (rest := []) (s := s) (w := w) hnuOk hrel (n := 32) (by decide) (by rw [halign32]; omega) hcallNu
    cases hretNu
  obtain ⟨G1, w1, st1', e, hGle1, hG1Eq, hblks1, _, helen, hbe, hreq1, hretNu, hretN1, hrel1⟩ :=
    newUninit_sound (P := P) (regionLen := regionLen) (creations := creations)
      (rest := { fr0 with work := [], pending := some ⟨.define v1, #[]⟩ } :: rest)
      (s := s) (w := w) hnuOk hrel (n := 32) (by decide) (by rw [halign32]; omega) hcallNu
  cases hretNu
  have he1 : e ∈ G1.heap := by rw [hG1Eq]; simp
  let mbVal : Value := .agg #[.ptr e.addr, .int 32, .int 32]
  let fr1 := (fr0.setVal v1 mbVal).succ
  let fr2 := (fr1.setVal v2 mbVal).succ
  let fr3 := fr2.succ
  let fr4 := (fr3.setVal v3 (.ptr e.addr)).succ
  have henv1 := bindVals_one_insert hbind1
  have hevBuf : evalOp env1 (.var vBuf) = some (.agg [.ptr st.blocks.size 0, .int 256 32, .int 256 32]) := by
    rw [henv1]; simp [evalOp]
  have hsi2 : stepInst S.ctx I env1 st1 (.extractConst (.var vBuf) 0) = .ok [.ptr st.blocks.size 0] st1 := by
    simp [stepInst, hevBuf]
  obtain ⟨env2, hbind2, hbody3⟩ := hbody_inst_ok hbody2 hsi2
  have henv2 := bindVals_one_insert hbind2
  have hevPtr : evalOp env2 (.var vPtr) = some (.ptr st.blocks.size 0) := by
    rw [henv2]; simp [evalOp]
  have hevLen : evalOp env2 (.var v0) = some (.int 256 32) := by
    rw [henv2, henv1]; simp only [evalOp]; rw [insert_ne hvPtr0, insert_ne hvBuf0]; simp
  rcases hbody_call_step (vs := [.ptr st.blocks.size 0, .int 256 32]) hbody3 (by simp [List.mapM_cons, List.mapM_nil, hevPtr, hevLen]) with
    ⟨vals3, st3, env3, hcallZb, hbind3, hbody4⟩ | ⟨out, hcallZb, _⟩
  swap
  · obtain ⟨hretZb, _, _, _, _⟩ :=
      zeroBytes32_sound (P := P) (regionLen := regionLen) (creations := creations)
        (rest := []) (s := s) (w := w1) hzbOk hrel1 he1 hbe (by omega) hcallZb
    cases hretZb
  obtain ⟨hretZb, hGle2, hrel2, hwr2, hretN2⟩ :=
    zeroBytes32_sound (P := P) (regionLen := regionLen) (creations := creations)
      (rest := { fr4 with work := [], pending := some ⟨.define v4, #[]⟩ } :: rest)
      (s := s) (w := w1) hzbOk hrel1 he1 hbe (by omega) hcallZb
  cases hretZb
  have hcont := hbody_nil_eq hbody4; subst hcont
  have henv3 := bindVals_nil_keep hbind3; subst env3
  have hevBufFin : evalOp env2 (.var vBuf) = some (.agg [.ptr st.blocks.size 0, .int 256 32, .int 256 32]) := by
    rw [henv2, henv1]; simp only [evalOp]; rw [insert_ne hvPtrBuf]; simp
  have hoEq : o = .ret [.agg [.ptr st.blocks.size 0, .int 256 32, .int 256 32]]
      (st1.write (.at st.blocks.size 0) (List.replicate 32 (MByte.byte 0))) := by
    rcases hresU with ⟨_, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨_, ht, _⟩
    · rw [htmU] at ht; simp [stepTerm, hevBufFin] at ht
    · rw [htmU] at ht; simp [stepTerm, hevBufFin] at ht; exact (ht ▸ ho)
    · rw [htmU] at ht; simp [stepTerm, hevBufFin] at ht
  have hreq2 : (st1.write (.at st.blocks.size 0) (List.replicate 32 (MByte.byte 0))).heapReq = st.heapReq + 32 := by
    simpa [Fe.Sonatina.H.State.write, halign32] using hreq1
  have hspent2 : ({ G1 with written := (st.blocks.size, 0, 32) :: G1.written } : W).spent = G.spent + 32 := by
    simp [hG1Eq, halign32]
  have hblks2 : ∀ k < st.blocks.size,
      (st1.write (.at st.blocks.size 0) (List.replicate 32 (MByte.byte 0))).blocks[k]? = st.blocks[k]? := by
    intro k hk
    have hne : k ≠ st.blocks.size := by omega
    rw [Fe.Sonatina.H.write_blocks_get?]
    cases h : st1.blocks[k]? with
    | none => simp [← hblks1 k hk, h]
    | some blk => simp [hne, ← hblks1 k hk, h]
  refine ⟨st.blocks.size, e, _, _, { G1 with written := (st.blocks.size, 0, 32) :: G1.written },
    hoEq, by simp [he1], hbe, helen, hreq2, hspent2, by simp [hG1Eq], by simp [hG1Eq], hblks2, W.le_trans hGle1 hGle2, hrel2, hwr2, ?_⟩
  -- N execution: 5 statements in blk0
  have hfl : NoFlags body := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
    exact simpleNoFlags_noFlags hsb.1.1.2
  have hentb : body.entry = 0 := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
  have hv0lt : 0 < body.values.size := by
    unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
  have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
    (s := s) (w := w) (v0 := .int 32) hbN hsb (fun _ _ h => by simp at h)
  have hstmts : blk.statements =
      #[⟨sid1, .define v1 (.call sp1 nuN #[na0] #[])⟩,
        ⟨sid2, .define v2 (.forward nf)⟩,
        ⟨sidD, .drop (.value vd)⟩,
        ⟨sid3, .define v3 (.projectValue pv #[.field 0])⟩,
        ⟨sid4, .define v4 (.call sp4 zbN #[np, nl] #[])⟩] := by
    have := congrArg Array.mk hssN; simpa using this
  have hat0 : AtStmt fr0 blk ⟨sid1, .define v1 (.call sp1 nuN #[na0] #[])⟩ :=
    ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0, hstmts], rfl⟩
  have hargs0 : (#[na0] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
      (pure #[.int 32] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, hna0, fr0, Frame.setVal, frame0, hv0lt]
  have hst0 := steps_call_body_define hat0 hargs0 hnuBodySome (by simp [fr0, Frame.setVal, frame0, hv1lt]) rfl hretN1
  have hat1 : AtStmt fr1 blk ⟨sid2, .define v2 (.forward nf)⟩ :=
    ⟨hfl, by simp [fr1, Frame.succ, fr0, frame0, hentb, hblk0], by simp [fr1, Frame.succ, fr0, frame0, hstmts], rfl⟩
  have hst1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest) (s := s) (w := w1) (val := mbVal)
    hat1 (by simp [hnf, fr1, Frame.succ, Frame.setVal, fr0, frame0, hv1lt]) (by simp [fr1, Frame.succ, Frame.setVal, fr0, frame0, hv2lt])
  have hat2 : AtStmt fr2 blk ⟨sidD, .drop (.value vd)⟩ :=
    ⟨hfl, by simp [fr2, Frame.succ, fr1, fr0, frame0, hentb, hblk0],
     by simp [fr2, Frame.succ, fr1, fr0, frame0, hstmts], rfl⟩
  have hvalD : fr2.env[vd]? = some (some mbVal) := by
    rw [hvd]
    by_cases h12 : v1 = v2
    · subst h12; simp [fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, hv1lt]
    · simp [fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, Ne.symm h12, hv1lt]
  have htyD : ∃ tyD, fr2.body.values[vd]?.map (·.ty) = some tyD := by
    rw [hvd]
    have hlt : v1 < fr2.body.values.size := by simp [fr2, Frame.succ, fr1, fr0, frame0, hv1lt]
    exact ⟨(fr2.body.values[v1]'hlt).ty, by simp [Array.getElem?_eq_getElem hlt]⟩
  obtain ⟨tyD, htyD⟩ := htyD
  have hst2 := steps_drop_noop_value (P := P) (host := specHost regionLen creations) (I := I) (rest := rest) (s := s) (w := w1)
    hat2 hvalD htyD (by simpa [fr2, Frame.succ, fr1, fr0, frame0] using hnoop)
  have hat3 : AtStmt fr3 blk ⟨sid3, .define v3 (.projectValue pv #[.field 0])⟩ :=
    ⟨hfl, by simp [fr3, Frame.succ, fr2, fr1, fr0, frame0, hentb, hblk0],
     by simp [fr3, Frame.succ, fr2, fr1, fr0, frame0, hstmts], rfl⟩
  have hst3 := step_define_projField (P := P) (host := specHost regionLen creations) (I := I) (rest := rest) (s := s) (w := w1) (fields := #[.ptr e.addr, .int 32, .int 32]) (fv := .ptr e.addr)
    hat3 (by simp [hpv, fr3, Frame.succ, fr2, Frame.setVal, fr1, fr0, frame0, hv2lt, mbVal]) rfl
    (by simp [fr3, Frame.succ, fr2, Frame.setVal, fr1, fr0, frame0, hv3lt])
  have hat4 : AtStmt fr4 blk ⟨sid4, .define v4 (.call sp4 zbN #[np, nl] #[])⟩ :=
    ⟨hfl, by simp [fr4, Frame.succ, fr3, fr2, fr1, fr0, frame0, hentb, hblk0],
     by simp [fr4, Frame.succ, fr3, fr2, fr1, fr0, frame0, hstmts], rfl⟩
  have hfr4_v3 : fr4.env[v3]? = some (some (.ptr e.addr)) := by
    simp [fr4, Frame.succ, Frame.setVal, fr3, fr2, fr1, fr0, frame0, hv3lt]
  have hfr4_0 : fr4.env[0]? = some (some (.int 32)) := by
    simp [fr4, Frame.succ, Frame.setVal, fr3, fr2, fr1, fr0, frame0, hv30, hv20, hv10, hv0lt]
  have hargs4 : (#[np, nl] : Array Fe.IR.Operand).mapM (fun o => fr4.value o.value) =
      (pure #[.ptr e.addr, .int 32] : InterpM Fe.EVM.Env World (Array Value)) := by
    simp [Frame.value, hnp, hnl, hfr4_v3, hfr4_0]
  have hst4 := steps_call_body_define hat4 hargs4 hzbBodySome
    (by simp [fr4, Frame.succ, Frame.setVal, fr3, fr2, fr1, fr0, frame0, hv4lt]) rfl hretN2
  let fr5 := (fr4.setVal v4 unitValue).succ
  refine ⟨fr0, s, w, fr5, hent0,
    Steps.trans hst0 (.step hst1 (Steps.trans hst2 (.step hst3 hst4))), ?_⟩
  refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
    by simp [fr5, Frame.succ, fr4, fr3, fr2, fr1, fr0, frame0, hentb, hblk0],
    by simp [fr5, Frame.succ, fr4, fr3, fr2, fr1, fr0, frame0, hstmts], htmN, ?_⟩
  simp [RetVal, fr5, Frame.succ, Frame.setVal, fr4, fr3, fr2, fr1, fr0, frame0, hnr,
    hv42, hv32, hv2lt, mbVal]

/-- `core::ptr::ptr_offset`: `p + off` on both U (`.ptr b (o + off)`) and N (`.ptr ((addr + off) % 2^256)`). -/
theorem ptrOffset_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {b o0 off addr : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : ptrOffsetOk P S.module gU gN = true)
    (hoff : off < 2 ^ 256) (_haddr : addr < 2 ^ 256)
    (hrun : ExecFunc S I gU [.ptr b o0, .int 256 off] st o) :
    o = .ret [.ptr b ((o0 + off) % 2 ^ 256)] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ptr addr, .int off] #[] rest s w
      (.ptr ((addr + off) % 2 ^ 256)) s w := by
  unfold ptrOffsetOk at hok
  split at hok; swap; · cases hok
  rename_i v0 v1 b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vW wtuU a1 vR a0 vW' vR' blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨⟨⟨ha1, ha0⟩, hvW'⟩, hvR'⟩, _⟩, hstN⟩ := hrest
  rw [ha1, ha0, hvW'] at hbdU; rw [hvR'] at htmU
  split at hstN; swap; · cases hstN
  rename_i sid1 v2 sp1 wtuN args2 effs2 sid2 v3 sp2 pobN args3 effs3 nr hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstN
  obtain ⟨⟨⟨⟨⟨⟨⟨hv2lt, hv3lt⟩, hv20⟩, hca2⟩, hca3⟩, hnr⟩, hpob⟩, hwtuOk⟩ := hstN
  have hv20 : v2 ≠ 0 := bne_iff_ne.mp hv20
  obtain ⟨na1, rfl, rfl, hna1⟩ := callArgsIs_1 hca2
  obtain ⟨na0, noff, rfl, rfl, hna0, hnoff⟩ := callArgsIs_2 hca3
  have hwtuBodySome : (nBodyOf P wtuN).isSome = true := by
    unfold wordToUsizeOk bodyOf at hwtuOk
    cases h : nBodyOf P wtuN <;> simp [h] at hwtuOk ⊢
  -- U execution
  obtain ⟨fU, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have hv01 : v0 ≠ v1 := by
    simp only [hbdU, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.1 (Or.inl h)
  have hvW0 : vW ≠ v0 := by
    simp only [hbdU, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.1 (Or.inr (Or.inl h.symm))
  have henv0 := bindVals_empty_two hbind; subst henv0
  obtain ⟨boU, hbodyU, hresU⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbdU] at hbodyU
  let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.ptr addr)).setVal 1 (.int off)
  rcases hbody_call_step (vs := [.int 256 off]) hbodyU (by simp [List.mapM_cons, List.mapM_nil, evalOp]) with
    ⟨vals1, st1, env1, hcallWtu, hbind1, hbody2⟩ | ⟨out, hcallWtu, _⟩
  swap
  · obtain ⟨hretWtu, _⟩ := wordToUsize_sound (P := P) (regionLen := regionLen) (creations := creations)
      (rest := []) (s := s) (w := w) hwtuOk hoff hcallWtu
    cases hretWtu
  obtain ⟨hretWtu, hretWtuN⟩ := wordToUsize_sound (P := P) (regionLen := regionLen) (creations := creations)
    (rest := { fr0 with work := [], pending := some ⟨.define v2, #[]⟩ } :: rest) (s := s) (w := w) hwtuOk hoff hcallWtu
  cases hretWtu
  have henv1 := bindVals_one_insert hbind1
  have hev0' : evalOp env1 (.var v0) = some (.ptr b o0) := by
    rw [henv1]; simp only [evalOp]; rw [insert_ne hvW0, insert_ne (Ne.symm hv01)]; simp
  have hevW : evalOp env1 (.var vW) = some (.int 256 off) := by
    rw [henv1]; simp [evalOp]
  have hsi2 : stepInst S.ctx I env1 st (.base (.bin .add (.var v0) (.var vW))) =
      .ok [.ptr b ((o0 + off) % 2 ^ 256)] st := by
    have hgen : Fe.Sonatina.BinOp.add.generic = false := rfl
    simp [stepInst, hev0', hevW, Fe.Sonatina.H.binVal, Fe.Sonatina.H.Val.isScalar,
      Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, hgen, Fe.Sonatina.H.ptrBin]
  obtain ⟨env2, hbind2, hbody3⟩ := hbody_inst_ok hbody2 hsi2
  have henv2 := bindVals_one_insert hbind2
  have hcont := hbody_nil_eq hbody3; subst hcont
  have hevR : evalOp env2 (.var vR) = some (.ptr b ((o0 + off) % 2 ^ 256)) := by
    rw [henv2]; simp [evalOp]
  refine ⟨?_, ?_⟩
  · rcases hresU with ⟨_, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨_, ht, _⟩
    · rw [htmU] at ht; simp [stepTerm, hevR] at ht
    · rw [htmU] at ht; simp [stepTerm, hevR] at ht; exact (ht ▸ ho)
    · rw [htmU] at ht; simp [stepTerm, hevR] at ht
  · -- N execution
    cases hfn : P.funcs[pobN]? with
    | none => simp [hfn] at hpob
    | some fn =>
      rw [hfn] at hpob; dsimp only at hpob
      split at hpob; swap; · cases hpob
      rename_i ps res tyArgs hfk
      simp only [Bool.and_eq_true, beq_iff_eq] at hpob
      obtain ⟨⟨⟨hpsz, hp0Ty⟩, hp1Ty⟩, hresTy⟩ := hpob
      have hfl : NoFlags body := by
        unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
        exact simpleNoFlags_noFlags hsb.1.1.2
      have hentb : body.entry = 0 := by
        unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
      have hvlt : 2 ≤ body.values.size := by
        unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
      have hent0 := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
        (s := s) (w := w) (v0 := .ptr addr) (v1 := .int off) hbN hsb (fun _ _ h => by simp at h)
      have hstmts : blk.statements =
          #[⟨sid1, .define v2 (.call sp1 wtuN #[na1] #[])⟩,
            ⟨sid2, .define v3 (.call sp2 pobN #[na0, noff] #[])⟩] := by
        have := congrArg Array.mk hssN; simpa using this
      have hat0 : AtStmt fr0 blk ⟨sid1, .define v2 (.call sp1 wtuN #[na1] #[])⟩ :=
        ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0, hstmts], rfl⟩
      have hfr0_1 : fr0.env[1]? = some (some (.int off)) := by
        simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
      have hargs0 : (#[na1] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
          (pure #[.int off] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp [Frame.value, hna1, hfr0_1]
      have hst0 := steps_call_body_define hat0 hargs0 hwtuBodySome
        (by simp [fr0, Frame.setVal, frame0, hv2lt]) rfl hretWtuN
      let fr1 := (fr0.setVal v2 (.int off)).succ
      have hat1 : AtStmt fr1 blk ⟨sid2, .define v3 (.call sp2 pobN #[na0, noff] #[])⟩ :=
        ⟨hfl, by simp [fr1, Frame.succ, fr0, frame0, hentb, hblk0], by simp [fr1, Frame.succ, fr0, frame0, hstmts], rfl⟩
      have hfr1_0 : fr1.env[0]? = some (some (.ptr addr)) := by
        simp [fr1, Frame.succ, Frame.setVal, fr0, frame0, hv20, show 0 < body.values.size by omega]
      have hfr1_v2 : fr1.env[v2]? = some (some (.int off)) := by
        simp [fr1, Frame.succ, Frame.setVal, fr0, frame0, hv2lt]
      have hargs1 : (#[na0, noff] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
          (pure #[.ptr addr, .int off] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp [Frame.value, hna0, hnoff, hfr1_0, hfr1_v2]
      have hps0 := array_getElem?_bang (a := ps) (i := 0) (by omega)
      have hps1 := array_getElem?_bang (a := ps) (i := 1) (by omega)
      have hpsEq := array_eq_pair hpsz hps0 hps1
      have hsc : (scalarArgs P (specHost regionLen creations) false ps #[.ptr addr, .int off] :
          InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
          pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr addr, .int off]) := by
        rw [hpsEq]
        exact scalarArgs_2_nonRef (P := P) (host := specHost regionLen creations)
          (p0 := ps[0]!) (p1 := ps[1]!) (v0 := .ptr addr) (v1 := .int off)
          (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
          (isPtrTy_unwrap_isSome hp0Ty) (isIntTy_unwrap_isSome hp1Ty)
      have hpobExec :
          ((intrinsic P (specHost regionLen creations) (.builtin .PtrOffsetBytes) ps res tyArgs
              #[.ptr addr, .int off]).run s).run.exec I w =
          some (.ok (.ok (.ptr ((addr + off) % 2 ^ 256), s), w)) := by
        have htw0 := toWord_ptr (P := P) (ty := unwrapViewTy P ps[0]!) (addr := addr) hp0Ty
        have htw1 := toWord_int (P := P) (ty := unwrapViewTy P ps[1]!) (n := off) hp1Ty hoff
        have hofw := ofWord_ptr (P := P) (ty := res) (w := (addr + off) % 2 ^ 256) hresTy
        unfold intrinsic
        rw [hpsEq]
        have hsc' : (scalarArgs P (specHost regionLen creations) false #[ps[0]!, ps[1]!] #[.ptr addr, .int off] :
            InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
            pure (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!], #[.ptr addr, .int off]) := by
          rw [← hpsEq]; exact hsc
        simp only [show (#[ps[0]!, ps[1]!].size != #[Value.ptr addr, Value.int off].size) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, hsc', pure_bind, expectSome_some,
          show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[0]? = some (unwrapViewTy P ps[0]!) from rfl,
          show (#[unwrapViewTy P ps[0]!, unwrapViewTy P ps[1]!])[1]? = some (unwrapViewTy P ps[1]!) from rfl,
          show (some (unwrapViewTy P ps[0]!) <|> some res) = some (unwrapViewTy P ps[0]!) from rfl,
          show (#[Value.ptr addr, Value.int off])[0]? = some (.ptr addr) from rfl,
          show (#[Value.ptr addr, Value.int off])[1]? = some (.int off) from rfl,
          htw0, htw1, hofw, wordMod, Nat.mod_mod, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
      have hnh : Fe.IR.Builtin.PtrOffsetBytes ≠ .ReturnData ∧ Fe.IR.Builtin.PtrOffsetBytes ≠ .ReturnWord ∧
          Fe.IR.Builtin.PtrOffsetBytes ≠ .Stop ∧ Fe.IR.Builtin.PtrOffsetBytes ≠ .SelfDestruct ∧ Fe.IR.Builtin.PtrOffsetBytes ≠ .Clear :=
        ⟨by decide, by decide, by decide, by decide, by decide⟩
      have hst1 := step_call_builtin_define (rest := rest) (s := s) (w := w)
        hat1 hargs1 hfn hfk hnh hsc hpobExec (by simp [fr1, Frame.succ, Frame.setVal, fr0, frame0, hv3lt])
      let fr2 := (fr1.setVal v3 (.ptr ((addr + off) % 2 ^ 256))).succ
      refine ⟨fr0, s, w, fr2, hent0, Steps.trans hst0 (.step hst1 (.refl _ _ _)), ?_⟩
      refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
        by simp [fr2, Frame.succ, fr1, fr0, frame0, hentb, hblk0],
        by simp [fr2, Frame.succ, fr1, fr0, frame0, hstmts], htmN, ?_⟩
      simp [RetVal, fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, hnr, hv3lt]

/-- `core::ptr::cast<u8, u256>`: identity on pointer on both U and N. -/
theorem castPtr_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {vU : Fe.Sonatina.H.Val} {addr : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} {s : InterpState} {w : World} {rest : List Frame}
    (hok : castPtrOk P S.module gU gN = true)
    (hrun : ExecFunc S I gU [vU] st o) :
    o = .ret [vU] st ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ptr addr] #[] rest s w (.ptr addr) s w := by
  unfold castPtrOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hu, hnc⟩ := hok
  refine ⟨idWordU_sound hu hrun, ?_⟩
  cases hbN : bodyOf P gN with
  | none => simp [hbN] at hnc
  | some body =>
    rw [hbN] at hnc
    simp only [Bool.and_eq_true, beq_iff_eq] at hnc
    obtain ⟨⟨hsb, _⟩, hblk0⟩ := hnc
    cases h0 : body.blocks[0]? with
    | none => simp [h0] at hblk0
    | some blk =>
      rw [h0] at hblk0
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hblk0
      obtain ⟨_, hst⟩ := hblk0
      split at hst; swap; · cases hst
      rename_i sid1 v1 f0 sid2 v2 pc toTy nr hss htm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
      obtain ⟨⟨⟨⟨⟨hv1lt, hv2lt⟩, hf0⟩, hpc⟩, hnr⟩, htoPtr⟩ := hst
      unfold isMemPtrTy at htoPtr
      cases htiTo : P.types[toTy]? with
      | none => simp [htiTo] at htoPtr
      | some tiTo =>
        rw [htiTo] at htoPtr; dsimp only at htoPtr
        split at htoPtr; swap; · cases htoPtr
        rename_i ptTy hkindTo
        have hfl : NoFlags body := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
          exact simpleNoFlags_noFlags hsb.1.1.2
        have hentb : body.entry = 0 := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
        have hv0lt : 0 < body.values.size := by
          unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
        have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
          (s := s) (w := w) (v0 := .ptr addr) hbN hsb (fun _ _ h => by simp at h)
        let fr0 := (frame0 gN body #[] s.cells.size).setVal 0 (.ptr addr)
        have hstmts : blk.statements =
            #[⟨sid1, .define v1 (.forward f0)⟩, ⟨sid2, .define v2 (.pointerCast pc toTy)⟩] := by
          have := congrArg Array.mk hss; simpa using this
        have hat0 : AtStmt fr0 blk ⟨sid1, .define v1 (.forward f0)⟩ :=
          ⟨hfl, by simp [fr0, frame0, hentb, h0], by simp [fr0, frame0, hstmts], rfl⟩
        have hst0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I) (rest := rest) (s := s) (w := w) (val := .ptr addr)
          hat0 (by simp [hf0, fr0, Frame.setVal, frame0, hv0lt]) (by simp [fr0, Frame.setVal, frame0, hv1lt])
        let fr1 := (fr0.setVal v1 (.ptr addr)).succ
        have hat1 : AtStmt fr1 blk ⟨sid2, .define v2 (.pointerCast pc toTy)⟩ :=
          ⟨hfl, by simp [fr1, Frame.succ, fr0, frame0, hentb, h0], by simp [fr1, Frame.succ, fr0, frame0, hstmts], rfl⟩
        have hst1 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w ⟨(fr1.setVal v2 (.ptr addr)).succ :: rest⟩ s w := by
          unfold StepTo; rw [step_atStmt P _ hat1]
          have hv1 : fr1.env[pc.value]? = some (some (.ptr addr)) := by
            simp [hpc, fr1, Frame.succ, Frame.setVal, fr0, frame0, hv1lt]
          have hv2 : v2 < fr1.env.size := by simp [fr1, Frame.succ, Frame.setVal, fr0, frame0, hv2lt]
          have hevPc : (evalExpr P (specHost regionLen creations) fr1 (.pointerCast pc toTy) :
              InterpM Fe.EVM.Env World (Value × Frame)) = pure (.ptr addr, fr1) := by
            simp [evalExpr, Frame.value, hv1, typeInfo, htiTo, hkindTo]
          simp only [execStatement, statementWork, hevPc, pure_bind, define_eq hv2,
            next_eq (fr := fr1.setVal v2 (.ptr addr)) hat1.flags hat1.block hat1.stmt]
          rfl
        let fr2 := (fr1.setVal v2 (.ptr addr)).succ
        refine ⟨fr0, s, w, fr2, hent0, .step hst0 (.step hst1 (.refl _ _ _)), ?_⟩
        refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
          by simp [fr2, Frame.succ, fr1, fr0, frame0, hentb, h0],
          by simp [fr2, Frame.succ, fr1, fr0, frame0, hstmts], htm, ?_⟩
        simp [RetVal, fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, hnr, hv2lt]

/-- `core::abi::store_word`: stores 32-byte big-endian word `val` at `e.addr + off` on both U and N. -/
theorem abiStoreWord_sound {S : HSection} {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {gU : String} {gN : FuncId} {e : HeapEntry} {b off val : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut} {G : W} {s : InterpState} {w : World} {rest : List Frame}
    (hok : abiStoreWordOk P S.module gU gN = true)
    (hrel : StRel G s w st) (he : e ∈ G.heap) (hb : e.block = b)
    (hfit : off + 32 ≤ e.len) (hval : val < 2 ^ 256)
    (hrun : ExecFunc S I gU [.ptr b off, .int 256 val] st o) :
    let w' : World := { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + off) 32 }
    let st' : Fe.Sonatina.H.State := st.write (.at b off) (Fe.Sonatina.H.Val.int 256 val).cells
    let G' : W := { G with written := (b, off, off + 32) :: G.written }
    o = .ret [] st' ∧
    G ≤ G' ∧
    StRel G' s w' st' ∧
    (∀ j, off ≤ j → j < off + 32 → Written G' b j) ∧
    ReturnsTo P (specHost regionLen creations) I gN #[.ptr (e.addr + off), .int val] #[] rest s w unitValue s w' := by
  unfold abiStoreWordOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨htgt, hok⟩ := hok
  split at hok; swap; · cases hok
  rename_i v0 v1 b1 body hus hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hsb, _⟩, hrest⟩ := hok
  split at hrest; swap; · cases hrest
  rename_i vCast castU a0 vCast' a1 blk hbdU htmU hblk0
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
  obtain ⟨⟨⟨⟨ha0, hvCast'⟩, ha1⟩, _⟩, hstN⟩ := hrest
  rw [ha0, hvCast', ha1] at hbdU
  split at hstN; swap; · cases hstN
  rename_i sid1 vBe sp1 toBeN args1 effs1 sid2 vCp sp2 castN args2 effs2 sid3 pl sval sid4 vUnit hssN htmN
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Array.isEmpty_iff] at hstN
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvBeLt, hvCpLt⟩, hvUnitLt⟩, hvBe0⟩, hvCpBe⟩, hca1⟩, hca2⟩,
    hplBase⟩, hplPath⟩, hsval⟩, hplInt⟩, hplLay⟩, hvCpTy⟩, htoBe⟩, hcastOk⟩ := hstN
  have hvBe0 : vBe ≠ 0 := bne_iff_ne.mp hvBe0
  have hvCpBe : vCp ≠ vBe := bne_iff_ne.mp hvCpBe
  obtain ⟨na1, rfl, rfl, hna1⟩ := callArgsIs_1 hca1
  obtain ⟨na0, rfl, rfl, hna0⟩ := callArgsIs_1 hca2
  have hcastBodySome : (nBodyOf P castN).isSome = true := by
    unfold castPtrOk bodyOf at hcastOk
    cases h : nBodyOf P castN <;> simp [h] at hcastOk ⊢
  have hms := StRel.mstoreWord hrel he hb hfit hval
  obtain ⟨hrange, hmemFit, haddrLt, hGle, hrel', hwr'⟩ := hms
  -- U execution
  obtain ⟨fU, env0, _, _, hnd, hb1, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
  have hv01 : v0 ≠ v1 := by
    simp only [hbdU, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.1 (Or.inl h)
  have hvCast1 : vCast ≠ v1 := by
    simp only [hbdU, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd
    exact fun h => hnd.2.1 (Or.inl h.symm)
  have henv0 := bindVals_empty_two hbind; subst henv0
  obtain ⟨boU, hbodyU, hresU⟩ := hblocks_step_body hb1 hph1 hblks
  rw [hbdU] at hbodyU
  let fr0 := ((frame0 gN body #[] s.cells.size).setVal 0 (.ptr (e.addr + off))).setVal 1 (.int val)
  let fr1 := (fr0.setVal vBe (.int val)).succ
  have hev0 : evalOp ((({} : HEnv).insert v0 (.ptr b off)).insert v1 (.int 256 val)) (.var v0) = some (.ptr b off) := by
    simp only [evalOp]; rw [insert_ne (Ne.symm hv01)]; simp
  rcases hbody_call_step (vs := [.ptr b off]) hbodyU (by simp [List.mapM_cons, List.mapM_nil, hev0]) with
    ⟨vals1, st1, env1, hcallCast, hbind1, hbody2⟩ | ⟨out, hcallCast, _⟩
  swap
  · obtain ⟨hretCast, _⟩ := castPtr_sound (P := P) (regionLen := regionLen) (creations := creations)
      (addr := e.addr + off) (rest := []) (s := s) (w := w) hcastOk hcallCast
    cases hretCast
  obtain ⟨hretCast, hretCastN⟩ := castPtr_sound (P := P) (regionLen := regionLen) (creations := creations)
    (addr := e.addr + off) (rest := { fr1 with work := [], pending := some ⟨.define vCp, #[]⟩ } :: rest)
    (s := s) (w := w) hcastOk hcallCast
  cases hretCast
  have henv1 := bindVals_one_insert hbind1
  have hevCast : evalOp env1 (.var vCast) = some (.ptr b off) := by
    rw [henv1]; simp [evalOp]
  have hev1 : evalOp env1 (.var v1) = some (.int 256 val) := by
    rw [henv1]; simp only [evalOp]; rw [insert_ne hvCast1]; simp
  have htyVal : Fe.Sonatina.H.Ty.value (.int 256) = true := by decide
  have hfitsVal : (Fe.Sonatina.H.Val.int 256 val).fits (.int 256) = true := by
    unfold Fe.Sonatina.H.Val.fits; simp; exact hval
  have hsi2 : stepInst S.ctx I env1 st (.base (.mstore (.var vCast) (.var v1) (.int 256))) =
      .ok [] (st.write (.at b off) (Fe.Sonatina.H.Val.int 256 val).cells) := by
    simp [stepInst, hevCast, hev1, hrange, Fe.Sonatina.H.Val.isScalar, htyVal, hfitsVal]
  obtain ⟨env2, hbind2, hbody3⟩ := hbody_inst_ok hbody2 hsi2
  have hcont := hbody_nil_eq hbody3; subst hcont
  refine ⟨?_, hGle, hrel', fun j hlo hhi => by have := hwr' (j - off) (by omega); rwa [Nat.add_sub_cancel' hlo] at this, ?_⟩
  · rcases hresU with ⟨_, ht, _⟩ | ⟨vals, ht, ho⟩ | ⟨_, ht, _⟩
    · rw [htmU] at ht; simp [stepTerm] at ht
    · rw [htmU] at ht; simp [stepTerm] at ht; subst ht; exact ho
    · rw [htmU] at ht; simp [stepTerm] at ht
  · -- N execution
    cases hfnBe : P.funcs[toBeN]? with
    | none => simp [hfnBe] at htoBe
    | some fnBe =>
      rw [hfnBe] at htoBe; dsimp only at htoBe
      split at htoBe; swap; · cases htoBe
      rename_i psBe resBe tyArgsBe hfkBe
      simp only [Bool.and_eq_true, beq_iff_eq] at htoBe
      obtain ⟨hpszBe, hp0Be⟩ := htoBe
      have hfl : NoFlags body := by
        unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
        exact simpleNoFlags_noFlags hsb.1.1.2
      have hentb : body.entry = 0 := by
        unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb; exact hsb.1.1.1.1.1.1
      have hvlt : 2 ≤ body.values.size := by
        unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; exact hsb.1.2
      have hent0 := enterSimpleBody2 (host := specHost regionLen creations) (I := I)
        (s := s) (w := w) (v0 := .ptr (e.addr + off)) (v1 := .int val) hbN hsb (fun _ _ h => by simp at h)
      have hstmts : blk.statements =
          #[⟨sid1, .define vBe (.call sp1 toBeN #[na1] #[])⟩,
            ⟨sid2, .define vCp (.call sp2 castN #[na0] #[])⟩,
            ⟨sid3, .store pl sval⟩,
            ⟨sid4, .define vUnit (.const (.value .unit))⟩] := by
        have := congrArg Array.mk hssN; simpa using this
      have hat0 : AtStmt fr0 blk ⟨sid1, .define vBe (.call sp1 toBeN #[na1] #[])⟩ :=
        ⟨hfl, by simp [fr0, frame0, hentb, hblk0], by simp [fr0, frame0, hstmts], rfl⟩
      have hfr0_1 : fr0.env[1]? = some (some (.int val)) := by
        simp [fr0, Frame.setVal, frame0, show 1 < body.values.size by omega]
      have hargs0 : (#[na1] : Array Fe.IR.Operand).mapM (fun o => fr0.value o.value) =
          (pure #[.int val] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp [Frame.value, hna1, hfr0_1]
      have hps0 := array_getElem?_bang (a := psBe) (i := 0) (by omega)
      have hpsEq := array_eq_singleton hpszBe hps0
      have hscBe : (scalarArgs P (specHost regionLen creations) false psBe #[.int val] :
          InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
          pure (#[unwrapViewTy P psBe[0]!], #[.int val]) := by
        rw [hpsEq]
        exact scalarArgs_1_nonRef (P := P) (host := specHost regionLen creations)
          (p0 := psBe[0]!) (v0 := .int val) (by rintro ⟨_, h⟩; cases h) (isIntTy_unwrap_isSome hp0Be)
      have htoBeExec :
          ((intrinsic P (specHost regionLen creations) (.builtin .ToBigEndian) psBe resBe tyArgsBe
              #[.int val]).run s).run.exec I w = some (.ok (.ok (.int val, s), w)) := by
        unfold intrinsic
        rw [hpsEq]
        have hscBe' : (scalarArgs P (specHost regionLen creations) false #[psBe[0]!] #[.int val] :
            InterpM Fe.EVM.Env World (Array TypeId × Array Value)) =
            pure (#[unwrapViewTy P psBe[0]!], #[.int val]) := by
          rw [← hpsEq]; exact hscBe
        simp only [show (#[psBe[0]!].size != #[Value.int val].size) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, hscBe', pure_bind, htgt, beq_self_eq_true,
          show (#[unwrapViewTy P psBe[0]!][0]? <|> some resBe) = some (unwrapViewTy P psBe[0]!) from rfl,
          show (#[Value.int val])[0]? = some (.int val) from rfl, expectSome_some,
          StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
      have hnhBe : Fe.IR.Builtin.ToBigEndian ≠ .ReturnData ∧ Fe.IR.Builtin.ToBigEndian ≠ .ReturnWord ∧
          Fe.IR.Builtin.ToBigEndian ≠ .Stop ∧ Fe.IR.Builtin.ToBigEndian ≠ .SelfDestruct ∧ Fe.IR.Builtin.ToBigEndian ≠ .Clear :=
        ⟨by decide, by decide, by decide, by decide, by decide⟩
      have hst0 := step_call_builtin_define (rest := rest) (s := s) (w := w)
        hat0 hargs0 hfnBe hfkBe hnhBe hscBe htoBeExec (by simp [fr0, Frame.setVal, frame0, hvBeLt])
      have hat1 : AtStmt fr1 blk ⟨sid2, .define vCp (.call sp2 castN #[na0] #[])⟩ :=
        ⟨hfl, by simp [fr1, Frame.succ, fr0, frame0, hentb, hblk0], by simp [fr1, Frame.succ, fr0, frame0, hstmts], rfl⟩
      have hfr1_0 : fr1.env[0]? = some (some (.ptr (e.addr + off))) := by
        simp [fr1, Frame.succ, Frame.setVal, fr0, frame0, hvBe0, show 0 < body.values.size by omega]
      have hargs1 : (#[na0] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
          (pure #[.ptr (e.addr + off)] : InterpM Fe.EVM.Env World (Array Value)) := by
        simp [Frame.value, hna0, hfr1_0]
      have hst1 := steps_call_body_define hat1 hargs1 hcastBodySome
        (by simp [fr1, Frame.succ, Frame.setVal, fr0, frame0, hvCpLt]) rfl hretCastN
      let fr2 := (fr1.setVal vCp (.ptr (e.addr + off))).succ
      have hat2 : AtStmt fr2 blk ⟨sid3, .store pl sval⟩ :=
        ⟨hfl, by simp [fr2, Frame.succ, fr1, fr0, frame0, hentb, hblk0],
         by simp [fr2, Frame.succ, fr1, fr0, frame0, hstmts], rfl⟩
      cases hviCp : body.values[vCp]? with
      | none => simp [hviCp] at hvCpTy
      | some viCp =>
        rw [hviCp] at hvCpTy; dsimp only at hvCpTy
        unfold isMemPtrTy at hvCpTy
        cases htiCp : P.types[viCp.ty]? with
        | none => simp [htiCp] at hvCpTy
        | some tiCp =>
          rw [htiCp] at hvCpTy; dsimp only at hvCpTy
          split at hvCpTy; swap; · cases hvCpTy
          rename_i ptTy hkindCp
          obtain ⟨tiPl, htiPl, hkindPl⟩ := isIntTy_spec hplInt
          unfold isMemLayout32 at hplLay
          rw [htiPl] at hplLay; dsimp only at hplLay
          cases hmlPl : tiPl.memory with
            | none => simp [hmlPl] at hplLay
            | some mlPl =>
              rw [hmlPl] at hplLay
              simp only [beq_iff_eq] at hplLay
              have hfr2_vBe : fr2.env[vBe]? = some (some (.int val)) := by
                simp [fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, hvCpBe, hvBeLt]
              have hfr2_vCp : fr2.env[vCp]? = some (some (.ptr (e.addr + off))) := by
                simp [fr2, Frame.succ, Frame.setVal, fr1, fr0, frame0, hvCpLt]
              have hvalS : (fr2.value sval.value : InterpM Fe.EVM.Env World Value) = pure (.int val) := by
                simp [Frame.value, hsval, hfr2_vBe]
              have hplBaseEq : pl.base = .deref vCp := by
                cases hbb : pl.base with
                | deref v =>
                  rw [hbb] at hplBase
                  have hv : v = vCp := beq_iff_eq.mp (by exact hplBase)
                  subst hv; rfl
                | _ => rw [hbb] at hplBase; cases hplBase
              have hpb : (placeBase P fr2 pl : InterpM Fe.EVM.Env World (Ref × TypeId × List Step × Frame)) =
                  pure (.host .memory (e.addr + off) none, ptTy, [], fr2) := by
                unfold placeBase
                rw [hplBaseEq, hplPath]
                have hfvCp : (fr2.value vCp : InterpM Fe.EVM.Env World Value) = pure (.ptr (e.addr + off)) := by
                  simp [Frame.value, hfr2_vCp]
                have hvtCp : (fr2.valueTy vCp : InterpM Fe.EVM.Env World TypeId) = pure viCp.ty := by
                  simp [Frame.valueTy, fr2, Frame.succ, fr1, fr0, frame0, hviCp]
                simp [hfvCp, hvtCp, typeInfo, htiCp, hkindCp]
              let w' : World := { w with memory := (Fe.Sem.natBytes val 32).write 0 w.memory (e.addr + off) 32 }
              let fr2a := { fr2 with work := [.walk (.host .memory (e.addr + off) none) ptTy [] (.store pl.ty (.int val))] }
              let fr2b := { fr2 with work := [.finish] }
              have hst2a : StepTo P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s w ⟨fr2a :: rest⟩ s w := by
                unfold StepTo; rw [step_atStmt P _ hat2]
                simp only [execStatement, statementWork, hvalS, hpb, pure_bind]
                rfl
              have hstoreExec :
                  ((storeRef P (specHost regionLen creations) (.host .memory (e.addr + off) none) pl.ty (.int val)).run s).run.exec I w =
                  some (.ok (.ok ((), s), w')) := by
                have hpat : (Sem.IntTy.mk 256 false).pattern val = val := by
                  dsimp only [Sem.IntTy.pattern]; omega
                unfold storeRef storeBytes
                simp only [typeInfo, htiPl, expectSome_some, pure_bind, memLayout, hmlPl, hkindPl, hplLay, hpat,
                  liftHost]
                dsimp only [Fe.EVM.specHost, Fe.EVM.mstoreBytes]
                simp only [StateT.run, ExceptT.run, ExceptT.mk, UInt256.toNat_ofNat_of_lt haddrLt, natBytes_size]
                rfl
              have hst2b : StepTo P (specHost regionLen creations) I ⟨fr2a :: rest⟩ s w ⟨fr2b :: rest⟩ s w' := by
                unfold StepTo
                simp only [Sem.step, stepWork, fr2a, hat2.block, expectSome_some, walkPlain, afterPlace,
                  map_eq_pure_bind, bind_assoc, pure_bind, StateT.run_bind, StateT.run_pure,
                  ExceptT.run_bind, ExceptT.run_pure, Fe.M.exec_bind, hstoreExec, Fe.M.exec_pure]
                rfl
              have hst2c : StepTo P (specHost regionLen creations) I ⟨fr2b :: rest⟩ s w' ⟨fr2.succ :: rest⟩ s w' := by
                unfold StepTo
                have hnx : (fr2b.next : InterpM Fe.EVM.Env World Frame) = pure fr2.succ :=
                  next_eq (fr := fr2b) hat2.flags hat2.block hat2.stmt
                simp only [Sem.step, stepWork, fr2b, hat2.block, hnx, pure_bind]
                rfl
              let fr3 := fr2.succ
              have hat3 : AtStmt fr3 blk ⟨sid4, .define vUnit (.const (.value .unit))⟩ :=
                ⟨hfl, by simp [fr3, Frame.succ, fr2, fr1, fr0, frame0, hentb, hblk0],
                 by simp [fr3, Frame.succ, fr2, fr1, fr0, frame0, hstmts], rfl⟩
              have hst3 := step_define_const (P := P) (host := specHost regionLen creations) (I := I) (rest := rest)
                (s := s) (w := w') hat3 (evalExpr_sconstUnit rfl)
                (by simp [fr3, Frame.succ, fr2, Frame.setVal, fr1, fr0, frame0, hvUnitLt])
              let fr4 := (fr3.setVal vUnit unitValue).succ
              refine ⟨fr0, s, w, fr4, hent0,
                .step hst0 (Steps.trans hst1 (.step hst2a (.step hst2b (.step hst2c (.step hst3 (.refl _ _ _)))))), ?_⟩
              refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, none,
                by simp [fr4, Frame.succ, fr3, fr2, fr1, fr0, frame0, hentb, hblk0],
                by simp [fr4, Frame.succ, fr3, fr2, fr1, fr0, frame0, hstmts], htmN, rfl⟩

end Fe.Link2.Events
