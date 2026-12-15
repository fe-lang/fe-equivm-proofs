import Fe.Sonatina.Link2.HeapWalkSound
import Fe.Sonatina.Link2.Entry

/-!
# The prologue of a function of the heap tier

The prologue makes an object for each local slot the plan holds in one.  `StRel.addObj` and `Inv.addObj` put the slot's
cell in the object: the cell is empty (`enter_empty`), as the object's bytes are.  The object is put in the ghost world
as an array of words, a layout every module gives the same size.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection BOut FOut MByte stepTerm bindVals evalOp
  ExecBody ExecBlocks ExecFunc)

/-! ## A new object -/

section AddObj

variable {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {cid blk : Nat} {cs : Fields}

/-- The entry of a flat object in the ghost world. -/
def flatEntry (cid blk : Nat) (cs : Fields) : ObjEntry := ⟨cid, blk, .agg cs, .array (.int 256) cs.len⟩

/-- `G` with an object more. -/
def addObj (G : W) (cid blk : Nat) (cs : Fields) : W := { G with objs := flatEntry cid blk cs :: G.objs }

theorem le_addObj : G ≤ addObj G cid blk cs :=
  ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun _ h => h, rfl, rfl, Nat.le_refl _, rfl⟩

/-- A related value stays related in a ghost world that holds the objects and the heap of the first, and keeps and
    freezes the full cells the first does. -/
theorem ValRel.grow {G G' : W} {s : InterpState} (ho : G.objs ⊆ G'.objs) (hh : G.heap ⊆ G'.heap)
    (hst : G'.structs = G.structs)
    (hkeep : ∀ id x, s.cells[id]? = some (some x) → (id ∈ G.frozen ∨ ¬ ∃ e ∈ G.objs, e.cell = id) →
      id ∈ G'.frozen ∨ ¬ ∃ e ∈ G'.objs, e.cell = id)
    (hfr : ∀ id x, s.cells[id]? = some (some x) → id ∉ G.frozen → id ∉ G'.frozen) (c : Class) :
    ∀ {x : Value} {h : Option Fe.Sonatina.H.Val}, ValRel G s c x h → ValRel G' s c x h := by
  intro x h
  refine Class.rec
    (motive_1 := fun c => ∀ (x : Value) (h : Option Fe.Sonatina.H.Val), ValRel G s c x h →
      ValRel G' s c x h)
    (motive_2 := fun cs' => ∀ (xs : List Value) (hs : List Fe.Sonatina.H.Val), FieldsRel G s cs' xs hs →
      FieldsRel G' s cs' xs hs)
    ?word ?erased ?erasedCap ?stateRef ?agg ?snap ?str ?zeroRef ?laneRef ?statePtr ?obj ?memWord ?nil ?cons c x h
  case agg =>
    intro cs ih x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | agg xs => cases v with
        | agg hs => exact ih _ _ hr
        | _ => exact hr
      | _ => cases v <;> exact hr
  case snap =>
    intro c ih x h hr
    cases x with
    | ref r => cases r with
      | cell id path =>
        obtain ⟨hcell, y, v, hy, hv, hr'⟩ := hr
        exact ⟨hkeep id y hy hcell, y, v, hy, hv, ih _ _ hr'⟩
      | _ => cases h with
        | none => exact hr
        | some v => cases v <;> exact hr
    | _ => cases h with
      | none => exact hr
      | some v => cases v <;> exact hr
  case obj =>
    intro c _ x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r with
        | cell id path => cases v with
          | ptr blk o =>
            obtain ⟨hnf, ⟨y, hy⟩, e, he, hc, hb, hp⟩ := hr
            exact ⟨hfr id y hy hnf, ⟨y, hy⟩, e, ho he, hc, hb, by rw [hst]; exact hp⟩
          | _ => exact hr
        | _ => cases v <;> exact hr
      | _ => cases v <;> exact hr
  case memWord =>
    intro x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ptr n => cases v with
        | ptr blk o =>
          obtain ⟨e, he, rest⟩ := hr
          exact ⟨e, hh he, rest⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case nil =>
    intro xs hs hr
    cases xs <;> cases hs <;> exact hr
  case cons =>
    intro c cs ih₁ ih₂ xs hs hr
    cases xs <;> cases hs
    case cons.cons => exact ⟨ih₁ _ _ hr.1, ih₂ _ _ hr.2⟩
    all_goals exact hr
  all_goals
    intros
    rename_i x h hr
    cases h with
    | none => cases x with
      | ref r => cases r with
        | host _ _ l => cases l <;> exact hr
        | _ => exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r with
        | host _ _ l => cases l <;> cases v <;> exact hr
        | _ => cases v <;> exact hr
      | _ => cases v <;> exact hr

/-- A related value stays related when an empty cell is put in an object. -/
theorem ValRel.addObj (hc : s.cells[cid]? = some none) (c : Class) {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s c x h) : ValRel (addObj G cid blk cs) s c x h := by
  refine ValRel.grow (G := G) (G' := Fe.Link2.addObj G cid blk cs) (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
    rfl (fun id y hy hcell => ?_) (fun _ _ _ h => h) c hr
  refine hcell.imp (fun h => h) fun hno ⟨e, he, hce⟩ => ?_
  rcases List.mem_cons.mp he with rfl | he
  · subst hce
    rw [show (flatEntry cid blk cs).cell = cid from rfl, hc] at hy
    cases hy
  · exact hno ⟨e, he, hce⟩

theorem flat_cellFree : ∀ {cs : Fields}, cs.flat = true → cs.cellFree = true
  | .nil, _ => rfl
  | .cons c cs, h => by
    simp only [Fields.flat, Bool.and_eq_true] at h
    simp only [Fields.cellFree, Bool.and_eq_true]
    refine ⟨?_, flat_cellFree h.2⟩
    rcases Class.flatField_inv h.1 with ⟨_, rfl⟩ | rfl <;> rfl

/-- The array of words a flat object is put in the ghost world as, in any module. -/
theorem flat_array (structs : List (String × List Fe.Sonatina.Ty)) (hf : cs.flat = true) :
    tyMatchesClass structs Fe.Sonatina.H.sizeFuel (.array (.int 256) cs.len) (.agg cs) = true := by
  have key : ∀ {fuel : Nat} {cs : Fields}, cs.flat = true →
      matchFields (tyMatchesClass structs fuel) (List.replicate cs.len (.int 256)) cs = true := by
    intro fuel cs
    induction cs using Fields.rec (motive_1 := fun _ => True) with
    | nil => intro _; rfl
    | cons c cs _ ih =>
      intro h
      simp only [Fields.flat, Bool.and_eq_true] at h
      simp only [Fields.len, List.replicate_succ, matchFields, ih h.2, Bool.and_true]
      rcases Class.flatField_inv h.1 with ⟨_, rfl⟩ | rfl
      · cases fuel <;> rfl
      · cases fuel <;> rfl
    | _ => trivial
  simp only [Fe.Sonatina.H.sizeFuel, tyMatchesClass, key hf, Bool.and_true]
  rfl

/-- The block an `obj.alloc` made holds an empty cell. -/
theorem StRel.addObj (hrel : StRel G s w st) (hc : s.cells[cid]? = some none) (hno : ∀ e ∈ G.objs, e.cell ≠ cid)
    (hf : cs.flat = true) (h0 : 0 < cs.len) {n addr : Nat} {fresh : List UInt8} (hn : n = 32 * cs.len)
    (ha : Fe.Sonatina.H.AddrOk addr n) (hfr : fresh.length = n) :
    StRel (addObj G cid st.blocks.size cs) s w (st.allocObj n addr fresh) := by
  have hsz : st.blocks.size ≤ (st.allocObj n addr fresh).blocks.size := by simp [Fe.Sonatina.H.State.allocObj]
  have hb : ∀ b, b < st.blocks.size → (st.allocObj n addr fresh).blocks[b]? = st.blocks[b]? := fun b hlt => by
    simp [Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hlt, hlt]
  have h := hrel.keepBlocks (st' := st.allocObj n addr fresh) rfl rfl hsz hb
  have hnew : (st.allocObj n addr fresh).blocks[st.blocks.size]? =
      some ⟨n, (fresh.map MByte.unw).toArray, addr, .obj⟩ := by
    simp [Fe.Sonatina.H.State.allocObj]
  have hty := flat_array G.structs hf
  obtain ⟨_, -, -, -, -, hsize⟩ := flat_ty (fuel := 63) hf h0 hty
  have hne : ∀ e ∈ G.objs, e.block ≠ st.blocks.size := fun e he => by
    obtain ⟨_, _, blk, hblk, _⟩ := hrel.objs.block e he
    exact Nat.ne_of_lt (Array.getElem?_eq_some_iff.mp hblk).1
  refine ⟨h.world, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨h.heap.block, h.heap.inj, h.heap.disj, h.heap.inMem, h.heap.bytes,
    h.heap.size, h.heap.memGe, h.heap.memLt⟩, h.writtenLt, h.objWritten, h.req, h.sum⟩
  · exact List.pairwise_cons.mpr ⟨fun e he => ⟨(hno e he).symm, (hne e he).symm⟩, h.objs.inj⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact flat_cellFree hf
    · exact h.objs.cellFree e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hty
    · exact h.objs.tyMatch e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · intro blk hblk c hcm b' o' i hfrag
      rw [show (flatEntry cid st.blocks.size cs).block = st.blocks.size from rfl, hnew] at hblk
      cases hblk
      simp only [List.mem_toArray, List.mem_map] at hcm
      obtain ⟨_, _, rfl⟩ := hcm
      cases hfrag
    · exact h.objs.frags e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨n, by rw [hn]; exact hsize, ⟨n, _, addr, .obj⟩, hnew, rfl, rfl, by simp [hfr], ?_⟩
      exact Nat.lt_of_le_of_lt (Nat.le_add_left n addr) ha.2
    · exact h.objs.block e he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨none, hc, fun n' hn' => ?_⟩
      obtain rfl : n' = n := by
        rw [hn]
        exact (Option.some.inj (hsize.symm.trans hn')).symm
      rw [List.all_eq_true]
      intro c hcm
      simp only [Fe.Sonatina.H.State.cellsAt, show (flatEntry cid st.blocks.size cs).block = st.blocks.size from rfl,
        hnew, List.mem_map, List.mem_range] at hcm
      obtain ⟨i, hi, rfl⟩ := hcm
      have hlt : 0 + i < (fresh.map MByte.unw).toArray.size := by simp [hfr, hi]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
      simp
    · obtain ⟨x, hx, hrest⟩ := h.objs.cell e he
      refine ⟨x, hx, ?_⟩
      cases x with
      | none => exact hrest
      | some v =>
        obtain ⟨n', hv, h1, h2, h3, h4⟩ := hrest
        exact ⟨n', hv, h1, h2, h3, ValRel.addObj hc _ h4⟩

/-- The plan with root `k` in the object U holds as `u`. -/
def withRoot (r : FnRec) (k : RootId) (u : Nat) : FnRec := { r with roots := (k, .obj u) :: r.roots }

theorem withRoot_root {r : FnRec} {k u j : Nat} :
    (withRoot r k u).root j = if j = k then some (.obj u) else r.root j := by
  simp only [withRoot, FnRec.root, List.lookup_cons]
  by_cases h : j = k
  · simp [h]
  · simp [h, beq_false_of_ne h]

theorem ssaSlot_withRoot {b : Body} {r : FnRec} {k u j : Nat} (h : ssaSlot b (withRoot r k u) j = true) :
    j ≠ k ∧ ssaSlot b r j = true := by
  unfold ssaSlot at h ⊢
  rw [withRoot_root] at h
  by_cases hjk : j = k
  · rw [if_pos hjk] at h
    simp at h
  · rw [if_neg hjk] at h
    exact ⟨hjk, h⟩

variable {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame} {env env' : HEnv} {a : Abs}

/-- A local slot's cell put in the object U made for it. -/
theorem Inv.addObj {k u : Nat} (h : Inv G s base P b r fr env a) (hssa : ssaSlot b r k = true)
    (hcell : fr.roots[k]? = some (some (.cell cid []))) (hc : s.cells[cid]? = some none) (hb : base ≤ cid)
    (hnf : cid ∉ G.frozen) (hu : u ∉ a.dU) (hag : ∀ j ∈ a.dU, env'[j]? = env[j]?)
    (he : env'[u]? = some (.ptr blk 0)) :
    Inv (addObj G cid blk cs) s base P b (withRoot r k u) fr env'
      { a with dU := u :: a.dU
               slots := { a.slots with slots := (k, .var u, .obj (.agg cs)) :: a.slots.slots } } := by
  have hroots := h.roots.agree fun j hj => hag j (h.varsIn j hj)
  refine ⟨h.work, h.pending, h.borrows, h.sessions, ?_, ?_, ?_, ?_, h.body, h.flags, h.envSize, h.baseLe, ?_, h.spent,
    h.extIn, ?_⟩
  · intro v c hv
    obtain ⟨x, hx, hr⟩ := h.vals v c hv
    exact ⟨x, hx, ValRel.addObj hc _ (by
      rw [show (withRoot r k u).val v = r.val v from rfl, bind_evalOp_agree (h.rho v c hv) hag]; exact hr)⟩
  · exact fun v c hv j hj => List.mem_cons_of_mem _ (h.rho v c hv j hj)
  · refine ⟨?_, ?_, ?_, hroots.rootProvs, ?_, ?_⟩
    · intro j info p hi hr
      rw [withRoot_root] at hr
      split at hr
      · cases hr
      · obtain ⟨bd, ref, h1, h2, h3⟩ := hroots.params j info p hi hr
        exact ⟨bd, ref, h1, h2, fun hp => ValRel.addObj hc _ (h3 hp)⟩
    · intro j hj
      obtain ⟨hjk, hj⟩ := ssaSlot_withRoot hj
      obtain ⟨id, h1, h2, h3, h4, h5⟩ := hroots.slots j hj
      refine ⟨id, h1, h2, h3, fun e he' => ?_, fun o c hl => ?_⟩
      · rcases List.mem_cons.mp he' with rfl | he'
        · exact fun hid => hjk (hroots.distinct j k id hj hssa h1 (by rw [hcell]; simp [← hid, flatEntry]))
        · exact h4 e he'
      · rw [List.lookup_cons, beq_false_of_ne hjk] at hl
        obtain ⟨h6, y, h7, h8⟩ := h5 o c hl
        exact ⟨h6, y, h7, ValRel.addObj hc _ h8⟩
    · intro j₁ j₂ id h₁ h₂
      exact hroots.distinct j₁ j₂ id (ssaSlot_withRoot h₁).2 (ssaSlot_withRoot h₂).2
    · intro j p ad hr
      rw [withRoot_root] at hr
      split at hr
      · cases hr
      · exact hroots.paramsLt j p ad hr
    · intro j z v c hr hl
      by_cases hjk : j = k
      · subst hjk
        simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, Fe.Sonatina.Operand.var.injEq,
          Class.obj.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        obtain ⟨-, info, hi, hs⟩ := ssaSlot_kind hssa
        exact ⟨by simp [hi, hs], flatEntry cid blk cs, List.mem_cons_self, hcell, hb, hnf, rfl, he⟩
      · rw [withRoot_root, if_neg hjk] at hr
        rw [List.lookup_cons, beq_false_of_ne hjk] at hl
        obtain ⟨h1, e, h2, h3⟩ := hroots.objSlots j z v c hr hl
        exact ⟨h1, e, List.mem_cons_of_mem _ h2, h3⟩
  · intro j hj
    simp only [rootVars, withRoot, List.filterMap_cons, List.mem_append, List.mem_cons] at hj
    rcases hj with hj | rfl | hj
    · exact List.mem_cons_of_mem _ (h.varsIn j (List.mem_append_left _ hj))
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.varsIn j (List.mem_append_right _ hj))
  · intro j off len hw
    obtain ⟨h1, h2⟩ := h.written j off len hw
    exact ⟨List.mem_cons_of_mem _ h1, fun blk o he => h2 blk o (by rwa [← hag j h1])⟩
  · intro v hv hcount c hcl
    obtain ⟨id, path, h1, h2⟩ := h.extSnaps v hv hcount c hcl
    exact ⟨id, path, h1, fun j hj => h2 j (ssaSlot_withRoot hj).2⟩

end AddObj

/-! ## A local slot is empty at the start of a call -/

section Enter

variable {P : Program} {effects : Array (Nat × Ref)}

theorem pushRoots_empty : ∀ (L : List RootInfo) (s : InterpState) (k : Nat) {info : RootInfo}, L[k]? = some info →
    slotRoot info = true →
    (pushRoots P effects s L).cells[s.cells.size + allocsBefore effects L k]? = some none
  | [], _, _, _, h, _ => by simp at h
  | i :: L, s, 0, info, h, hs => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have hk := pushRoots_keep P effects (pushRootStep P effects s i) L
    have hsz := pushRootStep_size P effects s i
    rw [if_pos (slotRoot_allocRoot hs)] at hsz
    simp only [pushRoots, allocsBefore, List.take_zero, List.filter_nil, List.length_nil, Nat.add_zero]
    rw [hk.2.1 s.cells.size (by omega) (.inr fun ⟨_, hm, _⟩ => nomatch hm)]
    unfold slotRoot at hs
    unfold pushRootStep
    split at hs
    · next hi => simp [hi]
    · next hi => simp [hi]
    · cases hs
  | i :: L, s, k + 1, info, h, hs => by
    simp only [List.getElem?_cons_succ] at h
    have ih := pushRoots_empty L (pushRootStep P effects s i) k h hs
    rw [pushRootStep_size] at ih
    simp only [pushRoots]
    have hidx : s.cells.size + allocsBefore effects (i :: L) (k + 1) =
        s.cells.size + (if allocRoot effects i = true then 1 else 0) + allocsBefore effects L k := by
      simp only [allocsBefore, List.take_succ_cons, List.filter_cons]
      split <;> simp <;> omega
    rw [hidx]
    exact ih

/-- A slot no input is put in is at an empty cell of the frame's own when a call starts. -/
theorem enter_empty {host : Fe.Host.Host Env World} {I : ExecutionEnv} {fid : FuncId} {func : Func} {owner : Owner}
    {proj dimpl : Bool} {res : TypeId} {b : Body} {r : FnRec} {params : List (Nat × Fe.Sonatina.Ty)} {W : W}
    {s s₀ : InterpState} {w w₀ : World} {args : Array Value} {vs : List Fe.Sonatina.H.Val} {fr : Frame}
    (hf : P.funcs[fid]? = some func) (hk : func.kind = .body owner proj dimpl res b)
    (hok : entryOk P b r params = true) (ha : ArgsRelB W s r args effects vs)
    (hent : EnterOk P host I fid args effects s w fr s₀ w₀) {k : Nat} {info : RootInfo}
    (hi : b.roots[k]? = some info) (hs : slotRoot info = true) (hno : noInput b k = true) :
    ∃ id, fr.roots[k]? = some (some (.cell id [])) ∧ s₀.cells[id]? = some none ∧ s.cells.size ≤ id := by
  have he := entryFacts hok
  unfold EnterOk at hent
  rw [enter_run hf hk he ⟨ha.1, ha.2.1, ha.2.2.1⟩] at hent
  have hfold : b.inputs.toList.foldl (stepInput P b args)
      (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList) = (fr, s₀) := by
    change some (Except.ok (Except.ok _, _)) = some (Except.ok (Except.ok (fr, s₀), w₀)) at hent
    simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hent
    exact hent.1
  have hslot0 : ∀ (k : Nat) (info : RootInfo), b.roots[k]? = some info → slotRoot info = true →
      (frame0 fid b effects s.cells.size).roots[k]? =
        some (some (.cell (s.cells.size + allocsBefore effects b.roots.toList k) [])) := fun k info hk hsr => by
    simp [frame0, rootsFrom_get effects _ _ _ (by simpa using hk : b.roots.toList[k]? = some info),
      rootRefAt_slot hsr]
  have hlt := allocsBefore_lt effects _ _ (by simpa using hi : b.roots.toList[k]? = some info) (slotRoot_allocRoot hs)
  refine ⟨s.cells.size + allocsBefore effects b.roots.toList k, ?_, ?_, Nat.le_add_right _ _⟩
  · have h := foldl_roots_keep (P := P) (b := b) (args := args) b.inputs.toList
      (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList) (by simpa [frame0] using hi)
      (slotRoot_kept hs) (hslot0 k info hi hs)
    rw [hfold] at h
    exact h
  · have h := foldl_cell_other (P := P) (b := b) (args := args) b.inputs.toList
      (frame0 fid b effects s.cells.size, pushRoots P effects s b.roots.toList)
      (c := s.cells.size + allocsBefore effects b.roots.toList k) (by simp only [pushRoots_size]; omega) ?_
    · rw [hfold] at h
      exact h.trans (pushRoots_empty _ _ _ (by simpa using hi) hs)
    · intro index sp sc k' hm hr
      have hne : k' ≠ k := by
        have := List.all_eq_true.mp hno _ hm
        simpa using this
      obtain ⟨info', hi', hs'⟩ : ∃ info, b.roots[k']? = some info ∧ slotRoot info = true := by
        rcases inputOk_cases (he.inputs _ hm) with ⟨_, _, _, _, _, heq, -⟩ | ⟨_, _, k', _, _, _, heq, -, hss, -⟩
        · simp at heq
        · simp only [Input.mk.injEq, InputKind.param.injEq, InputTarget.root.injEq] at heq
          obtain ⟨-, rfl⟩ := heq
          exact (ssaSlot_kind hss).2
      rw [hslot0 k' info' hi' hs'] at hr
      simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hr
      exact hne (allocsBefore_inj (effects := effects) (L := b.roots.toList) (by simpa using hi')
        (slotRoot_allocRoot hs') (by simpa using hi) (slotRoot_allocRoot hs) (by omega))

end Enter

/-! ## The prologue -/

section Prologue

variable {P : Program} {S : HSection} {I : ExecutionEnv} {b : Body} {G : W} {s : InterpState} {w : World} {base : Nat}
  {fr : Frame} {x x' : ProSt} {β : List Nat} {env env' : HEnv} {hs hs' : Fe.Sonatina.H.State} {pro : List (Nat × Nat)}

/-- Where the prologue stands: the frame before its first statement, `G₀` the ghost world it was made in, and the slots
    no object holds yet, at empty cells. -/
structure ProAt (P : Program) (b : Body) (base : Nat) (fr : Frame) (s : InterpState) (w : World) (G₀ : W)
    (β₀ : List Nat) (x : ProSt) (β : List Nat) (G : W) (env : HEnv) (hs : Fe.Sonatina.H.State) : Prop where
  inv : Inv G s base P b x.r fr env x.a
  facts : HFacts β x.F G env hs
  typed : Typed β G x.τ
  rel : StRel G s w hs
  pre : β₀ <+: β
  le : G₀ ≤ G
  keep : CellsKeep base s s G₀ G
  empty : ∀ k info, b.roots[k]? = some info → x.r.root k = some .ssa → slotRoot info = true → noInput b k = true →
    ∃ id, fr.roots[k]? = some (some (.cell id [])) ∧ s.cells[id]? = some none ∧ base ≤ id
  dead : ∀ d ∈ x.dead, ∃ blk, β[d]? = some blk ∧ ∀ e ∈ G₀.objs, e.block ≠ blk
  fresh : ∀ e ∈ G₀.objs, e.block < hs.blocks.size

theorem proStep_sound {G₀ : W} {β₀ : List Nat} {i : HStmt} {o : BOut}
    (h : ProAt P b base fr s w G₀ β₀ x β G env hs) (hfz : ∀ id ∈ G₀.frozen, id < base)
    (hok : proStep S.module.structs P b pro x i = some x') (hrun : InstRun S I env hs i o) :
    ∃ β' G' env' hs', o = .cont env' hs' ∧ ProAt P b base fr s w G₀ β₀ x' β' G' env' hs' := by
  unfold proStep at hok
  split at hok
  swap; · cases hok
  next dsts inst F'' u t ty F' hd hi hF =>
  obtain ⟨dsts, inst⟩ := i
  subst hd hi
  simp only [stepU, Option.map_map, Option.map_eq_some_iff, Function.comp] at hF
  obtain ⟨n, hn, rfl⟩ := hF
  cases hrun with
  | step hi => simp [Fe.Sonatina.H.stepInst] at hi
  | exit hi => simp [Fe.Sonatina.H.stepInst] at hi
  | ub hi => simp [Fe.Sonatina.H.stepInst] at hi
  | alloca hi => cases hi
  | malloc hi => cases hi
  | exhausted hi => cases hi
  | @objAlloc env' ty' n' addr fresh hi hn' ha hf hb =>
  cases hi
  rw [hn] at hn'
  cases hn'
  have henv := bindVals_one hb
  have hu : ∀ {u' : Nat}, u' = u → env'[u']? = some (.ptr hs.blocks.size 0) := by
    rintro _ rfl; rw [henv]; simp
  have hag : u ∉ x.a.dU → ∀ j ∈ x.a.dU, env'[j]? = env[j]? := fun hnu j hj => by
    rw [henv]; exact insert_ne fun he => hnu (he ▸ hj)
  have hpre : β₀ <+: β ++ [hs.blocks.size] := h.pre.trans (List.prefix_append _ _)
  have hdead : ∀ d ∈ x.dead, ∃ blk, (β ++ [hs.blocks.size])[d]? = some blk ∧ ∀ e ∈ G₀.objs, e.block ≠ blk := by
    intro d hd
    obtain ⟨blk, h1, h2⟩ := h.dead d hd
    exact ⟨blk, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h1).1]; exact h1, h2⟩
  have hfresh : ∀ e ∈ G₀.objs, e.block < (hs.allocObj n addr fresh).blocks.size := fun e he => by
    have := h.fresh e he
    simp only [Fe.Sonatina.H.State.allocObj, Array.size_push]
    omega
  have hlast : (β ++ [hs.blocks.size])[x.F.blks.length]? = some hs.blocks.size := by
    rw [← h.facts.len]; simp
  split at hok
  · -- the object of a local slot
    next k _ _ =>
    split at hok
    swap; · cases hok
    next info hinfo =>
    split at hok
    swap; · cases hok
    next c hkind hc =>
    split at hok
    swap; · cases hok
    next hcond =>
    obtain ⟨hnu, hssa, hflat, hty, hno⟩ := hcond
    cases hok
    obtain ⟨cs, rfl, hcf, h0⟩ := Class.flat_inv hflat
    have hsr : slotRoot info = true := by simp [slotRoot, hkind]
    have hss : ssaSlot b x.r k = true := by simp [ssaSlot, hssa, hinfo, hsr]
    obtain ⟨cid, h1, h2, h3⟩ := h.empty k info hinfo hssa hsr hno
    obtain ⟨id, h4, -, -, h5, -⟩ := h.inv.roots.slots k hss
    rw [h1] at h4
    simp only [Option.some.injEq, Ref.cell.injEq, and_true] at h4
    subst h4
    obtain ⟨_, -, -, -, -, hsize⟩ := flat_ty (fuel := 63) hcf h0 hty
    have hnf : cid ∉ G.frozen := by
      rw [h.le.2.2.2.1]
      exact fun hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hfz _ hm) h3)
    refine ⟨β ++ [hs.blocks.size], addObj G cid hs.blocks.size cs, env', _, rfl,
      h.inv.addObj hss h1 h2 h3 hnf hnu (hag hnu) (hu rfl), h.facts.objAlloc le_addObj ha hf hb, ?_,
      h.rel.addObj h2 h5 hcf h0 (Option.some.inj (hn.symm.trans hsize)) ha hf, hpre, W.le_trans h.le le_addObj, ?_, ?_,
      hdead, hfresh⟩
    · intro p c' hp
      rcases List.mem_cons.mp hp with hp | hp
      · cases hp
        exact ⟨_, List.mem_cons_self, hlast, rfl⟩
      · exact h.typed.mono (List.prefix_append _ _) le_addObj p c' hp
    · refine ⟨Nat.le_refl _, fun _ _ _ => rfl, fun e he hlt => ?_, fun _ _ y hy => ⟨y, hy⟩⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd h3 (Nat.not_le_of_lt hlt)
      · exact h.keep.2.2.1 e he hlt
    · intro k' info' hk' hr hs' hno'
      rw [show (_ : ProSt).r.root k' = (withRoot x.r k u).root k' from rfl, withRoot_root] at hr
      split at hr
      · cases hr
      · exact h.empty k' info' hk' hr hs' hno'
  · -- one for no slot
    split at hok
    swap; · cases hok
    next hnu =>
    cases hok
    have hinv := h.inv.bindDead (zs := [u]) (hag hnu)
    refine ⟨β ++ [hs.blocks.size], G, env', _, rfl, hinv, h.facts.objAlloc (W.le_refl G) ha hf hb,
      h.typed.mono (List.prefix_append _ _) (W.le_refl G), ?_, hpre, h.le, h.keep, h.empty, ?_, hfresh⟩
    · exact h.rel.keepBlocks rfl rfl (by simp [Fe.Sonatina.H.State.allocObj]) fun b hlt => by
        simp [Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hlt, hlt]
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨_, hlast, fun e he => Nat.ne_of_lt (h.fresh e he)⟩
      · exact hdead d hd

/-- The run of the whole prologue. -/
theorem proFold_sound {G₀ : W} {β₀ : List Nat} (hfz : ∀ id ∈ G₀.frozen, id < base) : ∀ {is : List HStmt} {x x' : ProSt}
    {β : List Nat} {G : W} {env : HEnv} {hs : Fe.Sonatina.H.State} {o : BOut},
    ProAt P b base fr s w G₀ β₀ x β G env hs → is.foldlM (proStep S.module.structs P b pro) x = some x' →
    ExecBody S I env is hs o →
    ∃ β' G' env' hs', o = .cont env' hs' ∧ ProAt P b base fr s w G₀ β₀ x' β' G' env' hs'
  | [], x, x', β, G, env, hs, o, h, hok, hrun => by
    cases hrun
    cases hok
    exact ⟨_, _, _, _, rfl, h⟩
  | i :: is, x, x', β, G, env, hs, o, h, hok, hrun => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hok
    obtain ⟨x₁, hok₁, hok⟩ := hok
    have hc : ∀ j ∈ [i], ∀ g ops, j.inst ≠ .base (.call g ops) := by
      intro j hj g ops he
      cases List.mem_singleton.mp hj
      simp [proStep, he] at hok₁
    rcases SegRun.of_execBody (seg := [i]) hc hrun with ⟨env₁, hs₁, h1, h2⟩ | ⟨out, rfl, h1⟩
    · obtain ⟨β', G', env', hs', he, h'⟩ := proStep_sound h hfz hok₁ h1.one
      cases he
      exact proFold_sound hfz h' hok h2
    · obtain ⟨_, _, _, _, he, -⟩ := proStep_sound h hfz hok₁ h1.one
      cases he

end Prologue

end Fe.Link2
