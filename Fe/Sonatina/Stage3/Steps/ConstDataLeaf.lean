import Fe.Sonatina.Stage3.Steps.ConstDataLoad
import Fe.Sonatina.Cfg.AggFactsV

/-!
# The leaf-by-leaf write of a constant (`s3/constdata`, the third way `obj.store` of a deferred aggregate is written)

The heap lemmas first: a write of the cells of a list is the writes of its consecutive parts (`write_append`), a write moves no
block's size (`range_write`), and the range of a part of a range is the range of the part (`range_sub`).
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

/-! ## Words and sizes -/

theorem foldlM_sizeOf_sum (structs : List (String × List Ty)) (f : Nat) :
    ∀ (tys : List Ty) (ws : List Nat) (a : Nat),
      (∀ t ∈ tys, ∀ w, words structs f t = some w → H.sizeOf structs f t = some (32 * w)) →
      tys.mapM (words structs f) = some ws →
      tys.foldlM (fun acc t => (acc + ·) <$> H.sizeOf structs f t) a = some (a + 32 * ws.sum)
  | [], ws, a, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [List.foldlM]
  | t :: tys, ws, a, hs, h => by
    simp only [List.mapM_cons] at h
    cases hw : words structs f t with
    | none => simp [hw] at h
    | some wt =>
      cases hl : tys.mapM (words structs f) with
      | none => simp [hw, hl] at h
      | some ws' =>
        simp [hw, hl] at h
        subst h
        have ht := hs t (List.mem_cons_self ..) wt hw
        have := foldlM_sizeOf_sum structs f tys ws' (a + 32 * wt) (fun t' ht' => hs t' (List.mem_cons_of_mem _ ht')) hl
        have e1 : ((fun x => a + x) <$> H.sizeOf structs f t) = some (a + 32 * wt) := by rw [ht]; rfl
        show (((fun x => a + x) <$> H.sizeOf structs f t) >>= fun s' =>
          tys.foldlM (fun acc t' => (acc + ·) <$> H.sizeOf structs f t') s') = _
        rw [e1]
        show tys.foldlM _ (a + 32 * wt) = _
        rw [this]
        simp only [List.sum_cons]
        congr 1
        omega

/-- A type with words has the size of its words. -/
theorem sizeOf_words (structs : List (String × List Ty)) :
    ∀ (f : Nat) (ty : Ty) (w : Nat), words structs f ty = some w → H.sizeOf structs f ty = some (32 * w) := by
  intro f
  induction f with
  | zero =>
    intro ty w h
    cases ty <;> simp_all [words, H.sizeOf]
  | succ f ih =>
    intro ty w h
    cases ty with
    | int bits => simp_all [words, H.sizeOf]
    | array e len =>
      simp only [words, Option.map_eq_some_iff] at h
      obtain ⟨we, hwe, rfl⟩ := h
      simp only [H.sizeOf, ih e we hwe, Option.map_some]
      congr 1
      rw [Nat.mul_left_comm]
    | struct name =>
      cases hs : structs.lookup name with
      | none => simp [words, hs] at h
      | some tys =>
        simp [words, hs, Option.bind_eq_some_iff] at h
        obtain ⟨ws, hm, rfl⟩ := h
        have := foldlM_sizeOf_sum structs f tys ws 0 (fun t _ w hw => ih t w hw) hm
        simp only [H.sizeOf, hs]
        show tys.foldlM _ 0 = _
        rw [this]
        simp
    | _ => simp [words] at h


/-! ## Writes -/

/-- The cells `cs` set from the offset `o`, as `State.write` sets them. -/
def setCells (a : Array MByte) (o : Nat) (cs : List MByte) : Array MByte :=
  cs.zipIdx.foldl (fun a (c, i) => a.set! (o + i) c) a

theorem setCells_zipIdx : ∀ (cs : List MByte) (a : Array MByte) (o m : Nat),
    (cs.zipIdx m).foldl (fun a (c, i) => a.set! (o + i) c) a = setCells a (o + m) cs
  | [], a, o, m => rfl
  | c :: cs, a, o, m => by
    have hR : setCells a (o + m) (c :: cs) = setCells (a.set! (o + m) c) (o + m + 1) cs := by
      have := setCells_zipIdx cs (a.set! (o + m + 0) c) (o + m) 1
      unfold setCells
      simp only [List.zipIdx_cons, List.foldl_cons]
      exact this
    rw [hR]
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [setCells_zipIdx cs _ o (m + 1), Nat.add_assoc]

theorem setCells_cons (a : Array MByte) (o : Nat) (c : MByte) (cs : List MByte) :
    setCells a o (c :: cs) = setCells (a.set! o c) (o + 1) cs := by
  have := setCells_zipIdx cs (a.set! (o + 0) c) o 1
  unfold setCells
  simp only [List.zipIdx_cons, List.foldl_cons]
  exact this

theorem setCells_append : ∀ (cs₁ cs₂ : List MByte) (a : Array MByte) (o : Nat),
    setCells a o (cs₁ ++ cs₂) = setCells (setCells a o cs₁) (o + cs₁.length) cs₂
  | [], cs₂, a, o => by simp [setCells]
  | c :: cs₁, cs₂, a, o => by
    rw [List.cons_append, setCells_cons, setCells_append cs₁ cs₂, setCells_cons]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem modify_modify' {α : Type} (a : Array α) (i : Nat) (f g : α → α) : (a.modify i f).modify i g = a.modify i (g ∘ f) := by
  apply Array.ext
  · simp
  · intro j h1 h2
    simp only [Array.getElem_modify]
    by_cases h : i = j <;> simp [h]

theorem write_append (σ : H.State) (b o : Nat) (cs₁ cs₂ : List MByte) :
    σ.write (.at b o) (cs₁ ++ cs₂) = (σ.write (.at b o) cs₁).write (.at b (o + cs₁.length)) cs₂ := by
  unfold State.write
  simp only [modify_modify']
  congr 1
  congr 1
  funext blk
  simp only [Function.comp]
  show _ = ({ blk with bytes := setCells ({ blk with bytes := setCells blk.bytes o cs₁ }).bytes (o + cs₁.length) cs₂ })
  exact congrArg (fun x => { blk with bytes := x }) (setCells_append cs₁ cs₂ blk.bytes o)

/-! ## Ranges -/

/-- A write moves no block's size: the block of the new state at `b` is there when the old one was, with the same size. -/
theorem write_blocks (σ : H.State) (r : H.Range) (cs : List MByte) (b : Nat) :
    ((σ.write r cs).blocks[b]?).map (·.size) = (σ.blocks[b]?).map (·.size) := by
  cases r with
  | empty => rfl
  | «at» b' o' =>
    simp only [State.write, Array.getElem?_modify]
    by_cases h : b' = b
    · simp only [h, if_true]
      cases σ.blocks[b]? <;> rfl
    · simp only [h, if_false]

theorem range_write (σ : H.State) (r : H.Range) (cs : List MByte) (a : H.Val) (len : Nat) :
    (σ.write r cs).range a len = σ.range a len := by
  unfold State.range
  by_cases hl : len = 0
  · simp [hl]
  · simp only [hl, if_false]
    cases a with
    | ptr b o =>
      have h := write_blocks σ r cs b
      cases hb : σ.blocks[b]? with
      | none =>
        rw [hb] at h
        have h' : (σ.write r cs).blocks[b]? = none := by
          cases hb' : (σ.write r cs).blocks[b]? with
          | none => rfl
          | some _ => rw [hb'] at h; cases h
        simp only [hb, h']
      | some blk =>
        rw [hb] at h
        cases hb' : (σ.write r cs).blocks[b]? with
        | none => rw [hb'] at h; cases h
        | some blk' =>
          rw [hb'] at h
          simp only [Option.map_some, Option.some.injEq] at h
          simp only [hb, hb', h]
    | int _ _ => rfl
    | agg _ => rfl
    | cref _ _ _ => rfl

/-- A range of `len` bytes holds its sub-ranges. -/
theorem range_sub {σ : H.State} {b o len k m : Nat} (h : σ.range (.ptr b o) len = some (.at b o)) (hm : m ≠ 0) (hk : k + m ≤ len) :
    σ.range (.ptr b (o + k)) m = some (.at b (o + k)) := by
  have hl : len ≠ 0 := by omega
  unfold State.range at h ⊢
  simp only [hl, hm, if_false] at h ⊢
  cases hb : σ.blocks[b]? with
  | none => rw [hb] at h; simp at h
  | some blk =>
    rw [hb] at h
    simp only at h ⊢
    split at h
    · next hc =>
      rw [if_pos]
      omega
    · cases h


/-! ## The leaf-by-leaf write: what the walk does -/

/-- The state after a part of the walk that takes ids for itself: each one fresh and new. -/
def SelfClaims (fx : Fx) (st st' : St) : Prop :=
  ∃ O : List Nat, st' = { st with owned := O.map (fun x => (x, x)) ++ st.owned } ∧ (∀ x ∈ O, fx.fresh x = true ∧ x ∉ st.ids) ∧ O.Nodup

theorem SelfClaims.refl (fx : Fx) (st : St) : SelfClaims fx st st :=
  ⟨[], rfl, fun _ h => by simp at h, List.nodup_nil⟩

theorem SelfClaims.trans {fx : Fx} {st₁ st₂ st₃ : St} (h₁ : SelfClaims fx st₁ st₂) (h₂ : SelfClaims fx st₂ st₃) :
    SelfClaims fx st₁ st₃ := by
  obtain ⟨O₁, rfl, hf₁, hn₁⟩ := h₁
  obtain ⟨O₂, rfl, hf₂, hn₂⟩ := h₂
  refine ⟨O₂ ++ O₁, by simp [List.map_append, List.append_assoc], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨h1, h2⟩ := hf₂ x hx
      exact ⟨h1, fun hm => h2 (by simp only [St.ids, List.map_append] at hm ⊢; exact List.mem_append_right _ hm)⟩
    · exact hf₁ x hx
  · rw [List.nodup_append]
    refine ⟨hn₂, hn₁, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact (hf₂ x hx).2 (by simp [St.ids, hy])

/-- One id the walk takes for itself. -/
theorem SelfClaims.claim {fx : Fx} {st st1 : St} {v : Nat} (hfv : fx.fresh v = true) (h : st.claim v [v] = some st1) :
    SelfClaims fx st st1 := by
  obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq h
  subst hst1
  exact ⟨[v], rfl, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact ⟨hfv, hnew _ (by simp)⟩,
    List.nodup_singleton v⟩

theorem matchElems_state {fx : Fx} (m : Ty → GInit → Operand → St → List HStmt → Except String (St × List HStmt))
    (hm : ∀ t g base st bo st' bo', m t g base st bo = .ok (st', bo') → SelfClaims fx st st' ∧ bo' <:+ bo)
    (aty e : Ty) (base : Operand) :
    ∀ (i : Nat) (gs : List GInit) (st : St) (bo : List HStmt) (st' : St) (bo' : List HStmt),
      matchElems fx m aty e base i gs st bo = .ok (st', bo') → SelfClaims fx st st' ∧ bo' <:+ bo
  | _, [], st, bo, st', bo', h => by
    simp only [matchElems, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.refl fx st, List.suffix_refl _⟩
  | i, g :: gs, st, bo, st', bo', h => by
    unfold matchElems at h
    split at h
    · next v e' aty' base' i' bo1 =>
      by_cases hc : (e' == e && aty' == aty && base' == base && i' == i && fx.fresh v) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true] at hc
        split at h
        · next st1 hcl =>
          split at h
          · next st2 bo2 hm2 =>
            have h1 := SelfClaims.claim hc.2 hcl
            obtain ⟨h2, h3⟩ := hm _ _ _ _ _ _ _ hm2
            obtain ⟨h4, h5⟩ := matchElems_state m hm aty e base (i + 1) gs st2 bo2 st' bo' h
            exact ⟨h1.trans (h2.trans h4), h5.trans (h3.trans (List.suffix_cons _ _))⟩
          · cases h
        · cases h
      · rw [if_neg hc] at h
        cases h
    · cases h

theorem matchFields_state {fx : Fx} (m : Ty → GInit → Operand → St → List HStmt → Except String (St × List HStmt))
    (hm : ∀ t g base st bo st' bo', m t g base st bo = .ok (st', bo') → SelfClaims fx st st' ∧ bo' <:+ bo)
    (sty : Ty) (base : Operand) :
    ∀ (k : Nat) (fs : List (Ty × GInit)) (st : St) (bo : List HStmt) (st' : St) (bo' : List HStmt),
      matchFields fx m sty base k fs st bo = .ok (st', bo') → SelfClaims fx st st' ∧ bo' <:+ bo
  | _, [], st, bo, st', bo', h => by
    simp only [matchFields, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨.refl fx st, List.suffix_refl _⟩
  | k, (t, g) :: fs, st, bo, st', bo', h => by
    unfold matchFields at h
    split at h
    · next v t' sty' base' k' bo1 =>
      by_cases hc : (t' == t && sty' == sty && base' == base && k' == k && fx.fresh v) = true
      · rw [if_pos hc] at h
        simp only [Bool.and_eq_true] at hc
        split at h
        · next st1 hcl =>
          split at h
          · next st2 bo2 hm2 =>
            have h1 := SelfClaims.claim hc.2 hcl
            obtain ⟨h2, h3⟩ := hm _ _ _ _ _ _ _ hm2
            obtain ⟨h4, h5⟩ := matchFields_state m hm sty base (k + 1) fs st2 bo2 st' bo' h
            exact ⟨h1.trans (h2.trans h4), h5.trans (h3.trans (List.suffix_cons _ _))⟩
          · cases h
        · cases h
      · rw [if_neg hc] at h
        cases h
    · cases h

/-- What the walk does in the write of a leaf. -/
theorem matchLeaves_leaf {fx : Fx} (f bits : Nat) (n : Int) (base : Operand) (st : St) (bo : List HStmt) (st' : St) (bo' : List HStmt)
    (h : matchLeaves fx f (.int bits) (.int n) base st bo = .ok (st', bo')) :
    ∃ obj b v, bo = ⟨[], .objStore (.int bits) obj (.imm b v)⟩ :: bo' ∧ st' = st ∧ obj = base ∧
      b = bits ∧ v = wrap bits n ∧ widths.contains bits = true ∧ intFits bits n = true := by
  rcases bo with _ | ⟨⟨dsts, inst⟩, bo₁⟩
  · cases f <;> simp [matchLeaves] at h
  · rcases dsts with _ | ⟨d, ds⟩
    · cases inst <;> try (cases f <;> simp [matchLeaves] at h; done)
      rename_i ty obj val
      cases ty <;> try (cases f <;> simp [matchLeaves] at h; done)
      rename_i bits'
      cases val <;> try (cases f <;> simp [matchLeaves] at h; done)
      rename_i b v
      have key : ∀ f', matchLeaves fx f' (.int bits) (.int n) base st (⟨[], .objStore (.int bits') obj (.imm b v)⟩ :: bo₁) =
          (if (bits' == bits && obj == base && b == bits && v == wrap bits n && widths.contains bits && intFits bits n) = true then
            pure (st, bo₁) else throw "a leaf store that is not the constant's") := fun f' => by cases f' <;> rfl
      rw [key f] at h
      by_cases hc : (bits' == bits && obj == base && b == bits && v == wrap bits n && widths.contains bits && intFits bits n) = true
      · rw [if_pos hc] at h
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨⟨⟨⟨rfl, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
        exact ⟨obj, b, v, rfl, rfl, h2, h3, h4, h5, h6⟩
      · rw [if_neg hc] at h
        cases h
    · cases f <;> simp [matchLeaves] at h

/-- What the walk does in the leaf-by-leaf write of a constant: it takes fresh ids for itself, and consumes a prefix of the output. -/
theorem matchLeaves_state {fx : Fx} : ∀ (f : Nat) (ty : Ty) (init : GInit) (base : Operand) (st : St) (bo : List HStmt) (st' : St)
    (bo' : List HStmt), matchLeaves fx f ty init base st bo = .ok (st', bo') → SelfClaims fx st st' ∧ bo' <:+ bo
  | 0, ty, init, base, st, bo, st', bo', h => by
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        obtain ⟨-, -, -, rfl, rfl, -⟩ := matchLeaves_leaf 0 bits n base st bo st' bo' h
        exact ⟨.refl fx _, List.suffix_cons _ _⟩
      | _ => simp [matchLeaves] at h
    | _ => simp [matchLeaves] at h
  | f + 1, ty, init, base, st, bo, st', bo', h => by
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        obtain ⟨-, -, -, rfl, rfl, -⟩ := matchLeaves_leaf (f + 1) bits n base st bo st' bo' h
        exact ⟨.refl fx _, List.suffix_cons _ _⟩
      | _ => simp [matchLeaves] at h
    | array e len =>
      cases init with
      | array items =>
        simp only [matchLeaves] at h
        by_cases hl : (items.length != len) = true
        · rw [if_pos hl] at h
          cases h
        · rw [if_neg hl] at h
          cases hw : words fx.cx.structs f e with
          | none => simp only [hw] at h; cases h
          | some w =>
            simp only [hw] at h
            by_cases hw0 : (w == 0) = true
            · rw [if_pos hw0] at h
              cases h
            · rw [if_neg hw0] at h
              exact matchElems_state (matchLeaves fx f) (fun t g b st bo st' bo' hh => matchLeaves_state f t g b st bo st' bo' hh) _ _ _ 0
                items st bo st' bo' h
      | _ => simp [matchLeaves] at h
    | struct name =>
      cases init with
      | struct fields =>
        simp only [matchLeaves] at h
        cases hs : fx.cx.structs.lookup name with
        | none => rw [hs] at h; cases h
        | some tys =>
          simp only [hs] at h
          by_cases hl : (tys.length != fields.length) = true
          · rw [if_pos hl] at h
            cases h
          · rw [if_neg hl] at h
            cases hw : tys.mapM (words fx.cx.structs f) with
            | none => simp only [hw] at h; cases h
            | some ws =>
              simp only [hw] at h
              by_cases hw0 : (ws.any (· == 0)) = true
              · rw [if_pos hw0] at h
                cases h
              · rw [if_neg hw0] at h
                exact matchFields_state (matchLeaves fx f) (fun t g b st bo st' bo' hh => matchLeaves_state f t g b st bo st' bo' hh) _ _ 0
                  (tys.zip fields) st bo st' bo' h
      | _ => simp [matchLeaves] at h
    | _ => simp [matchLeaves] at h

/-! ## The steps of the window -/

theorem stepInst_objIndex_imm {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ : H.State} {el : Ty} {len i b o N s : Nat} {base : Operand}
    (hb : H.evalOp e base = some (.ptr b o)) (hN : H.sizeOf c.structs sizeFuel (.array el len) = some N)
    (hs : H.sizeOf c.structs sizeFuel el = some s) (hi : i < len) :
    H.stepInst c I e σ (.objIndex (.array el len) base (.imm 64 i)) = .ok [.ptr b ((o + i * s) % 2 ^ 256)] σ := by
  have hi' : H.evalOp e (.imm 64 i) = some (.int 64 i) := rfl
  simp [H.stepInst, hb, hi', H.gepOffset, hN, hs, H.State.word, H.Val.word, hi, H.Val.isScalar]

theorem stepInst_objProj_imm {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ : H.State} {name : String} {k b o N before : Nat}
    {fty : Ty} {tys : List Ty} {base : Operand} (hb : H.evalOp e base = some (.ptr b o))
    (hN : H.sizeOf c.structs sizeFuel (.struct name) = some N) (hs : c.structs.lookup name = some tys) (hf : tys[k]? = some fty)
    (hbefore : (tys.take k).foldlM (fun acc t => (acc + ·) <$> H.sizeOf c.structs sizeFuel t) 0 = some before) :
    H.stepInst c I e σ (.objProj (.struct name) base [.imm 64 k]) = .ok [.ptr b ((o + before) % 2 ^ 256)] σ := by
  have hk' : H.evalOp e (.imm 64 k) = some (.int 64 k) := rfl
  have hbefore' : List.foldlM (fun acc t => Option.map (fun x => acc + x) (H.sizeOf c.structs sizeFuel t)) 0 (tys.take k) =
      some before := hbefore
  simp [H.stepInst, hb, hk', List.mapM_cons, H.gepOffset, hN, hs, hf, hbefore', H.State.word, H.Val.word, H.Val.isScalar]


theorem stepInst_objStore_leaf {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ : H.State} {bits v b' off : Nat} {obj : Operand}
    (ho : H.evalOp e obj = some (.ptr b' off)) (hw : widths.contains bits = true) (hv : v < 2 ^ bits)
    (hr : σ.range (.ptr b' off) 32 = some (.at b' off)) :
    H.stepInst c I e σ (.objStore (.int bits) obj (.imm bits v)) = .ok [] (σ.write (.at b' off) (H.Val.int bits v).cells) := by
  have hi : H.evalOp e (.imm bits v) = some (.int bits v) := rfl
  have hw' : bits ∈ widths := List.contains_iff_mem.mp hw
  simp [H.stepInst, ho, hi, hr, H.Val.isScalar, H.Ty.hType, hw', H.Val.fitsIn, hv, H.sizeOf]

theorem write_nil (σ : H.State) (b o : Nat) : σ.write (.at b o) [] = σ := by
  unfold State.write
  have : (fun blk : H.MemBlock => ({ blk with bytes := setCells blk.bytes o [] } : H.MemBlock)) = id := by
    funext blk
    rfl
  show { σ with blocks := σ.blocks.modify b (fun blk => { blk with bytes := setCells blk.bytes o [] }) } = σ
  rw [this]
  cases σ with
  | mk w bl hr =>
    simp only [H.State.mk.injEq, true_and, and_true]
    apply Array.ext
    · simp
    · intro j h1 h2
      simp only [Array.getElem_modify]
      by_cases h : b = j <;> simp [h]

/-- The write of a leaf: the run of the one `obj.store`. -/
theorem leaf_run {fx : Fx} {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {f bits b' off : Nat} {n : Int} {base : Operand}
    {st st' : St} {bo rest : List HStmt} {e' : HEnv} {σ' : H.State} {o' : BOut H.Val H.State H.Outcome}
    (h : matchLeaves fx f (.int bits) (.int n) base st bo = .ok (st', rest)) (hb : H.evalOp e' base = some (.ptr b' off))
    (hr : σ'.range (.ptr b' off) 32 = some (.at b' off)) (hrun : ExecBodyO (HLang c' I) C' e' bo σ' o') :
    st' = st ∧ ExecBodyO (HLang c' I) C' e' rest (σ'.write (.at b' off) (H.Val.int bits (wrap bits n)).cells) o' := by
  obtain ⟨obj, b, v, hbo, hst', hobj, hbb, hv, hw, hf⟩ := matchLeaves_leaf f bits n base st bo st' rest h
  subst hbo hobj
  have hbb' : bits = b := hbb.symm
  subst hbb' hv
  have hlt : wrap bits n < 2 ^ bits := wrap_lt_pow bits n
  have hstep := stepInst_objStore_leaf (c := c') (I := I) (e := e') (σ := σ') hb hw hlt hr
  obtain ⟨vals, σ₁, e₁, hi, hbd, hr₁⟩ := exec_stmt_ok (c := c') (I := I) (C := C') (by simp) (by simp) (by simp) (.inl ⟨_, _, hstep⟩) hrun
  rw [hstep] at hi
  simp only [IRes.ok.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  simp [H.bindVals] at hbd
  subst hbd
  exact ⟨hst', hr₁⟩

/-! ## The run of the window: parts -/

theorem SelfClaims.ids_mono {fx : Fx} {st st' : St} (h : SelfClaims fx st st') {x : Nat} (hx : x ∈ st.ids) : x ∈ st'.ids := by
  obtain ⟨O, rfl, -, -⟩ := h
  simp only [St.ids, List.map_append, List.mem_append] at hx ⊢
  exact Or.inr hx

theorem SelfClaims.ids_new {fx : Fx} {st st' : St} (h : SelfClaims fx st st') {x : Nat} (hx : x ∈ st'.ids) (hn : x ∉ st.ids) :
    fx.fresh x = true := by
  obtain ⟨O, rfl, hf, -⟩ := h
  simp only [St.ids, List.map_append, List.mem_append, List.map_map] at hx hn
  rcases hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact (hf y hy).1
  · exact absurd hx hn

/-- The environment `e₁` agrees with `e` on the ids the walk did not take between `st` and `st'`. -/
def Agree (st st' : St) (e₁ e : HEnv) : Prop := ∀ x, (x ∈ st.ids ∨ x ∉ st'.ids) → e₁[x]? = e[x]?

theorem Agree.trans {fx : Fx} {st₁ st₂ st₃ : St} {e₁ e₂ e₃ : HEnv} (h₁ : SelfClaims fx st₁ st₂) (h₂ : SelfClaims fx st₂ st₃)
    (a₁ : Agree st₁ st₂ e₂ e₁) (a₂ : Agree st₂ st₃ e₃ e₂) : Agree st₁ st₃ e₃ e₁ := by
  intro x hx
  have h2 : x ∈ st₂.ids ∨ x ∉ st₃.ids := by
    rcases hx with hx | hx
    · exact Or.inl (h₁.ids_mono hx)
    · exact Or.inr hx
  have h1 : x ∈ st₁.ids ∨ x ∉ st₂.ids := by
    rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (fun hm => hx (h₂.ids_mono hm))
  rw [a₂ x h2, a₁ x h1]

/-- What a matcher of the leaves of one part is proved to do: its run, from the pointer of the part. -/
def LeafRun (fx : Fx) (c' : H.Ctx) (I : ExecutionEnv) (C' : CallRel (HLang c' I)) (f : Nat)
    (m : Ty → GInit → Operand → St → List HStmt → Except String (St × List HStmt)) : Prop :=
  ∀ (ty : Ty) (init : GInit) (base : Operand) (st st' : St) (bo rest : List HStmt) (W : Nat) (bs : List UInt8) (b' off : Nat)
    (e' : HEnv) (σ' : H.State) (o' : BOut H.Val H.State H.Outcome),
    m ty init base st bo = .ok (st', rest) → words fx.cx.structs f ty = some W → encodeConstWords fx.cx.structs f ty init = some bs →
    W ≠ 0 → H.evalOp e' base = some (.ptr b' off) → σ'.range (.ptr b' off) (32 * W) = some (.at b' off) →
    (∀ x, base = .var x → x ∈ st.ids ∨ fx.fresh x = false) → ExecBodyO (HLang c' I) C' e' bo σ' o' →
    SelfClaims fx st st' ∧ bs.length = 32 * W ∧ ∃ e'₁, Agree st st' e'₁ e' ∧
      ExecBodyO (HLang c' I) C' e'₁ rest (σ'.write (.at b' off) (bs.map MByte.byte)) o'

theorem matchElems_run {fx : Fx} {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} (hst : fx.cx.structs = c'.structs) {f : Nat}
    (hf : f + 1 ≤ sizeFuel) {m : Ty → GInit → Operand → St → List HStmt → Except String (St × List HStmt)}
    (hm : LeafRun fx c' I C' f m) (hmst : ∀ t g b st bo st' bo', m t g b st bo = .ok (st', bo') → SelfClaims fx st st' ∧ bo' <:+ bo)
    {e : Ty} {len w : Nat} (hwe : words fx.cx.structs f e = some w) (hw0 : w ≠ 0) {base : Operand} {b' off : Nat} :
    ∀ (gs : List GInit) (i : Nat) (st st' : St) (bo rest : List HStmt) (bss : List (List UInt8)) (e' : HEnv) (σ' : H.State)
      (o' : BOut H.Val H.State H.Outcome),
      matchElems fx m (.array e len) e base i gs st bo = .ok (st', rest) → i + gs.length = len →
      gs.mapM (encodeConstWords fx.cx.structs f e) = some bss → H.evalOp e' base = some (.ptr b' off) →
      (gs ≠ [] → σ'.range (.ptr b' (off + 32 * w * i)) (32 * w * gs.length) = some (.at b' (off + 32 * w * i))) →
      (∀ x, base = .var x → x ∈ st.ids ∨ fx.fresh x = false) → ExecBodyO (HLang c' I) C' e' bo σ' o' →
      SelfClaims fx st st' ∧ ∃ e'₁, Agree st st' e'₁ e' ∧
        ExecBodyO (HLang c' I) C' e'₁ rest (σ'.write (.at b' (off + 32 * w * i)) (bss.flatten.map MByte.byte)) o'
  | [], i, st, st', bo, rest, bss, e', σ', o', h, hi, hbss, hb, hr, hbase, hrun => by
    simp only [matchElems, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hbss
    subst hbss
    refine ⟨.refl fx st, e', fun _ _ => rfl, ?_⟩
    simpa [write_nil] using hrun
  | g :: gs, i, st, st', bo, rest, bss, e', σ', o', h, hi, hbss, hb, hr, hbase, hrun => by
    simp only [List.mapM_cons] at hbss
    cases hg : encodeConstWords fx.cx.structs f e g with
    | none => simp [hg] at hbss
    | some bg =>
      cases hgs : gs.mapM (encodeConstWords fx.cx.structs f e) with
      | none => simp [hg, hgs] at hbss
      | some bss' =>
        simp [hg, hgs] at hbss
        subst hbss
        have hbglen : bg.length = 32 * w := encodeConstWords_len fx.cx.structs f f e g bg w hg le_rfl hwe
        obtain ⟨xb, rfl⟩ : ∃ xb, base = .var xb := by
          cases base with
          | var x => exact ⟨x, rfl⟩
          | imm b n => simp [H.evalOp] at hb
        unfold matchElems at h
        split at h
        · next v e'' aty' base' i' bo1 =>
          by_cases hc : (e'' == e && aty' == .array e len && base' == .var xb && i' == i && fx.fresh v) = true
          · rw [if_pos hc] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hfv⟩ := hc
            have h1' : e = e'' := h1.symm
            have h4' : i = i' := h4.symm
            subst h1' h2 h3 h4'
            split at h
            · next st1 hcl =>
              split at h
              · next st2 bo2 hm2 =>
                obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
                have hsc1 := SelfClaims.claim hfv hcl
                have hlen : i < len := by simp at hi; omega
                have hsE : H.sizeOf c'.structs sizeFuel e = some (32 * w) := by
                  have := sizeOf_words fx.cx.structs f e w hwe
                  rw [hst] at this
                  exact sizeOf_mono c'.structs f e _ sizeFuel (by omega) this
                have hsA : H.sizeOf c'.structs sizeFuel (.array e len) = some (len * (32 * w)) := by
                  have h1 : H.sizeOf c'.structs (f + 1) (.array e len) = some (len * (32 * w)) := by
                    have := sizeOf_words fx.cx.structs f e w hwe
                    rw [hst] at this
                    simp [H.sizeOf, this]
                  exact sizeOf_mono c'.structs (f + 1) _ _ sizeFuel hf h1
                have hrg := hr (by simp)
                have hne : 32 * w ≠ 0 := Nat.mul_ne_zero (by norm_num) hw0
                have hnw : off + 32 * w * i + 32 * w * (gs.length + 1) < 2 ^ 256 :=
                  State.range_no_wrap (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) hw0) (Nat.succ_ne_zero _)) hrg
                have hlt : off + 32 * w * i < 2 ^ 256 := lt_of_le_of_lt (Nat.le_add_right _ _) hnw
                have hstep := stepInst_objIndex_imm (c := c') (I := I) (e := e') (σ := σ') (i := i) (N := len * (32 * w)) (s := 32 * w)
                  hb hsA hsE hlen
                have hoff : (off + i * (32 * w)) % 2 ^ 256 = off + 32 * w * i := by
                  rw [show off + i * (32 * w) = off + 32 * w * i by ring]
                  exact Nat.mod_eq_of_lt hlt
                rw [hoff] at hstep
                obtain ⟨vals, e₁, hi1, hbd, hr1⟩ := pure_run (c' := c') (I := I) (C' := C') (Or.inl ⟨_, hstep⟩) (by simp) (by simp)
                  (by simp) (by simp) hrun
                have hi1' : H.stepInst c' I e' σ' (.objIndex (.array e len) (.var xb) (.imm 64 i)) = .ok vals σ' := hi1
                rw [hstep] at hi1'
                simp only [IRes.ok.injEq, and_true] at hi1'
                subst hi1'
                have he1 := bindVals_single_eq hbd
                subst he1
                have hvx : v ≠ xb := by
                  intro hvx
                  subst hvx
                  rcases hbase v rfl with hx | hx
                  · exact hnew v (by simp) hx
                  · rw [hfv] at hx
                    cases hx
                have hb1 : H.evalOp (e'.insert v (.ptr b' (off + 32 * w * i))) (.var xb) = some (.ptr b' off) := by
                  show (e'.insert v (.ptr b' (off + 32 * w * i)))[xb]? = _
                  rw [insert_get, if_neg hvx]
                  exact hb
                have hv1 : H.evalOp (e'.insert v (.ptr b' (off + 32 * w * i))) (.var v) = some (.ptr b' (off + 32 * w * i)) := by
                  simp [H.evalOp, insert_get]
                have hrE : σ'.range (.ptr b' (off + 32 * w * i)) (32 * w) = some (.at b' (off + 32 * w * i)) := by
                  have := range_sub (k := 0) (m := 32 * w) (len := 32 * w * (gs.length + 1)) hrg hne
                    (by rw [Nat.mul_succ, Nat.zero_add]; exact Nat.le_add_left _ _)
                  simpa using this
                obtain ⟨hsc2, hlen2, e'₂, hag2, hrun2⟩ := hm e g (.var v) st1 st2 bo1 bo2 w bg b' (off + 32 * w * i) _ σ' o' hm2 hwe hg hw0 hv1
                  hrE (fun x hx => by cases hx; left; rw [hst1]; simp [St.ids]) hr1
                have hsb2 : ∀ x, x ∈ st.ids → x ∈ st2.ids := fun x hx => hsc2.ids_mono (hsc1.ids_mono hx)
                have hbase2 : ∀ x, (Operand.var xb) = .var x → x ∈ st2.ids ∨ fx.fresh x = false := by
                  intro x hx
                  cases hx
                  rcases hbase xb rfl with hx | hx
                  · exact Or.inl (hsb2 xb hx)
                  · exact Or.inr hx
                have hb2 : H.evalOp e'₂ (.var xb) = some (.ptr b' off) := by
                  have hagx : e'₂[xb]? = (e'.insert v (.ptr b' (off + 32 * w * i)))[xb]? := by
                    apply hag2
                    rcases hbase xb rfl with hx | hx
                    · exact Or.inl (hsc1.ids_mono hx)
                    · by_cases hm : xb ∈ st2.ids
                      · by_cases hm1 : xb ∈ st1.ids
                        · exact Or.inl hm1
                        · have := hsc2.ids_new hm hm1
                          rw [hx] at this
                          cases this
                      · exact Or.inr hm
                  show e'₂[xb]? = _
                  rw [hagx, insert_get, if_neg hvx]
                  exact hb
                have hr2 : gs ≠ [] → (σ'.write (.at b' (off + 32 * w * i)) (bg.map MByte.byte)).range (.ptr b' (off + 32 * w * (i + 1)))
                    (32 * w * gs.length) = some (.at b' (off + 32 * w * (i + 1))) := by
                  intro hgs'
                  rw [range_write]
                  have hm0 : 32 * w * gs.length ≠ 0 :=
                    Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) hw0) (by simpa using hgs')
                  have := range_sub (k := 32 * w) (m := 32 * w * gs.length) (len := 32 * w * (gs.length + 1)) hrg hm0
                    (by rw [Nat.mul_succ, Nat.add_comm])
                  rw [show off + 32 * w * i + 32 * w = off + 32 * w * (i + 1) by ring] at this
                  exact this
                obtain ⟨hsc3, e'₃, hag3, hrun3⟩ := matchElems_run hst hf hm hmst hwe hw0 gs (i + 1) st2 st' bo2 rest bss' e'₂ _ o' h
                  (by simp at hi ⊢; omega) hgs hb2 hr2 hbase2 hrun2
                refine ⟨hsc1.trans (hsc2.trans hsc3), e'₃, ?_, ?_⟩
                · have a1 : Agree st st1 (e'.insert v (.ptr b' (off + 32 * w * i))) e' := by
                    intro x hx
                    have hxv : x ≠ v := by
                      rcases hx with hx | hx
                      · intro hxv
                        subst hxv
                        exact hnew x (by simp) hx
                      · intro hxv
                        subst hxv
                        exact hx (by rw [hst1]; simp [St.ids])
                    rw [insert_get, if_neg (Ne.symm hxv)]
                  exact Agree.trans hsc1 (hsc2.trans hsc3) a1 (Agree.trans hsc2 hsc3 hag2 hag3)
                · have hws : (σ'.write (.at b' (off + 32 * w * i)) (bg.map MByte.byte)).write (.at b' (off + 32 * w * (i + 1)))
                      (bss'.flatten.map MByte.byte) = σ'.write (.at b' (off + 32 * w * i)) ((bg :: bss').flatten.map MByte.byte) := by
                    rw [List.flatten_cons, List.map_append, write_append, List.length_map, hbglen,
                      show off + 32 * w * i + 32 * w = off + 32 * w * (i + 1) by ring]
                  rw [← hws]
                  exact hrun3
              · cases h
            · cases h
          · rw [if_neg hc] at h
            cases h
        · cases h

theorem matchFields_run {fx : Fx} {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} (hst : fx.cx.structs = c'.structs) {f : Nat}
    (hf : f + 1 ≤ sizeFuel) {m : Ty → GInit → Operand → St → List HStmt → Except String (St × List HStmt)}
    (hm : LeafRun fx c' I C' f m) (hmst : ∀ t g b st bo st' bo', m t g b st bo = .ok (st', bo') → SelfClaims fx st st' ∧ bo' <:+ bo)
    {name : String} {tys : List Ty} {N : Nat} (hs : fx.cx.structs.lookup name = some tys)
    (hN : H.sizeOf c'.structs sizeFuel (.struct name) = some N) {base : Operand} {b' off : Nat} :
    ∀ (fs : List (Ty × GInit)) (k : Nat) (st st' : St) (bo rest : List HStmt) (wsr : List Nat) (bss : List (List UInt8)) (accw : Nat)
      (e' : HEnv) (σ' : H.State) (o' : BOut H.Val H.State H.Outcome),
      matchFields fx m (.struct name) base k fs st bo = .ok (st', rest) → tys.drop k = fs.map Prod.fst →
      (fs.map Prod.fst).mapM (words fx.cx.structs f) = some wsr → (∀ w ∈ wsr, w ≠ 0) →
      fs.mapM (fun p => encodeConstWords fx.cx.structs f p.1 p.2) = some bss →
      (tys.take k).foldlM (fun acc t => (acc + ·) <$> H.sizeOf c'.structs sizeFuel t) 0 = some (32 * accw) →
      H.evalOp e' base = some (.ptr b' off) →
      (fs ≠ [] → σ'.range (.ptr b' (off + 32 * accw)) (32 * wsr.sum) = some (.at b' (off + 32 * accw))) →
      (∀ x, base = .var x → x ∈ st.ids ∨ fx.fresh x = false) → ExecBodyO (HLang c' I) C' e' bo σ' o' →
      SelfClaims fx st st' ∧ ∃ e'₁, Agree st st' e'₁ e' ∧
        ExecBodyO (HLang c' I) C' e'₁ rest (σ'.write (.at b' (off + 32 * accw)) (bss.flatten.map MByte.byte)) o'
  | [], k, st, st', bo, rest, wsr, bss, accw, e', σ', o', h, hd, hw, hw0, hbss, hacc, hb, hr, hbase, hrun => by
    simp only [matchFields, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hbss
    subst hbss
    refine ⟨.refl fx st, e', fun _ _ => rfl, ?_⟩
    simpa [write_nil] using hrun
  | (t, g) :: fs, k, st, st', bo, rest, wsr, bss, accw, e', σ', o', h, hd, hw, hw0, hbss, hacc, hb, hr, hbase, hrun => by
    simp only [List.map_cons, List.mapM_cons] at hw
    cases hwt : words fx.cx.structs f t with
    | none => simp [hwt] at hw
    | some wt =>
      cases hws : (fs.map Prod.fst).mapM (words fx.cx.structs f) with
      | none => simp [hwt, hws] at hw
      | some wsr' =>
        simp [hwt, hws] at hw
        subst hw
        have hwt0 : wt ≠ 0 := hw0 wt (by simp)
        have hw0' : ∀ w ∈ wsr', w ≠ 0 := fun w hw' => hw0 w (List.mem_cons_of_mem _ hw')
        simp only [List.mapM_cons] at hbss
        cases hg : encodeConstWords fx.cx.structs f t g with
        | none => simp [hg] at hbss
        | some bg =>
          cases hgs : fs.mapM (fun p => encodeConstWords fx.cx.structs f p.1 p.2) with
          | none => simp [hg, hgs] at hbss
          | some bss' =>
            simp [hg, hgs] at hbss
            subst hbss
            have hbglen : bg.length = 32 * wt := encodeConstWords_len fx.cx.structs f f t g bg wt hg le_rfl hwt
            obtain ⟨xb, rfl⟩ : ∃ xb, base = .var xb := by
              cases base with
              | var x => exact ⟨x, rfl⟩
              | imm b n => simp [H.evalOp] at hb
            unfold matchFields at h
            split at h
            · next v t' sty' base' k' bo1 =>
              by_cases hc : (t' == t && sty' == .struct name && base' == .var xb && k' == k && fx.fresh v) = true
              · rw [if_pos hc] at h
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hfv⟩ := hc
                have h1' : t = t' := h1.symm
                have h4' : k = k' := h4.symm
                subst h1' h2 h3 h4'
                split at h
                · next st1 hcl =>
                  split at h
                  · next st2 bo2 hm2 =>
                    obtain ⟨hst1, hdist, hnew⟩ := St.claim_eq hcl
                    have hsc1 := SelfClaims.claim hfv hcl
                    have htk : tys[k]? = some t := by
                      have := congrArg (fun l => l[0]?) hd
                      simpa [List.getElem?_drop] using this
                    have hd' : tys.drop (k + 1) = fs.map Prod.fst := by
                      have := congrArg (List.drop 1) hd
                      simpa [List.drop_drop, Nat.add_comm] using this
                    have hsT : H.sizeOf c'.structs sizeFuel t = some (32 * wt) := by
                      have := sizeOf_words fx.cx.structs f t wt hwt
                      rw [hst] at this
                      exact sizeOf_mono c'.structs f t _ sizeFuel (by omega) this
                    have hacc' : (tys.take (k + 1)).foldlM (fun acc t => (acc + ·) <$> H.sizeOf c'.structs sizeFuel t) 0 =
                        some (32 * (accw + wt)) := by
                      rw [List.take_succ, htk, List.foldlM_append, hacc]
                      simp [hsT, Nat.mul_add]
                    have hrg := hr (by simp)
                    simp only [List.sum_cons] at hrg
                    have hnw : off + 32 * accw + 32 * (wt + wsr'.sum) < 2 ^ 256 :=
                      State.range_no_wrap (Nat.mul_ne_zero (by norm_num) (by omega)) hrg
                    have hlt : off + 32 * accw < 2 ^ 256 := lt_of_le_of_lt (Nat.le_add_right _ _) hnw
                    have hs' : c'.structs.lookup name = some tys := by rw [← hst]; exact hs
                    have hstep := stepInst_objProj_imm (c := c') (I := I) (e := e') (σ := σ') (k := k) (b := b') (o := off) (N := N)
                      (before := 32 * accw) (fty := t) (tys := tys) hb hN hs' htk (by simpa using hacc)
                    rw [Nat.mod_eq_of_lt hlt] at hstep
                    obtain ⟨vals, e₁, hi1, hbd, hr1⟩ := pure_run (c' := c') (I := I) (C' := C') (Or.inl ⟨_, hstep⟩) (by simp) (by simp)
                      (by simp) (by simp) hrun
                    have hi1' : H.stepInst c' I e' σ' (.objProj (.struct name) (.var xb) [.imm 64 k]) = .ok vals σ' := hi1
                    rw [hstep] at hi1'
                    simp only [IRes.ok.injEq, and_true] at hi1'
                    subst hi1'
                    have he1 := bindVals_single_eq hbd
                    subst he1
                    have hvx : v ≠ xb := by
                      intro hvx
                      subst hvx
                      rcases hbase v rfl with hx | hx
                      · exact hnew v (by simp) hx
                      · rw [hfv] at hx
                        cases hx
                    have hb1 : H.evalOp (e'.insert v (.ptr b' (off + 32 * accw))) (.var xb) = some (.ptr b' off) := by
                      show (e'.insert v (.ptr b' (off + 32 * accw)))[xb]? = _
                      rw [insert_get, if_neg hvx]
                      exact hb
                    have hv1 : H.evalOp (e'.insert v (.ptr b' (off + 32 * accw))) (.var v) = some (.ptr b' (off + 32 * accw)) := by
                      simp [H.evalOp, insert_get]
                    have hrE : σ'.range (.ptr b' (off + 32 * accw)) (32 * wt) = some (.at b' (off + 32 * accw)) := by
                      have := range_sub (k := 0) (m := 32 * wt) (len := 32 * (wt + wsr'.sum)) hrg (Nat.mul_ne_zero (by norm_num) hwt0)
                        (by rw [Nat.zero_add]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
                      simpa using this
                    obtain ⟨hsc2, hlen2, e'₂, hag2, hrun2⟩ := hm t g (.var v) st1 st2 bo1 bo2 wt bg b' (off + 32 * accw) _ σ' o' hm2 hwt hg
                      hwt0 hv1 hrE (fun x hx => by cases hx; left; rw [hst1]; simp [St.ids]) hr1
                    have hsb2 : ∀ x, x ∈ st.ids → x ∈ st2.ids := fun x hx => hsc2.ids_mono (hsc1.ids_mono hx)
                    have hbase2 : ∀ x, (Operand.var xb) = .var x → x ∈ st2.ids ∨ fx.fresh x = false := by
                      intro x hx
                      cases hx
                      rcases hbase xb rfl with hx | hx
                      · exact Or.inl (hsb2 xb hx)
                      · exact Or.inr hx
                    have hb2 : H.evalOp e'₂ (.var xb) = some (.ptr b' off) := by
                      have hagx : e'₂[xb]? = (e'.insert v (.ptr b' (off + 32 * accw)))[xb]? := by
                        apply hag2
                        rcases hbase xb rfl with hx | hx
                        · exact Or.inl (hsc1.ids_mono hx)
                        · by_cases hm : xb ∈ st2.ids
                          · by_cases hm1 : xb ∈ st1.ids
                            · exact Or.inl hm1
                            · have := hsc2.ids_new hm hm1
                              rw [hx] at this
                              cases this
                          · exact Or.inr hm
                      show e'₂[xb]? = _
                      rw [hagx, insert_get, if_neg hvx]
                      exact hb
                    have hr2 : fs ≠ [] → (σ'.write (.at b' (off + 32 * accw)) (bg.map MByte.byte)).range
                        (.ptr b' (off + 32 * (accw + wt))) (32 * wsr'.sum) = some (.at b' (off + 32 * (accw + wt))) := by
                      intro hfs
                      rw [range_write]
                      have hsum : wsr'.sum ≠ 0 := by
                        cases wsr' with
                        | nil =>
                          have := mapM_some_length _ _ hws
                          simp at this
                          exact absurd (List.length_eq_zero_iff.mp this.symm) hfs
                        | cons w ws =>
                          have := hw0' w (by simp)
                          simp only [List.sum_cons]
                          omega
                      have := range_sub (k := 32 * wt) (m := 32 * wsr'.sum) (len := 32 * (wt + wsr'.sum)) hrg
                        (Nat.mul_ne_zero (by norm_num) hsum) (by rw [Nat.mul_add, Nat.add_comm])
                      rw [show off + 32 * accw + 32 * wt = off + 32 * (accw + wt) by ring] at this
                      exact this
                    obtain ⟨hsc3, e'₃, hag3, hrun3⟩ := matchFields_run hst hf hm hmst hs hN fs (k + 1) st2 st' bo2 rest wsr' bss'
                      (accw + wt) e'₂ _ o' h hd' hws hw0' hgs hacc' hb2 hr2 hbase2 hrun2
                    refine ⟨hsc1.trans (hsc2.trans hsc3), e'₃, ?_, ?_⟩
                    · have a1 : Agree st st1 (e'.insert v (.ptr b' (off + 32 * accw))) e' := by
                        intro x hx
                        have hxv : x ≠ v := by
                          rcases hx with hx | hx
                          · intro hxv
                            subst hxv
                            exact hnew x (by simp) hx
                          · intro hxv
                            subst hxv
                            exact hx (by rw [hst1]; simp [St.ids])
                        rw [insert_get, if_neg (Ne.symm hxv)]
                      exact Agree.trans hsc1 (hsc2.trans hsc3) a1 (Agree.trans hsc2 hsc3 hag2 hag3)
                    · have hws' : (σ'.write (.at b' (off + 32 * accw)) (bg.map MByte.byte)).write (.at b' (off + 32 * (accw + wt)))
                          (bss'.flatten.map MByte.byte) = σ'.write (.at b' (off + 32 * accw)) (((bg :: bss').flatten).map MByte.byte) := by
                        rw [List.flatten_cons, List.map_append, write_append, List.length_map, hbglen,
                          show off + 32 * accw + 32 * wt = off + 32 * (accw + wt) by ring]
                      rw [← hws']
                      exact hrun3
                  · cases h
                · cases h
              · rw [if_neg hc] at h
                cases h
            · cases h

/-- The leaf case of `LeafRun`. -/
theorem matchLeaves_run_leaf {fx : Fx} {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {f bits : Nat} {n : Int}
    {base : Operand} {st st' : St} {bo rest : List HStmt} {W : Nat} {bs : List UInt8} {b' off : Nat} {e' : HEnv} {σ' : H.State}
    {o' : BOut H.Val H.State H.Outcome} (h : matchLeaves fx f (.int bits) (.int n) base st bo = .ok (st', rest))
    (hw : words fx.cx.structs f (.int bits) = some W) (hbs : encodeConstWords fx.cx.structs f (.int bits) (.int n) = some bs)
    (hb : H.evalOp e' base = some (.ptr b' off)) (hr : σ'.range (.ptr b' off) (32 * W) = some (.at b' off))
    (hrun : ExecBodyO (HLang c' I) C' e' bo σ' o') :
    SelfClaims fx st st' ∧ bs.length = 32 * W ∧ ∃ e'₁, Agree st st' e'₁ e' ∧
      ExecBodyO (HLang c' I) C' e'₁ rest (σ'.write (.at b' off) (bs.map MByte.byte)) o' := by
  have hlen := encodeConstWords_len fx.cx.structs f f (.int bits) (.int n) bs W hbs le_rfl hw
  have hW : W = 1 := by
    cases f <;> simpa [words] using hw.symm
  subst hW
  obtain ⟨n', hn', -, -, rfl⟩ := encode_int_leaf hbs
  cases hn'
  obtain ⟨rfl, hrun'⟩ := leaf_run (I := I) (C' := C') h hb (by simpa using hr) hrun
  exact ⟨.refl fx _, hlen, e', fun _ _ => rfl, hrun'⟩

theorem matchLeaves_run {fx : Fx} {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} (hst : fx.cx.structs = c'.structs) :
    ∀ f, f ≤ sizeFuel → LeafRun fx c' I C' f (matchLeaves fx f) := by
  intro f
  induction f with
  | zero =>
    intro hf ty init base st st' bo rest W bs b' off e' σ' o' h hw hbs hW hb hr hbase hrun
    cases ty with
    | int bits =>
      cases init with
      | int n => exact matchLeaves_run_leaf h hw hbs hb hr hrun
      | _ => simp [matchLeaves] at h
    | _ => simp [matchLeaves] at h
  | succ f ih =>
    intro hf ty init base st st' bo rest W bs b' off e' σ' o' h hw hbs hW hb hr hbase hrun
    have hf' : f ≤ sizeFuel := by omega
    have hmst : ∀ t g b st bo st' bo', matchLeaves fx f t g b st bo = .ok (st', bo') → SelfClaims fx st st' ∧ bo' <:+ bo :=
      fun t g b st bo st' bo' hh => matchLeaves_state f t g b st bo st' bo' hh
    cases ty with
    | int bits =>
      cases init with
      | int n => exact matchLeaves_run_leaf h hw hbs hb hr hrun
      | _ => simp [matchLeaves] at h
    | array e len =>
      cases init with
      | array items =>
        have hsc := (matchLeaves_state (f + 1) _ _ _ _ _ _ _ h).1
        have hlen := encodeConstWords_len fx.cx.structs (f + 1) (f + 1) _ _ bs W hbs le_rfl hw
        simp only [matchLeaves] at h
        by_cases hl : (items.length != len) = true
        · rw [if_pos hl] at h
          cases h
        · rw [if_neg hl] at h
          have hil : items.length = len := by simpa using hl
          cases hwE : words fx.cx.structs f e with
          | none => simp only [hwE] at h; cases h
          | some w =>
            simp only [hwE] at h
            by_cases hw0 : (w == 0) = true
            · rw [if_pos hw0] at h
              cases h
            · rw [if_neg hw0] at h
              have hw0' : w ≠ 0 := by simpa using hw0
              have hWw : W = len * w := by
                simp only [words, hwE, Option.map_some, Option.some.injEq] at hw
                exact hw.symm
              simp only [encodeConstWords] at hbs
              rw [if_pos (by simpa using hil)] at hbs
              cases hm : items.mapM (encodeConstWords fx.cx.structs f e) with
              | none => simp [hm] at hbs
              | some bss =>
                simp only [hm, Option.map_some, Option.some.injEq] at hbs
                subst hbs
                have h32 : 32 * W = 32 * w * items.length := by rw [hWw, hil]; ring
                obtain ⟨hsc', e'₁, hag, hrun'⟩ := matchElems_run hst hf (ih hf') hmst hwE hw0' (base := base) (b' := b') (off := off)
                  items 0 st st' bo rest bss e' σ' o' h (by simp [hil]) hm hb
                  (fun _ => by rw [← h32]; simpa using hr) hbase hrun
                exact ⟨hsc, hlen, e'₁, hag, by simpa using hrun'⟩
      | _ => simp [matchLeaves] at h
    | struct name =>
      cases init with
      | struct fields =>
        have hsc := (matchLeaves_state (f + 1) _ _ _ _ _ _ _ h).1
        have hlen := encodeConstWords_len fx.cx.structs (f + 1) (f + 1) _ _ bs W hbs le_rfl hw
        simp only [matchLeaves] at h
        cases hs : fx.cx.structs.lookup name with
        | none => simp only [hs] at h; cases h
        | some tys =>
          simp only [hs] at h
          by_cases hl : (tys.length != fields.length) = true
          · rw [if_pos hl] at h
            cases h
          · rw [if_neg hl] at h
            have hil : tys.length = fields.length := by simpa using hl
            cases hws : tys.mapM (words fx.cx.structs f) with
            | none => simp only [hws] at h; cases h
            | some ws =>
              simp only [hws] at h
              by_cases hw0 : (ws.any (· == 0)) = true
              · rw [if_pos hw0] at h
                cases h
              · rw [if_neg hw0] at h
                have hw0' : ∀ w ∈ ws, w ≠ 0 := by
                  intro w hw' hz
                  apply hw0
                  simp only [List.any_eq_true, beq_iff_eq]
                  exact ⟨w, hw', hz⟩
                have hWs : W = ws.sum := by
                  simp [words, hs, hws] at hw
                  omega
                have heq : encodeConstWords fx.cx.structs (f + 1) (.struct name) (.struct fields) =
                    ((tys.zip fields).mapM fun p => encodeConstWords fx.cx.structs f p.1 p.2).map List.flatten := by
                  simp [encodeConstWords, hs, hil]
                rw [heq] at hbs
                cases hm : (tys.zip fields).mapM (fun p => encodeConstWords fx.cx.structs f p.1 p.2) with
                | none => simp [hm] at hbs
                | some bss =>
                  simp only [hm, Option.map_some, Option.some.injEq] at hbs
                  subst hbs
                  have hN : H.sizeOf c'.structs sizeFuel (.struct name) = some (32 * W) := by
                    have := sizeOf_words fx.cx.structs (f + 1) (.struct name) W hw
                    rw [hst] at this
                    exact sizeOf_mono c'.structs (f + 1) _ _ sizeFuel hf this
                  have hmap : (tys.zip fields).map Prod.fst = tys := List.map_fst_zip hil.le
                  obtain ⟨hsc', e'₁, hag, hrun'⟩ := matchFields_run hst hf (ih hf') hmst hs hN (base := base) (b' := b') (off := off)
                    (tys.zip fields) 0 st st' bo rest ws bss 0 e' σ' o' h (by simp [hmap]) (by rw [hmap]; exact hws) hw0' hm
                    (by simp) hb (fun _ => by rw [← hWs]; simpa using hr) hbase hrun
                  exact ⟨hsc, hlen, e'₁, hag, by simpa using hrun'⟩
      | _ => simp [matchLeaves] at h
    | _ => simp [matchLeaves] at h

/-! ## The statement that opens the write -/

theorem stepInst_objIndex_cl {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ : H.State} {T : Ty} {base idx : Operand} :
    (∃ vals σ₁, H.stepInst c I e σ (.objIndex T base idx) = .ok vals σ₁) ∨
      stuckI (H.stepInst c I e σ (.objIndex T base idx)) = true := by
  unfold H.stepInst
  dsimp only
  repeat' split
  all_goals first | (right; rfl) | (left; exact ⟨_, _, rfl⟩)

theorem stepInst_objProj_cl {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ : H.State} {T : Ty} {base : Operand} {idxs : List Operand} :
    (∃ vals σ₁, H.stepInst c I e σ (.objProj T base idxs) = .ok vals σ₁) ∨
      stuckI (H.stepInst c I e σ (.objProj T base idxs)) = true := by
  unfold H.stepInst
  dsimp only
  repeat' split
  all_goals first | (right; rfl) | (left; exact ⟨_, _, rfl⟩)

theorem stepInst_objIndex_scalar {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ σ₁ : H.State} {T : Ty} {base idx : Operand} {vals : List H.Val}
    (h : H.stepInst c I e σ (.objIndex T base idx) = .ok vals σ₁) : ∃ x, H.evalOp e base = some x ∧ x.isScalar = true := by
  unfold H.stepInst at h
  dsimp only at h
  cases hb : H.evalOp e base with
  | none => simp [hb] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    by_contra hns
    have hns' : b.isScalar = false := by simpa using hns
    cases hi : H.evalOp e idx <;> simp [hb, hi, hns'] at h

theorem stepInst_objProj_scalar {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {σ σ₁ : H.State} {T : Ty} {base : Operand} {idxs : List Operand}
    {vals : List H.Val} (h : H.stepInst c I e σ (.objProj T base idxs) = .ok vals σ₁) :
    ∃ x, H.evalOp e base = some x ∧ x.isScalar = true := by
  unfold H.stepInst at h
  dsimp only at h
  cases hb : H.evalOp e base with
  | none => simp [hb] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    by_contra hns
    have hns' : b.isScalar = false := by simpa using hns
    cases hi : idxs.mapM (H.evalOp e) <;> simp [hb, hi, hns'] at h

/-- The output's run of a leaf write starts by reading its base, a scalar. -/
theorem leaf_head_scalar {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {base : Operand} {bo : List HStmt} {e' : HEnv}
    {σ' : H.State} {o' : BOut H.Val H.State H.Outcome} (hsl : startsLeaves base bo = true)
    (h : ExecBodyO (HLang c' I) C' e' bo σ' o') : ∃ x, H.evalOp e' base = some x ∧ x.isScalar = true := by
  rcases bo with _ | ⟨⟨dsts, inst⟩, tl⟩
  · simp [startsLeaves] at hsl
  · cases inst with
    | objIndex T b i =>
      simp only [startsLeaves, beq_iff_eq] at hsl
      subst hsl
      obtain ⟨vals, σ₁, e₁, hi, -, -⟩ := exec_stmt_ok (c := c') (I := I) (C := C') (by simp) (by simp) (by simp)
        stepInst_objIndex_cl h
      exact stepInst_objIndex_scalar hi
    | objProj T b is =>
      simp only [startsLeaves, beq_iff_eq] at hsl
      subst hsl
      obtain ⟨vals, σ₁, e₁, hi, -, -⟩ := exec_stmt_ok (c := c') (I := I) (C := C') (by simp) (by simp) (by simp)
        stepInst_objProj_cl h
      exact stepInst_objProj_scalar hi
    | _ => simp [startsLeaves] at hsl

/-- The range of a pointer is the byte range at it. -/
theorem range_ptr_eq {σ : H.State} {b o len : Nat} {r : H.Range} (hl : len ≠ 0) (h : σ.range (.ptr b o) len = some r) : r = .at b o := by
  unfold H.State.range at h
  rw [if_neg hl] at h
  dsimp only at h
  cases hb : σ.blocks[b]? with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb] at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h

end Fe.Sonatina.Stage3.Place.ConstData
