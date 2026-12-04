import Fe.Sonatina.H.Inst

/-!
# Forgetting which cells are unwritten (`s3/s4d`, object lowering)

`obj_lower` turns an `obj.alloc` (a block whose cells start `MByte.unw`) into an `alloca` (a block whose
cells start `MByte.byte`, with the same bytes).  `State.erase` is the state as the output's run has it:
every cell `MByte.init` of the input's, every object block an `alloca` block (`BlockKind` is read by no
instruction).  The primitives of H's memory commute with it, up to `MByte.init` on the cells they read:
the value of a cell, `fragsOf`, `State.load` and `State.loadTy`, ranges, bytes; and a write of cells
that `init` fixes (`Val.cells`, `writeBytes`, an `mcopy` of `init`ed cells) writes the same cells.
-/

namespace Fe.Sonatina.H

open Ethereum Fe Fe.EVM Fe.Sonatina

/-- The kind a block has once it is no object. -/
def BlockKind.erase : BlockKind → BlockKind
  | .obj => .alloca
  | k => k

def MemBlock.erase (blk : MemBlock) : MemBlock :=
  { blk with bytes := blk.bytes.map MByte.init, kind := blk.kind.erase }

/-- The state with every cell written and no object: the output's run when the input's has these. -/
def State.erase (st : State) : State := { st with blocks := st.blocks.map MemBlock.erase }

@[simp] theorem MemBlock.erase_addr (blk : MemBlock) : blk.erase.addr = blk.addr := rfl

@[simp] theorem MemBlock.erase_size (blk : MemBlock) : blk.erase.size = blk.size := rfl

theorem State.erase_world (st : State) : st.erase.world = st.world := rfl

theorem State.erase_heapReq (st : State) : st.erase.heapReq = st.heapReq := rfl

theorem State.erase_blocks_size (st : State) : st.erase.blocks.size = st.blocks.size := by
  simp [State.erase]

theorem State.erase_getElem? (st : State) (b : Nat) :
    st.erase.blocks[b]? = st.blocks[b]?.map MemBlock.erase := by
  simp [State.erase, Array.getElem?_map]

theorem State.erase_addrOf (st : State) : st.erase.addrOf = st.addrOf := by
  funext b
  simp only [State.addrOf, State.erase_getElem?]
  cases st.blocks[b]? <;> rfl

theorem State.erase_word (st : State) (v : Val) : st.erase.word v = st.word v := by
  simp [State.word, State.erase_addrOf]

theorem State.erase_uword (st : State) (v : Val) : st.erase.uword v = st.uword v := by
  simp [State.uword, State.erase_word]

theorem State.erase_word' (st : State) : st.erase.word = st.word := funext (State.erase_word st)

theorem State.erase_uword' (st : State) : st.erase.uword = st.uword := funext (State.erase_uword st)

theorem State.erase_range (st : State) (a : Val) (len : Nat) : st.erase.range a len = st.range a len := by
  unfold State.range
  split
  · rfl
  · cases a with
    | ptr b o =>
      simp only [State.erase_getElem?]
      cases st.blocks[b]? <;> rfl
    | int _ _ => rfl
    | agg _ => rfl
    | cref _ _ _ => rfl

theorem State.erase_cellsAt (st : State) (b o len : Nat) :
    st.erase.cellsAt b o len = (st.cellsAt b o len).map MByte.init := by
  unfold State.cellsAt
  rw [State.erase_getElem?]
  cases hb : st.blocks[b]? with
  | none => rfl
  | some blk =>
    simp only [Option.map_some, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, MemBlock.erase, Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases blk.bytes[o + i]? <;> simp [MByte.init]

theorem State.erase_cells (st : State) (r : Range) (len : Nat) :
    st.erase.cells r len = (st.cells r len).map MByte.init := by
  cases r with
  | empty => rfl
  | «at» b o => exact State.erase_cellsAt st b o len

theorem mapM_val?_init (addr : Nat → Nat) : ∀ cs : List MByte,
    (cs.map MByte.init).mapM (fun c => c.val? addr) = cs.mapM (fun c => c.val? addr)
  | [] => rfl
  | c :: cs => by simp only [List.map_cons, List.mapM_cons, MByte.val?_init, mapM_val?_init addr cs]

theorem State.erase_readBytes (st : State) (r : Range) (len : Nat) :
    st.erase.readBytes r len = st.readBytes r len := by
  simp only [State.readBytes, State.erase_cells, State.erase_addrOf, mapM_val?_init]

theorem MByte.init_eq_frag {c : MByte} {b o : Nat} {i : Fin 32} (h : c.init = .frag b o i) :
    c = .frag b o i := by
  cases c <;> simp_all [MByte.init]

theorem map_init_eq_frags (b o : Nat) : ∀ (cs : List MByte) (l : List (Fin 32)),
    cs.map MByte.init = l.map (MByte.frag b o) ↔ cs = l.map (MByte.frag b o)
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | c :: cs, i :: l => by
    simp only [List.map_cons, List.cons.injEq]
    rw [map_init_eq_frags b o cs l]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨MByte.init_eq_frag h1, h2⟩
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩

theorem fragsOf_map_init (cs : List MByte) : fragsOf (cs.map MByte.init) = fragsOf cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    cases c with
    | byte x => rfl
    | unw x => rfl
    | poison => rfl
    | frag b o i =>
      simp only [List.map_cons, fragsOf, MByte.init]
      have := map_init_eq_frags b o (MByte.frag b o i :: cs) (List.finRange 32)
      simp only [List.map_cons] at this
      by_cases h : MByte.frag b o i :: cs = (List.finRange 32).map (MByte.frag b o)
      · rw [if_pos h, if_pos]
        have := (map_init_eq_frags b o (MByte.frag b o i :: cs) (List.finRange 32)).mpr h
        simpa [MByte.init] using this
      · rw [if_neg h, if_neg]
        intro hc
        exact h ((map_init_eq_frags b o (MByte.frag b o i :: cs) (List.finRange 32)).mp
          (by simpa [MByte.init] using hc))

theorem State.erase_load (st : State) (b o : Nat) (ty : Ty) : st.erase.load b o ty = st.load b o ty := by
  simp only [State.load, State.erase_cellsAt, fragsOf_map_init, State.erase_addrOf, mapM_val?_init]

theorem State.erase_loadTy (structs : List (String × List Ty)) (st : State) (b : Nat) :
    ∀ (fuel o : Nat) (ty : Ty), st.erase.loadTy structs b fuel o ty = st.loadTy structs b fuel o ty := by
  intro fuel
  induction fuel with
  | zero => intro o ty; cases ty <;> simp [State.loadTy, State.erase_load]
  | succ n ih => intro o ty; cases ty <;> simp [State.loadTy, Ty.fieldTys, State.erase_load, ih]

theorem foldl_set_map (o : Nat) : ∀ (L : List (MByte × Nat)) (A : Array MByte),
    (∀ x ∈ L, x.1.init = x.1) →
    (L.foldl (fun a (x : MByte × Nat) => a.set! (o + x.2) x.1) A).map MByte.init =
      L.foldl (fun a (x : MByte × Nat) => a.set! (o + x.2) x.1) (A.map MByte.init)
  | [], A, _ => rfl
  | x :: L, A, h => by
    simp only [List.foldl_cons]
    rw [foldl_set_map o L _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    congr 1
    rw [Array.set!_eq_setIfInBounds, Array.set!_eq_setIfInBounds, Array.map_setIfInBounds,
      h x (List.mem_cons_self ..)]

/-- A write of cells that `init` fixes commutes with `erase`. -/
theorem State.erase_write (st : State) (r : Range) (cs : List MByte) (h : ∀ c ∈ cs, c.init = c) :
    st.erase.write r cs = (st.write r cs).erase := by
  cases r with
  | empty => rfl
  | «at» b o =>
    simp only [State.write, State.erase]
    congr 1
    apply Array.ext_getElem?
    intro j
    simp only [Array.getElem?_modify, Array.getElem?_map]
    by_cases hbj : b = j
    · subst hbj
      simp only [if_true, Option.map_map]
      cases st.blocks[b]? with
      | none => rfl
      | some blk =>
        simp only [Option.map_some, Function.comp_apply, MemBlock.erase]
        congr 2
        exact (foldl_set_map o cs.zipIdx blk.bytes (fun x hx => h _ (by
          have := List.mem_zipIdx_iff_getElem?.mp hx
          exact List.mem_of_getElem? this))).symm
    · simp [hbj]

theorem State.erase_writeBytes (st : State) (r : Range) (bs : ByteArray) :
    st.erase.writeBytes r bs = (st.writeBytes r bs).erase := by
  unfold State.writeBytes
  exact State.erase_write st r _ (fun c hc => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
    rfl)

theorem State.erase_alloc (st : State) (k : BlockKind) (n a : Nat) (fresh : List UInt8) :
    st.erase.alloc k.erase n a fresh = (st.alloc k n a fresh).erase := by
  simp only [State.alloc, State.erase, Array.map_push, MemBlock.erase, List.map_toArray, List.map_map]
  rfl

theorem State.erase_alloc_heapReq (st : State) (k : BlockKind) (n a : Nat) (fresh : List UInt8) (h : Nat) :
    { st.erase.alloc k.erase n a fresh with heapReq := h } =
      ({ st.alloc k n a fresh with heapReq := h } : State).erase := by
  simp only [State.alloc, State.erase, Array.map_push, MemBlock.erase, List.map_toArray, List.map_map]
  rfl

theorem State.erase_allocObj (st : State) (n a : Nat) (fresh : List UInt8) :
    st.erase.alloc .alloca n a fresh = (st.allocObj n a fresh).erase := by
  simp only [State.alloc, State.allocObj, State.erase, Array.map_push, MemBlock.erase, List.map_toArray,
    List.map_map]
  rfl

/-! ## Instructions -/

theorem MByte.init_init (c : MByte) : c.init.init = c.init := by cases c <;> rfl

mutual
theorem Val.cells_init : ∀ (v : Val), ∀ c ∈ v.cells, c.init = c
  | .int _ x => by
    intro c hc
    simp only [Val.cells, List.mem_map] at hc
    obtain ⟨b, -, rfl⟩ := hc
    rfl
  | .ptr b o => by
    intro c hc
    simp only [Val.cells, List.mem_map] at hc
    obtain ⟨b, -, rfl⟩ := hc
    rfl
  | .agg fs => by
    intro c hc
    exact Val.cellsAll_init fs c hc
  | .cref _ _ _ => by
    intro c hc
    simp [Val.cells] at hc

theorem Val.cellsAll_init : ∀ (vs : List Val), ∀ c ∈ Val.cellsAll vs, c.init = c
  | [] => by intro c hc; simp [Val.cellsAll] at hc
  | v :: vs => by
    intro c hc
    simp only [Val.cellsAll, List.mem_append] at hc
    rcases hc with hc | hc
    · exact Val.cells_init v c hc
    · exact Val.cellsAll_init vs c hc
end

theorem MByte.init_comp_init : MByte.init ∘ MByte.init = MByte.init := funext MByte.init_init

theorem State.erase_write_init (st : State) (r : Range) (cs : List MByte) :
    st.erase.write r (cs.map MByte.init) = (st.write r (cs.map MByte.init)).erase :=
  State.erase_write st r _ (fun c hc => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
    exact MByte.init_init x)

theorem State.erase_write_cells (st : State) (r : Range) (v : Val) :
    st.erase.write r v.cells = (st.write r v.cells).erase :=
  State.erase_write st r _ (Val.cells_init v)

theorem enumPad_init (k : Nat) : ∀ c ∈ enumPad k, c.init = c := by
  intro c hc
  simp only [enumPad, List.mem_replicate] at hc
  obtain ⟨-, rfl⟩ := hc
  rfl

theorem cellsFold_init {f : Ty → Val → Option (List MByte)} (hf : ∀ t v cs, f t v = some cs → ∀ c ∈ cs, c.init = c)
    (tys : List Ty) (fs : List Val) (cs : List MByte) (h : cellsFold f tys fs = some cs) :
    ∀ c ∈ cs, c.init = c := by
  unfold cellsFold at h
  split at h
  · have key : ∀ (L : List (Ty × Val)) (acc : List MByte), (∀ c ∈ acc, c.init = c) →
        ∀ r, L.foldlM (fun (acc : List MByte) (p : Ty × Val) => do
          let c ← f p.1 p.2
          return acc ++ c) acc = some r → ∀ c ∈ r, c.init = c := by
      intro L
      induction L with
      | nil =>
        intro acc hacc r hr
        simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at hr
        subst hr
        exact hacc
      | cons p L ih =>
        intro acc hacc r hr
        simp only [List.foldlM_cons] at hr
        cases hp : f p.1 p.2 with
        | none => simp [hp] at hr
        | some c =>
          simp only [hp, Option.bind_some, Option.pure_def] at hr
          refine ih (acc ++ c) (fun x hx => ?_) r hr
          rcases List.mem_append.mp hx with hx | hx
          · exact hacc x hx
          · exact hf _ _ _ hp x hx
    exact key _ [] (by simp) cs h
  · cases h

theorem Val.cellsOf_init (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty) (v : Val) (cs : List MByte), Val.cellsOf structs fuel ty v = some cs →
      ∀ c ∈ cs, c.init = c := by
  intro fuel
  induction fuel with
  | zero =>
    intro ty v cs h
    cases ty <;> simp only [Val.cellsOf, Option.some.injEq, reduceCtorEq] at h <;> first
      | (subst h; exact Val.cells_init v)
      | exact absurd h (by simp)
  | succ fuel ih =>
    intro ty v cs h
    cases ty with
    | int _ | ptr _ | objRef _ =>
      simp only [Val.cellsOf, Option.some.injEq] at h
      subst h
      exact Val.cells_init v
    | enum name =>
      simp only [Val.cellsOf] at h
      cases he : v.enumParts with
      | none => simp [he] at h
      | some p =>
        obtain ⟨bits, t, fs⟩ := p
        simp only [he] at h
        cases hv : enumEntry structs name with
        | none => simp [hv] at h
        | some q =>
          obtain ⟨tb, vs⟩ := q
          simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
          split at h
          · cases hl : structs.lookup (variantName name t) with
            | none => simp [hl] at h
            | some tys =>
              simp only [hl, Option.bind_some] at h
              cases hf : cellsFold (Val.cellsOf structs fuel) tys fs with
              | none => simp [hf] at h
              | some cs₀ =>
                simp only [hf, Option.bind_some] at h
                cases hs : sizeOf structs (fuel + 1) (.enum name) with
                | none => simp [hs] at h
                | some total =>
                  simp only [hs, Option.bind_some, Option.pure_def, Option.some.injEq] at h
                  subst h
                  intro c hc
                  rcases List.mem_append.mp hc with hc | hc
                  · rcases List.mem_append.mp hc with hc | hc
                    · exact Val.cells_init _ c hc
                    · exact cellsFold_init (fun t v cs h => ih t v cs h) tys fs cs₀ hf c hc
                  · exact enumPad_init _ c hc
          · simp at h
    | struct _ | array _ _ | unit | constRef _ =>
      cases v with
      | agg fs =>
        simp only [Val.cellsOf] at h
        obtain ⟨tys, -, hcs⟩ := Option.bind_eq_some_iff.mp h
        exact cellsFold_init (fun t v cs h => ih t v cs h) tys fs cs hcs
      | int _ _ => simp [Val.cellsOf] at h
      | ptr _ _ => simp [Val.cellsOf] at h
      | cref _ _ _ => simp [Val.cellsOf] at h

/-- How an instruction ends, with the state erased. -/
def IRes.erase : IRes → IRes
  | .ok vs st => .ok vs st.erase
  | r => r

@[simp] theorem IRes.erase_ok (vs : List Val) (st : State) : (IRes.ok vs st).erase = .ok vs st.erase := rfl

@[simp] theorem IRes.erase_exit (e : Exit World) : (IRes.exit e).erase = .exit e := rfl

@[simp] theorem IRes.erase_ub : IRes.ub.erase = .ub := rfl

@[simp] theorem IRes.erase_stuck (w : String) : (IRes.stuck w).erase = .stuck w := rfl

@[simp] theorem IRes.erase_diverge : IRes.diverge.erase = .diverge := rfl

theorem IRes.erase_eq_ok {r : IRes} {vs : List Val} {st' : State} (h : r.erase = .ok vs st') :
    ∃ st₁, r = .ok vs st₁ ∧ st' = st₁.erase := by
  cases r <;> simp_all [IRes.erase]

theorem IRes.erase_eq_exit {r : IRes} {e : Exit World} (h : r.erase = .exit e) : r = .exit e := by
  cases r <;> simp_all [IRes.erase]

theorem IRes.erase_eq_ub {r : IRes} (h : r.erase = .ub) : r = .ub := by
  cases r <;> simp_all [IRes.erase]

theorem liftFe_erase_arg {α : Type} (I : ExecutionEnv) (st : State) (m : FeM α) (k : α → State → IRes) :
    liftFe I st.erase m k = liftFe I st m (fun a s => k a s.erase) := by
  unfold liftFe
  simp only [State.erase_world]
  cases m.exec I st.world with
  | none => rfl
  | some r => cases r <;> rfl

theorem liftFe_erase_res {α : Type} (I : ExecutionEnv) (st : State) (m : FeM α) (k : α → State → IRes) :
    (liftFe I st m k).erase = liftFe I st m (fun a s => (k a s).erase) := by
  unfold liftFe
  cases m.exec I st.world with
  | none => rfl
  | some r => cases r <;> rfl

theorem callH_erase (I : ExecutionEnv) (st : State) (ar : Range) (al : Nat) (rr : Range) (rl : UInt256)
    (fe : ByteArray → FeM (UInt256 × ByteArray)) :
    callH I st.erase ar al rr rl fe = (callH I st ar al rr rl fe).erase := by
  unfold callH
  rw [State.erase_readBytes]
  cases st.readBytes ar al with
  | none => rfl
  | some input =>
    dsimp only
    rw [liftFe_erase_arg, liftFe_erase_res]
    congr 1
    funext a s
    obtain ⟨z, o⟩ := a
    simp [State.erase_writeBytes]

theorem evmH_erase (I : ExecutionEnv) (st : State) (op : EvmOp) (args : List Val) :
    evmH I st.erase op args = (evmH I st op args).erase := by
  unfold evmH
  simp only [State.erase_uword', State.erase_word, State.erase_uword,
    State.erase_range, State.erase_readBytes, State.erase_load, State.erase_cells, List.map_map,
    MByte.init_comp_init, State.erase_world, liftFe_erase_arg, callH_erase]
  split
  · rfl
  · split
    · rw [liftFe_erase_res]
      congr 1
      funext vals s
      cases vals.mapM ofSonatina <;> rfl
    · split
      all_goals first
        | rfl
        | (repeat' split) <;> first
          | rfl
          | simp [liftFe_erase_res, State.erase_write_cells, State.erase_writeBytes, State.erase_write_init]

theorem binVal_erase (st : State) (op : BinOp) (x y : Val) : binVal st.erase op x y = binVal st op x y := by
  simp [binVal, State.erase_word]

theorem castVal_erase (st : State) (op : CastOp) (x : Val) (ty : Ty) :
    castVal st.erase op x ty = castVal st op x ty := by
  simp [castVal, State.erase_word]

/-- Every instruction but `obj.load`, `enum.get_tag` and `enum.assert_variant_ref` (which read whether a
    cell is written) runs on the erased state as it runs on the state, with the state erased. -/
theorem stepInst_erase (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (inst : HInst)
    (h : ∀ ty o, inst ≠ .objLoad ty o) (h₂ : ∀ n o, inst ≠ .enumGetTag n o)
    (h₃ : ∀ n o v, inst ≠ .enumAssertVariantRef n o v) :
    stepInst c I env st.erase inst = (stepInst c I env st inst).erase := by
  cases inst with
  | objLoad ty o => exact absurd rfl (h ty o)
  | enumGetTag n o => exact absurd rfl (h₂ n o)
  | enumAssertVariantRef n o v => exact absurd rfl (h₃ n o v)
  | _ =>
    simp only [stepInst, State.erase_word', State.erase_word, State.erase_uword', State.erase_uword,
      binVal_erase, castVal_erase, evmH_erase, State.erase_range, State.erase_load,
      State.erase_loadTy, State.erase_readBytes, State.erase_cells] <;> (repeat' split) <;>
      first
        | rfl
        | exact congrArg (IRes.ok []) (State.erase_write _ _ _ (Val.cellsOf_init _ _ _ _ _ ‹Val.cellsOf _ _ _ _ = some _›))
        | simp [State.erase_write_cells, State.erase_writeBytes]

/-- A terminator runs the same on the erased state: it reads the world, the words and the bytes. -/
theorem stepTerm_erase (I : ExecutionEnv) (env : HEnv) (st : State) (t : HTerm) :
    stepTerm I env st.erase t = stepTerm I env st t := by
  cases t with
  | base t =>
    cases t <;> simp only [stepTerm, State.erase_word', State.erase_word, State.erase_uword,
      State.erase_range, State.erase_readBytes, State.erase_world] <;> (repeat' split) <;> first | rfl | simp
  | returnCode o l => simp [stepTerm, State.erase_word, State.erase_world]
  | revertWord s w => simp [stepTerm, State.erase_word, State.erase_world]
  | returnWord w => simp [stepTerm, State.erase_word, State.erase_world]
  | revertBareWord w => simp [stepTerm, State.erase_word, State.erase_world]

/-! ## `obj.load` and `mload` -/

theorem State.range_ne_empty {st : State} {a : Val} {len : Nat} (hl : len ≠ 0) :
    st.range a len ≠ some .empty := by
  unfold State.range
  rw [if_neg hl]
  cases a with
  | ptr b o =>
    simp only []
    cases st.blocks[b]? with
    | none => simp
    | some blk => split <;> simp
  | int _ _ => simp
  | agg _ => simp
  | cref _ _ _ => simp

theorem Ty.value_cases {ty : Ty} (h : Ty.value ty = true) :
    (∃ n, ty = .int n ∧ widths.contains n = true) ∨ ∃ U, ty = .ptr U := by
  cases ty <;> simp_all [Ty.value]

theorem Ty.sizeOf_value {structs : List (String × List Ty)} {ty : Ty} (h : Ty.value ty = true) :
    sizeOf structs sizeFuel ty = some 32 := by
  rcases Ty.value_cases h with ⟨n, rfl, -⟩ | ⟨U, rfl⟩ <;> rfl

theorem Ty.hType_value {structs : List (String × List Ty)} {ty : Ty} (h : Ty.value ty = true) :
    Ty.hType structs sizeFuel ty = true := by
  rcases Ty.value_cases h with ⟨n, rfl, hn⟩ | ⟨U, rfl⟩
  · simpa [Ty.hType] using hn
  · rfl

theorem State.loadTy_value (structs : List (String × List Ty)) (st : State) (b fuel o : Nat) {ty : Ty}
    (h : Ty.value ty = true) : st.loadTy structs b fuel o ty = (st.load b o ty).map (·, 32) := by
  rcases Ty.value_cases h with ⟨n, rfl, -⟩ | ⟨U, rfl⟩ <;> cases fuel <;> simp [State.loadTy]

/-- The output's `mload` gives a value only if the input's `obj.load` does, or is `ub`. -/
theorem objLoad_back {c : Ctx} {I : ExecutionEnv} {env₁ env : HEnv} {st : State} {ty : Ty}
    {obj₁ obj : Operand} (hop : evalOp env₁ obj₁ = evalOp env obj)
    {vals : List Val} {st₁ : State}
    (h : stepInst c I env₁ st.erase (.base (.mload obj₁ ty)) = .ok vals st₁) :
    stepInst c I env st (.objLoad ty obj) = .ub ∨
      (stepInst c I env st (.objLoad ty obj) = .ok vals st ∧ st₁ = st.erase) := by
  simp only [stepInst, State.erase_range, State.erase_load, State.erase_loadTy] at h ⊢
  rw [hop] at h
  rcases hev : evalOp env obj with _ | x
  · simp [hev] at h
  simp only [hev] at h
  simp only [] at h ⊢
  by_cases hs : x.isScalar = true
  · simp only [hs, if_true] at h ⊢
    by_cases hv : Ty.value ty = true
    · simp only [hv, if_true] at h
      simp only [Ty.hType_value hv, if_true, Ty.sizeOf_value hv]
      rcases hr : st.range x 32 with _ | r
      · simp [hr] at h
      simp only [hr] at h
      cases r with
      | empty => exact absurd hr (State.range_ne_empty (by decide))
      | «at» b o =>
        simp only [] at h ⊢
        rcases hl : st.load b o ty with _ | v
        · simp [hl] at h
        simp only [hl, IRes.ok.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        by_cases hw : (st.cellsAt b o 32).all MByte.written = true
        · right
          simp [hw, State.loadTy_value c.structs st b sizeFuel o hv, hl]
        · left
          simp [hw]
    · simp only [hv, if_false] at h
      by_cases hT : Ty.hType c.structs sizeFuel ty = true
      · simp only [hT, if_true] at h ⊢
        rcases hn : sizeOf c.structs sizeFuel ty with _ | n
        · simp [hn] at h
        simp only [hn] at h
        simp only [] at h ⊢
        rcases hr : st.range x n with _ | r
        · simp [hr] at h
        simp only [hr] at h
        cases r with
        | empty =>
          simp only [] at h ⊢
          right
          rcases hz : Val.zeroOf c.structs sizeFuel ty with _ | z
          · simp [hz] at h
          simp only [hz, IRes.ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp
        | «at» b o =>
          simp only [] at h ⊢
          rcases hl : State.loadTy c.structs st b sizeFuel o ty with _ | ⟨v, k⟩
          · simp [hl] at h
          simp only [hl, IRes.ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          by_cases hw : (st.cellsAt b o n).all MByte.written = true
          · right; simp [hw]
          · left; simp [hw]
      · simp [hT] at h
  · simp [hs] at h

/-- The output's `mload` is `ub` only if the input's `obj.load` is. -/
theorem objLoad_back_ub {c : Ctx} {I : ExecutionEnv} {env₁ env : HEnv} {st : State} {ty : Ty}
    {obj₁ obj : Operand} (hop : evalOp env₁ obj₁ = evalOp env obj)
    (h : stepInst c I env₁ st.erase (.base (.mload obj₁ ty)) = .ub) :
    stepInst c I env st (.objLoad ty obj) = .ub := by
  simp only [stepInst, State.erase_range, State.erase_load, State.erase_loadTy] at h ⊢
  rw [hop] at h
  rcases hev : evalOp env obj with _ | x
  · simp [hev] at h
  simp only [hev] at h
  simp only [] at h ⊢
  by_cases hs : x.isScalar = true
  · simp only [hs, if_true] at h ⊢
    by_cases hv : Ty.value ty = true
    · simp only [hv, if_true] at h
      simp only [Ty.hType_value hv, if_true, Ty.sizeOf_value hv]
      rcases hr : st.range x 32 with _ | r
      · simp
      simp only [hr] at h
      cases r with
      | empty => exact absurd hr (State.range_ne_empty (by decide))
      | «at» b o =>
        simp only [] at h ⊢
        rcases hl : st.load b o ty with _ | v
        · by_cases hw : (st.cellsAt b o 32).all MByte.written = true
          · simp [hw, State.loadTy_value c.structs st b sizeFuel o hv, hl]
          · simp [hw]
        · simp [hl] at h
    · simp only [hv, if_false] at h
      by_cases hT : Ty.hType c.structs sizeFuel ty = true
      · simp only [hT, if_true] at h ⊢
        rcases hn : sizeOf c.structs sizeFuel ty with _ | n
        · simp [hn] at h
        simp only [hn] at h
        simp only [] at h ⊢
        rcases hr : st.range x n with _ | r
        · simp
        simp only [hr] at h
        cases r with
        | empty =>
          simp only [] at h
          rcases hz : Val.zeroOf c.structs sizeFuel ty with _ | z <;> simp [hz] at h
        | «at» b o =>
          simp only [] at h ⊢
          rcases hl : State.loadTy c.structs st b sizeFuel o ty with _ | ⟨v, k⟩
          · by_cases hw : (st.cellsAt b o n).all MByte.written = true
            · simp [hw]
            · simp [hw]
          · simp [hl] at h
      · simp [hT] at h
  · simp [hs] at h

theorem mload_not_exit {c : Ctx} {I : ExecutionEnv} {env : HEnv} {st : State} {ty : Ty} {obj : Operand}
    {e : Exit World} (h : stepInst c I env st (.base (.mload obj ty)) = .exit e) : False := by
  simp only [stepInst] at h
  (repeat' split at h) <;> simp at h

/-- `obj.store` is `mstore` at the same type. -/
theorem stepInst_objStore (c : Ctx) (I : ExecutionEnv) (env : HEnv) (st : State) (ty : Ty)
    (o v : Operand) :
    stepInst c I env st (.objStore ty o v) = stepInst c I env st (.base (.mstore o v ty)) := by
  simp only [stepInst]
  rcases evalOp env o with _ | x
  · rfl
  simp only []
  by_cases hs : x.isScalar = true
  · simp only [hs, if_true]
    rcases evalOp env v with _ | y
    · rfl
    simp only []
    by_cases hv : Ty.value ty = true
    · have hf : y.fitsIn c.structs ty = y.fits ty := Val.fitsIn_eq_fits_of_value hv y
      simp only [hv, Ty.hType_value hv, Ty.sizeOf_value hv, hf, Bool.true_and, Bool.not_true,
        Bool.false_and, if_true]
      by_cases hy : y.fits ty = true
      · simp [hy]
      · simp [hy]
    · simp [hv]
  · simp [hs]

/-- `obj.store` is `mstore` at the same type, from operands that evaluate alike. -/
theorem stepInst_objStore' (c : Ctx) (I : ExecutionEnv) {env₁ env₂ : HEnv} (st : State) (ty : Ty)
    {o₁ v₁ o₂ v₂ : Operand} (ho : evalOp env₁ o₁ = evalOp env₂ o₂) (hv : evalOp env₁ v₁ = evalOp env₂ v₂) :
    stepInst c I env₁ st (.base (.mstore o₁ v₁ ty)) = stepInst c I env₂ st (.objStore ty o₂ v₂) := by
  rw [stepInst_objStore c I env₂ st ty o₂ v₂]
  simp only [stepInst, ho, hv]

end Fe.Sonatina.H
