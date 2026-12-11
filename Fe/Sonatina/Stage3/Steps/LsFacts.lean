import Fe.Sonatina.Stage3.Steps.LsAvail
import Fe.Sonatina.Cfg.MemAvailHint

/-!
# The availability facts hold along a block (`s3/loops`, `load_store`, tier A)

`FactsInv f structs b k e st F`: each fact of `F` is well formed (`Fact.Wf`: its root is a root of `f`, its length the size of its
type), in scope at the point before statement `k` of block `b` (`Fact.Scoped`: its root and its value's variable are defined above
the point), and holds (`Fact.Holds`: if the root is bound to a pointer to a block, the value is bound and a load of the fact's
type from the fact's place reads it).  `tr_inv`: the facts after a statement, `MemAvail.tr`, are those of the point after it:
a store (`mstore` or `obj.store`) makes its own and keeps the facts it does not overlap (a write to one block leaves the cells of another, and the
disjoint ones of its own, as they were: `cellsAt_write_ne`, `cellsAt_write_disjoint`), a load (`mload` or `obj.load`) makes one, an allocation (`alloca`, `evm_malloc`, `obj.alloc`) or an
instruction that writes no block keeps all, anything else makes none.
-/

namespace Fe.Sonatina.Stage3.Place.LsFacts

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.LsAvail

/-! ## Scope -/

theorem domAt_le {F : Func} {T : Steps.DomTree} {b k v : Nat} (h : DomAt F T b k v) : DomAt F T b (k + 1) v := by
  rcases h with hp | ⟨blk, hblk, hphi | ⟨j, hj, s, hs, hv⟩⟩ | hanc
  · exact .inl hp
  · exact .inr (.inl ⟨blk, hblk, .inl hphi⟩)
  · exact .inr (.inl ⟨blk, hblk, .inr ⟨j, Nat.lt_succ_of_lt hj, s, hs, hv⟩⟩)
  · exact .inr (.inr hanc)

/-- A value a statement defines is not in scope before it. -/
theorem domAt_not_dst {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {y : Nat} (hd : DomAt f.skel f.dom b k y)
    (hy : y ∈ s.dsts.map (·.1)) : False := by
  have hS := stmtAt_of_hblock hb hs hy
  rcases (domAt_stmt (uniqueDefs_of hP) hS).mp hd with ⟨-, hk⟩ | ⟨hne, -⟩
  · exact Nat.lt_irrefl _ hk
  · exact hne rfl

/-- A value a statement defines is in scope after it. -/
theorem domAt_dst_succ {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {y : Nat} (hy : y ∈ s.dsts.map (·.1)) :
    DomAt f.skel f.dom b (k + 1) y :=
  (domAt_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hb hs hy)).mpr (.inl ⟨rfl, Nat.lt_succ_self k⟩)

/-! ## Facts -/

/-- A fact the analysis makes: its root is a root of `f`, its length the size of its type, and its bytes end below the end of
    the address space. -/
def _root_.Fe.Sonatina.Cfg.MemAvail.Fact.Wf (f : HFunc) (structs : List (String × List Ty)) (φ : Fact) : Prop :=
  RootVar f φ.root ∧ H.sizeOf structs H.sizeFuel φ.ty = some φ.len ∧ 0 < φ.len ∧ φ.off + φ.len < 2 ^ 256

/-- The fact's root and value are defined above the point before statement `k` of block `b`. -/
def _root_.Fe.Sonatina.Cfg.MemAvail.Fact.Scoped (f : HFunc) (b k : Nat) (φ : Fact) : Prop :=
  DomAt f.skel f.dom b k φ.root ∧ ∀ x, φ.val = .var x → DomAt f.skel f.dom b k x

/-- If the root is bound to a pointer to a block, the value is bound and a load from the fact's place reads it. -/
def _root_.Fe.Sonatina.Cfg.MemAvail.Fact.Holds (structs : List (String × List Ty)) (e : HEnv) (st : H.State) (φ : Fact) :
    Prop :=
  ∀ blk, e[φ.root]? = some (.ptr blk 0) → ∃ v, H.evalOp e φ.val = some v ∧ Reads structs st blk φ.off φ.len φ.ty v

def FactsInv (f : HFunc) (structs : List (String × List Ty)) (b k : Nat) (e : HEnv) (st : H.State) (F : List Fact) :
    Prop :=
  ∀ φ ∈ F, φ.Wf f structs ∧ φ.Scoped f b k ∧ φ.Holds structs e st

/-- What the client carries at a point besides the facts: every value in scope is bound and fits, the address statements hold,
    the roots are what the allocations made, and the state is valid. -/
structure PointFacts (c : H.Ctx) (f : HFunc) (b k : Nat) (e : HEnv) (st : H.State) : Prop where
  pi : PointInv f c.structs b k e
  dp : DefPoint (addrSpec c) f b k e st
  ri : RootInv f e st
  ev : EnvValid st.blocks.size e
  mv : MemValid st

theorem sizeOf_len {structs : List (String × List Ty)} {φ : Fact} (hW : φ.Wf f structs) :
    Ty.value φ.ty = true → φ.len = 32 := fun hv => by
  have := hW.2.1
  rw [MemAvail.sizeOf_value hv] at this
  exact (Option.some.inj this).symm

/-- A value that binding the results of the statement at `(b, k)` leaves alone: one in scope before it. -/
theorem bind_frame {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {structs : List (String × List Ty)} {e e₁ : HEnv}
    {vals : List H.Val} (hbv : H.bindVals structs e s.dsts vals = some e₁) {x : Nat}
    (hx : DomAt f.skel f.dom b k x) : e₁[x]? = e[x]? :=
  (DefinedH.bindVals_get hbv).1 x fun h => domAt_not_dst hP hb hs hx h

/-- An operand whose values are in scope before the statement reads the same after binding its results. -/
theorem evalOp_frame {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {structs : List (String × List Ty)} {e e₁ : HEnv}
    {vals : List H.Val} (hbv : H.bindVals structs e s.dsts vals = some e₁) {o : Operand}
    (hx : ∀ x, o = .var x → DomAt f.skel f.dom b k x) : H.evalOp e₁ o = H.evalOp e o := by
  cases o with
  | imm _ _ => rfl
  | var x => exact bind_frame hP hb hs hbv (hx x rfl)

/-- An old fact survives a statement, if what it reads does. -/
theorem fact_carry {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {structs : List (String × List Ty)} {e e₁ : HEnv}
    {st st' : H.State} {vals : List H.Val} (hbv : H.bindVals structs e s.dsts vals = some e₁) {φ : Fact}
    (hS : φ.Scoped f b k) (hH : φ.Holds structs e st)
    (hrd : ∀ blk', e[φ.root]? = some (.ptr blk' 0) → ∀ v, Reads structs st blk' φ.off φ.len φ.ty v →
      Reads structs st' blk' φ.off φ.len φ.ty v) : φ.Scoped f b (k + 1) ∧ φ.Holds structs e₁ st' := by
  refine ⟨⟨domAt_le hS.1, fun x hx => domAt_le (hS.2 x hx)⟩, fun blk' hr => ?_⟩
  rw [bind_frame hP hb hs hbv hS.1] at hr
  obtain ⟨v, hv, hrd'⟩ := hH blk' hr
  refine ⟨v, ?_, hrd blk' hr v hrd'⟩
  rw [evalOp_frame hP hb hs hbv (hS.2)]
  exact hv

/-! ## A store (`mstore` or `obj.store`) -/

theorem access_spec {structs : List (String × List Ty)} {f : HFunc} {a : Operand} {ty : Ty} {r o n : Nat}
    (h : access structs f a ty = some (r, o, n)) :
    ∃ xa, a = .var xa ∧ MemAvail.norm structs f normFuel (.var xa) = some (r, o) ∧
      H.sizeOf structs H.sizeFuel ty = some n ∧ 0 < n ∧ o + n < 2 ^ 256 := by
  unfold access at h
  cases a with
  | imm _ _ => simp [MemAvail.norm, normFuel] at h
  | var xa =>
    cases hn : MemAvail.norm structs f normFuel (.var xa) with
    | none => simp [hn] at h
    | some p =>
      obtain ⟨r', o'⟩ := p
      cases hs : H.sizeOf structs H.sizeFuel ty with
      | none => simp [hn, hs] at h
      | some n' =>
        simp only [hn, hs] at h
        split at h
        · next hc =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨xa, rfl, hn, rfl, hc.1, hc.2⟩
        · cases h

theorem cells_length_of_fit {structs : List (String × List Ty)} {ty : Ty} {n : Nat} {y : H.Val}
    (hn : H.sizeOf structs H.sizeFuel ty = some n)
    (hfit : (Ty.value ty = true ∧ y.fits ty = true) ∨
      (Ty.value ty = false ∧ Ty.hType structs H.sizeFuel ty = true ∧ y.fitsIn structs ty = true)) :
    y.cells.length = n := by
  rcases hfit with ⟨hv, hf⟩ | ⟨hv, hh, hf⟩
  · rw [MemAvail.sizeOf_value hv] at hn
    obtain rfl : 32 = n := Option.some.inj hn
    exact cells_length y (Val.isScalar_of_fits hf)
  · exact Val.fitsIn_cells_length structs H.sizeFuel ty y n hh hn hf

theorem ops_dom {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) :
    ∀ o ∈ s.inst.ops, ∀ x, o = .var x → DomAt f.skel f.dom b k x :=
  fun o ho x hox => ops_domAt hP hb hr hs o (by rw [← HInst.ops_eq_args]; exact ho) x hox

theorem tr_store {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {a v : Operand} {ty : Ty} (hinst : s.inst = .base (.mstore a v ty) ∨ s.inst = .objStore ty a v) {r o n : Nat}
    (hacc : access c.structs f a ty = some (r, o, n)) {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val}
    (hpf : PointFacts c f b k e st) {F : List Fact} (hF : FactsInv f c.structs b k e st F)
    (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    FactsInv f c.structs b (k + 1) e₁ st' (⟨r, o, ty, n, v⟩ :: kill r o n F) := by
  obtain ⟨xa, rfl, hn, hsz, hn0, hlt⟩ := access_spec hacc
  cases h with
  | ok hi =>
    obtain ⟨x, y, n', rng, hx, hsc, hy, rfl, hsz', hrange, rfl, hfit⟩ := stepInst_store_ok hinst hi
    obtain rfl : n = n' := Option.some.inj (hsz.symm.trans hsz')
    have hops := ops_dom hP hb hr hs
    have hxa : DomAt f.skel f.dom b k xa :=
      hops (.var xa) (by rcases hinst with h | h <;> rw [h] <;> simp [HInst.ops, Inst.args]) xa rfl
    have hvdom : ∀ x', v = .var x' → DomAt f.skel f.dom b k x' := fun x' hx' =>
      hops v (by rcases hinst with h | h <;> rw [h] <;> simp [HInst.ops, Inst.args]) x' hx'
    obtain ⟨blk', m, hrv, hrr, hxe, hdr, hdm⟩ := norm_sound hP hb hr hpf.dp hpf.pi hpf.ri normFuel xa r o hn hxa
    have hx' : x = .ptr blk' o := by
      simp only [H.evalOp] at hx
      rw [hxe] at hx
      rw [← Option.some.inj hx, Nat.mod_eq_of_lt (by omega)]
    subst hx'
    obtain ⟨hrng, bv, hbv', hle, hlt'⟩ := MemAvail.range_ptr hrange hn0
    subst hrng
    obtain ⟨bv₂, hbv₂, hsize, hbytes⟩ := dims_blocks hdm
    obtain rfl : bv₂ = bv := Option.some.inj (hbv₂.symm.trans hbv')
    have hb₁ : blk' < st.blocks.size := dims_lt hdm
    obtain ⟨hlt₂, hget⟩ := Array.getElem?_eq_some_iff.mp hbv'
    have hsz2 : o + n ≤ st.blocks[blk'].bytes.size := by rw [hget]; omega
    have hreads := reads_write (structs := c.structs) (y := y) hb₁ hsz2 hsz hfit
    have hlen : y.cells.length = n := cells_length_of_fit hsz hfit
    intro φ hφ
    rcases List.mem_cons.mp hφ with rfl | hφ
    · refine ⟨⟨hrv, hsz, hn0, hlt⟩, ⟨domAt_le hdr, fun x' hx' => domAt_le (hvdom x' hx')⟩, fun blk'' hr'' => ?_⟩
      rw [bind_frame hP hb hs hbv hdr, hrr] at hr''
      obtain rfl : blk' = blk'' := (Val.ptr.inj (Option.some.inj hr'')).1
      exact ⟨y, by rw [evalOp_frame hP hb hs hbv hvdom]; exact hy, hreads⟩
    · obtain ⟨hφF, hdisj⟩ := List.mem_filter.mp hφ
      obtain ⟨hW, hS, hH⟩ := hF _ hφF
      have hld := sizeOf_len hW
      have hrd : ∀ blk'', e[φ.root]? = some (.ptr blk'' 0) → ∀ v', Reads c.structs st blk'' φ.off φ.len φ.ty v' →
          Reads c.structs (st.write (.at blk' o) y.cells) blk'' φ.off φ.len φ.ty v' := by
        intro blk'' hr'' v' hrd'
        by_cases hroot : φ.root = r
        · rw [hroot, hrr] at hr''
          obtain rfl : blk' = blk'' := (Val.ptr.inj (Option.some.inj hr'')).1
          have hd : φ.disjoint o n = true := by
            simp only [hroot, bne_self_eq_false, Bool.false_or] at hdisj
            exact hdisj
          refine Reads.congr_addr (cellsAt_write_disjoint st hb₁ y.cells ?_) (addrOf_write st _ y.cells) hld hrd'
          unfold Fact.disjoint at hd
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          rw [hlen]
          exact hd
        · have hne := hpf.ri.2 φ.root r blk'' blk' 0 0 hW.1 hrv hroot hr'' hrr
          exact Reads.congr_addr (cellsAt_write_ne st y.cells hne) (addrOf_write st _ y.cells) hld hrd'
      exact ⟨hW, fact_carry hP hb hs hbv hS hH hrd⟩
  | alloca hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
  | objAlloc hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
  | malloc hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'

/-! ## A load (`mload` or `obj.load`) -/

/-- A typed load keeps the state. -/
theorem stepInst_load_state {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st' : H.State} {i : HInst} {a : Operand}
    {ty : Ty} {vals : List H.Val} (hi : i = .base (.mload a ty) ∨ i = .objLoad ty a)
    (h : H.stepInst c I e st i = .ok vals st') : st' = st := by
  rcases hi with rfl | rfl
  · obtain ⟨-, -, -, -, hst, -⟩ := stepInst_mload_ok h
    exact hst
  · unfold H.stepInst at h
    simp only at h
    repeat' split at h
    all_goals first | (cases h; rfl) | cases h

/-- The facts after a typed load. -/
theorem tr_load_eq {structs : List (String × List Ty)} {f : HFunc} {F : List Fact} {s : HStmt} {a : Operand} {ty : Ty}
    (hinst : s.inst = .base (.mload a ty) ∨ s.inst = .objLoad ty a) :
    tr structs f F s = match s.dsts, access structs f a ty with
      | [(y, τ)], some (r, o, n) =>
        if τ == ty && Ty.value ty && !(F.any (·.at r o ty)) then ⟨r, o, ty, n, .var y⟩ :: F else F
      | _, _ => F := by
  rcases hinst with h | h <;> simp only [tr, trWith, h] <;> rfl

theorem tr_load {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {a : Operand} {ty : Ty} (hinst : s.inst = .base (.mload a ty) ∨ s.inst = .objLoad ty a) {e e₁ : HEnv}
    {st st' : H.State} {vals : List H.Val} (hpf : PointFacts c f b k e st) {F : List Fact}
    (hF : FactsInv f c.structs b k e st F) (h : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    FactsInv f c.structs b (k + 1) e₁ st' (tr c.structs f F s) := by
  cases h with
  | ok hi =>
    obtain rfl := (stepInst_load_state hinst hi).symm
    have hcarry : ∀ φ ∈ F, φ.Wf f c.structs ∧ φ.Scoped f b (k + 1) ∧ φ.Holds c.structs e₁ st := fun φ hφ => by
      obtain ⟨hW, hS, hH⟩ := hF φ hφ
      exact ⟨hW, fact_carry hP hb hs hbv hS hH (fun _ _ _ hh => hh)⟩
    rw [tr_load_eq hinst]
    split
    · rename_i _ _ y τ r o n hd hacc
      split
      · rename_i hg
        simp only [Bool.and_eq_true, beq_iff_eq] at hg
        obtain ⟨x, v, n₀, hx, -, rfl, hsz, hval, -⟩ := stepInst_load_ok hinst (Ty.hType_value hg.1.2) hi
        obtain ⟨xa, rfl, hn, hsz', hn0, hlt⟩ := access_spec hacc
        have hops := ops_dom hP hb hr hs
        have hxa : DomAt f.skel f.dom b k xa :=
          hops (.var xa) (by rcases hinst with h | h <;> rw [h] <;> simp [HInst.ops, Inst.args]) xa rfl
        obtain ⟨blk', m, hrv, hrr, hxe, hdr, hdm⟩ := norm_sound hP hb hr hpf.dp hpf.pi hpf.ri normFuel xa r o hn hxa
        have hx' : x = .ptr blk' o := by
          simp only [H.evalOp] at hx
          rw [hxe] at hx
          rw [← Option.some.inj hx, Nat.mod_eq_of_lt (by omega)]
        subst hx'
        obtain ⟨-, blk₂, o₂, hrange, hload⟩ := hval hg.1.2
        obtain ⟨hrng, -⟩ := MemAvail.range_ptr hrange (by omega)
        obtain ⟨hb₂, ho₂⟩ : blk₂ = blk' ∧ o₂ = o := by simpa using hrng
        rw [hb₂, ho₂] at hload
        intro φ hφ
        rcases List.mem_cons.mp hφ with rfl | hφ
        · refine ⟨⟨hrv, hsz', hn0, hlt⟩, ⟨domAt_le hdr, fun x' hx' => ?_⟩, fun blk'' hr'' => ?_⟩
          · obtain rfl : y = x' := Operand.var.inj hx'
            exact domAt_dst_succ hP hb hs (by rw [hd]; simp)
          · rw [bind_frame hP hb hs hbv hdr, hrr] at hr''
            obtain rfl : blk' = blk'' := (Val.ptr.inj (Option.some.inj hr'')).1
            have hbv' : H.bindVals c.structs e [(y, τ)] [v] = some e₁ := by rw [hd] at hbv; exact hbv
            refine ⟨v, by rw [DefFacts.bindVals_single hbv']; simp [H.evalOp], ?_⟩
            obtain rfl : n = 32 := by
              rw [MemAvail.sizeOf_value hg.1.2] at hsz'
              exact (Option.some.inj hsz').symm
            exact reads_of_load hg.1.2 hload
        · exact hcarry φ hφ
      · exact hcarry
    · exact hcarry
  | alloca hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
  | objAlloc hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
  | malloc hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'

/-! ## An allocation, and an instruction that writes no block -/

/-- What a fact reads survives a state with another block. -/
theorem reads_alloc {structs : List (String × List Ty)} {st st' : H.State} (hm : MemValid st) {blk off len : Nat}
    {ty : Ty} {v : H.Val} (hb : blk < st.blocks.size) (hl : Ty.value ty = true → len = 32) {k : H.BlockKind}
    {n addr : Nat} {fresh : List UInt8} (hbl : st'.blocks = (st.alloc k n addr fresh).blocks)
    (h : Reads structs st blk off len ty v) : Reads structs st' blk off len ty v := by
  refine Reads.congr_valid hm (cellsAt_congr (by rw [hbl]; exact alloc_get?_lt _ _ _ _ _ hb) off len) (fun b' hb' => ?_) hl h
  simp only [State.addrOf, hbl, alloc_get?, ite_eq_right (show b' ≠ st.blocks.size by omega)]

theorem reads_same {structs : List (String × List Ty)} {st st' : H.State} {blk off len : Nat} {ty : Ty} {v : H.Val}
    (hl : Ty.value ty = true → len = 32) (hbl : st'.blocks = st.blocks) (h : Reads structs st blk off len ty v) :
    Reads structs st' blk off len ty v :=
  Reads.congr_addr (cellsAt_congr (by rw [hbl]) off len) (by funext b'; simp only [State.addrOf, hbl]) hl h

theorem reads_allocObj {structs : List (String × List Ty)} {st st' : H.State} (hm : MemValid st) {blk off len : Nat}
    {ty : Ty} {v : H.Val} (hb : blk < st.blocks.size) (hl : Ty.value ty = true → len = 32)
    {n addr : Nat} {fresh : List UInt8} (hbl : st'.blocks = (st.allocObj n addr fresh).blocks)
    (h : Reads structs st blk off len ty v) : Reads structs st' blk off len ty v := by
  refine Reads.congr_valid hm (cellsAt_congr (by rw [hbl, allocObj_get?, ite_eq_right (by omega)]) off len)
    (fun b' hb' => ?_) hl h
  simp only [State.addrOf, hbl, allocObj_get?, ite_eq_right (show b' ≠ st.blocks.size by omega)]

theorem tr_alloc {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hinst : (∃ ty, s.inst = .base (.alloca ty)) ∨
      (∃ a, s.inst = .base (.malloc a)) ∨ ∃ ty, s.inst = .objAlloc ty) {e e₁ : HEnv} {st st' : H.State}
    {vals : List H.Val}
    (hpf : PointFacts c f b k e st) {F : List Fact} (hF : FactsInv f c.structs b k e st F)
    (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    FactsInv f c.structs b (k + 1) e₁ st' F := by
  have hcarry : ∀ {st'' : H.State} {k' n' addr' fresh'}, st''.blocks = (st.alloc k' n' addr' fresh').blocks →
      FactsInv f c.structs b (k + 1) e₁ st'' F := by
    intro st'' k' n' addr' fresh' hbl φ hφ
    obtain ⟨hW, hS, hH⟩ := hF φ hφ
    refine ⟨hW, fact_carry hP hb hs hbv hS hH (fun blk'' hr'' v' hrd' => ?_)⟩
    obtain ⟨blk₂, m, hv, hd⟩ := hpf.ri.1 φ.root _ hW.1 hr''
    obtain rfl : blk'' = blk₂ := (Val.ptr.inj hv).1
    exact reads_alloc hpf.mv (dims_lt hd) (sizeOf_len hW) hbl hrd'
  cases h with
  | ok hi =>
    rcases hinst with ⟨ty, hi'⟩ | ⟨a', hi'⟩ | ⟨ty, hi'⟩ <;> rw [hi'] at hi <;> simp [H.stepInst] at hi
  | alloca hs' hn ha hf => exact hcarry rfl
  | objAlloc hs' hn ha hf =>
    intro φ hφ
    obtain ⟨hW, hS, hH⟩ := hF φ hφ
    refine ⟨hW, fact_carry hP hb hs hbv hS hH (fun blk'' hr'' v' hrd' => ?_)⟩
    obtain ⟨blk₂, m, hv, hd⟩ := hpf.ri.1 φ.root _ hW.1 hr''
    obtain rfl : blk'' = blk₂ := (Val.ptr.inj hv).1
    exact reads_allocObj hpf.mv (dims_lt hd) (sizeOf_len hW) rfl hrd'
  | malloc hs' hv hsc hbud ha hf => exact hcarry rfl

theorem tr_ro {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hw : writeFree s.inst = true) {e e₁ : HEnv}
    {st st' : H.State} {vals : List H.Val} {F : List Fact} (hF : FactsInv f c.structs b k e st F)
    (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    FactsInv f c.structs b (k + 1) e₁ st' F := by
  cases h with
  | ok hi =>
    have hbl : st'.blocks = st.blocks := by
      have := stepInst_blocks c I e st hw
      rw [hi] at this
      exact this
    intro φ hφ
    obtain ⟨hW, hS, hH⟩ := hF φ hφ
    exact ⟨hW, fact_carry hP hb hs hbv hS hH (fun _ _ _ hh => reads_same (sizeOf_len hW) hbl hh)⟩
  | alloca hs' => rw [hs'] at hw; simp [writeFree] at hw
  | objAlloc hs' => rw [hs'] at hw; simp [writeFree] at hw
  | malloc hs' => rw [hs'] at hw; simp [writeFree] at hw

/-! ## Any statement -/

theorem tr_inv {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hpf : PointFacts c f b k e st) {F : List Fact}
    (hF : FactsInv f c.structs b k e st F) (h : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    FactsInv f c.structs b (k + 1) e₁ st' (tr c.structs f F s) := by
  by_cases hm : ∃ a v ty, s.inst = .base (.mstore a v ty) ∨ s.inst = .objStore ty a v
  · obtain ⟨a, v, ty, hinst⟩ := hm
    cases hacc : access c.structs f a ty with
    | some p =>
      obtain ⟨r, o, n⟩ := p
      have : tr c.structs f F s = ⟨r, o, ty, n, v⟩ :: kill r o n F := by
        rcases hinst with hi | hi <;> simp [tr, trWith, hi, hacc]
      rw [this]
      exact tr_store hP hb hr hs hinst hacc hpf hF h hbv
    | none =>
      have : tr c.structs f F s = [] := by rcases hinst with hi | hi <;> simp [tr, trWith, hi, hacc]
      rw [this]
      intro φ hφ
      simp at hφ
  by_cases hl : ∃ a ty, s.inst = .base (.mload a ty) ∨ s.inst = .objLoad ty a
  · obtain ⟨a, ty, hinst⟩ := hl
    exact tr_load hP hb hr hs hinst hpf hF h hbv
  by_cases hal : (∃ ty, s.inst = .base (.alloca ty)) ∨ (∃ a, s.inst = .base (.malloc a)) ∨ ∃ ty, s.inst = .objAlloc ty
  · have : tr c.structs f F s = F := by
      rcases hal with ⟨ty, hi⟩ | ⟨a, hi⟩ | ⟨ty, hi⟩ <;> simp [tr, trWith, hi]
    rw [this]
    exact tr_alloc hP hb hs hal hpf hF h hbv
  · have : tr c.structs f F s = if writeFree s.inst = true then F else [] := by
      unfold tr trWith
      split
      all_goals first
        | exact absurd ⟨_, _, _, .inl ‹s.inst = _›⟩ hm
        | exact absurd ⟨_, _, _, .inr ‹s.inst = _›⟩ hm
        | exact absurd ⟨_, _, .inl ‹s.inst = _›⟩ hl
        | exact absurd ⟨_, _, .inr ‹s.inst = _›⟩ hl
        | exact absurd (.inl ⟨_, ‹s.inst = _›⟩) hal
        | exact absurd (.inr (.inl ⟨_, ‹s.inst = _›⟩)) hal
        | exact absurd (.inr (.inr ⟨_, ‹s.inst = _›⟩)) hal
        | rfl
    rw [this]
    by_cases hw : writeFree s.inst = true
    · rw [ite_eq_left hw]
      exact tr_ro hP hb hs hw hF h hbv
    · rw [ite_eq_right hw]
      intro φ hφ
      simp at hφ

/-! ## The entry of a block

A block claims facts at its entry (`MemAvailHint.hintOk`): their root and value are in scope there (`entryOk`), and none is a phi of the
block.  Entering the block binds its phis only (`enter_get`), so a fact that held before the phis holds after them. -/

theorem inScopeAt_spec {f : HFunc} (hP : hPre f = true) {blk : HBlock} {x : Nat}
    (h : inScopeAt (Steps.defsOf f.skel) f.dom blk x = true) :
    DomAt f.skel f.dom blk.id 0 x ∧ x ∉ blk.phis.map (·.dst) := by
  unfold inScopeAt at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h2' : ¬ (blk.phis.any (·.dst == x) = true) := fun hh => by
    rw [hh] at h2
    exact absurd h2 (by decide)
  refine ⟨Steps.useOkE_sound (DefinedH.hPre_ids hP) (hPre_valid hP) h1, fun hm => ?_⟩
  obtain ⟨φ, hφ, hx⟩ := List.mem_map.mp hm
  exact h2' (List.any_eq_true.mpr ⟨φ, hφ, by simp [hx]⟩)

theorem entryOk_spec {f : HFunc} (hP : hPre f = true) {blk : HBlock} {φ : Fact}
    (h : φ.entryOk (Steps.defsOf f.skel) f.dom blk = true) :
    φ.Scoped f blk.id 0 ∧ φ.root ∉ blk.phis.map (·.dst) ∧ ∀ x, φ.val = .var x → x ∉ blk.phis.map (·.dst) := by
  unfold Fact.entryOk at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hd, hn⟩ := inScopeAt_spec hP h1
  have key : ∀ x, φ.val = .var x → DomAt f.skel f.dom blk.id 0 x ∧ x ∉ blk.phis.map (·.dst) := fun x hx => by
    simp only [hx] at h2
    exact inScopeAt_spec hP h2
  exact ⟨⟨hd, fun x hx => (key x hx).1⟩, hn, fun x hx => (key x hx).2⟩

/-- A fact that holds before the phis of a block holds after them, when its root and value are no phi of the block. -/
theorem holds_enter {structs : List (String × List Ty)} {e e₁ : HEnv} {prev : Option Nat} {blk : HBlock}
    (he : H.enter structs e prev blk = some e₁) {st : H.State} {φ : Fact} (hr : φ.root ∉ blk.phis.map (·.dst))
    (hv : ∀ x, φ.val = .var x → x ∉ blk.phis.map (·.dst)) (hH : φ.Holds structs e st) : φ.Holds structs e₁ st := by
  intro b hroot
  rw [enter_get he _ hr] at hroot
  obtain ⟨v, hval, hrd⟩ := hH b hroot
  refine ⟨v, ?_, hrd⟩
  cases hq : φ.val with
  | imm w n => simpa [H.evalOp, hq] using hval
  | var x =>
    simp only [H.evalOp, hq] at hval ⊢
    rw [enter_get he x (hv x hq)]
    exact hval

end Fe.Sonatina.Stage3.Place.LsFacts
