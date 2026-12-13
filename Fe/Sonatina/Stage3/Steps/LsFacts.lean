import Fe.Sonatina.Stage3.Steps.LsAvail
import Fe.Sonatina.Cfg.MemAvailHint
import Fe.Sonatina.Cfg.FrameMem

/-!
# The availability facts hold along a block (`s3/loops`, `load_store`, tier A)

`FactsInv f structs b k e st F`: each fact of `F` is well formed (`Fact.Wf`: its root is a root of `f`, its length the size of its
type), in scope at the point before statement `k` of block `b` (`Fact.Scoped`: its root and its value's variable are defined above
the point), and holds (`Fact.Holds`: if the root is bound to a pointer to a block, the value is bound and a load of the fact's
type from the fact's place reads it).  `tr_inv`: the facts after a statement, `MemAvail.tr`, are those of the point after it:
a store (`mstore` or `obj.store`) makes its own and keeps the facts it does not overlap (a write to one block leaves the cells of another, and the
disjoint ones of its own, as they were: `cellsAt_write_ne`, `cellsAt_write_disjoint`), a load (`mload` or `obj.load`) makes one, an allocation (`alloca`, `evm_malloc`, `obj.alloc`) or an
instruction that writes no block keeps all, and anything else (a store at an unread address, a byte writer, a call, any other
instruction) keeps the facts at the private roots (`MemAvail.privRoots`) that none of its operands is derived from
(`MemAvail.keepPriv`): the block of such a root is reached only through addresses derived from it (`PrivInv`), so it is left as
it was (`keep_block`, `call_block`).  `FrameP`/`FrameB` carry `PrivInv` for a client, hop 0m among them
(`FrameP.store_mload`); `ParInv` is the entry watermark (`par_root_ne`).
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
theorem tr_load_eq {structs : List (String × List Ty)} {f : HFunc} {P : Steps.NatMap Unit} {F : List Fact} {s : HStmt}
    {a : Operand} {ty : Ty} (hinst : s.inst = .base (.mload a ty) ∨ s.inst = .objLoad ty a) :
    tr structs f P F s = match s.dsts, access structs f a ty with
      | [(y, τ)], some (r, o, n) =>
        if τ == ty && Ty.value ty && !(F.any (·.at r o ty)) then ⟨r, o, ty, n, .var y⟩ :: F else F
      | _, _ => F := by
  rcases hinst with h | h <;> simp only [tr, trWith, h] <;> rfl

theorem tr_load {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {a : Operand} {ty : Ty} (hinst : s.inst = .base (.mload a ty) ∨ s.inst = .objLoad ty a) {e e₁ : HEnv}
    {st st' : H.State} {vals : List H.Val} (hpf : PointFacts c f b k e st) {F : List Fact}
    (hF : FactsInv f c.structs b k e st F) (h : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) {P : Steps.NatMap Unit} :
    FactsInv f c.structs b (k + 1) e₁ st' (tr c.structs f P F s) := by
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

/-! ## The private roots

`MemAvail.privRoots` are the roots no statement, phi or terminator lets out (`escStmt`).  `PrivOk` is what the proofs use of
them: each is a root, and no statement or phi lets one out.  `PrivInv` is what a run keeps: no value bound to a variable that
is not derived from a private root (`PrivVar`), and no cell of memory, points into the block of a private root (`PrivBlk`).
So the block of a private root is reached only through addresses derived from it: a statement none of whose operands is
derived from the root leaves its block as it was (`keep_block`), and so does a call (`call_block`).  Why `PrivInv`
survives each statement (`PrivInv.step`, `PrivInv.call`, `PrivInv.enter`):

* a private root's allocation makes a new block, which no old value or cell points into; another allocation's value points
  into a new block, which is no private root's;
* a load gives a value of cells, which avoid the private blocks, wherever it loads from (`State.load_avoids`);
* a store writes the cells of a value whose root it lets out, so the value avoids them (`Val.cells_avoids`); a byte writer
  writes plain bytes, or (`mcopy`) cells copied out of memory, which avoid them;
* an address statement whose result `norm` reads gives a value derived from its base's root; every other instruction, and a
  call, lets all its operands out, so they avoid the private blocks, and so do its values and the cells it writes
  (`HStep.frame_ops`, `FrameAt`);
* a phi's incoming value is let out, so it avoids them. -/

/-- A variable derived from a private root of `P`: `norm` reads it back to one. -/
def PrivVar (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) (x : Nat) : Prop :=
  ∃ r, rootOf structs f (.var x) = some r ∧ inPriv P r = true

/-- The block of a private root of `P` in `e`. -/
def PrivBlk (P : Steps.NatMap Unit) (e : HEnv) (b : Nat) : Prop := ∃ r, inPriv P r = true ∧ e[r]? = some (.ptr b 0)

/-- What a run keeps of the private roots: no value bound to a variable not derived from one, and no cell, points into the
    block of one. -/
structure PrivInv (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) (e : HEnv) (st : H.State) :
    Prop where
  env : ∀ x v, e[x]? = some v → ¬ PrivVar structs f P x → v.Avoids (PrivBlk P e)
  mem : MemAvoidsAll (PrivBlk P e) st

/-- What the proofs use of the private roots: each is a root, and no statement or phi lets one out. -/
structure PrivOk (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) : Prop where
  root : ∀ r, inPriv P r = true → RootVar f r
  esc : ∀ blk ∈ f.blocks, ∀ s ∈ blk.body, ∀ r ∈ escStmt structs f s, inPriv P r = false
  phi : ∀ blk ∈ f.blocks, ∀ φ ∈ blk.phis, ∀ p ∈ φ.incoming, ∀ r, rootOf structs f p.1 = some r → inPriv P r = false

private theorem find?_insert_unit {r k : Nat} {m : Steps.NatMap Unit} (hm : m.find? r = some ()) :
    (m.insert k ()).find? r = some () := by
  rw [Steps.NatMap.find?_insert]
  split <;> simp [hm]

private theorem foldl_unit_mem {α : Type} {step : Steps.NatMap Unit → α → Steps.NatMap Unit} {r : Nat}
    (hmono : ∀ m a, m.find? r = some () → (step m a).find? r = some ()) :
    ∀ (l : List α) (m : Steps.NatMap Unit), m.find? r = some () → (l.foldl step m).find? r = some ()
  | [], _, hm => hm
  | a :: l, m, hm => foldl_unit_mem hmono l (step m a) (hmono m a hm)

private theorem foldl_unit_hit {α : Type} {step : Steps.NatMap Unit → α → Steps.NatMap Unit} {r : Nat}
    (hmono : ∀ m a, m.find? r = some () → (step m a).find? r = some ())
    {a : α} {l : List α} (ha : a ∈ l) (hit : ∀ m, (step m a).find? r = some ()) (m : Steps.NatMap Unit) :
    (l.foldl step m).find? r = some () := by
  induction l generalizing m with
  | nil => cases ha
  | cons x l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hx
    · exact foldl_unit_mem hmono l (step m a) (hit m)
    · exact ih hx (step m x)

private theorem foldl_unit_witness {α : Type} {step : Steps.NatMap Unit → α → Steps.NatMap Unit} {r : Nat} :
    ∀ (l : List α) (m : Steps.NatMap Unit),
      (l.foldl step m).find? r = some () → m.find? r ≠ some () →
      ∃ a ∈ l, ∃ m', (step m' a).find? r = some () ∧ m'.find? r ≠ some ()
  | [], m, h, hm => absurd h hm
  | a :: l, m, h, hm => by
    simp only [List.foldl_cons] at h
    by_cases h1 : (step m a).find? r = some ()
    · exact ⟨a, List.mem_cons_self, m, h1, hm⟩
    · obtain ⟨b, hb, m', hm1, hm2⟩ := foldl_unit_witness l (step m a) h h1
      exact ⟨b, List.mem_cons_of_mem a hb, m', hm1, hm2⟩

private theorem mergeAll_unit_hit {ms : List (Steps.NatMap Unit)} {r : Nat}
    {m : Steps.NatMap Unit} (hm : m ∈ ms) (hfind : m.find? r = some ()) :
    (Steps.NatMap.mergeAll ms).find? r = some () := by
  rw [Steps.NatMap.find?_mergeAll]
  cases h : ms.findSome? (·.find? r) with
  | some u => cases u; rfl
  | none =>
    have hnone := List.findSome?_eq_none_iff.mp h m hm
    rw [hfind] at hnone
    cases hnone

private theorem privStmtsChunk_sub (esc : Steps.NatMap Unit) :
    ∀ (rem : Nat) (ss : List HStmt) {s : HStmt}, s ∈ (privStmtsChunk esc rem ss).2 → s ∈ ss
  | rem, [], _, hs => by cases rem <;> cases hs
  | 0, _ :: _, _, hs => hs
  | rem + 1, _ :: rest, _, hs => List.mem_cons_of_mem _ (privStmtsChunk_sub esc rem rest hs)

private theorem privStmtsChunk_witness (esc : Steps.NatMap Unit) {r : Nat} :
    ∀ (rem : Nat) (ss : List HStmt),
      (privStmtsChunk esc rem ss).1.find? r = some () →
      ∃ s ∈ ss, ∃ τ, s.dsts = [(r, τ)] ∧ isRoot s = true ∧ (esc.find? r).isNone = true
  | rem, [], h => by cases rem <;> simp [privStmtsChunk] at h
  | 0, _ :: _, h => by simp [privStmtsChunk] at h
  | rem + 1, s :: rest, h => by
    simp only [privStmtsChunk] at h
    split at h
    · next x τ hd =>
      split at h
      · next hcond =>
        by_cases hrx : r = x
        · subst hrx
          obtain ⟨hroot, hescNone⟩ := Bool.and_eq_true_iff.mp hcond
          exact ⟨s, List.mem_cons_self, τ, hd, hroot, hescNone⟩
        · rw [Steps.NatMap.find?_insert] at h
          simp only [hrx, ↓reduceIte] at h
          obtain ⟨s', hs', hrest⟩ := privStmtsChunk_witness esc rem rest h
          exact ⟨s', List.mem_cons_of_mem _ hs', hrest⟩
      · obtain ⟨s', hs', hrest⟩ := privStmtsChunk_witness esc rem rest h
        exact ⟨s', List.mem_cons_of_mem _ hs', hrest⟩
    · obtain ⟨s', hs', hrest⟩ := privStmtsChunk_witness esc rem rest h
      exact ⟨s', List.mem_cons_of_mem _ hs', hrest⟩

private theorem privStmtsChunks_witness (esc : Steps.NatMap Unit) {r : Nat} :
    ∀ (fuel : Nat) (ss : List HStmt) {m : Steps.NatMap Unit},
      m ∈ privStmtsChunks esc fuel ss → m.find? r = some () →
      ∃ s ∈ ss, ∃ τ, s.dsts = [(r, τ)] ∧ isRoot s = true ∧ (esc.find? r).isNone = true
  | fuel, [], _, hm, _ => by cases fuel <;> cases hm
  | 0, s :: rest, _, hm, hfind => by
    simp only [privStmtsChunks, List.mem_singleton] at hm
    subst hm
    obtain ⟨s', hs', P', hP', hne'⟩ :=
      foldl_unit_witness (s :: rest) (.empty : Steps.NatMap Unit) hfind (by simp)
    split at hP'
    · next x τ hd =>
      split at hP'
      · next hcond =>
        have hrx : r = x := by
          by_contra hne
          rw [Steps.NatMap.find?_insert] at hP'
          simp [hne] at hP'
          exact hne' hP'
        subst hrx
        obtain ⟨hroot, hescNone⟩ := Bool.and_eq_true_iff.mp hcond
        exact ⟨s', hs', τ, hd, hroot, hescNone⟩
      · exact absurd hP' hne'
    · exact absurd hP' hne'
  | fuel + 1, s :: rest, m, hm, hfind => by
    simp only [privStmtsChunks, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact privStmtsChunk_witness esc 256 (s :: rest) hfind
    · obtain ⟨s', hs', hrest⟩ := privStmtsChunks_witness esc fuel _ hm' hfind
      exact ⟨s', privStmtsChunk_sub esc 256 (s :: rest) hs', hrest⟩

private theorem escStmtsChunk_hit (structs : List (String × List Ty))
    (acc : Operand → Ty → Option (Nat × Nat × Nat)) (rt : Operand → Option Nat) {r : Nat} :
    ∀ (rem : Nat) (ss : List HStmt) {s : HStmt},
      s ∈ ss → r ∈ escWith structs acc rt s →
      (escStmtsChunk structs acc rt rem ss).1.find? r = some () ∨
        s ∈ (escStmtsChunk structs acc rt rem ss).2
  | rem, [], _, hs, _ => by cases hs
  | 0, _ :: _, _, hs, _ => .inr hs
  | rem + 1, s' :: rest, s, hs, hrs => by
    simp only [escStmtsChunk]
    rcases List.mem_cons.mp hs with rfl | hrest
    · exact .inl (foldl_unit_hit (fun _ _ => find?_insert_unit) hrs
        (fun _ => by simp [Steps.NatMap.find?_insert]) _)
    · rcases escStmtsChunk_hit structs acc rt rem rest hrest hrs with hhit | htl
      · exact .inl (foldl_unit_mem (fun _ _ => find?_insert_unit) (escWith structs acc rt s') _ hhit)
      · exact .inr htl

private theorem escStmtsChunks_hit (structs : List (String × List Ty))
    (acc : Operand → Ty → Option (Nat × Nat × Nat)) (rt : Operand → Option Nat) {r : Nat} :
    ∀ (fuel : Nat) (ss : List HStmt) {s : HStmt},
      s ∈ ss → r ∈ escWith structs acc rt s →
      ∃ m ∈ escStmtsChunks structs acc rt fuel ss, m.find? r = some ()
  | _, [], _, hs, _ => by cases hs
  | 0, s' :: rest, s, hs, hrs => by
    refine ⟨_, List.mem_cons_self, ?_⟩
    have hbodyMono : ∀ (m : Steps.NatMap Unit) (st : HStmt), m.find? r = some () →
        ((escWith structs acc rt st).foldl (fun m r' => m.insert r' ()) m).find? r = some () :=
      fun m st hm => foldl_unit_mem (fun _ _ => find?_insert_unit) (escWith structs acc rt st) m hm
    refine foldl_unit_hit hbodyMono hs (fun m => ?_) .empty
    exact foldl_unit_hit (fun _ _ => find?_insert_unit) hrs
      (fun _ => by simp [Steps.NatMap.find?_insert]) m
  | fuel + 1, s' :: rest, s, hs, hrs => by
    simp only [escStmtsChunks]
    rcases escStmtsChunk_hit structs acc rt 256 (s' :: rest) hs hrs with hhit | htl
    · exact ⟨_, List.mem_cons_self, hhit⟩
    · obtain ⟨m, hm, hfind⟩ := escStmtsChunks_hit structs acc rt fuel _ htl hrs
      exact ⟨m, List.mem_cons_of_mem _ hm, hfind⟩

private theorem escPhiMap_hit (rt : Operand → Option Nat) {φ : Phi} {p : Operand × Nat} {r : Nat}
    (hp : p ∈ φ.incoming) (hrp : rt p.1 = some r) :
    (escPhiMap rt φ).find? r = some () := by
  unfold escPhiMap
  rw [Steps.NatMap.find?_ofList]
  have hmem : (r, ()) ∈ φ.incoming.filterMap (fun q => (rt q.1).map (·, ())) :=
    List.mem_filterMap.mpr ⟨p, hp, by simp [hrp]⟩
  cases h : (φ.incoming.filterMap (fun q => (rt q.1).map (·, ()))).lookup r with
  | some u => cases u; rfl
  | none =>
    have hne := List.lookup_eq_none_iff.mp h (r, ()) hmem
    simp at hne

theorem privRoots_ok {structs : List (String × List Ty)} {f : HFunc} (hP : hPre f = true) :
    PrivOk structs f (privRoots structs f) := by
  let acc := access structs f
  let rt := rootOf structs f
  let esc : Steps.NatMap Unit := Steps.NatMap.mergeAll (f.blocks.map (escBlockMap structs acc rt))
  have key : ∀ r, inPriv (privRoots structs f) r = true →
      RootVar f r ∧ (esc.find? r).isNone = true := by
    intro r hr
    rw [privRoots_eq] at hr
    unfold privWith inPriv at hr
    have hrSome : (Steps.NatMap.mergeAll (f.blocks.map fun b =>
        Steps.NatMap.mergeAll (privStmtsChunks esc 64 b.body))).find? r = some () := by
      cases hr' : (Steps.NatMap.mergeAll (f.blocks.map fun b =>
          Steps.NatMap.mergeAll (privStmtsChunks esc 64 b.body))).find? r with
      | none => rw [hr'] at hr; simp at hr
      | some u => cases u; rfl
    rw [Steps.NatMap.find?_mergeAll] at hrSome
    obtain ⟨mBlk, hmBlk, hfindBlk⟩ := List.exists_of_findSome?_eq_some hrSome
    obtain ⟨blk, hblk, rfl⟩ := List.mem_map.mp hmBlk
    rw [Steps.NatMap.find?_mergeAll] at hfindBlk
    obtain ⟨mChunk, hmChunk, hfindChunk⟩ := List.exists_of_findSome?_eq_some hfindBlk
    obtain ⟨s, hsm, τ, hd, hroot, hescNone⟩ := privStmtsChunks_witness esc 64 blk.body hmChunk hfindChunk
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hsm
    exact ⟨⟨s, defStmt_of_pos hP (hblock?_of_mem hP hblk) hk (by simp [hd]), hroot⟩, hescNone⟩
  refine ⟨fun r hr => (key r hr).1, fun blk hblk s hs r hrs => ?_, fun blk hblk φ hφ p hp r hrp => ?_⟩
  · cases hr : inPriv (privRoots structs f) r with
    | false => rfl
    | true =>
      have hesc : esc.find? r = some () := by
        refine mergeAll_unit_hit (List.mem_map.mpr ⟨blk, hblk, rfl⟩) ?_
        obtain ⟨m, hm, hfind⟩ := escStmtsChunks_hit structs acc rt 64 blk.body hs hrs
        exact mergeAll_unit_hit
          (List.mem_cons_of_mem _ (List.mem_append_right _ hm)) hfind
      have hn := (key r hr).2
      rw [hesc] at hn
      simp at hn
  · cases hr : inPriv (privRoots structs f) r with
    | false => rfl
    | true =>
      have hesc : esc.find? r = some () := by
        refine mergeAll_unit_hit (List.mem_map.mpr ⟨blk, hblk, rfl⟩) ?_
        exact mergeAll_unit_hit
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨φ, hφ, rfl⟩)))
          (escPhiMap_hit rt hp hrp)
      have hn := (key r hr).2
      rw [hesc] at hn
      simp at hn

/-! ### What a statement lets out -/

theorem escWith_byte {structs : List (String × List Ty)} {acc : Operand → Ty → Option (Nat × Nat × Nat)}
    {rt : Operand → Option Nat} {s : HStmt} {ws os : List Operand} (hw : byteWriter s.inst = some (ws, os)) :
    escWith structs acc rt s = os.filterMap rt := by
  unfold escWith
  split
  all_goals first
    | (next h => rw [h] at hw; simp [byteWriter] at hw)
    | (rw [hw])

theorem escWith_store {structs : List (String × List Ty)} {acc : Operand → Ty → Option (Nat × Nat × Nat)}
    {rt : Operand → Option Nat} {s : HStmt} {a v : Operand} {ty : Ty}
    (hinst : s.inst = .base (.mstore a v ty) ∨ s.inst = .objStore ty a v) :
    escWith structs acc rt s = (if (acc a ty).isSome then [] else [a].filterMap rt) ++ [v].filterMap rt := by
  rcases hinst with h | h <;> simp only [escWith, h]

/-- An instruction that is no load, store, byte writer or address statement `rt` reads lets every operand out. -/
theorem escWith_default {structs : List (String × List Ty)} {acc : Operand → Ty → Option (Nat × Nat × Nat)}
    {rt : Operand → Option Nat} {s : HStmt} (hl : ¬ ∃ a ty, s.inst = .base (.mload a ty) ∨ s.inst = .objLoad ty a)
    (hst : ¬ ∃ a v ty, s.inst = .base (.mstore a v ty) ∨ s.inst = .objStore ty a v) (hw : byteWriter s.inst = none)
    (ha : ¬ ∃ y τ a, s.dsts = [(y, τ)] ∧ addrStep structs s = some a ∧ (rt (.var y)).isSome = true) :
    escWith structs acc rt s = s.inst.ops.filterMap rt := by
  unfold escWith
  split
  · exact absurd ⟨_, _, .inl ‹_›⟩ hl
  · exact absurd ⟨_, _, .inr ‹_›⟩ hl
  · exact absurd ⟨_, _, _, .inl ‹_›⟩ hst
  · exact absurd ⟨_, _, _, .inr ‹_›⟩ hst
  · rw [hw]
    simp only
    split
    · next a y τ hsa hd =>
      split
      · next hy => exact absurd ⟨y, τ, a, hd, hsa, hy⟩ ha
      · rfl
    · rfl

/-! ### The private blocks -/

section priv

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {P : Steps.NatMap Unit}

theorem PrivBlk.lt {e : HEnv} {n : Nat} (he : EnvValid n e) {b : Nat} (h : PrivBlk P e b) : b < n := by
  obtain ⟨r, -, hr⟩ := h
  have := he r _ hr
  simpa [Val.Valid] using this

theorem privBlk_congr {e e₁ : HEnv} (h : ∀ r, inPriv P r = true → e₁[r]? = e[r]?) : PrivBlk P e₁ = PrivBlk P e := by
  funext b
  apply propext
  constructor
  · rintro ⟨r, hr, he⟩
    exact ⟨r, hr, by rw [← h r hr]; exact he⟩
  · rintro ⟨r, hr, he⟩
    exact ⟨r, hr, by rw [h r hr]; exact he⟩

/-- An operand derived from no private root avoids their blocks. -/
theorem PrivInv.op {structs : List (String × List Ty)} {e : HEnv} {st : H.State} (hI : PrivInv structs f P e st)
    {o : Operand} {v : H.Val} (ho : ∀ r, rootOf structs f o = some r → inPriv P r = false) (hv : H.evalOp e o = some v) :
    v.Avoids (PrivBlk P e) := by
  cases o with
  | imm w n =>
    simp only [H.evalOp, Option.some.injEq] at hv
    subst hv
    trivial
  | var x =>
    exact hI.env x v hv fun ⟨r, hr, hp⟩ => by rw [ho r hr] at hp; cases hp

/-- A value binding gives a variable its old value or one of the new. -/
theorem bindVals_mem {structs : List (String × List Ty)} {e e' : HEnv} {ds : List (Nat × Ty)} {vals : List H.Val}
    (h : H.bindVals structs e ds vals = some e') : ∀ (x : Nat) (v : H.Val), e'[x]? = some v → e[x]? = some v ∨ v ∈ vals := by
  unfold H.bindVals at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    have key : ∀ (l : List ((Nat × Ty) × H.Val)) (e0 : HEnv),
        (∀ (x : Nat) (v : H.Val), e0[x]? = some v → e[x]? = some v ∨ v ∈ vals) →
        (∀ p ∈ l, p.2 ∈ vals) → ∀ (x : Nat) (v : H.Val),
          (l.foldl (fun env (p : (Nat × Ty) × H.Val) => env.insert p.1.1 p.2) e0)[x]? = some v →
            e[x]? = some v ∨ v ∈ vals := by
      intro l
      induction l with
      | nil => intro e0 h0 _; exact h0
      | cons p l ih =>
        intro e0 h0 hl
        refine ih _ (fun y w hy => ?_) fun q hq => hl q (List.mem_cons_of_mem _ hq)
        rw [Std.TreeMap.getElem?_insert] at hy
        split at hy
        · cases hy
          exact .inr (hl p (List.mem_cons_self ..))
        · exact h0 y w hy
    exact key _ e (fun x v hx => .inl hx) fun p hp => (List.of_mem_zip hp).2
  · cases h

/-- The environment part of `PrivInv` after a binding of values that avoid the private blocks, by a statement that binds no
    private root. -/
theorem PrivInv.bind {structs : List (String × List Ty)} {e e₁ : HEnv} {st : H.State} {ds : List (Nat × Ty)}
    {vals : List H.Val} (hI : PrivInv structs f P e st) (hv : ∀ v ∈ vals, v.Avoids (PrivBlk P e))
    (hb : H.bindVals structs e ds vals = some e₁) :
    ∀ x v, e₁[x]? = some v → ¬ PrivVar structs f P x → v.Avoids (PrivBlk P e) := fun x v hx hnp =>
  (bindVals_mem hb x v hx).elim (fun h => hI.env x v h hnp) (hv v)

theorem memAvoidsAll_of_frame {U : Nat → Prop} {st st' : H.State} (hm : MemAvoidsAll U st) (hma : MemAvoids U st')
    (hk : ∀ b, U b → st'.blocks[b]? = st.blocks[b]?) : MemAvoidsAll U st' := by
  intro b blk hb c hc
  by_cases hu : U b
  · rw [hk b hu] at hb
    exact hm b blk hb c hc
  · exact hma b blk hb hu c hc

/-- A root variable reads back to itself. -/
theorem rootOf_root {structs : List (String × List Ty)} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hr : isRoot s = true) {x : Nat}
    (hx : x ∈ s.dsts.map (·.1)) : rootOf structs f (.var x) = some x := by
  simp [rootOf, normFuel, MemAvail.norm, defStmt_of_pos hP hb hs hx, hr]

theorem norm_succ {structs : List (String × List Ty)} :
    ∀ {n : Nat} {o : Operand} {p : Nat × Nat}, MemAvail.norm structs f n o = some p → MemAvail.norm structs f (n + 1) o = some p
  | 0, _, _, h => by simp [MemAvail.norm] at h
  | n + 1, .imm _ _, _, h => by simp [MemAvail.norm] at h
  | n + 1, .var x, p, h => by
    unfold MemAvail.norm at h ⊢
    cases hd : defStmt f x with
    | none => simp [hd] at h
    | some s =>
      simp only [hd] at h ⊢
      by_cases hr : isRoot s = true
      · rw [ite_eq_left hr] at h ⊢
        exact h
      · rw [ite_eq_right hr] at h ⊢
        cases ha : addrStep structs s with
        | none => simp [ha] at h
        | some a =>
          simp only [ha] at h ⊢
          cases a with
          | gep b' _ d =>
            dsimp only at h ⊢
            cases hn : MemAvail.norm structs f n (.var b') with
            | none => simp [hn] at h
            | some q => rw [norm_succ hn]; simpa [hn] using h
          | cast _ a' _ => dsimp only at h ⊢; exact norm_succ h
          | add b' k =>
            dsimp only at h ⊢
            cases hn : MemAvail.norm structs f n (.var b') with
            | none => simp [hn] at h
            | some q => rw [norm_succ hn]; simpa [hn] using h

/-- The base of an address statement has the root its result has. -/
theorem rootOf_base {structs : List (String × List Ty)} {y : Nat} {s : HStmt} {a : AddrStep} (hd : defStmt f y = some s)
    (ha : addrStep structs s = some a) {r : Nat} (hr : rootOf structs f (.var y) = some r) :
    rootOf structs f (.var a.base) = some r := by
  unfold rootOf at hr ⊢
  obtain ⟨⟨r', d⟩, hn, rfl⟩ := Option.map_eq_some_iff.mp hr
  change MemAvail.norm structs f (31 + 1) (.var y) = some (r', d) at hn
  unfold MemAvail.norm at hn
  simp only [hd, addrStep_not_root ha, ha] at hn
  cases a with
  | gep b' _ d₁ =>
    obtain ⟨⟨r₀, k₀⟩, hn', he⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    simp [AddrStep.base, normFuel, norm_succ hn']
  | cast _ a' _ => simp [AddrStep.base, normFuel, norm_succ hn]
  | add b' k =>
    obtain ⟨⟨r₀, k₀⟩, hn', he⟩ := Option.map_eq_some_iff.mp hn
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    simp [AddrStep.base, normFuel, norm_succ hn']

/-- A statement that is no root statement binds no private root. -/
theorem privBlk_nonroot (hP : hPre f = true) {structs : List (String × List Ty)} (hok : PrivOk structs f P) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hnr : isRoot s = false)
    {e e₁ : HEnv} {vals : List H.Val} (hbv : H.bindVals structs e s.dsts vals = some e₁) : PrivBlk P e₁ = PrivBlk P e :=
  privBlk_congr fun r hr => (DefinedH.bindVals_get hbv).1 r (rootVar_not_dst hP hb hs hnr (hok.root r hr))

/-- A root statement's state keeps every cell avoiding `U`. -/
theorem HStep.root_memAvoidsAll {U : Nat → Prop} {e : HEnv} {st st' : H.State} {s : HStmt} {vals : List H.Val}
    (hr : isRoot s = true) (h : HStep c I e st s (.ok vals st')) (hm : MemAvoidsAll U st) : MemAvoidsAll U st' := by
  cases h with
  | ok hi =>
    unfold isRoot at hr
    split at hr
    · next _ _ _ hi' => rw [hi'] at hi; simp [H.stepInst] at hi
    · next _ _ _ hi' => rw [hi'] at hi; simp [H.stepInst] at hi
    · next _ _ _ hi' => rw [hi'] at hi; simp [H.stepInst] at hi
    · cases hr
  | alloca hs hn ha hf => exact hm.alloc _ _ _ _
  | objAlloc hs hn ha hf => exact hm.allocObj _ _ _
  | malloc hs hv hsc hbud ha hf => exact fun b blk hb => hm.alloc _ _ _ _ b blk hb

/-- A typed load gives values of cells, which avoid what every cell avoids. -/
theorem stepInst_load_avoids {U : Nat → Prop} {e : HEnv} {st st' : H.State} {i : HInst} {a : Operand} {ty : Ty}
    {vals : List H.Val} (hi : i = .base (.mload a ty) ∨ i = .objLoad ty a) (hm : MemAvoidsAll U st)
    (h : H.stepInst c I e st i = .ok vals st') : ∀ v ∈ vals, v.Avoids U := by
  rcases hi with rfl | rfl <;> unfold H.stepInst at h <;> simp only at h <;> repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h
       simp only [List.mem_singleton, forall_eq]
       first
        | exact State.load_avoids hm ‹_›
        | exact State.loadTy_avoids hm _ _ _ _ _ _ _ ‹_›
        | exact State.loadV_avoids hm _ _ _ _ _ _ _ ‹_›
        | exact Val.Avoids.mono (U := fun _ => False) (n := 0) (fun _ _ => .inr (Nat.zero_le _))
            (Val.zeroOf_valid _ _ _ _ ‹_›) (Val.avoids_of_none (fun _ h => h) _))

/-- A byte writer gives no value and writes cells that avoid what every cell avoids. -/
theorem byteWriter_run {e : HEnv} {st st' : H.State} {i : HInst} {ws os : List Operand} {vals : List H.Val}
    (hw : byteWriter i = some (ws, os)) (h : H.stepInst c I e st i = .ok vals st') :
    vals = [] ∧ ∃ r cs, st' = st.write r cs ∧ ∀ U, MemAvoidsAll U st → ∀ c ∈ cs, c.Avoids U := by
  have hbytes : ∀ (bs : ByteArray) U, ∀ c ∈ bs.toList.map MByte.byte, MByte.Avoids U c := by
    intro bs U c hc
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
    trivial
  unfold byteWriter at hw
  split at hw <;> (try cases hw)
  all_goals
    unfold H.stepInst at h
    simp only [H.evmH, State.writeBytes, EvmOp.arity, EvmOp.memFree] at h
    repeat' split at h
  all_goals first
    | contradiction
    | (cases h; done)
    | (cases h
       first
        | exact ⟨rfl, _, _, rfl, fun U _ => hbytes _ U⟩
        | exact ⟨rfl, _, _, rfl, fun U hm c hc => by
            obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
            exact (hm.cells _ _ c' hc').init⟩)

/-- An address statement writes no block. -/
theorem addrStep_writeFree {structs : List (String × List Ty)} {s : HStmt} {a : AddrStep}
    (h : addrStep structs s = some a) : writeFree s.inst = true := by
  rcases (addrStep_spec h).2 with ⟨b, τ, is, d, -, -, hi | ⟨idxs, -, hi⟩ | ⟨el, len, w, i, -, -, -, hi⟩⟩ |
      ⟨op, x, ty, hi, -, -⟩ | ⟨b, k, -, hi | hi⟩ <;> simp [writeFree, hi]

/-- What a statement other than a call keeps of `PrivInv`. -/
theorem PrivInv.step (hP : hPre f = true) (hok : PrivOk c.structs f P) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val}
    (he : EnvValid st.blocks.size e) (hm : MemValid st) (hI : PrivInv c.structs f P e st)
    (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    PrivInv c.structs f P e₁ st' := by
  have hesc := hok.esc blk (List.mem_of_find?_eq_some hb) s (List.mem_of_getElem? hs)
  have hU : ∀ b', PrivBlk P e b' → b' < st.blocks.size := fun _ h => PrivBlk.lt he h
  by_cases hroot : isRoot s = true
  · obtain ⟨n, rfl, -⟩ := root_run hroot h
    obtain ⟨d, hd⟩ := isRoot_dsts hroot
    have hd₁ : d.1 ∈ s.dsts.map (·.1) := by simp [hd]
    rw [hd] at hbv
    obtain rfl := DefFacts.bindVals_single hbv
    have hsub : ∀ b', PrivBlk P (e.insert d.1 (.ptr st.blocks.size 0)) b' → PrivBlk P e b' ∨ st.blocks.size ≤ b' := by
      rintro b' ⟨r, hr, her⟩
      rw [insert_get] at her
      split at her
      · obtain rfl := (Val.ptr.inj (Option.some.inj her)).1
        exact .inr (Nat.le_refl _)
      · exact .inl ⟨r, hr, her⟩
    refine ⟨fun x v hx hnp => ?_, HStep.root_memAvoidsAll hroot h (MemAvoidsAll.mono hm hsub hI.mem)⟩
    rw [insert_get] at hx
    split at hx
    · next hxd =>
      obtain rfl := Option.some.inj hx
      rintro ⟨r, hr, her⟩
      rw [insert_get] at her
      split at her
      · next hrd =>
        refine hnp ⟨r, ?_, hr⟩
        rw [← hxd, ← hrd]
        exact rootOf_root hP hb hs hroot hd₁
      · have := he r _ her
        simp [Val.Valid] at this
    · exact Val.Avoids.mono hsub (he x v hx) (hI.env x v hx hnp)
  · have hnr : isRoot s = false := by simpa using hroot
    have hU₁ := privBlk_nonroot hP hok hb hs hnr hbv
    suffices hsuff : (∀ x v, e₁[x]? = some v → ¬ PrivVar c.structs f P x → v.Avoids (PrivBlk P e)) ∧
        MemAvoidsAll (PrivBlk P e) st' by
      rw [← hU₁] at hsuff
      exact ⟨hsuff.1, hsuff.2⟩
    by_cases hl : ∃ a ty, s.inst = .base (.mload a ty) ∨ s.inst = .objLoad ty a
    · obtain ⟨a, ty, hinst⟩ := hl
      cases h with
      | ok hi =>
        obtain rfl := stepInst_load_state hinst hi
        exact ⟨hI.bind (stepInst_load_avoids hinst hI.mem hi) hbv, hI.mem⟩
      | alloca hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
      | objAlloc hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
      | malloc hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
    by_cases hst : ∃ a v ty, s.inst = .base (.mstore a v ty) ∨ s.inst = .objStore ty a v
    · obtain ⟨a, v, ty, hinst⟩ := hst
      cases h with
      | ok hi =>
        obtain ⟨x, y, n, r, -, -, hy, rfl, -, -, rfl, -⟩ := stepInst_store_ok hinst hi
        have hya : y.Avoids (PrivBlk P e) := hI.op (fun r hr => hesc r (by
          unfold escStmt
          rw [escWith_store hinst]
          exact List.mem_append_right _ (by simp [hr]))) hy
        exact ⟨hI.bind (by simp) hbv, hI.mem.write r (Val.cells_avoids y hya)⟩
      | alloca hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
      | objAlloc hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
      | malloc hs' => rcases hinst with h | h <;> rw [h] at hs' <;> cases hs'
    cases hw : byteWriter s.inst with
    | some p =>
      obtain ⟨ws, os⟩ := p
      cases h with
      | ok hi =>
        obtain ⟨rfl, r, cs, rfl, hcs⟩ := byteWriter_run hw hi
        exact ⟨hI.bind (by simp) hbv, hI.mem.write r (hcs _ hI.mem)⟩
      | alloca hs' => rw [hs'] at hw; simp [byteWriter] at hw
      | objAlloc hs' => rw [hs'] at hw; simp [byteWriter] at hw
      | malloc hs' => rw [hs'] at hw; simp [byteWriter] at hw
    | none =>
      by_cases ha : ∃ y τ a, s.dsts = [(y, τ)] ∧ addrStep c.structs s = some a ∧
          (rootOf c.structs f (.var y)).isSome = true
      · obtain ⟨y, τ, a, hd, hsa, hy⟩ := ha
        cases h with
        | ok hi =>
          have hbl : st'.blocks = st.blocks := by
            have := stepInst_blocks c I e st (addrStep_writeFree hsa)
            rw [hi] at this
            exact this
          refine ⟨fun x v hx hnp => ?_, fun b' blk' hb' => hI.mem b' blk' (by rw [← hbl]; exact hb')⟩
          by_cases hxy : x = y
          · subst hxy
            obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hy
            have hrp : inPriv P r = false := by
              cases hp : inPriv P r
              · rfl
              · exact absurd ⟨r, hr, hp⟩ hnp
            have hbase := rootOf_base (defStmt_of_pos hP hb hs (by simp [hd])) hsa hr
            have hall : ∀ o ∈ s.inst.ops, ∀ v, H.evalOp e o = some v → v.Avoids (PrivBlk P e) := by
              intro o ho v hv
              rcases addrStep_ops hsa o ho with rfl | ⟨w, n, rfl⟩
              · refine hI.op (fun r' hr' => ?_) hv
                rw [hbase] at hr'
                obtain rfl := Option.some.inj hr'
                exact hrp
              · simp only [H.evalOp, Option.some.injEq] at hv
                subst hv
                trivial
            obtain ⟨hva, -, -⟩ := HStep.frame_ops (.ok hi) hU he hm hall hI.mem.memAvoids
            exact hI.bind hva hbv x v hx hnp
          · rw [(DefinedH.bindVals_get hbv).1 x (by simp [hd, hxy])] at hx
            exact hI.env x v hx hnp
        | alloca hs' => exact absurd hs' ((addrStep_not_alloc hsa).1 _)
        | objAlloc hs' => exact absurd hs' ((addrStep_not_alloc hsa).2.1 _)
        | malloc hs' => exact absurd hs' ((addrStep_not_alloc hsa).2.2 _)
      · have hall : ∀ o ∈ s.inst.ops, ∀ v, H.evalOp e o = some v → v.Avoids (PrivBlk P e) := by
          intro o ho v hv
          refine hI.op (fun r hr => hesc r ?_) hv
          unfold escStmt
          rw [escWith_default hl hst hw ha]
          exact List.mem_filterMap.mpr ⟨o, ho, hr⟩
        obtain ⟨hva, hma, hk⟩ := HStep.frame_ops h hU he hm hall hI.mem.memAvoids
        exact ⟨hI.bind hva hbv, memAvoidsAll_of_frame hI.mem hma hk⟩

/-- A call's arguments avoid the private blocks: a call lets every operand out. -/
theorem call_args_avoid {structs : List (String × List Ty)} (hok : PrivOk structs f P) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {e : HEnv} {st : H.State} (hI : PrivInv structs f P e st) {vs : List H.Val}
    (hvs : as.mapM (H.evalOp e) = some vs) : ∀ v ∈ vs, v.Avoids (PrivBlk P e) := by
  have hesc := hok.esc blk (List.mem_of_find?_eq_some hb) s (List.mem_of_getElem? hs)
  have hdef : escStmt structs f s = s.inst.ops.filterMap (rootOf structs f) :=
    escWith_default (by rintro ⟨a, ty, h | h⟩ <;> rw [hsi] at h <;> cases h)
      (by rintro ⟨a, v, ty, h | h⟩ <;> rw [hsi] at h <;> cases h) (by rw [hsi]; rfl)
      (by rintro ⟨y, τ, a, -, ha, -⟩; simp [addrStep, hsi] at ha)
  refine mapM_some_forall hvs fun o ho v hv => hI.op (fun r hr => hesc r ?_) hv
  rw [hdef]
  exact List.mem_filterMap.mpr ⟨o, by rw [hsi]; simpa [HInst.ops, Inst.args] using ho, hr⟩

/-- What a call keeps of `PrivInv`: it reaches no private block (`FrameAt`). -/
theorem PrivInv.call (hP : hPre f = true) {structs : List (String × List Ty)} (hok : PrivOk structs f P) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String}
    {as : List Operand} (hsi : s.inst = .base (.call g as)) {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val}
    (he : EnvValid st.blocks.size e) (hI : PrivInv structs f P e st) (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hF : ∃ vs, as.mapM (H.evalOp e) = some vs ∧ FrameAt vs st vals st') : PrivInv structs f P e₁ st' := by
  obtain ⟨vs, hvs, hfr⟩ := hF
  obtain ⟨hk, hrs, hma⟩ := hfr (PrivBlk P e) (fun _ h => PrivBlk.lt he h) (call_args_avoid hok hb hs hsi hI hvs)
    hI.mem.memAvoids
  have hU₁ := privBlk_nonroot hP hok hb hs (by simp [isRoot, hsi]) hbv
  exact ⟨by rw [hU₁]; exact hI.bind hrs hbv, by rw [hU₁]; exact memAvoidsAll_of_frame hI.mem hma hk⟩

/-- Entering a block keeps `PrivInv`: a phi's incoming value is let out. -/
theorem PrivInv.enter (hP : hPre f = true) {structs : List (String × List Ty)} (hok : PrivOk structs f P) {b : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) {e e₁ : HEnv} {st : H.State} {prev : Option Nat}
    (hI : PrivInv structs f P e st) (he : H.enter structs e prev blk = some e₁) : PrivInv structs f P e₁ st := by
  have hU₁ : PrivBlk P e₁ = PrivBlk P e :=
    privBlk_congr fun r hr => enter_get he r (rootVar_not_phi hP hb (hok.root r hr))
  have hblk := List.mem_of_find?_eq_some hb
  unfold H.enter at he
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨vals, hv, hbv⟩ := he
  have hva : ∀ v ∈ vals, v.Avoids (PrivBlk P e) := by
    refine mapM_some_forall hv fun phi hphi v hev => ?_
    simp only [Option.bind_eq_some_iff] at hev
    obtain ⟨p, -, ⟨o, k⟩, hfind, hevo⟩ := hev
    exact hI.op (hok.phi blk hblk phi hphi (o, k) (List.mem_of_find?_eq_some hfind)) hevo
  exact ⟨by rw [hU₁]; exact hI.bind hva hbv, by rw [hU₁]; exact hI.mem⟩

/-- At the entry of a function no root is bound, so no block is private. -/
theorem PrivInv.init (hP : hPre f = true) {structs : List (String × List Ty)} (hok : PrivOk structs f P) {env : HEnv}
    {st : H.State} {args : List H.Val} (hp : H.bindVals structs {} f.params args = some env) :
    PrivInv structs f P env st := by
  have hnone : ∀ b, ¬ PrivBlk P env b := by
    rintro b ⟨r, hr, her⟩
    rw [rootVar_init_none hP hp (hok.root r hr)] at her
    cases her
  exact ⟨fun _ v _ _ => Val.avoids_of_none hnone v, fun _ _ _ c _ => MByte.avoids_of_none hnone c⟩

end priv

/-! ## The facts a statement keeps at private roots -/

section keep

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {P : Steps.NatMap Unit}

/-- A fact `keepPriv` keeps: one at a private root that no operand of the instruction is derived from. -/
theorem keepPriv_mem {rt : Operand → Option Nat} {priv : Nat → Bool} {i : HInst} {F : List Fact} {φ : Fact}
    (h : φ ∈ keepPriv rt priv i F) : φ ∈ F ∧ priv φ.root = true ∧ ∀ o ∈ i.ops, rt o ≠ some φ.root := by
  unfold keepPriv at h
  obtain ⟨hφ, hk⟩ := List.mem_filter.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hk
  refine ⟨hφ, hk.1, fun o ho hr => ?_⟩
  have hm : (i.ops.filterMap rt).contains φ.root = true := by
    simpa using List.mem_filterMap.mpr ⟨o, ho, hr⟩
  rw [hm] at hk
  cases hk.2

/-- An operand in scope that is not derived from the private root `r` avoids `r`'s block: if it is derived from no private
    root, `PrivInv` says so; if from another, its block is that root's (`norm_sound`), which is not `r`'s. -/
theorem val_avoids_root (hP : hPre f = true) (hok : PrivOk c.structs f P) {b k : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hpf : PointFacts c f b k e st) (hI : PrivInv c.structs f P e st) {r bφ : Nat} (hpr : inPriv P r = true)
    (her : e[r]? = some (.ptr bφ 0)) {o : Operand} (hsc : ∀ x, o = .var x → DomAt f.skel f.dom b k x)
    (hn : rootOf c.structs f o ≠ some r) {v : H.Val} (hv : H.evalOp e o = some v) : v.Avoids (· = bφ) := by
  have hsub : ∀ b', b' = bφ → PrivBlk P e b' := fun _ h => h ▸ ⟨r, hpr, her⟩
  cases hro : rootOf c.structs f o with
  | none => exact (hI.op (fun r' hr' => by rw [hro] at hr'; cases hr') hv).sub hsub
  | some r' =>
    cases hp : inPriv P r' with
    | false => exact (hI.op (fun r'' hr'' => by rw [hro] at hr''; cases hr''; exact hp) hv).sub hsub
    | true =>
      have hne : r' ≠ r := fun h => hn (h ▸ hro)
      cases o with
      | imm w n => simp [rootOf, normFuel, MemAvail.norm] at hro
      | var x =>
        obtain ⟨⟨r₀, d⟩, hnm, he⟩ := Option.map_eq_some_iff.mp hro
        obtain rfl : r₀ = r' := he
        obtain ⟨blk', m, hrv, hrr, hxe, -, -⟩ :=
          norm_sound hP hb hr hpf.dp hpf.pi hpf.ri normFuel x r₀ d hnm (hsc x rfl)
        simp only [H.evalOp] at hv
        rw [hxe] at hv
        obtain rfl := Option.some.inj hv
        exact hpf.ri.2 r₀ r blk' bφ 0 0 hrv (hok.root r hpr) hne hrr her

/-- A statement none of whose operands is derived from the private root `r` leaves `r`'s block as it was. -/
theorem keep_block (hP : hPre f = true) (hok : PrivOk c.structs f P) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    {st st' : H.State} {vals : List H.Val} (hpf : PointFacts c f b k e st) (hI : PrivInv c.structs f P e st)
    {r bφ : Nat} (hpr : inPriv P r = true) (her : e[r]? = some (.ptr bφ 0))
    (hn : ∀ o ∈ s.inst.ops, rootOf c.structs f o ≠ some r) (h : HStep c I e st s (.ok vals st')) :
    st'.blocks[bφ]? = st.blocks[bφ]? :=
  (HStep.frame_ops h (U := (· = bφ)) (fun _ hb' => hb' ▸ PrivBlk.lt hpf.ev ⟨r, hpr, her⟩) hpf.ev hpf.mv
    (fun o ho _ hv => val_avoids_root hP hok hb hr hpf hI hpr her (ops_dom hP hb hr hs o ho) (hn o ho) hv)
    (fun b' blk' hb' _ c' hc => (hI.mem b' blk' hb' c' hc).sub fun _ h => h ▸ ⟨r, hpr, her⟩)).2.2 bφ rfl

/-- A call leaves every private block as it was: it lets its arguments out, so they avoid them (`FrameAt`). -/
theorem call_block {structs : List (String × List Ty)} (hok : PrivOk structs f P) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {e : HEnv} {st st' : H.State} {vs vals : List H.Val}
    (he : EnvValid st.blocks.size e) (hI : PrivInv structs f P e st) (hvs : as.mapM (H.evalOp e) = some vs)
    (hF : FrameAt vs st vals st') {bφ : Nat} (hbφ : PrivBlk P e bφ) : st'.blocks[bφ]? = st.blocks[bφ]? :=
  (hF (PrivBlk P e) (fun _ h => PrivBlk.lt he h) (call_args_avoid hok hb hs hsi hI hvs) hI.mem.memAvoids).1 bφ hbφ

/-- The facts of `F'`, each a fact of `F` whose root's block the statement left as it was, hold after it. -/
theorem facts_keep (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hpf : PointFacts c f b k e st)
    (hext : st.Ext st') {F F' : List Fact} (hF : FactsInv f c.structs b k e st F)
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    (hk : ∀ φ ∈ F', φ ∈ F ∧ ∀ bφ, e[φ.root]? = some (.ptr bφ 0) → st'.blocks[bφ]? = st.blocks[bφ]?) :
    FactsInv f c.structs b (k + 1) e₁ st' F' := by
  intro φ hφ
  obtain ⟨hmem, hkb⟩ := hk φ hφ
  obtain ⟨hW, hS, hH⟩ := hF φ hmem
  exact ⟨hW, fact_carry hP hb hs hbv hS hH fun bφ hr v hrd =>
    Reads.congr_valid hpf.mv (cellsAt_congr (hkb bφ hr) φ.off φ.len) (fun b' hb' => hext.addr b' hb') (sizeOf_len hW) hrd⟩

/-- The facts `keepPriv` keeps hold after the statement. -/
theorem tr_keep (hP : hPre f = true) (hok : PrivOk c.structs f P) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e e₁ : HEnv}
    {st st' : H.State} {vals : List H.Val} (hpf : PointFacts c f b k e st) (hI : PrivInv c.structs f P e st)
    (hext : st.Ext st') {F : List Fact} (hF : FactsInv f c.structs b k e st F) (h : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    FactsInv f c.structs b (k + 1) e₁ st' (keepPriv (rootOf c.structs f) (inPriv P) s.inst F) :=
  facts_keep hP hb hs hpf hext hF hbv fun φ hφ => by
    obtain ⟨hm, hp, hn⟩ := keepPriv_mem hφ
    exact ⟨hm, fun bφ her => keep_block hP hok hb hr hs hpf hI hp her hn h⟩

/-- The facts after a statement other than a call hold. -/
theorem tr_inv (hP : hPre f = true) (hok : PrivOk c.structs f P) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} (hpf : PointFacts c f b k e st)
    (hI : PrivInv c.structs f P e st) (hext : st.Ext st') {F : List Fact} (hF : FactsInv f c.structs b k e st F)
    (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    FactsInv f c.structs b (k + 1) e₁ st' (tr c.structs f P F s) := by
  by_cases hm : ∃ a v ty, s.inst = .base (.mstore a v ty) ∨ s.inst = .objStore ty a v
  · obtain ⟨a, v, ty, hinst⟩ := hm
    cases hacc : access c.structs f a ty with
    | some p =>
      obtain ⟨r, o, n⟩ := p
      have : tr c.structs f P F s = ⟨r, o, ty, n, v⟩ :: kill r o n F := by
        rcases hinst with hi | hi <;> simp [tr, trWith, hi, hacc]
      rw [this]
      exact tr_store hP hb hr hs hinst hacc hpf hF h hbv
    | none =>
      have : tr c.structs f P F s = keepPriv (rootOf c.structs f) (inPriv P) s.inst F := by
        rcases hinst with hi | hi <;> simp [tr, trWith, hi, hacc]
      rw [this]
      exact tr_keep hP hok hb hr hs hpf hI hext hF h hbv
  by_cases hl : ∃ a ty, s.inst = .base (.mload a ty) ∨ s.inst = .objLoad ty a
  · obtain ⟨a, ty, hinst⟩ := hl
    exact tr_load hP hb hr hs hinst hpf hF h hbv
  by_cases hal : (∃ ty, s.inst = .base (.alloca ty)) ∨ (∃ a, s.inst = .base (.malloc a)) ∨ ∃ ty, s.inst = .objAlloc ty
  · have : tr c.structs f P F s = F := by
      rcases hal with ⟨ty, hi⟩ | ⟨a, hi⟩ | ⟨ty, hi⟩ <;> simp [tr, trWith, hi]
    rw [this]
    exact tr_alloc hP hb hs hal hpf hF h hbv
  · have : tr c.structs f P F s =
        if writeFree s.inst = true then F else keepPriv (rootOf c.structs f) (inPriv P) s.inst F := by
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
      exact tr_keep hP hok hb hr hs hpf hI hext hF h hbv

/-- The facts after a call that returns hold: those at private roots, whose blocks the call leaves as they were. -/
theorem tr_call (hP : hPre f = true) (hok : PrivOk c.structs f P) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val}
    (hpf : PointFacts c f b k e st) (hI : PrivInv c.structs f P e st) (hext : st.Ext st') {F : List Fact}
    (hF : FactsInv f c.structs b k e st F) (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    (hFr : ∃ vs, as.mapM (H.evalOp e) = some vs ∧ FrameAt vs st vals st') :
    FactsInv f c.structs b (k + 1) e₁ st' (tr c.structs f P F s) := by
  obtain ⟨vs, hvs, hfr⟩ := hFr
  have htr : tr c.structs f P F s = keepPriv (rootOf c.structs f) (inPriv P) s.inst F := by
    simp [tr, trWith, hsi, writeFree]
  rw [htr]
  exact facts_keep hP hb hs hpf hext hF hbv fun φ hφ => by
    obtain ⟨hm, hp, -⟩ := keepPriv_mem hφ
    exact ⟨hm, fun bφ her => call_block hok hb hs hsi hpf.ev hI hvs hfr ⟨φ.root, hp, her⟩⟩

end keep

/-! ## What a client of the private roots carries

`FrameP` at the point before a statement and `FrameB` at the entry of a block, with the validity `S.V` gives (`EnvValid` and
`MemValid`, at `SimInv.eqSubV` and `eqSubVO`).  The lemmas below keep them along a run, as a `ClientV`'s fields need; a client
(`LsFwd`) puts them in its facts and reads the frame from `keep_block`, `call_block` and `FrameP.store_mload`. -/

/-- What a client of the private roots `P` carries at the point before statement `k` of block `b`. -/
structure FrameP (c : H.Ctx) (f : HFunc) (P : Steps.NatMap Unit) (b k : Nat) (e : HEnv) (st : H.State) : Prop where
  pi : PointInv f c.structs b k e
  dp : DefPoint (addrSpec c) f b k e st
  ri : RootInv f e st
  priv : PrivInv c.structs f P e st

/-- What a client of the private roots `P` carries at the entry of a block, before its phis. -/
structure FrameB (c : H.Ctx) (f : HFunc) (P : Steps.NatMap Unit) (e : HEnv) (st : H.State) (prev : Option Nat) :
    Prop where
  db : DefBlk (addrSpec c) f e st prev
  ri : RootInv f e st
  priv : PrivInv c.structs f P e st

section frame

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {P : Steps.NatMap Unit}

theorem FrameP.pf {b k : Nat} {e : HEnv} {st : H.State} (hK : FrameP c f P b k e st)
    (hV : EnvValid st.blocks.size e ∧ MemValid st) : PointFacts c f b k e st :=
  ⟨hK.pi, hK.dp, hK.ri, hV.1, hV.2⟩

/-- `stepOk`: a statement keeps it. -/
theorem FrameP.step (hP : hPre f = true) (hok : PrivOk c.structs f P) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e e₁ : HEnv}
    {st st' : H.State} {vals : List H.Val} (hV : EnvValid st.blocks.size e ∧ MemValid st) (hK : FrameP c f P b k e st)
    (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) (hadv : st.Ext st') :
    FrameP c f P b (k + 1) e₁ st' where
  pi := point_succ hP hb hs hK.pi hbv
  dp := DefFacts.defPoint_succ (st := st) hP hb hr hs hK.dp hbv (fun hsupp => (addrSpec c).run hsupp trivial h)
  ri := by
    by_cases hroot : isRoot s = true
    · exact rootInv_root hroot hK.ri hV.1 hadv h hbv
    · exact rootInv_nonroot hP hb hs (by simpa using hroot) hK.ri hadv hbv
  priv := PrivInv.step hP hok hb hs hV.1 hV.2 hK.priv h hbv

/-- `stepCall`: a call that returns keeps it. -/
theorem FrameP.call (hP : hPre f = true) (hok : PrivOk c.structs f P) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e e₁ : HEnv}
    {st st' : H.State} {g : String} {as : List Operand} {vals : List H.Val}
    (hV : EnvValid st.blocks.size e ∧ MemValid st) (hK : FrameP c f P b k e st) (hsi : s.inst = .base (.call g as))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) (hadv : st.Ext st')
    (hF : ∃ vs, as.mapM (H.evalOp e) = some vs ∧ FrameAt vs st vals st') : FrameP c f P b (k + 1) e₁ st' where
  pi := point_succ hP hb hs hK.pi hbv
  dp := DefFacts.defPoint_succ hP hb hr hs hK.dp hbv (fun hsupp => by simp [addrSpec, addrStep, hsi] at hsupp)
  ri := rootInv_nonroot hP hb hs (by simp [isRoot, hsi]) hK.ri hadv hbv
  priv := PrivInv.call hP hok hb hs hsi hV.1 hK.priv hbv hF

/-- `zero`: entering a block keeps it. -/
theorem FrameB.zero (hP : hPre f = true) (hok : PrivOk c.structs f P) {env env₁ : HEnv} {st : H.State}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hi : BlockInv f c.structs env prev b)
    (hpb : FrameB c f P env st prev) (he : H.enter c.structs env prev blk = some env₁) : FrameP c f P b 0 env₁ st where
  pi := point_zero (I := default) hP hi hb (by rw [← enter_eq c default]; exact he)
  dp := DefFacts.defPoint_zero hP hb hi hpb.db he
  ri := rootInv_enter hP hb hpb.ri he
  priv := PrivInv.enter hP hok hb hpb.priv he

/-- `edge`: leaving a block keeps it. -/
theorem FrameB.edge {b : Nat} {blk : HBlock} {e : HEnv} {st : H.State} (hb : f.block? b = some blk)
    (hK : FrameP c f P b blk.body.length e st) : FrameB c f P e st (some b) :=
  ⟨DefFacts.defPoint_edge hb hK.dp, hK.ri, hK.priv⟩

/-- `init`: the parameters bound, no root is. -/
theorem FrameB.init (hP : hPre f = true) (hok : PrivOk c.structs f P) {args : List H.Val} {env : HEnv} {st : H.State}
    (hp : H.bindVals c.structs {} f.params args = some env) : FrameB c f P env st none :=
  ⟨(fun _ h => by cases h), rootInv_init hP hp, PrivInv.init hP hok hp⟩

end frame

/-! ## For hop 0m: a store at a private root leaves the loads elsewhere -/

section store

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {P : Steps.NatMap Unit}

theorem range_cases {st : H.State} {x : H.Val} {n : Nat} {r : H.Range} (h : st.range x n = some r) :
    r = .empty ∨ ∃ b o, x = .ptr b o ∧ r = .at b o := by
  unfold State.range at h
  split at h
  · exact .inl (Option.some.inj h).symm
  · split at h
    · next b o =>
      split at h
      · split at h
        · exact .inr ⟨b, o, rfl, (Option.some.inj h).symm⟩
        · cases h
      · cases h
    all_goals cases h

/-- A typed load of a value type reads one block: it gives the same in a state that keeps that block and the address of each
    block. -/
theorem load_congr {st₁ st₂ : H.State} (hm : MemValid st₁) (hext : st₁.Ext st₂) {b o : Nat}
    (hb : st₂.blocks[b]? = st₁.blocks[b]?) {ty : Ty} (hv : Ty.value ty = true) {w : H.Val}
    (h : st₁.load b o ty = some w) : st₂.load b o ty = some w := by
  have hr : Reads [] st₁ b o 32 ty w := by unfold Reads; rw [ite_eq_left hv]; exact h
  have := Reads.congr_valid hm (cellsAt_congr hb o 32) (fun b' hb' => hext.addr b' hb') (fun _ => rfl) hr
  unfold Reads at this
  rw [ite_eq_left hv] at this
  exact this

/-- A load of a value type at an address whose block a state keeps gives the same in it. -/
theorem stepInst_mload_block {e : HEnv} {st₁ st₂ : H.State} {a : Operand} {ty : Ty} {w : H.Val}
    (hv : Ty.value ty = true) (hm : MemValid st₁) (hext : st₁.Ext st₂)
    (hb : ∀ b o, H.evalOp e a = some (.ptr b o) → st₂.blocks[b]? = st₁.blocks[b]?)
    (h : H.stepInst c I e st₁ (.base (.mload a ty)) = .ok [w] st₁) :
    H.stepInst c I e st₂ (.base (.mload a ty)) = .ok [w] st₂ := by
  unfold H.stepInst at h ⊢
  simp only at h ⊢
  cases hx : H.evalOp e a with
  | none => simp [hx] at h
  | some x =>
    cases hsx : x.isScalar
    · simp [hx, hsx] at h
    · cases hrg : st₁.range x 32 with
      | none => simp [hx, hsx, hv, hrg] at h
      | some r =>
        rcases range_cases hrg with rfl | ⟨b, o, rfl, rfl⟩
        · simp [hx, hsx, hv, hrg] at h
        · have hbb := hb b o hx
          have hr2 : st₂.range (.ptr b o) 32 = st₁.range (.ptr b o) 32 := by simp only [H.State.range, hbb]
          cases hld : st₁.load b o ty with
          | none => simp [hx, hsx, hv, hrg, hld] at h
          | some w' =>
            have hl2 := load_congr hm hext hbb hv hld
            simp [hx, hsx, hv, hrg, hld] at h
            subst h
            simp [hsx, hv, hr2, hrg, hl2]

/-- For hop 0m: a store through an address derived from a private root `r` leaves a load of a value type at an address in
    scope not derived from `r` as it was.  Decidable on the operands: `rootOf … a' = some r`, `inPriv P r`, and
    `rootOf … a ≠ some r`, with `P := privRoots structs f` computed once per function. -/
theorem FrameP.store_mload (hP : hPre f = true) (hok : PrivOk c.structs f P) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    {st st' : H.State} {vals : List H.Val} (hV : EnvValid st.blocks.size e ∧ MemValid st) (hK : FrameP c f P b k e st)
    (h : HStep c I e st s (.ok vals st')) (hadv : st.Ext st') {a' v' : Operand} {ty' : Ty}
    (hst : s.inst = .base (.mstore a' v' ty') ∨ s.inst = .objStore ty' a' v') {r : Nat}
    (hra : rootOf c.structs f a' = some r) (hpr : inPriv P r = true) {a : Operand} {ty : Ty} {w : H.Val}
    (hv : Ty.value ty = true) (ha : rootOf c.structs f a ≠ some r) (hsc : ∀ x, a = .var x → DomAt f.skel f.dom b k x)
    (hl : H.stepInst c I e st (.base (.mload a ty)) = .ok [w] st) :
    H.stepInst c I e st' (.base (.mload a ty)) = .ok [w] st' := by
  have hpf := hK.pf hV
  have hi : H.stepInst c I e st s.inst = .ok vals st' := by
    cases h with
    | ok hi => exact hi
    | alloca hs' => rcases hst with h | h <;> rw [h] at hs' <;> cases hs'
    | objAlloc hs' => rcases hst with h | h <;> rw [h] at hs' <;> cases hs'
    | malloc hs' => rcases hst with h | h <;> rw [h] at hs' <;> cases hs'
  obtain ⟨x, y, n, rg, hx, -, -, -, -, hrg, rfl, -⟩ := stepInst_store_ok hst hi
  cases a' with
  | imm => simp [rootOf, normFuel, MemAvail.norm] at hra
  | var x' =>
    obtain ⟨⟨r₀, d⟩, hnm, he⟩ := Option.map_eq_some_iff.mp hra
    obtain rfl : r₀ = r := he
    have hx' : Operand.var x' ∈ s.inst.ops := by rcases hst with h | h <;> rw [h] <;> simp [HInst.ops, Inst.args]
    obtain ⟨bφ, m, -, her, hxe, -, -⟩ :=
      norm_sound hP hb hr hpf.dp hpf.pi hpf.ri normFuel x' r₀ d hnm (ops_dom hP hb hr hs _ hx' x' rfl)
    simp only [H.evalOp] at hx
    rw [hxe] at hx
    obtain rfl := Option.some.inj hx
    refine stepInst_mload_block hv hpf.mv hadv (fun b' o' hb' => ?_) hl
    have hne : b' ≠ bφ := val_avoids_root hP hok hb hr hpf hK.priv hpr her hsc ha hb'
    rcases range_cases hrg with rfl | ⟨b₀, o₀, he₀, rfl⟩
    · rfl
    · obtain rfl := (Val.ptr.inj he₀).1
      exact write_blocks_get?_ne st _ hne

end store

/-! ## Parameters and roots: the entry watermark

`ParInv f n₀ e st`, with `n₀` the number of blocks when the run of `f` began: the parameters' values point below `n₀`, and
the roots' blocks are at or above it, since a root's block is made after the entry.  So an address derived from a parameter
(`normPar`) never addresses a root's block (`par_root_ne`), with no escape analysis.  The lemmas below keep it along a run,
for a client that puts `∃ n₀, ParInv f n₀ e st` in its facts. -/

/-- The entry watermark `n₀` of a run of `f`. -/
structure ParInv (f : HFunc) (n₀ : Nat) (e : HEnv) (st : H.State) : Prop where
  le : n₀ ≤ st.blocks.size
  par : ∀ p ∈ f.params, ∀ v, e[p.1]? = some v → v.Avoids (n₀ ≤ ·)
  root : ∀ r b o, RootVar f r → e[r]? = some (.ptr b o) → n₀ ≤ b

section par

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc}

/-- An address step keeps the blocks its base avoids. -/
theorem addrVal_avoids {U : Nat → Prop} {a : AddrStep} {v w : H.Val} (h : addrVal a v = some w) (hv : v.Avoids U) :
    w.Avoids U := by
  cases a <;> cases v <;> simp [addrVal, LsrVal.castV] at h
  all_goals try split at h
  all_goals try (obtain ⟨-, rfl⟩ := h)
  all_goals exact hv

theorem normPar_param {structs : List (String × List Ty)} :
    ∀ {n : Nat} {o : Operand} {p : Nat}, normPar structs f n o = some p → ∃ q ∈ f.params, q.1 = p
  | 0, _, _, h => by simp [normPar] at h
  | n + 1, .imm _ _, _, h => by simp [normPar] at h
  | n + 1, .var x, p, h => by
    unfold normPar at h
    split at h
    · next hx =>
      obtain rfl := Option.some.inj h
      obtain ⟨q, hq, hqx⟩ := List.any_eq_true.mp hx
      exact ⟨q, hq, by simpa using hqx⟩
    · cases hd : defStmt f x with
      | none => simp [hd] at h
      | some s =>
        simp only [hd] at h
        cases ha : addrStep structs s with
        | none => simp [ha] at h
        | some a =>
          simp only [ha] at h
          exact normPar_param h

/-- What `normPar` reads: the value of an operand in scope derived from a parameter avoids what the parameter's value does. -/
theorem normPar_sound (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State} (hD : DefPoint (addrSpec c) f b k e st)
    {U : Nat → Prop} : ∀ (n x p : Nat), normPar c.structs f n (.var x) = some p → DomAt f.skel f.dom b k x →
      (∀ w, e[p]? = some w → w.Avoids U) → ∀ v, e[x]? = some v → v.Avoids U := by
  intro n
  induction n with
  | zero => intro x p h; simp [normPar] at h
  | succ n ih =>
    intro x p h hdom hp v hv
    unfold normPar at h
    split at h
    · obtain rfl := Option.some.inj h
      exact hp v hv
    · cases hdef : defStmt f x with
      | none => simp [hdef] at h
      | some s =>
        simp only [hdef] at h
        cases ha : addrStep c.structs s with
        | none => simp [ha] at h
        | some a =>
          simp only [ha] at h
          obtain ⟨ba, ka, blkA, hbA, hsA, hxA⟩ := defStmt_pos hP hdef
          have hsupp : (addrSpec c).supp s = true := by simp [addrSpec, ha]
          obtain ⟨hops, w, hxw, hval⟩ := hD ba ka blkA s hbA hsA hsupp x hxA hdom
          obtain ⟨e₀, hroot', hre⟩ := root_anc hP hb hr
          have hbase : DomAt f.skel f.dom b k a.base :=
            AliasGen.domAt_after (uniqueDefs_of hP) hroot' hre (stmtAt_of_hblock hbA hsA hxA) hdom
              (.inr (hops _ (addrStep_base_op ha) a.base rfl))
          rw [hxw] at hv
          obtain rfl := Option.some.inj hv
          simp only [addrSpec, ha, Option.bind_some] at hval
          cases hbv : e[a.base]? with
          | none => simp [hbv] at hval
          | some vb =>
            simp only [hbv, Option.bind_some] at hval
            exact addrVal_avoids hval (ih a.base p h hbase hp vb hbv)

/-- An address derived from a parameter never addresses a root's block. -/
theorem par_root_ne (hP : hPre f = true) {b k : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State} (hpf : PointFacts c f b k e st) {n₀ : Nat}
    (hW : ParInv f n₀ e st) {a a' : Operand} {p r d : Nat} (ha : normPar c.structs f normFuel a = some p)
    (ha' : norm c.structs f normFuel a' = some (r, d)) (hsc : ∀ x, a = .var x → DomAt f.skel f.dom b k x)
    (hsc' : ∀ x, a' = .var x → DomAt f.skel f.dom b k x) {v : H.Val} (hv : H.evalOp e a = some v) :
    ∃ blk' o', H.evalOp e a' = some (.ptr blk' o') ∧ v.Avoids (· = blk') := by
  cases a' with
  | imm => simp [normFuel, MemAvail.norm] at ha'
  | var x' =>
    obtain ⟨blk', m, hrv, hrr, hxe, -, -⟩ := norm_sound hP hb hr hpf.dp hpf.pi hpf.ri normFuel x' r d ha' (hsc' x' rfl)
    refine ⟨blk', _, by simp only [H.evalOp]; exact hxe, ?_⟩
    have hge := hW.root r blk' 0 hrv hrr
    cases a with
    | imm => simp [normFuel, normPar] at ha
    | var x =>
      obtain ⟨q, hq, rfl⟩ := normPar_param ha
      have := normPar_sound hP hb hr hpf.dp normFuel x q.1 ha (hsc x rfl) (hW.par q hq) v hv
      exact this.sub fun b' hb' => hb' ▸ hge

/-- A parameter is no phi's result. -/
theorem param_not_phi (hP : hPre f = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) {q : Nat × Ty}
    (hq : q ∈ f.params) : q.1 ∉ blk.phis.map (·.dst) := by
  intro hm
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  obtain ⟨φ, hφ, hφx⟩ := List.mem_map.mp hm
  have h1 := Steps.phi_def hmem (φ := φ) (by simpa [H.HBlock.skel] using hφ)
  rw [hφx] at h1
  have := (uniqueDefs_of hP).fn (Steps.param_def (f := f.skel) hq) h1
  cases this

/-- A statement that is no root statement keeps the watermark, as the blocks grow: it binds no root and no parameter. -/
theorem ParInv.nonroot (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) (hnr : isRoot s = false) {structs : List (String × List Ty)} {e e₁ : HEnv}
    {st st' : H.State} {vals : List H.Val} {n₀ : Nat} (hW : ParInv f n₀ e st) (hle : st.blocks.size ≤ st'.blocks.size)
    (hbv : H.bindVals structs e s.dsts vals = some e₁) : ParInv f n₀ e₁ st' where
  le := hW.le.trans hle
  par q hq v hv := by
    have hnd : q.1 ∉ s.dsts.map (·.1) := fun hm =>
      (stmtAt_of_hblock hb hs hm).not_param (uniqueDefs_of hP) hq rfl
    rw [(DefinedH.bindVals_get hbv).1 q.1 hnd] at hv
    exact hW.par q hq v hv
  root r b' o hr hv := by
    rw [(DefinedH.bindVals_get hbv).1 r (rootVar_not_dst hP hb hs hnr hr)] at hv
    exact hW.root r b' o hr hv

/-- A statement keeps the watermark: a root statement binds its root to a new block, at or above it. -/
theorem ParInv.step (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {st st' : H.State} {vals : List H.Val} {n₀ : Nat}
    (hW : ParInv f n₀ e st) (h : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    (hadv : st.Ext st') : ParInv f n₀ e₁ st' := by
  by_cases hroot : isRoot s = true
  · obtain ⟨n, rfl, -⟩ := root_run hroot h
    obtain ⟨d, hd⟩ := isRoot_dsts hroot
    have hd₁ : d.1 ∈ s.dsts.map (·.1) := by simp [hd]
    rw [hd] at hbv
    obtain rfl := DefFacts.bindVals_single hbv
    refine ⟨hW.le.trans hadv.size_le, fun q hq v hv => ?_, fun r b' o hr hv => ?_⟩
    · rw [insert_get] at hv
      split at hv
      · next hq' =>
        exact ((stmtAt_of_hblock hb hs (hq' ▸ hd₁)).not_param (uniqueDefs_of hP) hq rfl).elim
      · exact hW.par q hq v hv
    · rw [insert_get] at hv
      split at hv
      · obtain rfl := (Val.ptr.inj (Option.some.inj hv)).1
        exact hW.le
      · exact hW.root r b' o hr hv
  · exact hW.nonroot hP hb hs (by simpa using hroot) hadv.size_le hbv

/-- Entering a block keeps the watermark: a phi binds no root and no parameter. -/
theorem ParInv.enter (hP : hPre f = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    {structs : List (String × List Ty)} {e e₁ : HEnv} {st : H.State} {prev : Option Nat} {n₀ : Nat}
    (hW : ParInv f n₀ e st) (he : H.enter structs e prev blk = some e₁) : ParInv f n₀ e₁ st where
  le := hW.le
  par q hq v hv := by
    rw [enter_get he q.1 (param_not_phi hP hb hq)] at hv
    exact hW.par q hq v hv
  root r b' o hr hv := by
    rw [enter_get he r (rootVar_not_phi hP hb hr)] at hv
    exact hW.root r b' o hr hv

/-- At the entry the watermark is the number of blocks: the parameters' values are valid, and no root is bound. -/
theorem ParInv.init (hP : hPre f = true) {structs : List (String × List Ty)} {env : HEnv} {st : H.State}
    {args : List H.Val} (he : EnvValid st.blocks.size env) (hp : H.bindVals structs {} f.params args = some env) :
    ParInv f st.blocks.size env st where
  le := Nat.le_refl _
  par q _ v hv := Val.Avoids.mono (U := fun _ => False) (fun _ h => .inr h) (he q.1 v hv) (Val.avoids_of_none (fun _ h => h) v)
  root r b o hr hv := by
    rw [rootVar_init_none hP hp hr] at hv
    cases hv

end par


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
