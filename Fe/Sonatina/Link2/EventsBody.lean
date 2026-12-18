import Fe.Sonatina.Link2.EventsBodyHelpers
import Fe.Sonatina.Link2.MappingSlotBody

/-! # Checked `<Event as Event>::emit<Evm>` (`EventsBody`)

Proves end-to-end Link 2 simulation (`FuncSimB`) for checked `<Event as std::evm::event::Event>::emit<Evm>`
functions (`0..4` topics, `1` static-word ABI payload field, `32`-byte heap budget), covering all
events in `FeERC20` (`Transfer`, `Approval`) and `WETH9` (`Deposit`, `Withdrawal`, `Transfer`, `Approval`)
for both `I.perm = true` (log emission + `MemBuffer` drop) and `I.perm = false` (`Exit.static`).
-/

namespace Fe.Link2

open Ethereum Fe.IR Fe.Sem Fe.Sonatina.H Fe.EVM Ethereum.UInt256 Fe.Link2.Events

/-! ## Section 1: `Fields` Lookup & `ValRel` Extraction -/

/-- Index into a `Fields` list. -/
def fieldsAt : Fields → Nat → Option Class
  | .nil, _ => none
  | .cons c _, 0 => some c
  | .cons _ cs, n + 1 => fieldsAt cs n

/-- Classes that correspond to a 1-word static scalar ABI payload (`ScalarEncVal`). -/
def isScalarEncClass : Class → Bool
  | .word bits false => decide (bits = 1 ∨ (1 < bits ∧ bits ≤ 256))
  | .agg (.cons (.word 256 false) .nil) => true
  | _ => false

theorem fieldsRel_at {G : W} {s : InterpState} :
    ∀ {cs : Fields} {xs : List Value} {hs : List Fe.Sonatina.H.Val} {idx : Nat} {c : Class},
      FieldsRel G s cs xs hs → fieldsAt cs idx = some c →
      ∃ x h, xs[idx]? = some x ∧ hs[idx]? = some h ∧ ValRel G s c x (some h)
  | .nil, _, _, _, _, _, h => by simp [fieldsAt] at h
  | .cons _ _, [], _, _, _, hfr, _ => by cases hfr
  | .cons _ _, _ :: _, [], _, _, hfr, _ => by cases hfr
  | .cons _ _, x :: _, h :: _, 0, _, hfr, hat => by
    simp only [fieldsAt, Option.some.injEq] at hat; subst hat
    exact ⟨x, h, rfl, rfl, hfr.1⟩
  | .cons _ cs, _ :: xs, _ :: hs, n + 1, c, hfr, hat =>
    fieldsRel_at (cs := cs) (xs := xs) (hs := hs) (idx := n) (c := c) hfr.2 hat

private theorem valRel_uint_nat {G : W} {s : InterpState} {bits : Nat} {vN : Value} {vU : Fe.Sonatina.H.Val}
    (hb : bits ≠ 1) (hvr : ValRel G s (.word bits false) vN (some vU)) :
    ∃ n : Nat, n < 2 ^ bits ∧ vN = .int n ∧ vU = .int bits n := by
  cases vN with
  | int z =>
    cases vU with
    | int b x =>
      simp only [ValRel] at hvr
      obtain ⟨hbEq, hxEq, _, hfits⟩ := hvr; rw [hbEq] at *; subst hxEq
      simp only [Fe.Sem.IntTy.fits, Fe.Sem.IntTy.min, Fe.Sem.IntTy.max,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hfits
      obtain ⟨hz0, hzmax⟩ := hfits
      have hpow : (2 : Int) ^ bits = ((2 ^ bits : Nat) : Int) := by norm_cast
      have hzlt : z < ((2 ^ bits : Nat) : Int) := by omega
      have hznat : z = Int.ofNat z.toNat := (Int.toNat_of_nonneg hz0).symm
      have hnlt : z.toNat < 2 ^ bits := by omega
      have hpat : (Fe.Sem.IntTy.mk bits false).pattern z = z.toNat := by
        simp only [Fe.Sem.IntTy.pattern]
        have hmod : z % ((2 ^ bits : Nat) : Int) = z := Int.emod_eq_of_lt hz0 hzlt
        rw [hmod]
      exact ⟨z.toNat, hnlt, by rw [hznat]; rfl, by rw [hpat]⟩
    | _ => simp [ValRel] at hvr
  | bool _ =>
    cases vU with
    | int _ _ => simp only [ValRel] at hvr; exact absurd hvr.1 hb
    | _ => simp [ValRel] at hvr
  | _ => simp [ValRel] at hvr

theorem valRel_scalarEnc {G : W} {s : InterpState} {c : Class} {vN : Value} {vU : Fe.Sonatina.H.Val}
    (hc : isScalarEncClass c = true) (hvr : ValRel G s c vN (some vU)) :
    ∃ word : Nat, ScalarEncVal vU vN word := by
  cases c with
  | word bits signed =>
    cases signed with
    | true => simp [isScalarEncClass] at hc
    | false =>
      simp only [isScalarEncClass, decide_eq_true_eq] at hc
      rcases hc with rfl | ⟨hb1, hble⟩
      · cases vN with
        | bool bv =>
          cases vU with
          | int b x =>
            simp only [ValRel] at hvr
            obtain ⟨_, rfl, rfl⟩ := hvr
            exact ⟨if bv then 1 else 0, .bool bv⟩
          | _ => simp [ValRel] at hvr
        | int _ =>
          cases vU with
          | int _ _ => simp only [ValRel] at hvr; exact absurd rfl hvr.2.2.1
          | _ => simp [ValRel] at hvr
        | _ => simp [ValRel] at hvr
      · obtain ⟨n, hn, rfl, rfl⟩ := valRel_uint_nat (by omega) hvr
        exact ⟨n, .uint hb1 hble hn⟩
  | agg fs =>
    cases fs with
    | nil => simp [isScalarEncClass] at hc
    | cons c0 cs =>
      cases c0 with
      | word bits signed =>
        cases signed with
        | true => simp [isScalarEncClass] at hc
        | false =>
          cases cs with
          | cons _ _ => simp [isScalarEncClass] at hc
          | nil =>
            have h256 : bits = 256 := by
              by_cases h : bits = 256
              · exact h
              · exfalso; simp [isScalarEncClass, h] at hc
            subst h256
            cases vN with
            | agg xs =>
              cases vU with
              | agg hs =>
                simp only [ValRel] at hvr
                cases hxs : xs.toList with
                | nil => rw [hxs] at hvr; cases hvr
                | cons x0 xs' =>
                  cases hs with
                  | nil => rw [hxs] at hvr; cases hvr
                  | cons h0 hs' =>
                    rw [hxs] at hvr
                    cases xs' with
                    | cons _ _ => cases hvr.2
                    | nil =>
                      cases hs' with
                      | cons _ _ => cases hvr.2
                      | nil =>
                        obtain ⟨w, hw, rfl, rfl⟩ := valRel_uint_nat (by decide) hvr.1
                        have hxsEq : xs = #[.int w] := by
                          rw [← Array.toList_inj]; simpa using hxs
                        subst hxsEq
                        exact ⟨w, .struct1 hw⟩
              | _ => simp [ValRel] at hvr
            | _ => simp [ValRel] at hvr
      | _ => simp [isScalarEncClass] at hc
  | _ => simp [isScalarEncClass] at hc

theorem valRel_topicStruct1 {G : W} {s : InterpState} {vN : Value} {vU : Fe.Sonatina.H.Val}
    (hvr : ValRel G s (.agg (.cons (.word 256 false) .nil)) vN (some vU)) :
    ∃ word : Nat, word < 2 ^ 256 ∧ vU = .agg [.int 256 word] ∧ vN = .agg #[.int word] := by
  cases vN with
  | agg xs =>
    cases vU with
    | agg hs =>
      simp only [ValRel] at hvr
      cases hxs : xs.toList with
      | nil => rw [hxs] at hvr; cases hvr
      | cons x0 xs' =>
        cases hs with
        | nil => rw [hxs] at hvr; cases hvr
        | cons h0 hs' =>
          rw [hxs] at hvr
          cases xs' with
          | cons _ _ => cases hvr.2
          | nil =>
            cases hs' with
            | cons _ _ => cases hvr.2
            | nil =>
              obtain ⟨w, hw, rfl, rfl⟩ := valRel_uint_nat (by decide) hvr.1
              have hxsEq : xs = #[.int w] := by
                rw [← Array.toList_inj]; simpa using hxs
              subst hxsEq
              exact ⟨w, hw, rfl, rfl⟩
    | _ => simp [ValRel] at hvr
  | _ => simp [ValRel] at hvr

/-! ## Section 2: `StRel.writeTempObjWritten` & U/N Step Utilities -/

/-- Writing `n` fully-written bytes at offset 0 of a temporary `ObjBlock` disjoint from `G.objs`
    preserves `StRel` without requiring any assumption on `G.heap` or `G.written`. -/
theorem StRel.writeTempObjWritten {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {objBlk n : Nat} {bs : List MByte}
    (hrel : StRel G s w st)
    (hobj : ObjBlock st objBlk n)
    (hobjDisj : ∀ e ∈ G.objs, e.block ≠ objBlk)
    (hlen : bs.length = n)
    (hwr : ∀ c ∈ bs, c.written = true) :
    StRel G s w (st.write (.at objBlk 0) bs) := by
  obtain ⟨mbObj, hmbObj, hkindObj, hszObj, hbytesObj, _⟩ := hobj
  have hobjLt : objBlk < st.blocks.size := (Array.getElem?_eq_some_iff.mp hmbObj).1
  have hmbEq : st.blocks[objBlk]'hobjLt = mbObj := (Array.getElem?_eq_some_iff.mp hmbObj).2
  have hheapDisj : ∀ e ∈ G.heap, e.block ≠ objBlk := by
    intro e he heq
    obtain ⟨mbH, hmbH, hkindH, _⟩ := hrel.heap.block e he
    rw [heq, hmbObj] at hmbH
    cases hmbH; rw [hkindObj] at hkindH; cases hkindH
  have hblk_ne : ∀ b', b' ≠ objBlk → (st.write (.at objBlk 0) bs).blocks[b']? = st.blocks[b']? := by
    intro b' hne
    rw [Fe.Sonatina.H.write_blocks_get?]
    cases h : st.blocks[b']? with
    | none => rfl
    | some blk => simp [hne]
  have hcells_ne : ∀ b' o' k', b' ≠ objBlk →
      (st.write (.at objBlk 0) bs).cellsAt b' o' k' = st.cellsAt b' o' k' := by
    intro b' o' k' hne
    simp only [Fe.Sonatina.H.State.cellsAt, hblk_ne b' hne]
  have haddr_w : (st.write (.at objBlk 0) bs).addrOf = st.addrOf :=
    Fe.Sonatina.H.addrOf_write st (.at objBlk 0) bs
  have hsz_write : (st.write (.at objBlk 0) bs).blocks.size = st.blocks.size :=
    Fe.Sonatina.H.write_blocks_size st objBlk 0 bs
  have hload_ne : ∀ b', b' ≠ objBlk → ∀ o' ty, (st.write (.at objBlk 0) bs).load b' o' ty = st.load b' o' ty := by
    intro b' hne o' ty; simp [Fe.Sonatina.H.State.load, hcells_ne b' o' _ hne, haddr_w]
  have hfold_congr : ∀ {α β : Type} {f g : α → β → Option α} {l : List β} {a : α},
      (∀ acc x, x ∈ l → f acc x = g acc x) → l.foldlM f a = l.foldlM g a := by
    intro α β f g l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro a hfg; simp only [List.foldlM_cons, hfg a x (.head _)]
      cases g a x with
      | none => rfl
      | some a' => exact ih fun acc y hy => hfg acc y (.tail _ hy)
  have hloadTy_ne : ∀ structs b', b' ≠ objBlk → ∀ fuel o' ty,
      (st.write (.at objBlk 0) bs).loadTy structs b' fuel o' ty = st.loadTy structs b' fuel o' ty := by
    intro structs b' hne fuel
    induction fuel with
    | zero => intro o' ty; cases ty <;> simp [Fe.Sonatina.H.State.loadTy, hload_ne b' hne]
    | succ fuel ih =>
      intro o' ty
      cases ty with
      | int _ | ptr _ | objRef _ => simp [Fe.Sonatina.H.State.loadTy, hload_ne b' hne]
      | struct _ | array _ _ | unit | constRef _ | enum _ =>
        unfold Fe.Sonatina.H.State.loadTy
        congr 1; funext tys; congr 1
        exact hfold_congr fun acc t _ => by rw [ih]
  have hloadV_ne : ∀ structs b', b' ≠ objBlk → ∀ fuel o' ty,
      (st.write (.at objBlk 0) bs).loadV structs b' fuel o' ty = st.loadV structs b' fuel o' ty := by
    intro structs b' hne fuel
    induction fuel with
    | zero => intro o' ty; cases ty <;> simp [Fe.Sonatina.H.State.loadV, hcells_ne b' _ _ hne, hload_ne b' hne]
    | succ fuel ih =>
      intro o' ty
      cases ty with
      | int _ | ptr _ | objRef _ => simp [Fe.Sonatina.H.State.loadV, hcells_ne b' _ _ hne, hload_ne b' hne]
      | enum name =>
        unfold Fe.Sonatina.H.State.loadV
        congr 1; funext ⟨tb, vs⟩; dsimp only; rw [ih]; congr 1; funext ⟨tag, _⟩
        cases tag with
        | int _ t =>
          dsimp only; split
          · congr 1; funext tys; congr 1; exact hfold_congr fun acc t' _ => by rw [ih]
          · rfl
        | _ => rfl
      | struct _ | array _ _ | unit | constRef _ =>
        unfold Fe.Sonatina.H.State.loadV
        congr 1; funext tys; congr 1; exact hfold_congr fun acc t _ => by rw [ih]
  exact
    { world := ⟨hrel.world.1, hrel.world.2.1, hrel.world.2.2.1, hrel.world.2.2.2.1, hrel.world.2.2.2.2⟩
      objs :=
        { inj := hrel.objs.inj, cellFree := hrel.objs.cellFree, tyMatch := hrel.objs.tyMatch,
          frags := fun e he blk hblk => by
            rw [hblk_ne e.block (hobjDisj e he)] at hblk
            intro c hc b' o' i hfrag
            rw [hsz_write]; exact hrel.objs.frags e he blk hblk c hc b' o' i hfrag
          block := fun e he => by
            obtain ⟨n', hsz', mb, hmb, hk, hmsz, hlen', hblt⟩ := hrel.objs.block e he
            exact ⟨n', hsz', mb, by rw [hblk_ne e.block (hobjDisj e he)]; exact hmb, hk, hmsz, hlen', hblt⟩
          cell := fun e he => by
            have hne := hobjDisj e he
            obtain ⟨x, hx, hrest⟩ := hrel.objs.cell e he
            refine ⟨x, hx, ?_⟩
            cases x with
            | none => intro n' hsz'; rw [hcells_ne e.block 0 n' hne]; exact hrest n' hsz'
            | some v =>
              obtain ⟨n', hv, hsz', hwr', hld, hvr⟩ := hrest
              refine ⟨n', hv, hsz', by rw [hcells_ne e.block 0 n' hne]; exact hwr', ?_, hvr⟩
              unfold LoadAt at hld ⊢
              simp only [hloadTy_ne G.structs e.block hne, hloadV_ne G.structs e.block hne]
              exact hld }
      heap :=
        { block := fun e he => by
            obtain ⟨mb, hmb, hk, hsz⟩ := hrel.heap.block e he
            exact ⟨mb, by rw [hblk_ne e.block (hheapDisj e he)]; exact hmb, hk, hsz⟩
          inj := hrel.heap.inj
          disj := hrel.heap.disj
          inMem := hrel.heap.inMem
          bytes := fun e he o ho hwo => by
            have hne := hheapDisj e he
            simp only [PlainByte, hblk_ne e.block hne]
            exact hrel.heap.bytes e he o ho hwo
          size := hrel.heap.size
          memGe := hrel.heap.memGe
          memLt := hrel.heap.memLt }
      req := hrel.req
      sum := hrel.sum
      writtenLt := fun b' lo hi hm => by
        rw [Fe.Sonatina.H.write_blocks_size]; exact hrel.writtenLt b' lo hi hm
      objWritten := fun b' lo hi hm hiso => by
        by_cases hbe : b' = objBlk
        · subst hbe
          have hpre := hrel.objWritten b' lo hi hm ⟨mbObj, hmbObj, hkindObj⟩
          let bs' := bs.zipIdx.foldl (fun a (c, i) => a.set! (0 + i) c) mbObj.bytes
          have hblkW : (st.write (.at b' 0) bs).blocks[b']? = some { mbObj with bytes := bs' } := by
            rw [Fe.Sonatina.H.write_blocks_get?, hmbObj]; simp [bs']
          rw [List.all_eq_true] at hpre ⊢
          intro c hc
          simp only [Fe.Sonatina.H.State.cellsAt, hblkW, List.mem_map, List.mem_range] at hc
          obtain ⟨j, hj, rfl⟩ := hc
          have hget' : bs'.getD (lo + j) (.byte 0) =
              if 0 + 0 ≤ lo + j ∧ lo + j < mbObj.bytes.size then (bs[lo + j - (0 + 0)]?).getD (mbObj.bytes.getD (lo + j) (.byte 0))
              else mbObj.bytes.getD (lo + j) (.byte 0) :=
            Fe.Sonatina.H.foldl_set_getD 0 (.byte 0) bs 0 mbObj.bytes (lo + j)
          by_cases hlt : lo + j < n
          · have hget : bs'.getD (lo + j) (.byte 0) = bs[lo + j]'(by omega) := by
              rw [hget', ite_eq_left (by omega)]
              simp [List.getElem?_eq_getElem (by omega : lo + j < bs.length)]
            rw [hget]; exact hwr _ (List.getElem_mem _)
          · have hget : bs'.getD (lo + j) (.byte 0) = mbObj.bytes.getD (lo + j) (.byte 0) := by
              rw [hget', ite_eq_right (by omega)]
            rw [hget]
            exact hpre _ (by simp only [Fe.Sonatina.H.State.cellsAt, hmbObj, List.mem_map, List.mem_range]; exact ⟨j, hj, rfl⟩)
        · have hiso0 : IsObj st b' := by
            obtain ⟨mb, hmb, hk⟩ := hiso
            rw [hblk_ne b' hbe] at hmb
            exact ⟨mb, hmb, hk⟩
          rw [hcells_ne b' lo (hi - lo) hbe]
          exact hrel.objWritten b' lo hi hm hiso0 }

private theorem hbody_objAlloc_step {S : HSection} {I : ExecutionEnv} {env : HEnv}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {ty : Fe.Sonatina.Ty} {rest : List HStmt}
    {st : Fe.Sonatina.H.State} {bo : BOut} {n : Nat}
    (h : ExecBody S I env ({ dsts := dsts, inst := .objAlloc ty } :: rest) st bo)
    (hsz : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel ty = some n) :
    ∃ addr fresh env',
      Fe.Sonatina.H.AddrOk addr n ∧ fresh.length = n ∧
      bindVals S.module.structs env dsts [.ptr st.blocks.size 0] = some env' ∧
      ExecBody S I env' rest (st.allocObj n addr fresh) bo := by
  cases h with
  | step hst => simp [stepInst] at hst
  | exit hst => simp [stepInst] at hst
  | ub hst => simp [stepInst] at hst
  | objAlloc hs hsz' ha hf hb hrest =>
    cases hs; rw [hsz] at hsz'; cases hsz'
    exact ⟨_, _, _, ha, hf, hb, hrest⟩
  | _ => simp_all

private theorem ev_stepVal_meta {fr fr' : Frame} {b : Body} {k : Nat} {v : ValueId} {val : Value}
    {rs : Array (Option Ref)} {ses : Array (ValueId × Frame × Array LaneCopy)}
    (h : fr' = (fr.setVal v val).succ)
    (hb : fr.body = b) (hblk : fr.block = 0) (hst : fr.stmt = k) (hp : fr.pending = none)
    (hsz : fr.env.size = b.values.size)
    (hr : fr.roots = rs) (hrsz : rs.size = b.roots.size)
    (hbr : fr.borrows = #[]) (hse : fr.sessions = ses)
    (hloc : (b.roots.all fun rt => match rt.kind with | .localSlot _ => true | _ => false) = true) :
    fr'.body = b ∧ fr'.block = 0 ∧ fr'.stmt = k + 1 ∧ fr'.work = [] ∧ fr'.pending = none ∧
    fr'.env.size = b.values.size ∧ fr'.roots = rs ∧
    fr'.borrows = #[] ∧ fr'.sessions = ses := by
  subst h
  have hloc' : ∀ i (hi : i < b.roots.size),
      (match b.roots[i].kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
    intro i hi
    have h1 := (Array.all_eq_true.mp hloc) i hi
    cases hk : b.roots[i].kind <;> simp [hk] at h1 ⊢
  exact ⟨hb, hblk, by simp [hst], rfl, hp, by simp [hsz],
    by rw [succ_roots, setVal_roots_local (by rw [hr, hb, hrsz]) (by rw [hb]; exact hloc')]; exact hr,
    by simp [hbr], by simp [hse]⟩

private theorem ev_stepSucc_meta {fr fr' : Frame} {b : Body} {k : Nat}
    {rs : Array (Option Ref)} {ses : Array (ValueId × Frame × Array LaneCopy)}
    (h : fr' = fr.succ)
    (hb : fr.body = b) (hblk : fr.block = 0) (hst : fr.stmt = k) (hp : fr.pending = none)
    (hsz : fr.env.size = b.values.size)
    (hr : fr.roots = rs) (hbr : fr.borrows = #[]) (hse : fr.sessions = ses) :
    fr'.body = b ∧ fr'.block = 0 ∧ fr'.stmt = k + 1 ∧ fr'.work = [] ∧ fr'.pending = none ∧
    fr'.env.size = b.values.size ∧ fr'.roots = rs ∧
    fr'.borrows = #[] ∧ fr'.sessions = ses := by
  subst h
  exact ⟨hb, hblk, by simp [hst], rfl, hp, by simp [hsz], hr, by simp [hbr], by simp [hse]⟩

/-! ## Section 3: `eventEmitRecOk` & Body Extraction -/

/-- Budgeted Link 2 checker for `<Event as std::evm::event::Event>::emit<Evm>` (`0..4` topics,
    `1` static-word ABI payload field, `32`-byte heap budget). -/
def eventEmitRecOk (P : Program) (U : HModule) (B : Budgets) (r : FnRec) : Bool :=
  decide (32 ≤ budgetOf B r.symbol) && (r.arity == 2) && (r.ret == .erased) &&
  match r.params, r.origin with
  | [⟨.param 0, .agg evFields⟩], .body fid _ _ =>
    match Fe.Link2.Events.eventEmitOk P U r.symbol fid with
    | some spec =>
      (match spec.dataFields with
       | [df] => (fieldsAt evFields df).map isScalarEncClass == some true
       | _ => false) &&
      spec.indexedFields.all (fun ix => fieldsAt evFields ix == some (.agg (.cons (.word 256 false) .nil)))
    | none => false
  | _, _ => false

theorem eventEmitRecOk_body {P : Program} {U : HModule} {B : Budgets} {r : FnRec}
    (h : eventEmitRecOk P U B r = true) :
    ∃ (f : FuncId) (func : Func) (owner : Owner) (proj dimpl : Bool) (res : TypeId) (body : Body),
      r.func? = some f ∧ P.funcs[f]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  unfold eventEmitRecOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨-, hmatch⟩ := h
  split at hmatch; swap; · cases hmatch
  rename_i evFields fid nparams unw hpar horig
  cases hev : Fe.Link2.Events.eventEmitOk P U r.symbol fid with
  | none => simp [hev] at hmatch
  | some spec =>
    unfold Fe.Link2.Events.eventEmitOk at hev
    cases hfU : U.func? r.symbol with
    | none => rw [hfU] at hev; cases hev
    | some _ =>
      rw [hfU] at hev
      cases hbN : bodyOf P fid with
      | none => rw [hbN] at hev; cases hev
      | some body =>
        unfold bodyOf nBodyOf at hbN
        cases hfn : P.funcs[fid]? with
        | none => simp [hfn] at hbN
        | some func =>
          rw [hfn] at hbN
          cases hfk : func.kind with
          | intrinsic _ _ _ _ => simp [hfk] at hbN
          | body owner proj dimpl res body' =>
            simp only [hfk, Option.some.injEq] at hbN
            subst hbN
            exact ⟨fid, func, owner, proj, dimpl, res, body', by simp [FnRec.func?, horig], hfn, hfk⟩

/-! ## Section 4: U-Side Prefix (`b0 → b1 → b3 → b5 → b4 → b2`) -/

private theorem eventEmitU_prefix {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gU encU slName : String} {encN : FuncId}
    {f : HFunc} {b0 b1 b3 b5 b4 : HBlock}
    {v0 vSlice vD vTup vBuf vBPtr vBLen vSlVal dFieldU bid1 bid3 bid5 bid4 bid2 : Nat}
    {snEv snTup snTup2 snBuf : String} {tyD : Fe.Sonatina.Ty}
    {G : W} {s1 : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {hsU : List Fe.Sonatina.H.Val} {vDU : Fe.Sonatina.H.Val} {vDN : Value} {word : Nat}
    {restEnc : List Frame}
    (hfU : S.module.func? gU = some f)
    (hfp : f.params = [(v0, .struct snEv)])
    (hb0 : f.blocks.head? = some b0) (hph0 : b0.phis = [])
    (hbd0 : b0.body = [⟨[(vSlice, .objRef (.struct slName))], .objAlloc (.struct slName)⟩])
    (ht0 : b0.term = .base (.jump bid1))
    (hslLookup : S.module.structs.lookup slName = some [.int 256, .int 256])
    (hb1 : f.block? bid1 = some b1) (hph1 : b1.phis = [])
    (hbd1 : b1.body =
      [⟨[(vD, tyD)], .extractConst (.var v0) dFieldU⟩,
       ⟨[(vTup, .struct snTup)], .aggMake (.struct snTup2) [.op (.var vD)]⟩,
       ⟨[(vBuf, .struct snBuf)], .base (.call encU [.var vTup])⟩])
    (ht1 : b1.term = .base (.jump bid3))
    (hne_Sl_0 : vSlice ≠ v0)
    (hne_Buf_0 : vBuf ≠ v0) (hne_Buf_Sl : vBuf ≠ vSlice)
    (hne_D_0 : vD ≠ v0) (hne_D_Sl : vD ≠ vSlice)
    (hne_Tup_0 : vTup ≠ v0) (hne_Tup_Sl : vTup ≠ vSlice)
    (hb3 : f.block? bid3 = some b3) (hph3 : b3.phis = [])
    (hbd3 : b3.body =
      [⟨[(vBPtr, .int 256)], .extractConst (.var vBuf) 0⟩,
       ⟨[(vBLen, .int 256)], .extractConst (.var vBuf) 1⟩])
    (ht3 : b3.term = .base (.jump bid5))
    (hne_BP_Buf : vBPtr ≠ vBuf) (hne_BP_0 : vBPtr ≠ v0) (hne_BP_Sl : vBPtr ≠ vSlice)
    (hne_BL_BP : vBLen ≠ vBPtr) (hne_BL_0 : vBLen ≠ v0) (hne_BL_Sl : vBLen ≠ vSlice)
    (hb5 : f.block? bid5 = some b5) (hph5 : b5.phis = [])
    (hbd5 : b5.body =
      [⟨[(vSlVal, .struct slName)], .aggMake (.struct slName) [.op (.var vBPtr), .op (.var vBLen)]⟩,
       ⟨[], .objStore (.struct slName) (.var vSlice) (.var vSlVal)⟩])
    (ht5 : b5.term = .base (.jump bid4))
    (hne_SV_0 : vSlVal ≠ v0) (hne_SV_Sl : vSlVal ≠ vSlice)
    (hb4 : f.block? bid4 = some b4) (hph4 : b4.phis = []) (hbd4 : b4.body = [])
    (ht4 : b4.term = .base (.jump bid2))
    (hencOk : encodeAbiPayloadOk P S.module encU encN 1 = true)
    (hdU : hsU[dFieldU]? = some vDU)
    (hsc : ScalarEncVal vDU vDN word)
    (hrel : StRel G s1 w st)
    (hbud : st.heapReq + 32 < heapBudget)
    (hrun : ExecFunc S I gU [.agg hsU] st o) :
    ∃ (slBlk b : Nat) (eBuf : HeapEntry) (G' : W) (sEnc : InterpState) (wEnc : World)
      (stSl : Fe.Sonatina.H.State) (envB5 : HEnv),
      envB5[v0]? = some (.agg hsU) ∧
      envB5[vSlice]? = some (.ptr slBlk 0) ∧
      eBuf ∈ G'.heap ∧ eBuf.block = b ∧ eBuf.len = 32 ∧
      G ≤ G' ∧ G'.spent = G.spent + 32 ∧ G'.objs = G.objs ∧ G'.frozen = G.frozen ∧
      CellsKeep s1.cells.size s1 sEnc G G' ∧
      StRel G' sEnc wEnc stSl ∧
      (∀ j < 32, Written G' b j) ∧
      ObjBlock stSl slBlk 64 ∧
      (stSl.cellsAt slBlk 0 32).all MByte.written = true ∧
      stSl.load slBlk 0 (.int 256) = some (.ptr b 0) ∧
      (stSl.cellsAt slBlk 32 32).all MByte.written = true ∧
      stSl.load slBlk 32 (.int 256) = some (.int 256 32) ∧
      ReturnsTo P (specHost regionLen creations) I encN #[.agg #[vDN]] #[] restEnc s1 w
        (.agg #[.ptr eBuf.addr, .int 32, .int 32]) sEnc wEnc ∧
      ExecBlocks S I f envB5 (some bid4) bid2 stSl o := by
  have hszSl : Fe.Sonatina.H.sizeOf S.module.structs Fe.Sonatina.H.sizeFuel (.struct slName) = some 64 := by
    simp [Fe.Sonatina.H.sizeOf, Fe.Sonatina.H.sizeFuel, hslLookup]
  have hhTypeSl : Fe.Sonatina.H.Ty.hType S.module.structs Fe.Sonatina.H.sizeFuel (.struct slName) = true := by
    simp [Fe.Sonatina.H.Ty.hType, Fe.Sonatina.H.sizeFuel, hslLookup, Fe.Sonatina.H.widths]
  cases hrun with
  | mk hf' he' hp' hr' =>
    rw [hfU] at hf'; cases hf'
    rw [hb0] at he'; cases he'
    rw [hfp] at hp'
    have henv0 := bindVals_empty_one hp'; subst henv0
    have hb0_in : f.block? b0.id = some b0 := by
      cases hblks : f.blocks with
      | nil => rw [hblks] at hb0; cases hb0
      | cons x xs =>
        simp only [hblks, List.head?_cons, Option.some.injEq] at hb0; subst hb0
        simp [HFunc.block?, hblks]
    obtain ⟨bo0, hbo0, hcont0⟩ := hblocks_step_body hb0_in hph0 hr'
    rw [hbd0] at hbo0
    obtain ⟨addrSl, freshSl, env1, haSl, hfrSl, hbv1, hrest0⟩ := hbody_objAlloc_step hbo0 hszSl
    have henv1 := bindVals_one_insert hbv1; subst henv1
    have hbo0Eq := hbody_nil_eq hrest0; subst hbo0Eq
    let slBlk := st.blocks.size
    let st1 := st.allocObj 64 addrSl freshSl
    have hblks1 : ExecBlocks S I f ((Std.TreeMap.insert ∅ v0 (.agg hsU)).insert vSlice (.ptr slBlk 0))
        (some b0.id) bid1 st1 o := by
      rcases hcont0 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
      · rw [ht0] at ht'; simp only [stepTerm, TRes.goto.injEq] at ht'; subst ht'; exact hnext
      · rw [ht0] at ht'; simp [stepTerm] at ht'
      · rw [ht0] at ht'; simp [stepTerm] at ht'
    obtain ⟨hrel1, hobj1, hobjDisj1, _, _⟩ := StRel.allocTempObj hrel haSl hfrSl
    have hst1_req : st1.heapReq = st.heapReq := rfl
    obtain ⟨bo1, hbo1, hcont1⟩ := hblocks_step_body hb1 hph1 hblks1
    rw [hbd1] at hbo1
    let envB0 : HEnv := (Std.TreeMap.insert ∅ v0 (.agg hsU)).insert vSlice (.ptr slBlk 0)
    have hl0_B0 : envB0[v0]? = some (.agg hsU) := by
      dsimp only [envB0]; rw [insert_ne hne_Sl_0, Std.TreeMap.getElem?_insert_self]
    have hexD : stepInst S.ctx I envB0 st1 (.extractConst (.var v0) dFieldU) = .ok [vDU] st1 := by
      simp [stepInst, evalOp, hl0_B0, hdU]
    obtain ⟨envB1a, hbvD, hbo1a⟩ := hbody_inst_ok hbo1 hexD
    have henvB1a := bindVals_one_insert hbvD; subst henvB1a
    have haggTup : ∃ (envB1b : HEnv), envB1b = (envB0.insert vD vDU).insert vTup (.agg [vDU]) ∧
        ExecBody S I envB1b [⟨[(vBuf, .struct snBuf)], .base (.call encU [.var vTup])⟩] st1 bo1 := by
      cases hbo1a with
      | step hstI hbvT hrestT =>
        simp only [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, Std.TreeMap.getElem?_insert_self,
          List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hstI
        split at hstI
        · cases hstI; exact ⟨_, bindVals_one_insert hbvT, hrestT⟩
        · split at hstI
          · cases hstI; exact ⟨_, bindVals_one_insert hbvT, hrestT⟩
          · cases hstI
      | exit hstI =>
        simp only [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, Std.TreeMap.getElem?_insert_self,
          List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hstI
        split at hstI; · cases hstI
        · split at hstI <;> cases hstI
      | ub hstI =>
        simp only [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, Std.TreeMap.getElem?_insert_self,
          List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hstI
        split at hstI; · cases hstI
        · split at hstI <;> cases hstI
      | _ => simp_all
    obtain ⟨envB1b, henvB1b, hbo1b⟩ := haggTup
    have hargsEnc : ([.var vTup] : List Fe.Sonatina.Operand).mapM (evalOp envB1b) = some [.agg [vDU]] := by
      simp [evalOp, henvB1b]
    rcases hbody_call_step hbo1b hargsEnc with
      ⟨valsEnc, stEnc, envB1c, hcallEnc, hbvBuf, hbo1c⟩ | ⟨outEnc, hcallEnc, _⟩
    swap
    · obtain ⟨_, _, _, _, _, _, hoRet, _⟩ := encodeAbiPayload1_sound (regionLen := regionLen) (creations := creations)
        (rest := []) hencOk hsc hrel1 (by rw [hst1_req]; exact hbud) hcallEnc
      cases hoRet
    obtain ⟨b, eBuf, G', sEnc, wEnc, st2, hoEnc, heBufG', hbeBuf, helenBuf, hGle, hspent', hGobjs, hGfroz,
      hkeepEnc, hrel2, hwr32, hobjKeep, hretEnc⟩ :=
      encodeAbiPayload1_sound (regionLen := regionLen) (creations := creations)
        (rest := restEnc) hencOk hsc hrel1 (by rw [hst1_req]; exact hbud) hcallEnc
    cases hoEnc
    have henvB1c := bindVals_one_insert hbvBuf; subst henvB1c
    have hbo1Eq := hbody_nil_eq hbo1c; subst hbo1Eq
    have hblks3 : ExecBlocks S I f (envB1b.insert vBuf (.agg [.ptr b 0, .int 256 32, .int 256 32]))
        (some bid1) bid3 stEnc o := by
      rcases hcont1 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
      · rw [ht1] at ht'; simp only [stepTerm, TRes.goto.injEq] at ht'; subst ht'; exact hnext
      · rw [ht1] at ht'; simp [stepTerm] at ht'
      · rw [ht1] at ht'; simp [stepTerm] at ht'
    obtain ⟨bo3, hbo3, hcont3⟩ := hblocks_step_body hb3 hph3 hblks3
    rw [hbd3] at hbo3
    let envB1 : HEnv := envB1b.insert vBuf (.agg [.ptr b 0, .int 256 32, .int 256 32])
    have hlBuf_B1 : envB1[vBuf]? = some (.agg [.ptr b 0, .int 256 32, .int 256 32]) :=
      Std.TreeMap.getElem?_insert_self
    have hexBP : stepInst S.ctx I envB1 stEnc (.extractConst (.var vBuf) 0) = .ok [.ptr b 0] stEnc := by
      simp [stepInst, evalOp, hlBuf_B1]
    obtain ⟨envB3a, hbvBP, hbo3a⟩ := hbody_inst_ok hbo3 hexBP
    have henvB3a := bindVals_one_insert hbvBP; subst henvB3a
    have hlBuf_B3a : (envB1.insert vBPtr (.ptr b 0))[vBuf]? = some (.agg [.ptr b 0, .int 256 32, .int 256 32]) := by
      rw [insert_ne hne_BP_Buf]; exact hlBuf_B1
    have hexBL : stepInst S.ctx I (envB1.insert vBPtr (.ptr b 0)) stEnc (.extractConst (.var vBuf) 1) =
        .ok [.int 256 32] stEnc := by
      simp [stepInst, evalOp, hlBuf_B3a]
    obtain ⟨envB3, hbvBL, hbo3b⟩ := hbody_inst_ok hbo3a hexBL
    have henvB3 := bindVals_one_insert hbvBL; subst henvB3
    have hbo3Eq := hbody_nil_eq hbo3b; subst hbo3Eq
    have hblks5 : ExecBlocks S I f ((envB1.insert vBPtr (.ptr b 0)).insert vBLen (.int 256 32))
        (some bid3) bid5 stEnc o := by
      rcases hcont3 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
      · rw [ht3] at ht'; simp only [stepTerm, TRes.goto.injEq] at ht'; subst ht'; exact hnext
      · rw [ht3] at ht'; simp [stepTerm] at ht'
      · rw [ht3] at ht'; simp [stepTerm] at ht'
    obtain ⟨bo5, hbo5, hcont5⟩ := hblocks_step_body hb5 hph5 hblks5
    rw [hbd5] at hbo5
    let envB3' : HEnv := (envB1.insert vBPtr (.ptr b 0)).insert vBLen (.int 256 32)
    have hlBP_B3 : envB3'[vBPtr]? = some (.ptr b 0) := by
      dsimp only [envB3']; rw [insert_ne hne_BL_BP, Std.TreeMap.getElem?_insert_self]
    have hlBL_B3 : envB3'[vBLen]? = some (.int 256 32) := Std.TreeMap.getElem?_insert_self
    have hlSl_B3 : envB3'[vSlice]? = some (.ptr slBlk 0) := by
      dsimp only [envB3', envB1]; rw [henvB1b]
      rw [insert_ne hne_BL_Sl, insert_ne hne_BP_Sl, insert_ne hne_Buf_Sl, insert_ne hne_Tup_Sl,
        insert_ne hne_D_Sl]
      exact Std.TreeMap.getElem?_insert_self
    have hl0_B3 : envB3'[v0]? = some (.agg hsU) := by
      dsimp only [envB3', envB1]; rw [henvB1b]
      rw [insert_ne hne_BL_0, insert_ne hne_BP_0, insert_ne hne_Buf_0, insert_ne hne_Tup_0,
        insert_ne hne_D_0]
      exact hl0_B0
    have hfitsSl : Fe.Sonatina.H.Val.fitsIn S.module.structs (.agg [.ptr b 0, .int 256 32]) (.struct slName) = true := by
      simp [Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.Ty.fieldTys, hslLookup]
    have haggSl : stepInst S.ctx I envB3' stEnc (.aggMake (.struct slName) [.op (.var vBPtr), .op (.var vBLen)]) =
        .ok [.agg [.ptr b 0, .int 256 32]] stEnc := by
      simp [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, hlBP_B3, hlBL_B3, Fe.Sonatina.H.HSection.ctx, hhTypeSl, hfitsSl]
    obtain ⟨envB5, hbvSV, hbo5a⟩ := hbody_inst_ok hbo5 haggSl
    have henvB5 := bindVals_one_insert hbvSV; subst henvB5
    have hobj2 : ObjBlock stEnc slBlk 64 := by
      obtain ⟨mb1, hmb1, hkind1, hsz1, hby1, ha1⟩ := hobj1
      have hlt1 : slBlk < st1.blocks.size := (Array.getElem?_eq_some_iff.mp hmb1).1
      have heq2 := hobjKeep slBlk hlt1 ⟨mb1, hmb1, hkind1⟩
      exact ⟨mb1, by rw [heq2]; exact hmb1, hkind1, hsz1, hby1, ha1⟩
    have hrange5 : stEnc.range (.ptr slBlk 0) 64 = some (.at slBlk 0) := by
      obtain ⟨mb2, hmb2, _, hsz2, _, _⟩ := hobj2
      simp [Fe.Sonatina.H.State.range, hmb2, hsz2]
    have hlSl_B5 : (envB3'.insert vSlVal (.agg [.ptr b 0, .int 256 32]))[vSlice]? = some (.ptr slBlk 0) := by
      rw [insert_ne hne_SV_Sl]; exact hlSl_B3
    have hl0_B5 : (envB3'.insert vSlVal (.agg [.ptr b 0, .int 256 32]))[v0]? = some (.agg hsU) := by
      rw [insert_ne hne_SV_0]; exact hl0_B3
    let vSlAgg : Fe.Sonatina.H.Val := .agg [.ptr b 0, .int 256 32]
    let stSl : Fe.Sonatina.H.State := stEnc.write (.at slBlk 0) vSlAgg.cells
    have hos5 : stepInst S.ctx I (envB3'.insert vSlVal vSlAgg) stEnc
        (.objStore (.struct slName) (.var vSlice) (.var vSlVal)) = .ok [] stSl := by
      simp only [stepInst, evalOp, hlSl_B5, Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, ↓reduceIte, Fe.Sonatina.H.HSection.ctx, hhTypeSl, hfitsSl,
        Bool.and_self, hszSl, hrange5, stSl, vSlAgg]
    obtain ⟨envB5', hbvOS, hbo5b⟩ := hbody_inst_ok hbo5a hos5
    cases hbvOS
    have hbo5Eq := hbody_nil_eq hbo5b; subst hbo5Eq
    have hblks4 : ExecBlocks S I f (envB3'.insert vSlVal vSlAgg) (some bid5) bid4 stSl o := by
      rcases hcont5 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
      · rw [ht5] at ht'; simp only [stepTerm, TRes.goto.injEq] at ht'; subst ht'; exact hnext
      · rw [ht5] at ht'; simp [stepTerm] at ht'
      · rw [ht5] at ht'; simp [stepTerm] at ht'
    have hblks2 : ExecBlocks S I f (envB3'.insert vSlVal vSlAgg) (some bid4) bid2 stSl o := by
      obtain ⟨bo4, hbo4, hcont4⟩ := hblocks_step_body hb4 hph4 hblks4
      rw [hbd4] at hbo4
      have hbo4Eq := hbody_nil_eq hbo4; subst hbo4Eq
      rcases hcont4 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
      · rw [ht4] at ht'; simp only [stepTerm, TRes.goto.injEq] at ht'; subst ht'; exact hnext
      · rw [ht4] at ht'; simp [stepTerm] at ht'
      · rw [ht4] at ht'; simp [stepTerm] at ht'
    have hvSlCellsLen : vSlAgg.cells.length = 64 := by
      have h1 : (Fe.Sonatina.H.Val.ptr b 0).cells.length = 32 := Fe.Sonatina.H.cells_length _ rfl
      have h2 : (Fe.Sonatina.H.Val.int 256 32).cells.length = 32 := Fe.Sonatina.H.cells_length _ rfl
      have h3 : vSlAgg.cells = (Fe.Sonatina.H.Val.ptr b 0).cells ++ (Fe.Sonatina.H.Val.int 256 32).cells := by
        simp [vSlAgg, Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll]
      rw [h3, List.length_append, h1, h2]
    have hvSlCellsWr : ∀ c ∈ vSlAgg.cells, c.written = true := by
      intro c hc
      simp only [vSlAgg, Fe.Sonatina.H.Val.cells, Fe.Sonatina.H.Val.cellsAll, List.append_nil, List.mem_append,
        List.mem_map] at hc
      rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
    have hrelSl : StRel G' sEnc wEnc stSl :=
      StRel.writeTempObjWritten hrel2 hobj2 (by rw [hGobjs]; exact hobjDisj1) hvSlCellsLen hvSlCellsWr
    obtain ⟨hobjSl, hwr0, hwr1, hld0, hld1⟩ :=
      tempSlice_store_loads (b := b) (o := 0) (len := 32) hobj2 (by decide) (by decide)
    exact ⟨slBlk, b, eBuf, G', sEnc, wEnc, stSl, envB3'.insert vSlVal vSlAgg,
      hl0_B5, hlSl_B5, heBufG', hbeBuf, helenBuf, hGle, hspent', hGobjs, hGfroz,
      hkeepEnc, hrelSl, hwr32, hobjSl, hwr0, hld0, hwr1, hld1, hretEnc, hblks2⟩

/-! ## Section 5: Indexed Topic Loops (U-Side and N-Side) -/

/-- U-side topic extraction loop: runs all `(extractConst; call asTopicU)` pairs matched by
    `matchEmitTopicsU` on `st`, preserving `st` and every env key outside the topic vars. -/
private theorem eventEmitTopicsU_exec {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {v0 : Nat} {evFields : Fields} {G : W} {s : InterpState}
    {xsN : List Value} {hsU : List Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {bo : BOut}
    (hfr : FieldsRel G s evFields xsN hsU) :
    ∀ {stmts : List HStmt} {uTopics : List (Nat × Nat × Nat × Option String)}
      {nTopics : List (Nat × ValueId × FuncId × ValueId × ValueId)}
      {lastStmt : HStmt} {env : HEnv},
      matchEmitTopicsU v0 stmts = some (uTopics, lastStmt) →
      uTopics.length = nTopics.length →
      (uTopics.zip nTopics).all (fun ((fU, _, _, atU?), (fN, _, atN, _, _)) =>
        fU == fN && match atU? with | some atU => asTopicStruct1Ok P S.module atU atN | none => false) = true →
      (uTopics.all fun (fU, _, _, _) => fieldsAt evFields fU == some (.agg (.cons (.word 256 false) .nil))) = true →
      (v0 :: uTopics.flatMap (fun (_, vF, vT, _) => [vF, vT])).Nodup →
      env[v0]? = some (.agg hsU) →
      ExecBody S I env stmts st bo →
      ∃ (env' : HEnv) (words : List Nat),
        words.length = uTopics.length ∧
        (∀ w ∈ words, w < 2 ^ 256) ∧
        (∀ k, k ∉ uTopics.flatMap (fun (_, vF, vT, _) => [vF, vT]) → env'[k]? = env[k]?) ∧
        (∀ i (hi : i < uTopics.length), ∃ w, words[i]? = some w ∧
          xsN[uTopics[i].1]? = some (.agg #[.int w]) ∧
          env'[uTopics[i].2.2.1]? = some (.int 256 w)) ∧
        ExecBody S I env' [lastStmt] st bo := by
  intro stmts uTopics
  induction uTopics generalizing stmts with
  | nil =>
    intro nTopics lastStmt env hm _ _ _ _ _ hbo
    unfold matchEmitTopicsU at hm
    split at hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨_, rfl⟩ := hm
      exact ⟨env, [], rfl, (fun _ h => nomatch h), (fun _ _ => rfl), (fun _ hi => by cases hi), hbo⟩
    · split at hm; swap; · cases hm
      simp only [Option.map_eq_some_iff] at hm
      rcases hm with ⟨⟨_, _⟩, _, h⟩; cases h
    · split at hm; swap; · cases hm
      simp only [Option.map_eq_some_iff] at hm
      rcases hm with ⟨⟨_, _⟩, _, h⟩; cases h
    · cases hm
  | cons u0 uRest ih =>
    intro nTopics lastStmt env hm hlen hmatch hfields hnd hv0 hbo
    cases nTopics with
    | nil => simp at hlen
    | cons n0 nRest =>
      obtain ⟨fU, vF, vT, atU?⟩ := u0
      obtain ⟨fN, nvT, atN, nvF, nvMv⟩ := n0
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hmatch hfields
      obtain ⟨⟨hfEq, hatOk⟩, hmatchRest⟩ := hmatch
      obtain ⟨hfield0, hfieldsRest⟩ := hfields
      cases atU? with
      | none => cases hatOk
      | some atU =>
        have hstmts : ∃ tyF rest,
            stmts = ⟨[(vF, tyF)], .extractConst (.var v0) fU⟩ ::
              ⟨[(vT, .int 256)], .base (.call atU [.var vF])⟩ :: rest ∧
            matchEmitTopicsU v0 rest = some (uRest, lastStmt) := by
          unfold matchEmitTopicsU at hm
          split at hm
          · simp at hm
          · rename_i vF' tyF' a0' fidx' vT' atU' vF'' rest'
            split at hm; swap; · cases hm
            rename_i hcond
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            obtain ⟨ha0Eq, hvFEq⟩ := hcond
            cases hrec : matchEmitTopicsU v0 rest' with
            | none => rw [hrec] at hm; cases hm
            | some p =>
              rw [hrec] at hm
              simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hm
              obtain ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := hm
              exact ⟨tyF', rest', by rw [ha0Eq, hvFEq], hrec⟩
          · split at hm; swap; · cases hm
            simp only [Option.map_eq_some_iff] at hm
            rcases hm with ⟨⟨_, _⟩, _, h⟩; cases h
          · cases hm
        obtain ⟨tyF, rest, rfl, hmRest⟩ := hstmts
        obtain ⟨x0, h0, hx0, hh0, hvr0⟩ := fieldsRel_at hfr hfield0
        obtain ⟨w0, hw0lt, rfl, rfl⟩ := valRel_topicStruct1 hvr0
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
          not_or] at hnd
        obtain ⟨⟨hne0F, hne0T, hne0Rest⟩, ⟨hneFT, hneFRest⟩, ⟨hneTRest, hndRest⟩⟩ := hnd
        have hndSub : (v0 :: uRest.flatMap (fun (_, vF, vT, _) => [vF, vT])).Nodup := by
          simp only [List.nodup_cons]; exact ⟨hne0Rest, hndRest⟩
        have hexF : stepInst S.ctx I env st (.extractConst (.var v0) fU) = .ok [.agg [.int 256 w0]] st := by
          simp [stepInst, evalOp, hv0, hh0]
        obtain ⟨env1, hbvF, hbo1⟩ := hbody_inst_ok hbo hexF
        have henv1 := bindVals_one_insert hbvF; subst henv1
        have hargsAt : ([.var vF] : List Fe.Sonatina.Operand).mapM (evalOp (env.insert vF (.agg [.int 256 w0]))) =
            some [.agg [.int 256 w0]] := by simp [evalOp]
        let sDummy : InterpState := { cells := #[some (.agg #[.int w0])], tys := #[0] }
        rcases hbody_call_step hbo1 hargsAt with
          ⟨valsAt, stAt, env2, hcallAt, hbvT, hbo2⟩ | ⟨outAt, hcallAt, _⟩
        swap
        · obtain ⟨hoRet, _⟩ := asTopicStruct1_sound (regionLen := regionLen) (creations := creations)
            (s := sDummy) (w := st.world) (c := 0) hatOk rfl hcallAt
          cases hoRet
        obtain ⟨hoRet, _⟩ := asTopicStruct1_sound (regionLen := regionLen) (creations := creations)
          (s := sDummy) (w := st.world) (c := 0) hatOk rfl hcallAt
        cases hoRet
        have henv2 := bindVals_one_insert hbvT; subst henv2
        have hv0_2 : ((env.insert vF (.agg [.int 256 w0])).insert vT (.int 256 w0))[v0]? = some (.agg hsU) := by
          rw [insert_ne (Ne.symm hne0T), insert_ne (Ne.symm hne0F)]; exact hv0
        obtain ⟨env', wordsRest, hwLen, hwLt, hkeepRest, hwAt, hboFin⟩ :=
          ih hmRest (by simp at hlen; omega) hmatchRest hfieldsRest hndSub hv0_2 hbo2
        refine ⟨env', w0 :: wordsRest, by simp [hwLen],
          fun w hw => by rcases List.mem_cons.mp hw with rfl | hmem; exact hw0lt; exact hwLt w hmem,
          fun k hk => ?_, fun i hi => ?_, hboFin⟩
        · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, not_or] at hk
          obtain ⟨hkF, hkT, hkRest⟩ := hk
          rw [hkeepRest k hkRest, insert_ne (Ne.symm hkT), insert_ne (Ne.symm hkF)]
        · cases i with
          | zero =>
            refine ⟨w0, rfl, hx0, ?_⟩
            change env'[vT]? = some (.int 256 w0)
            rw [hkeepRest vT hneTRest]
            exact Std.TreeMap.getElem?_insert_self
          | succ j => exact hwAt j (by simpa using hi)

/-- N-only execution of `<Address as TopicValue>::as_topic` from `asTopicStruct1Ok`. -/
private theorem asTopicStruct1_n_exec {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {atU : String} {atN : FuncId} {s : InterpState} {w : World} {c word : Nat}
    (hatOk : asTopicStruct1Ok P S.module atU atN = true)
    (hc : s.cells[c]? = some (some (.agg #[.int word]))) :
    ∀ rest, ReturnsTo P (specHost regionLen creations) I atN #[.ref (.cell c [])] #[] rest s w (.int word) s w := by
  unfold asTopicStruct1Ok at hatOk
  split at hatOk; swap; · cases hatOk
  rename_i v0 sn0 b1 body _ hbN
  simp only [Bool.and_eq_true, beq_iff_eq] at hatOk
  obtain ⟨⟨⟨hsb, _⟩, hcap0⟩, hrest⟩ := hatOk
  cases hvi0 : body.values[0]? with
  | none => simp [hvi0] at hcap0
  | some vi0 =>
    rw [hvi0] at hcap0; dsimp only at hcap0
    have hcapE : ∃ ci sty si fts, P.types[vi0.ty]? = some ci ∧ ci.kind = .capability .view sty ∧
        P.types[sty]? = some si ∧ fieldTys si = some fts ∧ fts.size = 1 := by
      unfold isCapViewStruct at hcap0
      cases hci : P.types[vi0.ty]? with
      | none => simp [hci] at hcap0
      | some ci =>
        rw [hci] at hcap0; dsimp only at hcap0
        cases hck : ci.kind with
        | capability ck sty =>
          rw [hck] at hcap0
          cases ck with
          | view =>
            dsimp only at hcap0
            cases hsi : P.types[sty]? with
            | none => simp [hsi] at hcap0
            | some si =>
              rw [hsi] at hcap0; dsimp only at hcap0
              cases hsk : si.kind with
              | «struct» fs =>
                rw [hsk] at hcap0; simp only [beq_iff_eq] at hcap0
                exact ⟨ci, sty, si, fs.map (·.ty), by simp, hck, hsi, by simp [fieldTys, hsk], by simp [hcap0]⟩
              | tuple fs =>
                rw [hsk] at hcap0; simp only [beq_iff_eq] at hcap0
                exact ⟨ci, sty, si, fs, by simp, hck, hsi, by simp [fieldTys, hsk], hcap0⟩
              | _ => rw [hsk] at hcap0; simp at hcap0
          | _ => simp at hcap0
        | _ => rw [hck] at hcap0; simp at hcap0
    obtain ⟨ci0, sty0, si0, fts0, hci0, hck0, hsi0, hfts0, hftsz0⟩ := hcapE
    have hft0 : ∃ ft0, fts0[0]? = some ft0 := ⟨fts0[0]'(by omega), by rw [Array.getElem?_eq_getElem (by omega)]⟩
    obtain ⟨ft0, hft0⟩ := hft0
    split at hrest; swap; · cases hrest
    rename_i vP a0 vP' blk _ _ h0
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hrest
    obtain ⟨⟨⟨_, _⟩, _⟩, hnb⟩ := hrest
    split at hnb; swap; · cases hnb
    rename_i sid0 v1 pl m0 nr hss htm
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hnb
    obtain ⟨⟨⟨hv1lt, hplB⟩, hplP⟩, hnr⟩ := hnb
    intro rest
    have hfl : NoFlags body := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true] at hsb
      exact simpleNoFlags_noFlags hsb.1.1.2
    have hentb : body.entry = 0 := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq] at hsb
      exact hsb.1.1.1.1.1.1
    have hv0lt : 0 < body.values.size := by
      unfold simpleBody at hsb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hsb; omega
    have hent0 := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
      (s := s) (w := w) (v0 := .ref (.cell c [])) hbN hsb
      (fun i _ hi => by simp at hi; subst hi; exact ⟨.cell c [], rfl⟩)
    let fr0 := (frame0 atN body #[] s.cells.size).setVal 0 (.ref (.cell c []))
    have hstmts : blk.statements = #[⟨sid0, .define v1 (.load pl m0)⟩] := by
      have := congrArg Array.mk hss; simpa using this
    have hplEq : pl = ⟨.capabilityTarget 0, #[.field 0], pl.ty⟩ := by
      cases pl with | mk pb pp pt =>
      dsimp only at hplB hplP ⊢
      have hb : pb = .capabilityTarget 0 := by
        cases pb with
        | capabilityTarget v =>
          have h0 : (v == 0) = true := hplB
          rw [beq_iff_eq.mp h0]
        | _ => cases hplB
      have hp : pp = #[.field 0] := by
        cases pp with | mk l =>
        cases l with
        | nil => cases hplP
        | cons s0 ss =>
          cases ss with
          | cons _ _ => cases hplP
          | nil =>
            cases s0 with
            | field idx =>
              have h1 : instBEqStep.beq (.field idx) (.field 0) = true := by
                simpa [BEq.beq, Array.isEqv, Array.isEqvAux] using hplP
              have h0 : (idx == 0) = true := h1
              rw [beq_iff_eq.mp h0]
            | _ => cases hplP
      subst hb; subst hp; rfl
    have hat0 : AtStmt fr0 blk ⟨sid0, .define v1 (.load ⟨.capabilityTarget 0, #[.field 0], pl.ty⟩ m0)⟩ :=
      ⟨hfl, by simp [fr0, frame0, hentb, h0],
       by simp only [fr0, frame0, hstmts]; show some (Statement.mk sid0 (.define v1 (.load pl m0))) = _; rw [hplEq], rfl⟩
    have hst0 := steps_load_capField_gen (P := P) (host := specHost regionLen creations) (I := I)
      (c := c) (fields := #[.int word]) (fv := .int word) (rest := rest) (s := s) (w := w) hat0
      (by simp only [fr0, frame0]; rw [setVal_env_self (by simp [hv0lt])])
      (by simp [fr0, frame0, hvi0]) hci0 hck0 hc hsi0 hfts0 hft0 rfl (by simp [fr0, frame0, hv1lt])
    let fr1 := (fr0.setVal v1 (.int word)).succ
    refine ⟨fr0, s, w, fr1, hent0, hst0, ?_⟩
    refine ⟨rfl, rfl, rfl, fun _ => by rw [applyFlags_eq hfl _]; rfl, blk, some nr,
      by simp [fr1, fr0, frame0, hentb, h0], by simp [fr1, fr0, frame0, hstmts], htm,
      by simp only [RetVal, hnr]; dsimp only [fr1]; rw [succ_env, setVal_env_self (by simp [fr0, frame0, hv1lt])]⟩

/-- N-side topic extraction loop: runs all 4-statement indexed-topic extraction groups matched by
    `matchEmitTopicsN` starting at root `nextRoot` and statement index `stmtIdx`. -/
private theorem eventEmitTopicsN_exec {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {body : Body} {blk : Block} {xsN : Array Value}
    {cBase : Nat} {rs : Array (Option Ref)} {ses : Array (ValueId × Frame × Array LaneCopy)}
    {rest : List Frame} {w : World}
    (hfl : NoFlags body) (h0 : body.blocks[0]? = some blk)
    (hrsz : rs.size = body.roots.size)
    (hrsGet : ∀ r < body.roots.size, rs[r]? = some (some (.cell (cBase + r) [])))
    (hloc : (body.roots.all fun rt => match rt.kind with | .localSlot _ => true | _ => false) = true) :
    ∀ {nTopics : List (Nat × ValueId × FuncId × ValueId × ValueId)}
      {uTopics : List (Nat × Nat × Nat × Option String)}
      {words : List Nat} {nextRoot stmtIdx : Nat}
      {stmts afterTopics : List Statement}
      {fr : Frame} {sCur : InterpState},
      matchEmitTopicsN nextRoot stmts = some (nTopics, afterTopics) →
      (∀ s0 sr, afterTopics = s0 :: sr → s0.kind ≠ .end 0) →
      (∀ j < stmts.length, blk.statements[stmtIdx + j]? = stmts[j]?) →
      uTopics.length = nTopics.length →
      words.length = nTopics.length →
      nextRoot + nTopics.length ≤ body.roots.size →
      cBase + nextRoot + nTopics.length ≤ sCur.cells.size →
      (uTopics.zip nTopics).all (fun ((fU, _, _, atU?), (fN, vT, atN, vF, vMv)) =>
        fU == fN && vT < body.values.size && vF < body.values.size && vMv < body.values.size &&
        vT >= 2 && vF >= 2 && vMv >= 2 &&
        match atU? with | some atU => asTopicStruct1Ok P S.module atU atN | none => false) = true →
      (nTopics.flatMap (fun (_, vT, _, vF, vMv) => [vF, vMv, vT])).Nodup →
      (∀ i (hi : i < nTopics.length), ∃ wv, words[i]? = some wv ∧
        xsN[nTopics[i].1]? = some (.agg #[.int wv])) →
      fr.body = body → fr.block = 0 → fr.stmt = stmtIdx → fr.work = [] → fr.pending = none →
      fr.env.size = body.values.size → fr.roots = rs → fr.borrows = #[] → fr.sessions = ses →
      fr.env[0]? = some (some (.agg xsN)) →
      ∃ (fr' : Frame) (sFin : InterpState),
        Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ sCur w ⟨fr' :: rest⟩ sFin w ∧
        fr'.body = body ∧ fr'.block = 0 ∧ fr'.stmt = stmtIdx + 4 * nTopics.length ∧
        fr'.work = [] ∧ fr'.pending = none ∧ fr'.env.size = body.values.size ∧
        fr'.roots = rs ∧ fr'.borrows = #[] ∧ fr'.sessions = ses ∧
        sFin.cells.size = sCur.cells.size ∧
        (∀ id, (id < cBase + nextRoot ∨ cBase + nextRoot + nTopics.length ≤ id) →
          sFin.cells[id]? = sCur.cells[id]?) ∧
        (∀ k, k ∉ nTopics.flatMap (fun (_, vT, _, vF, vMv) => [vF, vMv, vT]) →
          fr'.env[k]? = fr.env[k]?) ∧
        (∀ i (hi : i < nTopics.length), ∃ wv, words[i]? = some wv ∧
          fr'.env[nTopics[i].2.1]? = some (some (.int wv))) ∧
        stmts.length = 4 * nTopics.length + afterTopics.length ∧
        (∀ j < afterTopics.length, blk.statements[stmtIdx + 4 * nTopics.length + j]? = afterTopics[j]?) := by
  intro nTopics
  induction nTopics with
  | nil =>
    intro uTopics words nextRoot stmtIdx stmts afterTopics fr sCur hm hhead hstAt _ _ _ _ _ _ _
      hfb hblk hst hwk hpd hfsz hfrt hbr hse _
    have hrem : stmts = afterTopics := by
      unfold matchEmitTopicsN at hm
      cases stmts with
      | nil => simp at hm; exact hm.symm
      | cons s0 sr =>
        split at hm
        · split at hm
          · split at hm
            · simp only [Option.map_eq_some_iff] at hm
              rcases hm with ⟨⟨_, _⟩, _, h⟩; cases h
            · simp only [Option.some.injEq, Prod.mk.injEq] at hm
              exact absurd rfl (hhead _ _ hm.2.symm)
          · simp only [Option.some.injEq, Prod.mk.injEq] at hm
            exact absurd rfl (hhead _ _ hm.2.symm)
        · simp only [Option.some.injEq, Prod.mk.injEq] at hm; exact hm.2
    subst hrem
    exact ⟨fr, sCur, .refl _ _ _, hfb, hblk, by simpa using hst, hwk, hpd, hfsz, hfrt, hbr, hse,
      rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ hi => by simp at hi,
      by simp, fun j hj => by simpa using hstAt j hj⟩
  | cons n0 nRest ih =>
    intro uTopics words nextRoot stmtIdx stmts afterTopics fr sCur hm hhead hstAt hulen hwlen
      hrtLe hsLe hmatch hnd hwords hfb hblk hst hwk hpd hfsz hfrt hbr hse hfr0
    cases uTopics with
    | nil => simp at hulen
    | cons u0 uRest =>
      cases words with
      | nil => simp at hwlen
      | cons w0 wordsRest =>
        obtain ⟨fN, vT, atN, vF, vMv⟩ := n0
        obtain ⟨fU, _, _, atU?⟩ := u0
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfEq, hvTlt⟩, hvFlt⟩, hvMvlt⟩, hvTge⟩, hvFge⟩, hvMvge⟩, hatOk⟩, hmatchRest⟩ := hmatch
        cases atU? with
        | none => cases hatOk
        | some atU =>
          have h4 : ∃ sidF pv sidS plS sv sidV plV sidT spT argsT effsT restS,
              stmts = ⟨sidF, .define vF (.projectValue pv #[.field fN])⟩ ::
                ⟨sidS, .store plS sv⟩ ::
                ⟨sidV, .define vMv (.makeView plV .read)⟩ ::
                ⟨sidT, .define vT (.call spT atN argsT effsT)⟩ :: restS ∧
              pv.value = 0 ∧ plS.base = .root nextRoot ∧ plS.path = #[] ∧ sv.value = vF ∧
              plV.base = .root nextRoot ∧ plV.path = #[] ∧ callArgsIs argsT effsT [vMv] = true ∧
              matchEmitTopicsN (nextRoot + 1) restS = some (nRest, afterTopics) := by
            unfold matchEmitTopicsN at hm
            split at hm
            · rename_i sidF vF' pv pvPath sidS plS sv sidV vMv' plV sidT vT' spT atN' argsT effsT restS
              split at hm; swap; · simp at hm
              rename_i fidx hpvP
              split at hm; swap; · simp at hm
              rename_i hcond
              cases hrec : matchEmitTopicsN (nextRoot + 1) restS with
              | none => simp [hrec] at hm
              | some p =>
                rw [hrec] at hm
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hm
                obtain ⟨⟨⟨hfidx, hvTEq, hatEq, hvFEq, hvMvEq⟩, rfl⟩, rfl⟩ := hm
                subst hvTEq; subst hatEq; subst hvFEq; subst hvMvEq
                simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hcond
                obtain ⟨⟨⟨⟨⟨⟨hpv0, hplSb⟩, hplSp⟩, hsv⟩, hplVb⟩, hplVp⟩, hca⟩ := hcond
                have hplSbEq : plS.base = .root nextRoot := by
                  cases hpb : plS.base with
                  | root r => rw [hpb] at hplSb; change (r == nextRoot) = true at hplSb; rw [beq_iff_eq] at hplSb; rw [hplSb]
                  | _ => rw [hpb] at hplSb; cases hplSb
                have hplVbEq : plV.base = .root nextRoot := by
                  cases hpb : plV.base with
                  | root r => rw [hpb] at hplVb; change (r == nextRoot) = true at hplVb; rw [beq_iff_eq] at hplVb; rw [hplVb]
                  | _ => rw [hpb] at hplVb; cases hplVb
                have hpvArr : pvPath = #[.field fN] := by rw [← Array.toList_inj]; simpa [hfidx] using hpvP
                subst hpvArr
                exact ⟨sidF, pv, sidS, plS, sv, sidV, plV, sidT, spT, argsT, effsT, restS,
                  rfl, hpv0, hplSbEq, hplSp, hsv, hplVbEq, hplVp, hca, hrec⟩
            · simp at hm
          obtain ⟨sidF, pv, sidS, plS, sv, sidV, plV, sidT, spT, argsT, effsT, restS,
            rfl, hpv0, hplSb, hplSp, hsv, hplVb, hplVp, hca, hmRest⟩ := h4
          obtain ⟨aMv, rfl, rfl, haMv⟩ := callArgsIs_1 hca
          obtain ⟨wv0, hwv0Eq, hxs0⟩ := hwords 0 (by simp)
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hwv0Eq; subst hwv0Eq
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
            not_or] at hnd
          obtain ⟨⟨hneFMv, hneFT, hneFRest⟩, ⟨hneMvT, hneMvRest⟩, ⟨hneTRest, hndRest⟩⟩ := hnd
          have hrtLt : nextRoot < body.roots.size := by simp at hrtLe; omega
          have hrtSome : ∃ rt, body.roots[nextRoot]? = some rt :=
            ⟨body.roots[nextRoot]'hrtLt, Array.getElem?_eq_getElem hrtLt⟩
          obtain ⟨rtK, hrtK⟩ := hrtSome
          have hrsK : rs[nextRoot]? = some (some (.cell (cBase + nextRoot) [])) := hrsGet nextRoot hrtLt
          have hplSEq : plS = ⟨.root nextRoot, #[], plS.ty⟩ := by
            cases plS; dsimp only at hplSb hplSp; subst hplSb; subst hplSp; rfl
          have hplVEq : plV = ⟨.root nextRoot, #[], plV.ty⟩ := by
            cases plV; dsimp only at hplVb hplVp; subst hplVb; subst hplVp; rfl
          have hat1 : AtStmt fr blk ⟨sidF, .define vF (.projectValue pv #[.field fN])⟩ :=
            ⟨by rw [hfb]; exact hfl, by rw [hfb, hblk]; exact h0,
             by rw [hst]; simpa using hstAt 0 (by simp), hwk⟩
          have hst1 := step_define_projField (P := P) (host := specHost regionLen creations) (I := I)
            (rest := rest) (s := sCur) (w := w) hat1 (by rw [hpv0]; exact hfr0) hxs0 (by rw [hfsz]; exact hvFlt)
          obtain ⟨fr1, hfr1⟩ : ∃ x, x = (fr.setVal vF (.agg #[.int w0])).succ := ⟨_, rfl⟩
          obtain ⟨hfr1_b, hfr1_blk, hfr1_st, hfr1_w, hfr1_p, hfr1_sz, hfr1_r, hfr1_br, hfr1_se⟩ :=
            ev_stepVal_meta hfr1 hfb hblk hst hpd hfsz hfrt hrsz hbr hse hloc
          rw [← hfr1] at hst1
          have hat2 : AtStmt fr1 blk ⟨sidS, .store ⟨.root nextRoot, #[], plS.ty⟩ sv⟩ :=
            ⟨by rw [hfr1_b]; exact hfl, by rw [hfr1_b, hfr1_blk]; exact h0,
             by rw [hfr1_st]; have h := hstAt 1 (by simp); simpa [← hplSEq] using h, hfr1_w⟩
          have hfr1_vF : fr1.env[sv.value]? = some (some (.agg #[.int w0])) := by
            rw [hsv, hfr1, succ_env, setVal_env_self (by rw [hfsz]; exact hvFlt)]
          have hst2 := steps_store_rootK (P := P) (host := specHost regionLen creations) (I := I)
            (rinfo := rtK) (c := cBase + nextRoot) (rest := rest) (s := sCur) (w := w) hat2
            (by rw [hfr1_b]; exact hrtK) (by rw [hfr1_r]; exact hrsK) hfr1_vF
          let s1 : InterpState := { sCur with cells := sCur.cells.setIfInBounds (cBase + nextRoot) (some (.agg #[.int w0])) }
          obtain ⟨fr2, hfr2⟩ : ∃ x, x = fr1.succ := ⟨_, rfl⟩
          obtain ⟨hfr2_b, hfr2_blk, hfr2_st, hfr2_w, hfr2_p, hfr2_sz, hfr2_r, hfr2_br, hfr2_se⟩ :=
            ev_stepSucc_meta hfr2 hfr1_b hfr1_blk hfr1_st hfr1_p hfr1_sz hfr1_r hfr1_br hfr1_se
          rw [← hfr2] at hst2
          have hat3 : AtStmt fr2 blk ⟨sidV, .define vMv (.makeView ⟨.root nextRoot, #[], plV.ty⟩ .read)⟩ :=
            ⟨by rw [hfr2_b]; exact hfl, by rw [hfr2_b, hfr2_blk]; exact h0,
             by rw [hfr2_st]; have h := hstAt 2 (by simp); simpa [← hplVEq] using h, hfr2_w⟩
          have hst3 := steps_makeView_rootK (P := P) (host := specHost regionLen creations) (I := I)
            (rt := rtK) (c := cBase + nextRoot) (rest := rest) (s := s1) (w := w) hat3
            (by rw [hfr2_b]; exact hrtK) (by rw [hfr2_r]; exact hrsK) (by rw [hfr2_sz]; exact hvMvlt)
          obtain ⟨fr3, hfr3⟩ : ∃ x, x = (fr2.setVal vMv (.ref (.cell (cBase + nextRoot) []))).succ := ⟨_, rfl⟩
          obtain ⟨hfr3_b, hfr3_blk, hfr3_st, hfr3_w, hfr3_p, hfr3_sz, hfr3_r, hfr3_br, hfr3_se⟩ :=
            ev_stepVal_meta hfr3 hfr2_b hfr2_blk hfr2_st hfr2_p hfr2_sz hfr2_r hrsz hfr2_br hfr2_se hloc
          rw [← hfr3] at hst3
          have hat4 : AtStmt fr3 blk ⟨sidT, .define vT (.call spT atN #[aMv] #[])⟩ :=
            ⟨by rw [hfr3_b]; exact hfl, by rw [hfr3_b, hfr3_blk]; exact h0,
             by rw [hfr3_st]; simpa using hstAt 3 (by simp), hfr3_w⟩
          have hargs4 : (#[aMv] : Array Fe.IR.Operand).mapM (fun o => fr3.value o.value) =
              (pure #[.ref (.cell (cBase + nextRoot) [])] : InterpM Fe.EVM.Env World (Array Value)) := by
            have hv : fr3.env[vMv]? = some (some (.ref (.cell (cBase + nextRoot) []))) := by
              rw [hfr3, succ_env, setVal_env_self (by rw [hfr2_sz]; exact hvMvlt)]
            simp [Frame.value, haMv, hv]
          have hatBodySome : (nBodyOf P atN).isSome = true := by
            unfold asTopicStruct1Ok at hatOk
            cases hbn : bodyOf P atN with
            | none => simp [hbn] at hatOk
            | some _ => change nBodyOf P _ = some _ at hbn; simp [hbn]
          have hs1_cK : s1.cells[cBase + nextRoot]? = some (some (.agg #[.int w0])) := by
            have hlt : cBase + nextRoot < sCur.cells.size := by simp at hsLe; omega
            simp [s1, hlt]
          have hretAtN := asTopicStruct1_n_exec (S := S) (regionLen := regionLen) (creations := creations) (I := I)
            (w := w) hatOk hs1_cK ({ fr3 with work := [], pending := some ⟨.define vT, #[]⟩ } :: rest)
          have hst4 := steps_call_body_define hat4 hargs4 hatBodySome (by rw [hfr3_sz]; exact hvTlt) hfr3_p hretAtN
          obtain ⟨fr4, hfr4⟩ : ∃ x, x = (fr3.setVal vT (.int w0)).succ := ⟨_, rfl⟩
          obtain ⟨hfr4_b, hfr4_blk, hfr4_st, hfr4_w, hfr4_p, hfr4_sz, hfr4_r, hfr4_br, hfr4_se⟩ :=
            ev_stepVal_meta hfr4 hfr3_b hfr3_blk hfr3_st hfr3_p hfr3_sz hfr3_r hrsz hfr3_br hfr3_se hloc
          rw [← hfr4] at hst4
          have hfr4_0 : fr4.env[0]? = some (some (.agg xsN)) := by
            rw [hfr4, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvTge)),
                hfr3, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvMvge)),
                hfr2, succ_env, hfr1, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvFge))]
            exact hfr0
          have hs1_sz : s1.cells.size = sCur.cells.size := by simp [s1]
          have hstAtRest : ∀ j < restS.length, blk.statements[(stmtIdx + 4) + j]? = restS[j]? := by
            intro j hj
            have h := hstAt (4 + j) (by simp; omega)
            have h4 : (⟨sidF, .define vF (.projectValue pv #[.field fN])⟩ ::
                ⟨sidS, .store plS sv⟩ ::
                ⟨sidV, .define vMv (.makeView plV .read)⟩ ::
                ⟨sidT, .define vT (.call spT atN #[aMv] #[])⟩ :: restS)[4 + j]? = restS[j]? := by
              rw [Nat.add_comm]; rfl
            rw [h4] at h
            simpa [Nat.add_assoc] using h
          obtain ⟨fr', sFin, hstepsRest, hfr'_b, hfr'_blk, hfr'_st, hfr'_w, hfr'_p, hfr'_sz, hfr'_r,
            hfr'_br, hfr'_se, hsFinSz, hsFinKeep, hfr'Keep, hfr'Topics, hrestLen, hafterAt⟩ :=
            ih hmRest hhead hstAtRest (by simpa using hulen) (by simpa using hwlen)
              (by simp at hrtLe ⊢; omega) (by rw [hs1_sz]; simp at hsLe ⊢; omega)
              hmatchRest hndRest
              (fun i hi => by
                have h := hwords (i + 1) (by simp; omega)
                simpa only [List.getElem?_cons_succ, List.getElem_cons_succ] using h)
              hfr4_b hfr4_blk (by omega) hfr4_w hfr4_p hfr4_sz hfr4_r hfr4_br hfr4_se hfr4_0
          refine ⟨fr', sFin,
            Steps.trans (.single hst1) (Steps.trans (hst2 (by simp at hsLe; omega)) (Steps.trans hst3 (Steps.trans hst4 hstepsRest))),
            hfr'_b, hfr'_blk, by simp at hfr'_st ⊢; omega, hfr'_w, hfr'_p, hfr'_sz, hfr'_r, hfr'_br, hfr'_se,
            by rw [hsFinSz, hs1_sz], ?_, ?_, ?_, by simp; omega, ?_⟩
          · intro id hid
            have hid1 : id < cBase + (nextRoot + 1) ∨ cBase + (nextRoot + 1) + nRest.length ≤ id := by
              simp at hid; omega
            have hne : cBase + nextRoot ≠ id := by simp at hid; omega
            rw [hsFinKeep id hid1]
            simp [s1, hne]
          · intro k hk
            simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons, not_or] at hk
            obtain ⟨hkF, hkMv, hkT, hkRest⟩ := hk
            rw [hfr'Keep k hkRest, hfr4, succ_env, setVal_env_ne hkT,
                hfr3, succ_env, setVal_env_ne hkMv,
                hfr2, succ_env, hfr1, succ_env, setVal_env_ne hkF]
          · intro i hi
            cases i with
            | zero =>
              refine ⟨w0, rfl, ?_⟩
              dsimp only [List.getElem_cons_zero]
              rw [hfr'Keep vT hneTRest, hfr4, succ_env, setVal_env_self (by rw [hfr3_sz]; exact hvTlt)]
            | succ j => exact hfr'Topics j (by simpa using hi)
          · intro j hj
            rw [show stmtIdx + 4 * ((fN, vT, atN, vF, vMv) :: nRest).length + j =
              (stmtIdx + 4) + 4 * nRest.length + j by simp; omega]
            exact hafterAt j hj

/-! ## Section 6: N-Side Prefix (`fr0` + 6 prefix stmts + optional `sigTopic`) -/

private theorem eventEmitN_prefix {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {encN spanN : FuncId} {body : Body} {blk : Block}
    {dFieldU : Nat} {xsN : Array Value} {vDN : Value} {addr : Nat}
    {nvD nvTup nvBuf nvMv0 nvSpan : ValueId}
    {sid0 sid1 sid2 sid3 sid4 sid5 : Nat}
    {npvD svBuf : Fe.IR.Operand} {tyTup : TypeId} {tupFields argsEnc argsSpan : Array Fe.IR.Operand}
    {effsEnc effsSpan : Array Fe.IR.EffectArg}
    {spEnc spSpan : String} {plR0 plR0' : Fe.IR.Place}
    {afterSpan : List Statement}
    {sigTopic? : Option Nat} {sigValN? : Option ValueId} {afterSig : List Statement}
    {G G' : W} {s s1 sEnc : InterpState} {w wEnc : World} {evmRef : Ref} {fr0 : Frame} {rest : List Frame}
    (hfl : NoFlags body) (h0 : body.blocks[0]? = some blk)
    (hloc : (body.roots.all fun rt => match rt.kind with | .localSlot _ => true | _ => false) = true)
    (hrtPos : 1 ≤ body.roots.size)
    (hstmtsPre : blk.statements.toList =
      ⟨sid0, .define nvD (.projectValue npvD #[.field dFieldU])⟩ ::
      ⟨sid1, .define nvTup (.aggregateMake tyTup tupFields)⟩ ::
      ⟨sid2, .define nvBuf (.call spEnc encN argsEnc effsEnc)⟩ ::
      ⟨sid3, .store plR0 svBuf⟩ ::
      ⟨sid4, .define nvMv0 (.makeView plR0' .read)⟩ ::
      ⟨sid5, .define nvSpan (.call spSpan spanN argsSpan effsSpan)⟩ :: afterSpan)
    (hfr0_b : fr0.body = body) (hfr0_blk : fr0.block = 0) (hfr0_st : fr0.stmt = 0)
    (hfr0_w : fr0.work = []) (hfr0_p : fr0.pending = none) (hfr0_sz : fr0.env.size = body.values.size)
    (hfr0_r : fr0.roots = ((List.range body.roots.size).map (fun j => some (Ref.cell (s.cells.size + j) []))).toArray)
    (hfr0_br : fr0.borrows = #[]) (hfr0_se : fr0.sessions = #[])
    (hfr0_0 : fr0.env[0]? = some (some (.agg xsN)))
    (hfr0_1 : fr0.env[1]? = some (some (.ref evmRef)))
    (hs1Sz : s.cells.size + body.roots.size ≤ s1.cells.size)
    (hvDlt : nvD < body.values.size) (hvTuplt : nvTup < body.values.size)
    (hvBuflt : nvBuf < body.values.size) (hvMv0lt : nvMv0 < body.values.size)
    (hvSpanlt : nvSpan < body.values.size)
    (hvDge : nvD ≥ 2) (hvTupge : nvTup ≥ 2) (hvBufge : nvBuf ≥ 2)
    (hvMv0ge : nvMv0 ≥ 2) (hvSpange : nvSpan ≥ 2)
    (hnpvD : npvD.value = 0) (htupF : argVals tupFields = [nvD])
    (hcaEnc : callArgsIs argsEnc effsEnc [nvTup] = true)
    (hplR0b : plR0.base = .root 0) (hplR0p : plR0.path = #[]) (hsvBuf : svBuf.value = nvBuf)
    (hplR0'b : plR0'.base = .root 0) (hplR0'p : plR0'.path = #[])
    (hcaSpan : callArgsIs argsSpan effsSpan [nvMv0] = true)
    (hencBodySome : (nBodyOf P encN).isSome = true)
    (hspanOk : memBufferSpanRefOk P spanN = true)
    (hxsD : xsN[dFieldU]? = some vDN)
    (hkeepEnc : CellsKeep s1.cells.size s1 sEnc G G')
    (hretEnc : ReturnsTo P (specHost regionLen creations) I encN #[.agg #[vDN]] #[]
      ({ (((fr0.setVal nvD vDN).succ).setVal nvTup (.agg #[vDN])).succ with
        work := [], pending := some ⟨.define nvBuf, #[]⟩ } :: rest) s1 w
      (.agg #[.ptr addr, .int 32, .int 32]) sEnc wEnc)
    (hsigMatch : (sigValN?, afterSig) =
      match sigTopic?, afterSpan with
      | some sig, ⟨_, .define nvSig (.const cSig)⟩ :: restS =>
        if nvSig < body.values.size && nvSig >= 2 && nvSig != nvSpan && sconstInt? P cSig == some sig then
          (some nvSig, restS)
        else (none, afterSpan)
      | _, restS => (none, restS))
    (hsigSame : sigTopic?.isSome = sigValN?.isSome)
    (hsigLt : ∀ sig, sigTopic? = some sig → sig < 2 ^ 256) :
    let c0 := s.cells.size
    let sBuf : InterpState := { sEnc with cells := sEnc.cells.setIfInBounds c0 (some (.agg #[.ptr addr, .int 32, .int 32])) }
    let cSpan := sBuf.cells.size
    let rs := ((List.range body.roots.size).map (fun j => some (Ref.cell (s.cells.size + j) []))).toArray
    ∃ (rtSpan : RootInfo) (suspended : Frame) (frPre : Frame) (stmtPre : Nat),
      let sSpan : InterpState := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr addr, .int 32])), tys := sBuf.tys.push rtSpan.ty }
      Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨frPre :: rest⟩ sSpan wEnc ∧
      frPre.body = body ∧ frPre.block = 0 ∧ frPre.stmt = stmtPre ∧ frPre.work = [] ∧ frPre.pending = none ∧
      frPre.env.size = body.values.size ∧ frPre.roots = rs ∧ frPre.borrows = #[] ∧
      frPre.sessions = #[(nvSpan, suspended, #[])] ∧
      frPre.env[0]? = some (some (.agg xsN)) ∧
      frPre.env[1]? = some (some (.ref evmRef)) ∧
      frPre.env[nvSpan]? = some (some (.ref (.cell cSpan []))) ∧
      (∀ sig nvSig, sigTopic? = some sig → sigValN? = some nvSig → frPre.env[nvSig]? = some (some (.int sig))) ∧
      c0 + body.roots.size ≤ cSpan ∧
      sSpan.cells.size = cSpan + 1 ∧
      sSpan.cells[c0]? = some (some (.agg #[.ptr addr, .int 32, .int 32])) ∧
      sSpan.cells[cSpan]? = some (some (.agg #[.ptr addr, .int 32])) ∧
      blk.statements.size = stmtPre + afterSig.length ∧
      (∀ j < afterSig.length, blk.statements[stmtPre + j]? = afterSig[j]?) ∧
      (∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
        cEnd.pending = some ⟨.slide, #[]⟩ → NoFlags cEnd.body →
        (∃ blkE stE, cEnd.body.blocks[cEnd.block]? = some blkE ∧ blkE.statements[cEnd.stmt]? = some stE) →
        Steps P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE
          ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) := by
  intro c0 sBuf cSpan rs
  have hrsz : rs.size = body.roots.size := by simp [rs]
  have hstAt : ∀ i, blk.statements[i]? = blk.statements.toList[i]? := fun _ => Array.getElem?_toList.symm
  have hrt0Some : ∃ rt0, body.roots[0]? = some rt0 :=
    ⟨body.roots[0]'(by omega), Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨rt0, hrt0⟩ := hrt0Some
  have hrs0 : rs[0]? = some (some (.cell c0 [])) := by
    simp [rs, c0, show 0 < body.roots.size by omega]
  have htup1 : ∃ aD, tupFields = #[aD] ∧ aD.value = nvD := by
    unfold argVals at htupF
    cases htl : tupFields.toList with
    | nil => simp [htl] at htupF
    | cons a0 ar =>
      cases ar with
      | cons _ _ => simp [htl] at htupF
      | nil =>
        simp only [htl, List.map_cons, List.map_nil, List.cons.injEq, and_true] at htupF
        exact ⟨a0, by rw [← Array.toList_inj]; simpa using htl, htupF⟩
  obtain ⟨aD, rfl, haD⟩ := htup1
  obtain ⟨aEnc, rfl, rfl, haEnc⟩ := callArgsIs_1 hcaEnc
  obtain ⟨aSpan, rfl, rfl, haSpan⟩ := callArgsIs_1 hcaSpan
  have hplR0Eq : plR0 = ⟨.root 0, #[], plR0.ty⟩ := by
    cases plR0; dsimp only at hplR0b hplR0p; subst hplR0b; subst hplR0p; rfl
  have hplR0'Eq : plR0' = ⟨.root 0, #[], plR0'.ty⟩ := by
    cases plR0'; dsimp only at hplR0'b hplR0'p; subst hplR0'b; subst hplR0'p; rfl
  have hat0 : AtStmt fr0 blk ⟨sid0, .define nvD (.projectValue npvD #[.field dFieldU])⟩ :=
    ⟨by rw [hfr0_b]; exact hfl, by rw [hfr0_b, hfr0_blk]; exact h0,
     by rw [hfr0_st, hstAt, hstmtsPre]; rfl, hfr0_w⟩
  have hst0 := step_define_projField (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s1) (w := w) hat0 (by rw [hnpvD]; exact hfr0_0) hxsD (by rw [hfr0_sz]; exact hvDlt)
  obtain ⟨fr1, hfr1⟩ : ∃ x, x = (fr0.setVal nvD vDN).succ := ⟨_, rfl⟩
  obtain ⟨hfr1_b, hfr1_blk, hfr1_st, hfr1_w, hfr1_p, hfr1_sz, hfr1_r, hfr1_br, hfr1_se⟩ :=
    ev_stepVal_meta hfr1 hfr0_b hfr0_blk hfr0_st hfr0_p hfr0_sz hfr0_r hrsz hfr0_br hfr0_se hloc
  rw [← hfr1] at hst0
  have hat1 : AtStmt fr1 blk ⟨sid1, .define nvTup (.aggregateMake tyTup #[aD])⟩ :=
    ⟨by rw [hfr1_b]; exact hfl, by rw [hfr1_b, hfr1_blk]; exact h0,
     by rw [hfr1_st, hstAt, hstmtsPre]; rfl, hfr1_w⟩
  have hargs1 : (#[aD] : Array Fe.IR.Operand).mapM (fun o => fr1.value o.value) =
      (pure #[vDN] : InterpM Fe.EVM.Env World (Array Value)) := by
    have hv : fr1.env[nvD]? = some (some vDN) := by
      rw [hfr1, succ_env, setVal_env_self (by rw [hfr0_sz]; exact hvDlt)]
    simp [Frame.value, haD, hv]
  have hst1 := step_define_aggMake (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := s1) (w := w) hat1 hargs1 (by rw [hfr1_sz]; exact hvTuplt)
  obtain ⟨fr2, hfr2⟩ : ∃ x, x = (fr1.setVal nvTup (.agg #[vDN])).succ := ⟨_, rfl⟩
  obtain ⟨hfr2_b, hfr2_blk, hfr2_st, hfr2_w, hfr2_p, hfr2_sz, hfr2_r, hfr2_br, hfr2_se⟩ :=
    ev_stepVal_meta hfr2 hfr1_b hfr1_blk hfr1_st hfr1_p hfr1_sz hfr1_r hrsz hfr1_br hfr1_se hloc
  rw [← hfr2] at hst1
  have hat2 : AtStmt fr2 blk ⟨sid2, .define nvBuf (.call spEnc encN #[aEnc] #[])⟩ :=
    ⟨by rw [hfr2_b]; exact hfl, by rw [hfr2_b, hfr2_blk]; exact h0,
     by rw [hfr2_st, hstAt, hstmtsPre]; rfl, hfr2_w⟩
  have hargs2 : (#[aEnc] : Array Fe.IR.Operand).mapM (fun o => fr2.value o.value) =
      (pure #[.agg #[vDN]] : InterpM Fe.EVM.Env World (Array Value)) := by
    have hv : fr2.env[nvTup]? = some (some (.agg #[vDN])) := by
      rw [hfr2, succ_env, setVal_env_self (by rw [hfr1_sz]; exact hvTuplt)]
    simp [Frame.value, haEnc, hv]
  have hretEnc' : ReturnsTo P (specHost regionLen creations) I encN #[.agg #[vDN]] #[]
      ({ fr2 with work := [], pending := some ⟨.define nvBuf, #[]⟩ } :: rest) s1 w
      (.agg #[.ptr addr, .int 32, .int 32]) sEnc wEnc := by
    rw [hfr2, hfr1]; exact hretEnc
  have hst2 := steps_call_body_define hat2 hargs2 hencBodySome (by rw [hfr2_sz]; exact hvBuflt) hfr2_p hretEnc'
  obtain ⟨fr3, hfr3⟩ : ∃ x, x = (fr2.setVal nvBuf (.agg #[.ptr addr, .int 32, .int 32])).succ := ⟨_, rfl⟩
  obtain ⟨hfr3_b, hfr3_blk, hfr3_st, hfr3_w, hfr3_p, hfr3_sz, hfr3_r, hfr3_br, hfr3_se⟩ :=
    ev_stepVal_meta hfr3 hfr2_b hfr2_blk hfr2_st hfr2_p hfr2_sz hfr2_r hrsz hfr2_br hfr2_se hloc
  rw [← hfr3] at hst2
  have hat3 : AtStmt fr3 blk ⟨sid3, .store ⟨.root 0, #[], plR0.ty⟩ svBuf⟩ :=
    ⟨by rw [hfr3_b]; exact hfl, by rw [hfr3_b, hfr3_blk]; exact h0,
     by rw [hfr3_st, hstAt, hstmtsPre]; simp [← hplR0Eq], hfr3_w⟩
  have hfr3_vBuf : fr3.env[svBuf.value]? = some (some (.agg #[.ptr addr, .int 32, .int 32])) := by
    rw [hsvBuf, hfr3, succ_env, setVal_env_self (by rw [hfr2_sz]; exact hvBuflt)]
  have hst3 := steps_store_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rinfo := rt0) (c := c0) (rest := rest) (s := sEnc) (w := wEnc) hat3
    (by rw [hfr3_b]; exact hrt0) (by rw [hfr3_r]; exact hrs0) hfr3_vBuf
  obtain ⟨fr4, hfr4⟩ : ∃ x, x = fr3.succ := ⟨_, rfl⟩
  obtain ⟨hfr4_b, hfr4_blk, hfr4_st, hfr4_w, hfr4_p, hfr4_sz, hfr4_r, hfr4_br, hfr4_se⟩ :=
    ev_stepSucc_meta hfr4 hfr3_b hfr3_blk hfr3_st hfr3_p hfr3_sz hfr3_r hfr3_br hfr3_se
  rw [← hfr4] at hst3
  have hat4 : AtStmt fr4 blk ⟨sid4, .define nvMv0 (.makeView ⟨.root 0, #[], plR0'.ty⟩ .read)⟩ :=
    ⟨by rw [hfr4_b]; exact hfl, by rw [hfr4_b, hfr4_blk]; exact h0,
     by rw [hfr4_st, hstAt, hstmtsPre]; simp [← hplR0'Eq], hfr4_w⟩
  have hst4 := steps_makeView_rootK (P := P) (host := specHost regionLen creations) (I := I)
    (rt := rt0) (c := c0) (rest := rest) (s := sBuf) (w := wEnc) hat4
    (by rw [hfr4_b]; exact hrt0) (by rw [hfr4_r]; exact hrs0) (by rw [hfr4_sz]; exact hvMv0lt)
  obtain ⟨fr5, hfr5⟩ : ∃ x, x = (fr4.setVal nvMv0 (.ref (.cell c0 []))).succ := ⟨_, rfl⟩
  obtain ⟨hfr5_b, hfr5_blk, hfr5_st, hfr5_w, hfr5_p, hfr5_sz, hfr5_r, hfr5_br, hfr5_se⟩ :=
    ev_stepVal_meta hfr5 hfr4_b hfr4_blk hfr4_st hfr4_p hfr4_sz hfr4_r hrsz hfr4_br hfr4_se hloc
  rw [← hfr5] at hst4
  have hc0LtEnc : c0 < sEnc.cells.size := Nat.lt_of_lt_of_le (by omega) hkeepEnc.1
  have hsBuf_c0 : sBuf.cells[c0]? = some (some (.agg #[.ptr addr, .int 32, .int 32])) := by
    simp [sBuf, hc0LtEnc]
  have hcSpanGe : c0 + body.roots.size ≤ cSpan := by
    simp only [cSpan, sBuf, Array.size_setIfInBounds]
    exact Nat.le_trans hs1Sz hkeepEnc.1
  have hat5 : AtStmt fr5 blk ⟨sid5, .define nvSpan (.call spSpan spanN #[aSpan] #[])⟩ :=
    ⟨by rw [hfr5_b]; exact hfl, by rw [hfr5_b, hfr5_blk]; exact h0,
     by rw [hfr5_st, hstAt, hstmtsPre]; rfl, hfr5_w⟩
  have hargs5 : (#[aSpan] : Array Fe.IR.Operand).mapM (fun o => fr5.value o.value) =
      (pure #[.ref (.cell c0 [])] : InterpM Fe.EVM.Env World (Array Value)) := by
    have hv : fr5.env[nvMv0]? = some (some (.ref (.cell c0 []))) := by
      rw [hfr5, succ_env, setVal_env_self (by rw [hfr4_sz]; exact hvMv0lt)]
    simp [Frame.value, haSpan, hv]
  have hspanBody : (nBodyOf P spanN).isSome = true := by
    unfold memBufferSpanRefOk at hspanOk
    simp only [Bool.and_eq_true] at hspanOk
    obtain ⟨hp, _⟩ := hspanOk
    unfold isProjection at hp
    unfold nBodyOf
    cases hfn : P.funcs[spanN]? with
    | none => simp [hfn] at hp
    | some fn =>
      rw [hfn] at hp; dsimp only at hp
      cases hfk : fn.kind with
      | intrinsic _ _ _ _ => rw [hfk] at hp; cases hp
      | body _ _ _ _ _ => simp [hfk]
  let fr5Call : Frame := { fr5 with work := [], pending := some ⟨.define nvSpan, #[]⟩ }
  obtain ⟨rtSpan, suspended, ⟨frSpan0, hentSpan, hstepsSpan⟩, hslideSpan⟩ :=
    memBufferSpanRef_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := sBuf) (w := wEnc) (c0 := c0) (addr := addr) (len := 32) (cap := 32)
      (caller := fr5Call) (resV := nvSpan) (rest := rest)
      hspanOk hsBuf_c0 rfl (by simp [fr5Call, hfr5_se]) (by rw [hfr5_sz]; exact hvSpanlt)
      (by rw [hfr5_b]; exact hfl)
      ⟨blk, ⟨sid5, .define nvSpan (.call spSpan spanN #[aSpan] #[])⟩, by rw [hfr5_b, hfr5_blk]; exact h0,
       by rw [hfr5_st, hstAt, hstmtsPre]; rfl⟩
  let sSpan : InterpState := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr addr, .int 32])), tys := sBuf.tys.push rtSpan.ty }
  have hst5 := steps_call_proj_yield hat5 hargs5 hspanBody hentSpan hstepsSpan
  have hfr5CallEq : { fr5Call with pending := none, sessions := fr5Call.sessions.push (nvSpan, suspended, #[]) } =
      { fr5 with pending := none, sessions := fr5.sessions.push (nvSpan, suspended, #[]) } := by
    cases fr5; dsimp only at hfr5_w; subst hfr5_w; rfl
  rw [hfr5CallEq] at hst5
  obtain ⟨fr6, hfr6⟩ : ∃ x, x = ({ fr5 with pending := none, sessions := fr5.sessions.push (nvSpan, suspended, #[]) }.setVal nvSpan (.ref (.cell cSpan []))).succ := ⟨_, rfl⟩
  have hfr6_meta : fr6.body = body ∧ fr6.block = 0 ∧ fr6.stmt = 6 ∧ fr6.work = [] ∧ fr6.pending = none ∧
      fr6.env.size = body.values.size ∧ fr6.roots = rs ∧ fr6.borrows = #[] ∧
      fr6.sessions = #[(nvSpan, suspended, #[])] := by
    have hm := ev_stepVal_meta (fr := { fr5 with pending := none, sessions := fr5.sessions.push (nvSpan, suspended, #[]) })
      hfr6 hfr5_b hfr5_blk hfr5_st rfl hfr5_sz hfr5_r hrsz hfr5_br rfl hloc
    exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1,
      by rw [hm.2.2.2.2.2.2.2.2, hfr5_se]; rfl⟩
  obtain ⟨hfr6_b, hfr6_blk, hfr6_st, hfr6_w, hfr6_p, hfr6_sz, hfr6_r, hfr6_br, hfr6_se⟩ := hfr6_meta
  rw [← hfr6] at hst5
  have hfr6_0 : fr6.env[0]? = some (some (.agg xsN)) := by
    rw [hfr6, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvSpange)),
        hfr5, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvMv0ge)),
        hfr4, succ_env, hfr3, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvBufge)),
        hfr2, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvTupge)),
        hfr1, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvDge))]
    exact hfr0_0
  have hfr6_1 : fr6.env[1]? = some (some (.ref evmRef)) := by
    rw [hfr6, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvSpange)),
        hfr5, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvMv0ge)),
        hfr4, succ_env, hfr3, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvBufge)),
        hfr2, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvTupge)),
        hfr1, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvDge))]
    exact hfr0_1
  have hfr6_span : fr6.env[nvSpan]? = some (some (.ref (.cell cSpan []))) := by
    rw [hfr6, succ_env, setVal_env_self (by rw [hfr5_sz]; exact hvSpanlt)]
  have hsSpan_sz : sSpan.cells.size = cSpan + 1 := by simp [sSpan, cSpan]
  have hsSpan_c0 : sSpan.cells[c0]? = some (some (.agg #[.ptr addr, .int 32, .int 32])) := by
    have hlt : c0 < sBuf.cells.size := by omega
    simp only [sSpan]
    rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
    exact hsBuf_c0
  have hsSpan_cSpan : sSpan.cells[cSpan]? = some (some (.agg #[.ptr addr, .int 32])) := by
    simp [sSpan, cSpan]
  have hsteps6 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr6 :: rest⟩ sSpan wEnc :=
    Steps.trans (.single hst0) (Steps.trans (.single hst1) (Steps.trans hst2 (Steps.trans (hst3 hc0LtEnc) (Steps.trans hst4 hst5))))
  cases hsigT : sigTopic? with
  | none =>
    rw [hsigT] at hsigMatch hsigSame
    have hsigN : sigValN? = none := by
      cases h : sigValN? with
      | none => rfl
      | some _ => rw [h] at hsigSame; cases hsigSame
    simp only [Prod.mk.injEq] at hsigMatch
    obtain ⟨_, hafterEq⟩ := hsigMatch
    refine ⟨rtSpan, suspended, fr6, 6, hsteps6,
      hfr6_b, hfr6_blk, hfr6_st, hfr6_w, hfr6_p, hfr6_sz, hfr6_r, hfr6_br, hfr6_se,
      hfr6_0, hfr6_1, hfr6_span, (fun _ _ h _ => by cases h), hcSpanGe, hsSpan_sz, hsSpan_c0, hsSpan_cSpan,
      (by have := congrArg List.length hstmtsPre; simp [hafterEq] at this ⊢; omega),
      (fun j hj => by rw [hstAt, hstmtsPre, hafterEq, Nat.add_comm]; rfl), hslideSpan⟩
  | some sig =>
    rw [hsigT] at hsigMatch hsigSame
    cases hAS : afterSpan with
    | nil =>
      rw [hAS] at hsigMatch; simp only [Prod.mk.injEq] at hsigMatch
      rw [hsigMatch.1] at hsigSame; cases hsigSame
    | cons stSig restS =>
      rw [hAS] at hsigMatch
      cases stSig with
      | mk sidSig skSig =>
        cases skSig with
        | define nvSig exSig =>
          cases exSig with
          | const cSig =>
            dsimp only at hsigMatch
            split at hsigMatch
            · rename_i hcond
              simp only [Prod.mk.injEq] at hsigMatch
              obtain ⟨rfl, rfl⟩ := hsigMatch
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hcond
              obtain ⟨⟨⟨hvSigLt, hvSigGe⟩, hvSigNeSpan⟩, hcSig⟩ := hcond
              have hat6 : AtStmt fr6 blk ⟨sidSig, .define nvSig (.const cSig)⟩ :=
                ⟨by rw [hfr6_b]; exact hfl, by rw [hfr6_b, hfr6_blk]; exact h0,
                 by rw [hfr6_st, hstAt, hstmtsPre, hAS]; rfl, hfr6_w⟩
              have hst6 := step_define_const (P := P) (host := specHost regionLen creations) (I := I)
                (rest := rest) (s := sSpan) (w := wEnc) hat6
                (sconstInt?_evalExpr (hsigLt sig hsigT) hcSig) (by rw [hfr6_sz]; exact hvSigLt)
              obtain ⟨fr7, hfr7⟩ : ∃ x, x = (fr6.setVal nvSig (.int sig)).succ := ⟨_, rfl⟩
              obtain ⟨hfr7_b, hfr7_blk, hfr7_st, hfr7_w, hfr7_p, hfr7_sz, hfr7_r, hfr7_br, hfr7_se⟩ :=
                ev_stepVal_meta hfr7 hfr6_b hfr6_blk hfr6_st hfr6_p hfr6_sz hfr6_r hrsz hfr6_br hfr6_se hloc
              rw [← hfr7] at hst6
              refine ⟨rtSpan, suspended, fr7, 7, Steps.trans hsteps6 (.single hst6),
                hfr7_b, hfr7_blk, hfr7_st, hfr7_w, hfr7_p, hfr7_sz, hfr7_r, hfr7_br, hfr7_se,
                by rw [hfr7, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvSigGe))]; exact hfr6_0,
                by rw [hfr7, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvSigGe))]; exact hfr6_1,
                by rw [hfr7, succ_env, setVal_env_ne hvSigNeSpan.symm]; exact hfr6_span,
                fun sig' nvSig' hs1 hs2 => by
                  cases hs1; cases hs2
                  rw [hfr7, succ_env, setVal_env_self (by rw [hfr6_sz]; exact hvSigLt)],
                hcSpanGe, hsSpan_sz, hsSpan_c0, hsSpan_cSpan,
                (by have := congrArg List.length hstmtsPre; simp [hAS] at this ⊢; omega),
                (fun j hj => by rw [hstAt, hstmtsPre, hAS, Nat.add_comm]; rfl), hslideSpan⟩
            · simp only [Prod.mk.injEq] at hsigMatch
              rw [hsigMatch.1] at hsigSame; cases hsigSame
          | _ => simp only [Prod.mk.injEq] at hsigMatch; rw [hsigMatch.1] at hsigSame; cases hsigSame
        | _ => simp only [Prod.mk.injEq] at hsigMatch; rw [hsigMatch.1] at hsigSame; cases hsigSame

/-! ## Section 7: Tail (`b2` + `logK` + `end` + `drop` + `return`/`static`) & `eventEmit_sound` -/

private def optToList {α : Type} : Option α → List α | some x => [x] | none => []

/-- Evaluate the U-side topic operands `(sigTopic? ++ uTopics)` against `envLog`. -/
private theorem evalTopicOpsU {envLog : HEnv} {vSlice slBlk : Nat}
    {topicOpsU : List Fe.Sonatina.Operand}
    {uTopics : List (Nat × Nat × Nat × Option String)}
    {sigTopic? : Option Nat} {idxWords : List Nat}
    (hsigU : (sigTopic?, uTopics.map (fun (_, _, vT, _) => Fe.Sonatina.Operand.var vT)) =
      match topicOpsU with
      | .imm 256 sig :: rest => (some sig, rest)
      | rest => (none, rest))
    (hidxLen : idxWords.length = uTopics.length)
    (hidxAt : ∀ i (hi : i < uTopics.length), ∃ w, idxWords[i]? = some w ∧
      envLog[uTopics[i].2.2.1]? = some (.int 256 w))
    (hlSl_Log : envLog[vSlice]? = some (.ptr slBlk 0)) :
    let topics : List Nat := optToList sigTopic? ++ idxWords
    topics.length = topicOpsU.length ∧
    (Fe.Sonatina.Operand.var vSlice :: topicOpsU).mapM (evalOp envLog) =
      some (.ptr slBlk 0 :: topics.map (.int 256)) := by
  intro topics
  have hidxMap : (uTopics.map (fun (_, _, vT, _) => Fe.Sonatina.Operand.var vT)).mapM (evalOp envLog) =
      some (idxWords.map (Fe.Sonatina.H.Val.int 256)) := by
    have htake : ∀ n ≤ uTopics.length,
        ((uTopics.map (fun (_, _, vT, _) => Fe.Sonatina.Operand.var vT)).take n).mapM (evalOp envLog) =
        some ((idxWords.map (Fe.Sonatina.H.Val.int 256)).take n) := by
      intro n hn; induction n with
      | zero => simp
      | succ m ih =>
        have hmU : m < uTopics.length := by omega
        have hmW : m < idxWords.length := by omega
        obtain ⟨wm, hwmEq, hwmEnv⟩ := hidxAt m hmU
        have hwm : idxWords[m]'hmW = wm := by rw [List.getElem?_eq_getElem hmW] at hwmEq; exact Option.some.inj hwmEq
        rw [List.take_succ_eq_append_getElem (by simp; exact hmU), List.mapM_append, ih (by omega),
            List.take_succ_eq_append_getElem (by simp; exact hmW)]
        simp only [List.getElem_map, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, evalOp, hwmEnv, hwm]
    have h := htake uTopics.length (Nat.le_refl _)
    have h1 : (uTopics.map (fun (_, _, vT, _) => Fe.Sonatina.Operand.var vT)).take uTopics.length =
        uTopics.map (fun (_, _, vT, _) => Fe.Sonatina.Operand.var vT) := by
      have : (uTopics.map (fun (_, _, vT, _) => Fe.Sonatina.Operand.var vT)).length = uTopics.length := by simp
      rw [← this, List.take_length]
    have h2 : (idxWords.map (Fe.Sonatina.H.Val.int 256)).take uTopics.length = idxWords.map (Fe.Sonatina.H.Val.int 256) := by
      have : (idxWords.map (Fe.Sonatina.H.Val.int 256)).length = uTopics.length := by simp [hidxLen]
      rw [← this, List.take_length]
    rwa [h1, h2] at h
  have hlen_and_map : topics.length = topicOpsU.length ∧
      topicOpsU.mapM (evalOp envLog) = some (topics.map (Fe.Sonatina.H.Val.int 256)) := by
    cases hsigT : sigTopic? with
    | none =>
      rw [hsigT] at hsigU
      cases topicOpsU with
      | nil =>
        simp only [Prod.mk.injEq, List.map_eq_nil_iff] at hsigU
        have huN : uTopics = [] := hsigU.2
        have hwN : idxWords = [] := List.eq_nil_of_length_eq_zero (by rw [hidxLen, huN]; rfl)
        exact ⟨by simp [topics, optToList, hsigT, hwN], by simp [topics, optToList, hsigT, hwN]⟩
      | cons op0 opR =>
        cases op0 with
        | imm bw sv =>
          by_cases hb : bw = 256
          · subst hb; simp at hsigU
          · have h2 : uTopics.map (fun (_, _, vT, _) => Fe.Sonatina.Operand.var vT) = Fe.Sonatina.Operand.imm bw sv :: opR := by
              have h' := congrArg Prod.snd hsigU
              dsimp only at h'
              have hnot256 : ∀ (w' : Nat), w' ≠ 256 →
                  (match Fe.Sonatina.Operand.imm w' sv :: opR with
                    | Fe.Sonatina.Operand.imm 256 sig :: rest => (some sig, rest)
                    | rest => (none, rest)).2 = Fe.Sonatina.Operand.imm w' sv :: opR := by
                intro w' hw'
                cases w' with
                | zero => rfl
                | succ n =>
                  split
                  · rename_i hEq; injection hEq with h1; injection h1 with h2; exact absurd h2 hw'
                  · rfl
              rwa [hnot256 bw hb] at h'
            have hrl : (Fe.Sonatina.Operand.imm bw sv :: opR).length = uTopics.length := by rw [← h2]; simp
            exact ⟨by simp [topics, optToList, hsigT, hidxLen, hrl], by rw [← h2]; simpa [topics, optToList, hsigT] using hidxMap⟩
        | var vx =>
          simp only [Prod.mk.injEq] at hsigU
          have hrl : (Fe.Sonatina.Operand.var vx :: opR).length = uTopics.length := by
            rw [← hsigU.2]; simp
          exact ⟨by simp [topics, optToList, hsigT, hidxLen, hrl], by rw [← hsigU.2]; simpa [topics, optToList, hsigT] using hidxMap⟩
    | some sig =>
      rw [hsigT] at hsigU
      cases topicOpsU with
      | nil => simp at hsigU
      | cons op0 opR =>
        cases op0 with
        | imm bw sv =>
          by_cases hb : bw = 256
          · subst hb; dsimp only at hsigU
            simp only [Prod.mk.injEq, Option.some.injEq] at hsigU
            obtain ⟨rfl, hrestEq⟩ := hsigU
            have hrl : opR.length = uTopics.length := by rw [← hrestEq]; simp
            refine ⟨by simp [topics, optToList, hsigT, hidxLen, hrl], ?_⟩
            rw [← hrestEq]
            simp only [List.mapM_cons, evalOp, hidxMap, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
              topics, optToList, hsigT, List.cons_append, List.nil_append, List.map_cons]
          · simp [hb] at hsigU
        | var _ => simp at hsigU
  exact ⟨hlen_and_map.1, by simp only [List.mapM_cons, evalOp, hlSl_Log, hlen_and_map.2,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some]⟩

private theorem eventEmit_tail {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {B : Budgets} {r : FnRec} {fid logN gDropMb : FuncId}
    {f : HFunc} {b2 : HBlock} {body : Body} {nb0 : Block}
    {v0 vSlice bid4 bid2 bid7 : Nat} {logU : String} {topicOpsU : List Fe.Sonatina.Operand}
    {uTopics : List (Nat × Nat × Nat × Option String)}
    {nTopics : List (Nat × ValueId × FuncId × ValueId × ValueId)}
    {sigTopic? : Option Nat} {sigValN? : Option ValueId}
    {nvSpan nvSl nvLog nvEnd : ValueId} {sidSl sidLog sidEnd sidDrop : Nat}
    {plSl plDrop : Fe.IR.Place} {spLog : String} {logArgsN : Array Fe.IR.Operand}
    {rt0 : RootInfo} {mbInfo : TypeInfo} {evFields : Fields}
    {G G' : W} {s s1 sEnc : InterpState} {w wEnc : World}
    {stSl : Fe.Sonatina.H.State} {envB5 : HEnv} {o : FOut}
    {slBlk bBlk : Nat} {eBuf : HeapEntry}
    {xsN : Array Value} {hsU : List Fe.Sonatina.H.Val} {arg1 : Value}
    {evmRef : Ref} {effects : Array (Nat × Ref)} {rest : List Frame}
    {fr0 frPre suspended : Frame} {rtSpan : RootInfo} {stmtPre : Nat}
    {afterSig afterTopics : List Statement}
    (hobjsLt : ∀ eo ∈ G.objs, eo.cell < s.cells.size)
    (hbud32 : 32 ≤ budgetOf B r.symbol)
    (hretErased : r.ret = .erased)
    (hvrEv : FieldsRel G s evFields xsN.toList hsU)
    (hfl : NoFlags body) (h0 : body.blocks[0]? = some nb0) (htmNb0 : nb0.terminator = .return none)
    (hrtSz : body.roots.size = 1 + nTopics.length)
    (hloc : (body.roots.all fun rt => match rt.kind with | .localSlot _ => true | _ => false) = true)
    (hrt0 : body.roots[0]? = some rt0)
    (hmbInfo : P.types[rt0.ty]? = some mbInfo) (hmbGlue : mbInfo.dropGlue = true)
    (hgDrop : mbInfo.dropImpl = some gDropMb) (hmbDropN : Fe.Link2.memBufferDropNOk P gDropMb rt0.ty = true)
    (hspanCap : (match body.values[nvSpan]? with | some vi => isCapTy P vi.ty | none => false) = true)
    (hdropOk :
      (match body.drops with
       | some d => d.flags.isEmpty && d.updates.isEmpty &&
           match d.drops.find? (·.statement == sidDrop) with
           | some di => di.parts == #[⟨#[], #[]⟩]
           | none => false
       | none => false) = true)
    (hb2 : f.block? bid2 = some b2) (hph2 : b2.phis = []) (ht2 : b2.term = .base (.jump bid7))
    (hreach : reachesEmptyRet f 8 bid7 = true)
    (hmTU : matchEmitTopicsU v0 b2.body = some (uTopics, ⟨[], .base (.call logU (.var vSlice :: topicOpsU))⟩))
    (hsigU : (sigTopic?, uTopics.map (fun (_, _, vT, _) => Fe.Sonatina.Operand.var vT)) =
      match topicOpsU with
      | .imm 256 sig :: rest => (some sig, rest)
      | rest => (none, rest))
    (hsigLt : ∀ sig, sigTopic? = some sig → sig < 2 ^ 256)
    (huNodup : (v0 :: vSlice :: uTopics.flatMap (fun (_, vF, vT, _) => [vF, vT])).Nodup)
    (hmTN : matchEmitTopicsN 1 afterSig = some (nTopics, afterTopics))
    (hlenTN : nTopics.length = uTopics.length)
    (hidxCls : (nTopics.map (·.1)).all (fun ix => fieldsAt evFields ix == some (.agg (.cons (.word 256 false) .nil))) = true)
    (htopicsMatch : (uTopics.zip nTopics).all (fun ((fU, _, _, atU?), (fN, vT, atN, vF, vMv)) =>
      fU == fN && vT < body.values.size && vF < body.values.size && vMv < body.values.size &&
      vT >= 2 && vF >= 2 && vMv >= 2 && vT != nvSpan && vF != nvSpan && vMv != nvSpan &&
      (match sigValN? with | some vs => vT != vs && vF != vs && vMv != vs | none => true) &&
      match atU? with | some atU => asTopicStruct1Ok P S.module atU atN | none => false) = true)
    (hnNodup : (nvSpan :: (match sigValN? with | some vs => [vs] | none => []) ++
      nTopics.flatMap (fun (_, vT, _, vF, vMv) => [vF, vMv, vT])).Nodup)
    (hafterTopics : afterTopics =
      [⟨sidSl, .define nvSl (.makeView plSl .read)⟩,
       ⟨sidLog, .define nvLog (.call spLog logN logArgsN #[])⟩,
       ⟨sidEnd, .end nvEnd⟩,
       ⟨sidDrop, .drop (.place plDrop)⟩])
    (hvSlLt : nvSl < body.values.size) (hvLogLt : nvLog < body.values.size)
    (hvSlGe : nvSl ≥ 2) (_hvSlNeSpan : nvSl ≠ nvSpan)
    (hvSlNotTop : !(nTopics.map (fun (_, vT, _, _, _) => vT)).contains nvSl = true)
    (hvSlNeSig : ∀ vs, sigValN? = some vs → nvSl ≠ vs)
    (hplSlB : plSl.base = .capabilityTarget nvSpan) (hplSlP : plSl.path = #[])
    (hnvEnd : nvEnd = nvSpan)
    (hplDropB : plDrop.base = .root 0) (hplDropP : plDrop.path = #[]) (hplDropTy : plDrop.ty = rt0.ty)
    (hlogArgsN : logArgsN.toList.map (·.value) =
      1 :: nvSl :: ((match sigValN? with | some v => [v] | none => []) ++ nTopics.map (fun (_, vT, _, _, _) => vT)))
    (hlogOk : logKOk P S.module topicOpsU.length logU logN = true)
    (hsigSame : sigTopic?.isSome = sigValN?.isSome)
    (hprEvm : plainRef evmRef = true)
    (hkeep1 : CellsKeep s.cells.size s s1 G G)
    (hs1Sz : s.cells.size + body.roots.size ≤ s1.cells.size)
    (hkeepEnc : CellsKeep s1.cells.size s1 sEnc G G')
    (heBufG' : eBuf ∈ G'.heap) (hbeBuf : eBuf.block = bBlk) (helenBuf : eBuf.len = 32)
    (hGle : G ≤ G') (hspent' : G'.spent = G.spent + 32)
    (hGobjs : G'.objs = G.objs)
    (hrelSl : StRel G' sEnc wEnc stSl) (hwr32 : ∀ j < 32, Written G' bBlk j)
    (hobjSl : ObjBlock stSl slBlk 64)
    (hwr0 : (stSl.cellsAt slBlk 0 32).all MByte.written = true)
    (hld0 : stSl.load slBlk 0 (.int 256) = some (.ptr bBlk 0))
    (hwr1 : (stSl.cellsAt slBlk 32 32).all MByte.written = true)
    (hld1 : stSl.load slBlk 32 (.int 256) = some (.int 256 32))
    (hl0_B5 : envB5[v0]? = some (.agg hsU))
    (hlSl_B5 : envB5[vSlice]? = some (.ptr slBlk 0))
    (hblks2 : ExecBlocks S I f envB5 (some bid4) bid2 stSl o)
    (hentN : EnterOk P (specHost regionLen creations) I fid #[.agg xsN, arg1] effects s w fr0 s1 w)
    (hstepsPre :
      let c0 := s.cells.size
      let sBuf : InterpState := { sEnc with cells := sEnc.cells.setIfInBounds c0 (some (.agg #[.ptr eBuf.addr, .int 32, .int 32])) }
      let sSpan : InterpState := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr eBuf.addr, .int 32])), tys := sBuf.tys.push rtSpan.ty }
      Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨frPre :: rest⟩ sSpan wEnc)
    (hfrPre_b : frPre.body = body) (hfrPre_blk : frPre.block = 0) (hfrPre_st : frPre.stmt = stmtPre)
    (hfrPre_w : frPre.work = []) (hfrPre_p : frPre.pending = none) (hfrPre_sz : frPre.env.size = body.values.size)
    (hfrPre_r : frPre.roots = ((List.range body.roots.size).map (fun j => some (Ref.cell (s.cells.size + j) []))).toArray)
    (hfrPre_br : frPre.borrows = #[]) (hfrPre_se : frPre.sessions = #[(nvSpan, suspended, #[])])
    (hfrPre_0 : frPre.env[0]? = some (some (.agg xsN)))
    (hfrPre_1 : frPre.env[1]? = some (some (.ref evmRef)))
    (hfrPre_span : frPre.env[nvSpan]? = some (some (.ref (.cell ({ sEnc with cells := sEnc.cells.setIfInBounds s.cells.size (some (.agg #[.ptr eBuf.addr, .int 32, .int 32])) }.cells.size) []))))
    (hfrPre_sig : ∀ sig nvSig, sigTopic? = some sig → sigValN? = some nvSig → frPre.env[nvSig]? = some (some (.int sig)))
    (hnb0PreLen : nb0.statements.size = stmtPre + afterSig.length)
    (hafterSigAt : ∀ j < afterSig.length, nb0.statements[stmtPre + j]? = afterSig[j]?)
    (hslideSpan : ∀ (cEnd : Frame) (sE : InterpState) (wE : World) (restE : List Frame),
      cEnd.pending = some ⟨.slide, #[]⟩ → NoFlags cEnd.body →
      (∃ blkE stE, cEnd.body.blocks[cEnd.block]? = some blkE ∧ blkE.statements[cEnd.stmt]? = some stE) →
      Steps P (specHost regionLen creations) I ⟨suspended :: cEnd :: restE⟩ sE wE
        ⟨{ cEnd with pending := none, work := [] }.succ :: restE⟩ sE wE) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ G'' v s' w', G ≤ G'' ∧ G''.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G'' ∧
        ReturnsTo P (specHost regionLen creations) I fid #[.agg xsN, arg1] effects rest s w v s' w' ∧
        ValRel G'' s' r.ret v vals.head? ∧ StRel G'' s' w' hs') ∧
    (∀ out, o = .halt out →
      ∃ e, ExitsWith P (specHost regionLen creations) I fid #[.agg xsN, arg1] effects rest s w e ∧
        OutMatches out e) := by
  let c0 := s.cells.size
  let sBuf : InterpState := { sEnc with cells := sEnc.cells.setIfInBounds c0 (some (.agg #[.ptr eBuf.addr, .int 32, .int 32])) }
  let cSpan := sBuf.cells.size
  let sSpan : InterpState := { sBuf with cells := sBuf.cells.push (some (.agg #[.ptr eBuf.addr, .int 32])), tys := sBuf.tys.push rtSpan.ty }
  let rs := ((List.range body.roots.size).map (fun j => some (Ref.cell (s.cells.size + j) []))).toArray
  have hrsz : rs.size = body.roots.size := by simp [rs]
  have hrsGet : ∀ r < body.roots.size, rs[r]? = some (some (.cell (c0 + r) [])) := by
    intro r hr; simp [rs, c0, hr]
  have hcSpanGe : c0 + body.roots.size ≤ cSpan := by
    simp only [cSpan, sBuf, Array.size_setIfInBounds]; exact Nat.le_trans hs1Sz hkeepEnc.1
  have hsSpan_sz : sSpan.cells.size = cSpan + 1 := by simp [sSpan, cSpan]
  have hc0LtEnc : c0 < sEnc.cells.size := Nat.lt_of_lt_of_le (by omega) hkeepEnc.1
  have hsSpan_c0 : sSpan.cells[c0]? = some (some (.agg #[.ptr eBuf.addr, .int 32, .int 32])) := by
    have hlt : c0 < sBuf.cells.size := by simp only [sBuf, Array.size_setIfInBounds]; exact hc0LtEnc
    simp only [sSpan]
    rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
    simp [sBuf, hc0LtEnc]
  have hsSpan_cSpan : sSpan.cells[cSpan]? = some (some (.agg #[.ptr eBuf.addr, .int 32])) := by
    simp [sSpan, cSpan]
  -- Extract U/N topic match sub-predicates
  have hmatchU : (uTopics.zip nTopics).all (fun ((fU, _, _, atU?), (fN, _, atN, _, _)) =>
      fU == fN && match atU? with | some atU => asTopicStruct1Ok P S.module atU atN | none => false) = true := by
    rw [List.all_eq_true] at htopicsMatch ⊢
    intro p hp
    have h := htopicsMatch p hp
    rcases p with ⟨⟨fU, _, _, atU?⟩, ⟨fN, vT, atN, vF, vMv⟩⟩
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1.1.1.1.1.1.1.1.1.1, h.2⟩
  have hmatchN : (uTopics.zip nTopics).all (fun ((fU, _, _, atU?), (fN, vT, atN, vF, vMv)) =>
      fU == fN && vT < body.values.size && vF < body.values.size && vMv < body.values.size &&
      vT >= 2 && vF >= 2 && vMv >= 2 &&
      match atU? with | some atU => asTopicStruct1Ok P S.module atU atN | none => false) = true := by
    rw [List.all_eq_true] at htopicsMatch ⊢
    intro p hp
    have h := htopicsMatch p hp
    rcases p with ⟨⟨fU, _, _, atU?⟩, ⟨fN, vT, atN, vF, vMv⟩⟩
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨h.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.1.1.2⟩,
      h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩, h.2⟩
  have huFieldsOk : (uTopics.all fun (fU, _, _, _) =>
      fieldsAt evFields fU == some (.agg (.cons (.word 256 false) .nil))) = true := by
    rw [List.all_eq_true] at hidxCls hmatchU ⊢
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hiN : i < nTopics.length := by omega
    have hzip : (uTopics[i], nTopics[i]) ∈ uTopics.zip nTopics := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hlenTN, hi], by simp⟩
    have hfEq : uTopics[i].1 = nTopics[i].1 := by
      have hm := hmatchU _ hzip
      simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact hm.1
    rcases hu : uTopics[i] with ⟨fU, vF, vT, atU?⟩
    dsimp only; rw [hu] at hfEq; dsimp only at hfEq; rw [hfEq]
    exact hidxCls nTopics[i].1 (List.mem_map.mpr ⟨nTopics[i], List.getElem_mem hiN, rfl⟩)
  -- Step U b2 body through topics to trailing `call logU`
  obtain ⟨bo2, hbo2, hcont2⟩ := hblocks_step_body hb2 hph2 hblks2
  have huNodup0 : (v0 :: uTopics.flatMap (fun (_, vF, vT, _) => [vF, vT])).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at huNodup ⊢
    exact ⟨huNodup.1.2, huNodup.2.2⟩
  have hvSlNotU : vSlice ∉ uTopics.flatMap (fun (_, vF, vT, _) => [vF, vT]) := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at huNodup
    exact huNodup.2.1
  obtain ⟨envLog, idxWords, hidxLen, hidxLt, hkeepU, hidxAt, hboLog⟩ :=
    eventEmitTopicsU_exec (regionLen := regionLen) (creations := creations) (I := I)
      hvrEv hmTU hlenTN.symm hmatchU huFieldsOk huNodup0 hl0_B5 hbo2
  have hlSl_Log : envLog[vSlice]? = some (.ptr slBlk 0) := by
    rw [hkeepU vSlice hvSlNotU]; exact hlSl_B5
  -- Run N topic loop
  have hnNodupTop : (nTopics.flatMap (fun (_, vT, _, vF, vMv) => [vF, vMv, vT])).Nodup :=
    (List.nodup_append.mp (List.nodup_cons.mp hnNodup).2).2.1
  have hwordsN : ∀ i (hi : i < nTopics.length), ∃ wv, idxWords[i]? = some wv ∧
      xsN[nTopics[i].1]? = some (.agg #[.int wv]) := by
    intro i hi
    have hiU : i < uTopics.length := by omega
    have hzip : (uTopics[i], nTopics[i]) ∈ uTopics.zip nTopics := by
      rw [List.mem_iff_getElem]; exact ⟨i, by rw [List.length_zip]; omega, by simp⟩
    have hfEq : uTopics[i].1 = nTopics[i].1 := by
      have hm := (List.all_eq_true.mp hmatchU) _ hzip; simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact hm.1
    obtain ⟨wv, hwv, hxs, _⟩ := hidxAt i hiU
    rw [hfEq] at hxs
    exact ⟨wv, hwv, by simpa using hxs⟩
  obtain ⟨frTop, sTop, hstepsTop, hfrTop_b, hfrTop_blk, hfrTop_st, hfrTop_w, hfrTop_p, hfrTop_sz,
    hfrTop_r, hfrTop_br, hfrTop_se, hsTopSz, hsTopKeep, hfrTopKeep, hfrTopTopics, hafterSigLen, hafterAt⟩ :=
    eventEmitTopicsN_exec (S := S) (P := P) (regionLen := regionLen) (creations := creations) (I := I)
      (xsN := xsN) (cBase := c0) (rs := rs) (ses := #[(nvSpan, suspended, #[])]) (rest := rest) (w := wEnc)
      hfl h0 hrsz hrsGet hloc hmTN (fun s0 sr heq => by rw [hafterTopics] at heq; cases heq; intro hc; cases hc) hafterSigAt hlenTN.symm (by omega) (by omega)
      (by rw [hsSpan_sz]; omega) hmatchN hnNodupTop hwordsN
      hfrPre_b hfrPre_blk hfrPre_st hfrPre_w hfrPre_p hfrPre_sz hfrPre_r hfrPre_br hfrPre_se hfrPre_0
  -- Key cells preserved in sTop
  have hsTop_c0 : sTop.cells[c0]? = some (some (.agg #[.ptr eBuf.addr, .int 32, .int 32])) := by
    rw [hsTopKeep c0 (Or.inl (by omega))]; exact hsSpan_c0
  have hsTop_cSpan : sTop.cells[cSpan]? = some (some (.agg #[.ptr eBuf.addr, .int 32])) := by
    rw [hsTopKeep cSpan (Or.inr (by omega))]; exact hsSpan_cSpan
  have hsTop_eq_enc : ∀ id, id < s.cells.size → sTop.cells[id]? = sEnc.cells[id]? := by
    intro id hid
    have hlt1 : id < s1.cells.size := Nat.lt_of_lt_of_le hid (by omega)
    have hltEnc : id < sEnc.cells.size := Nat.lt_of_lt_of_le hlt1 hkeepEnc.1
    have hltBuf : id < sBuf.cells.size := by simp only [sBuf, Array.size_setIfInBounds]; exact hltEnc
    have hne0 : c0 ≠ id := Nat.ne_of_gt hid
    rw [hsTopKeep id (Or.inl (by omega))]
    simp only [sSpan]
    rw [Array.getElem?_push_lt hltBuf, ← Array.getElem?_eq_getElem hltBuf]
    simp only [sBuf, Array.getElem?_setIfInBounds, hne0, ↓reduceIte]
  have hrelSl_top : StRel G' sTop wEnc stSl := by
    refine hrelSl.cellsAgree fun eo heo => ?_
    exact hsTop_eq_enc eo.cell (hobjsLt eo (by rwa [← hGobjs]))
  have hckFinal : CellsKeep s.cells.size s sTop G G' := by
    have hszFinal : s.cells.size ≤ sTop.cells.size := by rw [hsTopSz, hsSpan_sz]; omega
    have hkeepEnc' : CellsKeep s.cells.size s1 sEnc G G' :=
      ⟨Nat.le_trans (by omega) hkeepEnc.1,
       fun id hid hno => hkeepEnc.2.1 id (Nat.lt_of_lt_of_le hid (by omega)) hno,
       fun e he hlt => hkeepEnc.2.2.1 e he (Nat.lt_of_lt_of_le hlt (by omega)),
       fun id hid x hx => hkeepEnc.2.2.2 id (Nat.lt_of_lt_of_le hid (by omega)) x hx⟩
    have hck12 := hkeep1.trans hkeepEnc' rfl
    refine ⟨hszFinal, fun id hid hno => by rw [hsTop_eq_enc id hid]; exact hck12.2.1 id hid hno,
      hck12.2.2.1, fun id hid x hx => by obtain ⟨x', hx'⟩ := hck12.2.2.2 id hid x hx; exact ⟨x', by rw [hsTop_eq_enc id hid]; exact hx'⟩⟩
  -- Build full topic word list and evaluate U call logU arguments
  let topics : List Nat := optToList sigTopic? ++ idxWords
  obtain ⟨htopicsLen, hlogArgsU⟩ := evalTopicOpsU hsigU hidxLen
    (fun i hi => by obtain ⟨w, hw, _, he⟩ := hidxAt i hi; exact ⟨w, hw, he⟩) hlSl_Log
  have htopicsLt : ∀ t ∈ topics, t < 2 ^ 256 := by
    intro t ht
    rcases List.mem_append.mp ht with ht1 | ht2
    · cases hsigE : sigTopic? with
      | none => rw [hsigE] at ht1; cases ht1
      | some sig =>
        rw [hsigE] at ht1; simp only [optToList, List.mem_singleton] at ht1
        subst ht1; exact hsigLt t hsigE
    · exact hidxLt t ht2
  -- N step afterTopics[0]: nvSl = makeView (capabilityTarget nvSpan) .read
  have hstmtTop := hfrTop_st
  have hplSlEq : plSl = ⟨.capabilityTarget nvSpan, #[], plSl.ty⟩ := by cases plSl; dsimp only at hplSlB hplSlP; subst hplSlB; subst hplSlP; rfl
  have hspanNotTop : nvSpan ∉ nTopics.flatMap (fun (_, vT, _, vF, vMv) => [vF, vMv, vT]) := by
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or] at hnNodup
    exact hnNodup.1.2
  have hfrTop_span : frTop.env[nvSpan]? = some (some (.ref (.cell cSpan []))) := by
    rw [hfrTopKeep nvSpan hspanNotTop]; exact hfrPre_span
  have hfrTop_1 : frTop.env[1]? = some (some (.ref evmRef)) := by
    have h1NotTop : 1 ∉ nTopics.flatMap (fun (_, vT, _, vF, vMv) => [vF, vMv, vT]) := by
      intro hmem
      obtain ⟨nt, hnt, h1in⟩ := List.mem_flatMap.mp hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hnt
      have hiU : i < uTopics.length := by omega
      have hzip : (uTopics[i], nTopics[i]) ∈ uTopics.zip nTopics := by
        rw [List.mem_iff_getElem]; exact ⟨i, by rw [List.length_zip]; omega, by simp⟩
      have hm := (List.all_eq_true.mp hmatchN) _ hzip
      generalize huEq : uTopics[i] = ut at hm
      generalize hntEq : nTopics[i] = nt at hm h1in
      rcases ut with ⟨_, _, _, _⟩
      rcases nt with ⟨_, vT, _, vF, vMv⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hvTge⟩, hvFge⟩, hvMvge⟩, _⟩ := hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1in
      rcases h1in with rfl | rfl | rfl <;> exact absurd (Nat.lt_of_lt_of_le (by decide : 1 < 2) (by assumption)) (Nat.lt_irrefl 1)
    rw [hfrTopKeep 1 h1NotTop]; exact hfrPre_1
  have hviSpan : ∃ viSpan, body.values[nvSpan]? = some viSpan ∧ isCapTy P viSpan.ty = true := by
    cases hv : body.values[nvSpan]? with
    | none => simp [hv] at hspanCap
    | some vi => rw [hv] at hspanCap; exact ⟨vi, rfl, hspanCap⟩
  obtain ⟨viSpan, hviSpan, hviSpanCap⟩ := hviSpan
  have hatSl : AtStmt frTop nb0 ⟨sidSl, .define nvSl (.makeView ⟨.capabilityTarget nvSpan, #[], plSl.ty⟩ .read)⟩ :=
    ⟨by rw [hfrTop_b]; exact hfl, by rw [hfrTop_b, hfrTop_blk]; exact h0,
     by rw [hfrTop_st]; have h := hafterAt 0 (by rw [hafterTopics]; simp); rw [hafterTopics, hplSlEq] at h; exact h,
     hfrTop_w⟩
  have hcapInfo : ∃ cinfo ck innerTy, P.types[viSpan.ty]? = some cinfo ∧ cinfo.kind = .capability ck innerTy := by
    unfold isCapTy at hviSpanCap
    cases hti : P.types[viSpan.ty]? with
    | none => simp [hti] at hviSpanCap
    | some ti =>
      rw [hti] at hviSpanCap; dsimp only at hviSpanCap
      cases htk : ti.kind with
      | capability ck inner => exact ⟨ti, ck, inner, rfl, htk⟩
      | _ => rw [htk] at hviSpanCap; cases hviSpanCap
  obtain ⟨cinfo, ck, innerTy, hcinfo, hck⟩ := hcapInfo
  have hstSl := steps_makeView_capTarget (P := P) (host := specHost regionLen creations) (I := I)
    (rest := rest) (s := sTop) (w := wEnc) hatSl (by rw [hfrTop_b]; exact hviSpan) hcinfo hck hfrTop_span
    (by rw [hfrTop_sz]; exact hvSlLt)
  obtain ⟨frSl, hfrSl⟩ : ∃ x, x = (frTop.setVal nvSl (.ref (.cell cSpan []))).succ := ⟨_, rfl⟩
  obtain ⟨hfrSl_b, hfrSl_blk, hfrSl_st, hfrSl_w, hfrSl_p, hfrSl_sz, hfrSl_r, hfrSl_br, hfrSl_se⟩ :=
    ev_stepVal_meta hfrSl hfrTop_b hfrTop_blk hfrTop_st hfrTop_p hfrTop_sz hfrTop_r hrsz hfrTop_br hfrTop_se hloc
  rw [← hfrSl] at hstSl
  -- Evaluate N call logN arguments at frSl
  let logArgsNVal : Array Value :=
    #[.ref evmRef, .ref (.cell cSpan [])] ++ (topics.map (fun t : Nat => Value.int (Int.ofNat t))).toArray
  have hlogArgsNEval : logArgsN.mapM (fun o => frSl.value o.value) =
      (pure logArgsNVal : InterpM Fe.EVM.Env World (Array Value)) := by
    have hfrSl_1 : frSl.env[1]? = some (some (.ref evmRef)) := by
      rw [hfrSl, succ_env, setVal_env_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide) hvSlGe))]; exact hfrTop_1
    have hfrSl_sl : frSl.env[nvSl]? = some (some (.ref (.cell cSpan []))) := by
      rw [hfrSl, succ_env, setVal_env_self (by rw [hfrTop_sz]; exact hvSlLt)]
    have hfrSl_sig : ∀ sig nvSig, sigTopic? = some sig → sigValN? = some nvSig →
        frSl.env[nvSig]? = some (some (.int sig)) := by
      intro sig nvSig hs1 hs2
      have hsigNotTop : nvSig ∉ nTopics.flatMap (fun (_, vT, _, vF, vMv) => [vF, vMv, vT]) := by
        rw [hs2] at hnNodup
        simp only [List.nodup_cons, List.cons_append, List.nil_append, List.mem_cons, not_or] at hnNodup
        exact hnNodup.2.1
      rw [hfrSl, succ_env, setVal_env_ne (hvSlNeSig nvSig hs2).symm, hfrTopKeep nvSig hsigNotTop]
      exact hfrPre_sig sig nvSig hs1 hs2
    have hfrSl_top : ∀ i (hi : i < nTopics.length),
        frSl.env[nTopics[i].2.1]? = some (some (.int (idxWords[i]'(by omega)))) := by
      intro i hi
      have hne : nTopics[i].2.1 ≠ nvSl := by
        intro heq
        have hmem : nvSl ∈ nTopics.map (fun (_, vT, _, _, _) => vT) :=
          List.mem_map.mpr ⟨nTopics[i], List.getElem_mem hi, heq⟩
        have hct : (nTopics.map (fun (_, vT, _, _, _) => vT)).contains nvSl = true :=
          List.contains_iff_mem.mpr hmem
        rw [hct] at hvSlNotTop; cases hvSlNotTop
      rw [hfrSl, succ_env, setVal_env_ne hne]
      obtain ⟨wv, hwvEq, hfrT⟩ := hfrTopTopics i hi
      have hwv : idxWords[i]'(by omega) = wv := by
        rw [List.getElem?_eq_getElem (by omega)] at hwvEq; exact Option.some.inj hwvEq
      rw [hwv]; exact hfrT
    have hlist : logArgsN.toList.mapM (fun o => frSl.value o.value) =
        (pure ([.ref evmRef, .ref (.cell cSpan [])] ++ topics.map (fun t : Nat => Value.int (Int.ofNat t))) :
          InterpM Fe.EVM.Env World (List Value)) := by
      cases hl : logArgsN.toList with
      | nil => rw [hl] at hlogArgsN; simp at hlogArgsN
      | cons o0 oR =>
        cases oR with
        | nil => rw [hl] at hlogArgsN; simp at hlogArgsN
        | cons o1 oTops =>
          rw [hl] at hlogArgsN; simp only [List.map_cons, List.cons.injEq] at hlogArgsN
          obtain ⟨ho0, ho1, hoTops⟩ := hlogArgsN
          have hidxMapN : ∀ (os : List Fe.IR.Operand),
              os.map (·.value) = nTopics.map (fun (_, vT, _, _, _) => vT) →
              os.mapM (fun o => frSl.value o.value) =
                (pure (idxWords.map (fun t : Nat => Value.int (Int.ofNat t))) : InterpM Fe.EVM.Env World (List Value)) := by
            intro os hos
            have hlenOs : os.length = nTopics.length := by
              have := congrArg List.length hos; simpa using this
            have htake : ∀ n ≤ nTopics.length,
                (os.take n).mapM (fun o => frSl.value o.value) =
                  (pure ((idxWords.map (fun t : Nat => Value.int (Int.ofNat t))).take n) :
                    InterpM Fe.EVM.Env World (List Value)) := by
              intro n hn; induction n with
              | zero => simp
              | succ m ih =>
                have hmN : m < nTopics.length := by omega
                have hmOs : m < os.length := by omega
                have hmW : m < idxWords.length := by omega
                rw [List.take_succ_eq_append_getElem hmOs, List.mapM_append, ih (by omega),
                    List.take_succ_eq_append_getElem (by simp; exact hmW)]
                have hvm : os[m].value = nTopics[m].2.1 := by
                  have hget := congrArg (·[m]?) hos
                  rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hmOs,
                      List.getElem?_eq_getElem hmN] at hget
                  simpa using hget
                simp [List.mapM_cons, List.mapM_nil, Frame.value, hvm, hfrSl_top m hmN]
            have hf := htake nTopics.length (Nat.le_refl _)
            have h1 : os.take nTopics.length = os := by rw [← hlenOs, List.take_length]
            have h2 : (idxWords.map (fun t : Nat => Value.int (Int.ofNat t))).take nTopics.length =
                idxWords.map (fun t : Nat => Value.int (Int.ofNat t)) := by
              have : (idxWords.map (fun t : Nat => Value.int (Int.ofNat t))).length = nTopics.length := by
                simp [hidxLen, hlenTN]
              rw [← this, List.take_length]
            rwa [h1, h2] at hf
          have htopMapN : oTops.mapM (fun o => frSl.value o.value) =
              (pure (topics.map (fun t : Nat => Value.int (Int.ofNat t))) : InterpM Fe.EVM.Env World (List Value)) := by
            cases hsigT : sigTopic? with
            | none =>
              rw [hsigT] at hsigSame
              have hsigN : sigValN? = none := by
                cases h : sigValN? with
                | none => rfl
                | some _ => rw [h] at hsigSame; cases hsigSame
              rw [hsigN] at hoTops; simp only [List.nil_append] at hoTops
              simpa [topics, optToList, hsigT] using hidxMapN oTops hoTops
            | some sig =>
              rw [hsigT] at hsigSame
              cases hsigN : sigValN? with
              | none => rw [hsigN] at hsigSame; cases hsigSame
              | some nvSig =>
                rw [hsigN] at hoTops; simp only [List.cons_append, List.nil_append] at hoTops
                cases oTops with
                | nil => simp at hoTops
                | cons oSig oRest =>
                  simp only [List.map_cons, List.cons.injEq] at hoTops
                  obtain ⟨hoSig, hoRest⟩ := hoTops
                  simp only [List.mapM_cons, Frame.value, hoSig, hfrSl_sig sig nvSig hsigT hsigN,
                    pure_bind, topics, optToList, hsigT, List.cons_append, List.nil_append, List.map_cons]
                  have hm := hidxMapN oRest hoRest
                  simp only [Frame.value] at hm
                  rw [hm]; simp
          simp only [List.mapM_cons, Frame.value, ho0, ho1, hfrSl_1, hfrSl_sl, pure_bind]
          simp only [Frame.value] at htopMapN
          rw [htopMapN]; simp
    rw [Array.mapM_eq_mapM_toList, hlist]; simp [logArgsNVal]
  have hlogBodySome : (nBodyOf P logN).isSome = true := by
    unfold logKOk at hlogOk
    cases hbi : logBuiltinOf topicOpsU.length with
    | none => simp [hbi] at hlogOk
    | some _ =>
      rw [hbi] at hlogOk
      cases hbn : bodyOf P logN with
      | none => simp [hbn] at hlogOk
      | some _ => change nBodyOf P _ = some _ at hbn; simp [hbn]
  have hatLog : AtStmt frSl nb0 ⟨sidLog, .define nvLog (.call spLog logN logArgsN #[])⟩ :=
    ⟨by rw [hfrSl_b]; exact hfl, by rw [hfrSl_b, hfrSl_blk]; exact h0,
     by rw [hfrSl_st]; have h := hafterAt 1 (by rw [hafterTopics]; simp); rw [hafterTopics] at h; simpa using h,
     hfrSl_w⟩
  -- Case split on U call `logU` and `I.perm`
  have hstepsToLog : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨frSl :: rest⟩ sTop wEnc :=
    Steps.trans hstepsPre (Steps.trans hstepsTop hstSl)
  rcases hbody_call_step hboLog hlogArgsU with
    ⟨valsLog, stAfterLog, envAfterLog, hcallLog, hbvLog, hboAfterLog⟩ | ⟨outLog, hcallLog, hboHaltLog⟩
  · -- U call logU returned: must be I.perm = true!
    obtain ⟨hlogPermT, hlogPermF⟩ := logK_sound (regionLen := regionLen) (creations := creations) (I := I)
      hlogOk hrelSl_top heBufG' hbeBuf helenBuf hwr32 hobjSl hwr0 hld0 hwr1 hld1
      hsTop_cSpan hprEvm htopicsLen htopicsLt hcallLog
    cases hperm : I.perm with
    | false =>
      obtain ⟨hretHalt, _⟩ := hlogPermF hperm
      cases hretHalt
    | true =>
      obtain ⟨hoLogRet, hrelAfterLog, hretLogN⟩ := hlogPermT hperm
      cases hoLogRet
      cases hbvLog
      have hboLogNil := hbody_nil_eq hboAfterLog; subst hboLogNil
      let logEntry : LogEntry := ⟨I.codeOwner, (topics.map UInt256.ofNat).toArray, wEnc.memory.readWithPadding eBuf.addr 32⟩
      have hoFin : o = .ret [] { stSl with world := { stSl.world with logs := stSl.world.logs.push logEntry } } := by
        rcases hcont2 with ⟨_, ht', hnext⟩ | ⟨_, ht', _⟩ | ⟨_, ht', _⟩
        · rw [ht2] at ht'; simp only [stepTerm, TRes.goto.injEq] at ht'; subst ht'
          exact reachesEmptyRet_exec hreach hnext
        · rw [ht2] at ht'; simp [stepTerm] at ht'
        · rw [ht2] at ht'; simp [stepTerm] at ht'
      let wFin : World := { wEnc with logs := wEnc.logs.push logEntry }
      -- N step logN
      have hstLog := steps_call_body_define (rest := rest) hatLog hlogArgsNEval hlogBodySome
        (by rw [hfrSl_sz]; exact hvLogLt) hfrSl_p (hretLogN _)
      obtain ⟨frLog, hfrLog⟩ : ∃ x, x = (frSl.setVal nvLog unitValue).succ := ⟨_, rfl⟩
      obtain ⟨hfrLog_b, hfrLog_blk, hfrLog_st, hfrLog_w, hfrLog_p, hfrLog_sz, hfrLog_r, hfrLog_br, hfrLog_se⟩ :=
        ev_stepVal_meta hfrLog hfrSl_b hfrSl_blk hfrSl_st hfrSl_p hfrSl_sz hfrSl_r hrsz hfrSl_br hfrSl_se hloc
      rw [← hfrLog] at hstLog
      -- N step end nvSpan
      have hatEnd : AtStmt frLog nb0 ⟨sidEnd, .end nvSpan⟩ :=
        ⟨by rw [hfrLog_b]; exact hfl, by rw [hfrLog_b, hfrLog_blk]; exact h0,
         by rw [hfrLog_st]; have h := hafterAt 2 (by rw [hafterTopics]; simp); rw [hafterTopics, hnvEnd] at h; simpa using h,
         hfrLog_w⟩
      have hstEnd := steps_end_session (P := P) (host := specHost regionLen creations) (I := I)
        (rest := rest) (s := sTop) (w := wFin) hatEnd hfrLog_se
        (hslideSpan { frLog with sessions := #[], pending := some ⟨.slide, #[]⟩ } sTop wFin rest rfl
          (by rw [hfrLog_b]; exact hfl)
          ⟨nb0, ⟨sidEnd, .end nvSpan⟩, by rw [hfrLog_b, hfrLog_blk]; exact h0,
           by rw [hfrLog_st]; have h := hafterAt 2 (by rw [hafterTopics]; simp); rw [hafterTopics, hnvEnd] at h; simpa using h⟩)
      obtain ⟨frEnd, hfrEnd⟩ : ∃ x, x = { frLog with sessions := #[], pending := none, work := [] }.succ := ⟨_, rfl⟩
      have hfrEnd_meta : frEnd.body = body ∧ frEnd.block = 0 ∧ frEnd.stmt = stmtPre + 4 * nTopics.length + 3 ∧
          frEnd.work = [] ∧ frEnd.pending = none ∧ frEnd.env.size = body.values.size ∧
          frEnd.roots = rs ∧ frEnd.borrows = #[] ∧ frEnd.sessions = #[] := by
        rw [hfrEnd]; exact ⟨hfrLog_b, hfrLog_blk, by simp [hfrLog_st], rfl, rfl, hfrLog_sz, hfrLog_r, hfrLog_br, rfl⟩
      obtain ⟨hfrEnd_b, hfrEnd_blk, hfrEnd_st, hfrEnd_w, hfrEnd_p, hfrEnd_sz, hfrEnd_r, hfrEnd_br, hfrEnd_se⟩ := hfrEnd_meta
      rw [← hfrEnd] at hstEnd
      -- N step drop root 0 (MemBuffer)
      have hplDropEq : plDrop = ⟨.root 0, #[], rt0.ty⟩ := by cases plDrop; dsimp only at hplDropB hplDropP hplDropTy; subst hplDropB; subst hplDropP; subst hplDropTy; rfl
      have hrt0Name : ∃ nm, rt0.kind = .localSlot nm := by
        have h1 := (Array.all_eq_true.mp hloc) 0 (by omega)
        have hrt0' : body.roots[0]'(by omega) = rt0 := by
          rw [Array.getElem?_eq_getElem (by omega)] at hrt0; exact Option.some.inj hrt0
        rw [hrt0'] at h1
        cases hk : rt0.kind with
        | localSlot nm => exact ⟨nm, rfl⟩
        | _ => rw [hk] at h1; cases h1
      obtain ⟨nm0, hrt0Kind⟩ := hrt0Name
      have hdropData : ∃ d dr, body.drops = some d ∧ d.drops.find? (·.statement == sidDrop) = some dr ∧
          dr.parts.toList = [⟨#[], #[]⟩] := by
        cases hd : body.drops with
        | none => rw [hd] at hdropOk; cases hdropOk
        | some d =>
          rw [hd] at hdropOk; simp only [Bool.and_eq_true] at hdropOk
          obtain ⟨_, hfd⟩ := hdropOk
          cases hdi : d.drops.find? (·.statement == sidDrop) with
          | none => rw [hdi] at hfd; cases hfd
          | some dr =>
            rw [hdi] at hfd
            have hparts : dr.parts.toList = [⟨#[], #[]⟩] := by
              cases hpl : dr.parts with | mk l =>
              cases l with
              | nil => simp [hpl] at hfd
              | cons p ps =>
                cases ps with
                | cons _ _ => simp [hpl] at hfd
                | nil =>
                  cases p with | mk pth flg =>
                  cases pth with | mk pl' =>
                  cases flg with | mk fl' =>
                  cases pl' with
                  | cons x xs =>
                    have h1 : instBEqDropPart.beq ⟨⟨x :: xs⟩, ⟨fl'⟩⟩ ⟨#[], #[]⟩ = true := by
                      simpa [hpl, BEq.beq, Array.isEqv, Array.isEqvAux] using hfd
                    change ((Array.mk (x :: xs) == #[]) && (Array.mk fl' == #[])) = true at h1
                    simp [BEq.beq, Array.isEqv] at h1
                  | nil =>
                    cases fl' with
                    | cons y ys =>
                      have h1 : instBEqDropPart.beq ⟨#[], ⟨y :: ys⟩⟩ ⟨#[], #[]⟩ = true := by
                        simpa [hpl, BEq.beq, Array.isEqv, Array.isEqvAux] using hfd
                      change (((#[] : Array DropStep) == #[]) && (Array.mk (y :: ys) == #[])) = true at h1
                      simp [BEq.beq, Array.isEqv] at h1
                    | nil => rfl
            exact ⟨d, dr, rfl, hdi, hparts⟩
      obtain ⟨d, dr, hdSome, hdrSome, hdrParts⟩ := hdropData
      have hbodyDropSome : (nBodyOf P gDropMb).isSome = true := by
        unfold Fe.Link2.memBufferDropNOk at hmbDropN; unfold nBodyOf
        cases hfD : P.funcs[gDropMb]? with
        | none => simp [hfD] at hmbDropN
        | some fnD =>
          rw [hfD] at hmbDropN; dsimp only at hmbDropN
          cases hkD : fnD.kind with
          | intrinsic _ _ _ _ => rw [hkD] at hmbDropN; cases hmbDropN
          | body _ _ _ _ _ => simp [hkD]
      have hatDrop : AtStmt frEnd nb0 ⟨sidDrop, .drop (.place ⟨.root 0, #[], rt0.ty⟩)⟩ :=
        ⟨by rw [hfrEnd_b]; exact hfl, by rw [hfrEnd_b, hfrEnd_blk]; exact h0,
         by rw [hfrEnd_st]; have h := hafterAt 3 (by rw [hafterTopics]; simp); rw [hafterTopics, hplDropEq] at h; simpa using h,
         hfrEnd_w⟩
      have hrs0 : rs[0]? = some (some (.cell c0 [])) := by
        simpa using hrsGet 0 (by omega)
      have hstDrop := steps_drop_root0_call (P := P) (regionLen := regionLen) (creations := creations) (I := I)
        (ti := mbInfo) (d := d) (dr := dr) (pt := ⟨#[], #[]⟩) (rt := rt0) (name := nm0) (c := c0) (gDrop := gDropMb)
        (val := .agg #[.ptr eBuf.addr, .int 32, .int 32]) (rest := rest) (s := sTop) (w := wFin)
        hatDrop (by rw [hfrEnd_b]; exact hdSome) hdrSome hdrParts rfl rfl
        (by rw [hfrEnd_b]; exact hrt0) hrt0Kind (by rw [hfrEnd_r]; exact hrs0)
        hmbInfo hmbGlue hgDrop hsTop_c0 hfrEnd_p hbodyDropSome
        (Fe.Link2.memBufferDropN_sound hmbDropN (by decide : 32 ≠ 0) (by decide : 32 < 2 ^ 256))
      let frFin := frEnd.succ
      have hnb0Len : nb0.statements.size = stmtPre + 4 * nTopics.length + 4 := by
        rw [hnb0PreLen, hafterSigLen, hafterTopics]; simp; omega
      constructor
      · intro vals hs' heq
        rw [hoFin] at heq; cases heq
        refine ⟨G', unitValue, sTop, wFin, hGle, by rw [hspent']; omega, hckFinal, ?_,
          by rw [hretErased]; trivial, hrelAfterLog⟩
        refine ⟨fr0, s1, w, frFin, hentN,
          Steps.trans hstepsToLog (Steps.trans hstLog (Steps.trans hstEnd hstDrop)), ?_⟩
        refine ⟨rfl, by simp [frFin, hfrEnd_se], by simp [frFin, hfrEnd_br],
          fun _ => by rw [applyFlags_eq (by simp [frFin, hfrEnd_b, hfl]) _]; rfl,
          nb0, none, by simp [frFin, hfrEnd_b, hfrEnd_blk, h0],
          by simp [frFin, hfrEnd_st, Array.getElem?_eq_none (by omega : nb0.statements.size ≤ stmtPre + 4 * nTopics.length + 4)],
          htmNb0, rfl⟩
      · intro out heq; rw [hoFin] at heq; cases heq
  · -- U call logU halted: must be I.perm = false (.static)!
    obtain ⟨hlogPermT, hlogPermF⟩ := logK_sound (regionLen := regionLen) (creations := creations) (I := I)
      hlogOk hrelSl_top heBufG' hbeBuf helenBuf hwr32 hobjSl hwr0 hld0 hwr1 hld1
      hsTop_cSpan hprEvm htopicsLen htopicsLt hcallLog
    cases hperm : I.perm with
    | true =>
      obtain ⟨hretOk, _⟩ := hlogPermT hperm
      cases hretOk
    | false =>
      obtain ⟨hoLogHalt, hexitLogN⟩ := hlogPermF hperm
      cases hoLogHalt
      subst hboHaltLog
      -- U block b2 halts with `.ends (.error .static)`
      have hoHalt : o = .halt (.ends (.error .static)) := hcont2
      obtain ⟨mE, sE, wE, hstepsE, hexitE⟩ :=
        steps_call_body_exit hatLog hlogArgsNEval hlogBodySome (hexitLogN _)
      constructor
      · intro vals hs' heq; rw [hoHalt] at heq; cases heq
      · intro out heq
        rw [hoHalt] at heq; cases heq
        exact ⟨.static, .inr ⟨fr0, s1, w, mE, sE, wE, hentN, Steps.trans hstepsToLog hstepsE, hexitE⟩,
          ⟨.static, rfl, .static⟩⟩

private theorem ite_none_eq_some_iff {α : Type} {p : Prop} [Decidable p] {t : Option α} {x : α} :
    ((if p then none else t) = some x) ↔ (¬ p ∧ t = some x) := by
  by_cases hp : p <;> simp [hp]

private theorem pb_eq_root {pb : PlaceBase} {k : Nat} (h : (pb == .root k) = true) : pb = .root k := by
  cases pb with
  | root j => have : (j == k) = true := h; rw [beq_iff_eq.mp this]
  | _ => cases h

private theorem pb_eq_cap {pb : PlaceBase} {v : ValueId} (h : (pb == .capabilityTarget v) = true) :
    pb = .capabilityTarget v := by
  cases pb with
  | capabilityTarget j => have : (j == v) = true := h; rw [beq_iff_eq.mp this]
  | _ => cases h

private theorem it_eq_val {t : InputTarget} {v : ValueId} (h : (t == .value v) = true) :
    t = .value v := by
  cases t with
  | value j => have : (j == v) = true := h; rw [beq_iff_eq.mp this]
  | _ => cases h

private theorem match_opt_bne_eq_true {o : Option ValueId} {v : ValueId}
    (h : (match o with | some vs => v != vs | none => true) = true) :
    ∀ vs, o = some vs → v ≠ vs := by
  intro vs ho; rw [ho] at h; exact bne_iff_ne.mp h

private theorem match_opt_not_ge {o : Option Nat} {n : Nat}
    (h : ¬ ((match o with | some sig => decide (sig ≥ n) | none => false) = true)) :
    ∀ sig, o = some sig → sig < n := by
  intro sig ho; rw [ho] at h; simp only [decide_eq_true_eq, not_le] at h; exact h

private theorem and13_eq_true {b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool}
    (h : (b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 && b11 && b12 && b13) = true) :
    b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true ∧
    b8 = true ∧ b9 = true ∧ b10 = true ∧ b11 = true ∧ b12 = true ∧ b13 = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.2,
    h.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2,
    h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩



private theorem match_jump_eq_some {α : Type} {tm : HTerm} {k : Nat → Option α} {x : α}
    (h : (match tm with | .base (.jump bid) => k bid | _ => none) = some x) :
    ∃ bid, tm = .base (.jump bid) ∧ k bid = some x := by
  split at h
  · exact ⟨_, rfl, h⟩
  · cases h

private theorem match_params1_eq_some {α : Type} {ps : List (Nat × Fe.Sonatina.Ty)}
    {k : Nat → String → Option α} {x : α}
    (h : (match ps with | [(v0, .struct sn)] => k v0 sn | _ => none) = some x) :
    ∃ v0 sn, ps = [(v0, .struct sn)] ∧ k v0 sn = some x := by
  split at h
  · exact ⟨_, _, rfl, h⟩
  · cases h

private theorem match_b0_eq_some {α : Type} {bd : List HStmt}
    {k : Nat → String → String → Option α} {x : α}
    (h : (match bd with
      | [⟨[(vSlice, .objRef (.struct slName))], .objAlloc (.struct slName2)⟩] => k vSlice slName slName2
      | _ => none) = some x) :
    ∃ vSlice slName slName2, bd = [⟨[(vSlice, .objRef (.struct slName))], .objAlloc (.struct slName2)⟩] ∧
      k vSlice slName slName2 = some x := by
  split at h
  · exact ⟨_, _, _, rfl, h⟩
  · cases h

private theorem match_b1_eq_some {α : Type} {bd : List HStmt}
    {k : Nat → Fe.Sonatina.Ty → Nat → Nat → Nat → String → String → Nat → Nat → String → String → Nat → Option α} {x : α}
    (h : (match bd with
      | [⟨[(vD, tyD)], .extractConst (.var a0d) dFieldU⟩,
         ⟨[(vTup, .struct snTup)], .aggMake (.struct snTup2) [.op (.var vD')]⟩,
         ⟨[(vBuf, .struct snBuf)], .base (.call encU [.var vTup'])⟩] =>
        k vD tyD a0d dFieldU vTup snTup snTup2 vD' vBuf snBuf encU vTup'
      | _ => none) = some x) :
    ∃ vD tyD a0d dFieldU vTup snTup snTup2 vD' vBuf snBuf encU vTup',
      bd = [⟨[(vD, tyD)], .extractConst (.var a0d) dFieldU⟩,
            ⟨[(vTup, .struct snTup)], .aggMake (.struct snTup2) [.op (.var vD')]⟩,
            ⟨[(vBuf, .struct snBuf)], .base (.call encU [.var vTup'])⟩] ∧
      k vD tyD a0d dFieldU vTup snTup snTup2 vD' vBuf snBuf encU vTup' = some x := by
  split at h
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, h⟩
  · cases h

private theorem match_b3_eq_some {α : Type} {bd : List HStmt}
    {k : Nat → Nat → Nat → Nat → Option α} {x : α}
    (h : (match bd with
      | [⟨[(vBPtr, .int 256)], .extractConst (.var vBuf1) 0⟩,
         ⟨[(vBLen, .int 256)], .extractConst (.var vBuf2) 1⟩] =>
        k vBPtr vBuf1 vBLen vBuf2
      | _ => none) = some x) :
    ∃ vBPtr vBuf1 vBLen vBuf2,
      bd = [⟨[(vBPtr, .int 256)], .extractConst (.var vBuf1) 0⟩,
            ⟨[(vBLen, .int 256)], .extractConst (.var vBuf2) 1⟩] ∧
      k vBPtr vBuf1 vBLen vBuf2 = some x := by
  split at h
  · exact ⟨_, _, _, _, rfl, h⟩
  · cases h

private theorem match_b5_eq_some {α : Type} {bd : List HStmt}
    {k : Nat → String → String → Nat → Nat → String → Nat → Nat → Option α} {x : α}
    (h : (match bd with
      | [⟨[(vSlVal, .struct slName3)], .aggMake (.struct slName4) [.op (.var vBPtr'), .op (.var vBLen')]⟩,
         ⟨[], .objStore (.struct slName5) (.var vSlice1) (.var vSlVal')⟩] =>
        k vSlVal slName3 slName4 vBPtr' vBLen' slName5 vSlice1 vSlVal'
      | _ => none) = some x) :
    ∃ vSlVal slName3 slName4 vBPtr' vBLen' slName5 vSlice1 vSlVal',
      bd = [⟨[(vSlVal, .struct slName3)], .aggMake (.struct slName4) [.op (.var vBPtr'), .op (.var vBLen')]⟩,
            ⟨[], .objStore (.struct slName5) (.var vSlice1) (.var vSlVal')⟩] ∧
      k vSlVal slName3 slName4 vBPtr' vBLen' slName5 vSlice1 vSlVal' = some x := by
  split at h
  · exact ⟨_, _, _, _, _, _, _, _, rfl, h⟩
  · cases h

private theorem match_lastCall_eq_some {α : Type} {st : HStmt}
    {k : String → Nat → List Fe.Sonatina.Operand → Option α} {x : α}
    (h : (match st with
      | ⟨[], .base (.call logU (.var vSlice2 :: topicOpsU))⟩ => k logU vSlice2 topicOpsU
      | _ => none) = some x) :
    ∃ logU vSlice2 topicOpsU,
      st = ⟨[], .base (.call logU (.var vSlice2 :: topicOpsU))⟩ ∧
      k logU vSlice2 topicOpsU = some x := by
  split at h
  · exact ⟨_, _, _, rfl, h⟩
  · cases h

private theorem match_retNone_eq_some {α : Type} {tm : Fe.IR.Terminator} {k : Option α} {x : α}
    (h : (match tm with | .return none => k | _ => none) = some x) :
    tm = .return none ∧ k = some x := by
  split at h
  · exact ⟨rfl, h⟩
  · cases h

private theorem match_npre_eq_some {α : Type} {ss : List Statement}
    {k : Nat → ValueId → Fe.IR.Operand → Array Fe.IR.Step →
         Nat → ValueId → TypeId → Array Fe.IR.Operand →
         Nat → ValueId → String → FuncId → Array Fe.IR.Operand → Array Fe.IR.EffectArg →
         Nat → Fe.IR.Place → Fe.IR.Operand →
         Nat → ValueId → Fe.IR.Place →
         Nat → ValueId → String → FuncId → Array Fe.IR.Operand → Array Fe.IR.EffectArg →
         List Statement → Option α} {x : α}
    (h : (match ss with
      | ⟨sid0, .define nvD (.projectValue npvD pvPathD)⟩ ::
        ⟨sid1, .define nvTup (.aggregateMake tyTup tupFields)⟩ ::
        ⟨sid2, .define nvBuf (.call spEnc encN argsEnc effsEnc)⟩ ::
        ⟨sid3, .store plR0 svBuf⟩ ::
        ⟨sid4, .define nvMv0 (.makeView plR0' .read)⟩ ::
        ⟨sid5, .define nvSpan (.call spSpan spanN argsSpan effsSpan)⟩ :: afterSpan =>
        k sid0 nvD npvD pvPathD sid1 nvTup tyTup tupFields sid2 nvBuf spEnc encN argsEnc effsEnc
          sid3 plR0 svBuf sid4 nvMv0 plR0' sid5 nvSpan spSpan spanN argsSpan effsSpan afterSpan
      | _ => none) = some x) :
    ∃ sid0 nvD npvD pvPathD sid1 nvTup tyTup tupFields sid2 nvBuf spEnc encN argsEnc effsEnc
      sid3 plR0 svBuf sid4 nvMv0 plR0' sid5 nvSpan spSpan spanN argsSpan effsSpan afterSpan,
      ss =
        ⟨sid0, .define nvD (.projectValue npvD pvPathD)⟩ ::
        ⟨sid1, .define nvTup (.aggregateMake tyTup tupFields)⟩ ::
        ⟨sid2, .define nvBuf (.call spEnc encN argsEnc effsEnc)⟩ ::
        ⟨sid3, .store plR0 svBuf⟩ ::
        ⟨sid4, .define nvMv0 (.makeView plR0' .read)⟩ ::
        ⟨sid5, .define nvSpan (.call spSpan spanN argsSpan effsSpan)⟩ :: afterSpan ∧
      k sid0 nvD npvD pvPathD sid1 nvTup tyTup tupFields sid2 nvBuf spEnc encN argsEnc effsEnc
        sid3 plR0 svBuf sid4 nvMv0 plR0' sid5 nvSpan spSpan spanN argsSpan effsSpan afterSpan = some x := by
  split at h
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, h⟩
  · cases h

private theorem match_ntail_eq_some {α : Type} {ss : List Statement}
    {k : Nat → ValueId → Fe.IR.Place →
         Nat → ValueId → String → FuncId → Array Fe.IR.Operand → Array Fe.IR.EffectArg →
         Nat → ValueId →
         Nat → Fe.IR.Place → Option α} {x : α}
    (h : (match ss with
      | [⟨sidSl, .define nvSl (.makeView plSl .read)⟩,
         ⟨sidLog, .define nvLog (.call spLog logN logArgsN logEffsN)⟩,
         ⟨sidEnd, .end nvEnd⟩,
         ⟨sidDrop, .drop (.place plDrop)⟩] =>
        k sidSl nvSl plSl sidLog nvLog spLog logN logArgsN logEffsN sidEnd nvEnd sidDrop plDrop
      | _ => none) = some x) :
    ∃ sidSl nvSl plSl sidLog nvLog spLog logN logArgsN logEffsN sidEnd nvEnd sidDrop plDrop,
      ss = [⟨sidSl, .define nvSl (.makeView plSl .read)⟩,
            ⟨sidLog, .define nvLog (.call spLog logN logArgsN logEffsN)⟩,
            ⟨sidEnd, .end nvEnd⟩,
            ⟨sidDrop, .drop (.place plDrop)⟩] ∧
      k sidSl nvSl plSl sidLog nvLog spLog logN logArgsN logEffsN sidEnd nvEnd sidDrop plDrop = some x := by
  split at h
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, h⟩
  · cases h

/-- Soundness of checked `<Event as std::evm::event::Event>::emit<Evm>` (`0..4` topics, `1` static-word
    ABI payload field, `32`-byte heap budget), for both `I.perm = true` and `I.perm = false`. -/
theorem eventEmit_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {B : Budgets} {r : FnRec} {fid : FuncId} {nparams : List Class} {unw : Bool}
    {G : W} {s : InterpState} {w : World} {hs : Fe.Sonatina.H.State}
    {args : Array Value} {effects : Array (Nat × Ref)}
    {vs : List Fe.Sonatina.H.Val} {o : FOut} {rest : List Frame}
    (hok : eventEmitRecOk P S.module B r = true)
    (horig : r.origin = .body fid nparams unw)
    (hbud : G.req0 + G.spent + budgetOf B r.symbol < heapBudget)
    (ha : ArgsRelB G s r args effects vs)
    (hec : ErasedCapsRel P r args)
    (hrel : StRel G s w hs)
    (hrun : ExecFunc S I r.symbol vs hs o) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out →
      ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
        OutMatches out e) := by
  unfold eventEmitRecOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hbud32, harity⟩, hretErased⟩, hmatch⟩ := hok
  split at hmatch; swap; · cases hmatch
  rename_i evFields fid' nparams' unw' hpar horig'
  rw [horig] at horig'; cases horig'
  cases hev : Fe.Link2.Events.eventEmitOk P S.module r.symbol fid with
  | none => simp [hev] at hmatch
  | some spec =>
    rw [hev] at hmatch; simp only [Bool.and_eq_true] at hmatch
    obtain ⟨hdataCls, hidxCls⟩ := hmatch
    obtain ⟨hargsSz, hvsLen, hargAt, _⟩ := ha
    rw [harity] at hargsSz; rw [hpar] at hvsLen
    cases vs with
    | nil => simp at hvsLen
    | cons vEvU vsR =>
      cases vsR with
      | cons _ _ => simp at hvsLen
      | nil =>
        have hin0 := hargAt 0 ⟨.param 0, .agg evFields⟩ vEvU (by rw [hpar]; rfl) rfl
        simp only [InputRelB] at hin0
        obtain ⟨vEvN, ha0, hvrEv⟩ := hin0
        cases vEvN with
        | agg xsN =>
          cases vEvU with
          | agg hsU =>
            simp only [ValRel] at hvrEv
            have harg1Some : args[1]? = some args[1]! := by
              rw [Array.getElem?_eq_getElem (by omega), getElem!_pos args 1 (by omega)]
            have hargsEq : args = #[.agg xsN, args[1]!] := by
              have h0' : args[0]'(by omega) = .agg xsN := by
                rw [Array.getElem?_eq_getElem (by omega)] at ha0; exact Option.some.inj ha0
              have h1' : args[1]'(by omega) = args[1]! := (getElem!_pos args 1 (by omega)).symm
              apply Array.ext (by simp [hargsSz])
              intro i hi _; cases i with
              | zero => simpa using h0'
              | succ j => cases j with | zero => simpa using h1' | succ _ => omega
            rw [hargsEq]
            -- Unpack eventEmitOk
            unfold Fe.Link2.Events.eventEmitOk at hev
            cases hfU : S.module.func? r.symbol with
            | none => rw [hfU] at hev; cases hev
            | some f =>
              cases hbN : bodyOf P fid with
              | none => rw [hfU, hbN] at hev; cases hev
              | some b =>
                rw [hfU, hbN] at hev; dsimp only at hev
                obtain ⟨v0, snEv, hfp, hev⟩ := match_params1_eq_some hev
                cases hb0 : f.blocks.head? with
                | none => simp [hb0] at hev
                | some b0 =>
                  rw [hb0] at hev; dsimp only at hev
                  rw [ite_none_eq_some_iff] at hev; obtain ⟨hph0', hev⟩ := hev
                  have hph0 : b0.phis = [] := List.isEmpty_iff.mp (by simpa using hph0')
                  obtain ⟨vSlice, slName, slName2, hbd0, hev⟩ := match_b0_eq_some hev
                  rw [ite_none_eq_some_iff] at hev; obtain ⟨hslEq, hev⟩ := hev
                  simp only [bne_iff_ne, not_not] at hslEq; subst hslEq
                  rw [ite_none_eq_some_iff] at hev; obtain ⟨hslLookup, hev⟩ := hev
                  simp only [bne_iff_ne, not_not] at hslLookup
                  obtain ⟨bid1, ht0, hev⟩ := match_jump_eq_some hev
                  cases hb1 : f.block? bid1 with
                  | none => simp [hb1] at hev
                  | some b1 =>
                    rw [hb1] at hev; dsimp only at hev
                    rw [ite_none_eq_some_iff] at hev; obtain ⟨hph1', hev⟩ := hev
                    have hph1 : b1.phis = [] := List.isEmpty_iff.mp (by simpa using hph1')
                    obtain ⟨vD, tyD, a0d, dFieldU, vTup, snTup, snTup2, vD', vBuf, snBuf, encU, vTup', hbd1, hev⟩ := match_b1_eq_some hev
                    rw [ite_none_eq_some_iff] at hev; obtain ⟨hcondB1, hev⟩ := hev
                    simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcondB1
                    obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha0d, hvD'⟩, hvTup'⟩, hne_Buf_0⟩, hne_Buf_Sl⟩, hne_D_0⟩, hne_D_Sl⟩, hne_Tup_0⟩, hne_Tup_Sl⟩ := hcondB1
                    subst a0d; subst vD'; subst vTup'
                    obtain ⟨bid3, ht1, hev⟩ := match_jump_eq_some hev
                    cases hb3 : f.block? bid3 with
                    | none => simp [hb3] at hev
                    | some b3 =>
                      rw [hb3] at hev; dsimp only at hev
                      rw [ite_none_eq_some_iff] at hev; obtain ⟨hph3', hev⟩ := hev
                      have hph3 : b3.phis = [] := List.isEmpty_iff.mp (by simpa using hph3')
                      obtain ⟨vBPtr, vBuf1, vBLen, vBuf2, hbd3, hev⟩ := match_b3_eq_some hev
                      rw [ite_none_eq_some_iff] at hev; obtain ⟨hcondB3, hev⟩ := hev
                      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcondB3
                      obtain ⟨⟨⟨⟨⟨⟨⟨hvBuf1, hvBuf2⟩, hne_BP_Buf⟩, hne_BP_0⟩, hne_BP_Sl⟩, hne_BL_BP⟩, hne_BL_0⟩, hne_BL_Sl⟩ := hcondB3
                      subst vBuf1; subst vBuf2
                      obtain ⟨bid5, ht3, hev⟩ := match_jump_eq_some hev
                      cases hb5 : f.block? bid5 with
                      | none => simp [hb5] at hev
                      | some b5 =>
                        rw [hb5] at hev; dsimp only at hev
                        rw [ite_none_eq_some_iff] at hev; obtain ⟨hph5', hev⟩ := hev
                        have hph5 : b5.phis = [] := List.isEmpty_iff.mp (by simpa using hph5')
                        obtain ⟨vSlVal, slName3, slName4, vBPtr', vBLen', slName5, vSlice1, vSlVal', hbd5, hev⟩ := match_b5_eq_some hev
                        rw [ite_none_eq_some_iff] at hev; obtain ⟨hcondB5, hev⟩ := hev
                        simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcondB5
                        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsl3, hsl4⟩, hsl5⟩, hvBP'⟩, hvBL'⟩, hvSl1⟩, hvSlV'⟩, hne_SV_0⟩, hne_SV_Sl⟩ := hcondB5
                        subst slName3; subst slName4; subst slName5; subst vBPtr'; subst vBLen'; subst vSlice1; subst vSlVal'
                        obtain ⟨bid4, ht5, hev⟩ := match_jump_eq_some hev
                        cases hb4 : f.block? bid4 with
                        | none => simp [hb4] at hev
                        | some b4 =>
                          rw [hb4] at hev; dsimp only at hev
                          rw [ite_none_eq_some_iff] at hev; obtain ⟨hcondB4, hev⟩ := hev
                          simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, List.isEmpty_iff] at hcondB4
                          obtain ⟨hph4, hbd4⟩ := hcondB4
                          obtain ⟨bid2, ht4, hev⟩ := match_jump_eq_some hev
                          cases hb2 : f.block? bid2 with
                          | none => simp [hb2] at hev
                          | some b2 =>
                            rw [hb2] at hev; dsimp only at hev
                            rw [ite_none_eq_some_iff] at hev; obtain ⟨hph2', hev⟩ := hev
                            have hph2 : b2.phis = [] := List.isEmpty_iff.mp (by simpa using hph2')
                            obtain ⟨bid7, ht2, hev⟩ := match_jump_eq_some hev
                            rw [ite_none_eq_some_iff] at hev; obtain ⟨hreach, hev⟩ := hev
                            simp only [Bool.not_eq_true, Bool.not_eq_false'] at hreach
                            cases hmTU : matchEmitTopicsU v0 b2.body with
                            | none => simp [hmTU] at hev
                            | some pTU =>
                              rcases pTU with ⟨uTopics, lastStmt⟩
                              rw [hmTU] at hev; dsimp only at hev
                              obtain ⟨logU, vSlice2, topicOpsU, hlastStmt, hev⟩ := match_lastCall_eq_some hev
                              rw [ite_none_eq_some_iff] at hev; obtain ⟨hvSl2, hev⟩ := hev
                              simp only [bne_iff_ne, not_not] at hvSl2; subst vSlice2
                              rw [ite_none_eq_some_iff] at hev; obtain ⟨hkLe4, hev⟩ := hev
                              rw [ite_none_eq_some_iff] at hev; obtain ⟨hsigBound, hev⟩ := hev
                              rw [ite_none_eq_some_iff] at hev; obtain ⟨hidxOpsU, hev⟩ := hev
                              simp only [bne_iff_ne, not_not] at hidxOpsU
                              rw [ite_none_eq_some_iff] at hev; obtain ⟨huNodup, hev⟩ := hev
                              simp only [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at huNodup
                              rw [ite_none_eq_some_iff] at hev; obtain ⟨hnBasic, hev⟩ := hev
                              simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hnBasic
                              obtain ⟨⟨⟨⟨⟨hent0, hpc⟩, _⟩, hinSz⟩, hnf⟩, hvSz⟩ := hnBasic
                              have hfl := simpleNoFlags_noFlags hnf
                              have h4 : ∃ in0 in1 vi0 vi1, b.inputs[0]? = some in0 ∧ b.inputs[1]? = some in1 ∧
                                  b.values[0]? = some vi0 ∧ b.values[1]? = some vi1 := by
                                cases h0 : b.inputs[0]? with
                                | none => rw [h0] at hev; cases hev
                                | some a0 =>
                                  cases h1 : b.inputs[1]? with
                                  | none => rw [h0, h1] at hev; cases hev
                                  | some a1 =>
                                    cases h2 : b.values[0]? with
                                    | none => rw [h0, h1, h2] at hev; cases hev
                                    | some a2 =>
                                      cases h3 : b.values[1]? with
                                      | none => rw [h0, h1, h2, h3] at hev; cases hev
                                      | some a3 => exact ⟨a0, a1, a2, a3, rfl, rfl, rfl, rfl⟩
                              obtain ⟨in0, in1, vi0, vi1, hin0, hin1, hvi0, hvi1⟩ := h4
                              rw [hin0, hin1, hvi0, hvi1] at hev; dsimp only at hev
                              rw [ite_none_eq_some_iff] at hev; obtain ⟨hInCond, hev⟩ := hev
                              simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at hInCond
                              obtain ⟨⟨⟨⟨⟨⟨⟨hi0k, hi0t'⟩, hi1k⟩, hi1t'⟩, hty0⟩, hty1⟩, hnc0'⟩, hc1⟩ := hInCond
                              have hi0t := it_eq_val hi0t'
                              have hi1t := it_eq_val hi1t'
                              have hnc0 : capTy P vi0.ty = false := by simpa using hnc0'
                              cases hnb0 : b.blocks[0]? with
                              | none => simp [hnb0] at hev
                              | some nb0 =>
                                rw [hnb0] at hev; dsimp only at hev
                                rw [ite_none_eq_some_iff] at hev; obtain ⟨_, hev⟩ := hev
                                obtain ⟨htmNb0, hev⟩ := match_retNone_eq_some hev
                                obtain ⟨sid0, nvD, npvD, pvPathD, sid1, nvTup, tyTup, tupFields, sid2, nvBuf, spEnc, encN, argsEnc, effsEnc,
                                  sid3, plR0, svBuf, sid4, nvMv0, plR0', sid5, nvSpan, spSpan, spanN, argsSpan, effsSpan, afterSpan, hstmtsPre, hev⟩ := match_npre_eq_some hev
                                rw [ite_none_eq_some_iff] at hev; obtain ⟨hPreCond, hev⟩ := hev
                                simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq,
                                  decide_eq_true_eq, Array.isEmpty_iff] at hPreCond
                                obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvDlt, hvTuplt⟩, hvBuflt⟩, hvMv0lt⟩, hvSpanlt⟩,
                                  hvDge⟩, hvTupge⟩, hvBufge⟩, hvMv0ge⟩, hvSpange⟩,
                                  hnpvD⟩, hprojD⟩, htupF⟩, hcaEnc⟩, hplR0b'⟩, hplR0p⟩, hsvBuf⟩,
                                  hplR0'b'⟩, hplR0'p⟩, hcaSpan⟩, hspanOk⟩ := hPreCond
                                have hplR0b := pb_eq_root hplR0b'
                                have hplR0'b := pb_eq_root hplR0'b'
                                have hpvDArr : pvPathD = #[.field dFieldU] := by
                                  unfold projFieldIs at hprojD
                                  cases hp : pvPathD.toList with
                                  | nil => simp [hp] at hprojD
                                  | cons st0 str =>
                                    cases str with
                                    | cons _ _ => simp [hp] at hprojD
                                    | nil =>
                                      have hst0 : instBEqStep.beq st0 (.field dFieldU) = true := by
                                        simpa [hp, BEq.beq, List.beq] using hprojD
                                      cases st0 with
                                      | field fi =>
                                        have hfi : (fi == dFieldU) = true := hst0
                                        rw [beq_iff_eq.mp hfi] at hp
                                        rw [← Array.toList_inj]; simpa using hp
                                      | _ => cases hst0
                                subst hpvDArr
                                rw [ite_none_eq_some_iff] at hev; obtain ⟨hsigSame, hev⟩ := hev
                                simp only [bne_iff_ne, not_not] at hsigSame
                                split at hev; · cases hev
                                rename_i nTopics afterTopics hmTN
                                rw [ite_none_eq_some_iff] at hev; obtain ⟨hlenTN, hev⟩ := hev
                                simp only [bne_iff_ne, not_not] at hlenTN
                                rw [ite_none_eq_some_iff] at hev; obtain ⟨hrtSz, hev⟩ := hev
                                simp only [bne_iff_ne, not_not] at hrtSz
                                rw [ite_none_eq_some_iff] at hev; obtain ⟨hloc, hev⟩ := hev
                                simp only [Bool.not_eq_true, Bool.not_eq_false'] at hloc
                                cases hrt0 : b.roots[0]? with
                                | none => simp [hrt0] at hev
                                | some rt0 =>
                                  rw [hrt0] at hev; dsimp only at hev
                                  cases hmbInfo : P.types[rt0.ty]? with
                                  | none => simp [hmbInfo] at hev
                                  | some mbInfo =>
                                    rw [hmbInfo] at hev; dsimp only at hev
                                    cases hgDrop : mbInfo.dropImpl with
                                    | none => simp [hgDrop] at hev
                                    | some gDropMb =>
                                      rw [hgDrop] at hev; dsimp only at hev
                                      rw [ite_none_eq_some_iff] at hev; obtain ⟨hdropMbOk, hev⟩ := hev
                                      simp only [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true] at hdropMbOk
                                      obtain ⟨hmbGlue, hmbDropN⟩ := hdropMbOk
                                      rw [ite_none_eq_some_iff] at hev; obtain ⟨hspanCap, hev⟩ := hev
                                      simp only [Bool.not_eq_true, Bool.not_eq_false'] at hspanCap
                                      rw [ite_none_eq_some_iff] at hev; obtain ⟨htopicsMatch, hev⟩ := hev
                                      simp only [Bool.not_eq_true, Bool.not_eq_false'] at htopicsMatch
                                      rw [ite_none_eq_some_iff] at hev; obtain ⟨hnNodup, hev⟩ := hev
                                      simp only [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at hnNodup
                                      obtain ⟨sidSl, nvSl, plSl, sidLog, nvLog, spLog, logN, logArgsN, logEffsN, sidEnd, nvEnd, sidDrop, plDrop, hafterTopics, hev⟩ := match_ntail_eq_some hev
                                      rw [ite_none_eq_some_iff] at hev; obtain ⟨htailCond, hev⟩ := hev
                                      have hTail : nvSl < b.values.size ∧ nvLog < b.values.size ∧ nvSl ≥ 2 ∧ nvSl ≠ nvSpan ∧
                                          logEffsN = #[] ∧ !(nTopics.map (fun (_, vT, _, _, _) => vT)).contains nvSl = true ∧
                                          (∀ vs, (match (match topicOpsU with | .imm 256 sig :: rest => (some sig, rest) | rest => (none, rest)).1, afterSpan with
                                            | some sig, ⟨_, .define nvSig (.const cSig)⟩ :: rest =>
                                              if nvSig < b.values.size && nvSig >= 2 && nvSig != nvSpan && sconstInt? P cSig == some sig then (some nvSig, rest) else (none, afterSpan)
                                            | _, rest => (none, rest)).1 = some vs → nvSl ≠ vs) ∧
                                          plSl.base = .capabilityTarget nvSpan ∧ plSl.path = #[] ∧
                                          nvEnd = nvSpan ∧ plDrop.base = .root 0 ∧ plDrop.path = #[] ∧ plDrop.ty = rt0.ty := by
                                        simp only [Bool.not_eq_true, Bool.not_eq_false'] at htailCond
                                        obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10, hb11, hb12, hb13⟩ := and13_eq_true htailCond
                                        exact ⟨of_decide_eq_true hb1, of_decide_eq_true hb2, of_decide_eq_true hb3,
                                          bne_iff_ne.mp hb4, Array.isEmpty_iff.mp hb5, hb6,
                                          match_opt_bne_eq_true hb7, pb_eq_cap hb8, Array.isEmpty_iff.mp hb9,
                                          beq_iff_eq.mp hb10, pb_eq_root hb11, Array.isEmpty_iff.mp hb12,
                                          beq_iff_eq.mp hb13⟩
                                      obtain ⟨hvSlLt, hvLogLt, hvSlGe, hvSlNeSpan, rfl, hvSlNotTop, hvSlNeSig,
                                        hplSlB, hplSlP, hnvEnd, hplDropB, hplDropP, hplDropTy⟩ := hTail
                                      rw [ite_none_eq_some_iff] at hev; obtain ⟨hdropOk, hev⟩ := hev
                                      simp only [Bool.not_eq_true, Bool.not_eq_false'] at hdropOk
                                      rw [ite_none_eq_some_iff] at hev; obtain ⟨hlogArgsN, hev⟩ := hev
                                      simp only [bne_iff_ne, not_not] at hlogArgsN
                                      rw [ite_none_eq_some_iff] at hev; obtain ⟨hencOk, hev⟩ := hev
                                      simp only [Bool.not_eq_true, Bool.not_eq_false'] at hencOk
                                      rw [ite_none_eq_some_iff] at hev; obtain ⟨hlogOk, hev⟩ := hev
                                      simp only [Bool.not_eq_true, Bool.not_eq_false'] at hlogOk
                                      simp only [Option.some.injEq] at hev
                                      subst hev
                                      -- Extract data field ScalarEncVal
                                      dsimp only at hdataCls hidxCls
                                      cases hdCls : fieldsAt evFields dFieldU with
                                      | none => rw [hdCls] at hdataCls; cases hdataCls
                                      | some dCls =>
                                        rw [hdCls] at hdataCls
                                        have hdSc : isScalarEncClass dCls = true := by
                                          simpa [Option.map_some] using hdataCls
                                        obtain ⟨vDN, vDU, hxsD, hhD, hvrD⟩ := fieldsRel_at hvrEv hdCls
                                        obtain ⟨word, hsc⟩ := valRel_scalarEnc hdSc hvrD
                                        -- Extract PlainErasedArg args[1]!
                                        have hpe1 : PlainErasedArg args[1]! := by
                                          apply hec 1 args[1]! _ harg1Some
                                          unfold isErasedCapParamP
                                          have hfuncSome : ∃ func ow pr dr res, P.funcs[fid]? = some func ∧
                                              func.kind = .body ow pr dr res b := by
                                            unfold bodyOf nBodyOf at hbN
                                            cases hfn : P.funcs[fid]? with
                                            | none => simp [hfn] at hbN
                                            | some fn =>
                                              rw [hfn] at hbN
                                              cases hfk : fn.kind with
                                              | intrinsic _ _ _ _ => simp [hfk] at hbN
                                              | body ow pr dr res b' =>
                                                simp only [hfk, Option.some.injEq] at hbN; subst hbN
                                                exact ⟨fn, ow, pr, dr, res, rfl, hfk⟩
                                          obtain ⟨func, ow, pr, dr, res, hfn, hfk⟩ := hfuncSome
                                          simp only [FnRec.func?, horig, Option.bind_some, hfn, hfk,
                                            isErasedCapParam, hpar, Bool.and_eq_true]
                                          refine ⟨rfl, ?_⟩
                                          rw [Array.any_eq_true]
                                          refine ⟨1, by omega, ?_⟩
                                          have hin1' : b.inputs[1]'(by omega) = in1 := by
                                            rw [Array.getElem?_eq_getElem (by omega)] at hin1
                                            exact Option.some.inj hin1
                                          rw [hin1', hi1t]
                                          have hi1p : ∃ sp1, in1.input = .param 1 sp1 false := by
                                            cases h : in1.input with
                                            | param idx sp sc =>
                                              rw [h] at hi1k
                                              cases idx with
                                              | zero => cases hi1k
                                              | succ m =>
                                                cases m with
                                                | zero => cases sc <;> first | exact ⟨sp, rfl⟩ | cases hi1k
                                                | succ _ => cases hi1k
                                            | effect _ => rw [h] at hi1k; cases hi1k
                                          obtain ⟨_, hsp1⟩ := hi1p
                                          rw [hsp1]
                                          simp only [beq_self_eq_true, Bool.true_and, hvi1, Option.bind_some]
                                          unfold capTy at hc1
                                          cases hti : P.types[vi1.ty]? with
                                          | none => simp [hti] at hty1
                                          | some ti => rw [hti] at hc1; cases hk : ti.kind <;> simp [hk] at hc1 ⊢
                                        -- Enter N frame
                                        have hinsEq : b.inputs = #[in0, in1] := by
                                          apply Array.ext (by simp [hinSz])
                                          intro i hi _
                                          cases i with
                                          | zero =>
                                            have := Array.getElem?_eq_getElem (xs := b.inputs) (i := 0) (by omega)
                                            rw [hin0] at this; exact Option.some.inj this.symm
                                          | succ j =>
                                            cases j with
                                            | zero =>
                                              have := Array.getElem?_eq_getElem (xs := b.inputs) (i := 1) (by omega)
                                              rw [hin1] at this; exact Option.some.inj this.symm
                                            | succ _ => omega
                                        obtain ⟨evmRef, s1, hprEvm, hkeep1_0, hs1Roots, hentN⟩ :=
                                          enterEventEmit (host := specHost regionLen creations) (I := I)
                                            (s := s) (w := w) (v0 := .agg xsN) (arg1 := args[1]!) (effects := effects)
                                            hbN hent0 hpc hvSz hinsEq hi0k hi0t hi1k hi1t
                                            hvi0 hvi1 hty0 hnc0 hty1 hc1 hloc hfl hpe1
                                        have hkeep1 : CellsKeep s.cells.size s s1 G G := hkeep1_0.weakenG G
                                        have hs1Sz : s.cells.size + b.roots.size ≤ s1.cells.size := by
                                          have hlast := hs1Roots (b.roots.size - 1) (by omega)
                                          have hlt := (Array.getElem?_eq_some_iff.mp hlast).1
                                          omega
                                        let rootsArr : Array (Option Ref) :=
                                          ((List.range b.roots.size).map (fun j => some (.cell (s.cells.size + j) []))).toArray
                                        let fr0 : Frame :=
                                          (({ func := fid, body := b, block := 0, stmt := 0,
                                              env := Array.replicate b.values.size none, roots := rootsArr,
                                              borrows := #[], pending := none, sessions := #[],
                                              flags := (b.drops.map (·.flags)).getD #[] } : Frame).setVal 0 (.agg xsN)).setVal 1 (.ref evmRef)
                                        have hfr0_b : fr0.body = b := rfl
                                        have hfr0_blk : fr0.block = 0 := rfl
                                        have hfr0_st : fr0.stmt = 0 := rfl
                                        have hfr0_w : fr0.work = [] := rfl
                                        have hfr0_p : fr0.pending = none := rfl
                                        have hfr0_sz : fr0.env.size = b.values.size := by simp [fr0, Frame.setVal]
                                        have hloc' : ∀ (i : Nat) (hi : i < b.roots.size),
                                            (match b.roots[i].kind with | .localSlot _ => true | .paramPlace _ => true | _ => false) = true := by
                                          intro i hi
                                          have h := (Array.all_eq_true.mp hloc) i hi
                                          cases hk : b.roots[i].kind <;> simp [hk] at h ⊢
                                        have hrootsSz : rootsArr.size = b.roots.size := by simp [rootsArr]
                                        let frBase : Frame :=
                                          { func := fid, body := b, block := 0, stmt := 0,
                                            env := Array.replicate b.values.size none, roots := rootsArr,
                                            borrows := #[], pending := none, sessions := #[],
                                            flags := (b.drops.map (·.flags)).getD #[] }
                                        have hfrBase1_r : (frBase.setVal 0 (.agg xsN)).roots = rootsArr :=
                                          setVal_roots_local (fr := frBase) hrootsSz hloc'
                                        have hfr0_r : fr0.roots = rootsArr := by
                                          change ((frBase.setVal 0 (.agg xsN)).setVal 1 (.ref evmRef)).roots = rootsArr
                                          rw [setVal_roots_local (by rw [hfrBase1_r]; exact hrootsSz) hloc', hfrBase1_r]
                                        have hfr0_br : fr0.borrows = #[] := rfl
                                        have hfr0_se : fr0.sessions = #[] := rfl
                                        have hfr0_0 : fr0.env[0]? = some (some (.agg xsN)) := by
                                          simp only [fr0]
                                          rw [setVal_env_ne (by decide : (0 : ValueId) ≠ 1),
                                              setVal_env_self (by rw [Array.size_replicate]; exact Nat.lt_of_lt_of_le (by decide) hvSz)]
                                        have hfr0_1 : fr0.env[1]? = some (some (.ref evmRef)) := by
                                          simp only [fr0]
                                          rw [setVal_env_self (by simp only [Frame.setVal, Array.size_setIfInBounds, Array.size_replicate]; exact Nat.lt_of_lt_of_le (by decide) hvSz)]
                                        have hrel_s1 : StRel G s1 w hs :=
                                          StRel.cellsPush hrel (fun id hid => hkeep1_0.2.1 id hid (by simp))
                                        have hbudU : hs.heapReq + 32 < heapBudget := by
                                          have := hrel.req; omega
                                        have hne_Sl_0 : vSlice ≠ v0 := by
                                          simp only [List.nodup_cons, List.mem_cons, not_or] at huNodup
                                          exact Ne.symm huNodup.1.1
                                        have hencBodySome : (nBodyOf P encN).isSome = true := by
                                          unfold encodeAbiPayloadOk at hencOk
                                          cases hbn : bodyOf P encN with
                                          | none => simp [hbn] at hencOk
                                          | some _ => change nBodyOf P _ = some _ at hbn; simp [hbn]
                                        let fr2Call : Frame :=
                                          { (((fr0.setVal nvD vDN).succ).setVal nvTup (.agg #[vDN])).succ with
                                            work := [], pending := some ⟨.define nvBuf, #[]⟩ }
                                        -- Run U prefix with exact caller frame `fr2Call :: rest`
                                        obtain ⟨slBlk, bBlk, eBuf, G', sEnc, wEnc, stSl, envB5,
                                          hl0_B5, hlSl_B5, heBufG', hbeBuf, helenBuf, hGle, hspent', hGobjs, _,
                                          hkeepEnc, hrelSl, hwr32, hobjSl, hwr0, hld0, hwr1, hld1, hretEnc, hblks2⟩ :=
                                          eventEmitU_prefix (regionLen := regionLen) (creations := creations)
                                            (restEnc := fr2Call :: rest) hfU hfp hb0 hph0 hbd0 ht0 hslLookup
                                            hb1 hph1 hbd1 ht1 hne_Sl_0 hne_Buf_0 hne_Buf_Sl hne_D_0 hne_D_Sl hne_Tup_0 hne_Tup_Sl
                                            hb3 hph3 hbd3 ht3 hne_BP_Buf hne_BP_0 hne_BP_Sl hne_BL_BP hne_BL_0 hne_BL_Sl
                                            hb5 hph5 hbd5 ht5 hne_SV_0 hne_SV_Sl hb4 hph4 hbd4 ht4
                                            hencOk hhD hsc hrel_s1 hbudU hrun
                                        -- Run N prefix
                                        have hsigLt : ∀ sig, (match topicOpsU with | .imm 256 sig :: rest => (some sig, rest) | rest => (none, rest)).1 = some sig → sig < 2 ^ 256 :=
                                          match_opt_not_ge hsigBound
                                        obtain ⟨rtSpan, suspended, frPre, stmtPre, hstepsPre,
                                          hfrPre_b, hfrPre_blk, hfrPre_st, hfrPre_w, hfrPre_p, hfrPre_sz,
                                          hfrPre_r, hfrPre_br, hfrPre_se, hfrPre_0, hfrPre_1, hfrPre_span,
                                          hfrPre_sig, _, _, _, _, hnb0PreLen, hafterSigAt, hslideSpan⟩ :=
                                          eventEmitN_prefix (P := P) (regionLen := regionLen) (creations := creations) (I := I)
                                            (encN := encN) (spanN := spanN) (addr := eBuf.addr)
                                            (sigTopic? := (match topicOpsU with | .imm 256 sig :: rest => (some sig, rest) | rest => (none, rest)).1)
                                            (sigValN? := (match (match topicOpsU with | .imm 256 sig :: rest => (some sig, rest) | rest => (none, rest)).1, afterSpan with
                                              | some sig, ⟨_, .define nvSig (.const cSig)⟩ :: rest =>
                                                if nvSig < b.values.size && nvSig >= 2 && nvSig != nvSpan && sconstInt? P cSig == some sig then (some nvSig, rest) else (none, afterSpan)
                                              | _, rest => (none, rest)).1)
                                            (afterSig := (match (match topicOpsU with | .imm 256 sig :: rest => (some sig, rest) | rest => (none, rest)).1, afterSpan with
                                              | some sig, ⟨_, .define nvSig (.const cSig)⟩ :: rest =>
                                                if nvSig < b.values.size && nvSig >= 2 && nvSig != nvSpan && sconstInt? P cSig == some sig then (some nvSig, rest) else (none, afterSpan)
                                              | _, rest => (none, rest)).2)
                                            hfl hnb0 hloc (by omega) hstmtsPre hfr0_b hfr0_blk hfr0_st hfr0_w hfr0_p
                                            hfr0_sz hfr0_r hfr0_br hfr0_se hfr0_0 hfr0_1 hs1Sz
                                            hvDlt hvTuplt hvBuflt hvMv0lt hvSpanlt hvDge hvTupge hvBufge hvMv0ge hvSpange
                                            hnpvD htupF hcaEnc hplR0b hplR0p hsvBuf hplR0'b hplR0'p hcaSpan
                                            hencBodySome hspanOk (by simpa using hxsD) hkeepEnc hretEnc rfl hsigSame hsigLt
                                        -- Finish via eventEmit_tail
                                        exact eventEmit_tail (S := S) (P := P) (regionLen := regionLen) (creations := creations)
                                          (I := I) (B := B) (r := r) (fid := fid) (logN := logN) (gDropMb := gDropMb)
                                          (evFields := evFields) (G := G) (G' := G') (s := s) (s1 := s1) (sEnc := sEnc)
                                          (w := w) (wEnc := wEnc) (stSl := stSl) (envB5 := envB5) (o := o)
                                          (slBlk := slBlk) (bBlk := bBlk) (eBuf := eBuf) (xsN := xsN) (hsU := hsU)
                                          (arg1 := args[1]!) (evmRef := evmRef) (effects := effects) (rest := rest)
                                          (fr0 := fr0) (frPre := frPre) (suspended := suspended) (rtSpan := rtSpan) (stmtPre := stmtPre)
                                          (fun eo heo => by obtain ⟨_, hx, _⟩ := hrel.objs.cell eo heo; exact (Array.getElem?_eq_some_iff.mp hx).1) hbud32 hretErased hvrEv hfl hnb0 htmNb0 hrtSz hloc hrt0 hmbInfo hmbGlue hgDrop hmbDropN
                                          hspanCap hdropOk hb2 hph2 ht2 hreach (by rw [← hlastStmt]; exact hmTU)
                                          (by rw [← hidxOpsU]; exact Prod.mk.eta.symm) hsigLt huNodup hmTN hlenTN hidxCls
                                          htopicsMatch hnNodup hafterTopics hvSlLt hvLogLt hvSlGe hvSlNeSpan hvSlNotTop
                                          hvSlNeSig hplSlB hplSlP hnvEnd hplDropB hplDropP hplDropTy hlogArgsN hlogOk
                                          hsigSame hprEvm hkeep1 hs1Sz hkeepEnc heBufG' hbeBuf helenBuf hGle hspent'
                                          hGobjs hrelSl hwr32 hobjSl hwr0 hld0 hwr1 hld1 hl0_B5 hlSl_B5 hblks2 hentN
                                          hstepsPre hfrPre_b hfrPre_blk hfrPre_st hfrPre_w hfrPre_p hfrPre_sz hfrPre_r
                                          hfrPre_br hfrPre_se hfrPre_0 hfrPre_1 hfrPre_span hfrPre_sig hnb0PreLen hafterSigAt hslideSpan
          | _ => simp [ValRel] at hvrEv
        | _ => simp [ValRel] at hvrEv

end Fe.Link2
