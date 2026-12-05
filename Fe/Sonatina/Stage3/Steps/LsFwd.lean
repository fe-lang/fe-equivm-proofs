import Fe.Sonatina.Stage3.Steps.LsFacts
import Fe.Sonatina.Stage3.Steps.AliasGenV

/-!
# Forwarding as aliases (`s3/loops`, `load_store`, hop A)

`MemAvailHint.fwdOf` lists the loads of a function that a fact of their block forwards (`scanBody`, from the facts claimed at the
block's entry, `Entry`), each with the fact's value.  A
checker substitutes those values for the loads' results (`mapFunc L f`): a client of the aliases (`AliasGen.ClientV` at
`SimInv.eqSubV`).  At a load `v ↦ o` the facts of its point hold (`LsFacts.tr_inv` along the block, from the facts claimed at its
entry, which the facts at the end of each predecessor give: `hintOk`), so the fact the scan used holds, and the load reads what the
fact says: `o`'s value (`hid_fwd`).
-/

namespace Fe.Sonatina.Stage3.Place.LsFwd

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Cfg.RangeH (predsOf)
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.LsAvail
open Fe.Sonatina.Stage3.Place.LsFacts
open Fe.Sonatina.Stage3.Place.AliasGen
open Fe.Sonatina.Stage3.Place.ImmFold

/-- The facts the scan has at the point before statement `k` of the block: those claimed at its entry, run through the statements
    before `k`. -/
def factsAt (R : Entry) (structs : List (String × List Ty)) (f : HFunc) (blk : HBlock) (k : Nat) : List Fact :=
  (blk.body.take k).foldl (tr structs f) (R.get blk.id)

theorem factsAt_zero (R : Entry) (structs : List (String × List Ty)) (f : HFunc) (blk : HBlock) :
    factsAt R structs f blk 0 = R.get blk.id := rfl

theorem factsAt_succ {R : Entry} {structs : List (String × List Ty)} {f : HFunc} {blk : HBlock} {k : Nat} {s : HStmt}
    (hs : blk.body[k]? = some s) :
    factsAt R structs f blk (k + 1) = tr structs f (factsAt R structs f blk k) s := by
  unfold factsAt
  rw [List.take_add_one, List.foldl_append]
  simp [hs]

/-- The facts at the end of a block are those of the point after its last statement. -/
theorem exitOf_eq (R : Entry) (structs : List (String × List Ty)) (f : HFunc) (blk : HBlock) :
    exitOf structs f R blk = factsAt R structs f blk blk.body.length := by
  simp [exitOf, factsAt]

theorem scanBody_mem {structs : List (String × List Ty)} {f : HFunc} {rm : Nat → Bool} :
    ∀ (body : List HStmt) (F : List Fact) {v : Nat} {o : Operand}, (v, o) ∈ scanBody structs f rm F body →
      ∃ k s, body[k]? = some s ∧ fwdAt structs f ((body.take k).foldl (tr structs f) F) s = some (v, o) ∧ rm v = true
  | [], F, v, o, h => by simp [scanBody] at h
  | s :: ss, F, v, o, h => by
    simp only [scanBody, List.mem_append] at h
    rcases h with h | h
    · cases hf : fwdAt structs f F s with
      | none => simp [hf] at h
      | some p =>
        obtain ⟨y, val⟩ := p
        simp only [hf] at h
        split at h
        · next hrm =>
          simp only [List.mem_singleton, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨0, s, rfl, by simpa using hf, hrm⟩
        · simp at h
    · obtain ⟨k, s', hs', hf, hrm⟩ := scanBody_mem ss _ h
      exact ⟨k + 1, s', by simpa using hs', by simpa [List.take_succ_cons, List.foldl_cons] using hf, hrm⟩

/-- An entry of `fwdOf` is at a load of a block of `f`, with the facts of its point. -/
theorem fwdOf_mem {structs : List (String × List Ty)} {f : HFunc} {R : Entry} (hP : hPre f = true) {rm : Nat → Bool}
    {v : Nat} {o : Operand} (h : (v, o) ∈ fwdOf structs f R rm) :
    ∃ b k blk s, f.block? b = some blk ∧ blk.body[k]? = some s ∧
      fwdAt structs f (factsAt R structs f blk k) s = some (v, o) ∧ rm v = true := by
  unfold fwdOf at h
  obtain ⟨blk, hbm, h⟩ := List.mem_flatMap.mp h
  obtain ⟨k, s, hs, hf, hrm⟩ := scanBody_mem blk.body (R.get blk.id) h
  exact ⟨blk.id, k, blk, s, hblock?_of_mem hP hbm, hs, hf, hrm⟩

theorem fwdAt_spec {structs : List (String × List Ty)} {f : HFunc} {F : List Fact} {s : HStmt} {v : Nat} {o : Operand}
    (h : fwdAt structs f F s = some (v, o)) :
    ∃ a ty r off n φ, s.inst = .base (.mload a ty) ∧ s.dsts = [(v, ty)] ∧ access structs f a ty = some (r, off, n) ∧
      F.find? (·.at r off ty) = some φ ∧ φ.val = o := by
  unfold fwdAt at h
  split at h
  · rename_i i ds a ty y τ hi hd
    split at h
    · rename_i acc r off n hacc
      split at h
      · rename_i hτ
        cases hf : F.find? (·.at r off ty) with
        | none => simp [hf] at h
        | some φ =>
          simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have : τ = ty := by simpa using hτ
          subst this
          exact ⟨a, τ, r, off, n, φ, hi, hd, hacc, hf, rfl⟩
      · cases h
    · cases h
  · cases h

/-- At a load the scan forwards, from the facts of its point: the load gives the value of the fact's operand. -/
theorem hid_fwd {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {R : Entry} (hP : hPre f = true) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {v : Nat} {o : Operand} (hfwd : fwdAt c.structs f (factsAt R c.structs f blk k) s = some (v, o)) {e : HEnv}
    {st st' : H.State} {vals : List H.Val} (hpf : PointFacts c f b k e st)
    (hF : FactsInv f c.structs b k e st (factsAt R c.structs f blk k)) (h : HStep c I e st s (.ok vals st')) :
    ∃ w, vals = [w] ∧ H.evalOp e o = some w := by
  obtain ⟨a, ty, r, off, n, φ, hinst, hd, hacc, hfind, hval⟩ := fwdAt_spec hfwd
  obtain ⟨xa, rfl, hn, hsz, hn0, hlt⟩ := access_spec hacc
  have hφm := List.mem_of_find?_eq_some hfind
  have hat := List.find?_some hfind
  simp only [Fact.at, Bool.and_eq_true, beq_iff_eq] at hat
  obtain ⟨⟨hroot, hoff⟩, hty⟩ := hat
  obtain ⟨hW, hS, hH⟩ := hF φ hφm
  cases h with
  | ok hi =>
    rw [hinst] at hi
    obtain ⟨x, w, n₀, hx, rfl, rfl, hsz', hval', hagg⟩ := stepInst_mload_ok hi
    have hops := ops_dom hP hb hr hs
    have hxa : DomAt f.skel f.dom b k xa := hops (.var xa) (by rw [hinst]; simp [HInst.ops, Inst.args]) xa rfl
    obtain ⟨blk', m, hrv, hrr, hxe, hdr, hdm⟩ := norm_sound hP hb hr hpf.dp hpf.pi hpf.ri normFuel xa r off hn hxa
    have hx' : x = .ptr blk' off := by
      simp only [H.evalOp] at hx
      rw [hxe] at hx
      rw [← Option.some.inj hx, Nat.mod_eq_of_lt (by omega)]
    subst hx'
    obtain ⟨v', hv', hreads⟩ := hH blk' (by rw [hroot]; exact hrr)
    refine ⟨w, rfl, ?_⟩
    rw [← hval]
    suffices hvw : v' = w by rw [← hvw]; exact hv'
    rw [hoff, hty] at hreads
    by_cases hv : Ty.value ty = true
    · obtain ⟨-, blk₂, o₂, hrange, hload⟩ := hval' hv
      obtain ⟨hrng, -⟩ := MemAvail.range_ptr hrange (by omega)
      obtain ⟨hb₂, ho₂⟩ : blk₂ = blk' ∧ o₂ = off := by simpa using hrng
      rw [hb₂, ho₂] at hload
      unfold Reads at hreads
      rw [ite_eq_left hv] at hreads
      exact Option.some.inj (hreads.symm.trans hload)
    · have hv' : Ty.value ty = false := by simpa using hv
      obtain ⟨hh, hagg'⟩ := hagg hv'
      obtain rfl : n₀ = n := Option.some.inj (hsz'.symm.trans hsz)
      obtain ⟨blk₂, o₂, m', hrange, hload⟩ := hagg' hn0
      obtain ⟨hrng, -⟩ := MemAvail.range_ptr hrange hn0
      obtain ⟨hb₂, ho₂⟩ : blk₂ = blk' ∧ o₂ = off := by simpa using hrng
      rw [hb₂, ho₂] at hload
      unfold Reads at hreads
      rw [ite_eq_right hv] at hreads
      have hlen : φ.len = n₀ := by
        have := hW.2.1
        rw [hty, hsz] at this
        exact (Option.some.inj this).symm
      rw [hlen] at hreads
      have := State.loadTy_of_cells c.structs st' blk' H.sizeFuel ty v' n₀ off hh hsz hreads.1 hreads.2
      exact ((Prod.mk.inj (Option.some.inj (hload.symm.trans this))).1).symm
  | alloca hs' => rw [hinst] at hs'; cases hs'
  | objAlloc hs' => rw [hinst] at hs'; cases hs'
  | malloc hs' => rw [hinst] at hs'; cases hs'

/-! ## The client -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {R : Entry} {L : List (Nat × Operand)}

/-- The entries of `L` are the scan's, and each is located at its load's definition, with its value in scope there. -/
def FwdWf (c : H.Ctx) (f : HFunc) (R : Entry) (L : List (Nat × Operand)) : Prop :=
  LocatedDef f L ∧ ∀ v o, L.lookup v = some o → ∃ b k blk s, f.block? b = some blk ∧ blk.body[k]? = some s ∧
    fwdAt c.structs f (factsAt R c.structs f blk k) s = some (v, o)

/-- What the client carries at the point before statement `k` of block `b`. -/
def PointP (c : H.Ctx) (f : HFunc) (R : Entry) (b k : Nat) (e : HEnv) (st : H.State) : Prop :=
  PointInv f c.structs b k e ∧ DefPoint (addrSpec c) f b k e st ∧ RootInv f e st ∧
    ∀ blk, f.block? b = some blk → FactsInv f c.structs b k e st (factsAt R c.structs f blk k)

def bodyClient (hP : hPre f = true) (hW : FwdWf c f R L) : BodyClientV f L c I (SimInv.eqSubV c I) where
  P b k e st := PointP c f R b k e st
  stepOk {b k blk s e e₁ st st' vals} hb hr hs _ hV hK hst hbv _ hadv := by
    obtain ⟨hpi, hdp, hri, hF⟩ := hK
    have hpf : PointFacts c f b k e st := ⟨hpi, hdp, hri, hV.1, hV.2⟩
    refine ⟨point_succ hP hb hs hpi hbv, ?_, ?_, fun blk' hb' => ?_⟩
    · have h1 := DefFacts.defPoint_succ (st := st) hP hb hr hs hdp hbv (fun hsupp => (addrSpec c).run hsupp trivial hst)
      exact h1
    · by_cases hroot : isRoot s = true
      · exact rootInv_root hroot hri hV.1 hadv hst hbv
      · exact rootInv_nonroot hP hb hs (by simpa using hroot) hri hadv hbv
    · obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
      rw [factsAt_succ hs]
      exact tr_inv hP hb hr hs hpf (hF blk hb) hst hbv
  stepCall {b k blk s e e₁ st st' g as vals} hb hr hs _ hV hK hsi hbv _ hadv := by
    obtain ⟨hpi, hdp, hri, hF⟩ := hK
    refine ⟨point_succ hP hb hs hpi hbv, ?_, ?_, fun blk' hb' => ?_⟩
    · exact DefFacts.defPoint_succ hP hb hr hs hdp hbv (fun hsupp => by
        simp [addrSpec, addrStep, hsi] at hsupp)
    · exact rootInv_nonroot hP hb hs (by simp [isRoot, hsi]) hri hadv hbv
    · obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
      rw [factsAt_succ hs]
      intro φ hφ
      simp [tr, hsi, writeFree] at hφ
  hidStep {b k blk s e e₁ st st' vals} hb hr hs _ hV hK hst hbv :=
    completes_of_idx hP hW.1.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨hpi, hdp, hri, hF⟩ := hK
      obtain ⟨b₀, k₀, blk₀, s₀, hb₀, hs₀, hfwd⟩ := hW.2 v o hl
      obtain ⟨a, ty, r, off, n, φ, hinst, hd, -⟩ := fwdAt_spec hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs (mem_of_idx hj) hb₀ hs₀ (by simp [hd])
      obtain ⟨w, hvals, hw⟩ := hid_fwd hP hb hr hs hfwd ⟨hpi, hdp, hri, hV.1, hV.2⟩ (hF _ hb) hst
      rw [hd] at hj
      cases j with
      | zero => exact ⟨w, by simp [hvals], hw⟩
      | succ j => simp at hj
  hidCall {b k blk s e e₁ st g as vals} hb hr hs _ _ _ hsi hbv :=
    completes_of_idx hP hW.1.mix hb hr hs hbv fun v o hl j hj => by
      obtain ⟨b₀, k₀, blk₀, s₀, hb₀, hs₀, hfwd⟩ := hW.2 v o hl
      obtain ⟨a, ty, r, off, n, φ, hinst, hd, -⟩ := fwdAt_spec hfwd
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb hs (mem_of_idx hj) hb₀ hs₀ (by simp [hd])
      rw [hinst] at hsi
      cases hsi

def client (hP : hPre f = true) (hR : hintOk c.structs f R = true) (hW : FwdWf c f R L) :
    ClientV f L c I (SimInv.eqSubV c I) where
  toBodyClientV := bodyClient hP hW
  Pb env st prev b := RootInv f env st ∧ DefBlk (addrSpec c) f env st prev ∧
    ∀ blk, f.block? b = some blk → ∀ φ ∈ R.get b, φ.Wf f c.structs ∧ φ.Holds c.structs env st
  zero {env env₁ st prev b blk} hb hi _ _ hpb he :=
    ⟨point_zero (I := I) hP hi hb (by rw [← enter_eq c I]; exact he),
      DefFacts.defPoint_zero hP hb hi hpb.2.1 he, rootInv_enter hP hb hpb.1 he,
      fun blk' hb' φ hφ => by
        obtain rfl : blk = blk' := Option.some.inj (hb.symm.trans hb')
        have hbid : blk.id = b := by simpa using List.find?_some hb
        rw [factsAt_zero, hbid] at hφ
        obtain ⟨hWf, hH⟩ := hpb.2.2 blk hb φ hφ
        obtain ⟨hS, hrn, hvn⟩ :=
          entryOk_spec hP (hintOk_scope hR (List.mem_of_find?_eq_some hb) φ (by rw [hbid]; exact hφ))
        rw [hbid] at hS
        exact ⟨hWf, hS, holds_enter he hrn hvn hH⟩⟩
  edge {b blk e st dest} hb hr _ _ hK hterm :=
    ⟨hK.2.2.1, DefFacts.defPoint_edge hb hK.2.1, fun dblk hd φ hφ => by
      have hdid : dblk.id = dest := by simpa using List.find?_some hd
      have hbid : blk.id = b := by simpa using List.find?_some hb
      have hp : blk ∈ predsOf f dblk.id :=
        List.mem_filter.mpr ⟨List.mem_of_find?_eq_some hb, by simpa [hdid] using stepTerm_goto hterm⟩
      have hex := hintOk_pred hR (List.mem_of_find?_eq_some hd) hp (by rw [hbid]; exact hr) φ (by rw [hdid]; exact hφ)
      rw [exitOf_eq] at hex
      obtain ⟨hWf, -, hH⟩ := hK.2.2.2 blk hb φ hex
      exact ⟨hWf, hH⟩⟩
  init {blk args env st} hhead hp _ :=
    ⟨rootInv_init hP hp, (fun p hp' => by cases hp'), fun dblk _ φ hφ => by
      rw [hintOk_entry hR hhead] at hφ
      cases hφ⟩

/-- The aliases `L` of forwarded loads are a refinement at the relation that carries pointer validity. -/
theorem fwdSim (hP : hPre f = true) (hR : hintOk c.structs f R = true) (hW : FwdWf c f R L) :
    FuncSimV c I (mapFunc L f) f :=
  aliasSimV_gen hP hW.1.located (hW.1.covered hP) (client hP hR hW)

end sim

end Fe.Sonatina.Stage3.Place.LsFwd
