import Fe.Sonatina.Cfg.RangeStep
import Fe.Sonatina.Stage3.Steps.KbDemand
import Fe.Sonatina.Stage3.Steps.ScalarCanon

/-!
# Known bits along a block, and the sign extensions they make identities (`s3/kb-left`, class C)

`known_bits_simplify` replaces the uses of `v = evm_signextend b x` by `x` where its known-bits analysis says that the bits of `x` from
the sign bit `8 b + 7` up are zero (`storage_packing`'s `Edges`: `x = and (or (and y ~0xff) 1) 0xff`, the integer `1`).  The integer
claims (`Cfg/RangeHint.lean`) are intervals, which lose the low bits of an `or`; this file claims known bits.

`KFacts` claims, of some values, that each is an integer of 256 bits whose bits satisfy a fact `KB` (`Steps/KnownBits.lean`: the bits
known zero and the bits known one).  The claims start empty at the entry of each block and are carried along its statements (`kstep`,
`kTake`), so they need no hint and no check of their own.  A statement of one `i256` result `v = op a b` gives a claim (`resultKB`):

* where both operands have one (an immediate of 256 bits is exact): `transfer2` of the machine operation (`KbDemand.binOp2?`), sound on
  integers by `transfer2_sound` and `Op2.eval_eq_bin`;
* `and` with an immediate other than the full mask: the bits outside the mask are zero, whatever the other operand is (`H.binVal`
  keeps a pointer for `and` only with the full mask, and reads it as its word otherwise);
* `or` with a nonzero immediate: its bits are one, whatever the other operand is (`H.binVal` keeps a pointer for `or` only with `0`).

`sextOk K b x`: the claims say `x` is an integer whose bits from `8 b + 7` up are zero, so `evm_signextend b x` gives `x`'s value
(`stepInst_sext`).
-/

namespace Fe.Sonatina.Stage3.Place.KbBits

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Steps.Schemas

/-- Known bits of some values (a value listed more than once has the first). -/
abbrev KFacts := List (Nat × KB)

/-- Every listed value is an integer of 256 bits, below `2 ^ 256`, whose bits satisfy its fact. -/
def KFacts.Holds (e : HEnv) (K : KFacts) : Prop :=
  ∀ v k, K.lookup v = some k → ∃ n, e[v]? = some (.int 256 n) ∧ n < W ∧ k.Sat n

/-- The fact of an operand: an immediate of 256 bits is exact, a value has its claim. -/
def opKB (K : KFacts) : Operand → Option KB
  | .imm w c => if w = 256 ∧ c < W then some (KB.exact c) else none
  | .var v => K.lookup v

/-- The value of an immediate of 256 bits. -/
def imm256 : Operand → Option Nat
  | .imm w c => if w = 256 then some c else none
  | .var _ => none

/-- The fact of `op a b` where an operand may have no claim, from an immediate operand (the first one): `and` with an immediate
    other than the full mask, `or` with a nonzero one. -/
def partialKB (op : BinOp) (a b : Operand) : Option KB :=
  match op, (imm256 a).orElse fun _ => imm256 b with
  | .and, some m => if m < Steps.Schemas.M then some ⟨Steps.Schemas.M ^^^ m, 0⟩ else none
  | .or, some c => if 0 < c ∧ c < W then some ⟨0, c⟩ else none
  | _, _ => none

/-- The fact of the result of statement `s`: a binary operation with one result (bound, it fits: an integer below `2 ^ 256`). -/
def resultKB (K : KFacts) (s : HStmt) : Option KB :=
  match s.dsts, s.inst with
  | [_], .base (.bin op a b) =>
    match KbDemand.binOp2? op, opKB K a, opKB K b with
    | some o, some ka, some kb => some (transfer2 o ka kb)
    | _, _, _ => partialKB op a b
  | _, _ => none

/-- The claims after statement `s`: those of the values it does not define, and its result's. -/
def kstep (K : KFacts) (s : HStmt) : KFacts :=
  let K' := K.filter fun p => !(s.dsts.map (·.1)).contains p.1
  match s.dsts, resultKB K s with
  | [(v, _)], some k => (v, k) :: K'
  | _, _ => K'

/-- The claims before statement `k` of a block: none at its entry. -/
def kTake (blk : HBlock) (k : Nat) : KFacts := (blk.body.take k).foldl kstep []

/-- `evm_signextend b x` of an immediate `b` and a value `x`: `(v, b, x)`. -/
def sextOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .evmSignExtend (.imm 256 b) (.var x)) => some (v, b, x)
  | _, _ => none

/-- The claims say `x` is an integer whose bits from `8 b + 7` up are zero: `evm_signextend b x` is `x`. -/
def sextOk (K : KFacts) (b x : Nat) : Bool :=
  b < 31 && (K.lookup x).any fun k => k.allZero (Steps.Schemas.M ^^^ lowMask (8 * b + 7))

/-! ## `NatMap`-backed known bits along a block -/

/-- `NatMap`-backed known bits (`none` erases a redefined value). -/
abbrev KMap := Steps.NatMap (Option KB)

/-- Look up a variable's known bits in `KM`. -/
def kmapGet (KM : KMap) (v : Nat) : Option KB := (KM.find? v).join

/-- Map-backed `opKB`. -/
def opKBM (KM : KMap) : Operand → Option KB
  | .imm w c => if w = 256 ∧ c < W then some (KB.exact c) else none
  | .var v => kmapGet KM v

/-- Map-backed `resultKB`. -/
def resultKBM (KM : KMap) (s : HStmt) : Option KB :=
  match s.dsts, s.inst with
  | [_], .base (.bin op a b) =>
    match KbDemand.binOp2? op, opKBM KM a, opKBM KM b with
    | some o, some ka, some kb => some (transfer2 o ka kb)
    | _, _, _ => partialKB op a b
  | _, _ => none

/-- Map-backed `kstep` (O(log |K|) instead of O(|K|) list filter). -/
def kstepM (KM : KMap) (s : HStmt) : KMap :=
  let r := resultKBM KM s
  let KM' := s.dsts.foldl (fun m d => m.insert d.1 none) KM
  match s.dsts, r with
  | [(v, _)], some k => KM'.insert v (some k)
  | _, _ => KM'

/-- Map-backed `sextOk`. -/
def sextOkM (KM : KMap) (b x : Nat) : Bool :=
  b < 31 && (kmapGet KM x).any fun k => k.allZero (Steps.Schemas.M ^^^ lowMask (8 * b + 7))

private theorem lookup_filter_neq {α : Type} (p : Nat → Bool) (v : Nat) :
    ∀ (l : List (Nat × α)), (l.filter fun x => p x.1).lookup v = if p v then l.lookup v else none
  | [] => by split <;> rfl
  | (k, a) :: l => by
    simp only [List.filter_cons]
    by_cases hvk : v = k
    · subst hvk
      cases hp : p v <;> simp [List.lookup, lookup_filter_neq p v l, hp]
    · have hbeq : (v == k) = false := beq_false_of_ne hvk
      cases hp : p k <;> simp [List.lookup, hbeq, lookup_filter_neq p v l]

private theorem foldl_erase_get (v : Nat) :
    ∀ (ds : List (Nat × Ty)) (m : KMap),
      kmapGet (ds.foldl (fun m d => m.insert d.1 none) m) v =
        if (ds.map (·.1)).contains v then none else kmapGet m v
  | [], m => by simp
  | (k, _) :: ds, m => by
    simp only [List.foldl_cons, List.map_cons, List.contains_cons]
    rw [foldl_erase_get v ds (m.insert k none)]
    by_cases hvk : v = k
    · subst hvk
      simp only [BEq.rfl, Bool.true_or, ↓reduceIte]
      split
      · rfl
      · simp [kmapGet, Steps.NatMap.find?_insert]
    · have hbeq : (v == k) = false := beq_false_of_ne hvk
      simp only [hbeq, Bool.false_or]
      split
      · rfl
      · simp [kmapGet, Steps.NatMap.find?_insert, hvk]

theorem opKBM_eq {KM : KMap} {K : KFacts} (h : ∀ v, kmapGet KM v = K.lookup v) (o : Operand) :
    opKBM KM o = opKB K o := by
  cases o with
  | imm w c => rfl
  | var v => exact h v

theorem resultKBM_eq {KM : KMap} {K : KFacts} (h : ∀ v, kmapGet KM v = K.lookup v) (s : HStmt) :
    resultKBM KM s = resultKB K s := by
  rcases s with ⟨ds, i⟩
  unfold resultKBM resultKB
  cases ds with
  | cons d ds' =>
    cases ds' with
    | nil =>
      cases i with
      | base bi =>
        cases bi with
        | bin op a b => simp only [opKBM_eq h]
        | _ => rfl
      | _ => rfl
    | cons _ _ => rfl
  | nil => rfl

theorem kstepM_get {KM : KMap} {K : KFacts} (h : ∀ v, kmapGet KM v = K.lookup v) (s : HStmt) :
    ∀ v, kmapGet (kstepM KM s) v = (kstep K s).lookup v := by
  intro v
  unfold kstepM kstep
  rw [resultKBM_eq h s]
  have herase : ∀ u, kmapGet (s.dsts.foldl (fun m d => m.insert d.1 none) KM) u =
      (K.filter fun p => !(s.dsts.map (·.1)).contains p.1).lookup u := by
    intro u
    rw [foldl_erase_get u s.dsts KM, lookup_filter_neq (fun k => !(s.dsts.map (·.1)).contains k) u K, h u]
    cases (s.dsts.map (·.1)).contains u <;> rfl
  cases hd : s.dsts with
  | nil => simpa [hd] using herase v
  | cons d ds =>
    cases ds with
    | nil =>
      rcases d with ⟨w, _⟩
      cases hr : resultKB K s with
      | none => simpa [hd, hr] using herase v
      | some kb =>
        by_cases hvw : v = w
        · subst hvw
          simp [kmapGet, Steps.NatMap.find?_insert, List.lookup]
        · have hbeq : (v == w) = false := beq_false_of_ne hvw
          have hget : kmapGet ((s.dsts.foldl (fun m d => m.insert d.1 none) KM).insert w (some kb)) v =
              kmapGet (s.dsts.foldl (fun m d => m.insert d.1 none) KM) v := by
            simp [kmapGet, Steps.NatMap.find?_insert, hvw]
          rw [hd] at hget
          rw [hget]
          simpa [hd, List.lookup, hbeq] using herase v
    | cons _ _ => simpa [hd] using herase v

theorem sextOkM_eq {KM : KMap} {K : KFacts} (h : ∀ v, kmapGet KM v = K.lookup v) (b x : Nat) :
    sextOkM KM b x = sextOk K b x := by
  simp only [sextOkM, sextOk, h x]

/-! ## The claims along a block -/

theorem kTake_zero (blk : HBlock) : kTake blk 0 = [] := by simp [kTake]

theorem kTake_succ {blk : HBlock} {k : Nat} {s : HStmt} (hs : blk.body[k]? = some s) :
    kTake blk (k + 1) = kstep (kTake blk k) s := by
  unfold kTake
  rw [List.take_add_one, hs]
  simp [List.foldl_append]

theorem holds_nil (e : HEnv) : KFacts.Holds e [] := fun _ _ h => by simp at h

theorem sextOf_dsts {s : HStmt} {v b x : Nat} (h : sextOf s = some (v, b, x)) : ∃ ty, s.dsts = [(v, ty)] := by
  rcases s with ⟨ds, i⟩
  unfold sextOf at h
  simp only at h
  split at h
  · rename_i v' ty b' x'
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    exact ⟨ty, rfl⟩
  · cases h

theorem sextOf_inst {s : HStmt} {v b x : Nat} (h : sextOf s = some (v, b, x)) :
    s.inst = .base (.bin .evmSignExtend (.imm 256 b) (.var x)) := by
  rcases s with ⟨ds, i⟩
  unfold sextOf at h
  simp only at h
  split at h
  · rename_i v' ty b' x'
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    rfl
  · cases h

/-- The fact of an operand holds of its value: an integer of 256 bits. -/
theorem opKB_sound {K : KFacts} {e : HEnv} (hK : K.Holds e) {o : Operand} {k : KB} (h : opKB K o = some k) :
    ∃ n, evalOp e o = some (.int 256 n) ∧ n < W ∧ k.Sat n := by
  cases o with
  | var v => exact hK v k h
  | imm w c =>
    simp only [opKB] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, hc⟩ := hc
      cases h
      exact ⟨c, rfl, hc, sat_exact hc⟩
    · cases h

theorem imm256_eval {e : HEnv} {o : Operand} {c : Nat} (h : imm256 o = some c) : evalOp e o = some (.int 256 c) := by
  cases o with
  | var v => cases h
  | imm w c' =>
    simp only [imm256] at h
    split at h
    · rename_i hw
      cases h
      subst hw
      rfl
    · cases h

/-- A binary operation on two integers of 256 bits that is not stuck gives the integer `BinOp.eval` computes. -/
theorem binVal_int {st : H.State} {op : BinOp} {x y : Nat} {r : H.Val} (h : H.binVal st op (.int 256 x) (.int 256 y) = some r) :
    r = .int 256 (BinOp.eval op 256 x y) := by
  unfold H.binVal at h
  split at h
  · cases h
  · simp at h
    exact h.symm

/-- `and` with an immediate other than the full mask gives an integer of the word under the mask, whatever the other operand is. -/
theorem binVal_and_imm {st : H.State} {x y r : H.Val} {m : Nat} (hm : m < Steps.Schemas.M)
    (h : H.binVal st .and x y = some r) (hxy : y = .int 256 m ∨ x = .int 256 m) :
    ∃ w, r = .int 256 (w &&& m) := by
  have hmk : m ≠ 2 ^ 256 - 1 := Nat.ne_of_lt hm
  have hp : ∀ bl o pf, H.ptrBin .and bl o m pf = none := fun bl o pf => ite_eq_right hmk
  rcases hxy with rfl | rfl
  · cases x with
    | int bx k =>
      by_cases hb : bx = 256
      · subst hb
        simp [H.binVal, BinOp.generic, H.Val.bits, BinOp.eval] at h
        exact ⟨k, h.symm⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, hb] at h
    | ptr bl o =>
      simp [H.binVal, BinOp.generic, H.Val.bits, hp, BinOp.eval] at h
      exact ⟨_, h.symm⟩
    | agg fs => simp [H.binVal, BinOp.generic, H.Val.bits] at h
    | cref ty g p => simp [H.binVal, BinOp.generic, H.Val.bits] at h
  · cases y with
    | int bx k =>
      by_cases hb : bx = 256
      · subst hb
        simp [H.binVal, BinOp.generic, H.Val.bits, BinOp.eval] at h
        exact ⟨k, by rw [← h, Nat.and_comm]⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, Ne.symm hb] at h
    | ptr bl o =>
      simp [H.binVal, BinOp.generic, H.Val.bits, hp, BinOp.eval] at h
      exact ⟨_, by rw [← h, Nat.and_comm]⟩
    | agg fs => simp [H.binVal, BinOp.generic, H.Val.bits] at h
    | cref ty g p => simp [H.binVal, BinOp.generic, H.Val.bits] at h

/-- `or` with a nonzero immediate gives an integer with the immediate's bits, whatever the other operand is. -/
theorem binVal_or_imm {st : H.State} {x y r : H.Val} {c : Nat} (hc : 0 < c)
    (h : H.binVal st .or x y = some r) (hxy : y = .int 256 c ∨ x = .int 256 c) :
    ∃ w, r = .int 256 (w ||| c) := by
  have hp : ∀ bl o pf, H.ptrBin .or bl o c pf = none := fun bl o pf => ite_eq_right (Nat.pos_iff_ne_zero.mp hc)
  rcases hxy with rfl | rfl
  · cases x with
    | int bx k =>
      by_cases hb : bx = 256
      · subst hb
        simp [H.binVal, BinOp.generic, H.Val.bits, BinOp.eval] at h
        exact ⟨k, h.symm⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, hb] at h
    | ptr bl o =>
      simp [H.binVal, BinOp.generic, H.Val.bits, hp, BinOp.eval] at h
      exact ⟨_, h.symm⟩
    | agg fs => simp [H.binVal, BinOp.generic, H.Val.bits] at h
    | cref ty g p => simp [H.binVal, BinOp.generic, H.Val.bits] at h
  · cases y with
    | int bx k =>
      by_cases hb : bx = 256
      · subst hb
        simp [H.binVal, BinOp.generic, H.Val.bits, BinOp.eval] at h
        exact ⟨k, by rw [← h, Nat.or_comm]⟩
      · simp [H.binVal, BinOp.generic, H.Val.bits, Ne.symm hb] at h
    | ptr bl o =>
      simp [H.binVal, BinOp.generic, H.Val.bits, hp, BinOp.eval] at h
      exact ⟨_, by rw [← h, Nat.or_comm]⟩
    | agg fs => simp [H.binVal, BinOp.generic, H.Val.bits] at h
    | cref ty g p => simp [H.binVal, BinOp.generic, H.Val.bits] at h

/-- The fact `partialKB` gives holds of the result of `op` on the operands' values. -/
theorem partialKB_sound {st : H.State} {e : HEnv} {op : BinOp} {a b : Operand} {x y r : H.Val} {k : KB}
    (h : partialKB op a b = some k) (hxa : evalOp e a = some x) (hyb : evalOp e b = some y)
    (hbin : H.binVal st op x y = some r) : ∃ n, r = .int 256 n ∧ k.Sat n := by
  have himm : ∀ c, (imm256 a).orElse (fun _ => imm256 b) = some c → y = .int 256 c ∨ x = .int 256 c := fun c hc => by
    cases ha : imm256 a with
    | some c' =>
      rw [ha] at hc
      cases hc
      exact Or.inr (Option.some.inj ((imm256_eval ha).symm.trans hxa)).symm
    | none =>
      rw [ha] at hc
      exact Or.inl (Option.some.inj ((imm256_eval hc).symm.trans hyb)).symm
  unfold partialKB at h
  split at h
  · rename_i m hm
    split at h
    · rename_i hlt
      cases h
      obtain ⟨w, rfl⟩ := binVal_and_imm hlt hbin (himm m hm)
      refine ⟨_, rfl, sat_iff.mpr fun i => ⟨fun hi => ?_, fun hi => by simp at hi⟩⟩
      simp only [Nat.testBit_xor, testBit_M] at hi
      simp only [Nat.testBit_and]
      by_cases hi' : i < 256
      · simp_all
      · simp only [Bool.and_eq_false_iff]
        exact Or.inr (testBit_hi (Nat.lt_of_lt_of_le hlt (Nat.sub_le _ _)) (by omega))
    · cases h
  · rename_i c hc
    split at h
    · rename_i hcc
      cases h
      obtain ⟨w, rfl⟩ := binVal_or_imm hcc.1 hbin (himm c hc)
      exact ⟨_, rfl, sat_iff.mpr fun i => ⟨fun hi => by simp at hi, fun hi => by simp [Nat.testBit_or, hi]⟩⟩
    · cases h
  · cases h

/-- The claims after a statement that gives values and binds them hold of the environment that binds them. -/
theorem kstep_holds {c : H.Ctx} {I : ExecutionEnv} {K : KFacts} {e e' : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} (hK : K.Holds e) (hs : HStep c I e st s (.ok vals st'))
    (hbv : H.bindVals c.structs e s.dsts vals = some e') : (kstep K s).Holds e' := by
  have herase : KFacts.Holds e' (K.filter fun p => !(s.dsts.map (·.1)).contains p.1) := fun v k hl => by
    obtain ⟨hf, hl'⟩ := lookup_filter_key (f := fun u => !(s.dsts.map (·.1)).contains u) K hl
    have hv : v ∉ s.dsts.map (·.1) := fun hmem => by simp [hmem] at hf
    obtain ⟨n, hn, hlt, hsat⟩ := hK v k hl'
    exact ⟨n, by rw [(DefinedH.bindVals_get hbv).1 v hv]; exact hn, hlt, hsat⟩
  unfold kstep
  split
  · rename_i v ty k hsd hr
    intro u j hl
    by_cases huv : u = v
    · subst huv
      rw [List.lookup_cons_self] at hl
      cases hl
      rcases s with ⟨ds, i⟩
      simp only at hsd
      subst hsd
      unfold resultKB at hr
      simp only at hr
      split at hr
      · rename_i op a b
        cases hs with
        | ok hi =>
          obtain ⟨x, y, r, hxa, hyb, hbin, rfl, -⟩ := stepInst_bin hi
          rw [bindVals_single_env hbv, insert_get, ite_eq_left rfl]
          have hfit : ∀ n, r = .int 256 n → n < W := fun n hrn => by
            subst hrn
            exact bindVals_int_lt hbv
          split at hr
          · rename_i o ka kb ho hka hkb
            cases hr
            obtain ⟨xa, hx, hxlt, hxs⟩ := opKB_sound hK hka
            obtain ⟨yb, hy, hylt, hys⟩ := opKB_sound hK hkb
            rw [hxa] at hx
            rw [hyb] at hy
            cases hx
            cases hy
            have hr := binVal_int hbin
            subst hr
            refine ⟨_, rfl, hfit _ rfl, ?_⟩
            rw [Op2.eval_eq_bin (KbDemand.binOp2?_spec ho) hxlt hylt]
            exact transfer2_sound o hxlt hylt hxs hys
          · obtain ⟨n, rfl, hsat⟩ := partialKB_sound hr hxa hyb hbin
            exact ⟨n, rfl, hfit n rfl, hsat⟩
        | alloca hsi _ _ _ => cases hsi
        | objAlloc hsi _ _ _ => cases hsi
        | malloc hsi _ _ _ _ _ => cases hsi
      · cases hr
    · rw [lookup_cons_ne huv] at hl
      exact herase u j hl
  · exact herase

/-- The claims after a call hold of the environment that binds its results. -/
theorem kstep_call {K : KFacts} {e e' : HEnv} {s : HStmt} {g : String} {as : List Operand} {vals : List H.Val}
    {structs : List (String × List Ty)} (hK : K.Holds e) (hsi : s.inst = .base (.call g as))
    (hbv : H.bindVals structs e s.dsts vals = some e') : (kstep K s).Holds e' := by
  have hr : resultKB K s = none := by
    rcases s with ⟨ds, i⟩
    simp only at hsi
    subst hsi
    unfold resultKB
    split
    · rename_i hi
      cases hi
    · rfl
  have herase : KFacts.Holds e' (K.filter fun p => !(s.dsts.map (·.1)).contains p.1) := fun v k hl => by
    obtain ⟨hf, hl'⟩ := lookup_filter_key (f := fun u => !(s.dsts.map (·.1)).contains u) K hl
    have hv : v ∉ s.dsts.map (·.1) := fun hmem => by simp [hmem] at hf
    obtain ⟨n, hn, hlt, hsat⟩ := hK v k hl'
    exact ⟨n, by rw [(DefinedH.bindVals_get hbv).1 v hv]; exact hn, hlt, hsat⟩
  unfold kstep
  split
  · rename_i hk
    rw [hr] at hk
    cases hk
  · exact herase

/-! ## The sign extensions -/

/-- `signextend b` of a word whose bits from `8 b + 7` up are zero is the word. -/
theorem signextendW_id {b n : Nat} (hb : b ≤ 31) (hn : n < W) (hz : ∀ i, 8 * b + 7 ≤ i → n.testBit i = false)
    (hlt : signextendW b n < W) : signextendW b n = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · rw [testBit_signextendW hn hb hi]
    split
    · rfl
    · rename_i h
      rw [hz _ (Nat.le_refl _), hz _ (by omega)]
  · rw [testBit_hi hlt (by omega), testBit_hi hn (by omega)]

/-- A sign extension the claims make an identity gives its operand's value. -/
theorem stepInst_sext {c : H.Ctx} {I : ExecutionEnv} {K : KFacts} {e : HEnv} {st st' : H.State} {s : HStmt}
    {vals : List H.Val} {v b x : Nat} (hK : K.Holds e) (hx : sextOf s = some (v, b, x)) (hok : sextOk K b x = true)
    (h : H.stepInst c I e st s.inst = .ok vals st') (hfit : ∀ r, vals = [r] → ∀ n, r = .int 256 n → n < W) :
    ∃ xv, e[x]? = some xv ∧ vals = [xv] := by
  rw [sextOf_inst hx] at h
  obtain ⟨y, z, r, hya, hzb, hbin, rfl, -⟩ := stepInst_bin h
  simp only [sextOk, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at hok
  obtain ⟨hb, k, hkl, hz⟩ := hok
  obtain ⟨n, hn, hnlt, hsat⟩ := hK x k hkl
  simp only [evalOp] at hya hzb
  cases hya
  rw [hn] at hzb
  cases hzb
  have hr := binVal_int hbin
  subst hr
  refine ⟨_, hn, ?_⟩
  have hzero : ∀ i, 8 * b + 7 ≤ i → n.testBit i = false := fun i hi => by
    by_cases hi' : i < 256
    · refine hsat.zero ?_
      simp only [KB.allZero, beq_iff_eq] at hz
      have := congrArg (·.testBit i) hz
      simp only [Nat.testBit_and, Nat.testBit_xor, testBit_M, testBit_lowMask] at this
      simp_all
    · exact testBit_hi hnlt (by omega)
  have hev : BinOp.eval .evmSignExtend 256 b n = signextendW b n := by
    rw [ScalarCanon.eval_signextend n (by omega), Nat.mod_eq_of_lt hnlt]
  have hlt := hfit _ rfl _ rfl
  rw [hev] at hlt ⊢
  rw [signextendW_id (by omega) hnlt hzero hlt]

end Fe.Sonatina.Stage3.Place.KbBits
