import Fe.Sonatina.Stage3.Steps.SigOpt
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Steps.MemLegInv
import Fe.Sonatina.Stage3.Steps.MemLegBlock
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Conv

/-!
# The signature plans are a refinement (`s3/sigopt`): the proof

`SigOpt.checkFunc P f f'` says `f'` is the function the plans `P` make of `f`.  Proved here: a function that is `xform P f` with
`wf P f` simulates `f` under the conventions of the plans (`FuncSimConv`), the callers' calls and the callees' returns related by
`planConv`.  The environments are related on the values the output names (`ER`): the output's environment has the input's values for
every value some operand of the output reads; what the plans drop is never read there (`deadOk`).  A replaced value `x ↦ imm`
is bound by the input to the immediate's value (`PV`), which the callee's convention gives at entry.
-/

namespace Fe.Sonatina.Stage3.Place.SigOpt

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-! ## Selections -/

section sel

variable {β α γ : Type} {kept : β → Bool}

theorem selW_zip : ∀ (ps : List β) (a : List α) (b : List γ),
    selW kept ps (a.zip b) = (selW kept ps a).zip (selW kept ps b)
  | [], _, _ => rfl
  | p :: ps, [], _ => by simp [selW]
  | p :: ps, _ :: _, [] => by simp [selW]
  | p :: ps, x :: xs, y :: ys => by
    simp only [selW, List.zip_cons_cons]
    split
    · simp [selW_zip ps xs ys]
    · exact selW_zip ps xs ys

theorem selW_map (g : α → γ) : ∀ (ps : List β) (a : List α),
    selW kept ps (a.map g) = (selW kept ps a).map g
  | [], _ => rfl
  | p :: ps, [] => by simp [selW]
  | p :: ps, x :: xs => by
    simp only [selW, List.map_cons]
    split
    · simp [selW_map g ps xs]
    · exact selW_map g ps xs

end sel

theorem mapM_sel {kept : β → Bool} {f : α → Option γ} :
    ∀ (ps : List β) {a : List α} {vs : List γ}, a.mapM f = some vs →
      (selW kept ps a).mapM f = some (selW kept ps vs)
  | [], a, vs, h => by simp [selW]
  | p :: ps, [], vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [selW]
  | p :: ps, x :: xs, vs, h => by
    rw [List.mapM_cons] at h
    rcases hx : f x with _ | y
    · rw [hx] at h; simp at h
    rcases hxs : xs.mapM f with _ | ys
    · rw [hx, hxs] at h; simp at h
    rw [hx, hxs] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    simp only [selW]
    split
    · rw [List.mapM_cons, hx]
      simp [mapM_sel ps hxs]
    · exact mapM_sel ps hxs


theorem selL_map {α γ : Type} (g : α → γ) (ps : List PLane) (a : List α) :
    selL ps (a.map g) = (selL ps a).map g := selW_map g ps a

theorem mapM_selL {α γ : Type} {f : α → Option γ} (ps : List PLane) {a : List α} {vs : List γ}
    (h : a.mapM f = some vs) : (selL ps a).mapM f = some (selL ps vs) := mapM_sel ps h

theorem selP_map {α γ : Type} (g : α → γ) (ps : List PParam) (a : List α) :
    selP ps (a.map g) = (selP ps a).map g := selW_map g ps a

theorem mapM_selP {α γ : Type} {f : α → Option γ} (ps : List PParam) {a : List α} {vs : List γ}
    (h : a.mapM f = some vs) : (selP ps a).mapM f = some (selP ps vs) := mapM_sel ps h

/-! ## What an operand of the output is -/

theorem filterMap_operand_mapOp (g : Operand → Operand) :
    ∀ (args : List AggArg), args.filterMap (fun x => (AggArg.mapOp g x).operand?) =
      (args.filterMap AggArg.operand?).map g
  | [] => rfl
  | .op o :: args => by
    have h1 : (AggArg.mapOp g (.op o)).operand? = some (g o) := rfl
    have h2 : (AggArg.op o).operand? = some o := rfl
    rw [List.filterMap_cons_some (f := fun x => (AggArg.mapOp g x).operand?) h1,
      List.filterMap_cons_some (f := AggArg.operand?) h2, List.map_cons, filterMap_operand_mapOp g args]
  | .zero ty :: args => by
    have h1 : (AggArg.mapOp g (.zero ty)).operand? = none := rfl
    have h2 : (AggArg.zero ty).operand? = none := rfl
    rw [List.filterMap_cons_none (f := fun x => (AggArg.mapOp g x).operand?) h1,
      List.filterMap_cons_none (f := AggArg.operand?) h2, filterMap_operand_mapOp g args]

theorem HInst.ops_mapOps (g : Operand → Operand) (i : HInst) : (i.mapOps g).ops = i.ops.map g := by
  cases i with
  | base i => cases i <;> simp [HInst.mapOps, HInst.ops, Inst.mapOps, Inst.args]
  | aggMake ty args => simpa [HInst.mapOps, HInst.ops] using filterMap_operand_mapOp g args
  | enumMake name variant args => simpa [HInst.mapOps, HInst.ops] using filterMap_operand_mapOp g args
  | _ => simp [HInst.mapOps, HInst.ops]

theorem HTerm.ops_mapOps (g : Operand → Operand) (t : HTerm) : (t.mapOps g).ops = t.ops.map g := by
  cases t with
  | base t => cases t <;> simp [HTerm.mapOps, HTerm.ops, Term.mapOps, Term.args, Function.comp_def]
  | _ => simp [HTerm.mapOps, HTerm.ops]

/-! ## The relation between the runs -/

/-- Some operand of `f` is the value `k`. -/
def Mentions (f : HFunc) (k : Nat) : Prop :=
  ∃ b ∈ f.blocks, (∃ φ ∈ b.phis, ∃ q ∈ φ.incoming, q.1 = .var k) ∨ (∃ s ∈ b.body, .var k ∈ s.inst.ops) ∨
    .var k ∈ b.term.ops

theorem occurs_of_mentions {f : HFunc} {k : Nat} (h : Mentions f k) : occurs f k = true := by
  obtain ⟨b, hb, hm⟩ := h
  simp only [occurs, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨b, hb, ?_⟩
  rcases hm with ⟨φ, hφ, q, hq, hqk⟩ | ⟨s, hs, hk⟩ | hk
  · exact .inl (.inl ⟨φ, hφ, q, hq, by rw [hqk]⟩)
  · exact .inl (.inr ⟨s, hs, .var k, hk, rfl⟩)
  · exact .inr ⟨.var k, hk, rfl⟩

/-- The output's environment has the input's values for every value an operand of the output reads. -/
def ER (f' : HFunc) (e' e : HEnv) : Prop := ∀ k, Mentions f' k → e'[k]? = e[k]?

/-- The input's environment has the immediate's value for every value the plans replace. -/
def PV (σ : List (Nat × Operand)) (e : HEnv) : Prop := ∀ x o, σ.lookup x = some o → e[x]? = H.evalOp {} o

theorem ER.insert {f' : HFunc} {e' e : HEnv} (h : ER f' e' e) (k : Nat) (v : H.Val) :
    ER f' (e'.insert k v) (e.insert k v) := by
  intro j hj
  rw [insert_get, insert_get]
  by_cases hk : k = j
  · simp [hk]
  · simp only [hk, ↓reduceIte]; exact h j hj

/-- The input binds a value the output never reads. -/
theorem ER.insert_right {f' : HFunc} {e' e : HEnv} (h : ER f' e' e) {k : Nat} (hk : ¬ Mentions f' k) (v : H.Val) :
    ER f' e' (e.insert k v) := by
  intro j hj
  rw [insert_get]
  have : k ≠ j := fun hkj => hk (hkj ▸ hj)
  simp only [this, ↓reduceIte]; exact h j hj

theorem PV.insert {σ : List (Nat × Operand)} {e : HEnv} (h : PV σ e) {k : Nat} (hk : σ.lookup k = none) (v : H.Val) :
    PV σ (e.insert k v) := by
  intro x o hx
  rw [insert_get]
  have : k ≠ x := fun hkx => by rw [hkx, hx] at hk; cases hk
  simp only [this, ↓reduceIte]; exact h x o hx


/-! ## Binding -/

/-- Bind a value to a key, as `bindVals` does. -/
def ins (env : HEnv) (x : (Nat × Ty) × H.Val) : HEnv := env.insert x.1.1 x.2

theorem foldl_ins_er {M : Nat → Prop} :
    ∀ (zs : List ((Nat × Ty) × H.Val)) {e' e : HEnv}, (∀ k, M k → e'[k]? = e[k]?) →
      ∀ k, M k → (zs.foldl ins e')[k]? = (zs.foldl ins e)[k]?
  | [], _, _, h => h
  | z :: zs, e', e, h => by
    refine foldl_ins_er zs (fun k hk => ?_)
    simp only [ins, insert_get]
    by_cases hz : z.1.1 = k
    · simp [hz]
    · simp only [hz, ↓reduceIte]; exact h k hk

/-- The output binds the entries of a selection, the input all of them; the input's others are not read by the output. -/
theorem foldl_sel_er {β : Type} (kept : β → Bool) {M : Nat → Prop} :
    ∀ (ps : List β) (xs : List (Nat × Ty)) (vs : List H.Val) {e' e : HEnv},
      xs.length = ps.length → (∀ z ∈ ps.zip xs, kept z.1 = false → ¬ M z.2.1) →
      (∀ k, M k → e'[k]? = e[k]?) →
      ∀ k, M k → (((selW kept ps xs).zip (selW kept ps vs)).foldl ins e')[k]? =
        ((xs.zip vs).foldl ins e)[k]?
  | [], [], _, _, _, _, _, h => h
  | [], _ :: _, _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | p :: ps, x :: xs, [], e', e, hl, hM, h => by
    simp only [selW, List.zip_nil_right, List.foldl_nil]
    exact h
  | p :: ps, x :: xs, v :: vs, e', e, hl, hM, h => by
    have hlen : xs.length = ps.length := by simpa using hl
    have hM' : ∀ z ∈ ps.zip xs, kept z.1 = false → ¬ M z.2.1 :=
      fun z hz => hM z (List.mem_cons_of_mem _ hz)
    cases hp : kept p
    · have hx : ¬ M x.1 := hM (p, x) (List.mem_cons_self ..) hp
      simp only [selW, hp, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.foldl_cons]
      refine foldl_sel_er kept ps xs vs hlen hM' (fun k hk => ?_)
      simp only [ins, insert_get]
      have : x.1 ≠ k := fun hxk => hx (hxk ▸ hk)
      simp only [this, ↓reduceIte]
      exact h k hk
    · simp only [selW, hp, ↓reduceIte, List.zip_cons_cons, List.foldl_cons]
      refine foldl_sel_er kept ps xs vs hlen hM' (fun k hk => ?_)
      simp only [ins, insert_get]
      by_cases hxk : x.1 = k
      · simp [hxk]
      · simp only [hxk, ↓reduceIte]; exact h k hk

theorem fits_of_sel {β : Type} (kept : β → Bool) (structs : List (String × List Ty)) :
    ∀ (ps : List β) (xs : List (Nat × Ty)) (vs : List H.Val), xs.length = ps.length →
      (∀ z ∈ ps.zip (xs.zip vs), kept z.1 = false → z.2.2.fitsIn structs z.2.1.2 = true) →
      (∀ z ∈ (selW kept ps xs).zip (selW kept ps vs), z.2.fitsIn structs z.1.2 = true) →
      ∀ z ∈ xs.zip vs, z.2.fitsIn structs z.1.2 = true
  | [], [], _, _, _, _, z, hz => by simp at hz
  | [], _ :: _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl
  | p :: ps, x :: xs, [], _, _, _, z, hz => by simp at hz
  | p :: ps, x :: xs, v :: vs, hl, hd, hs, z, hz => by
    have hlen : xs.length = ps.length := by simpa using hl
    have hd' : ∀ z ∈ ps.zip (xs.zip vs), kept z.1 = false → z.2.2.fitsIn structs z.2.1.2 = true :=
      fun z hz => hd z (by simp only [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hz)
    simp only [List.zip_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · cases hp : kept p
      · exact hd (p, x, v) (by simp) hp
      · have := hs (x, v) (by simp [selW, hp])
        exact this
    · refine fits_of_sel kept structs ps xs vs hlen hd' (fun z hz' => hs z ?_) z (by simpa using hz)
      cases hp : kept p <;> simp only [selW, hp, Bool.false_eq_true, ↓reduceIte, List.zip_cons_cons, List.mem_cons]
      · exact hz'
      · exact .inr hz'

/-- A bind of the selected entries of a list is a bind of the list that the output's reads see alike. -/
theorem bind_sel {β : Type} (kept : β → Bool) (structs : List (String × List Ty)) {M : Nat → Prop}
    (ps : List β) (xs : List (Nat × Ty)) (vs : List H.Val) {e' e : HEnv}
    (hlen : xs.length = ps.length) (hvl : xs.length = vs.length)
    (hfit : ∀ z ∈ ps.zip (xs.zip vs), kept z.1 = false → z.2.2.fitsIn structs z.2.1.2 = true)
    (hM : ∀ z ∈ ps.zip xs, kept z.1 = false → ¬ M z.2.1) (hER : ∀ k, M k → e'[k]? = e[k]?)
    {e₁' : HEnv} (hb : H.bindVals structs e' (selW kept ps xs) (selW kept ps vs) = some e₁') :
    ∃ e₁, H.bindVals structs e xs vs = some e₁ ∧ ∀ k, M k → e₁'[k]? = e₁[k]? := by
  obtain ⟨-, hf, rfl⟩ := AdceH.bindVals_iff.mp hb
  refine ⟨_, AdceH.bindVals_iff.mpr ⟨hvl, fits_of_sel kept structs ps xs vs hlen hfit hf, rfl⟩, ?_⟩
  exact foldl_sel_er kept ps xs vs hlen hM hER

/-- The same list bound on both sides. -/
theorem bind_same (structs : List (String × List Ty)) {M : Nat → Prop} (xs : List (Nat × Ty)) (vs : List H.Val)
    {e' e : HEnv} (hER : ∀ k, M k → e'[k]? = e[k]?) {e₁' : HEnv}
    (hb : H.bindVals structs e' xs vs = some e₁') :
    ∃ e₁, H.bindVals structs e xs vs = some e₁ ∧ ∀ k, M k → e₁'[k]? = e₁[k]? := by
  obtain ⟨hl, hf, rfl⟩ := AdceH.bindVals_iff.mp hb
  exact ⟨_, AdceH.bindVals_iff.mpr ⟨hl, hf, rfl⟩, foldl_ins_er _ hER⟩

/-- A bind that does not touch the replaced values keeps them. -/
theorem foldl_pv {σ : List (Nat × Operand)} :
    ∀ (zs : List ((Nat × Ty) × H.Val)) {e : HEnv}, PV σ e → (∀ z ∈ zs, σ.lookup z.1.1 = none) → PV σ (zs.foldl ins e)
  | [], _, h, _ => h
  | z :: zs, _, h, hz => foldl_pv zs (h.insert (hz z (List.mem_cons_self ..)) z.2)
      (fun z' hz' => hz z' (List.mem_cons_of_mem _ hz'))

/-! ## The conventions of the plans -/

/-- A call's arguments against the callee's parameter plan: a dropped one fits its type, one the plan replaces is the immediate's
    value. -/
def ArgsOk (structs : List (String × List Ty)) : List H.Val → List PParam → List Ty → Prop
  | a :: as, pp :: pps, t :: ts => (pp = .drop → a.fitsIn structs t = true) ∧
      (∀ o, pp.rep = some o → H.evalOp {} o = some a) ∧ ArgsOk structs as pps ts
  | [], [], [] => True
  | _, _, _ => False

/-- A call's results against the callee's lane plan: a lane the plan does not keep fits its type. -/
def RetsOk (structs : List (String × List Ty)) : List H.Val → List PLane → List Ty → Prop
  | v :: vs, l :: ls, t :: ts => (l ≠ .keep → v.fitsIn structs t = true) ∧ RetsOk structs vs ls ts
  | [], [], [] => True
  | _, _, _ => False

/-- The convention of a function with plan `p`: the output's arguments are the input's selected, the input's dropped arguments fit
    and its replaced ones are the immediates; the output's results are the input's selected, and its dropped ones fit; the states are
    equal. -/
def planConv (c : H.Ctx) (I : ExecutionEnv) (p : Plan) : Conv (Rel2.eqH c c I) where
  pre _ cl := ArgsOk c.structs cl.args p.params p.paramTys ∧ cl.args' = selP p.params cl.args ∧ cl.st' = cl.st
  rv _ _ _ r := RetsOk c.structs r.vals p.lanes p.retTys ∧ r.vals' = selL p.lanes r.vals ∧ r.st' = r.st

/-- A function with no plan keeps `CallLe`'s convention. -/
def convOf (c : H.Ctx) (I : ExecutionEnv) : Option Plan → Conv (Rel2.eqH c c I)
  | none => Conv.id (Rel2.eqH c c I)
  | some p => planConv c I p

/-- The table of conventions the plans give. -/
def K (P : Plans) (c : H.Ctx) (I : ExecutionEnv) (g : String) : Conv (Rel2.eqH c c I) := convOf c I (P.lookup g)

/-! ## What the check gives -/

theorem lookup_mem_pair {α β : Type} [BEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → ∃ a', (a', b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a', b') :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨a', List.mem_cons_self ..⟩
    · obtain ⟨a'', hm⟩ := lookup_mem_pair h
      exact ⟨a'', List.mem_cons_of_mem _ hm⟩

theorem noFwd_lanes {P : Plans} (h : noFwd P = true) {g : String} {p : Plan} (hg : P.lookup g = some p) :
    ∀ l ∈ p.lanes, ∀ i, l ≠ .fwd i := by
  obtain ⟨g', hm⟩ := lookup_mem_pair hg
  simp only [noFwd, List.all_eq_true] at h
  intro l hl i hli
  have := h (g', p) hm
  simp only at this
  have := this l hl
  subst hli
  simp at this

theorem fwdSub_nil {P : Plans} (h : noFwd P = true) (σc : List (Nat × Operand)) (f : HFunc) : fwdSub P σc f = [] := by
  unfold fwdSub
  rw [List.flatMap_eq_nil_iff]
  intro b _
  rw [List.flatMap_eq_nil_iff]
  intro s _
  cases hc : callOf s with
  | none => simp
  | some gas =>
    obtain ⟨g, as⟩ := gas
    simp only
    cases hp : P.lookup g with
    | none => simp
    | some p =>
      simp only
      rw [List.filterMap_eq_nil_iff]
      intro z hz
      obtain ⟨d, l⟩ := z
      have hl : l ∈ p.lanes := (List.of_mem_zip hz).2
      cases l with
      | keep => rfl
      | drop => rfl
      | fwd i => exact absurd rfl (noFwd_lanes h hp _ hl i)

theorem sigma_eq {P : Plans} {f : HFunc} (h : noFwd P = true) : sigma P f = constSub P f := by
  simp [sigma, fwdSub_nil h]

theorem paramsCheck_rep {f : HFunc} : ∀ {qs : List (Nat × Ty)} {pps : List PParam}, paramsCheck f qs pps = true →
    ∀ z ∈ qs.zip pps, ∀ o, z.2.rep = some o → o.isImm = true
  | [], [], _, z, hz, _, _ => by simp at hz
  | [], _ :: _, h, _, _, _, _ => by simp [paramsCheck] at h
  | _ :: _, [], h, _, _, _, _ => by simp [paramsCheck] at h
  | q :: qs, pp :: pps, h, z, hz, o, ho => by
    simp only [paramsCheck, Bool.and_eq_true] at h
    simp only [List.zip_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · cases pp with
      | keep => simp [PParam.rep] at ho
      | drop => simp [PParam.rep] at ho
      | fix o' =>
        simp only [PParam.rep, Option.some.injEq] at ho
        subst ho
        simpa using h.1
      | const o' =>
        simp only [PParam.rep, Option.some.injEq] at ho
        subst ho
        simp only [Bool.and_eq_true] at h
        exact h.1.1
    · exact paramsCheck_rep h.2 z hz o ho

theorem sigma_imm {P : Plans} {f : HFunc} (hn : noFwd P = true) (ho : ownOk P f = true) {x : Nat} {o : Operand}
    (h : (sigma P f).lookup x = some o) : o.isImm = true := by
  rw [sigma_eq hn] at h
  obtain ⟨x', hm⟩ := lookup_mem_pair h
  unfold constSub at hm
  cases hp : P.lookup f.name with
  | none => simp [hp] at hm
  | some p =>
    simp only [hp] at hm
    obtain ⟨z, hz, hzz⟩ := List.mem_filterMap.mp hm
    obtain ⟨q, pp⟩ := z
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hzz
    obtain ⟨o', ho', -, rfl⟩ := hzz
    have hck : paramsCheck f f.params p.params = true := by
      simp only [ownOk, hp, Bool.and_eq_true] at ho
      exact ho.1.1.2
    exact paramsCheck_rep hck (q, pp) hz o' ho'

/-- What `wf` gives, for the part of the proof that handles no forwarded lane. -/
structure Facts (P : Plans) (f : HFunc) : Prop where
  own : ownOk P f = true
  calls : callsOk P (sigma P f) f = true
  nofwd : noFwd P = true
  hP : hPre f = true
  dead : ∀ v ∈ dropIds P f, occurs (xform P f) v = false
  sigd : ∀ z ∈ sigma P f, z.1 ∉ dstIds f
  nodup : (f.params.map (·.1)).Nodup

theorem Facts.of_wf {P : Plans} {f : HFunc} (h : wf P f = true) : Facts P f := by
  simp only [wf, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h4, h5, fun v hv => ?_, fun z hz => ?_, of_decide_eq_true h8⟩
  · have := List.all_eq_true.mp h6 v hv
    simpa using this
  · have := List.all_eq_true.mp h7 z hz
    simpa using this

theorem lookup_none_of_not_key {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α}
    (h : ∀ z ∈ l, z.1 ≠ k) : l.lookup k = none := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [List.lookup]
    have hne : z.1 ≠ k := h z (List.mem_cons_self ..)
    have : (k == z.1) = false := by
      cases hh : (k == z.1)
      · rfl
      · exact absurd (eq_of_beq hh).symm hne
    simp only [this]
    exact ih fun z' hz' => h z' (List.mem_cons_of_mem _ hz')

/-- A value a phi or statement defines is no replaced value. -/
theorem Facts.lookup_dst {P : Plans} {f : HFunc} (F : Facts P f) {k : Nat} (hk : k ∈ dstIds f) :
    (sigma P f).lookup k = none :=
  lookup_none_of_not_key fun z hz hzk => F.sigd z hz (hzk ▸ hk)

/-! ## Agreement of the operands -/

/-- A replaced operand is the immediate, and a kept one is read from an environment the output's reads see alike. -/
theorem agree {σ : List (Nat × Operand)} {f' : HFunc} {e' e : HEnv} (hσ : ∀ x o, σ.lookup x = some o → o.isImm = true)
    (hE : ER f' e' e) (hV : PV σ e) {o : Operand} (hm : ∀ k, resolve σ o = .var k → Mentions f' k) :
    H.evalOp e' (resolve σ o) = H.evalOp e o := by
  cases o with
  | imm b n => rfl
  | var x =>
    cases hl : σ.lookup x with
    | none =>
      have hr : resolve σ (.var x) = .var x := by simp [resolve, hl]
      rw [hr]
      simp only [H.evalOp]
      exact hE x (hm x hr)
    | some o' =>
      have hr : resolve σ (.var x) = o' := by simp [resolve, hl]
      rw [hr]
      have hi := hσ x o' hl
      cases o' with
      | var _ => simp [Operand.isImm] at hi
      | imm b n =>
        have := hV x _ hl
        simp only [H.evalOp] at this ⊢
        exact this.symm

/-! ## Blocks and statements of the output -/

section out

variable {P : Plans} {f : HFunc}

theorem xform_block {id : Nat} {b' : HBlock} (h : hSyn.block? (xform P f) id = some b') :
    ∃ b, hSyn.block? f id = some b ∧ b' = xblock P (sigma P f) (P.lookup f.name) b := by
  simp only [Syn.block?, hSyn, xform] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none => simp [Function.comp_def, xblock, hf] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [Function.comp_def, xblock, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

theorem xform_head {e' : HBlock} (h : (xform P f).blocks.head? = some e') :
    ∃ e, f.blocks.head? = some e ∧ e' = xblock P (sigma P f) (P.lookup f.name) e := by
  simp only [xform] at h
  cases hf : f.blocks with
  | nil => simp [hf] at h
  | cons e es => simp [hf] at h; exact ⟨e, rfl, h.symm⟩

theorem xform_blocks : (xform P f).blocks = f.blocks.map (xblock P (sigma P f) (P.lookup f.name)) := rfl

theorem mentions_stmt {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {o : Operand}
    (ho : o ∈ (xstmt P (sigma P f) s).inst.ops) {k : Nat} (hk : o = .var k) : Mentions (xform P f) k :=
  ⟨xblock P (sigma P f) (P.lookup f.name) b, List.mem_map_of_mem hb,
    Or.inr (Or.inl ⟨xstmt P (sigma P f) s, List.mem_map_of_mem hs, hk ▸ ho⟩)⟩

theorem mentions_term {b : HBlock} (hb : b ∈ f.blocks) {o : Operand}
    (ho : o ∈ (xterm (sigma P f) (P.lookup f.name) b.term).ops) {k : Nat} (hk : o = .var k) :
    Mentions (xform P f) k :=
  ⟨xblock P (sigma P f) (P.lookup f.name) b, List.mem_map_of_mem hb, Or.inr (Or.inr (hk ▸ ho))⟩

theorem mentions_phi {b : HBlock} (hb : b ∈ f.blocks) {φ : Phi} (hφ : φ ∈ b.phis) {q : Operand × Nat}
    (hq : q ∈ φ.incoming) {k : Nat} (hk : resolve (sigma P f) q.1 = .var k) : Mentions (xform P f) k :=
  ⟨xblock P (sigma P f) (P.lookup f.name) b, List.mem_map_of_mem hb,
    Or.inl ⟨mapPhi (resolve (sigma P f)) φ, List.mem_map_of_mem hφ, (resolve (sigma P f) q.1, q.2),
      List.mem_map_of_mem (f := fun q : Operand × Nat => (resolve (sigma P f) q.1, q.2)) hq, hk⟩⟩

theorem callOf_inst {s : HStmt} {g : String} {as : List Operand} (h : callOf s = some (g, as)) :
    s.inst = .base (.call g as) := by
  unfold callOf at h
  split at h
  · next g' as' heq => cases h; exact heq
  · cases h

theorem xstmt_plain {σ : List (Nat × Operand)} {s : HStmt} (h : callOf s = none) : xstmt P σ s = s.mapOps (resolve σ) := by
  simp [xstmt, h]

theorem xstmt_unplanned {σ : List (Nat × Operand)} {s : HStmt} {g : String} {as : List Operand}
    (h : callOf s = some (g, as)) (hp : P.lookup g = none) : xstmt P σ s = s.mapOps (resolve σ) := by
  simp [xstmt, h, hp]

theorem xstmt_planned {σ : List (Nat × Operand)} {s : HStmt} {g : String} {as : List Operand} {p : Plan}
    (h : callOf s = some (g, as)) (hp : P.lookup g = some p) :
    xstmt P σ s = ⟨selL p.lanes s.dsts, .base (.call g (selP p.params (as.map (resolve σ))))⟩ := by
  simp [xstmt, h, hp]

end out

/-- A call is stuck in the single-statement relation: calls have their own constructors. -/
theorem hstep_not_call {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {s : HStmt}
    {r : SRes H.Val H.State H.Outcome} (h : HStep c I env st s r) {g : String} {as : List Operand} :
    s.inst ≠ .base (.call g as) := by
  intro hc
  cases h with
  | ok hi => rw [hc] at hi; simp [H.stepInst] at hi
  | exit hi => rw [hc] at hi; simp [H.stepInst] at hi
  | ub hi => rw [hc] at hi; simp [H.stepInst] at hi
  | alloca hs => rw [hc] at hs; cases hs
  | objAlloc hs => rw [hc] at hs; cases hs
  | malloc hs => rw [hc] at hs; cases hs
  | exhausted hs => rw [hc] at hs; cases hs

/-! ## Operands against the checks -/

theorem mapM_some_of_forall {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b) → ∃ bs, l.mapM f = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, hbs⟩ := mapM_some_of_forall (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    exact ⟨b :: bs, by rw [List.mapM_cons, hb, hbs]; rfl⟩

theorem mapM_cons_some {α β : Type} {f : α → Option β} {a : α} {l : List α} {vs : List β}
    (h : (a :: l).mapM f = some vs) : ∃ v vs', f a = some v ∧ l.mapM f = some vs' ∧ vs = v :: vs' := by
  rw [List.mapM_cons] at h
  rcases hv : f a with _ | v
  · rw [hv] at h; simp at h
  rcases hl : l.mapM f with _ | vs'
  · rw [hv, hl] at h; simp at h
  rw [hv, hl] at h
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  exact ⟨v, vs', rfl, rfl, h.symm⟩

/-- A value of an operand the type check passes fits the type. -/
theorem opFits_fits {structs : List (String × List Ty)} {f : HFunc} {e : HEnv} {o : Operand} {T : Ty} {v : H.Val}
    (h : opFits f o T = true) (hok : OperandOk f structs e o) (hv : H.evalOp e o = some v) :
    v.fitsIn structs T = true := by
  cases o with
  | imm bits n =>
    have hv' : v = .int bits n := (Option.some.inj hv).symm
    subst hv'
    simp only [opFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hn⟩ := h
    simp [H.Val.fitsIn, hn]
  | var x =>
    obtain ⟨val, hval, hfit⟩ := hok
    obtain rfl : val = v := Option.some.inj (hval.symm.trans hv)
    have hl : f.decls.lookup x = some T := by simpa [opFits] using h
    exact hfit x T rfl (decl_of_lookup hl)

/-- An operand that resolves to an immediate has the immediate's value. -/
theorem evalOp_resolve_imm {σ : List (Nat × Operand)} {e : HEnv} (hV : PV σ e) {a o : Operand} {v : H.Val}
    (hr : resolve σ a = o) (hi : o.isImm = true) (hv : H.evalOp e a = some v) : H.evalOp {} o = some v := by
  cases a with
  | imm b n =>
    simp only [resolve] at hr
    subst hr
    exact hv
  | var x =>
    cases hl : σ.lookup x with
    | none => simp [resolve, hl] at hr; subst hr; simp [Operand.isImm] at hi
    | some o' =>
      have : resolve σ (.var x) = o' := by simp [resolve, hl]
      rw [this] at hr
      subst hr
      have := hV x _ hl
      simp only [H.evalOp] at hv
      rw [← this]; exact hv

/-- What `argsCheck` and the operands' values say about the callee's `pre`. -/
theorem argsOk_of_check {structs : List (String × List Ty)} {f : HFunc} {σ : List (Nat × Operand)} {e : HEnv}
    (hV : PV σ e) :
    ∀ {as : List Operand} {pps : List PParam} {ts : List Ty} {vs : List H.Val}, argsCheck f σ as pps ts = true →
      (∀ o ∈ as, OperandOk f structs e o) → as.mapM (H.evalOp e) = some vs → ArgsOk structs vs pps ts
  | [], [], [], vs, _, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; trivial
  | [], [], _ :: _, _, h, _, _ => by simp [argsCheck] at h
  | [], _ :: _, _, _, h, _, _ => by simp [argsCheck] at h
  | _ :: _, [], _, _, h, _, _ => by simp [argsCheck] at h
  | _ :: _, _ :: _, [], _, h, _, _ => by simp [argsCheck] at h
  | a :: as, pp :: pps, t :: ts, vs, h, hok, hm => by
    obtain ⟨v, vs', hv, hvs, rfl⟩ := mapM_cons_some hm
    simp only [argsCheck, Bool.and_eq_true] at h
    refine ⟨fun hd => ?_, fun o ho => ?_, argsOk_of_check hV h.2
      (fun o' ho' => hok o' (List.mem_cons_of_mem _ ho')) hvs⟩
    · subst hd
      simp only [PParam.rep] at h
      exact opFits_fits h.1 (hok a (List.mem_cons_self ..)) hv
    · rw [ho] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hra, hio⟩, -⟩ := h
      exact evalOp_resolve_imm hV hra hio hv

theorem retsOk_length {structs : List (String × List Ty)} :
    ∀ {vs : List H.Val} {ls : List PLane} {ts : List Ty}, RetsOk structs vs ls ts → vs.length = ls.length
  | [], [], [], _ => rfl
  | [], [], _ :: _, h => by simp [RetsOk] at h
  | [], _ :: _, _, h => by simp [RetsOk] at h
  | _ :: _, [], _, h => by simp [RetsOk] at h
  | _ :: _, _ :: _, [], h => by simp [RetsOk] at h
  | _ :: vs, _ :: ls, _ :: ts, h => by
    simp only [List.length_cons, retsOk_length h.2]

theorem dstsCheck_length : ∀ {ds : List (Nat × Ty)} {ls : List PLane} {ts : List Ty},
    dstsCheck ds ls ts = true → ds.length = ls.length
  | [], [], [], _ => rfl
  | [], [], _ :: _, h => by simp [dstsCheck] at h
  | [], _ :: _, _, h => by simp [dstsCheck] at h
  | _ :: _, [], _, h => by simp [dstsCheck] at h
  | _ :: _, _ :: _, [], h => by simp [dstsCheck] at h
  | _ :: ds, _ :: ls, _ :: ts, h => by
    simp only [dstsCheck, Bool.and_eq_true] at h
    simp only [List.length_cons, dstsCheck_length h.2]

theorem fit_of_checks {structs : List (String × List Ty)} :
    ∀ {ds : List (Nat × Ty)} {ls : List PLane} {ts : List Ty} {rs : List H.Val},
      dstsCheck ds ls ts = true → RetsOk structs rs ls ts →
      ∀ z ∈ ls.zip (ds.zip rs), z.1.kept = false → z.2.2.fitsIn structs z.2.1.2 = true := by
  intro ds
  induction ds with
  | nil => intro ls ts rs hc hr z hz; cases ls <;> simp_all
  | cons d ds ih =>
    intro ls ts rs hc hr z hz hk
    cases ls with
    | nil => simp [dstsCheck] at hc
    | cons l ls =>
      cases ts with
      | nil => simp [dstsCheck] at hc
      | cons t ts =>
        cases rs with
        | nil => simp [RetsOk] at hr
        | cons r rs =>
          simp only [dstsCheck, Bool.and_eq_true] at hc
          obtain ⟨hl, hr'⟩ := hr
          simp only [List.zip_cons_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · have hne : l ≠ .keep := by
              intro h; subst h; simp [PLane.kept] at hk
            have hdt : d.2 = t := by
              cases l with
              | keep => exact absurd rfl hne
              | drop => simpa using hc.1
              | fwd i => simpa using hc.1
            simp only [hdt]
            exact hl hne
          · exact ih hc.2 hr' z hz hk

/-- What a `ret`'s operands, their values and the lane check say about the callee's results. -/
theorem retsOk_of_check {structs : List (String × List Ty)} {f : HFunc} {e : HEnv} :
    ∀ {os : List Operand} {ls : List PLane} {ts : List Ty} {vs : List H.Val}, retCheck f os ls ts = true →
      (∀ o ∈ os, OperandOk f structs e o) → os.mapM (H.evalOp e) = some vs → RetsOk structs vs ls ts := by
  intro os
  induction os with
  | nil =>
    intro ls ts vs hc _ hm
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hm
    subst hm
    cases ls <;> cases ts <;> simp_all [retCheck, RetsOk]
  | cons o os ih =>
    intro ls ts vs hc hok hm
    obtain ⟨v, vs', hv, hvs, rfl⟩ := mapM_cons_some hm
    cases ls with
    | nil => simp [retCheck] at hc
    | cons l ls =>
      cases ts with
      | nil => simp [retCheck] at hc
      | cons t ts =>
        simp only [retCheck, Bool.and_eq_true] at hc
        refine ⟨fun hne => ?_, ih hc.2 (fun o' ho' => hok o' (List.mem_cons_of_mem _ ho')) hvs⟩
        cases l with
        | keep => exact absurd rfl hne
        | drop => exact opFits_fits hc.1 (hok o (List.mem_cons_self ..)) hv
        | fwd i =>
          simp only [Bool.and_eq_true] at hc
          exact opFits_fits hc.1.1 (hok o (List.mem_cons_self ..)) hv

/-! ## A call -/

section head

variable {c : H.Ctx} {I : ExecutionEnv} {P : Plans} {f : HFunc}

theorem mem_dstIds {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {d : Nat × Ty} (hd : d ∈ s.dsts) :
    d.1 ∈ dstIds f :=
  List.mem_flatMap.mpr ⟨b, hb, List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, List.mem_map_of_mem hd⟩)⟩

theorem mem_dstIds_phi {b : HBlock} (hb : b ∈ f.blocks) {φ : Phi} (hφ : φ ∈ b.phis) : φ.dst ∈ dstIds f :=
  List.mem_flatMap.mpr ⟨b, hb, List.mem_append_left _ (List.mem_map_of_mem hφ)⟩

theorem pv_bind {structs : List (String × List Ty)} {σ : List (Nat × Operand)} {e e₁ : HEnv} (hV : PV σ e)
    {ds : List (Nat × Ty)} {vs : List H.Val} (hb : H.bindVals structs e ds vs = some e₁)
    (hσ : ∀ d ∈ ds, σ.lookup d.1 = none) : PV σ e₁ := by
  obtain ⟨-, -, rfl⟩ := AdceH.bindVals_iff.mp hb
  exact foldl_pv _ hV (fun z hz => hσ z.1 (List.of_mem_zip hz).1)

theorem calls_stmt (F : Facts P f) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {g : String}
    {as : List Operand} {p : Plan} (hcall : callOf s = some (g, as)) (hp : P.lookup g = some p) :
    argsCheck f (sigma P f) as p.params p.paramTys = true ∧ dstsCheck s.dsts p.lanes p.retTys = true := by
  have := List.all_eq_true.mp (List.all_eq_true.mp F.calls b hb) s hs
  simp only [hcall, hp, Bool.and_eq_true] at this
  exact ⟨this.1.1, this.1.2⟩

/-- A dropped result lane is a value the output never reads. -/
theorem dropped_dst (F : Facts P f) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {g : String}
    {as : List Operand} {p : Plan} (hcall : callOf s = some (g, as)) (hp : P.lookup g = some p) :
    ∀ z ∈ p.lanes.zip s.dsts, z.1.kept = false → ¬ Mentions (xform P f) z.2.1 := by
  intro z hz hk hm
  have hz' : (z.2, z.1) ∈ s.dsts.zip p.lanes := by
    have := List.mem_map_of_mem (f := Prod.swap) hz
    rwa [List.zip_swap] at this
  have hl : z.1 ∈ p.lanes := (List.of_mem_zip hz).1
  have hdrop : z.1 = .drop := by
    cases hz1 : z.1 with
    | keep => rw [hz1] at hk; simp [PLane.kept] at hk
    | drop => rfl
    | fwd i => exact absurd hz1 (noFwd_lanes F.nofwd hp _ hl i)
  have hmem : z.2.1 ∈ dropIds P f := by
    unfold dropIds
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨s, hs, ?_⟩⟩)
    simp only [hcall, hp]
    exact List.mem_filterMap.mpr ⟨(z.2, z.1), hz', by simp [hdrop]⟩
  have := F.dead _ hmem
  rw [occurs_of_mentions hm] at this
  cases this

theorem call_args_inst {s : HStmt} {g : String} {as : List Operand} (h : s.inst = .base (.call g as)) :
    s.inst.args = as := by
  rw [h]; rfl

/-- The output calls a planned callee with the input's kept arguments: the input evaluates all of them, and the callee's `pre`
    holds. -/
theorem call_pre_planned (F : Facts P f) {bid : Nat} {blk : HBlock} (hbf : f.block? bid = some blk)
    (hr : (f.dom.reach.find? bid).isSome = true) {k : Nat} {s : HStmt} (hsk : blk.body[k]? = some s) {g : String}
    {as : List Operand} {p : Plan} (hcall : callOf s = some (g, as)) (hp : P.lookup g = some p)
    {e' e : HEnv} {st : H.State} {vs' : List H.Val} (hE : ER (xform P f) e' e) (hV : PV (sigma P f) e)
    (hpi : PointInv f c.structs bid k e)
    (ha : (selP p.params (as.map (resolve (sigma P f)))).mapM (H.evalOp e') = some vs') :
    ∃ vs, as.mapM (H.evalOp e) = some vs ∧ (K P c I g).pre () ⟨vs', st, vs, st⟩ := by
  have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hbf
  have hsm : s ∈ blk.body := List.mem_of_getElem? hsk
  have hinst := callOf_inst hcall
  have hok := stmt_uses F.hP hbf hr hsk hpi
  rw [call_args_inst hinst] at hok
  obtain ⟨vs, hvs⟩ := mapM_some_of_forall (f := H.evalOp e)
    (fun o ho => by obtain ⟨v, hv, -⟩ := hok o ho; exact ⟨v, hv⟩)
  have hag : ∀ o ∈ selP p.params as, H.evalOp e' (resolve (sigma P f) o) = H.evalOp e o := by
    intro o ho
    refine agree (fun x o h => sigma_imm F.nofwd F.own h) hE hV (fun k hk => ?_)
    refine mentions_stmt hbm hsm (o := resolve (sigma P f) o) ?_ hk
    rw [xstmt_planned hcall hp]
    show _ ∈ selP p.params (as.map (resolve (sigma P f)))
    rw [selP_map]
    exact List.mem_map_of_mem ho
  rw [selP_map] at ha
  rw [mapM_agree (H.evalOp e') (H.evalOp e) _ _ hag] at ha
  have hvs' : vs' = selP p.params vs := Option.some.inj (ha.symm.trans (mapM_selP p.params hvs))
  refine ⟨vs, hvs, ?_⟩
  have hargs := (calls_stmt F hbm hsm hcall hp).1
  have hpre := argsOk_of_check (structs := c.structs) hV hargs hok hvs
  simp only [K, hp, convOf, planConv]
  exact ⟨hpre, hvs', by simp⟩

/-- The callee returned: the input binds its results, the output's reads see the same. -/
theorem call_bind_planned (F : Facts P f) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {g : String}
    {as : List Operand} {p : Plan} (hcall : callOf s = some (g, as)) (hp : P.lookup g = some p) {e' e : HEnv}
    {rs rs' : List H.Val} {e₁' : HEnv} (hE : ER (xform P f) e' e) (hV : PV (sigma P f) e)
    (hrets : RetsOk c.structs rs p.lanes p.retTys) (hrs : rs' = selL p.lanes rs)
    (hbv : H.bindVals c.structs e' (selL p.lanes s.dsts) rs' = some e₁') :
    ∃ e₁, H.bindVals c.structs e s.dsts rs = some e₁ ∧ ER (xform P f) e₁' e₁ ∧ PV (sigma P f) e₁ := by
  have hchk := (calls_stmt F hb hs hcall hp).2
  have hlen : s.dsts.length = p.lanes.length := dstsCheck_length hchk
  have hvl : s.dsts.length = rs.length := hlen.trans (retsOk_length hrets).symm
  subst hrs
  obtain ⟨e₁, hb₁, hER⟩ := bind_sel PLane.kept c.structs p.lanes s.dsts rs hlen hvl
    (fun z hz hk => fit_of_checks hchk hrets z hz hk) (dropped_dst F hb hs hcall hp) hE hbv
  exact ⟨e₁, hb₁, hER, pv_bind hV hb₁ (fun d hd => F.lookup_dst (mem_dstIds hb hs hd))⟩

theorem agree_stmt (F : Facts P f) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body)
    (hx : xstmt P (sigma P f) s = s.mapOps (resolve (sigma P f))) {e' e : HEnv} (hE : ER (xform P f) e' e)
    (hV : PV (sigma P f) e) : ∀ o ∈ s.inst.ops, H.evalOp e' (resolve (sigma P f) o) = H.evalOp e o := by
  intro o ho
  refine agree (fun x o h => sigma_imm F.nofwd F.own h) hE hV (fun k hk => ?_)
  refine mentions_stmt hb hs (o := resolve (sigma P f) o) ?_ hk
  rw [hx]
  show _ ∈ (s.inst.mapOps (resolve (sigma P f))).ops
  rw [HInst.ops_mapOps]
  exact List.mem_map_of_mem ho

/-- The input binds what the output binds, a statement that is the same on both sides. -/
theorem bind_env (F : Facts P f) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body) {e' e e₁' : HEnv}
    {vs : List H.Val} (hE : ER (xform P f) e' e) (hV : PV (sigma P f) e)
    (hbv : H.bindVals c.structs e' s.dsts vs = some e₁') :
    ∃ e₁, H.bindVals c.structs e s.dsts vs = some e₁ ∧ ER (xform P f) e₁' e₁ ∧ PV (sigma P f) e₁ := by
  obtain ⟨e₁, hb₁, hER⟩ := bind_same c.structs s.dsts vs hE hbv
  exact ⟨e₁, hb₁, hER, pv_bind hV hb₁ (fun d hd => F.lookup_dst (mem_dstIds hb hs hd))⟩

theorem forall₂_eq_eq {α : Type} : ∀ {a b : List α}, List.Forall₂ Eq a b → a = b
  | _, _, .nil => rfl
  | _, _, .cons h hs => by rw [h, forall₂_eq_eq hs]

theorem forall₂_eq_refl {α : Type} : ∀ l : List α, List.Forall₂ Eq l l
  | [] => .nil
  | _ :: l => .cons rfl (forall₂_eq_refl l)

/-- How the runs of a block's statements are related: equal states and halts, related environments. -/
def BodyRel (f' : HFunc) (σ : List (Nat × Operand)) : BOut H.Val H.State H.Outcome → BOut H.Val H.State H.Outcome → Prop
  | .cont e₂' st₂', .cont e₂ st₂ => ER f' e₂' e₂ ∧ PV σ e₂ ∧ st₂' = st₂
  | .halt x', .halt x => x' = x
  | _, _ => False

/-- The input halts in an excuse, or the runs are related. -/
def BodyRef (f' : HFunc) (σ : List (Nat × Operand)) (o' o : BOut H.Val H.State H.Outcome) : Prop :=
  (∃ x, o = .halt x ∧ (x = .ub ∨ x = .exhausted)) ∨ BodyRel f' σ o' o

/-- The statements of a block, with the plans' signatures at the calls, run in the output as in the input. -/
theorem body_sim {C' C : CallRel (HLang c I)} (F : Facts P f) (hC : CallLeConv (K P c I) C' C) {bid : Nat}
    {blk : HBlock} (hbf : f.block? bid = some blk) (hr : (f.dom.reach.find? bid).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e' e : HEnv} {st : H.State}
      {o' : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → ER (xform P f) e' e → PV (sigma P f) e → PointInv f c.structs bid k e →
      ExecBodyO (HLang c I) C' e' (l.map (xstmt P (sigma P f))) st o' →
      ∃ o, ExecBodyO (HLang c I) C e l st o ∧ BodyRef (xform P f) (sigma P f) o' o := by
  have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hbf
  intro l
  induction l with
  | nil =>
    intro k post e' e st o' hd hE hV hpi h
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.cont e st, .nil, .inr ⟨hE, hV, rfl⟩⟩
  | cons s rest ih =>
    intro k post e' e st o' hd hE hV hpi h
    simp only [List.map_cons] at h
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have hsm : s ∈ blk.body := List.mem_of_getElem? hsk
    have finish : ∀ {e₁' e₁ : HEnv} {st₁ : H.State} {vs : List H.Val},
        H.bindVals c.structs e s.dsts vs = some e₁ → ER (xform P f) e₁' e₁ → PV (sigma P f) e₁ →
        (∀ o₂, ExecBodyO (HLang c I) C e₁ rest st₁ o₂ → ExecBodyO (HLang c I) C e (s :: rest) st o₂) →
        ExecBodyO (HLang c I) C' e₁' (rest.map (xstmt P (sigma P f))) st₁ o' →
        ∃ o, ExecBodyO (HLang c I) C e (s :: rest) st o ∧ BodyRef (xform P f) (sigma P f) o' o := by
      intro e₁' e₁ st₁ vs hbv hE₁ hV₁ mk hrest
      obtain ⟨o, ho, hrel⟩ := ih hd' hE₁ hV₁ (point_succ F.hP hbf hsk hpi hbv) hrest
      exact ⟨o, mk o ho, hrel⟩
    rcases hcall : callOf s with _ | ⟨g, as⟩
    · -- not a call
      have hx := xstmt_plain (P := P) (σ := sigma P f) hcall
      rw [hx] at h
      have hag := agree_stmt F hbm hsm hx hE hV
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁', hs', hbv', hrr⟩ | ⟨x, hs', rfl⟩ |
          ⟨g', as', vs, rs, st₁, e₁', hi, ha, hc, hbv', hrr⟩ | ⟨g', as', vs, x, hi, ha, hc, rfl⟩
      · have hs0 := hstep_mapOps hag hs'
        obtain ⟨e₁, hb₁, hE₁, hV₁⟩ := bind_env F hbm hsm hE hV hbv'
        exact finish hb₁ hE₁ hV₁ (fun o₂ ho => .step hs0 hb₁ ho) hrr
      · exact ⟨_, .halt (hstep_mapOps hag hs'), .inr rfl⟩
      · obtain ⟨as₀, hsi, -⟩ := S11a.HInst.mapOps_eq_call (g := resolve (sigma P f)) (i := s.inst) hi
        simp [callOf, hsi] at hcall
      · obtain ⟨as₀, hsi, -⟩ := S11a.HInst.mapOps_eq_call (g := resolve (sigma P f)) (i := s.inst) hi
        simp [callOf, hsi] at hcall
    · have hinst := callOf_inst hcall
      rcases hp : P.lookup g with _ | p
      · -- a call of a function with no plan
        have hx := xstmt_unplanned (σ := sigma P f) hcall hp
        rw [hx] at h
        have hag := agree_stmt F hbm hsm hx hE hV
        have hmi : (s.mapOps (resolve (sigma P f))).inst =
            .base (.call g (as.map (resolve (sigma P f)))) := by
          simp [HStmt.mapOps, hinst, HInst.mapOps, Inst.mapOps]
        have hpre : (K P c I g).pre () ⟨[], st, [], st⟩ := by
          simp only [K, hp, convOf, Conv.id]
          exact ⟨.nil, rfl⟩
        rcases S11a.execBody_full h with ⟨vs, st₁, e₁', hs', hbv', hrr⟩ | ⟨x, hs', rfl⟩ |
            ⟨g', as', vs, rs, st₁, e₁', hi, ha, hc, hbv', hrr⟩ | ⟨g', as', vs, x, hi, ha, hc, rfl⟩
        · exact absurd hmi (hstep_not_call hs')
        · exact absurd hmi (hstep_not_call hs')
        · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := resolve (sigma P f)) (i := s.inst) hi
          rw [hinst] at hsi
          simp only [HInst.base.injEq, Inst.call.injEq] at hsi
          obtain ⟨rfl, rfl⟩ := hsi
          have ha' : as.mapM (H.evalOp e) = some vs := by
            rw [← mapM_agree (H.evalOp e') (H.evalOp e) (resolve (sigma P f)) as
              (fun o ho => hag o (by simp [hinst, HInst.ops, Inst.args, ho]))]
            exact ha
          have hpre' : (K P c I g).pre () ⟨vs, st, vs, st⟩ := by
            simp only [K, hp, convOf, Conv.id]
            exact ⟨forall₂_eq_refl vs, rfl⟩
          obtain ⟨o, hco, hrf⟩ := hC g () ⟨vs, st, vs, st⟩ (.ret rs st₁) hpre' hc
          simp only [K, hp, convOf] at hrf
          replace hrf := (Conv.id_ref (Rel2.eqH c c I) () _ _ _).mp hrf
          rcases hrf with ⟨x, rfl, hx⟩ | hrf
          · exact ⟨_, .callHalt (hSyn_call.mpr hinst) ha' hco, .inl ⟨x, rfl, hx⟩⟩
          · cases o with
            | halt x => simp [Rel2.fres] at hrf
            | ret rs₂ st₂ =>
              obtain ⟨ρ', hle', hv, hs⟩ := hrf
              obtain rfl := forall₂_eq_eq hv
              obtain rfl : st₁ = st₂ := hs
              obtain ⟨e₁, hb₁, hE₁, hV₁⟩ := bind_env F hbm hsm hE hV hbv'
              exact finish hb₁ hE₁ hV₁ (fun o₂ ho => .call (hSyn_call.mpr hinst) ha' hco hb₁ ho) hrr
        · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := resolve (sigma P f)) (i := s.inst) hi
          rw [hinst] at hsi
          simp only [HInst.base.injEq, Inst.call.injEq] at hsi
          obtain ⟨rfl, rfl⟩ := hsi
          have ha' : as.mapM (H.evalOp e) = some vs := by
            rw [← mapM_agree (H.evalOp e') (H.evalOp e) (resolve (sigma P f)) as
              (fun o ho => hag o (by simp [hinst, HInst.ops, Inst.args, ho]))]
            exact ha
          have hpre' : (K P c I g).pre () ⟨vs, st, vs, st⟩ := by
            simp only [K, hp, convOf, Conv.id]
            exact ⟨forall₂_eq_refl vs, rfl⟩
          obtain ⟨o, hco, hrf⟩ := hC g () ⟨vs, st, vs, st⟩ (.halt x) hpre' hc
          simp only [K, hp, convOf] at hrf
          replace hrf := (Conv.id_ref (Rel2.eqH c c I) () _ _ _).mp hrf
          rcases hrf with ⟨y, rfl, hy⟩ | hrf
          · exact ⟨_, .callHalt (hSyn_call.mpr hinst) ha' hco, .inl ⟨y, rfl, hy⟩⟩
          · cases o with
            | ret rs st₂ => simp [Rel2.fres] at hrf
            | halt y => exact ⟨_, .callHalt (hSyn_call.mpr hinst) ha' hco, .inr hrf⟩
      · -- a call of a function with plan `p`
        have hx := xstmt_planned (σ := sigma P f) hcall hp
        rw [hx] at h
        rcases S11a.execBody_full h with ⟨vs, st₁, e₁', hs', hbv', hrr⟩ | ⟨x, hs', rfl⟩ |
            ⟨g', as', vs', rs', st₁', e₁', hi, ha, hc, hbv', hrr⟩ | ⟨g', as', vs', x, hi, ha, hc, rfl⟩
        · exact absurd rfl (hstep_not_call hs')
        · exact absurd rfl (hstep_not_call hs')
        · simp only [HInst.base.injEq, Inst.call.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨vs, hvs, hpre⟩ := call_pre_planned F hbf hr hsk hcall hp hE hV hpi ha
          obtain ⟨o, hco, hrf⟩ := hC g () ⟨vs', st, vs, st⟩ (.ret rs' st₁') hpre hc
          simp only [K, hp, convOf, Conv.ref] at hrf
          rcases hrf with ⟨x, rfl, hx⟩ | hrf
          · exact ⟨_, .callHalt (hSyn_call.mpr hinst) hvs hco, .inl ⟨x, rfl, hx⟩⟩
          · cases o with
            | halt x => simp [Conv.post] at hrf
            | ret rs st₂ =>
              obtain ⟨ρ₁, hle₁, hs, hrv⟩ := hrf
              obtain ⟨hrets, hrs, -⟩ := hrv
              obtain rfl : st₁' = st₂ := hs
              obtain ⟨e₁, hb₁, hE₁, hV₁⟩ := call_bind_planned F hbm hsm hcall hp hE hV hrets hrs hbv'
              exact finish hb₁ hE₁ hV₁ (fun o₂ ho => .call (hSyn_call.mpr hinst) hvs hco hb₁ ho) hrr
        · simp only [HInst.base.injEq, Inst.call.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨vs, hvs, hpre⟩ := call_pre_planned F hbf hr hsk hcall hp hE hV hpi ha
          obtain ⟨o, hco, hrf⟩ := hC g () ⟨vs', st, vs, st⟩ (.halt x) hpre hc
          simp only [K, hp, convOf, Conv.ref] at hrf
          rcases hrf with ⟨y, rfl, hy⟩ | hrf
          · exact ⟨_, .callHalt (hSyn_call.mpr hinst) hvs hco, .inl ⟨y, rfl, hy⟩⟩
          · cases o with
            | ret rs st₂ => simp [Conv.post] at hrf
            | halt y => exact ⟨_, .callHalt (hSyn_call.mpr hinst) hvs hco, .inr hrf⟩

/-! ## Blocks -/

/-- Entering a block: the output's phis take the input's values. -/
theorem enter_sim (F : Facts P f) {b : HBlock} (hbm : b ∈ f.blocks) {prev : Option Nat} {e' e e₁' : HEnv}
    (hE : ER (xform P f) e' e) (hV : PV (sigma P f) e)
    (h : H.enter c.structs e' prev (xblock P (sigma P f) (P.lookup f.name) b) = some e₁') :
    ∃ e₁, H.enter c.structs e prev b = some e₁ ∧ ER (xform P f) e₁' e₁ ∧ PV (sigma P f) e₁ := by
  rw [enter_phiVals] at h ⊢
  have hagree : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, prev = some q.2 →
      H.evalOp e' (resolve (sigma P f) q.1) = H.evalOp e q.1 :=
    fun φ hφ q hq _ => agree (fun x o h => sigma_imm F.nofwd F.own h) hE hV
      (fun k hk => mentions_phi hbm hφ hq hk)
  have hph : (xblock P (sigma P f) (P.lookup f.name) b).phis = b.phis.map (mapPhi (resolve (sigma P f))) := rfl
  rw [hph, MemLeg.phiVals_mapOps' prev b.phis hagree] at h
  rcases hv : phiVals e prev b.phis with _ | vs
  · rw [hv] at h; simp at h
  rw [hv] at h
  simp only [Option.bind_some] at h
  have hds : (b.phis.map (mapPhi (resolve (sigma P f)))).map (fun phi => (phi.dst, phi.ty)) =
      b.phis.map fun phi => (phi.dst, phi.ty) := by
    simp [List.map_map, Function.comp_def, mapPhi]
  rw [hds] at h
  obtain ⟨e₁, hb₁, hE₁⟩ := bind_same c.structs _ vs hE h
  refine ⟨e₁, ?_, hE₁, pv_bind hV hb₁ (fun d hd => ?_)⟩
  · simp only [Option.bind_some]; exact hb₁
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact F.lookup_dst (mem_dstIds_phi hbm hφ)

theorem xterm_not_ret {σ : List (Nat × Operand)} {own : Option Plan} {t : HTerm} (h : ∀ os, t ≠ .base (.ret os)) :
    xterm σ own t = t.mapOps (resolve σ) := by
  cases t with
  | base t => cases t <;> first | rfl | exact absurd rfl (h _)
  | _ => rfl

theorem xterm_none {σ : List (Nat × Operand)} (t : HTerm) : xterm σ none t = t.mapOps (resolve σ) := by
  cases t with
  | base t => cases t <;> rfl
  | _ => rfl

theorem agree_term (F : Facts P f) {b : HBlock} (hb : b ∈ f.blocks)
    (hx : xterm (sigma P f) (P.lookup f.name) b.term = b.term.mapOps (resolve (sigma P f))) {e' e : HEnv}
    (hE : ER (xform P f) e' e) (hV : PV (sigma P f) e) :
    ∀ o ∈ b.term.ops, H.evalOp e' (resolve (sigma P f) o) = H.evalOp e o := by
  intro o ho
  refine agree (fun x o h => sigma_imm F.nofwd F.own h) hE hV (fun k hk => ?_)
  refine mentions_term hb (o := resolve (sigma P f) o) ?_ hk
  rw [hx, HTerm.ops_mapOps]
  exact List.mem_map_of_mem ho

theorem stepTerm_ret_inv {I : ExecutionEnv} {env : HEnv} {st : H.State} {t : H.HTerm} {vals : List H.Val}
    (h : H.stepTerm I env st t = .ret vals) : ∃ os, t = .base (.ret os) := by
  cases t with
  | returnCode o l =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | revertWord s w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | returnWord w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | revertBareWord w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals cases h
  | base t =>
    cases t with
    | ret os => exact ⟨os, rfl⟩
    | _ =>
      all_goals simp only [H.stepTerm] at h
      all_goals (repeat' split at h)
      all_goals (try cases h)

theorem hTRes_ret {st : H.State} {x : H.TRes} {vs : List H.Val} {st' : H.State}
    (h : hTRes st x = some (.ret vs st')) : x = .ret vs ∧ st' = st := by
  cases x <;> simp_all [hTRes]

theorem HTerm.mapOps_eq_ret {g : Operand → Operand} {t : HTerm} {os' : List Operand}
    (h : t.mapOps g = .base (.ret os')) : ∃ os, t = .base (.ret os) := by
  cases t with
  | base t => cases t <;> first | exact ⟨_, rfl⟩ | simp [HTerm.mapOps, Term.mapOps] at h
  | _ => simp [HTerm.mapOps] at h

/-- How the results of the terminators are related: equal, or a `ret` of the plan's selection. -/
def TermRel (structs : List (String × List Ty)) (own : Option Plan) (r' r : TRes H.Val H.State H.Outcome) : Prop :=
  (r' = r ∧ (own = none ∨ ∀ vs st, r' ≠ .ret vs st)) ∨ ∃ p vs' st' vs st, own = some p ∧ r' = .ret vs' st' ∧ r = .ret vs st ∧
    RetsOk structs vs p.lanes p.retTys ∧ vs' = selL p.lanes vs ∧ st' = st

/-- The terminator of the output's block is the input's, up to the dropped lanes of a `ret`. -/
theorem term_sim (F : Facts P f) {bid : Nat} {blk : HBlock} (hbf : f.block? bid = some blk)
    (hr : (f.dom.reach.find? bid).isSome = true) {e' e : HEnv} {st : H.State} {r' : TRes H.Val H.State H.Outcome}
    (hE : ER (xform P f) e' e) (hV : PV (sigma P f) e) (hpi : PointInv f c.structs bid blk.body.length e)
    (h : hTRes st (H.stepTerm I e' st (xterm (sigma P f) (P.lookup f.name) blk.term)) = some r') :
    ∃ r, hTRes st (H.stepTerm I e st blk.term) = some r ∧ TermRel c.structs (P.lookup f.name) r' r := by
  have hbm : blk ∈ f.blocks := List.mem_of_find?_eq_some hbf
  by_cases hret : ∃ os, blk.term = .base (.ret os)
  · obtain ⟨os, hos⟩ := hret
    cases hown : P.lookup f.name with
    | none =>
      have hx : xterm (sigma P f) (P.lookup f.name) blk.term = blk.term.mapOps (resolve (sigma P f)) := by
        rw [hown]; exact xterm_none _
      rw [hx, stepTerm_mapOps I st (resolve (sigma P f)) blk.term (agree_term F hbm hx hE hV)] at h
      exact ⟨r', h, .inl ⟨rfl, .inl rfl⟩⟩
    | some p =>
      have hok := term_uses F.hP hbf hr hpi
      have hargs : blk.term.args = os := by rw [hos]; rfl
      rw [hargs] at hok
      obtain ⟨vs, hvs⟩ := mapM_some_of_forall (f := H.evalOp e)
        (fun o ho => by obtain ⟨v, hv, -⟩ := hok o ho; exact ⟨v, hv⟩)
      have hxt : xterm (sigma P f) (P.lookup f.name) blk.term =
          .base (.ret (selL p.lanes (os.map (resolve (sigma P f))))) := by
        rw [hos, hown]; rfl
      rw [hxt] at h
      have hag : ∀ o ∈ selL p.lanes os, H.evalOp e' (resolve (sigma P f) o) = H.evalOp e o := by
        intro o ho
        refine agree (fun x o h => sigma_imm F.nofwd F.own h) hE hV (fun k hk => ?_)
        refine mentions_term hbm (o := resolve (sigma P f) o) ?_ hk
        rw [hxt]
        show _ ∈ selL p.lanes (os.map (resolve (sigma P f)))
        rw [selL_map]
        exact List.mem_map_of_mem ho
      simp only [H.stepTerm, hTRes] at h
      rw [selL_map] at h
      rw [mapM_agree (H.evalOp e') (H.evalOp e) _ _ hag] at h
      rcases hm : (selL p.lanes os).mapM (H.evalOp e) with _ | vs'
      · rw [hm] at h; simp at h
      rw [hm] at h
      simp only [Option.some.injEq] at h
      subst h
      have hvs' : vs' = selL p.lanes vs := Option.some.inj (hm.symm.trans (mapM_selL p.lanes hvs))
      have hck : retCheck f os p.lanes p.retTys = true := by
        have hown' := F.own
        simp only [ownOk, hown, Bool.and_eq_true] at hown'
        have := List.all_eq_true.mp hown'.2 blk hbm
        rwa [hos] at this
      refine ⟨.ret vs st, ?_, .inr ⟨p, vs', st, vs, st, rfl, rfl, rfl, ?_, hvs', rfl⟩⟩
      · rw [hos]; simp [H.stepTerm, hTRes, hvs]
      · exact retsOk_of_check hck hok hvs
  · have hnr : ∀ os, blk.term ≠ .base (.ret os) := fun os h => hret ⟨os, h⟩
    have hx : xterm (sigma P f) (P.lookup f.name) blk.term = blk.term.mapOps (resolve (sigma P f)) :=
      xterm_not_ret hnr
    rw [hx, stepTerm_mapOps I st (resolve (sigma P f)) blk.term (agree_term F hbm hx hE hV)] at h
    refine ⟨r', h, .inl ⟨rfl, .inr fun vs st' hr => ?_⟩⟩
    subst hr
    exact hret (stepTerm_ret_inv (hTRes_ret h).1)

/-- The block states of the output and of the input: the same block from the same predecessor, equal states, related environments,
    and the input's environments are as a run of it has them. -/
def Q (P : Plans) (f : HFunc) (c : H.Ctx) (I : ExecutionEnv) (s' s : (HLang c I).BState) : Prop :=
  s'.2.1 = s.2.1 ∧ s'.2.2.1 = s.2.2.1 ∧ s'.2.2.2 = s.2.2.2 ∧ ER (xform P f) s'.1 s.1 ∧ PV (sigma P f) s.1 ∧
    BlockInv f c.structs s.1 s.2.1 s.2.2.1

theorem post_ret {own : Option Plan} {cl : Call (HLang c I) (HLang c I)} {vs' vs : List H.Val} {st' st : H.State}
    (h : TermRel c.structs own (.ret vs' st') (.ret vs st)) :
    (convOf c I own).post () cl (.ret vs' st') (.ret vs st) := by
  rcases h with ⟨heq, hown⟩ | ⟨p, vs₁, st₁, vs₂, st₂, hown, hr', hr, hrets, hvs, hst⟩
  · obtain ⟨rfl, rfl⟩ := Cfg.TRes.ret.inj heq
    rcases hown with rfl | hne
    · exact ⟨(), trivial, rfl, forall₂_eq_refl _⟩
    · exact absurd rfl (hne _ _)
  · obtain ⟨rfl, rfl⟩ := Cfg.TRes.ret.inj hr'
    obtain ⟨rfl, rfl⟩ := Cfg.TRes.ret.inj hr
    subst hown
    exact ⟨(), trivial, hst, hrets, hvs, hst⟩

/-- A block of the output is simulated by the block of the input. -/
theorem block_sim {C' C : CallRel (HLang c I)} (F : Facts P f) (hC : CallLeConv (K P c I) C' C)
    (cl : Call (HLang c I) (HLang c I)) :
    Sim2 (HLang c I) (HLang c I) C' C (xform P f) f (Q P f c I)
      (fun o' o => (K P c I f.name).post () cl o' o) := by
  rintro ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ n' ⟨hp, hb, hst, hE, hV, hinv⟩ h₁
  simp only at hp hb hst hE hV hinv
  obtain rfl := hp
  obtain rfl := hb
  obtain rfl := hst
  obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
  obtain ⟨b₀, hb₀, rfl⟩ := xform_block hob
  have hb₀f : f.block? b' = some b₀ := hb₀
  have hbm : b₀ ∈ f.blocks := List.mem_of_find?_eq_some hb₀f
  have he₁'' : H.enter c.structs e' p' (xblock P (sigma P f) (P.lookup f.name) b₀) = some e₁' :=
    (enter_eq c I e' p' _).trans he₁'
  obtain ⟨e₁, hen, hE₁, hV₁⟩ := enter_sim F hbm hE hV he₁''
  have he₁ : (HLang c I).enter e p' b₀ = some e₁ := (enter_eq c I e p' b₀).symm.trans hen
  have hpi₀ := point_zero F.hP hinv hb₀f he₁
  rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
  · obtain ⟨o, hbo, hrel⟩ := body_sim F hC hb₀f hinv.reach b₀.body (k := 0) (post := []) (by simp) hE₁ hV₁ hpi₀ hb'
    rcases hrel with ⟨x, rfl, hx⟩ | hrel
    · exact .inl ⟨x, hx, .done (.bodyHalt hb₀f he₁ hbo)⟩
    · cases o with
      | cont _ _ => exact hrel.elim
      | halt x => exact .inr ⟨_, .done (.bodyHalt hb₀f he₁ hbo), hrel⟩
  · obtain ⟨o, hbo, hrel⟩ := body_sim F hC hb₀f hinv.reach b₀.body (k := 0) (post := []) (by simp) hE₁ hV₁ hpi₀ hb'
    rcases hrel with ⟨x, rfl, hx⟩ | hrel
    · exact .inl ⟨x, hx, .done (.bodyHalt hb₀f he₁ hbo)⟩
    · cases o with
      | halt _ => exact hrel.elim
      | cont e₂ st₂ =>
        obtain ⟨hE₂, hV₂, hst₂⟩ := hrel
        subst hst₂
        have hpi₂ := body_inv F.hP hb₀f hbo hpi₀
        obtain ⟨r, hr, hrr⟩ := term_sim F hb₀f hinv.reach hE₂ hV₂ hpi₂ ht'
        refine .inr ?_
        cases r' with
        | goto d st₃' =>
          obtain ⟨heq, -⟩ | ⟨p₂, vs', st₂', vs, st₂, -, hr', -⟩ := hrr
          · subst heq
            have hOne : OneBlock (HLang c I) C f (e, p', b', st') (.next (e₂, some b', d, st₃')) :=
              .goto hb₀f he₁ hbo hr
            exact ⟨(e₂, some b', d, st₃'), ⟨rfl, rfl, rfl, hE₂, hV₂, oneBlock_inv F.hP hinv hOne⟩,
              fun o ho => .next hOne ho⟩
          · cases hr'
        | ret vs' st₃' =>
          have hpost : ∀ vs st₃, r = .ret vs st₃ → TermRel c.structs (P.lookup f.name) (.ret vs' st₃') r →
              (K P c I f.name).post () cl (.ret vs' st₃') (.ret vs st₃) := by
            intro vs st₃ hr₃ hrr₃
            subst hr₃
            exact post_ret hrr₃
          have hrr₀ := hrr
          obtain ⟨heq, -⟩ | ⟨p₂, vs₁, st₁, vs, st₃, -, hr', hr₃, -⟩ := hrr
          · subst heq
            exact ⟨.ret vs' st₃', .done (.ret hb₀f he₁ hbo hr), hpost _ _ rfl hrr₀⟩
          · subst hr₃
            exact ⟨.ret vs st₃, .done (.ret hb₀f he₁ hbo hr), hpost _ _ rfl hrr₀⟩
        | halt x' =>
          obtain ⟨heq, -⟩ | ⟨p₂, vs', st₂', vs, st₂, -, hr', -⟩ := hrr
          · subst heq
            exact ⟨.halt x', .done (.halt hb₀f he₁ hbo hr), rfl⟩
          · cases hr'

/-! ## The entry -/

theorem argsOk_length {structs : List (String × List Ty)} :
    ∀ {as : List H.Val} {pps : List PParam} {ts : List Ty}, ArgsOk structs as pps ts →
      as.length = pps.length ∧ pps.length = ts.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | [], [], _ :: _, h => by simp [ArgsOk] at h
  | [], _ :: _, _, h => by simp [ArgsOk] at h
  | _ :: _, [], _, h => by simp [ArgsOk] at h
  | _ :: _, _ :: _, [], h => by simp [ArgsOk] at h
  | _ :: as, _ :: pps, _ :: ts, h => by
    have := argsOk_length h.2.2
    simp only [List.length_cons, this.1, this.2, and_self]

theorem paramsCheck_length {f : HFunc} :
    ∀ {qs : List (Nat × Ty)} {pps : List PParam}, paramsCheck f qs pps = true → qs.length = pps.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [paramsCheck] at h
  | _ :: _, [], h => by simp [paramsCheck] at h
  | _ :: qs, _ :: pps, h => by
    simp only [paramsCheck, Bool.and_eq_true] at h
    simp only [List.length_cons, paramsCheck_length h.2]

theorem fit_params {structs : List (String × List Ty)} {f : HFunc} :
    ∀ {qs : List (Nat × Ty)} {pps : List PParam} {as : List H.Val},
      ArgsOk structs as pps (qs.map (·.2)) → paramsCheck f qs pps = true →
      ∀ z ∈ pps.zip (qs.zip as), z.1.kept = false → z.2.2.fitsIn structs z.2.1.2 = true := by
  intro qs
  induction qs with
  | nil => intro pps as _ _ z hz; cases pps <;> simp_all
  | cons q qs ih =>
    intro pps as hargs hck z hz hk
    cases pps with
    | nil => simp [paramsCheck] at hck
    | cons pp pps =>
      cases as with
      | nil => simp [ArgsOk] at hargs
      | cons a as =>
        obtain ⟨hd, hrep, hrest⟩ := hargs
        simp only [paramsCheck, Bool.and_eq_true] at hck
        simp only [List.zip_cons_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · cases pp with
          | keep => simp [PParam.kept] at hk
          | fix o => simp [PParam.kept] at hk
          | drop => exact hd rfl
          | const o =>
            have hv := hrep o rfl
            obtain ⟨hio, hof⟩ := Bool.and_eq_true_iff.mp hck.1
            cases o with
            | var x => simp [Operand.isImm] at hio
            | imm b n =>
              simp only [H.evalOp, Option.some.injEq] at hv
              subst hv
              simp only [opFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hof
              obtain ⟨hq, hn⟩ := hof
              show (H.Val.int b n).fitsIn structs q.2 = true
              rw [hq]
              simp [H.Val.fitsIn, hn]
        · exact ih hrest hck.2 z hz hk

theorem foldl_ins_other {k : Nat} :
    ∀ (zs : List ((Nat × Ty) × H.Val)) (e : HEnv), (∀ z ∈ zs, z.1.1 ≠ k) → (zs.foldl ins e)[k]? = e[k]?
  | [], _, _ => rfl
  | z :: zs, e, h => by
    rw [List.foldl_cons, foldl_ins_other zs _ (fun z' hz' => h z' (List.mem_cons_of_mem _ hz'))]
    simp only [ins, insert_get]
    simp [h z (List.mem_cons_self ..)]

/-- The parameters of `f`, bound by the call, have the immediates' values the plan replaces them by. -/
theorem entry_pv {structs : List (String × List Ty)} :
    ∀ (qs : List (Nat × Ty)) (pps : List PParam) (as : List H.Val) (ts : List Ty) (e : HEnv),
      (qs.map (·.1)).Nodup → ArgsOk structs as pps ts → qs.length = pps.length →
      ∀ x o, ((qs.zip pps).filterMap fun z => z.2.rep.map (z.1.1, ·)).lookup x = some o →
        ((qs.zip as).foldl ins e)[x]? = H.evalOp {} o := by
  intro qs
  induction qs with
  | nil => intro pps as ts e _ _ _ x o h; simp at h
  | cons q qs ih =>
    intro pps as ts e hnd hargs hl x o hlk
    cases pps with
    | nil => simp at hl
    | cons pp pps =>
      cases as with
      | nil => simp [ArgsOk] at hargs
      | cons a as =>
        cases ts with
        | nil => simp [ArgsOk] at hargs
        | cons t ts =>
          obtain ⟨-, hrep, hrest⟩ := hargs
          have hl' : qs.length = pps.length := by simpa using hl
          have hnd' : (qs.map (·.1)).Nodup := (List.nodup_cons.mp hnd).2
          simp only [List.zip_cons_cons, List.filterMap_cons, List.foldl_cons] at hlk ⊢
          cases hr : pp.rep with
          | none =>
            simp only [hr, Option.map_none] at hlk
            exact ih pps as ts _ hnd' hrest hl' x o hlk
          | some o' =>
            simp only [hr, Option.map_some] at hlk
            by_cases hx : q.1 = x
            · subst hx
              simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at hlk
              subst hlk
              rw [foldl_ins_other _ _ (fun z hz hzk => (List.nodup_cons.mp hnd).1
                (List.mem_map.mpr ⟨z.1, (List.of_mem_zip hz).1, hzk⟩))]
              simp only [ins, insert_get, ↓reduceIte]
              rw [hrep o' hr]
            · have hb : (x == q.1) = false := by
                cases hh : (x == q.1)
                · rfl
                · exact absurd (eq_of_beq hh).symm hx
              unfold List.lookup at hlk
              rw [hb] at hlk
              exact ih pps as ts _ hnd' hrest hl' x o hlk

theorem mem_selW {β α : Type} {kept : β → Bool} : ∀ {ps : List β} {xs : List α} {a : α}, a ∈ selW kept ps xs → a ∈ xs
  | [], _, _, h => by simp [selW] at h
  | _ :: _, [], _, h => by simp [selW] at h
  | p :: ps, x :: xs, a, h => by
    simp only [selW] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_selW h)
    · exact List.mem_cons_of_mem _ (mem_selW h)

theorem resolve_var_lookup {σ : List (Nat × Operand)} (hσ : ∀ x o, σ.lookup x = some o → o.isImm = true)
    {o : Operand} {x : Nat} (h : resolve σ o = .var x) : σ.lookup x = none := by
  cases o with
  | imm b n => simp [resolve] at h
  | var y =>
    cases hl : σ.lookup y with
    | none =>
      simp only [resolve, hl, Option.getD_none, Operand.var.injEq] at h
      rwa [← h]
    | some o' =>
      simp only [resolve, hl, Option.getD_some] at h
      have := hσ y o' hl
      rw [h] at this
      simp [Operand.isImm] at this

/-- The output reads no value the plans replace. -/
theorem mentions_lookup_none (F : Facts P f) {x : Nat} (h : Mentions (xform P f) x) : (sigma P f).lookup x = none := by
  have hσ : ∀ x o, (sigma P f).lookup x = some o → o.isImm = true := fun x o h => sigma_imm F.nofwd F.own h
  obtain ⟨b', hb', hm⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
  rcases hm with ⟨φ', hφ', q', hq', hq'x⟩ | ⟨s', hs', hx⟩ | hx
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    exact resolve_var_lookup hσ hq'x
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    have key : ∀ (o : Operand), o ∈ (s.mapOps (resolve (sigma P f))).inst.ops → o = .var x →
        (sigma P f).lookup x = none := by
      intro o ho hox
      change o ∈ (s.inst.mapOps (resolve (sigma P f))).ops at ho
      rw [HInst.ops_mapOps] at ho
      obtain ⟨o₀, -, rfl⟩ := List.mem_map.mp ho
      exact resolve_var_lookup hσ hox
    rcases hcall : callOf s with _ | ⟨g, as⟩
    · exact key _ (by rw [← xstmt_plain (P := P) (σ := sigma P f) hcall]; exact hx) rfl
    · rcases hp : P.lookup g with _ | p
      · exact key _ (by rw [← xstmt_unplanned (P := P) (σ := sigma P f) hcall hp]; exact hx) rfl
      · rw [xstmt_planned (σ := sigma P f) hcall hp] at hx
        have hx' : .var x ∈ selP p.params (as.map (resolve (sigma P f))) := hx
        obtain ⟨o₀, -, ho⟩ := List.mem_map.mp (mem_selW hx')
        exact resolve_var_lookup hσ ho
  · by_cases hret : ∃ os, b.term = .base (.ret os)
    · obtain ⟨os, hos⟩ := hret
      cases hown : P.lookup f.name with
      | none =>
        have hxt : xterm (sigma P f) (P.lookup f.name) b.term = b.term.mapOps (resolve (sigma P f)) := by
          rw [hown]; exact xterm_none _
        have hx2 : .var x ∈ (xterm (sigma P f) (P.lookup f.name) b.term).ops := hx
        rw [hxt, HTerm.ops_mapOps] at hx2
        obtain ⟨o₀, -, ho⟩ := List.mem_map.mp hx2
        exact resolve_var_lookup hσ ho
      | some p =>
        have hxt : xterm (sigma P f) (P.lookup f.name) b.term =
            .base (.ret (selL p.lanes (os.map (resolve (sigma P f))))) := by
          rw [hos, hown]; rfl
        have hx2 : .var x ∈ (xterm (sigma P f) (P.lookup f.name) b.term).ops := hx
        rw [hxt] at hx2
        have hx3 : .var x ∈ selL p.lanes (os.map (resolve (sigma P f))) := hx2
        obtain ⟨o₀, -, ho⟩ := List.mem_map.mp (mem_selW hx3)
        exact resolve_var_lookup hσ ho
    · have hnr : ∀ os, b.term ≠ .base (.ret os) := fun os h => hret ⟨os, h⟩
      have hxt : xterm (sigma P f) (P.lookup f.name) b.term = b.term.mapOps (resolve (sigma P f)) :=
        xterm_not_ret hnr
      have hx2 : .var x ∈ (xterm (sigma P f) (P.lookup f.name) b.term).ops := hx
      rw [hxt, HTerm.ops_mapOps] at hx2
      obtain ⟨o₀, -, ho⟩ := List.mem_map.mp hx2
      exact resolve_var_lookup hσ ho

theorem lookup_isSome_of_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, (a, b) ∈ l → ∃ b', l.lookup a = some b'
  | [], _, _, h => by simp at h
  | (a', b') :: l, a, b, h => by
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨b, by simp [List.lookup]⟩
    · by_cases hx : a = a'
      · subst hx; exact ⟨b', by simp [List.lookup]⟩
      · obtain ⟨b'', hb''⟩ := lookup_isSome_of_mem h
        refine ⟨b'', ?_⟩
        have : (a == a') = false := by
          cases hh : (a == a')
          · rfl
          · exact absurd (eq_of_beq hh) hx
        unfold List.lookup
        rw [this]
        exact hb''

/-- The parameters of the output are the input's, selected and bound as the call gives them. -/
theorem entry_sim (F : Facts P f) {cl : Call (HLang c I) (HLang c I)} {env' : HEnv}
    (hpre : (K P c I f.name).pre () cl)
    (hpar : H.bindVals c.structs {} (xform P f).params cl.args' = some env') :
    ∃ env, H.bindVals c.structs {} f.params cl.args = some env ∧ ER (xform P f) env' env ∧
      PV (sigma P f) env ∧ cl.st' = cl.st := by
  cases hown : P.lookup f.name with
  | none =>
    have hpre' : (Conv.id (Rel2.eqH c c I)).pre () cl := by simpa [K, hown, convOf] using hpre
    obtain ⟨hargs, hst⟩ := hpre'
    have hparams : (xform P f).params = f.params := by simp [xform, hown]
    rw [hparams, forall₂_eq_eq hargs] at hpar
    refine ⟨env', hpar, fun k _ => rfl, fun x o hlk => ?_, hst⟩
    have : sigma P f = [] := by simp [sigma_eq F.nofwd, constSub, hown]
    rw [this] at hlk
    simp [List.lookup] at hlk
  | some p =>
    have hpre' : ArgsOk c.structs cl.args p.params p.paramTys ∧ cl.args' = selP p.params cl.args ∧ cl.st' = cl.st := by
      simpa [K, hown, convOf, planConv] using hpre
    obtain ⟨hao, hargs', hst⟩ := hpre'
    have hown' := F.own
    simp only [ownOk, hown, Bool.and_eq_true, beq_iff_eq] at hown'
    obtain ⟨⟨⟨⟨hty, -⟩, hck⟩, -⟩, -⟩ := hown'
    rw [hty] at hao
    have hlen : f.params.length = p.params.length := paramsCheck_length hck
    have hvl : f.params.length = cl.args.length := hlen.trans (argsOk_length hao).1.symm
    have hparams : (xform P f).params = selP p.params f.params := by simp [xform, hown]
    rw [hparams, hargs'] at hpar
    have hM : ∀ z ∈ p.params.zip f.params, z.1.kept = false → ¬ Mentions (xform P f) z.2.1 := by
      intro z hz hk hm
      obtain ⟨pp, q⟩ := z
      have hz' : (q, pp) ∈ f.params.zip p.params := by
        have := List.mem_map_of_mem (f := Prod.swap) hz
        rwa [List.zip_swap] at this
      cases pp with
      | keep => simp [PParam.kept] at hk
      | fix o => simp [PParam.kept] at hk
      | drop =>
        have hmem : q.1 ∈ dropIds P f := by
          unfold dropIds
          rw [hown]
          refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨(q, PParam.drop), hz', by simp⟩)
        have := F.dead _ hmem
        rw [occurs_of_mentions hm] at this
        cases this
      | const o =>
        have hmem : (q.1, o) ∈ sigma P f := by
          rw [sigma_eq F.nofwd]
          unfold constSub
          rw [hown]
          exact List.mem_filterMap.mpr ⟨(q, PParam.const o), hz', by simp [PParam.rep]⟩
        obtain ⟨o', ho'⟩ := lookup_isSome_of_mem hmem
        rw [mentions_lookup_none F hm] at ho'
        cases ho'
    obtain ⟨env, hb₁, hER⟩ := bind_sel PParam.kept c.structs (M := Mentions (xform P f)) p.params f.params cl.args hlen hvl
      (fun z hz hk => fit_params hao hck z hz hk) hM (fun k _ => rfl) hpar
    refine ⟨env, hb₁, hER, fun x o hlk => ?_, hst⟩
    obtain ⟨-, -, rfl⟩ := AdceH.bindVals_iff.mp hb₁
    rw [sigma_eq F.nofwd] at hlk
    unfold constSub at hlk
    rw [hown] at hlk
    exact entry_pv f.params p.params cl.args (f.params.map (·.2)) {} F.nodup hao hlen x o hlk

/-- A function with its signature changed as the plans say is a `FuncSimConv` at its own convention. -/
theorem func_sim (F : Facts P f) (C : CallRel (HLang c I)) : FuncSimConv (K P c I) f.name C (xform P f) f := by
  intro C' hC ρ cl o' hpre ⟨e₀', env', he₀', hp', hr'⟩
  obtain ⟨e₀, he₀, rfl⟩ := xform_head he₀'
  obtain ⟨env, hb₁, hER, hPV, hst⟩ := entry_sim F hpre hp'
  have hinv : BlockInv f c.structs env none e₀.id := entry_inv F.hP he₀ hb₁
  obtain ⟨o, ho, hor⟩ := Sim2.run (block_sim F hC cl) hr' (env, none, e₀.id, cl.st)
    ⟨rfl, rfl, hst, hER, hPV, hinv⟩
  exact ⟨o, ⟨e₀, env, he₀, hb₁, ho⟩, hor⟩

end head

end Fe.Sonatina.Stage3.Place.SigOpt
