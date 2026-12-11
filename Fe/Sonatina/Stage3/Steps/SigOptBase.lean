import Fe.Sonatina.Stage3.Steps.SigOpt
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Cfg.DefinedH
import Fe.Sonatina.Cfg.Scope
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
    and its replaced ones are the immediates; the output's results are the input's selected, its dropped ones fit and a forwarded
    one is the argument it names; the states are equal. -/
def planConv (c : H.Ctx) (I : ExecutionEnv) (p : Plan) : Conv (Rel2.eqH c c I) where
  pre _ cl := ArgsOk c.structs cl.args p.params p.paramTys ∧ cl.args' = selP p.params cl.args ∧ cl.st' = cl.st
  rv _ _ cl r := RetsOk c.structs r.vals p.lanes p.retTys ∧ r.vals' = selL p.lanes r.vals ∧ r.st' = r.st ∧
    ∀ (j i : Nat), p.lanes[j]? = some (.fwd i) → r.vals[j]? = cl.args[i]?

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

theorem constSub_imm {P : Plans} {f : HFunc} (ho : ownOk P f = true) {x : Nat} {o : Operand}
    (h : (constSub P f).lookup x = some o) : o.isImm = true := by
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
      simp only [ownOk, hp, paramsCheckM_eq, Bool.and_eq_true] at ho
      exact ho.1.1.2
    exact paramsCheck_rep hck (q, pp) hz o' ho'

theorem lookup_mem_key {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {a : α} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (a', b') :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · next hh =>
      cases h
      have := eq_of_beq hh
      subst this
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem_key h)

theorem sigmaFinal_spec {σ : List (Nat × Operand)} (h : sigmaFinal σ = true) :
    ∀ x o, σ.lookup x = some o → ∀ y, o = .var y → σ.lookup y = none := by
  intro x o hl y hy
  have := List.all_eq_true.mp h (x, o) (lookup_mem_key hl)
  subst hy
  simpa using this

/-- What `wf` gives. -/
structure Facts (P : Plans) (f : HFunc) : Prop where
  own : ownOk P f = true
  calls : callsOk P (sigma P f) f = true
  fin : ∀ x o, (sigma P f).lookup x = some o → ∀ y, o = .var y → (sigma P f).lookup y = none
  hP : hPre f = true
  dead : ∀ v ∈ dropIds P f, occurs (xform P f) v = false
  sigd : ∀ z ∈ constSub P f, z.1 ∉ dstIds f
  parFresh : ∀ q ∈ f.params, q.1 ∉ dstIds f
  nodup : (f.params.map (·.1)).Nodup
  fwdOk : fwdOk P f = true

theorem Facts.of_wf {P : Plans} {f : HFunc} (h : wf P f = true) : Facts P f := by
  simp only [wf, in_occursSet, natSet_find?_isSome, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, sigmaFinal_spec h3, h4, fun v hv => ?_, fun z hz => ?_, fun q hq => ?_, of_decide_eq_true h8, h9⟩
  · have := List.all_eq_true.mp h5 v hv
    simpa using this
  · have := List.all_eq_true.mp h6 z hz
    simpa using this
  · have := List.all_eq_true.mp h7 q hq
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

/-- A value a phi or statement defines is no replaced parameter. -/
theorem Facts.lookup_dst {P : Plans} {f : HFunc} (F : Facts P f) {k : Nat} (hk : k ∈ dstIds f) :
    (constSub P f).lookup k = none :=
  lookup_none_of_not_key fun z hz hzk => F.sigd z hz (hzk ▸ hk)

/-! ## Agreement of the operands -/

/-- A replaced operand has the value of its replacement where the replaced value is in scope, and a kept one is read from an
    environment the output's reads see alike. -/
theorem agree {σ : List (Nat × Operand)} {f' : HFunc} {e' e : HEnv} (hE : ER f' e' e) {o : Operand}
    (hS : ∀ x, o = .var x → ∀ o', σ.lookup x = some o' → e[x]? = H.evalOp e o')
    (hm : ∀ k, resolve σ o = .var k → Mentions f' k) : H.evalOp e' (resolve σ o) = H.evalOp e o := by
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
      have hx := hS x rfl o' hl
      cases o' with
      | imm b n =>
        simp only [H.evalOp] at hx ⊢
        exact hx.symm
      | var y =>
        simp only [H.evalOp] at hx ⊢
        rw [hx]
        exact hE y (hm y hr)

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
theorem evalOp_resolve_imm {σ : List (Nat × Operand)} {e : HEnv} {a o : Operand} {v : H.Val}
    (hS : ∀ x, a = .var x → ∀ o', σ.lookup x = some o' → e[x]? = H.evalOp e o')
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
      have h1 := hS x rfl o' hl
      cases o' with
      | var _ => simp [Operand.isImm] at hi
      | imm b n =>
        simp only [H.evalOp] at hv h1 ⊢
        rw [h1] at hv
        exact hv

/-- What `argsCheck` and the operands' values say about the callee's `pre`. -/
theorem argsOk_of_check {structs : List (String × List Ty)} {f : HFunc} {σ : List (Nat × Operand)} {e : HEnv} :
    ∀ {as : List Operand} {pps : List PParam} {ts : List Ty} {vs : List H.Val},
      (∀ a ∈ as, ∀ x, a = .var x → ∀ o', σ.lookup x = some o' → e[x]? = H.evalOp e o') →
      argsCheck f σ as pps ts = true →
      (∀ o ∈ as, OperandOk f structs e o) → as.mapM (H.evalOp e) = some vs → ArgsOk structs vs pps ts
  | [], [], [], vs, _, _, _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h; trivial
  | [], [], _ :: _, _, _, h, _, _ => by simp [argsCheck] at h
  | [], _ :: _, _, _, _, h, _, _ => by simp [argsCheck] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [argsCheck] at h
  | _ :: _, _ :: _, [], _, _, h, _, _ => by simp [argsCheck] at h
  | a :: as, pp :: pps, t :: ts, vs, hS, h, hok, hm => by
    obtain ⟨v, vs', hv, hvs, rfl⟩ := mapM_cons_some hm
    simp only [argsCheck, Bool.and_eq_true] at h
    refine ⟨fun hd => ?_, fun o ho => ?_, argsOk_of_check (fun a' ha' => hS a' (List.mem_cons_of_mem _ ha')) h.2
      (fun o' ho' => hok o' (List.mem_cons_of_mem _ ho')) hvs⟩
    · subst hd
      simp only [PParam.rep] at h
      exact opFits_fits h.1 (hok a (List.mem_cons_self ..)) hv
    · rw [ho] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hra, hio⟩, -⟩ := h
      exact evalOp_resolve_imm (hS a (List.mem_cons_self ..)) hra hio hv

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

section late

variable {P : Plans} {f : HFunc}

theorem xterm_not_ret {σ : List (Nat × Operand)} {own : Option Plan} {t : HTerm} (h : ∀ os, t ≠ .base (.ret os)) :
    xterm σ own t = t.mapOps (resolve σ) := by
  cases t with
  | base t => cases t <;> first | rfl | exact absurd rfl (h _)
  | _ => rfl

theorem xterm_none {σ : List (Nat × Operand)} (t : HTerm) : xterm σ none t = t.mapOps (resolve σ) := by
  cases t with
  | base t => cases t <;> rfl
  | _ => rfl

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

theorem resolve_var_lookup {σ : List (Nat × Operand)}
    (hfin : ∀ x o, σ.lookup x = some o → ∀ y, o = .var y → σ.lookup y = none) {o : Operand} {x : Nat}
    (h : resolve σ o = .var x) : σ.lookup x = none := by
  cases o with
  | imm b n => simp [resolve] at h
  | var y =>
    cases hl : σ.lookup y with
    | none =>
      simp only [resolve, hl, Option.getD_none, Operand.var.injEq] at h
      rwa [← h]
    | some o' =>
      simp only [resolve, hl, Option.getD_some] at h
      exact hfin y o' hl x h

/-- The output reads no value the plans replace. -/
theorem mentions_lookup_none (F : Facts P f) {x : Nat} (h : Mentions (xform P f) x) : (sigma P f).lookup x = none := by
  obtain ⟨b', hb', hm⟩ := h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
  rcases hm with ⟨φ', hφ', q', hq', hq'x⟩ | ⟨s', hs', hx⟩ | hx
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hφ'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
    exact resolve_var_lookup F.fin hq'x
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
    have key : ∀ (o : Operand), o ∈ (s.mapOps (resolve (sigma P f))).inst.ops → o = .var x →
        (sigma P f).lookup x = none := by
      intro o ho hox
      change o ∈ (s.inst.mapOps (resolve (sigma P f))).ops at ho
      rw [HInst.ops_mapOps] at ho
      obtain ⟨o₀, -, rfl⟩ := List.mem_map.mp ho
      exact resolve_var_lookup F.fin hox
    rcases hcall : callOf s with _ | ⟨g, as⟩
    · exact key _ (by rw [← xstmt_plain (P := P) (σ := sigma P f) hcall]; exact hx) rfl
    · rcases hp : P.lookup g with _ | p
      · exact key _ (by rw [← xstmt_unplanned (P := P) (σ := sigma P f) hcall hp]; exact hx) rfl
      · rw [xstmt_planned (σ := sigma P f) hcall hp] at hx
        have hx' : .var x ∈ selP p.params (as.map (resolve (sigma P f))) := hx
        obtain ⟨o₀, -, ho⟩ := List.mem_map.mp (mem_selW hx')
        exact resolve_var_lookup F.fin ho
  · by_cases hret : ∃ os, b.term = .base (.ret os)
    · obtain ⟨os, hos⟩ := hret
      cases hown : P.lookup f.name with
      | none =>
        have hxt : xterm (sigma P f) (P.lookup f.name) b.term = b.term.mapOps (resolve (sigma P f)) := by
          rw [hown]; exact xterm_none _
        have hx2 : .var x ∈ (xterm (sigma P f) (P.lookup f.name) b.term).ops := hx
        rw [hxt, HTerm.ops_mapOps] at hx2
        obtain ⟨o₀, -, ho⟩ := List.mem_map.mp hx2
        exact resolve_var_lookup F.fin ho
      | some p =>
        have hxt : xterm (sigma P f) (P.lookup f.name) b.term =
            .base (.ret (selL p.lanes (os.map (resolve (sigma P f))))) := by
          rw [hos, hown]; rfl
        have hx2 : .var x ∈ (xterm (sigma P f) (P.lookup f.name) b.term).ops := hx
        rw [hxt] at hx2
        have hx3 : .var x ∈ selL p.lanes (os.map (resolve (sigma P f))) := hx2
        obtain ⟨o₀, -, ho⟩ := List.mem_map.mp (mem_selW hx3)
        exact resolve_var_lookup F.fin ho
    · have hnr : ∀ os, b.term ≠ .base (.ret os) := fun os h => hret ⟨os, h⟩
      have hxt : xterm (sigma P f) (P.lookup f.name) b.term = b.term.mapOps (resolve (sigma P f)) :=
        xterm_not_ret hnr
      have hx2 : .var x ∈ (xterm (sigma P f) (P.lookup f.name) b.term).ops := hx
      rw [hxt, HTerm.ops_mapOps] at hx2
      obtain ⟨o₀, -, ho⟩ := List.mem_map.mp hx2
      exact resolve_var_lookup F.fin ho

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

end late

end Fe.Sonatina.Stage3.Place.SigOpt
