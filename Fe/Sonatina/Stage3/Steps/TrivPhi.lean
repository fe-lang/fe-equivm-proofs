import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Steps.UpdateF
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Stage3.Steps.PairStep

/-!
# Trivial phis: `TrivPhi` (`s3/adcex`)

`cfg_cleanup` (`CfgCleanup`'s trivial-phi elimination, `licm` and `sccp` run it) removes a phi `v = phi (c p₁) (c p₂) …`
whose operands are one immediate `c` (or `v` itself, on a back edge) and puts `c` where `v` was used.  When every use of `v`
is local (in the phi's block, its statements and terminator, or an operand of a phi on an edge out of that block: the case of
every pair of the corpus, 18 steps at `licm` and `sccp`), `checkFunc f f'` is, as `FoldConst`'s, two hops:

* `mapFunc Zs f` (**hop A**, `trivPhi_funcSim`): in the block of such a phi, a use of `v` is the immediate; on an edge out of
  that block the operand `v` of a phi is.  `Zs` lists the entries `(block, v, c)`; `zsOk` checks each: the block has one phi
  defining `v` (its phis define distinct values), every incoming operand of it is `c` once the entries of its predecessor are
  substituted, and no statement of the block defines `v`.  It needs nothing of `f`'s dominance: the block entered from `p`
  has the entries of `p` known at its end (`BInv`), so the operands of its phi read `c`, the phi binds `v` to `c`, and the
  block's own statements and terminator read `v` as `c` until the block ends.  The environments and the states are equal: a
  refinement at `Rel.eqSub` with one environment.
* the removal of the dead phi (**hop B**) is `AdceH.checkFunc` (`Rel.eqSub`): nothing names `v` after hop A, and the
  checker verifies it.
-/

namespace Fe.Sonatina.Stage3.Place.TrivPhi

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.S11a (HInst.mapOps_eq_call)

/-! ## The substitution -/

/-- The entries of the block `b`: the phi values `v` known to be the immediate `c` in it. -/
def zOf (Zs : List (Nat × Nat × Operand)) (b : Nat) : List (Nat × Operand) :=
  Zs.filterMap fun e => if e.1 == b then some e.2 else none

/-- The operand with the entries `zs` substituted. -/
def substZ (zs : List (Nat × Operand)) : Operand → Operand
  | .var x => match zs.lookup x with
    | some c => c
    | none => .var x
  | o => o

/-- A phi with the operands on the edge out of block `p` substituted by `p`'s entries. -/
def phiAt (Zs : List (Nat × Nat × Operand)) (φ : Phi) : Phi :=
  { φ with incoming := φ.incoming.map fun q => (substZ (zOf Zs q.2) q.1, q.2) }

/-- The block with its operands substituted. -/
def mapBlock (Zs : List (Nat × Nat × Operand)) (b : HBlock) : HBlock :=
  { b with
    phis := b.phis.map (phiAt Zs)
    body := b.body.map (HStmt.mapOps (substZ (zOf Zs b.id)))
    term := b.term.mapOps (substZ (zOf Zs b.id)) }

/-- `f` with the entries `Zs` substituted (hop A). -/
def mapFunc (Zs : List (Nat × Nat × Operand)) (f : HFunc) : HFunc :=
  { f with blocks := f.blocks.map (mapBlock Zs) }

/-- The check of an entry `(b, v, c)`: `c` is an immediate, the block `b` has one phi defining `v`, with every
    incoming operand `c` after the substitution of its predecessor's entries, the phis of `b` define distinct values, and no
    statement of `b` defines `v`. -/
def entryOk (Zs : List (Nat × Nat × Operand)) (f : HFunc) (e : Nat × Nat × Operand) : Bool :=
  match e.2.2, f.block? e.1 with
  | .imm _ _, some blk =>
    decide (blk.phis.map (·.dst)).Nodup &&
      blk.phis.any (fun φ => φ.dst == e.2.1 &&
        φ.incoming.all fun q => decide (substZ (zOf Zs q.2) q.1 = e.2.2)) &&
      blk.body.all fun s => s.dsts.all fun d => d.1 != e.2.1
  | _, _ => false

/-- Every entry is checked. -/
def zsOk (Zs : List (Nat × Nat × Operand)) (f : HFunc) : Bool := Zs.all (entryOk Zs f)

/-! ## The entries are known -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

/-- The entries `zs` are bound: each `v` holds its immediate. -/
def ZInv (zs : List (Nat × Operand)) (e : HEnv) : Prop :=
  ∀ p ∈ zs, ∃ b x, p.2 = .imm b x ∧ e[p.1]? = some (.int b x)

theorem mem_of_lookup {zs : List (Nat × Operand)} {x : Nat} {c : Operand} :
    zs.lookup x = some c → (x, c) ∈ zs := by
  induction zs with
  | nil => intro h; simp [List.lookup] at h
  | cons p zs ih =>
    intro h
    by_cases hx : x = p.1
    · have hb : (x == p.1) = true := by simp [hx]
      simp only [List.lookup, hb, Option.some.injEq] at h
      subst h hx
      exact List.mem_cons_self ..
    · have hb : (x == p.1) = false := by simp [hx]
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem substZ_eval {zs : List (Nat × Operand)} {e : HEnv} (h : ZInv zs e) (o : Operand) :
    H.evalOp e (substZ zs o) = H.evalOp e o := by
  cases o with
  | var x =>
    cases hl : zs.lookup x with
    | none => simp [substZ, hl]
    | some c =>
      obtain ⟨b, v, hc, hv⟩ := h _ (mem_of_lookup hl)
      subst hc
      simp only [substZ, hl, H.evalOp]
      exact hv.symm
  | imm n c₀ => rfl

/-- A block's statements, with `zs` substituted, run as the original: from every environment that has `zs` known, and ending
    with them still known, when no statement defines a key. -/
theorem mapBody_sim {C : CallRel (HLang c I)} {zs : List (Nat × Operand)} :
    ∀ (ss : List HStmt), (∀ s ∈ ss, ∀ d ∈ s.dsts, ∀ p ∈ zs, d.1 ≠ p.1) →
      ∀ (e : HEnv) (st : H.State) (o : BOut H.Val H.State H.Outcome),
      ZInv zs e → ExecBodyO (HLang c I) C e (ss.map (HStmt.mapOps (substZ zs))) st o →
      ExecBodyO (HLang c I) C e ss st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ → ZInv zs e₂
  | [], _, e, st, o, hz, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h' => by
      obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'
      exact hz⟩
  | s :: rest, hd, e, st, o, hz, h => by
    simp only [List.map_cons] at h
    have hag : ∀ o ∈ s.inst.ops, H.evalOp e (substZ zs o) = H.evalOp e o :=
      fun o _ => substZ_eval hz o
    have hd' : ∀ s' ∈ rest, ∀ d ∈ s'.dsts, ∀ p ∈ zs, d.1 ≠ p.1 :=
      fun s' hs' => hd s' (List.mem_cons_of_mem _ hs')
    have hkeep : ∀ e₁ vs, H.bindVals c.structs e s.dsts vs = some e₁ → ZInv zs e₁ := by
      intro e₁ vs hb p hp
      obtain ⟨b, x, hc, hv⟩ := hz p hp
      refine ⟨b, x, hc, ?_⟩
      rw [(DefinedH.bindVals_get hb).1 p.1 (fun hm => by
        obtain ⟨d, hdm, hdp⟩ := List.mem_map.mp hm
        exact hd s (List.mem_cons_self ..) d hdm p hp hdp)]
      exact hv
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hb, hr⟩ | ⟨x, hs, rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hb, hr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
    · have hs' : HStep c I e st s (.ok vs st₁) := hstep_mapOps hag hs
      obtain ⟨hr', hend⟩ := mapBody_sim rest hd' e₁ st₁ o (hkeep e₁ vs hb) hr
      exact ⟨.step hs' hb hr', hend⟩
    · exact ⟨.halt (hstep_mapOps hag hs), fun _ _ h' => by cases h'⟩
    · obtain ⟨as₀, hsi, rfl⟩ := HInst.mapOps_eq_call (g := substZ zs) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (substZ zs) as₀ (fun o _ => substZ_eval hz o)]
        exact ha
      obtain ⟨hr', hend⟩ := mapBody_sim rest hd' e₁ st₁ o (hkeep e₁ rs hb) hr
      exact ⟨.call (hSyn_call.mpr hsi) ha' hc hb hr', hend⟩
    · obtain ⟨as₀, hsi, rfl⟩ := HInst.mapOps_eq_call (g := substZ zs) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (substZ zs) as₀ (fun o _ => substZ_eval hz o)]
        exact ha
      exact ⟨.callHalt (hSyn_call.mpr hsi) ha' hc, fun _ _ h' => by cases h'⟩


/-! ## Entering a block -/

theorem inc_phiAt (Zs : List (Nat × Nat × Operand)) (φ : Phi) (p : Nat) :
    Steps.inc (phiAt Zs φ) p = (Steps.inc φ p).map (substZ (zOf Zs p)) := by
  unfold Steps.inc phiAt
  simp only
  have hc : ((fun x : Operand × Nat => x.2 == p) ∘ fun q : Operand × Nat =>
      (substZ (zOf Zs q.2) q.1, q.2)) = fun x => x.2 == p := rfl
  rw [List.find?_map, hc]
  cases hf : φ.incoming.find? (·.2 == p) with
  | none => rfl
  | some q =>
    have hq : q.2 = p := by simpa using List.find?_some hf
    simp [hq]

theorem mapM_phiAt {Zs : List (Nat × Nat × Operand)} {env : HEnv} {prev : Option Nat}
    (hz : ∀ p, prev = some p → ZInv (zOf Zs p) env) :
    ∀ ps : List Phi, (ps.map (phiAt Zs)).mapM
        (fun φ => prev >>= Steps.inc φ >>= (HLang c I).evalOp env) =
      ps.mapM (fun φ => prev >>= Steps.inc φ >>= (HLang c I).evalOp env)
  | [] => rfl
  | φ :: ps => by
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, mapM_phiAt hz ps]
    have : (prev >>= Steps.inc (phiAt Zs φ) >>= (HLang c I).evalOp env) =
        (prev >>= Steps.inc φ >>= (HLang c I).evalOp env) := by
      cases prev with
      | none => rfl
      | some p =>
        show (Steps.inc (phiAt Zs φ) p >>= (HLang c I).evalOp env) =
          (Steps.inc φ p >>= (HLang c I).evalOp env)
        rw [inc_phiAt]
        cases Steps.inc φ p with
        | none => rfl
        | some o => exact substZ_eval (hz p rfl) o
    rw [this]

theorem enter_map {Zs : List (Nat × Nat × Operand)} {env : HEnv} {prev : Option Nat}
    (hz : ∀ p, prev = some p → ZInv (zOf Zs p) env) (b : HBlock) :
    (HLang c I).enter env prev (mapBlock Zs b) = (HLang c I).enter env prev b := by
  have hphis : hSyn.phis (mapBlock Zs b) = b.phis.map (phiAt Zs) := rfl
  have hdst : (hSyn.phis (mapBlock Zs b)).map (fun φ => (φ.dst, φ.ty)) =
      (hSyn.phis b).map fun φ => (φ.dst, φ.ty) := by
    rw [hphis]
    simp only [List.map_map, Function.comp_def, phiAt]
    rfl
  unfold Lang.enter
  rw [hdst, hphis]
  have := mapM_phiAt (c := c) (I := I) hz b.phis
  simp only [hSyn] at this ⊢
  rw [this]


theorem foldl_ne' (k : Nat) : ∀ (ds : List (Nat × Ty)) (vs : List H.Val) (e : HEnv),
    k ∉ ds.map (·.1) →
      ((ds.zip vs).foldl (fun env x => env.insert x.1.1 x.2) e)[k]? = e[k]?
  | [], vs, e, _ => by simp
  | d :: ds, [], e, _ => by simp
  | d :: ds, v :: vs, e, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [foldl_ne' k ds vs _ h.2, insert_get]
    simp [Ne.symm h.1]

theorem foldl_insert_get : ∀ (ds : List (Nat × Ty)) (vs : List H.Val) (e : HEnv),
    (ds.map (·.1)).Nodup → ∀ {j : Nat} {d : Nat × Ty} {v : H.Val}, ds[j]? = some d → vs[j]? = some v →
      ((ds.zip vs).foldl (fun env x => env.insert x.1.1 x.2) e)[d.1]? = some v
  | [], vs, e, _, j, d, v, hd, _ => by simp at hd
  | d₀ :: ds, [], e, _, j, d, v, _, hv => by simp at hv
  | d₀ :: ds, v₀ :: vs, e, hnd, 0, d, v, hd, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hd hv
    subst hd hv
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.zip_cons_cons, List.foldl_cons]
    rw [foldl_ne' _ ds vs _ hnd.1, insert_get]
    simp
  | d₀ :: ds, v₀ :: vs, e, hnd, j + 1, d, v, hd, hv => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.getElem?_cons_succ] at hd hv
    simp only [List.zip_cons_cons, List.foldl_cons]
    exact foldl_insert_get ds vs _ hnd.2 hd hv

theorem mapM_getElem? {α β : Type} (F : α → Option β) : ∀ (ps : List α) (vals : List β),
    ps.mapM F = some vals → ∀ {j : Nat} {a : α}, ps[j]? = some a → vals[j]? = F a
  | [], vals, _, j, a, h => by simp at h
  | a₀ :: ps, vals, hm, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [List.mapM_cons] at hm
    cases hF : F a₀ with
    | none => simp [hF] at hm
    | some w =>
      cases hr : ps.mapM F with
      | none => simp [hF, hr] at hm
      | some ws =>
        simp [hF, hr] at hm
        subst hm
        simp [hF]
  | a₀ :: ps, vals, hm, j + 1, a, h => by
    simp only [List.getElem?_cons_succ] at h
    rw [List.mapM_cons] at hm
    cases hF : F a₀ with
    | none => simp [hF] at hm
    | some w =>
      cases hr : ps.mapM F with
      | none => simp [hF, hr] at hm
      | some ws =>
        simp [hF, hr] at hm
        subst hm
        simpa using mapM_getElem? F ps ws hr h

/-- What entering a block binds: a phi's destination holds the value of its operand on the edge. -/
theorem enter_get {env env₁ : HEnv} {prev : Option Nat} {b : HBlock}
    (hnd : (b.phis.map (·.dst)).Nodup) (he : (HLang c I).enter env prev b = some env₁)
    {φ : Phi} (hφ : φ ∈ b.phis) :
    ∃ p o, prev = some p ∧ Steps.inc φ p = some o ∧ env₁[φ.dst]? = H.evalOp env o := by
  unfold Lang.enter at he
  rcases hm : (hSyn.phis b).mapM (fun φ => prev >>= Steps.inc φ >>= (HLang c I).evalOp env) with _ | vals
  · rw [hm] at he; simp at he
  rw [hm] at he
  simp only [Option.bind_some] at he
  have hb : H.bindVals c.structs env ((b.phis).map fun φ => (φ.dst, φ.ty)) vals = some env₁ := he
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hφ
  have hvj := mapM_getElem? _ _ vals hm hj
  rw [AdceH.bindVals_iff] at hb
  obtain ⟨hlen, -, rfl⟩ := hb
  have hjlt : j < b.phis.length := (List.getElem?_eq_some_iff.mp hj).1
  have hvsome : (vals[j]?).isSome := by
    rw [List.getElem?_eq_getElem (by simp at hlen; omega)]
    rfl
  rw [hvj] at hvsome
  cases hp : prev with
  | none => simp [hp] at hvsome
  | some p =>
    cases ho : Steps.inc φ p with
    | none => simp [hp, ho] at hvsome
    | some o =>
      refine ⟨p, o, rfl, ho, ?_⟩
      rcases hw : H.evalOp env o with _ | w
      · simp [hp, ho, hw] at hvsome
      · have hv' : vals[j]? = some w := by
          rw [hvj]; simp [hp, ho, hw]
        exact foldl_insert_get _ vals env (by simpa [List.map_map, Function.comp_def] using hnd)
          (j := j) (d := (φ.dst, φ.ty)) (by simp [hj]) hv'


theorem mem_zOf {Zs : List (Nat × Nat × Operand)} {b : Nat} {q : Nat × Operand} :
    q ∈ zOf Zs b ↔ (b, q.1, q.2) ∈ Zs := by
  unfold zOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    by_cases hb : e.1 == b
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      obtain rfl := h
      simp only [beq_iff_eq] at hb
      obtain ⟨e1, e2, e3⟩ := e
      simp only at hb
      subst hb
      exact he
    · simp [hb] at h
  · intro h
    exact ⟨_, h, by simp⟩

/-- The checks of an entry of a block `b` of `f`: its phi, and that no statement defines its value. -/
theorem entry_facts {Zs : List (Nat × Nat × Operand)} {f : HFunc} {b : HBlock} {q : Nat × Operand}
    (hZ : ∀ e ∈ Zs, entryOk Zs f e = true) (hb : f.block? b.id = some b) (hq : q ∈ zOf Zs b.id) :
    (b.phis.map (·.dst)).Nodup ∧ (∃ bits x, q.2 = .imm bits x) ∧
      (∃ φ ∈ b.phis, φ.dst = q.1 ∧ ∀ r ∈ φ.incoming, substZ (zOf Zs r.2) r.1 = q.2) ∧
      ∀ s ∈ b.body, ∀ d ∈ s.dsts, d.1 ≠ q.1 := by
  have he := hZ _ (mem_zOf.mp hq)
  obtain ⟨v, cc⟩ := q
  simp only [entryOk, hb] at he ⊢
  cases cc with
  | var x => simp at he
  | imm bits x =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at he
    obtain ⟨⟨hnd, φ, hφ, hdst, hall⟩, hbody⟩ := he
    refine ⟨hnd, ⟨bits, x, rfl⟩, ⟨φ, hφ, hdst, fun r hr => ?_⟩, fun s hs d hd => hbody s hs d hd⟩
    simpa using hall r hr

theorem zinv_enter {Zs : List (Nat × Nat × Operand)} {f : HFunc}
    (hZ : ∀ e ∈ Zs, entryOk Zs f e = true) {env env₁ : HEnv} {prev : Option Nat} {b : HBlock}
    (hb : f.block? b.id = some b) (hz : ∀ p, prev = some p → ZInv (zOf Zs p) env)
    (he : (HLang c I).enter env prev b = some env₁) : ZInv (zOf Zs b.id) env₁ := by
  intro q hq
  obtain ⟨hnd, ⟨bits, x, hqc⟩, ⟨φ, hφ, hdst, hall⟩, -⟩ := entry_facts hZ hb hq
  obtain ⟨p, o, hp, hinc, hget⟩ := enter_get hnd he hφ
  have hmem : (o, p) ∈ φ.incoming := by
    unfold Steps.inc at hinc
    obtain ⟨r, hr, hro⟩ := Option.map_eq_some_iff.mp hinc
    have hr2 : r.2 = p := by simpa using List.find?_some hr
    have hr1 : r ∈ φ.incoming := List.mem_of_find?_eq_some hr
    have : r = (o, p) := Prod.ext hro hr2
    exact this ▸ hr1
  have hsub := hall _ hmem
  refine ⟨bits, x, hqc, ?_⟩
  rw [← hdst, hget, ← substZ_eval (hz p hp) o]
  simp only at hsub
  rw [hsub, hqc]
  rfl


/-! ## The function -/

/-- The entries of the block entered from `p` hold. -/
def BInv (Zs : List (Nat × Nat × Operand)) (s : (HLang c I).BState) : Prop :=
  ∀ p, s.2.1 = some p → ZInv (zOf Zs p) s.1

theorem block_mapFunc {Zs : List (Nat × Nat × Operand)} {f : HFunc} {id : Nat} {b' : HBlock}
    (h : hSyn.block? (mapFunc Zs f) id = some b') :
    ∃ b, hSyn.block? f id = some b ∧ b' = mapBlock Zs b ∧ b.id = id := by
  simp only [Syn.block?, hSyn, mapFunc] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none => simp [Function.comp_def, mapBlock, hf] at h
  | some b =>
    refine ⟨b, rfl, ?_, by simpa using List.find?_some hf⟩
    simp only [Function.comp_def, mapBlock, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

/-- One block of `mapFunc Zs f` is one of `f`, from the same state, and the next state has its entries known. -/
theorem oneBlock_map {C : CallRel (HLang c I)} {Zs : List (Nat × Nat × Operand)} {f : HFunc}
    (hZ : ∀ e ∈ Zs, entryOk Zs f e = true) {s : (HLang c I).BState} {n : Next (HLang c I)}
    (hs : BInv Zs s) (h : OneBlock (HLang c I) C (mapFunc Zs f) s n) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → BInv Zs t := by
  have hbody_run : ∀ (b : HBlock) (env₁ : HEnv) (st : H.State) (o : BOut H.Val H.State H.Outcome),
      f.block? b.id = some b → ZInv (zOf Zs b.id) env₁ →
      ExecBodyO (HLang c I) C env₁ (mapBlock Zs b).body st o →
      ExecBodyO (HLang c I) C env₁ b.body st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ → ZInv (zOf Zs b.id) e₂ :=
    fun b env₁ st o hbf hz1 hbody =>
      mapBody_sim (zs := zOf Zs b.id) b.body
        (fun s' hs' d hd q hq => (entry_facts hZ hbf hq).2.2.2 s' hs' d hd) env₁ st o hz1 hbody
  cases h with
  | @goto env env₁ env₂ prev id st st₂ st₃ b d hb he hbody ht =>
    obtain ⟨b, hbb, rfl, hid⟩ := block_mapFunc hb
    have hbf : f.block? b.id = some b := by rw [hid]; exact hbb
    have he' : (HLang c I).enter env prev b = some env₁ := by rw [← enter_map hs b]; exact he
    have hz1 := zinv_enter hZ hbf hs he'
    obtain ⟨hbody', hzf'⟩ := hbody_run b _ _ _ hbf hz1 hbody
    have hzf := hzf' _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (substZ (zOf Zs b.id)))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (fun o _ => substZ_eval hzf o)] at ht'
    refine ⟨.goto hbb he' hbody' ht', fun t ht2 => ?_⟩
    cases ht2
    intro p hp
    cases hp
    rw [← hid]
    exact hzf
  | @ret env env₁ env₂ prev id st st₂ st₃ b vs hb he hbody ht =>
    obtain ⟨b, hbb, rfl, hid⟩ := block_mapFunc hb
    have hbf : f.block? b.id = some b := by rw [hid]; exact hbb
    have he' : (HLang c I).enter env prev b = some env₁ := by rw [← enter_map hs b]; exact he
    have hz1 := zinv_enter hZ hbf hs he'
    obtain ⟨hbody', hzf'⟩ := hbody_run b _ _ _ hbf hz1 hbody
    have hzf := hzf' _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (substZ (zOf Zs b.id)))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (fun o _ => substZ_eval hzf o)] at ht'
    exact ⟨.ret hbb he' hbody' ht', fun t ht2 => by cases ht2⟩
  | @halt env env₁ env₂ prev id st st₂ b x hb he hbody ht =>
    obtain ⟨b, hbb, rfl, hid⟩ := block_mapFunc hb
    have hbf : f.block? b.id = some b := by rw [hid]; exact hbb
    have he' : (HLang c I).enter env prev b = some env₁ := by rw [← enter_map hs b]; exact he
    have hz1 := zinv_enter hZ hbf hs he'
    obtain ⟨hbody', hzf'⟩ := hbody_run b _ _ _ hbf hz1 hbody
    have hzf := hzf' _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (substZ (zOf Zs b.id)))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (fun o _ => substZ_eval hzf o)] at ht'
    exact ⟨.halt hbb he' hbody' ht', fun t ht2 => by cases ht2⟩
  | @bodyHalt env env₁ prev id st b x hb he hbody =>
    obtain ⟨b, hbb, rfl, hid⟩ := block_mapFunc hb
    have hbf : f.block? b.id = some b := by rw [hid]; exact hbb
    have he' : (HLang c I).enter env prev b = some env₁ := by rw [← enter_map hs b]; exact he
    have hz1 := zinv_enter hZ hbf hs he'
    exact ⟨.bodyHalt hbb he' (hbody_run b _ _ _ hbf hz1 hbody).1, fun t ht2 => by cases ht2⟩


theorem execBlocks_map {C : CallRel (HLang c I)} {Zs : List (Nat × Nat × Operand)} {f : HFunc}
    (hZ : ∀ e ∈ Zs, entryOk Zs f e = true) {s : (HLang c I).BState} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C (mapFunc Zs f) s o) : BInv Zs s → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hs
    obtain ⟨h₁', hn⟩ := oneBlock_map hZ hs h₁
    exact .next h₁' (ih (hn _ rfl))
  | done h₁ =>
    intro hs
    exact .done (oneBlock_map hZ hs h₁).1

/-- The entries substituted: the same behaviour, for any calls. -/
theorem trivPhi_funcSim (c : H.Ctx) (I : ExecutionEnv) {Zs : List (Nat × Nat × Operand)} {f : HFunc}
    (hZ : ∀ e ∈ Zs, entryOk Zs f e = true) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc Zs f) f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env', he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (mapFunc Zs f) C C' hC ρ args' args
    st' st o' ha hs h
  have he' : (f.blocks.map (mapBlock Zs)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = mapBlock Zs b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  exact ⟨og, ⟨b, env', hb, hp, execBlocks_map hZ hr (fun p hp => by cases hp)⟩, hog⟩

end sim

/-! ## The check -/

/-- The entries of the phis `f'` lacks that have an operand which is an immediate once the entries `Zs` are
    substituted (untrusted: `zsOk` checks them). -/
def inferStep (f f' : HFunc) (Zs : List (Nat × Nat × Operand)) : List (Nat × Nat × Operand) :=
  f.blocks.flatMap fun b => b.phis.filterMap fun φ =>
    if f'.ids.contains φ.dst then none
    else (φ.incoming.findSome? fun q => match substZ (zOf Zs q.2) q.1 with
      | .imm w x => some (Operand.imm w x)
      | .var _ => none).map fun c => (b.id, φ.dst, c)

/-- The entries, from rounds of `inferStep` (a phi that takes another's value has an immediate once that is known). -/
def infer (f f' : HFunc) : List (Nat × Nat × Operand) :=
  (List.range (f.blocks.foldl (fun n b => n + b.phis.length) 0)).foldl (fun Zs _ => inferStep f f' Zs) []

/-- `f'` is `f` with the trivial phis whose uses are local substituted and removed. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  zsOk (infer f f') f && AdceH.checkFunc structs globals (mapFunc (infer f f') f) f'

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f f' : HFunc}
    (h : checkFunc structs globals f f' = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  simp only [checkFunc, Bool.and_eq_true] at h
  exact FuncSim.trans_eqWith (AdceH.checkFunc_sound h.2 c I hc hg)
    (trivPhi_funcSim c I (List.all_eq_true.mp h.1))

/-- Why a pair is refused (a diagnostic). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Option String :=
  if !zsOk (infer f f') f then
    some "a phi the output lacks is not trivial with local uses (an immediate on every edge, used in its block or on an edge out of it)"
  else AdceH.whyFunc structs globals (mapFunc (infer f f') f) f'

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its trivial phis substituted and
    removed (`checkFunc`). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  PairStep.secCheckUpdateWith (fun S => checkFunc S.module.structs S.module.globals) S' pre

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  PairStep.checkUpdateWith (fun S => checkFunc S.module.structs S.module.globals) h' init runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' :=
  PairStep.secCheckUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ hc I => checkFunc_sound hc _ I rfl rfl) h

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' :=
  PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ _ hc I => checkFunc_sound hc _ I rfl rfl) he

/-- Putting functions back keeps the globals, struct types and symbols that `GlobalsRead` reads. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic :=
  PairStep.checkUpdateWith_globalsRead hr

end Fe.Sonatina.Stage3.Place.TrivPhi
