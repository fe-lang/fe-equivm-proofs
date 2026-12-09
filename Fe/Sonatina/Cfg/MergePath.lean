import Fe.Sonatina.Cfg.MergeRun

/-!
# Chains and paths of blocks, run (`s3/merge`)

`chain_run` and `chain_halt`: the run of input blocks an output block's statements are (`ChainOK`).
`path_run`: the input's run from a slot's target through the removed forwarding blocks (`PathOK`) to the
block the output has, which exists when the output's `enter` of that block succeeds; `arrive` is its
use.  See `Cfg/MergeRun.lean` for the laws.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

variable {F B S T : Type} {Y : Syn F B S T}

/-- A run from where a block goes. -/
def ExecNext (L : Lang Y) (C : CallRel L) (f : F) : Next L → L.FO → Prop
  | .next s, o => ExecBlocksO L C f s o
  | .done o', o => o = o'

theorem OneBlock.exec {L : Lang Y} {C : CallRel L} {f : F} {s : L.BState} {n : Next L}
    (h : OneBlock L C f s n) {o : L.FO} (ho : ExecNext L C f n o) : ExecBlocksO L C f s o := by
  cases n with
  | next t => exact .next h ho
  | done o' =>
    simp only [ExecNext] at ho
    subst ho
    exact .done h

/-! ## A run of blocks that stand for one output block -/

section chain

variable {L : Lang Y} {C : CallRel L} {f : F} {X : MCtx B}

/-- The input runs the blocks of a chain one after the other.  If the output's statements run to the end
    of the chain's, the input is at its last block, entered with its statements run, and wherever the
    last block's terminator goes the input's run from there is a run from the first block. -/
theorem chain_run (hL : TunLang L) (hB : ∀ id, X.B.find? id = Y.block? f id) :
    ∀ {b : B} {ss : List S} {l : B}, ChainOK (Y := Y) X b ss l → Y.block? f (Y.bid b) = some b →
      ∀ {e : L.Env} {p : Option Nat} {st : L.St} {e₁ : L.Env}, L.enter e p b = some e₁ →
        ∀ {e₂ : L.Env} {st₂ : L.St}, ExecBodyO L C e₁ ss st (.cont e₂ st₂) →
          ∃ (pl : Option Nat) (el : L.Env) (stl : L.St) (e₁l : L.Env),
            Y.block? f (Y.bid l) = some l ∧ L.enter el pl l = some e₁l ∧
            ExecBodyO L C e₁l (Y.body l) stl (.cont e₂ st₂) ∧
            ∀ r, L.term e₂ st₂ (Y.term l) r → ∀ {o : L.FO},
              ExecNext L C f (Next.ofT (Y.bid l) e₂ r) o →
              ExecBlocksO L C f (e, p, Y.bid b, st) o := by
  intro b ss l hch
  induction hch with
  | stop =>
    intro hb e p st e₁ he e₂ st₂ hbody
    exact ⟨p, e, st, e₁, hb, he, hbody, fun r ht o ho => (OneBlock.of_term hb he hbody ht).exec ho⟩
  | @step b mb m ss l hs hj hk hf hph hrest ih =>
    intro hb e p st e₁ he e₂ st₂ hbody
    rcases ExecBodyO.split hbody with ⟨x, hx, _⟩ | ⟨e₃, st₃, h₁, h₂⟩
    · cases hx
    obtain ⟨d, hd, hterm⟩ := hL.jump hj
    obtain rfl : d = m := by simpa using hd
    have hblk : Y.block? f d = some mb := by rw [← hB]; exact hf
    have hbid : Y.bid mb = d := Syn.block?_bid hblk
    have hmb : Y.block? f (Y.bid mb) = some mb := by rw [hbid]; exact hblk
    have hone : OneBlock L C f (e, p, Y.bid b, st) (.next (e₃, some (Y.bid b), d, st₃)) :=
      .goto hb he h₁ (hterm e₃ st₃)
    obtain ⟨pl, el, stl, e₁l, hl, hel, hbl, hcont⟩ :=
      ih hmb (e := e₃) (p := some (Y.bid b)) (st := st₃) (e₁ := e₃) (enter_nil_phis hL hph) h₂
    refine ⟨pl, el, stl, e₁l, hl, hel, hbl, fun r ht o ho => ?_⟩
    have := hcont r ht ho
    rw [hbid] at this
    exact .next hone this

/-- If the output's statements halt, the input's run of the chain does. -/
theorem chain_halt (hL : TunLang L) (hB : ∀ id, X.B.find? id = Y.block? f id) :
    ∀ {b : B} {ss : List S} {l : B}, ChainOK (Y := Y) X b ss l → Y.block? f (Y.bid b) = some b →
      ∀ {e : L.Env} {p : Option Nat} {st : L.St} {e₁ : L.Env}, L.enter e p b = some e₁ →
        ∀ {x : L.H}, ExecBodyO L C e₁ ss st (.halt x) →
          ExecBlocksO L C f (e, p, Y.bid b, st) (.halt x) := by
  intro b ss l hch
  induction hch with
  | stop =>
    intro hb e p st e₁ he x hbody
    exact .done (.bodyHalt hb he hbody)
  | @step b mb m ss l hs hj hk hf hph hrest ih =>
    intro hb e p st e₁ he x hbody
    rcases ExecBodyO.split hbody with ⟨x', hx, hh⟩ | ⟨e₃, st₃, h₁, h₂⟩
    · cases hx
      exact .done (.bodyHalt hb he hh)
    obtain ⟨d, hd, hterm⟩ := hL.jump hj
    obtain rfl : d = m := by simpa using hd
    have hblk : Y.block? f d = some mb := by rw [← hB]; exact hf
    have hbid : Y.bid mb = d := Syn.block?_bid hblk
    have hmb : Y.block? f (Y.bid mb) = some mb := by rw [hbid]; exact hblk
    have hone : OneBlock L C f (e, p, Y.bid b, st) (.next (e₃, some (Y.bid b), d, st₃)) :=
      .goto hb he h₁ (hterm e₃ st₃)
    have := ih hmb (e := e₃) (p := some (Y.bid b)) (st := st₃) (e₁ := e₃)
      (enter_nil_phis hL hph) h₂
    rw [hbid] at this
    exact .next hone this

end chain

/-! ## A path of removed blocks -/

section path

variable {L : Lang Y} {C : CallRel L} {f f' : F} {X : MCtx B}

/-- A variable at the end of the block `prev` the input enters a path from, consumed along the path
    (`consumedAt`), is the operand of a phi at the end of the path, resolved through the removed blocks,
    at its type. -/
theorem ch_at (hB : ∀ id, X.B.find? id = Y.block? f id)
    (hfresh : ∀ rb, Y.block? f (Y.bid rb) = some rb → removedFresh Y X f' rb = true)
    {tin : List Phi} :
    ∀ {q d : Nat} {hops : List (B × Nat)} {last t : Nat}, PathOK (Y := Y) X q d hops last t →
      hopsOk Y tin hops = true → ∀ {x : Nat} {ty : Ty} {prev : B}, Y.bid prev = q →
        consumedAt Y tin x ty prev hops = true →
          ∃ ψ ∈ tin, (Steps.inc ψ last).bind (resolveOp Y hops) = some (.var x) ∧ ψ.ty = ty := by
  intro q d hops last t hp
  induction hp with
  | nil hk =>
    intro _ x ty prev hprev hc
    simp only [consumedAt, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨ψ, hψ, hinc, hty⟩ := hc
    rw [hprev] at hinc
    exact ⟨ψ, hψ, by rw [hinc]; rfl, hty⟩
  | @cons q d d₂ rb hops₂ last t hh hpath ih =>
    intro hhops x ty prev hprev hc
    obtain ⟨hk, hfind, -, -⟩ := X.hop_spec (Y := Y) hh
    have hblk : Y.block? f d = some rb := by rw [← hB]; exact hfind
    have hbid : Y.bid rb = d := Syn.block?_bid hblk
    obtain ⟨hnd, -⟩ := removedFresh_facts (hfresh rb (by rw [hbid]; exact hblk)) (by rw [hbid]; exact hk)
    simp only [hopsOk, Bool.and_eq_true, List.all_eq_true] at hhops
    have hres : ∀ ψ : Phi, (Steps.inc ψ last).bind (resolveOp Y ((rb, q) :: hops₂)) =
        ((Steps.inc ψ last).bind (resolveOp Y hops₂)).bind (substPhis q (Y.phis rb)) := fun ψ => by
      cases Steps.inc ψ last <;> rfl
    simp only [consumedAt, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hc
    rcases hc with ⟨χ, hχ, hinc, hty⟩ | ⟨hno, hc⟩
    · obtain ⟨ψ, hψ, heq, hty₂⟩ := ih hhops.2 hbid (hhops.1 χ hχ)
      rw [hprev] at hinc
      refine ⟨ψ, hψ, ?_, hty₂.trans hty⟩
      rw [hres, heq]
      simp [substPhis, mg_find_dst hnd hχ, hinc]
    · obtain ⟨ψ, hψ, heq, hty⟩ := ih hhops.2 hbid hc
      refine ⟨ψ, hψ, ?_, hty⟩
      rw [hres, heq]
      have hnone : (Y.phis rb).find? (·.dst == x) = none := by
        rw [List.find?_eq_none]
        intro φ hφ
        simpa using hno φ hφ
      simp [substPhis, hnone]

/-- The phis of the first removed block of a path, each used by a phi at the end of the path, whose
    operand on the edge the output evaluates: the operand of the phi, at the start of the path. -/
theorem ch (hB : ∀ id, X.B.find? id = Y.block? f id)
    (hfresh : ∀ rb, Y.block? f (Y.bid rb) = some rb → removedFresh Y X f' rb = true)
    {tin : List Phi} :
    ∀ {q d : Nat} {hops : List (B × Nat)} {last t : Nat}, PathOK (Y := Y) X q d hops last t →
      hopsOk Y tin hops = true → ∀ {rb : B} {p : Nat} {rest : List (B × Nat)},
        hops = (rb, p) :: rest → ∀ φ ∈ Y.phis rb, ∃ ψ ∈ tin,
          (Steps.inc ψ last).bind (resolveOp Y hops) = Steps.inc φ p ∧ ψ.ty = φ.ty := by
  intro q d hops last t hp hhops rb p rest heq φ hφ
  cases hp with
  | nil hk => cases heq
  | @cons q d d₂ rb₀ hops₂ last t hh hpath =>
    obtain ⟨rfl, rfl, rfl⟩ : rb₀ = rb ∧ q = p ∧ hops₂ = rest := by
      simp only [List.cons.injEq, Prod.mk.injEq] at heq
      exact ⟨heq.1.1, heq.1.2, heq.2⟩
    obtain ⟨hk, hfind, -, -⟩ := X.hop_spec (Y := Y) hh
    have hblk : Y.block? f d = some rb₀ := by rw [← hB]; exact hfind
    have hbid : Y.bid rb₀ = d := Syn.block?_bid hblk
    obtain ⟨hnd, -⟩ := removedFresh_facts (hfresh rb₀ (by rw [hbid]; exact hblk)) (by rw [hbid]; exact hk)
    simp only [hopsOk, Bool.and_eq_true, List.all_eq_true] at hhops
    obtain ⟨ψ, hψ, heq₂, hty⟩ := ch_at hB hfresh hpath hhops.2 hbid (hhops.1 φ hφ)
    refine ⟨ψ, hψ, ?_, hty⟩
    have hres : (Steps.inc ψ last).bind (resolveOp Y ((rb₀, q) :: hops₂)) =
        ((Steps.inc ψ last).bind (resolveOp Y hops₂)).bind (substPhis q (Y.phis rb₀)) := by
      cases Steps.inc ψ last <;> rfl
    rw [hres, heq₂]
    simp [substPhis, mg_find_dst hnd hφ]

/-- The input's run of the removed blocks of a path, when the output evaluates, at the end of it, an
    operand for each phi of the block the path ends at: the input evaluates them at its start (`hdem`,
    through `resolveOp`) and each fits its type (`hfit`).  The environment grows by the removed
    blocks' phis, which the output never binds. -/
theorem path_run (hL : MergeLang L) {Fits : Ty → L.V → Prop}
    (hFits : ∀ (e : L.Env) (ds : List (Nat × Ty)) (vs : List L.V),
      (∃ e₁, L.bindV e ds vs = some e₁) ↔
        (ds.length = vs.length ∧ List.Forall₂ (fun d v => Fits d.2 v) ds vs))
    (hB : ∀ id, X.B.find? id = Y.block? f id)
    (hfresh : ∀ rb, Y.block? f (Y.bid rb) = some rb → removedFresh Y X f' rb = true)
    {e' : L.Env} (hdom : DomOf Y f' e') {tin : List Phi} {last t : Nat} {st : L.St} :
    ∀ {q d : Nat} {hops : List (B × Nat)}, PathOK (Y := Y) X q d hops last t →
      hopsOk Y tin hops = true →
      ∀ {E : L.Env}, (∀ (k : Nat) (v : L.V), e'[k]? = some v → E[k]? = some v) → ∀ {vs : List L.V},
        List.Forall₂ (fun ψ v => Fits ψ.ty v) tin vs →
        List.Forall₂ (fun ψ v => ∃ x y, Steps.inc ψ last = some x ∧ resolveOp Y hops x = some y ∧
          L.evalOp E y = some v) tin vs →
        ∃ E' : L.Env, (∀ (k : Nat) (v : L.V), e'[k]? = some v → E'[k]? = some v) ∧
          (∀ o, ExecBlocksO L C f (E', some last, t, st) o →
            ExecBlocksO L C f (E, some q, d, st) o) ∧
          List.Forall₂ (fun ψ v => ∃ x, Steps.inc ψ last = some x ∧ L.evalOp E' x = some v) tin vs := by
  intro q d hops hp
  induction hp with
  | nil hk =>
    intro _ E hle vs _ hdem
    refine ⟨E, hle, fun o ho => ho, hdem.imp fun ψ v h => ?_⟩
    obtain ⟨x, y, h1, h2, h3⟩ := h
    simp only [resolveOp, Option.some.injEq] at h2
    subst h2
    exact ⟨x, h1, h3⟩
  | @cons q d d₂ rb hops₂ last t hh hpath ih =>
    intro hhops E hle vs hfit hdem
    obtain ⟨hk, hfind, hbody, hjump⟩ := X.hop_spec (Y := Y) hh
    have hblk : Y.block? f d = some rb := by rw [← hB]; exact hfind
    have hbid : Y.bid rb = d := Syn.block?_bid hblk
    have hfr := hfresh rb (by rw [hbid]; exact hblk)
    obtain ⟨hnd, hfd⟩ := removedFresh_facts hfr (by rw [hbid]; exact hk)
    have hch := ch hB hfresh (tin := tin) (.cons hh hpath) hhops rfl
    -- each phi of the removed block has an operand that the input evaluates, at a fitting type
    have hboth := mg_forall₂_and hfit hdem
    obtain ⟨vals, hmap, hvfit⟩ := mg_mapM_exists
      (g := fun φ => (some q) >>= Steps.inc φ >>= L.evalOp E)
      (P := fun φ w => Fits φ.ty w ∧ ∃ ψ ∈ tin, ∃ x y, Steps.inc ψ last = some x ∧
        resolveOp Y ((rb, q) :: hops₂) x = some y ∧ Steps.inc φ q = some y ∧ ψ.ty = φ.ty ∧
          L.evalOp E y = some w)
      (l := Y.phis rb) fun φ hφ => by
        obtain ⟨ψ, hψ, hres, hty⟩ := hch φ hφ
        obtain ⟨v, ⟨hfv, x, y, hx, hy, hv⟩⟩ := mg_forall₂_mem_left hboth hψ
        have hincφ : Steps.inc φ q = some y := by rw [← hres, hx]; simpa using hy
        refine ⟨v, ?_, hty ▸ hfv, ψ, hψ, x, y, hx, hy, hincφ, hty, hv⟩
        simp only [Option.bind_eq_bind, Option.bind_some, hincφ]
        exact hv
    have hlen := hvfit.length_eq
    have hfitφ : List.Forall₂ (fun φ w => Fits φ.ty w) (Y.phis rb) vals := hvfit.imp fun _ _ h => h.1
    have hbind : ∃ E', L.bindV E ((Y.phis rb).map fun φ => (φ.dst, φ.ty)) vals = some E' := by
      refine (hFits E _ vals).2 ⟨by simp [hlen], ?_⟩
      exact List.forall₂_map_left_iff.2 hfitφ
    obtain ⟨E', hbE⟩ := hbind
    have hen : L.enter E (some q) rb = some E' := by
      unfold Lang.enter
      rw [hmap]
      simpa using hbE
    have hsem := eval_after_enter hL hnd hen
    have hone : OneBlock L C f (E, some q, d, st) (.next (E', some d, d₂, st)) := by
      obtain ⟨d₃, hd₃, hterm⟩ := hL.jump hjump
      obtain rfl : d₃ = d₂ := by simpa using hd₃
      exact .goto hblk hen (by rw [hbody]; exact .nil) (hterm E' st)
    have hle' : ∀ (k : Nat) (v : L.V), e'[k]? = some v → E'[k]? = some v := by
      intro k v hk'
      have hnot : k ∉ ((Y.phis rb).map fun φ => (φ.dst, φ.ty)).map (·.1) := by
        intro hmem
        simp only [List.map_map, List.mem_map, Function.comp] at hmem
        obtain ⟨φ, hφ, hdk⟩ := hmem
        have h1 := hdom k v hk'
        rw [← hdk, hfd φ hφ] at h1
        cases h1
      rw [hL.bindV_ne hbE k hnot]
      exact hle k v hk'
    have hdem' : List.Forall₂ (fun ψ v => ∃ x y, Steps.inc ψ last = some x ∧
        resolveOp Y hops₂ x = some y ∧ L.evalOp E' y = some v) tin vs := by
      refine hdem.imp fun ψ v h => ?_
      obtain ⟨x, y, hx, hy, hv⟩ := h
      simp only [resolveOp, Option.bind_eq_some_iff] at hy
      obtain ⟨y₂, hy₂, hsub⟩ := hy
      refine ⟨x, y₂, hx, hy₂, ?_⟩
      rw [hsem y₂, hsub]
      exact hv
    obtain ⟨E'', hle'', himp, hfin⟩ := ih (hopsOk_tail hhops) hle' hfit hdem'
    exact ⟨E'', hle'', fun o ho => .next hone (himp o ho), hfin⟩

end path

end Fe.Sonatina.Cfg
