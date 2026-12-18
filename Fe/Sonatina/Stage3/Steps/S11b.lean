import Fe.Sonatina.Cfg.PadRel
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Steps.S11bCheck

/-!
# S11b: `promote_mallocs` (`s3/promote`)

Sonatina's `promote_local_mallocs` (`crates/codegen/src/isa/evm/local_malloc.rs`) replaces each
`vR.T = evm_malloc C.i256` (`C` a constant, `0 < C ≤ 256`) by the window

    vA.*[i256; k] = alloca [i256; k];
    vB.T = bitcast vA T;

(`k = ⌈C / 32⌉`) and renames every use of `vR` to `vB`.  `S11b.checkFunc f f'` checks that `f'` is `f`
so rewritten, at each site it chooses; `secCheckUpdate` and `checkUpdate` do it for the functions a step
lists, and `checkFunc_sound`, `secCheckUpdate_sound` and `checkUpdate_sound` say that a pair they accept is
a refinement (`FuncSim` at `Rel.injPadSub`, `H.SecRefines`, `H.ObjRefines`).

**Why it is a refinement.**  The output allocates a block of `32 k ≥ C` bytes at an address word `addr`
with `AddrOk addr (32 k)`, and does not count it in the heap budget; the input allocates a block of `C`
bytes at the same address word, with `AddrOk addr C` (which the larger block gives), and counts
`align32 C`.  The simulation gives the input the first `C` of the output's bytes, so the output's block
is larger than the input's by `32 k - C < 32` bytes (`StRelP.site`, `Cfg/PadRel.lean`: the output state
is related through its truncation to the input's block sizes).  The pointers `vB` (a `bitcast` of a
pointer to a pointer type keeps its origin) and `vR` are related.  An output access in `[C, 32 k)` is `ub`
in the input (`H.State.range` is the only reader of a block's size), which `Rel.injPadSub` excuses; an
output that halts is related to an input that halts `ub`.  The input's counter is the larger
(`Rel.injPadSub`): where it is past the budget the input's `evm_malloc` ends the run `exhausted`, which
excuses the output's continuing.  No other instruction reads the counter or the block's kind.  A window
whose block is smaller than `C` (`k - 1`) is not related: it is refused, as is any `k` other than
`⌈C / 32⌉`.

**What `checkFunc` checks.**  As `S11a.checkFunc`, with the site in place of the window.  `pairsOf`
reads off `f'` which sites it has and the `vB` of each, as a renaming `ps` (`vR` to `vB`): a guess,
never trusted.  `blocksOk` and `bodyOk` then check, with `ps`:
- the same name, parameters and return types, the same blocks in the same order with the same ids;
  each block's phis and terminator are the input's with each operand renamed (`vR ↦ vB`);
- each block's statements are the input's, each with its operands renamed (the same definitions),
  except that `vR.T = evm_malloc C.i256` with `T` a pointer type may be, at its place, exactly
  `winStmts ((C + 31) / 32) vA vB T`, with `ps.lookup vR = some vB`;
- the `vB`s and the `vA`s are pairwise distinct (`Glob.news`) and none occurs anywhere in `f`
  (`Glob.newsK`); no replaced result `vR` is named anywhere in `f'` (`Glob.rsK'`).
-/

namespace Fe.Sonatina.Stage3.Place.S11b

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.S11a (renId renId_none renId_some Glob BodyIn BodyDefs dstOf idSet
  idSet_find execBody_nil execBody_full exec_alloca exec_stmt_ok bindVals_single
  sizeOf_arr ren_mem func?_aligned)

/-! ## The statements -/

theorem winOk_spec {T : Ty} {C : Nat} {body : List HStmt} {vA vB : Nat} {rest : List HStmt}
    (h : winOk T C body = some (vA, vB, rest)) :
    isPtrTy T = true ∧ body = winStmts ((C + 31) / 32) vA vB T ++ rest := by
  simp only [winOk] at h
  split at h
  · rename_i hc
    cases h
    refine ⟨hc.1, ?_⟩
    rw [← hc.2]
    exact (List.take_append_drop _ _).symm
  · cases h

/-! ### What an accepted pair gives -/

theorem checkFunc_spec {f f' : HFunc} (h : checkFunc f f' = true) :
    f'.name = f.name ∧ f'.params = f.params ∧
      ∃ sc dr, blocksOk (pairsOf f f') f.blocks f'.blocks = .ok (sc, dr) ∧
        Glob (pairsOf f f') sc f f' ∧ ∀ x ∈ dr, x ∉ f'.ids := by
  unfold checkFunc whyFunc at h
  simp only [Option.isNone_iff_eq_none] at h
  by_cases h1 : f'.name = f.name
  swap; · simp [h1] at h
  by_cases h2 : f'.params = f.params
  swap; · simp [h1, h2] at h
  by_cases h3 : f'.rets = f.rets
  swap; · simp [h1, h2, h3] at h
  simp only [h1, h2, h3, ne_eq, not_true_eq_false, ↓reduceIte] at h
  rcases hb : blocksOk (pairsOf f f') f.blocks f'.blocks with e | ⟨sc, dr⟩
  · rw [hb] at h; simp at h
  rw [hb] at h
  refine ⟨h1, h2, sc, dr, rfl, ?_⟩
  simp only [] at h
  by_cases h5 : ((pairsOf f f').map (·.2) ++ sc).Nodup
  swap; · simp [h5] at h
  by_cases h6 : ((pairsOf f f').map (·.2) ++ sc).all (fun x => ((idSet f).find? x).isNone) = true
  swap; · simp [h5, h6] at h
  by_cases h7 : (pairsOf f f').all (fun p => ((idSet f').find? p.1).isNone) = true
  swap; · simp [h5, h6, h7] at h
  by_cases h8 : dr.all (fun x => ((idSet f').find? x).isNone) = true
  swap; · simp [h5, h6, h7, h8] at h
  refine ⟨⟨h5, fun x hx hxf => ?_, fun p hp hpf => ?_⟩, fun x hx hxf' => ?_⟩
  · have := List.all_eq_true.mp h6 x hx
    simp [idSet_find, hxf] at this
  · have := List.all_eq_true.mp h7 p hp
    simp [idSet_find, hpf] at this
  · have := List.all_eq_true.mp h8 x hx
    simp [idSet_find, hxf'] at this

/-! ### The statements and blocks the check accepts -/

theorem bodyOk_nil {ps : List (Nat × Nat)} {body' : List HStmt} {sc dr : List Nat}
    (h : bodyOk ps [] body' = .ok (sc, dr)) : body' = [] ∧ sc = [] ∧ dr = [] := by
  cases body' with
  | nil => simp [bodyOk] at h; exact ⟨rfl, h⟩
  | cons _ _ => simp [bodyOk] at h

theorem bodyOk_cons {ps : List (Nat × Nat)} {s : HStmt} {rest body' : List HStmt} {scb drb : List Nat}
    (h : bodyOk ps (s :: rest) body' = .ok (scb, drb)) :
    (∃ s' rest', body' = s' :: rest' ∧
      ((s' = s.mapOps (renOp (renId ps)) ∧ bodyOk ps rest rest' = .ok (scb, drb)) ∨
        ∃ vR T bits C vA vB rest'' scb', s.dsts = [(vR, T)] ∧
          s.inst = .base (.malloc (.imm bits C)) ∧
          winOk T C (s' :: rest') = some (vA, vB, rest'') ∧
          ps.lookup vR = some vB ∧ bodyOk ps rest rest'' = .ok (scb', drb) ∧ scb = vA :: scb')) ∨
    (∃ vR T bits C drb', s.dsts = [(vR, T)] ∧ s.inst = .base (.malloc (.imm bits C)) ∧
      isPtrTy T = true ∧ ps.lookup vR = none ∧
      bodyOk ps rest body' = .ok (scb, drb') ∧ drb = vR :: drb') := by
  cases body' with
  | nil =>
    right
    unfold bodyOk at h
    split at h
    · rename_i vR T bits C hd hi
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
        rcases hb : bodyOk ps rest [] with e | ⟨sc', dr'⟩
        · rw [hb] at h; simp [Except.map] at h
        · rw [hb] at h
          simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; exact ⟨vR, T, bits, C, dr', hd, hi, hcond.1, hcond.2, rfl, rfl⟩
      · cases h
    · cases h
  | cons s' rest' =>
    unfold bodyOk at h
    split at h
    · rename_i hs'
      exact .inl ⟨s', rest', rfl, .inl ⟨hs', h⟩⟩
    · split at h
      · rename_i vR T bits C hd hi
        split at h
        · rename_i vA vB rest'' hw
          split at h
          · rename_i hl
            rcases hb : bodyOk ps rest rest'' with e | ⟨scb', drb'⟩
            · rw [hb] at h; simp [Except.map] at h
            · rw [hb] at h
              simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨s', rest', rfl, .inr ⟨vR, T, bits, C, vA, vB, rest'', scb',
                hd, hi, hw, hl, hb, rfl⟩⟩
          · split at h
            · rename_i hcond
              simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
              rcases hb : bodyOk ps rest (s' :: rest') with e | ⟨sc', dr'⟩
              · rw [hb] at h; simp [Except.map] at h
              · rw [hb] at h
                simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact .inr ⟨vR, T, bits, C, dr', hd, hi, hcond.1, hcond.2, rfl, rfl⟩
            · cases h
        · split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hcond
            rcases hb : bodyOk ps rest (s' :: rest') with e | ⟨sc', dr'⟩
            · rw [hb] at h; simp [Except.map] at h
            · rw [hb] at h
              simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h; exact .inr ⟨vR, T, bits, C, dr', hd, hi, hcond.1, hcond.2, rfl, rfl⟩
          · cases h
      · cases h

/-- An aligned block: the same id, phis and terminator renamed, statements accepted by `bodyOk`
    with ids among `sc` and deleted malloc ids among `dr`. -/
def BlkSpec (ps : List (Nat × Nat)) (sc dr : List Nat) (b' b : HBlock) : Prop :=
  b'.id = b.id ∧ b'.phis = b.phis.map (mapPhi (renOp (renId ps))) ∧
    b'.term = b.term.mapOps (renOp (renId ps)) ∧
    ∃ scb drb, bodyOk ps b.body b'.body = .ok (scb, drb) ∧ scb.Sublist sc ∧ drb.Sublist dr

theorem blocksOk_spec {ps : List (Nat × Nat)} :
    ∀ {bs bs' : List HBlock} {sc dr : List Nat}, blocksOk ps bs bs' = .ok (sc, dr) →
      List.Forall₂ (BlkSpec ps sc dr) bs' bs
  | [], [], sc, dr, h => .nil
  | [], _ :: _, sc, dr, h => by simp [blocksOk] at h
  | _ :: _, [], sc, dr, h => by simp [blocksOk] at h
  | b :: bs, b' :: bs', sc, dr, h => by
    unfold blocksOk at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        split at h
        · cases h
        · rename_i h3
          rcases hb : bodyOk ps b.body b'.body with e | ⟨scb, drb⟩
          · rw [hb] at h; simp at h
          · rw [hb] at h
            rcases hr : blocksOk ps bs bs' with e | ⟨scr, drr⟩
            · rw [hr] at h; simp at h
            · rw [hr] at h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine .cons ⟨by simpa using h1, by simpa using h2, by simpa using h3, scb, drb, hb,
                List.sublist_append_left _ _, List.sublist_append_left _ _⟩ ?_
              refine List.Forall₂.imp (fun {b' b} hsp => ?_) (blocksOk_spec hr)
              obtain ⟨a1, a2, a3, scb', drb', hb', hsub, hsubd⟩ := hsp
              exact ⟨a1, a2, a3, scb', drb', hb', hsub.trans (List.sublist_append_right _ _),
                hsubd.trans (List.sublist_append_right _ _)⟩

theorem find_aligned {ps : List (Nat × Nat)} {sc dr : List Nat} {id : Nat} :
    ∀ {bs' bs : List HBlock}, List.Forall₂ (BlkSpec ps sc dr) bs' bs → ∀ {ob : HBlock},
      bs'.find? (·.id == id) = some ob →
      ∃ bb, bs.find? (·.id == id) = some bb ∧ BlkSpec ps sc dr ob bb
  | _, _, .nil, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, _, hb => by
    simp only [List.find?_cons] at hb ⊢
    rw [hr.1] at hb
    cases hid : (a.id == id) with
    | true => rw [hid] at hb; cases hb; exact ⟨a, rfl, hr⟩
    | false => rw [hid] at hb; exact find_aligned hl hb

theorem head_aligned {ps : List (Nat × Nat)} {sc dr : List Nat} :
    ∀ {bs' bs : List HBlock}, List.Forall₂ (BlkSpec ps sc dr) bs' bs → ∀ {b' : HBlock},
      bs'.head? = some b' → ∃ b, bs.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

/-! ## The simulation -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

theorem stmt_sim {keys : List Nat} {ren : Nat → Nat} {ρ : Inj} {e' e : HEnv} {st' st : H.State}
    {s : HStmt} {r' : SRes H.Val H.State H.Outcome} (hs : StRelP ρ st' st)
    (he : EnvM keys ren ρ e' e) (hk : KeysOps keys s.inst.ops)
    (h : HStep c I e' st' (s.mapOps (renOp ren)) r') :
    ∃ r, HStep c I e st s r ∧ (Rel.injPadSub c I).sres ρ r' r :=
  hstep_rel_pad hs he.pull (hstep_mapOps (fun o ho => (evalOp_pull (hk o ho)).symm) h)

theorem term_sim {keys : List Nat} {ren : Nat → Nat} {ρ : Inj} {e' e : HEnv} {st' st : H.State}
    {t : HTerm} {r' : TRes H.Val H.State H.Outcome} (hs : StRelP ρ st' st)
    (he : EnvM keys ren ρ e' e) (hk : KeysOps keys t.ops)
    (h : hTRes st' (H.stepTerm I e' st' (t.mapOps (renOp ren))) = some r') :
    ∃ r, hTRes st (H.stepTerm I e st t) = some r ∧ (Rel.injPadSub c I).tres ρ r' r := by
  rw [stepTerm_mapOps I st' (renOp ren) t (fun o ho => (evalOp_pull (hk o ho)).symm)] at h
  exact hterm_rel_pad hs he.pull h

/-! ### The environment after a site -/

theorem EnvM.site {keys : List Nat} {ρ : Inj} {e' e e'₁ : HEnv} {vR vB vA : Nat}
    {ps : List (Nat × Nat)} {sc : List Nat} {f f' : HFunc} {v' v : H.Val}
    (G : Glob ps sc f f') (hkeys : keys = f.ids)
    (he : EnvM keys (renId ps) ρ e' e) (hl : ps.lookup vR = some vB) (hvA : vA ∈ sc)
    (hrel : ValRel ρ v' v) (hd : e'₁[vB]? = some v')
    (henv : ∀ x, x ≠ vB → x ≠ vA → e'₁[x]? = e'[x]?) :
    EnvM keys (renId ps) ρ e'₁ (e.insert vR v) := by
  subst hkeys
  intro k hk w' hw
  by_cases hrk : renId ps k = vB
  · have hkR := G.ren_digest hl k hk hrk
    subst hkR
    rw [hrk, hd] at hw
    cases hw
    exact ⟨_, by rw [insert_get]; simp, hrel⟩
  · have hnot : renId ps k ≠ vA := fun hmem => by
      rcases ren_mem (ps := ps) hk with hr | hr
      · exact G.sc_notK hvA (hmem ▸ hr)
      · exact G.sc_notD hvA (hmem ▸ hr)
    rw [henv _ hrk hnot] at hw
    obtain ⟨w, hw₁, hrel'⟩ := he k hk w' hw
    have hkR : vR ≠ k := fun hh => hrk (by rw [← hh]; exact renId_some hl)
    exact ⟨w, by rw [insert_get, ite_eq_right hkR]; exact hw₁, hrel'⟩

/-- Every variable bound in `e'` is in `keys`. -/
def EnvIn (keys : List Nat) (e' : HEnv) : Prop := ∀ x, x ∉ keys → e'[x]? = none

theorem EnvIn.empty (keys : List Nat) : EnvIn keys {} := fun _ _ => by simp

theorem EnvIn.insert {keys : List Nat} {e' : HEnv} (h : EnvIn keys e') {x : Nat} (hx : x ∈ keys)
    (v : H.Val) : EnvIn keys (e'.insert x v) := fun y hy => by
  have hne : x ≠ y := fun heq => hy (heq ▸ hx)
  rw [insert_get, ite_eq_right hne]
  exact h y hy

private theorem envIn_foldl {keys : List Nat} :
    ∀ (ps : List ((Nat × Ty) × H.Val)) {e' : HEnv},
      EnvIn keys e' → (∀ p ∈ ps, p.1.1 ∈ keys) →
      EnvIn keys (ps.foldl (fun env p => env.insert p.1.1 p.2) e')
  | [], _, he, _ => he
  | p :: ps, _, he, hp =>
    envIn_foldl ps (he.insert (hp p (List.mem_cons_self ..)) p.2)
      (fun q hq => hp q (List.mem_cons_of_mem _ hq))

theorem EnvIn.bindVals {structs : List (String × List Ty)} {keys : List Nat}
    {dsts : List (Nat × Ty)} {vals : List H.Val} {e' e'₁ : HEnv}
    (he : EnvIn keys e') (hd : ∀ d ∈ dsts, d.1 ∈ keys)
    (hb : H.bindVals structs e' dsts vals = some e'₁) : EnvIn keys e'₁ := by
  unfold H.bindVals at hb
  split at hb
  · cases hb
    exact envIn_foldl (dsts.zip vals) he fun p hp => hd p.1 (List.of_mem_zip hp).1
  · cases hb

theorem EnvIn.enter {structs : List (String × List Ty)} {keys : List Nat} {e' e'₁ : HEnv}
    {p : Option Nat} {blk : HBlock} (he : EnvIn keys e')
    (hphis : ∀ φ ∈ blk.phis, φ.dst ∈ keys) (hen : H.enter structs e' p blk = some e'₁) :
    EnvIn keys e'₁ := by
  rw [enter_phiVals] at hen
  cases hpv : phiVals e' p blk.phis with
  | none => rw [hpv] at hen; cases hen
  | some vals =>
    rw [hpv] at hen
    refine he.bindVals (fun d hd => ?_) hen
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact hphis φ hφ

theorem EnvM.drop {keys keys' : List Nat} {ρ : Inj} {e' e : HEnv} {vR : Nat}
    {ps : List (Nat × Nat)} {v : H.Val}
    (he : EnvM keys (renId ps) ρ e' e) (hin' : EnvIn keys' e')
    (hl : ps.lookup vR = none) (hnot : vR ∉ keys') :
    EnvM keys (renId ps) ρ e' (e.insert vR v) := by
  intro k hk w' hw
  by_cases hkv : vR = k
  · subst hkv
    rw [renId_none hl] at hw
    rw [hin' vR hnot] at hw
    cases hw
  · obtain ⟨w, hw₁, hrel⟩ := he k hk w' hw
    exact ⟨w, by rw [insert_get, ite_eq_right hkv]; exact hw₁, hrel⟩

/-! ### Running the site -/

theorem stepInst_bitcast (e : HEnv) (st : H.State) {vA b o : Nat} {q : Ty}
    (he : e[vA]? = some (.ptr b o)) :
    H.stepInst c I e st (.base (.cast .bitcast (.var vA) (.ptr q))) = .ok [.ptr b o] st := by
  simp [H.stepInst, H.evalOp, he, H.castVal, H.Ty.value, H.Val.isScalar]

theorem exec_bitcast {C : CallRel (HLang c I)} {e : HEnv} {vA vB b : Nat} {q : Ty}
    {rest : List HStmt} {st : H.State} {o' : BOut H.Val H.State H.Outcome}
    (he : e[vA]? = some (.ptr b 0))
    (h : ExecBodyO (HLang c I) C e
      (⟨[(vB, .ptr q)], .base (.cast .bitcast (.var vA) (.ptr q))⟩ :: rest) st o') :
    ExecBodyO (HLang c I) C (e.insert vB (.ptr b 0)) rest st o' := by
  obtain ⟨vals, st₂, e₁, hi, hb, hr⟩ := exec_stmt_ok (c := c) (I := I) (by simp) (by simp)
    (by simp) (.inl ⟨_, _, stepInst_bitcast e st he⟩) h
  have hi' := (stepInst_bitcast (c := c) (I := I) (q := q) e st he).symm.trans hi
  simp only [IRes.ok.injEq] at hi'
  obtain ⟨rfl, rfl⟩ := hi'
  have hb' : H.bindVals c.structs e [(vB, .ptr q)] [.ptr b 0] = some e₁ := hb
  rw [bindVals_single _ _ _ _ _ (by simp [H.Val.fits])] at hb'
  cases hb'
  exact hr

/-! ### A block's statements -/

theorem body_sim {ps : List (Nat × Nat)} {sc dr : List Nat} {f f' : HFunc}
    (G : Glob ps sc f f') (hdr : ∀ x ∈ dr, x ∉ f'.ids)
    {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injPadSub c I) C' C) :
    ∀ (body body' : List HStmt) (scb drb : List Nat), bodyOk ps body body' = .ok (scb, drb) →
      scb.Sublist sc → drb.Sublist dr → BodyIn f.ids body → BodyDefs f'.ids body' →
      ∀ (ρ : Inj) (e' e : HEnv) (st' st : H.State) (o' : BOut H.Val H.State H.Outcome),
        EnvM f.ids (renId ps) ρ e' e → EnvIn f'.ids e' → StRelP ρ st' st →
        ExecBodyO (HLang c I) C' e' body' st' o' →
        ∃ b, ExecBodyO (HLang c I) C e body st b ∧
          (Rel.injPadWith c I (fun ρ e' e => EnvM f.ids (renId ps) ρ e' e ∧ EnvIn f'.ids e')).bref ρ o' b := by
  intro body
  induction body with
  | nil =>
    intro body' scb drb hok _ _ _ _ ρ e' e st' st o' he he'in hs h
    obtain ⟨rfl, rfl, rfl⟩ := bodyOk_nil hok
    have := execBody_nil h
    subst this
    exact ⟨_, .nil, .inr ⟨ρ, Inj.le_refl ρ, ⟨he, he'in⟩, hs⟩⟩
  | cons s rest ih =>
    intro body' scb drb hok hsub hsubd hin hdef ρ e' e st' st o' he he'in hs h
    have hins := hin s (List.mem_cons_self ..)
    have hin' : BodyIn f.ids rest := fun t ht => hin t (List.mem_cons_of_mem _ ht)
    rcases bodyOk_cons hok with ⟨s', rest', rfl, hcase⟩ |
      ⟨vR, T, bits, C₀, drb', hd, hi, hT, hl, hrest, rfl⟩
    · rcases hcase with ⟨rfl, hrest⟩ |
        ⟨vR, T, bits, C₀, vA, vB, rest'', scb', hd, hi, hw, hl, hrest, rfl⟩
      · -- an unchanged statement, its operands renamed
        have hdef' : BodyDefs f'.ids rest' := fun t ht => hdef t (List.mem_cons_of_mem _ ht)
        have hsd : ∀ d ∈ (s.mapOps (renOp (renId ps))).dsts, d.1 ∈ f'.ids :=
          hdef _ (List.mem_cons_self ..)
        have hplain : ∀ d ∈ s.dsts, Plain f.ids (renId ps) d.1 := fun d hd =>
          G.plain' (hins.2 d hd) (hdef _ (List.mem_cons_self ..) d hd)
        rcases execBody_full h with ⟨vs', st₁', e₁', hstep, hb, hr⟩ | ⟨x', hstep, rfl⟩ |
            ⟨g, as', vs', rs', st₁', e₁', hcall, ha, hc, hb, hr⟩ | ⟨g, as', vs', x', hcall, ha, hc, rfl⟩
        · obtain ⟨r, hr₀, hrel⟩ := stmt_sim hs he hins.1 hstep
          cases r with
          | halt x => exact ⟨_, .halt hr₀, .inl ⟨x, rfl, hrel⟩⟩
          | ok vs st₁ =>
            obtain ⟨ρ', hle, hvs, hst₁⟩ := hrel
            obtain ⟨e₁, he₁, hrel₁⟩ := (he.mono hle).bindVals c.structs hvs hplain hb
            have he₁'in : EnvIn f'.ids e₁' := he'in.bindVals hsd hb
            obtain ⟨b, hb₀, hbr⟩ := ih rest' scb drb hrest hsub hsubd hin' hdef' ρ' e₁' e₁ st₁' st₁ o'
              hrel₁ he₁'in hst₁ hr
            exact ⟨b, .step hr₀ he₁ hb₀, Rel.bref_weaken hle hbr⟩
        · obtain ⟨r, hr₀, hrel⟩ := stmt_sim hs he hins.1 hstep
          cases r with
          | ok vs st₁ => exact hrel.elim
          | halt x => exact ⟨_, .halt hr₀, .inr hrel⟩
        · obtain ⟨as, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call hcall
          have hargs : as.mapM (H.evalOp (pullEnv f.ids (renId ps) e')) = some vs' := by
            rw [← mapM_agree (H.evalOp e') (H.evalOp (pullEnv f.ids (renId ps) e')) (renOp (renId ps))
              as (fun o ho => (evalOp_pull (hins.1 o (by simpa [hsi, HInst.ops, Inst.args] using ho))).symm)]
            exact ha
          obtain ⟨vs, hvs, hrel⟩ := mapM_evalOp_rel he.pull as hargs
          obtain ⟨o, ho, hor⟩ := hC ρ g vs' vs st' st _ hrel hs hc
          have hcs : hSyn.call? s = some (g, as) := hSyn_call.mpr hsi
          rcases hor with ⟨x, rfl, hx⟩ | hor
          · exact ⟨_, .callHalt hcs hvs ho, .inl ⟨x, rfl, hx⟩⟩
          · cases o with
            | halt x => exact hor.elim
            | ret rs st₁ =>
              obtain ⟨ρ', hle, hrs, hst₁⟩ := hor
              obtain ⟨e₁, he₁, hrel₁⟩ := (he.mono hle).bindVals c.structs hrs hplain hb
              have he₁'in : EnvIn f'.ids e₁' := he'in.bindVals hsd hb
              obtain ⟨b, hb₀, hbr⟩ := ih rest' scb drb hrest hsub hsubd hin' hdef' ρ' e₁' e₁ st₁' st₁ o'
                hrel₁ he₁'in hst₁ hr
              exact ⟨b, .call hcs hvs ho he₁ hb₀, Rel.bref_weaken hle hbr⟩
        · obtain ⟨as, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call hcall
          have hargs : as.mapM (H.evalOp (pullEnv f.ids (renId ps) e')) = some vs' := by
            rw [← mapM_agree (H.evalOp e') (H.evalOp (pullEnv f.ids (renId ps) e')) (renOp (renId ps))
              as (fun o ho => (evalOp_pull (hins.1 o (by simpa [hsi, HInst.ops, Inst.args] using ho))).symm)]
            exact ha
          obtain ⟨vs, hvs, hrel⟩ := mapM_evalOp_rel he.pull as hargs
          obtain ⟨o, ho, hor⟩ := hC ρ g vs' vs st' st _ hrel hs hc
          have hcs : hSyn.call? s = some (g, as) := hSyn_call.mpr hsi
          rcases hor with ⟨x, rfl, hx⟩ | hor
          · exact ⟨_, .callHalt hcs hvs ho, .inl ⟨x, rfl, hx⟩⟩
          · cases o with
            | ret rs st₁ => exact hor.elim
            | halt x => exact ⟨_, .callHalt hcs hvs ho, .inr hor⟩
      · -- a malloc promoted to a scratch block
        have hs₀ : s = ⟨[(vR, T)], .base (.malloc (.imm bits C₀))⟩ := by
          cases s
          simp_all
        subst hs₀
        obtain ⟨hT, hbody⟩ := winOk_spec hw
        obtain ⟨q, rfl⟩ : ∃ q, T = .ptr q := by
          cases T <;> simp [isPtrTy] at hT
          exact ⟨_, rfl⟩
        have hsub₁ : vA ∈ sc := hsub.subset (List.mem_cons_self ..)
        have hsub₂ : scb'.Sublist sc := (List.sublist_cons_self vA scb').trans hsub
        have hdef' : BodyDefs f'.ids rest'' := fun t ht =>
          hdef t (by rw [hbody]; exact List.mem_append_right _ ht)
        have hvA_in : vA ∈ f'.ids := by
          have := hdef ⟨[(vA, .ptr (.array (.int 256) ((C₀ + 31) / 32)))],
            .base (.alloca (.array (.int 256) ((C₀ + 31) / 32)))⟩
            (by rw [hbody]; simp [winStmts])
          exact this (vA, _) (List.mem_cons_self ..)
        have hvB_in : vB ∈ f'.ids := by
          have := hdef ⟨[(vB, .ptr q)], .base (.cast .bitcast (.var vA) (.ptr q))⟩
            (by rw [hbody]; simp [winStmts])
          exact this (vB, _) (List.mem_cons_self ..)
        rw [hbody] at h
        simp only [winStmts, List.cons_append, List.nil_append] at h
        obtain ⟨n, addr, fresh, hn, ha, hf, h₁⟩ := exec_alloca h
        rw [sizeOf_arr] at hn
        obtain rfl := Option.some.inj hn
        have hk : C₀ ≤ (C₀ + 31) / 32 * 32 := by omega
        have h₂ := exec_bitcast (b := st'.blocks.size) (by rw [insert_get]; simp) h₁
        have hw : st.word (.int bits C₀) = C₀ := rfl
        by_cases hbud : st.heapReq + H.align32 C₀ < H.heapBudget
        · -- the input's block is the first `C₀` bytes of the output's
          have ha₀ : H.AddrOk addr C₀ := ⟨ha.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left hk _) ha.2⟩
          have hf₀ : (fresh.take C₀).length = C₀ := by
            rw [List.length_take, hf]; exact Nat.min_eq_left hk
          have hstep : HStep c I e st ⟨[(vR, .ptr q)], .base (.malloc (.imm bits C₀))⟩
              (.ok [.ptr st.blocks.size 0]
                { st.alloc .malloc C₀ addr (fresh.take C₀) with heapReq := st.heapReq + H.align32 C₀ }) :=
            HStep.malloc (v := .int bits C₀) rfl rfl rfl (by rw [hw]; exact hbud) (by rw [hw]; exact ha₀)
              (by rw [hw]; exact hf₀)
          have hbind : H.bindVals c.structs e [(vR, .ptr q)] [.ptr st.blocks.size 0] =
              some (e.insert vR (.ptr st.blocks.size 0)) :=
            bindVals_single _ _ _ _ _ (by simp [H.Val.fits])
          obtain ⟨ρ', hle, hptr, hst₂⟩ := hs.site .alloca .malloc _ C₀ addr fresh hf hk
          have hnew := EnvM.site (e'₁ := (e'.insert vA (.ptr st'.blocks.size 0)).insert vB
              (.ptr st'.blocks.size 0)) G rfl (he.mono hle) hl hsub₁ hptr
            (by rw [insert_get]; simp)
            (fun x h1 h2 => by rw [insert_get, insert_get, ite_eq_right (Ne.symm h1),
              ite_eq_right (Ne.symm h2)])
          have he₂'in : EnvIn f'.ids ((e'.insert vA (.ptr st'.blocks.size 0)).insert vB
              (.ptr st'.blocks.size 0)) := (he'in.insert hvA_in _).insert hvB_in _
          obtain ⟨b, hb₀, hbr⟩ := ih rest'' scb' drb hrest hsub₂ hsubd hin' hdef' _ _ _ _ _ o'
            hnew he₂'in hst₂ h₂
          exact ⟨b, .step hstep hbind hb₀, Rel.bref_weaken hle hbr⟩
        · exact ⟨.halt .exhausted, .halt (HStep.exhausted (v := .int bits C₀) rfl rfl rfl
            (by rw [hw]; exact Nat.not_lt.mp hbud)), .inl ⟨.exhausted, rfl, Or.inr rfl⟩⟩
    · -- a dead malloc deleted in the output
      have hs₀ : s = ⟨[(vR, T)], .base (.malloc (.imm bits C₀))⟩ := by
        cases s
        simp_all
      subst hs₀
      obtain ⟨q, rfl⟩ : ∃ q, T = .ptr q := by
        cases T <;> simp [isPtrTy] at hT
        exact ⟨_, rfl⟩
      have hvR_not : vR ∉ f'.ids := hdr vR (hsubd.subset (List.mem_cons_self ..))
      have hsubd₂ : drb'.Sublist dr := (List.sublist_cons_self vR drb').trans hsubd
      have hw : st.word (.int bits C₀) = C₀ := rfl
      by_cases hbud : st.heapReq + H.align32 C₀ < H.heapBudget
      · have hleC : C₀ ≤ H.align32 C₀ := by simp [H.align32]; omega
        have ha₀ : H.AddrOk 1 C₀ := by
          refine ⟨Nat.le_refl 1, ?_⟩
          have hhb : H.heapBudget = 2 ^ 255 := rfl
          have : C₀ < 2 ^ 255 := by omega
          have : 2 ^ 255 + 1 < 2 ^ 256 := by decide
          omega
        have hf₀ : (List.replicate C₀ (0 : UInt8)).length = C₀ := List.length_replicate
        have hstep : HStep c I e st ⟨[(vR, .ptr q)], .base (.malloc (.imm bits C₀))⟩
            (.ok [.ptr st.blocks.size 0]
              { st.alloc .malloc C₀ 1 (List.replicate C₀ 0) with heapReq := st.heapReq + H.align32 C₀ }) :=
          HStep.malloc (v := .int bits C₀) rfl rfl rfl (by rw [hw]; exact hbud) (by rw [hw]; exact ha₀)
            (by rw [hw]; exact hf₀)
        have hbind : H.bindVals c.structs e [(vR, .ptr q)] [.ptr st.blocks.size 0] =
            some (e.insert vR (.ptr st.blocks.size 0)) :=
          bindVals_single _ _ _ _ _ (by simp [H.Val.fits])
        have hst₂ := hs.alloc_right .malloc C₀ 1 (List.replicate C₀ 0)
        have hnew := EnvM.drop he he'in hl hvR_not (v := .ptr st.blocks.size 0)
        obtain ⟨b, hb₀, hbr⟩ := ih body' scb drb' hrest hsub hsubd₂ hin' hdef ρ e' _ st' _ o'
          hnew he'in hst₂ h
        exact ⟨b, .step hstep hbind hb₀, hbr⟩
      · exact ⟨.halt .exhausted, .halt (HStep.exhausted (v := .int bits C₀) rfl rfl rfl
          (by rw [hw]; exact Nat.not_lt.mp hbud)), .inl ⟨.exhausted, rfl, Or.inr rfl⟩⟩

/-! ### A function -/

/-- An accepted pair of functions is a refinement: every run of `f'`, from related arguments and
    states, is matched by a run of `f` from them, whose result relates (or which is `ub` or
    `exhausted`). -/
theorem promote_funcSimAt {ps : List (Nat × Nat)} {sc dr : List Nat} {f f' : HFunc}
    (G : Glob ps sc f f') (hdr : ∀ x ∈ dr, x ∉ f'.ids) (hp : f'.params = f.params)
    (hb : blocksOk ps f.blocks f'.blocks = .ok (sc, dr)) (C : CallRel (HLang c I)) :
    FuncSimAt (HLang c I) (Rel.injPadSub c I) C f' f := by
  have hF : List.Forall₂ (BlkSpec ps sc dr) f'.blocks f.blocks := blocksOk_spec hb
  intro C' hC ρ args' args st' st o' hargs hst ⟨e₀', env', he₀', hp', hr'⟩
  let R : Rel (HLang c I) :=
    Rel.injPadWith c I (fun ρ e' e => EnvM f.ids (renId ps) ρ e' e ∧ EnvIn f'.ids e')
  let Q : (HLang c I).BState → (HLang c I).BState → Prop :=
    fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ => p' = p ∧ b' = b ∧
      ∃ ρ', Inj.le ρ ρ' ∧ EnvM f.ids (renId ps) ρ' e' e ∧ EnvIn f'.ids e' ∧ StRelP ρ' st' st
  have sim : Sim (HLang c I) C' C f' f Q (R.fres ρ) := by
    rintro ⟨e', p, id, st₁'⟩ ⟨e, p₀, id₀, st₁⟩ n' ⟨hp₀, hid, ρ₁, hle, he, he'in, hst₁⟩ h₁
    subst p₀
    subst id₀
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, hid', hph, htm, scb, drb, hbody, hsub, hsubd⟩ := find_aligned hF hob
    have hbbmem := List.mem_of_find?_eq_some hbb
    have hobmem := List.mem_of_find?_eq_some hob
    have hkb := HFunc.blockIn hbbmem
    have hkb' := HFunc.blockIn hobmem
    have he₁'' : H.enter c.structs e' p ob = some e₁' := (enter_eq c I e' p ob).trans he₁'
    obtain ⟨e₁, hen, hrel₁⟩ := S11a.enter_sim hkb.phiOps hph (fun φ hφ =>
      G.plain' (hkb.phiDst φ hφ) (hkb'.phiDst (mapPhi (renOp (renId ps)) φ)
        (by rw [hph]; exact List.mem_map_of_mem hφ))) he he₁''
    have he₁'in : EnvIn f'.ids e₁' := he'in.enter hkb'.phiDst he₁''
    have he₁ : (HLang c I).enter e p bb = some e₁ := (enter_eq c I e p bb).symm.trans hen
    have hbin : BodyIn f.ids bb.body := fun s hs => ⟨hkb.ops s hs, hkb.dsts s hs⟩
    have hbdef : BodyDefs f'.ids ob.body := hkb'.dsts
    rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
    · obtain ⟨b, hbo, hbr⟩ := body_sim G hdr hC bb.body ob.body scb drb hbody hsub hsubd hbin hbdef
        ρ₁ e₁' e₁ st₁' st₁ (.halt x') hrel₁ he₁'in hst₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases b with
      | cont _ _ => exact hbr.elim
      | halt x => exact .inr ⟨_, .done (.bodyHalt hbb he₁ hbo), hbr⟩
    · obtain ⟨b, hbo, hbr⟩ := body_sim G hdr hC bb.body ob.body scb drb hbody hsub hsubd hbin hbdef
        ρ₁ e₁' e₁ st₁' st₁ (.cont e₂' st₂') hrel₁ he₁'in hst₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases b with
      | halt x => exact hbr.elim
      | cont e₂ st₂ =>
        obtain ⟨ρ₂, hle₂, ⟨he₂, he₂'in⟩, hst₂⟩ := hbr
        have ht'' : hTRes st₂' (H.stepTerm I e₂' st₂' (bb.term.mapOps (renOp (renId ps)))) =
            some r' := by
          rw [← htm]; exact ht'
        obtain ⟨r, hr, hrr⟩ := term_sim hst₂ he₂ hkb.term ht''
        cases r' with
        | goto d' st₃' =>
          cases r with
          | goto d st₃ =>
            obtain ⟨hdd, ρ₃, hle₃, hst₃⟩ := hrr
            subst hdd
            exact .inr ⟨(e₂, some id, d', st₃), ⟨rfl, rfl, ρ₃,
              Inj.le_trans hle (Inj.le_trans hle₂ hle₃), he₂.mono hle₃, he₂'in, hst₃⟩,
              fun o ho => .next (.goto hbb he₁ hbo hr) ho⟩
          | ret _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | ret vs' st₃' =>
          cases r with
          | ret vs st₃ =>
            obtain ⟨ρ₃, hle₃, hvs, hst₃⟩ := hrr
            exact .inr ⟨_, .done (.ret hbb he₁ hbo hr), ρ₃,
              Inj.le_trans hle (Inj.le_trans hle₂ hle₃), hvs, hst₃⟩
          | goto _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | halt x' =>
          cases r with
          | halt x => exact .inr ⟨_, .done (.halt hbb he₁ hbo hr), hrr⟩
          | goto _ _ => exact hrr.elim
          | ret _ _ => exact hrr.elim
  -- the entry
  have hplain : ∀ d ∈ f.params, Plain f.ids (renId ps) d.1 := fun d hd =>
    G.plain' (HFunc.param_mem hd) (HFunc.param_mem (hp ▸ hd))
  have hp'' : H.bindVals c.structs {} f.params args' = some env' := by rw [← hp]; exact hp'
  obtain ⟨env, hpe, henv⟩ := (EnvM.empty f.ids (renId ps) ρ).bindVals c.structs hargs hplain hp''
  have henv'in : EnvIn f'.ids env' := (EnvIn.empty f'.ids).bindVals (fun d hd => HFunc.param_mem hd) hp'
  obtain ⟨e₀, hh, hid⟩ := head_aligned hF he₀'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env, none, e₀.id, st)
    ⟨rfl, hid, ρ, Inj.le_refl ρ, henv, henv'in, hst⟩
  exact ⟨o, ⟨e₀, env, hh, hpe, ho⟩, hor⟩

/-- An accepted pair of functions is a refinement, at every call relation. -/
theorem checkFunc_sound {f f' : HFunc} (h : checkFunc f f' = true) (c : H.Ctx)
    (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.injPadSub c I) f' f := by
  obtain ⟨-, hp, sc, dr, hb, G, hdr⟩ := checkFunc_spec h
  exact fun C => promote_funcSimAt G hdr hp hb C

end sim

/-! ## Sections and objects

A pass records the functions it changed, each as it stood before it (`Pre.Changed`), and the section
before the pass is `S'.update pre`: the section `S'` after it with those functions put back.
`secCheckUpdate S' pre` looks at the listed functions only, each against the function of its name in
`S'`; an unlisted function is `S'`'s own.  A step that lists nothing is `true` without reading `S'`. -/

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.injPadSub (S'.update pre).ctx I)
    (fun _ _ => Inj.empty) (fun _ w => StRelP.init w)
    (fun I _ _ hh => Rel.injPadSub_halt (S'.update pre).ctx I hh) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundInjPadSub (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundInjPadSub (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

end Fe.Sonatina.Stage3.Place.S11b
