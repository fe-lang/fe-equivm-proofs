import Fe.Sonatina.Cfg.InjHeap
import Fe.Sonatina.Stage3.Steps.S11a

/-!
# S11b: `promote_mallocs` (`s3/promote`)

Sonatina's `promote_local_mallocs` (`crates/codegen/src/isa/evm/local_malloc.rs`) replaces each
`vR.T = evm_malloc C.i256` (`C` a constant, `0 < C ≤ 256`) by the window

    vA.*[i256; k] = alloca [i256; k];
    vB.T = bitcast vA T;

(`k = ⌈C / 32⌉`) and renames every use of `vR` to `vB`.  `S11b.checkFunc f f'` checks that `f'` is `f`
so rewritten, at each site it chooses and only where `C` is a multiple of 32 (so that `k * 32 = C`);
`secCheckUpdate` and `checkUpdate` do it for the functions a step lists, and `checkFunc_sound`,
`secCheckUpdate_sound` and `checkUpdate_sound` say that a pair they accept is a refinement
(`FuncSim` at `Rel.injLeSub`, `H.SecRefines`, `H.ObjRefines`).

**Why it is a refinement.**  The output allocates a block of `32 k = C` bytes at an address word
`addr` with `AddrOk addr C`, and does not count it in the heap budget; the input allocates a block of
`C` bytes, with the same constraint, and counts `align32 C = C`.  The simulation gives the input the
output's address word and bytes, so the two blocks are equal (`StRelH.alloc_both`), and the pointers
`vB` (a `bitcast` of a pointer to a pointer type keeps its origin) and `vR` are related.  The input's
counter is the larger (`Rel.injLeSub`): where it is past the budget the input's `evm_malloc` ends the
run `exhausted`, which excuses the output's continuing.  No other instruction reads the counter or the
block's kind.  A block that is not a multiple of 32 bytes would have a larger output block, which
`Rel.injLeSub` does not relate: such a site is refused.

**What `checkFunc` checks.**  As `S11a.checkFunc`, with the site in place of the window.  `pairsOf`
reads off `f'` which sites it has and the `vB` of each, as a renaming `ps` (`vR` to `vB`): a guess,
never trusted.  `blocksOk` and `bodyOk` then check, with `ps`:
- the same name, parameters and return types, the same blocks in the same order with the same ids;
  each block's phis and terminator are the input's with each operand renamed (`vR ↦ vB`);
- each block's statements are the input's, each with its operands renamed (the same definitions),
  except that `vR.T = evm_malloc C.i256` with `C` a multiple of 32 and `T` a pointer type may be,
  at its place, exactly `winStmts (C / 32) vA vB T`, with `ps.lookup vR = some vB`;
- the `vB`s and the `vA`s are pairwise distinct (`Glob.news`) and none occurs anywhere in `f`
  (`Glob.newsK`); no replaced result `vR` is named anywhere in `f'` (`Glob.rsK'`).
-/

namespace Fe.Sonatina.Stage3.Place.S11b

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.S11a (renId renId_none renId_some Glob BodyIn BodyDefs dstOf idSet
  idSet_find execBody_nil execBody_full exec_alloca exec_stmt_ok bindVals_single
  sizeOf_arr ren_mem func?_aligned)

/-! ## The statements -/

/-- The statements for a site of `32 k` bytes: the scratch block `vA` and the pointer `vB` of type
    `T` that stands for the malloc's result. -/
def winStmts (k vA vB : Nat) (T : Ty) : List HStmt :=
  [⟨[(vA, .ptr (.array (.int 256) k))], .base (.alloca (.array (.int 256) k))⟩,
   ⟨[(vB, T)], .base (.cast .bitcast (.var vA) T)⟩]

/-- A pointer type. -/
def isPtrTy : Ty → Bool
  | .ptr _ => true
  | _ => false

/-- The ids of the site at the head of `body`, read off it: if the first two statements are the
    site's window for a request of `C` bytes (a multiple of 32) whose result has the pointer type
    `T`, the ids and the statements that follow. -/
def winOk (T : Ty) (C : Nat) (body : List HStmt) : Option (Nat × Nat × List HStmt) :=
  let vA := dstOf (body.getD 0 default)
  let vB := dstOf (body.getD 1 default)
  if C % 32 = 0 ∧ isPtrTy T = true ∧ body.take 2 = winStmts (C / 32) vA vB T then
    some (vA, vB, body.drop 2)
  else none

theorem winOk_spec {T : Ty} {C : Nat} {body : List HStmt} {vA vB : Nat} {rest : List HStmt}
    (h : winOk T C body = some (vA, vB, rest)) :
    C % 32 = 0 ∧ isPtrTy T = true ∧ body = winStmts (C / 32) vA vB T ++ rest := by
  simp only [winOk] at h
  split at h
  · rename_i hc
    cases h
    refine ⟨hc.1, hc.2.1, ?_⟩
    rw [← hc.2.2]
    exact (List.take_append_drop _ _).symm
  · cases h

/-! ## The check -/

/-- The `(vR, vB)` pairs of the sites the output has where the input mallocs: where the input has
    an `evm_malloc` and the output an `alloca`, the pair of the malloc's result and the id the next
    statement defines (`bodyOk` checks the site against it).  Read off the statements, not
    trusted. -/
def pairsBody : List HStmt → List HStmt → List (Nat × Nat)
  | [], _ => []
  | _ :: _, [] => []
  | s :: rest, s' :: rest' =>
    match s.dsts, s.inst, s'.inst, rest' with
    | [(vR, _)], .base (.malloc _), .base (.alloca _), s'' :: rest'' =>
      (vR, dstOf s'') :: pairsBody rest rest''
    | _, _, _, _ => pairsBody rest rest'

def pairsOf (f f' : HFunc) : List (Nat × Nat) :=
  (f.blocks.zip f'.blocks).flatMap fun p => pairsBody p.1.body p.2.body

/-- A block's statements against the output's: each is the input's with its operands renamed, or
    `vR.T = evm_malloc C.i256` is the site's window for `C` (a multiple of 32) and `T` (a pointer
    type), whose `vB` the renaming pairs with `vR`.  The ids the windows define besides the
    `vB`s. -/
def bodyOk (ps : List (Nat × Nat)) : List HStmt → List HStmt → Except String (List Nat)
  | [], [] => .ok []
  | [], _ :: _ => .error "statements differ"
  | _ :: _, [] => .error "statements differ"
  | s :: rest, s' :: rest' =>
    if s' = s.mapOps (renOp (renId ps)) then bodyOk ps rest rest'
    else match s.dsts, s.inst with
      | [(vR, T)], .base (.malloc (.imm _ C)) =>
        match winOk T C (s' :: rest') with
        | some (vA, vB, rest'') =>
          if ps.lookup vR = some vB then
            Except.map (fun sc => vA :: sc) (bodyOk ps rest rest'')
          else .error "pointer is not the malloc's result renamed"
        | none =>
          if C % 32 = 0 then .error "site differs"
          else .error s!"evm_malloc {C}: the size is not a multiple of 32"
      | _, _ => .error "statements differ"

/-- The blocks, one by one: the same id, their phis and terminators renamed, their statements
    (`bodyOk`).  The ids the windows define besides the `vB`s. -/
def blocksOk (ps : List (Nat × Nat)) : List HBlock → List HBlock → Except String (List Nat)
  | [], [] => .ok []
  | b :: bs, b' :: bs' =>
    if b'.id ≠ b.id then .error "block ids differ"
    else if b'.phis ≠ b.phis.map (mapPhi (renOp (renId ps))) then .error "phis differ"
    else if b'.term ≠ b.term.mapOps (renOp (renId ps)) then .error "terminator differs"
    else
      match bodyOk ps b.body b'.body with
      | .error e => .error e
      | .ok sc =>
        match blocksOk ps bs bs' with
        | .error e => .error e
        | .ok sc' => .ok (sc ++ sc')
  | _, _ => .error "blocks differ"

/-- Why `checkFunc` rejects the pair, if it does. -/
def whyFunc (f f' : HFunc) : Option String :=
  let ps := pairsOf f f'
  if f'.name ≠ f.name then some "function name"
  else if f'.params ≠ f.params then some "parameters differ"
  else if f'.rets ≠ f.rets then some "return types differ"
  else match blocksOk ps f.blocks f'.blocks with
    | .error e => some e
    | .ok sc =>
      let K := idSet f
      let K' := idSet f'
      if ¬ (ps.map (·.2) ++ sc).Nodup then some "a new id is defined twice"
      else if !(ps.map (·.2) ++ sc).all (fun x => (K.find? x).isNone) then
        some "a new id is in the input"
      else if !ps.all (fun p => (K'.find? p.1).isNone) then
        some "a replaced result is named in the output"
      else none

/-- `f'` is `f` with some mallocs promoted to scratch blocks and their results renamed. -/
def checkFunc (f f' : HFunc) : Bool := (whyFunc f f').isNone

/-! ### What an accepted pair gives -/

theorem checkFunc_spec {f f' : HFunc} (h : checkFunc f f' = true) :
    f'.name = f.name ∧ f'.params = f.params ∧
      ∃ sc, blocksOk (pairsOf f f') f.blocks f'.blocks = .ok sc ∧ Glob (pairsOf f f') sc f f' := by
  unfold checkFunc whyFunc at h
  simp only [Option.isNone_iff_eq_none] at h
  by_cases h1 : f'.name = f.name
  swap; · simp [h1] at h
  by_cases h2 : f'.params = f.params
  swap; · simp [h1, h2] at h
  by_cases h3 : f'.rets = f.rets
  swap; · simp [h1, h2, h3] at h
  simp only [h1, h2, h3, ne_eq, not_true_eq_false, ↓reduceIte] at h
  rcases hb : blocksOk (pairsOf f f') f.blocks f'.blocks with e | sc
  · rw [hb] at h; simp at h
  rw [hb] at h
  refine ⟨h1, h2, sc, rfl, ?_⟩
  simp only [] at h
  by_cases h5 : ((pairsOf f f').map (·.2) ++ sc).Nodup
  swap; · simp [h5] at h
  by_cases h6 : ((pairsOf f f').map (·.2) ++ sc).all (fun x => ((idSet f).find? x).isNone) = true
  swap; · simp [h5, h6] at h
  by_cases h7 : (pairsOf f f').all (fun p => ((idSet f').find? p.1).isNone) = true
  swap; · simp [h5, h6, h7] at h
  refine ⟨h5, fun x hx hxf => ?_, fun p hp hpf => ?_⟩
  · have := List.all_eq_true.mp h6 x hx
    simp [idSet_find, hxf] at this
  · have := List.all_eq_true.mp h7 p hp
    simp [idSet_find, hpf] at this

/-! ### The statements and blocks the check accepts -/

theorem bodyOk_nil {ps : List (Nat × Nat)} {body' : List HStmt} {sc : List Nat}
    (h : bodyOk ps [] body' = .ok sc) : body' = [] ∧ sc = [] := by
  cases body' with
  | nil => simp [bodyOk] at h; exact ⟨rfl, h⟩
  | cons _ _ => simp [bodyOk] at h

theorem bodyOk_cons {ps : List (Nat × Nat)} {s : HStmt} {rest body' : List HStmt} {scb : List Nat}
    (h : bodyOk ps (s :: rest) body' = .ok scb) :
    ∃ s' rest', body' = s' :: rest' ∧
      ((s' = s.mapOps (renOp (renId ps)) ∧ bodyOk ps rest rest' = .ok scb) ∨
        ∃ vR T bits C vA vB rest'' scb', s.dsts = [(vR, T)] ∧
          s.inst = .base (.malloc (.imm bits C)) ∧
          winOk T C (s' :: rest') = some (vA, vB, rest'') ∧
          ps.lookup vR = some vB ∧ bodyOk ps rest rest'' = .ok scb' ∧ scb = vA :: scb') := by
  cases body' with
  | nil => simp [bodyOk] at h
  | cons s' rest' =>
    refine ⟨s', rest', rfl, ?_⟩
    unfold bodyOk at h
    split at h
    · rename_i hs'
      exact .inl ⟨hs', h⟩
    · right
      split at h
      · rename_i vR T bits C hd hi
        split at h
        · rename_i vA vB rest'' hw
          split at h
          · rename_i hl
            rcases hb : bodyOk ps rest rest'' with e | scb'
            · rw [hb] at h; simp [Except.map] at h
            · rw [hb] at h
              simp only [Except.map, Except.ok.injEq] at h
              exact ⟨vR, T, bits, C, vA, vB, rest'', scb', hd, hi, hw, hl, hb, h.symm⟩
          · cases h
        · split at h <;> cases h
      · cases h

/-- An aligned block: the same id, phis and terminator renamed, statements accepted by `bodyOk`
    with ids among `sc`. -/
def BlkSpec (ps : List (Nat × Nat)) (sc : List Nat) (b' b : HBlock) : Prop :=
  b'.id = b.id ∧ b'.phis = b.phis.map (mapPhi (renOp (renId ps))) ∧
    b'.term = b.term.mapOps (renOp (renId ps)) ∧
    ∃ scb, bodyOk ps b.body b'.body = .ok scb ∧ scb.Sublist sc

theorem blocksOk_spec {ps : List (Nat × Nat)} :
    ∀ {bs bs' : List HBlock} {sc : List Nat}, blocksOk ps bs bs' = .ok sc →
      List.Forall₂ (BlkSpec ps sc) bs' bs
  | [], [], sc, h => .nil
  | [], _ :: _, sc, h => by simp [blocksOk] at h
  | _ :: _, [], sc, h => by simp [blocksOk] at h
  | b :: bs, b' :: bs', sc, h => by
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
          rcases hb : bodyOk ps b.body b'.body with e | scb
          · rw [hb] at h; simp at h
          · rw [hb] at h
            rcases hr : blocksOk ps bs bs' with e | scr
            · rw [hr] at h; simp at h
            · rw [hr] at h
              simp only [Except.ok.injEq] at h
              subst h
              refine .cons ⟨by simpa using h1, by simpa using h2, by simpa using h3, scb, hb,
                List.sublist_append_left _ _⟩ ?_
              refine List.Forall₂.imp (fun {b' b} hsp => ?_) (blocksOk_spec hr)
              obtain ⟨a1, a2, a3, scb', hb', hsub⟩ := hsp
              exact ⟨a1, a2, a3, scb', hb', hsub.trans (List.sublist_append_right _ _)⟩

theorem find_aligned {ps : List (Nat × Nat)} {sc : List Nat} {id : Nat} :
    ∀ {bs' bs : List HBlock}, List.Forall₂ (BlkSpec ps sc) bs' bs → ∀ {ob : HBlock},
      bs'.find? (·.id == id) = some ob →
      ∃ bb, bs.find? (·.id == id) = some bb ∧ BlkSpec ps sc ob bb
  | _, _, .nil, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, _, hb => by
    simp only [List.find?_cons] at hb ⊢
    rw [hr.1] at hb
    cases hid : (a.id == id) with
    | true => rw [hid] at hb; cases hb; exact ⟨a, rfl, hr⟩
    | false => rw [hid] at hb; exact find_aligned hl hb

theorem head_aligned {ps : List (Nat × Nat)} {sc : List Nat} :
    ∀ {bs' bs : List HBlock}, List.Forall₂ (BlkSpec ps sc) bs' bs → ∀ {b' : HBlock},
      bs'.head? = some b' → ∃ b, bs.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

/-! ## The simulation -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

theorem stmt_sim {keys : List Nat} {ren : Nat → Nat} {ρ : Inj} {e' e : HEnv} {st' st : H.State}
    {s : HStmt} {r' : SRes H.Val H.State H.Outcome} (hs : StRelH (· ≤ ·) ρ st' st)
    (he : EnvM keys ren ρ e' e) (hk : KeysOps keys s.inst.ops)
    (h : HStep c I e' st' (s.mapOps (renOp ren)) r') :
    ∃ r, HStep c I e st s r ∧ (Rel.injLeSub c I).sres ρ r' r :=
  hstep_rel_le hs he.pull (hstep_mapOps (fun o ho => (evalOp_pull (hk o ho)).symm) h)

theorem term_sim {keys : List Nat} {ren : Nat → Nat} {ρ : Inj} {e' e : HEnv} {st' st : H.State}
    {t : HTerm} {r' : TRes H.Val H.State H.Outcome} (hs : StRelH (· ≤ ·) ρ st' st)
    (he : EnvM keys ren ρ e' e) (hk : KeysOps keys t.ops)
    (h : hTRes st' (H.stepTerm I e' st' (t.mapOps (renOp ren))) = some r') :
    ∃ r, hTRes st (H.stepTerm I e st t) = some r ∧ (Rel.injLeSub c I).tres ρ r' r := by
  rw [stepTerm_mapOps I st' (renOp ren) t (fun o ho => (evalOp_pull (hk o ho)).symm)] at h
  exact hterm_rel_le hs he.pull h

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

theorem body_sim {ps : List (Nat × Nat)} {sc : List Nat} {f f' : HFunc}
    (G : Glob ps sc f f') {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injLeSub c I) C' C) :
    ∀ (body body' : List HStmt) (scb : List Nat), bodyOk ps body body' = .ok scb →
      scb.Sublist sc → BodyIn f.ids body → BodyDefs f'.ids body' →
      ∀ (ρ : Inj) (e' e : HEnv) (st' st : H.State) (o' : BOut H.Val H.State H.Outcome),
        EnvM f.ids (renId ps) ρ e' e → StRelH (· ≤ ·) ρ st' st →
        ExecBodyO (HLang c I) C' e' body' st' o' →
        ∃ b, ExecBodyO (HLang c I) C e body st b ∧
          (Rel.injLeWith c I (EnvM f.ids (renId ps))).bref ρ o' b := by
  intro body
  induction body with
  | nil =>
    intro body' scb hok hsub hin hdef ρ e' e st' st o' he hs h
    obtain ⟨rfl, rfl⟩ := bodyOk_nil hok
    have := execBody_nil h
    subst this
    exact ⟨_, .nil, .inr ⟨ρ, Inj.le_refl ρ, he, hs⟩⟩
  | cons s rest ih =>
    intro body' scb hok hsub hin hdef ρ e' e st' st o' he hs h
    obtain ⟨s', rest', rfl, hcase⟩ := bodyOk_cons hok
    have hins := hin s (List.mem_cons_self ..)
    have hin' : BodyIn f.ids rest := fun t ht => hin t (List.mem_cons_of_mem _ ht)
    rcases hcase with ⟨rfl, hrest⟩ |
      ⟨vR, T, bits, C₀, vA, vB, rest'', scb', hd, hi, hw, hl, hrest, rfl⟩
    · -- an unchanged statement, its operands renamed
      have hdef' : BodyDefs f'.ids rest' := fun t ht => hdef t (List.mem_cons_of_mem _ ht)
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
          obtain ⟨b, hb₀, hbr⟩ := ih rest' scb hrest hsub hin' hdef' ρ' e₁' e₁ st₁' st₁ o'
            hrel₁ hst₁ hr
          exact ⟨b, .step hr₀ he₁ hb₀, Rel.bref_weaken hle hbr⟩
      · obtain ⟨r, hr₀, hrel⟩ := stmt_sim hs he hins.1 hstep
        cases r with
        | ok vs st₁ => exact hrel.elim
        | halt x =>
          have hx : x' = x := hrel
          subst hx
          exact ⟨_, .halt hr₀, .inr rfl⟩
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
            obtain ⟨b, hb₀, hbr⟩ := ih rest' scb hrest hsub hin' hdef' ρ' e₁' e₁ st₁' st₁ o'
              hrel₁ hst₁ hr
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
          | halt x =>
            have hx : x' = x := hor
            subst hx
            exact ⟨_, .callHalt hcs hvs ho, .inr rfl⟩
    · -- a malloc promoted to a scratch block
      have hs₀ : s = ⟨[(vR, T)], .base (.malloc (.imm bits C₀))⟩ := by
        cases s
        simp_all
      subst hs₀
      obtain ⟨hal, hT, hbody⟩ := winOk_spec hw
      obtain ⟨q, rfl⟩ : ∃ q, T = .ptr q := by
        cases T <;> simp [isPtrTy] at hT
        exact ⟨_, rfl⟩
      have hk : C₀ / 32 * 32 = C₀ := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hal)
      have hsub₁ : vA ∈ sc := hsub.subset (List.mem_cons_self ..)
      have hsub₂ : scb'.Sublist sc := (List.sublist_cons_self vA scb').trans hsub
      have hdef' : BodyDefs f'.ids rest'' := fun t ht =>
        hdef t (by rw [hbody]; exact List.mem_append_right _ ht)
      rw [hbody] at h
      simp only [winStmts, List.cons_append, List.nil_append] at h
      obtain ⟨n, addr, fresh, hn, ha, hf, h₁⟩ := exec_alloca h
      rw [sizeOf_arr] at hn
      obtain rfl := Option.some.inj hn
      rw [hk] at ha hf h₁
      have h₂ := exec_bitcast (b := st'.blocks.size) (by rw [insert_get]; simp) h₁
      have hw : st.word (.int bits C₀) = C₀ := rfl
      by_cases hbud : st.heapReq + H.align32 C₀ < H.heapBudget
      · have hstep : HStep c I e st ⟨[(vR, .ptr q)], .base (.malloc (.imm bits C₀))⟩
            (.ok [.ptr st.blocks.size 0]
              { st.alloc .malloc C₀ addr fresh with heapReq := st.heapReq + H.align32 C₀ }) :=
          HStep.malloc (v := .int bits C₀) rfl rfl rfl (by rw [hw]; exact hbud) (by rw [hw]; exact ha)
            (by rw [hw]; exact hf)
        have hbind : H.bindVals c.structs e [(vR, .ptr q)] [.ptr st.blocks.size 0] =
            some (e.insert vR (.ptr st.blocks.size 0)) :=
          bindVals_single _ _ _ _ _ (by simp [H.Val.fits])
        obtain ⟨hle, hst, hptr⟩ := hs.alloc_both .alloca .malloc C₀ addr fresh
        have hst₂ : StRelH (· ≤ ·) _ (st'.alloc .alloca C₀ addr fresh)
            { st.alloc .malloc C₀ addr fresh with heapReq := st.heapReq + H.align32 C₀ } :=
          ⟨hst.world, Nat.le_add_right_of_le hs.heapReq, hst.blocks⟩
        have hnew := EnvM.site (e'₁ := (e'.insert vA (.ptr st'.blocks.size 0)).insert vB
            (.ptr st'.blocks.size 0)) G rfl (he.mono hle) hl hsub₁ hptr
          (by rw [insert_get]; simp)
          (fun x h1 h2 => by rw [insert_get, insert_get, ite_eq_right (Ne.symm h1),
            ite_eq_right (Ne.symm h2)])
        obtain ⟨b, hb₀, hbr⟩ := ih rest'' scb' hrest hsub₂ hin' hdef' _ _ _ _ _ o' hnew hst₂ h₂
        exact ⟨b, .step hstep hbind hb₀, Rel.bref_weaken hle hbr⟩
      · exact ⟨.halt .exhausted, .halt (HStep.exhausted (v := .int bits C₀) rfl rfl rfl
          (by rw [hw]; exact Nat.not_lt.mp hbud)), .inl ⟨.exhausted, rfl, Or.inr rfl⟩⟩

/-! ### A function -/

/-- An accepted pair of functions is a refinement: every run of `f'`, from related arguments and
    states, is matched by a run of `f` from them, whose result relates (or which is `ub` or
    `exhausted`). -/
theorem promote_funcSimAt {ps : List (Nat × Nat)} {sc : List Nat} {f f' : HFunc}
    (G : Glob ps sc f f') (hp : f'.params = f.params)
    (hb : blocksOk ps f.blocks f'.blocks = .ok sc) (C : CallRel (HLang c I)) :
    FuncSimAt (HLang c I) (Rel.injLeSub c I) C f' f := by
  have hF : List.Forall₂ (BlkSpec ps sc) f'.blocks f.blocks := blocksOk_spec hb
  intro C' hC ρ args' args st' st o' hargs hst ⟨e₀', env', he₀', hp', hr'⟩
  let R : Rel (HLang c I) := Rel.injLeWith c I (EnvM f.ids (renId ps))
  let Q : (HLang c I).BState → (HLang c I).BState → Prop :=
    fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ => p' = p ∧ b' = b ∧
      ∃ ρ', Inj.le ρ ρ' ∧ EnvM f.ids (renId ps) ρ' e' e ∧ StRelH (· ≤ ·) ρ' st' st
  have sim : Sim (HLang c I) C' C f' f Q (R.fres ρ) := by
    rintro ⟨e', p, id, st₁'⟩ ⟨e, p₀, id₀, st₁⟩ n' ⟨hp₀, hid, ρ₁, hle, he, hst₁⟩ h₁
    subst p₀
    subst id₀
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, hid', hph, htm, scb, hbody, hsub⟩ := find_aligned hF hob
    have hbbmem := List.mem_of_find?_eq_some hbb
    have hobmem := List.mem_of_find?_eq_some hob
    have hkb := HFunc.blockIn hbbmem
    have hkb' := HFunc.blockIn hobmem
    have he₁'' : H.enter c.structs e' p ob = some e₁' := (enter_eq c I e' p ob).trans he₁'
    obtain ⟨e₁, hen, hrel₁⟩ := S11a.enter_sim hkb.phiOps hph (fun φ hφ =>
      G.plain' (hkb.phiDst φ hφ) (hkb'.phiDst (mapPhi (renOp (renId ps)) φ)
        (by rw [hph]; exact List.mem_map_of_mem hφ))) he he₁''
    have he₁ : (HLang c I).enter e p bb = some e₁ := (enter_eq c I e p bb).symm.trans hen
    have hbin : BodyIn f.ids bb.body := fun s hs => ⟨hkb.ops s hs, hkb.dsts s hs⟩
    have hbdef : BodyDefs f'.ids ob.body := hkb'.dsts
    rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
    · obtain ⟨b, hbo, hbr⟩ := body_sim G hC bb.body ob.body scb hbody hsub hbin hbdef ρ₁ e₁' e₁
        st₁' st₁ (.halt x') hrel₁ hst₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases b with
      | cont _ _ => exact hbr.elim
      | halt x => exact .inr ⟨_, .done (.bodyHalt hbb he₁ hbo), hbr⟩
    · obtain ⟨b, hbo, hbr⟩ := body_sim G hC bb.body ob.body scb hbody hsub hbin hbdef ρ₁ e₁' e₁
        st₁' st₁ (.cont e₂' st₂') hrel₁ hst₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases b with
      | halt x => exact hbr.elim
      | cont e₂ st₂ =>
        obtain ⟨ρ₂, hle₂, he₂, hst₂⟩ := hbr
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
              Inj.le_trans hle (Inj.le_trans hle₂ hle₃), he₂.mono hle₃, hst₃⟩,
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
  obtain ⟨e₀, hh, hid⟩ := head_aligned hF he₀'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env, none, e₀.id, st)
    ⟨rfl, hid, ρ, Inj.le_refl ρ, henv, hst⟩
  exact ⟨o, ⟨e₀, env, hh, hpe, ho⟩, hor⟩

/-- An accepted pair of functions is a refinement, at every call relation. -/
theorem checkFunc_sound {f f' : HFunc} (h : checkFunc f f' = true) (c : H.Ctx)
    (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.injLeSub c I) f' f := by
  obtain ⟨-, hp, sc, hb, G⟩ := checkFunc_spec h
  exact fun C => promote_funcSimAt G hp hb C

end sim

/-! ## Sections and objects

A pass records the functions it changed, each as it stood before it (`Pre.Changed`), and the section
before the pass is `S'.update pre`: the section `S'` after it with those functions put back.
`secCheckUpdate S' pre` looks at the listed functions only, each against the function of its name in
`S'`; an unlisted function is `S'`'s own.  A step that lists nothing is `true` without reading `S'`. -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its promotion. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.injLeSub (S'.update pre).ctx I)
    (fun _ _ => Inj.empty) (fun _ w => StRelH.init_le w)
    (fun I _ _ hh => Rel.injLeSub_halt (S'.update pre).ctx I hh) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundInjLeSub (S'.update pre).ctx I) f' _⟩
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
      exact FuncSim.refl (fundInjLeSub (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

end Fe.Sonatina.Stage3.Place.S11b
