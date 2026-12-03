import Fe.Sonatina.Stage3.Steps.S11aWin
import Fe.Sonatina.Stage3.Place.Globals

/-!
# S11a: `keccak_words` (`s3/s11a`)

Sonatina's `lower_keccak256_words` (`crates/codegen/src/transform/evm/keccak_words.rs`) replaces
each `vR.i256 = evm_keccak256_words w₀ … w(k-1)` (`k ≥ 1`) by the window of `S11aWin.lean`
(`alloca [i256; k]`, `ptr_to_int`, the stores, `evm_keccak256`) that defines a fresh digest `vD`,
and renames every use of `vR` to `vD`.  `S11a.checkFunc f f'` checks that `f'` is `f` so
rewritten, for each hash it chooses; `S11a.secCheck` and `S11a.check` do it for every function of
a section and of an object; `checkFunc_sound`, `secCheck_sound` and `check_sound` say that a pair
they accept is a refinement (`FuncSim` at `Rel.injSub`, `H.SecRefines`, `H.ObjRefines`), by the
block injection of `Cfg/InjH.lean`: the scratch block is outside it.

**What `checkFunc` checks.**  Two passes.  `pairsOf` reads off the output which windows it has
and which digest `vD` each has, as a renaming `ps` of results `vR` to digests: it is a guess, not
trusted.  `blocksOk` and `bodyOk` then check, with `ps`:
- the same name, parameters and return types, the same blocks in the same order with the same
  ids; each block's phis and terminator are the input's with each operand renamed (`vR ↦ vD`);
- each block's statements are the input's, each with its operands renamed (the same definitions),
  except that a hash `vR.i256 = evm_keccak256_words w…` with at least one word may be, at its
  place, the exact window (`winOk`) for the renamed words, defining `vP`, `vB`, `vA₁ …` and `vD`,
  with `vD` the digest `ps` pairs with `vR`;
- the digests and the windows' other ids (`sc`) are pairwise distinct (`Glob.news`) and none
  occurs anywhere in `f` (`Glob.newsK`);
- no replaced result `vR` is named anywhere in `f'` (`Glob.rsK'`): not used, which a missed
  renaming would be, and not defined, so that a second definition of it in `f` is rejected.
A hash with no word is not lowered (the window has no store to hold a first word); one `f'`
leaves as it is is accepted, and a pair that folds it to an immediate is rejected.

**Why the proof needs them.**  The simulation relates the output's environment, read through
the renaming, to the input's (`EnvM`): the new definition in the output (`vD`) stands for `vR`;
the scratch ids stand for nothing.  A definition the renaming does not touch binds the same id
on both sides, which needs the id to be neither a replaced result nor a new one (`Glob.plain`);
a second definition of `vR` outside its hash would break that.  The new ids not being in `f`
keeps the words of a window and the renamed operands of the other statements from naming
scratch ids.  The scratch ids of a window being distinct keeps its statements from overwriting
each other; the ids of different windows being distinct keeps a later window from overwriting an
earlier digest.

**No dominance fact is needed.**  An unbound operand is `stuck`, which has no derivation: no run
of the output.  A use of `vD` in a run of the output is of a bound `vD`, the digest of a window
that ran, and the related input run bound `vR` at the matching hash (`EnvM`), so the input does
not read an unbound `vR` where the output reads a bound `vD`.  Where both read an unbound id, both
are stuck.  The window never halts, so the output's halts are the input's (`Rel.injSub`'s `halt`
is equality).  A zero-word hash folded to an immediate would unstick an input that reads its
result before defining it; the check does not accept it.
-/

namespace Fe.Sonatina.Stage3.Place.S11a

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The renaming -/

/-- The renaming of results to digests: `ps` pairs each replaced result `vR` with its digest
    `vD`. -/
def renId (ps : List (Nat × Nat)) (x : Nat) : Nat := (ps.lookup x).getD x

theorem renId_none {ps : List (Nat × Nat)} {x : Nat} (h : ps.lookup x = none) : renId ps x = x := by
  simp [renId, h]

theorem renId_some {ps : List (Nat × Nat)} {x d : Nat} (h : ps.lookup x = some d) :
    renId ps x = d := by
  simp [renId, h]

theorem lookup_cons_eq {x a b : Nat} (ps : List (Nat × Nat)) (h : x = a) :
    ((a, b) :: ps).lookup x = some b := by
  subst h
  simp [List.lookup]

theorem lookup_cons_ne {x a b : Nat} (ps : List (Nat × Nat)) (h : x ≠ a) :
    ((a, b) :: ps).lookup x = ps.lookup x := by
  have : (x == a) = false := by simpa using h
  simp [List.lookup, this]

theorem lookup_mem {ps : List (Nat × Nat)} {x d : Nat} (h : ps.lookup x = some d) :
    (x, d) ∈ ps := by
  induction ps with
  | nil => simp [List.lookup] at h
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    by_cases hx : x = a
    · rw [lookup_cons_eq ps hx] at h
      obtain rfl := Option.some.inj h
      subst hx
      exact List.mem_cons_self ..
    · rw [lookup_cons_ne ps hx] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem lookup_eq_none {ps : List (Nat × Nat)} {x : Nat} (h : ∀ p ∈ ps, p.1 ≠ x) :
    ps.lookup x = none := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    have ha : x ≠ a := fun hx => h (a, b) (List.mem_cons_self ..) hx.symm
    rw [lookup_cons_ne ps ha]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem digest_mem {ps : List (Nat × Nat)} {r d : Nat} (h : ps.lookup r = some d) :
    d ∈ ps.map (·.2) :=
  List.mem_map.mpr ⟨(r, d), lookup_mem h, rfl⟩

/-- An id of the input is, renamed, an id of the input or a digest. -/
theorem ren_mem {ps : List (Nat × Nat)} {f : HFunc} {y : Nat} (hy : y ∈ f.ids) :
    renId ps y ∈ f.ids ∨ renId ps y ∈ ps.map (·.2) := by
  cases hl : ps.lookup y with
  | none => rw [renId_none hl]; exact .inl hy
  | some d => rw [renId_some hl]; exact .inr (digest_mem hl)

/-- What the check establishes about a function pair, its renaming `ps` and the new ids `sc` the
    windows define besides the digests. -/
structure Glob (ps : List (Nat × Nat)) (sc : List Nat) (f f' : HFunc) : Prop where
  /-- The new ids are distinct. -/
  news : (ps.map (·.2) ++ sc).Nodup
  /-- No new id is in the input. -/
  newsK : ∀ x ∈ ps.map (·.2) ++ sc, x ∉ f.ids
  /-- No replaced result is named in the output. -/
  rsK' : ∀ p ∈ ps, p.1 ∉ f'.ids

section glob

variable {ps : List (Nat × Nat)} {sc : List Nat} {f f' : HFunc} (G : Glob ps sc f f')
include G

theorem Glob.digest_notK {r d : Nat} (h : ps.lookup r = some d) : d ∉ f.ids :=
  G.newsK d (List.mem_append_left _ (digest_mem h))

theorem Glob.sc_notK {x : Nat} (h : x ∈ sc) : x ∉ f.ids :=
  G.newsK x (List.mem_append_right _ h)

theorem Glob.sc_notD {x : Nat} (h : x ∈ sc) : x ∉ ps.map (·.2) := fun hd =>
  (List.nodup_append.mp G.news).2.2 x hd x h rfl

/-- A definition of the input's that the renaming leaves alone: the output defines it too, and
    no other id is renamed to it. -/
theorem Glob.plain {d : Nat} (hd : d ∈ f.ids) (hnr : ps.lookup d = none) :
    Plain f.ids (renId ps) d := by
  refine ⟨hd, renId_none hnr, fun k hk hkd => ?_⟩
  cases hl : ps.lookup k with
  | none => rw [renId_none hl] at hkd; exact hkd
  | some d' =>
    rw [renId_some hl] at hkd
    exact absurd (hkd ▸ hd) (G.digest_notK hl)

/-- Ids the output defines that are the input's, and so are not replaced results. -/
theorem Glob.notRepl {d : Nat} (hd : d ∈ f'.ids) : ps.lookup d = none :=
  lookup_eq_none fun p hp hpd => G.rsK' p hp (hpd ▸ hd)

theorem Glob.plain' {d : Nat} (hd : d ∈ f.ids) (hd' : d ∈ f'.ids) : Plain f.ids (renId ps) d :=
  G.plain hd (G.notRepl hd')

/-- The id a digest is renamed from is the one it replaces. -/
theorem Glob.ren_digest {vR vD : Nat} (hl : ps.lookup vR = some vD) :
    ∀ k ∈ f.ids, renId ps k = vD → k = vR := by
  intro k hk hkd
  cases hk' : ps.lookup k with
  | none => rw [renId_none hk'] at hkd; exact absurd (hkd ▸ hk) (G.digest_notK hl)
  | some d' =>
    rw [renId_some hk'] at hkd
    subst hkd
    have hnd : (ps.map (·.2)).Nodup := (List.nodup_append.mp G.news).1
    have := List.inj_on_of_nodup_map hnd (lookup_mem hk') (lookup_mem hl) rfl
    exact (Prod.mk.inj this).1

end glob

/-! ## The check -/

/-- A statement `evm_keccak256`. -/
def isKeccak (s : HStmt) : Bool :=
  match s.inst with
  | .base (.evm .keccak256 _) => true
  | _ => false

/-- The `(vR, vD)` pairs of the windows the output has where the input hashes: where the input
    has a hash and the output an `alloca`, the pair of the hash's result and the digest of the
    first `evm_keccak256` that follows (`bodyOk` checks the window against it).  Read off the
    statements, not trusted. -/
def pairsBody : List HStmt → List HStmt → List (Nat × Nat)
  | [], _ => []
  | _ :: _, [] => []
  | s :: rest, s' :: rest' =>
    match s.dsts, s.inst, s'.inst with
    | [(vR, _)], .base (.keccakWords _), .base (.alloca _) =>
      match (s' :: rest').findIdx? isKeccak with
      | some j =>
        (vR, dstOf ((s' :: rest').getD j default)) :: pairsBody rest ((s' :: rest').drop (j + 1))
      | none => pairsBody rest rest'
    | _, _, _ => pairsBody rest rest'

def pairsOf (f f' : HFunc) : List (Nat × Nat) :=
  (f.blocks.zip f'.blocks).flatMap fun p => pairsBody p.1.body p.2.body

/-- A block's statements against the output's: each is the input's with its operands renamed, or a
    hash `vR.i256 = evm_keccak256_words ws` (`ws` not empty) is the window for the renamed words
    whose digest `vD` the renaming pairs with `vR`.  The ids the windows define besides the
    digests. -/
def bodyOk (ps : List (Nat × Nat)) : List HStmt → List HStmt → Except String (List Nat)
  | [], [] => .ok []
  | [], _ :: _ => .error "statements differ"
  | _ :: _, [] => .error "statements differ"
  | s :: rest, s' :: rest' =>
    if s' = s.mapOps (renOp (renId ps)) then bodyOk ps rest rest'
    else match s.dsts, s.inst with
      | [(vR, .int 256)], .base (.keccakWords ws) =>
        match winOk (ws.map (renOp (renId ps))) (s' :: rest') with
        | some (vP, vB, vAs, vD, rest'') =>
          if ps.lookup vR = some vD then
            Except.map (fun sc => (vP :: vB :: vAs) ++ sc) (bodyOk ps rest rest'')
          else .error "digest is not the hash's result renamed"
        | none => .error "window differs"
      | _, _ => .error "statements differ"

/-- The blocks, one by one: the same id, their phis and terminators renamed, their statements
    (`bodyOk`).  The ids the windows define besides the digests. -/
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

/-- The ids a function names, as a set. -/
def idSet (f : HFunc) : Steps.NatMap Unit := Steps.NatMap.ofList (f.ids.map fun x => (x, ()))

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

/-- `f'` is `f` with some hashes lowered to windows and their results renamed to the digests. -/
def checkFunc (f f' : HFunc) : Bool := (whyFunc f f').isNone

/-! ### What an accepted pair gives -/

theorem idSet_find (f : HFunc) (x : Nat) : (idSet f).find? x = if x ∈ f.ids then some () else none := by
  unfold idSet
  rw [Steps.NatMap.find?_ofList]
  induction f.ids with
  | nil => rfl
  | cons y l ih =>
    by_cases hx : x = y
    · subst hx; simp
    · have : (x == y) = false := by simpa using hx
      simp [List.lookup, this, hx, ih]

theorem checkFunc_spec {f f' : HFunc} (h : checkFunc f f' = true) :
    f'.name = f.name ∧ f'.params = f.params ∧ ∃ sc, blocksOk (pairsOf f f') f.blocks f'.blocks = .ok sc ∧
      Glob (pairsOf f f') sc f f' := by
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
        ∃ vR ws vP vB vAs vD rest'' scb', s.dsts = [(vR, .int 256)] ∧
          s.inst = .base (.keccakWords ws) ∧
          winOk (ws.map (renOp (renId ps))) (s' :: rest') = some (vP, vB, vAs, vD, rest'') ∧
          ps.lookup vR = some vD ∧ bodyOk ps rest rest'' = .ok scb' ∧
          scb = (vP :: vB :: vAs) ++ scb') := by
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
      · rename_i vR ws hd hi
        split at h
        · rename_i vP vB vAs vD rest'' hw
          split at h
          · rename_i hl
            rcases hb : bodyOk ps rest rest'' with e | scb'
            · rw [hb] at h; simp [Except.map] at h
            · rw [hb] at h
              simp only [Except.map, Except.ok.injEq] at h
              exact ⟨vR, ws, vP, vB, vAs, vD, rest'', scb', hd, hi, hw, hl, hb, h.symm⟩
          · cases h
        · cases h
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

theorem phiVal_rel {ρ : Inj} {e' e : HEnv} (he : Cfg.EnvRel ρ e' e) (prev : Option Nat) (φ : Phi)
    {v' : H.Val} (h : phiVal e' prev φ = some v') :
    ∃ v, phiVal e prev φ = some v ∧ ValRel ρ v' v := by
  cases prev with
  | none => simp [phiVal] at h
  | some p =>
    simp only [phiVal] at h ⊢
    rcases hf : φ.incoming.find? (·.2 == p) with _ | q
    · simp [hf] at h
    · simp [hf] at h ⊢
      obtain ⟨v, hv, hr⟩ := evalOp_rel he h
      exact ⟨v, hv, hr⟩

theorem phiVals_rel {ρ : Inj} {e' e : HEnv} (he : Cfg.EnvRel ρ e' e) (prev : Option Nat) :
    ∀ (phis : List Phi) {vs' : List H.Val}, phiVals e' prev phis = some vs' →
      ∃ vs, phiVals e prev phis = some vs ∧ List.Forall₂ (ValRel ρ) vs' vs
  | [], vs', h => by
    simp only [phiVals, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, .nil⟩
  | φ :: phis, vs', h => by
    simp only [phiVals, List.mapM_cons] at h
    rcases hv : phiVal e' prev φ with _ | v'
    · rw [hv] at h; simp at h
    rcases hl : phis.mapM (phiVal e' prev) with _ | ws'
    · rw [hv, hl] at h; simp at h
    rw [hv, hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    obtain ⟨v, hv2, hr⟩ := phiVal_rel he prev φ hv
    obtain ⟨ws, hws, hrs⟩ := phiVals_rel he prev phis (by simpa only [phiVals] using hl)
    refine ⟨v :: ws, ?_, .cons hr hrs⟩
    simp only [phiVals] at hws ⊢
    simp [List.mapM_cons, hv2, hws]

/-- Entering an aligned block from the same predecessor: the output's phis, which are the input's
    renamed, take related values, and what they define is bound alike. -/
theorem enter_sim {structs : List (String × List Ty)} {keys : List Nat} {ren : Nat → Nat}
    {ρ : Inj} {e' e : HEnv} {prev : Option Nat}
    {b b' : HBlock} (hk : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∈ keys)
    (hph : b'.phis = b.phis.map (mapPhi (renOp ren)))
    (hpl : ∀ φ ∈ b.phis, Plain keys ren φ.dst) (he : EnvM keys ren ρ e' e) {e₁' : HEnv}
    (h : H.enter structs e' prev b' = some e₁') :
    ∃ e₁, H.enter structs e prev b = some e₁ ∧ EnvM keys ren ρ e₁' e₁ := by
  rw [enter_phiVals] at h ⊢
  rcases hv : phiVals e' prev b'.phis with _ | vs'
  · rw [hv] at h; simp at h
  rw [hv] at h
  simp only [Option.bind_some] at h
  rw [hph, phiVals_mapOps prev b.phis (fun φ hφ q hq => (evalOp_pull (hk φ hφ q hq)).symm)] at hv
  obtain ⟨vs, hvs, hrel⟩ := phiVals_rel he.pull prev b.phis hv
  rw [hvs]
  simp only [Option.bind_some]
  rw [hph] at h
  have hds : (b.phis.map (mapPhi (renOp ren))).map (fun phi => (phi.dst, phi.ty)) =
      b.phis.map fun phi => (phi.dst, phi.ty) := by
    simp [List.map_map, Function.comp_def, mapPhi]
  rw [hds] at h
  exact he.bindVals structs hrel (fun d hd => by
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact hpl φ hφ) h

theorem stmt_sim {keys : List Nat} {ren : Nat → Nat} {ρ : Inj} {e' e : HEnv} {st' st : H.State}
    {s : HStmt} {r' : SRes H.Val H.State H.Outcome} (hs : StRel ρ st' st)
    (he : EnvM keys ren ρ e' e) (hk : KeysOps keys s.inst.ops)
    (h : HStep c I e' st' (s.mapOps (renOp ren)) r') :
    ∃ r, HStep c I e st s r ∧ (Rel.injSub c I).sres ρ r' r :=
  hstep_rel hs he.pull (hstep_mapOps (fun o ho => (evalOp_pull (hk o ho)).symm) h)

theorem term_sim {keys : List Nat} {ren : Nat → Nat} {ρ : Inj} {e' e : HEnv} {st' st : H.State}
    {t : HTerm} {r' : TRes H.Val H.State H.Outcome} (hs : StRel ρ st' st)
    (he : EnvM keys ren ρ e' e) (hk : KeysOps keys t.ops)
    (h : hTRes st' (H.stepTerm I e' st' (t.mapOps (renOp ren))) = some r') :
    ∃ r, hTRes st (H.stepTerm I e st t) = some r ∧ (Rel.injSub c I).tres ρ r' r := by
  rw [stepTerm_mapOps I st' (renOp ren) t (fun o ho => (evalOp_pull (hk o ho)).symm)] at h
  exact hterm_rel hs he.pull h


/-! ### Inverting a run of statements -/

theorem execBody_nil_aux {e : (HLang c I).Env} {l : List HStmt} {st : (HLang c I).St}
    {o : (HLang c I).BO} {C : CallRel (HLang c I)} (h : ExecBodyO (HLang c I) C e l st o) :
    l = [] → o = .cont e st := by
  intro hl
  cases h with
  | nil => rfl
  | step => cases hl
  | halt => cases hl
  | call => cases hl
  | callHalt => cases hl

theorem execBody_nil {e : HEnv} {st : H.State} {o : BOut H.Val H.State H.Outcome}
    {C : CallRel (HLang c I)} (h : ExecBodyO (HLang c I) C e [] st o) : o = .cont e st :=
  execBody_nil_aux h rfl

theorem execBody_full_aux {C : CallRel (HLang c I)} {e : (HLang c I).Env} {l : List HStmt}
    {st : (HLang c I).St} {o : (HLang c I).BO} (h : ExecBodyO (HLang c I) C e l st o) :
    ∀ (s : HStmt) (rest : List HStmt), l = s :: rest →
    (∃ vs st₁ e₁, HStep c I e st s (.ok vs st₁) ∧ H.bindVals c.structs e s.dsts vs = some e₁ ∧
        ExecBodyO (HLang c I) C e₁ rest st₁ o) ∨
      (∃ x, HStep c I e st s (.halt x) ∧ o = .halt x) ∨
      (∃ g as vs rs st₁ e₁, s.inst = .base (.call g as) ∧ as.mapM (H.evalOp e) = some vs ∧
        C g vs st (.ret rs st₁) ∧ H.bindVals c.structs e s.dsts rs = some e₁ ∧
        ExecBodyO (HLang c I) C e₁ rest st₁ o) ∨
      (∃ g as vs x, s.inst = .base (.call g as) ∧ as.mapM (H.evalOp e) = some vs ∧
        C g vs st (.halt x) ∧ o = .halt x) := by
  intro s rest hl
  cases h with
  | nil => cases hl
  | step hs hb hr =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    exact .inl ⟨_, _, _, hs, hb, hr⟩
  | halt hs =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    exact .inr (.inl ⟨_, hs, rfl⟩)
  | call hs ha hc hb hr =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    exact .inr (.inr (.inl ⟨_, _, _, _, _, _, hSyn_call.mp hs, ha, hc, hb, hr⟩))
  | callHalt hs ha hc =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    exact .inr (.inr (.inr ⟨_, _, _, _, hSyn_call.mp hs, ha, hc, rfl⟩))

theorem execBody_full {C : CallRel (HLang c I)} {e : HEnv} {s : HStmt} {rest : List HStmt}
    {st : H.State} {o : BOut H.Val H.State H.Outcome}
    (h : ExecBodyO (HLang c I) C e (s :: rest) st o) :
    (∃ vs st₁ e₁, HStep c I e st s (.ok vs st₁) ∧ H.bindVals c.structs e s.dsts vs = some e₁ ∧
        ExecBodyO (HLang c I) C e₁ rest st₁ o) ∨
      (∃ x, HStep c I e st s (.halt x) ∧ o = .halt x) ∨
      (∃ g as vs rs st₁ e₁, s.inst = .base (.call g as) ∧ as.mapM (H.evalOp e) = some vs ∧
        C g vs st (.ret rs st₁) ∧ H.bindVals c.structs e s.dsts rs = some e₁ ∧
        ExecBodyO (HLang c I) C e₁ rest st₁ o) ∨
      (∃ g as vs x, s.inst = .base (.call g as) ∧ as.mapM (H.evalOp e) = some vs ∧
        C g vs st (.halt x) ∧ o = .halt x) :=
  execBody_full_aux h s rest rfl

theorem HInst.mapOps_eq_call {g : Operand → Operand} {i : HInst} {f : String} {as' : List Operand}
    (h : i.mapOps g = .base (.call f as')) : ∃ as, i = .base (.call f as) ∧ as' = as.map g := by
  cases i with
  | base i =>
    cases i with
    | call f' as =>
      simp only [HInst.mapOps, Inst.mapOps, HInst.base.injEq, Inst.call.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨as, rfl, rfl⟩
    | _ => simp [HInst.mapOps, Inst.mapOps] at h
  | _ => simp [HInst.mapOps] at h

/-! ### The digest

The bytes `evm_keccak256` reads from the scratch block are the words' encodings, so the digest is
the input's `evm_keccak256_words`. -/

theorem mapM_some_length {α β : Type} (f : α → Option β) :
    ∀ (l : List α) {r : List β}, l.mapM f = some r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    rcases hf : f a with _ | b
    · rw [hf] at h; simp at h
    rcases hl : l.mapM f with _ | rs
    · rw [hf, hl] at h; simp at h
    rw [hf, hl] at h
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h
    simp [mapM_some_length f l hl]

theorem flatMap_forall₂ {α β γ : Type} {R : α → β → Prop} {f : α → List γ} {g : β → List γ}
    (h : ∀ a b, R a b → f a = g b) :
    ∀ {l' : List α} {l : List β}, List.Forall₂ R l' l → l'.flatMap f = l.flatMap g
  | _, _, .nil => rfl
  | _, _, .cons hr hs => by simp [List.flatMap_cons, h _ _ hr, flatMap_forall₂ h hs]

theorem foldl_toByteArray : ∀ (ws : List UInt256) (acc : ByteArray),
    ws.foldl (fun b w => b ++ w.toByteArray) acc =
      acc ++ ⟨(ws.flatMap fun w => w.toByteArray.toList).toArray⟩
  | [], acc => by
    apply ByteArray.ext
    simp [ByteArray.data_append]
  | w :: ws, acc => by
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [foldl_toByteArray ws]
    apply ByteArray.ext
    simp only [ByteArray.data_append, Reasoning.Theory.byteArray_toList_eq, ByteArray.append_assoc]
    rw [← List.append_toArray, Array.toArray_toList]

theorem toNat_ofNat' (n : Nat) : (UInt256.ofNat n).toNat = n % 2 ^ 256 := rfl

theorem digest_eq {ρ : Inj} {st' st : H.State} (hs : StRel ρ st' st) {vs' vs : List H.Val}
    (hr : List.Forall₂ (ValRel ρ) vs' vs) (addr : Nat) (fresh : List UInt8)
    (hf : fresh.length = vs'.length * 32) (hsc : ∀ v ∈ vs', v.isScalar = true) :
    fromByteArrayBigEndian (KEC ((winSt st' (vs'.length * 32) addr fresh vs').bytes
        (.at st'.blocks.size 0) (32 * vs'.length))) % 2 ^ 256 =
      (keccakOfWords (vs.map st.uword)).toNat := by
  rw [winSt_bytes st' addr fresh vs' hf hsc,
    flatMap_forall₂ (R := ValRel ρ) (g := fun v => (wordBytes (st.word v)).toList)
      (fun a b hab => by rw [winSt_word_eq hs hab]) hr]
  unfold keccakOfWords
  rw [foldl_toByteArray, ByteArray.empty_append, List.flatMap_map, toNat_ofNat']
  rfl

theorem keccakOfWords_lt (ws : List UInt256) : (keccakOfWords ws).toNat < 2 ^ 256 := by
  unfold keccakOfWords
  rw [toNat_ofNat']
  exact Nat.mod_lt _ (by positivity)

theorem stepInst_keccakWords (c : H.Ctx) (I : ExecutionEnv) (e : HEnv) (st : H.State)
    {ws : List Operand} {vs : List H.Val} (h : ws.mapM (H.evalOp e) = some vs)
    (hsc : vs.all H.Val.isScalar = true) :
    H.stepInst c I e st (.base (.keccakWords ws)) =
      .ok [.int 256 (keccakOfWords (vs.map st.uword)).toNat] st := by
  simp [H.stepInst, h, hsc]

/-! ### The environment after a window -/

theorem EnvM.window {keys : List Nat} {ρ : Inj} {e' e e'₁ : HEnv} {vR vD d : Nat}
    {ps : List (Nat × Nat)} {sc : List Nat} {f f' : HFunc} {scratch : List Nat}
    (G : Glob ps sc f f') (hkeys : keys = f.ids)
    (he : EnvM keys (renId ps) ρ e' e) (hl : ps.lookup vR = some vD)
    (hsc : ∀ x ∈ scratch, x ∈ sc) (hd : e'₁[vD]? = some (.int 256 d))
    (henv : ∀ x, x ≠ vD → x ∉ scratch → e'₁[x]? = e'[x]?) :
    EnvM keys (renId ps) ρ e'₁ (e.insert vR (.int 256 d)) := by
  subst hkeys
  intro k hk v' hv
  by_cases hrk : renId ps k = vD
  · have hkR := G.ren_digest hl k hk hrk
    subst hkR
    rw [hrk, hd] at hv
    cases hv
    exact ⟨_, by rw [insert_get]; simp, .int⟩
  · have hnot : renId ps k ∉ scratch := fun hmem => by
      rcases ren_mem (ps := ps) hk with hr | hr
      · exact G.sc_notK (hsc _ hmem) hr
      · exact G.sc_notD (hsc _ hmem) hr
    rw [henv _ hrk hnot] at hv
    obtain ⟨v, hv₁, hrel⟩ := he k hk v' hv
    have hkR : vR ≠ k := fun hh => hrk (by rw [← hh]; exact renId_some hl)
    exact ⟨v, by rw [insert_get, ite_eq_right hkR]; exact hv₁, hrel⟩


/-! ### A block's statements -/

/-- The statements' operands and definitions are among the keys. -/
def BodyIn (keys : List Nat) (body : List HStmt) : Prop :=
  ∀ s ∈ body, KeysOps keys s.inst.ops ∧ ∀ d ∈ s.dsts, d.1 ∈ keys

/-- The statements' definitions are among the keys. -/
def BodyDefs (keys : List Nat) (body : List HStmt) : Prop :=
  ∀ s ∈ body, ∀ d ∈ s.dsts, d.1 ∈ keys

theorem body_sim {ps : List (Nat × Nat)} {sc : List Nat} {f f' : HFunc}
    (G : Glob ps sc f f') {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injSub c I) C' C) :
    ∀ (body body' : List HStmt) (scb : List Nat), bodyOk ps body body' = .ok scb →
      scb.Sublist sc → BodyIn f.ids body → BodyDefs f'.ids body' →
      ∀ (ρ : Inj) (e' e : HEnv) (st' st : H.State) (o' : BOut H.Val H.State H.Outcome),
        EnvM f.ids (renId ps) ρ e' e → StRel ρ st' st →
        ExecBodyO (HLang c I) C' e' body' st' o' →
        ∃ b, ExecBodyO (HLang c I) C e body st b ∧
          (Rel.injWith c I (EnvM f.ids (renId ps))).bref ρ o' b := by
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
    rcases hcase with ⟨rfl, hrest⟩ | ⟨vR, ws, vP, vB, vAs, vD, rest'', scb', hd, hi, hw, hl, hrest, rfl⟩
    · -- an unchanged statement, its operands renamed
      have hdef' : BodyDefs f'.ids rest' := fun t ht => hdef t (List.mem_cons_of_mem _ ht)
      have hplain : ∀ d ∈ s.dsts, Plain f.ids (renId ps) d.1 := fun d hd =>
        G.plain' (hins.2 d hd) (hdef _ (List.mem_cons_self ..) d hd)
      rcases execBody_full h with ⟨vs', st₁', e₁', hstep, hb, hr⟩ | ⟨x', hstep, rfl⟩ |
          ⟨g, as', vs', rs', st₁', e₁', hcall, ha, hc, hb, hr⟩ | ⟨g, as', vs', x', hcall, ha, hc, rfl⟩
      · obtain ⟨r, hr₀, hrel⟩ := stmt_sim hs he hins.1 hstep
        cases r with
        | halt x => exact hrel.elim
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
      · obtain ⟨as, hsi, rfl⟩ := HInst.mapOps_eq_call hcall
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
      · obtain ⟨as, hsi, rfl⟩ := HInst.mapOps_eq_call hcall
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
    · -- a hash lowered to a window
      have hs₀ : s = ⟨[(vR, .int 256)], .base (.keccakWords ws)⟩ := by
        cases s
        simp_all
      subst hs₀
      obtain ⟨hne, hlen, hbody⟩ := winOk_spec hw
      rw [hbody] at h
      have hk_ws : ∀ w ∈ ws, ∀ x ∈ w.ids, x ∈ f.ids := hins.1
      have hsub₁ : (vP :: vB :: vAs).Sublist sc := (List.sublist_append_left _ _).trans hsub
      have hsub₂ : scb'.Sublist sc := (List.sublist_append_right _ _).trans hsub
      have hnd : (vP :: vB :: vAs).Nodup :=
        List.Nodup.sublist hsub₁ (List.nodup_append.mp G.news).2.1
      have hsc : ∀ x ∈ vP :: vB :: vAs, x ∈ sc := fun x hx => hsub₁.subset hx
      have hdef' : BodyDefs f'.ids rest'' := fun t ht =>
        hdef t (by rw [hbody]; exact List.mem_append_right _ ht)
      have hwv : ∀ w ∈ ws.map (renOp (renId ps)), ∀ x ∈ w.ids, x ≠ vP ∧ x ≠ vB ∧ x ∉ vAs := by
        intro w hw' x hx
        obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.mp hw'
        cases w₀ with
        | imm b v => simp [renOp, Operand.ids] at hx
        | var y =>
          simp only [renOp, Operand.ids, List.mem_singleton] at hx
          subst hx
          have hy : y ∈ f.ids := hk_ws _ hw₀ y (by simp [Operand.ids])
          have hr := ren_mem (ps := ps) hy
          have hnot : ∀ z ∈ vP :: vB :: vAs, renId ps y ≠ z := fun z hz hz' => by
            rcases hr with hr | hr
            · exact G.sc_notK (hsc z hz) (hz' ▸ hr)
            · exact G.sc_notD (hsc z hz) (hz' ▸ hr)
          exact ⟨hnot vP (by simp), hnot vB (by simp),
            fun hh => hnot _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh)) rfl⟩
      obtain ⟨vs', addr, fresh, e'₁, hmap, hscs, hA, hf, hdig, henv, hrun⟩ :=
        window_run hne hlen hnd hwv h
      have hmap' : ws.mapM (H.evalOp (pullEnv f.ids (renId ps) e')) = some vs' := by
        rw [← mapM_agree (H.evalOp e') (H.evalOp (pullEnv f.ids (renId ps) e')) (renOp (renId ps))
          ws (fun o ho => (evalOp_pull (hk_ws o ho)).symm)]
        exact hmap
      obtain ⟨vs, hvs, hrel⟩ := mapM_evalOp_rel he.pull ws hmap'
      have hlen' : vs'.length = ws.length := by
        have := mapM_some_length _ _ hmap
        simpa using this
      have hl2 : (ws.map (renOp (renId ps))).length = vs'.length := by rw [List.length_map, hlen']
      have hf' : fresh.length = vs'.length * 32 := by rw [← hl2]; exact hf
      rw [hl2] at hdig hrun
      rw [digest_eq hs hrel addr fresh hf' hscs] at hdig
      have hscv : vs.all H.Val.isScalar = true := by
        rw [← forall₂_all_isScalar hrel]
        exact List.all_eq_true.mpr fun v hv => hscs v (by simpa using hv)
      have hstepIn : HStep c I e st ⟨[(vR, .int 256)], .base (.keccakWords ws)⟩
          (.ok [.int 256 (keccakOfWords (vs.map st.uword)).toNat] st) :=
        .ok (stepInst_keccakWords c I e st hvs hscv)
      have hbind : H.bindVals c.structs e [(vR, .int 256)] [.int 256 (keccakOfWords (vs.map st.uword)).toNat] =
          some (e.insert vR (.int 256 (keccakOfWords (vs.map st.uword)).toNat)) :=
        bindVals_single _ _ _ _ _ (by simpa [H.Val.fits] using keccakOfWords_lt _)
      have henv' : ∀ x, x ≠ vD → x ∉ vP :: vB :: vAs → e'₁[x]? = e'[x]? := fun x hx hn =>
        henv x hx (fun hh => hn (by rw [hh]; exact List.mem_cons_self ..))
          (fun hh => hn (by rw [hh]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (fun hh => hn (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hh)))
      have hnew := EnvM.window G rfl he hl hsc hdig henv'
      obtain ⟨b, hb₀, hbr⟩ := ih rest'' scb' hrest hsub₂ hin' hdef' ρ e'₁ _ _ st o' hnew
        (winSt_stRel hs _ addr fresh vs') hrun
      exact ⟨b, .step hstepIn hbind hb₀, hbr⟩


/-! ### A function -/

/-- An accepted pair of functions is a refinement: every run of `f'`, from related arguments and
    states, is matched by a run of `f` from them, whose result relates (or which is `ub`). -/
theorem keccak_funcSimAt {ps : List (Nat × Nat)} {sc : List Nat} {f f' : HFunc}
    (G : Glob ps sc f f') (hp : f'.params = f.params)
    (hb : blocksOk ps f.blocks f'.blocks = .ok sc) (C : CallRel (HLang c I)) :
    FuncSimAt (HLang c I) (Rel.injSub c I) C f' f := by
  have hF : List.Forall₂ (BlkSpec ps sc) f'.blocks f.blocks := blocksOk_spec hb
  intro C' hC ρ args' args st' st o' hargs hst ⟨e₀', env', he₀', hp', hr'⟩
  let R : Rel (HLang c I) := Rel.injWith c I (EnvM f.ids (renId ps))
  let Q : (HLang c I).BState → (HLang c I).BState → Prop :=
    fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ => p' = p ∧ b' = b ∧
      ∃ ρ', Inj.le ρ ρ' ∧ EnvM f.ids (renId ps) ρ' e' e ∧ StRel ρ' st' st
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
    obtain ⟨e₁, hen, hrel₁⟩ := enter_sim hkb.phiOps hph (fun φ hφ =>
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
    (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.injSub c I) f' f := by
  obtain ⟨-, hp, sc, hb, G⟩ := checkFunc_spec h
  exact fun C => keccak_funcSimAt G hp hb C

end sim

/-! ## Sections and objects -/

/-- Section `S'` is section `S` with each function kept or lowered as `checkFunc` accepts: the
    same entry, symbols, struct types, fixed memory limit and constant globals, and the same
    functions' names in the same order. -/
def secCheck (S S' : HSection) : Bool :=
  S'.entry == S.entry && S'.symbols == S.symbols && S'.module.structs == S.module.structs &&
    S'.module.fixedLimit == S.module.fixedLimit && S'.module.globals == S.module.globals &&
    S'.module.funcs.map (·.name) == S.module.funcs.map (·.name) &&
    (S.module.funcs.zip S'.module.funcs).all fun p => decide (p.2 = p.1) || checkFunc p.1 p.2

/-- Both sections of `h'` are those of `h`, with some words hashed through memory. -/
def check (h h' : H.Object) : Bool := secCheck h.init h'.init && secCheck h.runtime h'.runtime

theorem func?_aligned {P : HFunc → HFunc → Prop} :
    ∀ {l l' : List HFunc}, l'.map (·.name) = l.map (·.name) → (∀ p ∈ l.zip l', P p.1 p.2) →
      ∀ {g : String} {f' : HFunc}, l'.find? (·.name == g) = some f' →
        ∃ f, l.find? (·.name == g) = some f ∧ P f f'
  | [], [], _, _, g, f', h => by simp at h
  | [], _ :: _, hn, _, _, _, _ => by simp at hn
  | _ :: _, [], hn, _, _, _, _ => by simp at hn
  | a :: l, a' :: l', hn, hall, g, f', h => by
    simp only [List.map_cons, List.cons.injEq] at hn
    simp only [List.find?_cons, hn.1] at h ⊢
    cases hg : (a.name == g)
    · rw [hg] at h
      exact func?_aligned hn.2 (fun p hp => hall p (List.mem_cons_of_mem _ hp)) h
    · rw [hg] at h
      cases h
      exact ⟨a, rfl, hall (a, a') (List.mem_cons_self ..)⟩

theorem secCheck_sound {S S' : HSection} (h : secCheck S S' = true) : H.SecRefines S S' := by
  simp only [secCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hentry, hsym⟩, hstr⟩, -⟩, hglob⟩, hnames⟩, hall⟩ := h
  refine secRefinesH_of_funcSim (R := fun I => Rel.injSub S.ctx I) (fun _ _ => Inj.empty)
    (fun _ w => StRel.init w) (fun I _ _ hh => Rel.injSub_halt S.ctx I hh) hentry hsym hstr hglob
    fun g f' hg => ?_
  obtain ⟨f, hf, hor⟩ := func?_aligned (P := fun f f' => f' = f ∨ checkFunc f f' = true) hnames
    (fun p hp => by
      have := List.all_eq_true.mp hall p hp
      simpa using this) hg
  refine ⟨f, hf, fun I => ?_⟩
  rcases hor with rfl | hc
  · exact FuncSim.refl (fundInjSub S.ctx I) f' _
  · exact checkFunc_sound hc S.ctx I _

/-- An accepted pair of objects: the runs of `h'`'s runtime and constructor are matched by runs of
    `h`'s from the same world, feed included. -/
theorem check_sound {h h' : H.Object} (he : check h h' = true) : ObjRefines h h' := by
  simp only [check, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheck_sound he.1) (secCheck_sound he.2)

/-- The code reads each global of the section `S'` at its symbol (`GlobalsRead`), and `secCheck S S'`
    gives `S` the same globals, struct types and symbols (the three things `GlobalsRead` reads), so
    the code reads those of `S`. -/
theorem secCheck_globalsRead {S S' : HSection} {code : ByteArray} (h : secCheck S S' = true)
    (hr : S'.GlobalsRead code) : S.GlobalsRead code := by
  simp only [secCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hsym⟩, hstr⟩, -⟩, hglob⟩, -⟩, -⟩ := h
  intro g hg off size hsy
  have hsy' : S'.ctx.symbol g.name = some (off, size) := by
    unfold HSection.ctx at hsy ⊢
    rw [hsym]
    exact hsy
  rw [← hstr]
  exact hr g (hglob ▸ hg) off size hsy'

/-- An accepted pair of objects: the code reads each global of the sections of `h'` at its symbol,
    so it does those of `h`. -/
theorem globalsRead_of_check {h h' : H.Object} {rc ic : ByteArray} (he : check h h' = true)
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    h.runtime.GlobalsRead rc ∧ h.init.GlobalsRead ic := by
  simp only [check, Bool.and_eq_true] at he
  exact ⟨secCheck_globalsRead he.2 hr.1, secCheck_globalsRead he.1 hr.2⟩

/-! ## Checking only the functions a step changed

A pass records the functions it changed (`Pre.Changed`: each as it stood before it), and the section
before the pass is `S'.update pre`: the section `S'` after it with those functions put back, every
other function `S'`'s own.  `secCheck (S'.update pre) S'` compares every function of the section,
the unchanged ones too, by `decide (p.2 = p.1)`, and the kernel builds `S'.update pre` to do it.
`secCheckUpdate S' pre` looks at the listed functions only, each against the function of its name in
`S'`; the section's other fields are `S'`'s by `HSection.update`, and an unlisted function is
`S'`'s own.  A step that lists nothing is `true` without reading `S'`. -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its lowering. -/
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
  refine secRefinesH_of_funcSim (R := fun I => Rel.injSub (S'.update pre).ctx I)
    (fun _ _ => Inj.empty) (fun _ w => StRel.init w)
    (fun I _ _ hh => Rel.injSub_halt (S'.update pre).ctx I hh) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundInjSub (S'.update pre).ctx I) f' _⟩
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
      exact FuncSim.refl (fundInjSub (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

end Fe.Sonatina.Stage3.Place.S11a
