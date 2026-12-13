import Fe.Sonatina.Cfg.MemAvail
import Fe.Sonatina.Cfg.EntryHint

/-!
# The facts at the entry of a block: the checker's hint (`s3/loops`, `load_store`, tier B)

`MemAvail.scanBody` takes the facts a block starts with: tier A's were none, tier B's are the facts claimed for its entry:
an `Entry` gives each block the facts (`MemAvail.Fact`) that hold at its entry, after its phis.  `hintOk` checks the claims are
inductive (`EntryHint.hintOk`): the entry block claims nothing, every fact claimed at a block is a fact at the end of each
reachable predecessor (`EntryHint.exitOf`: the claims at the predecessor's entry, run through its statements by `tr`, so a call or
a write the analysis cannot read has killed them), and its root and its value are in scope at the entry of the block and no phi of
the block (a phi is rebound on entering, a statement of the block is defined after the entry).  Tier A is the empty hint.

`availHint` is how the checker finds the claims (`EntryHint.hint`: passes in reverse postorder recompute each block's claims from
its predecessors' ends until they settle, so a loop header keeps a fact its back edge gives back): it is not trusted, only its
result is checked by `hintOk`.
-/

namespace Fe.Sonatina.Cfg.MemAvail

open Fe.Sonatina Fe.Sonatina.H

/-- A value is in scope at the entry of `blk` and is no phi of it: a parameter, or defined by a statement of a strict
    dominator. -/
def inScopeAt (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) (x : Nat) : Bool :=
  Steps.useOkE D T blk.id 0 (.var x) && !(blk.phis.any (·.dst == x))

/-- The fact's root and value are in scope at the entry of `blk`. -/
def Fact.entryOk (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) (φ : Fact) : Bool :=
  inScopeAt D T blk φ.root && match φ.val with
    | .var x => inScopeAt D T blk x
    | .imm .. => true

/-- The facts claimed at the entry of each block, after its phis. -/
abbrev Entry := EntryHint.Entry Fact

/-- Precomputed Euler-tour dominance summary for a variable `x` at statement index `0`. -/
inductive VarScope where
  | param
  | span (d td od : Nat) (isPhi : Bool)
  | fallback
  deriving Repr

/-- Summarize `x`'s definition block and verified Euler interval `[td, od)` once per variable. -/
def computeVarScope (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (x : Nat) : VarScope :=
  match D.find? x with
  | some .param => .param
  | some (.phi d) =>
    if T.euler.isEmpty then .fallback
    else match T.tin.find? d, T.tout.find? d with
      | some td, some od =>
        if Nat.blt od T.eulerLen && (T.atTime.find? td == some (d, true)) &&
            (T.atTime.find? od == some (d, false)) then .span d td od true
        else .fallback
      | _, _ => .fallback
  | some (.stmt d _) =>
    if T.euler.isEmpty then .fallback
    else match T.tin.find? d, T.tout.find? d with
      | some td, some od =>
        if Nat.blt od T.eulerLen && (T.atTime.find? td == some (d, true)) &&
            (T.atTime.find? od == some (d, false)) then .span d td od false
        else .fallback
      | _, _ => .fallback
  | none => .fallback

/-- Precomputed verified Euler entry time of block `b`, `none` when `T.euler` is empty or unverified. -/
def blockTb (T : Steps.DomTree) (b : Nat) : Option Nat :=
  if T.euler.isEmpty then none
  else match T.tin.find? b with
    | some tb => if T.atTime.find? tb == some (b, true) then some tb else none
    | none => none

/-- Fast `Steps.useOkE D T b 0 (.var x)` using precomputed `blockTb T b` and `computeVarScope D T x`. -/
def useOkZeroFast (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (b : Nat)
    (tbOpt : Option Nat) (vs : VarScope) (x : Nat) : Bool :=
  match vs with
  | .param => true
  | .span d td od isPhi =>
    if d == b then isPhi
    else match tbOpt with
      | some tb => Nat.ble td tb && Nat.blt tb od
      | none => false
  | .fallback => Steps.useOkE D T b 0 (.var x)

private theorem useOkZeroFast_eq (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (b x : Nat) :
    useOkZeroFast D T b (blockTb T b) (computeVarScope D T x) x = Steps.useOkE D T b 0 (.var x) := by
  cases hD : D.find? x with
  | none => simp [computeVarScope, useOkZeroFast, Steps.useOkE, hD]
  | some df =>
    cases df with
    | param => simp [computeVarScope, useOkZeroFast, Steps.useOkE, hD]
    | phi d =>
      simp only [computeVarScope, Steps.useOkE, hD]
      by_cases he : T.euler.isEmpty = true
      · simp [he, useOkZeroFast, Steps.useOkE, hD]
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        cases htd : T.tin.find? d with
        | none => simp [useOkZeroFast, Steps.useOkE, hD]
        | some td =>
          cases hod : T.tout.find? d with
          | none => simp [useOkZeroFast, Steps.useOkE, hD]
          | some od =>
            dsimp only
            by_cases hok : (Nat.blt od T.eulerLen && (T.atTime.find? td == some (d, true)) &&
                (T.atTime.find? od == some (d, false))) = true
            · simp only [hok, ↓reduceIte, useOkZeroFast, Steps.DomTree.ancE, he, blockTb, htd, hod]
              by_cases hdb : d = b
              · subst hdb; simp
              · have hbd : (b == d) = false := beq_false_of_ne (Ne.symm hdb)
                have hdb' : (d == b) = false := beq_false_of_ne hdb
                simp only [hdb', hbd, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                simp only [Bool.and_eq_true] at hok
                cases htb : T.tin.find? b with
                | none => rfl
                | some tb =>
                  dsimp only
                  cases hatb : (T.atTime.find? tb == some (b, true)) with
                  | true =>
                    simp only [↓reduceIte, hok.1.1, hok.1.2, hok.2, Bool.and_true]
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
            · simp [hok, useOkZeroFast, Steps.useOkE, hD]
    | stmt d j =>
      simp only [computeVarScope, Steps.useOkE, hD]
      by_cases he : T.euler.isEmpty = true
      · simp [he, useOkZeroFast, Steps.useOkE, hD]
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        cases htd : T.tin.find? d with
        | none => simp [useOkZeroFast, Steps.useOkE, hD]
        | some td =>
          cases hod : T.tout.find? d with
          | none => simp [useOkZeroFast, Steps.useOkE, hD]
          | some od =>
            dsimp only
            by_cases hok : (Nat.blt od T.eulerLen && (T.atTime.find? td == some (d, true)) &&
                (T.atTime.find? od == some (d, false))) = true
            · simp only [hok, ↓reduceIte, useOkZeroFast, Steps.DomTree.ancE, he, blockTb, htd, hod]
              by_cases hdb : d = b
              · subst hdb; simp [Nat.blt, Nat.ble]
              · have hbd : (b == d) = false := beq_false_of_ne (Ne.symm hdb)
                have hdb' : (d == b) = false := beq_false_of_ne hdb
                simp only [hdb', hbd, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                simp only [Bool.and_eq_true] at hok
                cases htb : T.tin.find? b with
                | none => rfl
                | some tb =>
                  dsimp only
                  cases hatb : (T.atTime.find? tb == some (b, true)) with
                  | true =>
                    simp only [↓reduceIte, hok.1.1, hok.1.2, hok.2, Bool.and_true]
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and]
            · simp [hok, useOkZeroFast, Steps.useOkE, hD]

/-- Insert `computeVarScope D T x` into `M` if `x` is not yet cached. -/
private def cacheVar (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (M : Steps.NatMap VarScope) (x : Nat) : Steps.NatMap VarScope :=
  match M.find? x with
  | some _ => M
  | none => M.insert x (computeVarScope D T x)

private theorem cacheVar_valid (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    {M : Steps.NatMap VarScope} (hM : ∀ y vs, M.find? y = some vs → vs = computeVarScope D T y) (x : Nat) :
    ∀ y vs, (cacheVar D T M x).find? y = some vs → vs = computeVarScope D T y := by
  intro y vs hy
  unfold cacheVar at hy
  cases h : M.find? x with
  | some _ =>
    rw [h] at hy; exact hM y vs hy
  | none =>
    rw [h] at hy
    rw [Steps.NatMap.find?_insert] at hy
    split at hy
    · next hxy => subst hxy; exact (Option.some.inj hy).symm
    · exact hM y vs hy

private theorem insertVar_valid (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    {M : Steps.NatMap VarScope} (hM : ∀ y vs, M.find? y = some vs → vs = computeVarScope D T y) (x : Nat) :
    ∀ y vs, (M.insert x (computeVarScope D T x)).find? y = some vs → vs = computeVarScope D T y := by
  intro y vs hy
  rw [Steps.NatMap.find?_insert] at hy
  split at hy
  · next hxy => subst hxy; exact (Option.some.inj hy).symm
  · exact hM y vs hy

/-- Insert `computeVarScope D T` for up to `rem` leading facts into a map, returning the map
    and the remaining suffix. -/
def vsMapFactsChunk (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) :
    Nat → List Fact → Steps.NatMap VarScope × List Fact
  | _, [] => (.empty, [])
  | 0, fs => (.empty, fs)
  | rem + 1, φ :: rest =>
    let (m, tl) := vsMapFactsChunk D T rem rest
    let m := match φ.val with
      | .var x => m.insert x (computeVarScope D T x)
      | .imm .. => m
    (m.insert φ.root (computeVarScope D T φ.root), tl)

/-- Split a fact list into `VarScope` maps of at most 256 facts each. -/
def vsMapFactsChunks (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) :
    Nat → List Fact → List (Steps.NatMap VarScope)
  | _, [] => []
  | 0, fs => [fs.foldl (fun M φ =>
      let M := M.insert φ.root (computeVarScope D T φ.root)
      match φ.val with
      | .var x => M.insert x (computeVarScope D T x)
      | .imm .. => M) .empty]
  | fuel + 1, fs =>
    let (m, tl) := vsMapFactsChunk D T 256 fs
    m :: vsMapFactsChunks D T fuel tl

/-- Build a `VarScope` cache for every variable occurring in `R` (empty when `T.euler` is empty, avoiding
    nested `find?` thunks in kernel reduction). -/
def vsMapOfEntry (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (R : Entry) : Steps.NatMap VarScope :=
  if T.euler.isEmpty then .empty
  else Steps.NatMap.mergeAll (R.map fun (_, fs) => Steps.NatMap.mergeAll (vsMapFactsChunks D T 64 fs))

private theorem vsMapFactsChunk_valid (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) :
    ∀ (rem : Nat) (fs : List Fact) (y : Nat) (vs : VarScope),
      (vsMapFactsChunk D T rem fs).1.find? y = some vs → vs = computeVarScope D T y
  | rem, [], _, _, h => by cases rem <;> simp [vsMapFactsChunk] at h
  | 0, _ :: _, _, _, h => by simp [vsMapFactsChunk] at h
  | rem + 1, φ :: rest, y, vs, h => by
    simp only [vsMapFactsChunk] at h
    have ih := vsMapFactsChunk_valid D T rem rest
    have hval : ∀ y vs, ((match φ.val with
        | .var x => (vsMapFactsChunk D T rem rest).1.insert x (computeVarScope D T x)
        | .imm .. => (vsMapFactsChunk D T rem rest).1).find? y = some vs) → vs = computeVarScope D T y := by
      cases φ.val with
      | var x => exact insertVar_valid D T ih x
      | imm _ _ => exact ih
    exact insertVar_valid D T hval φ.root y vs h

private theorem vsMapFactsChunks_valid (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) :
    ∀ (fuel : Nat) (fs : List Fact),
      ∀ m ∈ vsMapFactsChunks D T fuel fs, ∀ y vs, m.find? y = some vs → vs = computeVarScope D T y
  | fuel, [], m, hm => by cases fuel <;> cases hm
  | 0, φ :: rest, m, hm => by
    simp only [vsMapFactsChunks, List.mem_singleton] at hm
    subst hm
    have hfs : ∀ (fs : List Fact) (M : Steps.NatMap VarScope),
        (∀ y vs, M.find? y = some vs → vs = computeVarScope D T y) →
        ∀ y vs, (fs.foldl (fun M φ =>
          let M := M.insert φ.root (computeVarScope D T φ.root)
          match φ.val with | .var x => M.insert x (computeVarScope D T x) | .imm .. => M) M).find? y = some vs →
          vs = computeVarScope D T y := by
      intro fs
      induction fs with
      | nil => intro M hM; exact hM
      | cons φ' rest' ih =>
        intro M hM
        simp only [List.foldl_cons]
        apply ih
        have h1 := insertVar_valid D T hM φ'.root
        cases hval : φ'.val with
        | var x => exact insertVar_valid D T h1 x
        | imm _ _ => exact h1
    exact hfs (φ :: rest) .empty (fun _ _ h => by simp at h)
  | fuel + 1, φ :: rest, m, hm => by
    simp only [vsMapFactsChunks, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact vsMapFactsChunk_valid D T 256 (φ :: rest)
    · exact vsMapFactsChunks_valid D T fuel (vsMapFactsChunk D T 256 (φ :: rest)).2 m hm'

private theorem mergeAll_varScope_valid (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    {ms : List (Steps.NatMap VarScope)}
    (hms : ∀ m ∈ ms, ∀ y vs, m.find? y = some vs → vs = computeVarScope D T y) :
    ∀ y vs, (Steps.NatMap.mergeAll ms).find? y = some vs → vs = computeVarScope D T y := by
  intro y vs hy
  rw [Steps.NatMap.find?_mergeAll] at hy
  obtain ⟨m, hm, hmy⟩ := List.exists_of_findSome?_eq_some hy
  exact hms m hm y vs hmy

private theorem vsMapOfEntry_valid (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (R : Entry) :
    ∀ y vs, (vsMapOfEntry D T R).find? y = some vs → vs = computeVarScope D T y := by
  unfold vsMapOfEntry
  split
  · intro _ _ h; simp at h
  · refine mergeAll_varScope_valid D T ?_
    intro m hm
    obtain ⟨⟨_, fs⟩, _, rfl⟩ := List.mem_map.mp hm
    exact mergeAll_varScope_valid D T (vsMapFactsChunks_valid D T 64 fs)

/-- Check `inScopeAt D T blk x` using precomputed `tbOpt`, `noPhis`, and `VarScope` cache `M`. -/
def inScopeFast (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (M : Steps.NatMap VarScope)
    (blk : HBlock) (tbOpt : Option Nat) (noPhis : Bool) (x : Nat) : Bool :=
  let okDom := match M.find? x with
    | some vs => useOkZeroFast D T blk.id tbOpt vs x
    | none => Steps.useOkE D T blk.id 0 (.var x)
  okDom && (noPhis || !(blk.phis.any (·.dst == x)))

private theorem inScopeFast_eq (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    {M : Steps.NatMap VarScope} (hM : ∀ y vs, M.find? y = some vs → vs = computeVarScope D T y)
    (blk : HBlock) (x : Nat) :
    inScopeFast D T M blk (blockTb T blk.id) blk.phis.isEmpty x = inScopeAt D T blk x := by
  unfold inScopeFast inScopeAt
  have hdom : (match M.find? x with
      | some vs => useOkZeroFast D T blk.id (blockTb T blk.id) vs x
      | none => Steps.useOkE D T blk.id 0 (.var x)) = Steps.useOkE D T blk.id 0 (.var x) := by
    cases hx : M.find? x with
    | none => rfl
    | some vs => rw [hM x vs hx]; exact useOkZeroFast_eq D T blk.id x
  have hphi : (blk.phis.isEmpty || !(blk.phis.any (·.dst == x))) = !(blk.phis.any (·.dst == x)) := by
    cases blk.phis <;> rfl
  rw [hdom, hphi]

/-- Check `fs.all (Fact.entryOk D T blk)` with per-block `blockTb` and a 1-entry cache for `φ.root`. -/
def allEntryOk (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (M : Steps.NatMap VarScope)
    (blk : HBlock) (fs : List Fact) : Bool :=
  let tbOpt := blockTb T blk.id
  let noPhis := blk.phis.isEmpty
  go tbOpt noPhis none fs
where
  go (tbOpt : Option Nat) (noPhis : Bool) : Option (Nat × Bool) → List Fact → Bool
    | _, [] => true
    | prevR, φ :: rest =>
      let rootOk := match prevR with
        | some (r, ok) => if r == φ.root then ok else inScopeFast D T M blk tbOpt noPhis φ.root
        | none => inScopeFast D T M blk tbOpt noPhis φ.root
      if !rootOk then false
      else
        let valOk := match φ.val with
          | .var x => inScopeFast D T M blk tbOpt noPhis x
          | .imm .. => true
        if !valOk then false else go tbOpt noPhis (some (φ.root, true)) rest

private theorem allEntryOk_go_eq (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    {M : Steps.NatMap VarScope} (hM : ∀ y vs, M.find? y = some vs → vs = computeVarScope D T y)
    (blk : HBlock) :
    ∀ (prevR : Option (Nat × Bool))
      (_hp : ∀ r ok, prevR = some (r, ok) → ok = inScopeAt D T blk r)
      (fs : List Fact),
      allEntryOk.go D T M blk (blockTb T blk.id) blk.phis.isEmpty prevR fs = fs.all (Fact.entryOk D T blk)
  | _, _, [] => rfl
  | prevR, hp, φ :: rest => by
    unfold allEntryOk.go
    have hroot : (match (generalizing := false) prevR with
        | some (r, ok) => if r == φ.root then ok else inScopeFast D T M blk (blockTb T blk.id) blk.phis.isEmpty φ.root
        | none => inScopeFast D T M blk (blockTb T blk.id) blk.phis.isEmpty φ.root) = inScopeAt D T blk φ.root := by
      cases prevR with
      | none => exact inScopeFast_eq D T hM blk φ.root
      | some q =>
        rcases q with ⟨r, ok⟩
        dsimp only
        by_cases hreq : r = φ.root
        · subst hreq; simp only [beq_self_eq_true, ↓reduceIte]; exact hp _ ok rfl
        · simp only [beq_false_of_ne hreq, Bool.false_eq_true, ↓reduceIte]; exact inScopeFast_eq D T hM blk φ.root
    dsimp only
    rw [hroot]
    have hval : (match φ.val with
        | .var x => inScopeFast D T M blk (blockTb T blk.id) blk.phis.isEmpty x
        | .imm .. => true) = (match φ.val with | .var x => inScopeAt D T blk x | .imm .. => true) := by
      cases φ.val with
      | var x => exact inScopeFast_eq D T hM blk x
      | imm _ _ => rfl
    rw [hval]
    cases hr : inScopeAt D T blk φ.root with
    | false => simp [Fact.entryOk, hr]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_cons, Fact.entryOk, hr, Bool.true_and]
      cases hval' : (match φ.val with | .var x => inScopeAt D T blk x | .imm .. => true) <;>
        simp [allEntryOk_go_eq D T hM blk (some (φ.root, true)) (fun r ok h => by cases h; exact hr.symm) rest]

private theorem allEntryOk_eq (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    {M : Steps.NatMap VarScope} (hM : ∀ y vs, M.find? y = some vs → vs = computeVarScope D T y)
    (blk : HBlock) (fs : List Fact) :
    allEntryOk D T M blk fs = fs.all (Fact.entryOk D T blk) :=
  allEntryOk_go_eq D T hM blk none (fun _ _ h => by cases h) fs

/-- Bucket up to `rem` leading facts by byte offset `φ.off`, returning the map and the
    remaining suffix. -/
def factsBucketChunk : Nat → List Fact → Steps.NatMap (List Fact) × List Fact
  | _, [] => (.empty, [])
  | 0, fs => (.empty, fs)
  | rem + 1, φ :: rest =>
    let (m, tl) := factsBucketChunk rem rest
    (m.insert φ.off (φ :: (m.find? φ.off).getD []), tl)

/-- Split a fact list into offset-bucketed maps of at most 256 facts each. -/
def factsBucketChunks : Nat → List Fact → List (Steps.NatMap (List Fact))
  | _, [] => []
  | 0, fs => [fs.foldl (fun m φ => m.insert φ.off (φ :: (m.find? φ.off).getD [])) .empty]
  | fuel + 1, fs =>
    let (m, tl) := factsBucketChunk 256 fs
    m :: factsBucketChunks fuel tl

/-- Bucket facts by byte offset `φ.off` into a `NatMap (List Fact)` for O(1) membership queries. -/
def factsBucket (ex : List Fact) : Steps.NatMap (List Fact) :=
  Steps.NatMap.mergeAllWith (· ++ ·) (factsBucketChunks 64 ex)

private theorem factsBucket_foldl_contains (ex : List Fact) (m : Steps.NatMap (List Fact)) (φ : Fact) :
    (((ex.foldl (fun m ψ => m.insert ψ.off (ψ :: (m.find? ψ.off).getD [])) m).find? φ.off).getD []).contains φ =
      (((m.find? φ.off).getD []).contains φ || ex.contains φ) := by
  induction ex generalizing m with
  | nil => simp
  | cons ψ rest ih =>
    simp only [List.foldl_cons, ih, Steps.NatMap.find?_insert, List.contains_cons]
    by_cases hoff : φ.off = ψ.off
    · simp only [hoff, ↓reduceIte, Option.getD_some, List.contains_cons]
      cases (φ == ψ) <;> simp
    · have hne : (φ == ψ) = false := by
        cases h : (φ == ψ) with
        | false => rfl
        | true =>
          have heq : φ = ψ := eq_of_beq h
          exact absurd (congrArg Fact.off heq) hoff
      simp only [hoff, ↓reduceIte, hne, Bool.false_or]

private theorem factsBucketChunk_contains : ∀ (rem : Nat) (fs : List Fact) (φ : Fact),
    ((((factsBucketChunk rem fs).1.find? φ.off).getD []).contains φ || (factsBucketChunk rem fs).2.contains φ) =
      fs.contains φ
  | rem, [], _ => by cases rem <;> rfl
  | 0, _ :: _, _ => by simp [factsBucketChunk]
  | rem + 1, ψ :: rest, φ => by
    simp only [factsBucketChunk, Steps.NatMap.find?_insert, List.contains_cons]
    have ih := factsBucketChunk_contains rem rest φ
    by_cases hoff : φ.off = ψ.off
    · simp only [hoff, ↓reduceIte, Option.getD_some, List.contains_cons]
      rw [← hoff, Bool.or_assoc, ih]
    · have hne : (φ == ψ) = false := by
        cases h : (φ == ψ) with
        | false => rfl
        | true =>
          have heq : φ = ψ := eq_of_beq h
          exact absurd (congrArg Fact.off heq) hoff
      simp only [hoff, ↓reduceIte, hne, Bool.false_or, ih]

private theorem factsBucketChunks_contains : ∀ (fuel : Nat) (fs : List Fact) (φ : Fact),
    (factsBucketChunks fuel fs).any (fun m => ((m.find? φ.off).getD []).contains φ) = fs.contains φ
  | fuel, [], _ => by cases fuel <;> rfl
  | 0, ψ :: rest, φ => by
    simp only [factsBucketChunks, List.any_cons, List.any_nil, Bool.or_false,
      factsBucket_foldl_contains, Steps.NatMap.find?_empty, Option.getD_none, List.contains_nil,
      Bool.false_or]
  | fuel + 1, ψ :: rest, φ => by
    simp only [factsBucketChunks, List.any_cons]
    rw [factsBucketChunks_contains fuel (factsBucketChunk 256 (ψ :: rest)).2 φ]
    exact factsBucketChunk_contains 256 (ψ :: rest) φ

private theorem factsBucket_contains (ex : List Fact) (φ : Fact) :
    (((factsBucket ex).find? φ.off).getD []).contains φ = ex.contains φ := by
  unfold factsBucket
  rw [Steps.NatMap.any_find?_mergeAllWith (· ++ ·) (fun o => (o.getD []).contains φ) rfl
    (fun a b => List.contains_append)]
  exact factsBucketChunks_contains 64 ex φ

/-- Fast `fs.all ex.contains`: O(n) exact-equality fast path, linear scan for `ex.length ≤ 64`,
    offset-bucketed `NatMap` otherwise. -/
def factsSubOf (fs ex : List Fact) : Bool :=
  if fs == ex then true
  else if ex.length ≤ 64 then fs.all ex.contains
  else
    let bm := factsBucket ex
    fs.all fun φ => ((bm.find? φ.off).getD []).contains φ

theorem factsSubOf_eq (fs ex : List Fact) : factsSubOf fs ex = fs.all ex.contains := by
  unfold factsSubOf
  split
  · next heq =>
    have hfe : fs = ex := eq_of_beq heq
    subst hfe
    symm
    exact List.all_eq_true.mpr fun φ hφ => List.contains_iff_mem.mpr hφ
  · split
    · rfl
    · simp only [factsBucket_contains]

/-- Fast list intersection of fact lists with O(n) exact-equality fast path and `factsBucket` for large `ex`. -/
def factsInter (fs ex : List Fact) : List Fact :=
  if fs == ex then fs
  else if ex.length ≤ 64 then fs.filter ex.contains
  else
    let bm := factsBucket ex
    fs.filter fun φ => ((bm.find? φ.off).getD []).contains φ

/-- Filter `fs` by `Fact.entryOk D T blk` using precomputed `blockTb`, `VarScope` cache `M`, and a
    1-entry cache for `φ.root`. -/
def filterEntryOk (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (M : Steps.NatMap VarScope)
    (blk : HBlock) (fs : List Fact) : List Fact :=
  let tbOpt := blockTb T blk.id
  let noPhis := blk.phis.isEmpty
  go tbOpt noPhis none fs []
where
  go (tbOpt : Option Nat) (noPhis : Bool) : Option (Nat × Bool) → List Fact → List Fact → List Fact
    | _, [], acc => acc.reverse
    | prevR, φ :: rest, acc =>
      let rootOk := match prevR with
        | some (r, ok) => if r == φ.root then ok else inScopeFast D T M blk tbOpt noPhis φ.root
        | none => inScopeFast D T M blk tbOpt noPhis φ.root
      let keep := rootOk && match φ.val with
        | .var x => inScopeFast D T M blk tbOpt noPhis x
        | .imm .. => true
      go tbOpt noPhis (some (φ.root, rootOk)) rest (if keep then φ :: acc else acc)

/-- Precompute `VarScope` for every variable that may appear in a `Fact` of `f` (roots, stored values,
    loaded results), plus whether `f` has any memory store or load at all. -/
def vsMapOfFunc (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (f : HFunc) :
    Steps.NatMap VarScope × Bool :=
  f.blocks.foldl (fun (M, hasMem) b =>
    b.body.foldl (fun (M, hasMem) s =>
      let M := if isRoot s then
          match s.dsts with | [(r, _)] => cacheVar D T M r | _ => M
        else M
      match s.inst with
      | .base (.mstore _ v _) | .objStore _ _ v =>
        let M := match v with | .var x => cacheVar D T M x | .imm .. => M
        (M, true)
      | .base (.mload ..) | .objLoad .. =>
        let M := match s.dsts with | [(y, _)] => cacheVar D T M y | _ => M
        (M, true)
      | _ => (M, hasMem)) (M, hasMem)) (.empty, false)

/-- The claims are inductive (`EntryHint.hintOk`) using precomputed scope and `defMap`, with the private roots `P`. -/
def hintOkM (structs : List (String × List Ty)) (f : HFunc) (dm : Steps.NatMap (Nat × Nat × HStmt))
    (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (P : Steps.NatMap Unit) (R : Entry) : Bool :=
  let vsM := vsMapOfEntry D T R
  EntryHint.hintOkWith (trWith (accessM structs dm) (rootOfM structs dm) (inPriv P))
    (allEntryOk D T vsM) factsSubOf f T.reach R

/-- The claims are inductive (`EntryHint.hintOk`): none at the entry block, each in scope at its block, and each a fact at the
    end of every reachable predecessor, back edges included, with the private roots `P`. -/
def hintOk (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) (R : Entry) : Bool :=
  let S := DomScope.of f
  hintOkM structs f f.defMap S.defs S.dom P R

theorem hintOkM_eq (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) (R : Entry) :
    hintOkM structs f f.defMap (Steps.defsOf f.skel) f.dom P R =
      EntryHint.hintOk (tr structs f P) (Fact.entryOk (Steps.defsOf f.skel) f.dom) f R := by
  unfold hintOkM
  rw [trWith_accessM_eq]
  exact EntryHint.hintOkWith_eq (tr structs f P) (Fact.entryOk (Steps.defsOf f.skel) f.dom)
    (allEntryOk (Steps.defsOf f.skel) f.dom (vsMapOfEntry (Steps.defsOf f.skel) f.dom R))
    factsSubOf
    (fun blk fs => allEntryOk_eq (Steps.defsOf f.skel) f.dom (vsMapOfEntry_valid (Steps.defsOf f.skel) f.dom R) blk fs)
    factsSubOf_eq f R

theorem hintOk_eq (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) (R : Entry) :
    hintOk structs f P R = EntryHint.hintOk (tr structs f P) (Fact.entryOk (Steps.defsOf f.skel) f.dom) f R :=
  hintOkM_eq structs f P R

/-- Fast untrusted claims finder reusing `DomScope`, `acc`, `rt`, and `priv`, skipping analysis if `f` has no memory
    loads or stores and caching per-variable Euler dominance intervals across blocks. -/
def availHintFast (f : HFunc) (S : DomScope) (acc : Operand → Ty → Option (Nat × Nat × Nat))
    (rt : Operand → Option Nat) (priv : Nat → Bool) : Entry :=
  let (vsM, hasMem) := vsMapOfFunc S.defs S.dom f
  if !hasMem then []
  else EntryHint.hintWithFast (trWith acc rt priv) (filterEntryOk S.defs S.dom vsM) factsInter factsSubOf f S.dom.reach

/-- The checker's claims for the entry of each block of `f`, with the private roots `P` (untrusted: `hintOk` checks them). -/
def availHint (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) : Entry :=
  let S := DomScope.of f
  let dm := f.defMap
  availHintFast f S (accessM structs dm) (rootOfM structs dm) (inPriv P)

/-! ## The forwardable loads from the claims -/

/-- `fwdOf` reusing a precomputed `f.defMap`, with the private roots `P`. -/
def fwdOfWith (structs : List (String × List Ty)) (dm : Steps.NatMap (Nat × Nat × HStmt))
    (f : HFunc) (P : Steps.NatMap Unit) (X : List (Nat × Nat)) (R : Entry) (rm : Nat → Bool) : List (Nat × Operand) :=
  let rmM := Steps.NatMap.ofList R
  f.blocks.flatMap fun b => scanBodyM structs dm P X rm ((rmM.find? b.id).getD []) b.body

/-- The forwardable loads of a function that `rm` names, with the private roots `P` and the field values `X` proposes: each block
    from the facts claimed at its entry. -/
def fwdOf (structs : List (String × List Ty)) (f : HFunc) (P : Steps.NatMap Unit) (X : List (Nat × Nat)) (R : Entry)
    (rm : Nat → Bool) : List (Nat × Operand) :=
  fwdOfWith structs f.defMap f P X R rm

end Fe.Sonatina.Cfg.MemAvail
