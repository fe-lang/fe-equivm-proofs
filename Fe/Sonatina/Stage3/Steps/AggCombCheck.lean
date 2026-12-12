import Fe.Sonatina.Stage3.Steps.AggEnumCheck

/-!
# Lightweight `AggComb` checker definitions

Pure executable definitions and map-equivalence lemmas for `AggComb` and `AggSplit.checkBoth` /
`checkUpdate` (zero dependency on `H.Sem`, `EVMLean`, or `Mathlib`).
-/

namespace Fe.Sonatina.Stage3.Place.AggComb

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AggAlias (srcOf makesOf extractOf lost resolve)
open Fe.Sonatina.Stage3.Place.AggSplit (Sp seedL seedsOf addNew isAgg)

/-! ## AC-CONST: the extracts the output loads -/

/-- The loads of `f₂` through a value: `v ↦ const.load T p`. -/
def loadsOf (f : HFunc) : List (Nat × HInst) :=
  f.blocks.flatMap fun b => b.body.filterMap fun s => match s.dsts, s.inst with
    | [(v, _)], .constLoad T (.var p) => some (v, .constLoad T (.var p))
    | _, _ => none

/-- `v = extract_value w j` whose result `Ld` loads: the load, at the extract's results. -/
def cRw (Ld : List (Nat × HInst)) (s : HStmt) : Option HStmt :=
  (extractOf s).bind fun t => (Ld.lookup t.1).map fun i => ⟨s.dsts, i⟩

/-- `g` with the extracts `cRw` rewrites. -/
def rwFunc (Ld : List (Nat × HInst)) (g : HFunc) : HFunc :=
  { g with blocks := g.blocks.map fun b => { b with body := b.body.map fun s => (cRw Ld s).getD s } }

/-- `const.proj` and `const.index`: a reference, or stuck (never `ub`). -/
def projInst : HInst → Bool
  | .constProj .. | .constIndex .. => true
  | _ => false

/-- The projections `f₂` adds: `p ↦ (p = const.proj …)` and `p ↦ (p = const.index …)`, `p` not in `f₁`. -/
def projsOf (f₁ f₂ : HFunc) : List (Nat × HStmt) :=
  let I₁ := f₁.idSet
  f₂.blocks.flatMap fun b => b.body.filterMap fun s => match s.dsts with
    | [(p, _)] => if projInst s.inst && (I₁.find? p).isNone then some (p, s) else none
    | _ => none

/-- A statement, after the projection of `P` it loads when `cRw` rewrites it. -/
def withProj (P : List (Nat × HStmt)) (Ld : List (Nat × HInst)) (s : HStmt) : List HStmt :=
  match cRw Ld s with
  | some ⟨_, .constLoad _ (.var p)⟩ => (P.lookup p).toList ++ [s]
  | _ => [s]

/-- `g` with, before each extract `cRw` rewrites to a load of a projection of `P`, that projection. -/
def addProjs (P : List (Nat × HStmt)) (Ld : List (Nat × HInst)) (g : HFunc) : HFunc :=
  { g with blocks := g.blocks.map fun b => { b with body := b.body.flatMap (withProj P Ld) } }

/-- The statements of one result, by result. -/
def stmtsOf (g : HFunc) : List (Nat × HStmt) :=
  g.blocks.flatMap fun b => b.body.filterMap fun s => match s.dsts with
    | [(v, _)] => some (v, s)
    | _ => none

/-- `const.proj B q [j]`, or `const.index [E; n] q j` with `j < n` (a load past the length is `ub`): `(q, j)`. -/
def projOf (s : HStmt) : Option (Nat × Nat) :=
  match s.inst with
  | .constProj _ (.var q) [.imm bits n] => (Val.nonnegIdx (.int bits n)).map fun j => (q, j)
  | .constIndex (.array _ len) (.var q) (.imm _ n) => if n < len then some (q, n) else none
  | _ => none

/-- `const.load T q`: `q`. -/
def loadOf (s : HStmt) : Option Nat :=
  match s.inst with
  | .constLoad _ (.var q) => some q
  | _ => none

/-- The rewrite of `s`, `v = extract_value w j` at `(b, k)`, to `s'`, `v = const.load T p`, is as the proof reads it: in `g'`
    (`DS` its statements, `D` its definitions, `Tr` its dominator tree) `p` is a projection of `q` at `j`, `w` is the load of the
    same `q`, and `w` is in scope at the point. -/
def rwOk (DS : List (Nat × HStmt)) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree) (b k : Nat) (s s' : HStmt) : Bool :=
  match extractOf s, s'.inst with
  | some (_, w, j), .constLoad _ (.var p) =>
    match (DS.lookup p).bind projOf, (DS.lookup w).bind loadOf with
    | some (q, j'), some q' => j' == j && q' == q && useOk D Tr b k (.var w)
    | _, _ => false
  | _, _ => false

/-- Each rewrite of `g` into `g'` is `rwOk`. -/
def rwsOk (Ld : List (Nat × HInst)) (g g' : HFunc) : Bool :=
  let DS := stmtsOf g'
  let D := Steps.defsOf g'.skel
  let T := g'.dom
  g.blocks.all fun b => b.body.zipIdx.all fun (s, k) => match cRw Ld s with
    | some s' => rwOk DS D T b.id k s s'
    | none => true

/-- `rwsOk` when `Ld` is empty is trivially true. -/
theorem rwsOk_nil (g g' : HFunc) : rwsOk [] g g' = true := by
  unfold rwsOk
  refine List.all_eq_true.mpr fun b _ => List.all_eq_true.mpr fun ⟨s, k⟩ _ => ?_
  simp [cRw]

/-- `rwsOk` using precomputed `stmts` map and `DomScope` (`rwsOkM_eq`). -/
def rwsOkM (Ld : List (Nat × HInst)) (g g' : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) : Bool :=
  if Ld.isEmpty then true
  else
    let DSM : Steps.NatMap HStmt := .ofList (stmtsOf g')
    let LdM : Steps.NatMap HInst := .ofList Ld
    g.blocks.all fun b => b.body.zipIdx.all fun (s, k) =>
      match (extractOf s).bind fun t => (LdM.find? t.1).map fun i => (⟨s.dsts, i⟩ : HStmt) with
      | some s' =>
        match extractOf s, s'.inst with
        | some (_, w, j), .constLoad _ (.var p) =>
          match (DSM.find? p).bind projOf, (DSM.find? w).bind loadOf with
          | some (q, j'), some q' => j' == j && q' == q && useOk D T b.id k (.var w)
          | _, _ => false
        | _, _ => false
      | none => true

theorem rwsOkM_eq (Ld : List (Nat × HInst)) (g g' : HFunc) :
    rwsOkM Ld g g' (Steps.defsOf g'.skel) g'.dom = rwsOk Ld g g' := by
  cases Ld with
  | nil => simp [rwsOkM, rwsOk_nil]
  | cons p ps =>
    unfold rwsOkM rwsOk cRw rwOk
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Steps.NatMap.find?_ofList]

/-! ## AC-ETA: the makes of the fields of an aggregate -/

/-- The extracts of `g`: `(x, u, i)` for `x = extract_value u i`. -/
def extractsOf (g : HFunc) : List (Nat × Nat × Nat) :=
  g.blocks.flatMap fun b => b.body.filterMap extractOf

/-- The aggregate `a` a make's fields are, in order: field `i` is `x_i = extract_value u_i i` (`X`), and each `u_i` is `a` or has the
    alias `.var a` (`srcOf`). -/
def etaOf (X : List (Nat × Nat × Nat)) (L : List (Nat × Operand)) (args : List AggArg) : Option Nat :=
  let src (p : AggArg × Nat) : Option Nat := match p.1 with
    | .op (.var x) => (X.lookup x).bind fun t => if t.2 == p.2 then srcOf L t.1 else none
    | _ => none
  match args.zipIdx.mapM src with
  | some (a :: as) => if as.all (· == a) then some a else none
  | _ => none

/-- `etaOf` using precomputed `NatMap`s for `X` and `L`. -/
def etaOfM (XM : Steps.NatMap (Nat × Nat)) (LM : Steps.NatMap Operand) (args : List AggArg) : Option Nat :=
  let src (p : AggArg × Nat) : Option Nat := match p.1 with
    | .op (.var x) => (XM.find? x).bind fun t => if t.2 == p.2 then AggAlias.srcOfM LM t.1 else none
    | _ => none
  match args.zipIdx.mapM src with
  | some (a :: as) => if as.all (· == a) then some a else none
  | _ => none

/-- The makes of `g` whose result `f₂` no longer has. -/
def lostMakes (g f₂ : HFunc) : List (Nat × List AggArg) :=
  let I₂ := f₂.idSet
  (makesOf g).filter fun m => (I₂.find? m.1).isNone

/-- Rounds of the seeds, `resolve` (class A), `etaOf` and `AggEnum.resolve` until the aliases stop changing. -/
def inferAux (M : List (Nat × List AggArg)) (X : List (Nat × Nat × Nat)) (EM : List (Nat × Nat × List AggArg))
    (ls : List (Nat × Nat × Nat)) (ms : List (Nat × List AggArg)) (es : List HStmt) (seeds : List (Nat × Operand)) :
    Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let L' := seeds ++ (ls.filterMap (resolve M L) ++ ms.filterMap (fun m => (etaOf X L m.2).map fun a => (m.1, .var a)) ++
      es.filterMap (AggEnum.resolve EM L))
    if L' == L then L else inferAux M X EM ls ms es seeds n L'

/-- `inferAux` using precomputed `NatMap`s for `M`, `X`, `EM`, and each round's `L`. -/
def inferAuxM (MM : Steps.NatMap (List AggArg)) (XM : Steps.NatMap (Nat × Nat))
    (EMM : Steps.NatMap (Nat × List AggArg)) (ls : List (Nat × Nat × Nat)) (ms : List (Nat × List AggArg))
    (es : List HStmt) (seeds : List (Nat × Operand)) :
    Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let LM := Steps.NatMap.ofList L
    let L' := seeds ++ (ls.filterMap (AggAlias.resolveM MM LM) ++
      ms.filterMap (fun m => (etaOfM XM LM m.2).map fun a => (m.1, .var a)) ++
      es.filterMap (AggEnum.resolveM EMM LM))
    if L' == L then L else inferAuxM MM XM EMM ls ms es seeds n L'

theorem inferAuxM_seeds (MM : Steps.NatMap (List AggArg)) (XM : Steps.NatMap (Nat × Nat))
    (EMM : Steps.NatMap (Nat × List AggArg)) (ls : List (Nat × Nat × Nat)) (ms : List (Nat × List AggArg))
    (es : List HStmt) (seeds : List (Nat × Operand)) :
    ∀ n L, (∃ rest, L = seeds ++ rest) → ∃ rest, inferAuxM MM XM EMM ls ms es seeds n L = seeds ++ rest
  | 0, _, h => h
  | n + 1, L, h => by
    unfold inferAuxM
    dsimp only
    split
    · exact h
    · exact inferAuxM_seeds MM XM EMM ls ms es seeds n _ ⟨_, rfl⟩

/-- The aliases of a pair: the seeds of the splits, the extracts `f₂` lost (class A), the makes `f₂` lost (η), the enum reads `f₂`
    lost. -/
def aliases (g f₂ : HFunc) (S : List Sp) : List (Nat × Operand) :=
  let ls := lost g f₂
  let ms := lostMakes g f₂
  let es := AggEnum.lostReads g f₂
  let MM := Steps.NatMap.ofList (makesOf g)
  let XM := Steps.NatMap.ofList (extractsOf g)
  let EMM := Steps.NatMap.ofList (AggEnum.makesOf g)
  inferAuxM MM XM EMM ls ms es (seedL S) (ls.length + ms.length + es.length + 2) (seedL S)

/-- `v ↦ .var a` is an η entry the proof can use: `v = agg.make T args` is a statement of `g` at `(b, k)`, `T` a struct or an array
    type; the make has a field (its extract says `a` holds an aggregate); `a` is declared at `T` (so it holds as many fields as the
    make has) and is in scope at the make; each field `i` is `x_i = extract_value u_i i` (`X`), `u_i` the aggregate `a` or with the
    alias `.var a`, in scope at the make.  `Dc` is the declarations of `g`. -/
def etaOk (g : HFunc) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree) (Dc : List (Nat × Ty)) (X : List (Nat × Nat × Nat))
    (L : List (Nat × Operand)) (v : Nat) (o : Operand) : Bool :=
  g.blocks.any fun b => b.body.zipIdx.any fun (s, k) => match s.dsts, s.inst, o with
    | [(v', _)], .aggMake ty args, .var a =>
      v' == v && isAgg ty && !args.isEmpty && decide (Dc.lookup a = some ty) && useOk D Tr b.id k (.var a) &&
        args.zipIdx.all fun (ag, i) => match ag with
          | .op (.var x) => (X.lookup x).any fun t => t.2 == i && srcOf L t.1 == some a && useOk D Tr b.id k (.var t.1)
          | _ => false
    | _, _, _ => false

/-- `etaOk` using precomputed `defMap`, declaration map, extract map, and `L` map (`etaOk_of_M`). -/
def etaOkM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (DcM : Steps.NatMap Ty) (XM : Steps.NatMap (Nat × Nat)) (LM : Steps.NatMap Operand) (v : Nat) (o : Operand) : Bool :=
  match dm.find? v with
  | some (bid, k, s) => match s.dsts, s.inst, o with
    | [(v', _)], .aggMake ty args, .var a =>
      v' == v && isAgg ty && !args.isEmpty && decide (DcM.find? a = some ty) && useOk D Tr bid k (.var a) &&
        args.zipIdx.all fun (ag, i) => match ag with
          | .op (.var x) => (XM.find? x).any fun t => t.2 == i && AggAlias.srcOfM LM t.1 == some a && useOk D Tr bid k (.var t.1)
          | _ => false
    | _, _, _ => false
  | none => false

theorem etaOk_of_M {g : HFunc} {D : Steps.NatMap Steps.Def} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    {v : Nat} {o : Operand}
    (h : etaOkM g.defMap D Tr (Steps.NatMap.ofList (Cfg.declsOf g)) (Steps.NatMap.ofList (extractsOf g))
      (Steps.NatMap.ofList L) v o = true) :
    etaOk g D Tr (Cfg.declsOf g) (extractsOf g) L v o = true := by
  unfold etaOkM at h
  cases hdm : g.defMap.find? v with
  | none => rw [hdm] at h; cases h
  | some q =>
    obtain ⟨bid, k, s⟩ := q
    rw [hdm] at h
    dsimp only at h
    obtain ⟨blk, hbm, hbid, hget, _⟩ := HFunc.defMap_mem hdm
    subst hbid
    unfold etaOk
    refine List.any_eq_true.mpr ⟨blk, hbm, List.any_eq_true.mpr ⟨(s, k), List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩⟩
    rcases s with ⟨ds, inst⟩
    cases ds with
    | nil => cases h
    | cons d ds =>
      cases ds with
      | cons _ _ => cases h
      | nil =>
        cases inst with
        | aggMake ty args =>
          cases o with
          | imm _ _ => cases h
          | var a =>
            simpa only [Steps.NatMap.find?_ofList, AggAlias.srcOfM_eq] using h
        | _ => cases h

/-- The entries of `L` other than the seeds are class A's (`AggAlias.entryOk`), η's (`etaOk`) or enum reads' (`AggEnum.enumOk`). -/
def entriesOk (g : HFunc) (D : Steps.NatMap Steps.Def) (S : List Sp) (L : List (Nat × Operand)) : Bool :=
  let T := g.dom
  let Dc := Cfg.declsOf g
  let M := makesOf g
  let X := extractsOf g
  let EM := AggEnum.makesOf g
  (L.filter fun p => !S.any (·.p == p.1)).all fun p =>
    AggAlias.entryOk g D T M L p.1 p.2 || etaOk g D T Dc X L p.1 p.2 || AggEnum.enumOk g D T EM L p.1 p.2

/-- `entriesOk` using precomputed maps (`entriesOk_of_M`). -/
def entriesOkM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree)
    (DcM : Steps.NatMap Ty) (MM : Steps.NatMap (List AggArg)) (XM : Steps.NatMap (Nat × Nat))
    (EMM : Steps.NatMap (Nat × List AggArg)) (LM : Steps.NatMap Operand) (S : List Sp) (L : List (Nat × Operand)) : Bool :=
  let SMap : Steps.NatMap Unit := .ofList (S.map fun sd => (sd.p, ()))
  L.all fun p =>
    (SMap.find? p.1).isSome ||
      AggAlias.entryOkM dm D T MM LM p.1 p.2 || etaOkM dm D T DcM XM LM p.1 p.2 || AggEnum.enumOkM dm D T EMM LM p.1 p.2

theorem entriesOk_of_M {g : HFunc} {D : Steps.NatMap Steps.Def} {S : List Sp} {L : List (Nat × Operand)}
    (h : entriesOkM g.defMap D g.dom (Steps.NatMap.ofList (Cfg.declsOf g)) (Steps.NatMap.ofList (makesOf g))
      (Steps.NatMap.ofList (extractsOf g)) (Steps.NatMap.ofList (AggEnum.makesOf g)) (Steps.NatMap.ofList L) S L = true) :
    entriesOk g D S L = true := by
  unfold entriesOkM at h
  unfold entriesOk
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨hpm, hns⟩ := List.mem_filter.mp hp
  have hp' := List.all_eq_true.mp h p hpm
  have hnone : (Steps.NatMap.ofList (S.map fun sd => (sd.p, ()))).find? p.1 = none := by
    rw [Steps.NatMap.find?_ofList]
    cases hlk : (S.map fun sd => (sd.p, ())).lookup p.1 with
    | none => rfl
    | some _ =>
      have hmem := Steps.mem_of_lookup hlk
      obtain ⟨sd, hsd, heq⟩ := List.mem_map.mp hmem
      have h1 : sd.p = p.1 := congrArg Prod.fst heq
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hns
      exact absurd h1 (hns sd hsd)
  simp only [hnone, Option.isSome_none, Bool.false_or, Bool.or_eq_true] at hp' ⊢
  rcases hp' with (h1 | h2) | h3
  · exact Or.inl (Or.inl (AggAlias.entryOk_of_entryOkM h1))
  · exact Or.inl (Or.inr (etaOk_of_M h2))
  · exact Or.inr (AggEnum.enumOk_of_M h3)

/-! ## The check -/

/-- The instructions `g` may add: `AddFresh`'s (`agg.make`, `extract_value`) and the constant projections. -/
def combInst (i : HInst) : Bool := AddFresh.freshInst i || projInst i

/-- Check `hPre g'`, reusing `hPre g₃` when `g' = g₃`. -/
def checkPre' (g' g₃ : HFunc) : Bool :=
  decide (g' = g₃) || hPre g'

theorem checkPre'_sound {g' g₃ : HFunc} (hP₃ : hPre g₃ = true) (h : checkPre' g' g₃ = true) : hPre g' = true := by
  simp only [checkPre', Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | h
  · exact hP₃
  · exact h

/-- Check `rwsOk Ld g g'`, short-circuiting when `Ld` is empty and reusing `g₃`'s `DomScope` when `g' = g₃`. -/
def checkRw (Ld : List (Nat × HInst)) (g g' g₃ : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) : Bool :=
  if Ld.isEmpty then true
  else if decide (g' = g₃) then rwsOkM Ld g g₃ D T
  else rwsOkM Ld g g' (Steps.defsOf g'.skel) g'.dom

theorem checkRw_sound {Ld : List (Nat × HInst)} {g g' g₃ : HFunc}
    (h : checkRw Ld g g' g₃ (Steps.defsOf g₃.skel) g₃.dom = true) : rwsOk Ld g g' = true := by
  unfold checkRw at h
  split at h
  · rename_i hemp
    rw [List.isEmpty_iff.mp hemp]
    exact rwsOk_nil g g'
  · split at h
    · rename_i heq
      have heq' : g' = g₃ := of_decide_eq_true heq
      rw [heq']
      rwa [rwsOkM_eq] at h
    · rwa [rwsOkM_eq] at h

def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  let pl := AggSplit.planOf f₁ f₂
  let S := pl.seeds
  if !decide ((S.map (·.p)).Nodup) then false else
  let Ld := loadsOf f₂
  let g := addProjs (projsOf f₁ f₂) Ld (AggSplit.addNewWith pl f₁ f₂)
  if !AddFresh.addOkWithB combInst f₁ g then false else
  let g' := rwFunc Ld g
  let K := AggEnum.keepOfM f₂.blockMap
  let g₃ := AggEnum.dropFunc K g'
  let Sc₃ := DomScope.of g₃
  if !hPreWith Sc₃.skel Sc₃.dom then false else
  if !checkPre' g' g₃ then false else
  if !checkRw Ld g g' g₃ Sc₃.defs Sc₃.dom then false else
  let DcM := Steps.NatMap.ofList g₃.decls
  if !AggEnum.dropsOkM DcM Sc₃.defs Sc₃.dom K g' then false else
  let L := aliases g₃ f₂ S
  let bm := g₃.blockMap
  let dm := g₃.defMap
  let MM := Steps.NatMap.ofList (makesOf g₃)
  let XM := Steps.NatMap.ofList (extractsOf g₃)
  let EMM := Steps.NatMap.ofList (AggEnum.makesOf g₃)
  let LM := Steps.NatMap.ofList L
  S.all (AggSplit.splitOkM bm Sc₃.defs Sc₃.dom MM LM) && AggSplit.coveredOkM g₃ bm Sc₃.defs Sc₃.dom S &&
    entriesOkM dm Sc₃.defs Sc₃.dom DcM MM XM EMM LM S L &&
    AdceH.checkFuncNoPre structs globals (ImmFold.mapFuncM L g₃) f₂

def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Option String :=
  let S := seedsOf f₁ f₂
  let Ld := loadsOf f₂
  let g := addProjs (projsOf f₁ f₂) Ld (addNew f₁ f₂)
  let g' := rwFunc Ld g
  let K := AggEnum.keepOf f₂
  let g₃ := AggEnum.dropFunc K g'
  let L := aliases g₃ f₂ S
  let D := Steps.defsOf g₃.skel
  if !decide ((S.map (·.p)).Nodup) then some "a phi is split twice"
  else if !AddFresh.addOkWithB combInst f₁ g then
    some "the phis, makes and constant projections the output has are not fresh additions to the input"
  else if !hPre g' then some "the input with the additions and the loads of projections fails hPre"
  else if !rwsOk Ld g g' then
    some "an extract the output loads is not the field of a constant load whose projection at its index the output loads"
  else if !hPre g₃ then some "the input without the asserts the output lacks fails hPre"
  else if !AggEnum.dropsOk K g' then
    some "an enum.assert_variant the output lacks is not of a value declared at an enum, in scope"
  else if !S.all (AggSplit.splitOk g₃ D g₃.dom (makesOf g₃) L) then
    some "an aggregate phi lost is not split into field phis over the makes of its incoming values"
  else if !AggSplit.coveredOk g₃ D S then some "the rebuilt make does not dominate a read of the phi it replaces"
  else if !entriesOk g₃ D S L then
    some "a value the output lost is not the extract of a field of an agg.make, a make of the fields of an aggregate in order, \
      or a read of an enum.make, in scope"
  else AdceH.whyFunc structs globals (mapFunc L g₃) f₂

end Fe.Sonatina.Stage3.Place.AggComb

namespace Fe.Sonatina.Stage3.Place.AggSplit

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## As a step -/

/-- A pair is accepted by class A alone (`AggAlias`), with phi splits (`AggSplit`), or with η and constant projections as well
    (`AggComb`). -/
def checkBoth (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  AggAlias.checkFunc structs globals f₁ f₂ || AggComb.checkFunc structs globals f₁ f₂ || checkFunc structs globals f₁ f₂

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its aliases substituted (and phis split). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkBoth S'.module.structs S'.module.globals f f'

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.AggSplit
