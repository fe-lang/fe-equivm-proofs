import Fe.Sonatina.Stage3.Steps.AggSplit
import Fe.Sonatina.Stage3.Steps.SccpAlias
import Fe.Sonatina.Stage3.Steps.ConstPath
import Fe.Sonatina.Stage3.Steps.AggEnum

/-!
# η, constant projections and enum reads of `aggregate_combine` (`s4/passes`, AC-ETA, AC-CONST, AC-ENUM)

Besides the field reads of class A (`AggAlias`) and the phi splits of class B (`AggSplit`), `aggregate_combine`

* replaces a make of the fields of an aggregate, in order, `v = agg.make T (extract_value a 0) … (extract_value a (n−1))`, by `a`
  (**η**, AC-ETA): the uses of `v` read `a`.  Each field may read `a` through an alias (an extract of a split phi, say);
* rewrites an extract of a constant load, `v = extract_value w j` with `w = const.load q`, to a load of a projection,
  `p = const.proj q j; v = const.load p` (**AC-CONST**), keeping the result's name;
* folds the reads of an enum made in the function (`enum.tag`, `enum.is_variant`, `enum.extract`) and removes its
  `enum.assert_variant`s (**AC-ENUM**, `AggEnum`).

`checkFunc f₁ f₂` takes five hops, in the order `f₂ ⊑ mapFunc L g₃ ⊑ g₃ ⊑ g' ⊑ g ⊑ f₁`:

* `g` is `f₁` with the phis and the makes of the splits (`AggSplit.addNew`) and with the projections `f₂` adds, each before the
  extract it feeds (`addProjs`): fresh additions that are never `ub` (`AddFresh`; `const.proj` and `const.index` give a reference
  or are stuck);
* `g'` is `g` with each extract whose result `f₂` loads rewritten to `f₂`'s load (`rwFunc`, the hop of AC-CONST): where `g'` reads
  `p`, the projection of `q` at `j`, and `w` holds the load of `q` (`rwOk`), the load of `p` gives field `j` of `w`, the value the
  extract gives, and it is never `ub` (an index of `const.index` past the length is refused);
* `g₃` is `g'` without the asserts the output lacks (`AggEnum.dropFunc`): each is of a value declared at an enum, so it gives
  nothing or the input is `ub` there (`AggEnum.dropSim`);
* `mapFunc L g₃` has the aliases substituted: the splits' seeds, class A's field reads, η's `v ↦ a` (`AliasGen`; `a` holds an
  aggregate of exactly the make's fields, as `a` is declared at the make's type), and the enum reads' tags, variant tests and
  fields (`AggEnum.hid_enum`);
* `f₂` is `mapFunc L g₃` without the dead statements (`AdceH`).

`checkFunc_sound` composes the five: `AddFresh.addOkWithB_sound` (`pure_of_combInst`), `rwSim` (`load_proj`: where the extract gives
a value, the load of the projection gives the same, and it is never `ub`), `AggEnum.dropSim`, `aliasSim` (`AliasGen` with
`AggSplit`'s client, the definitions of the extracts and of the enum makes and the declared types: `hid_eta`, `AggEnum.hid_enum`)
and `AdceH.checkFunc_sound`.  The checker of the step kind,
`AggSplit.checkBoth`, takes a pair from `AggAlias`, `AggSplit` or this check; it is at the end of this file, below all three.
-/

namespace Fe.Sonatina.Stage3.Place.AggComb

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AggAlias (srcOf makesOf extractOf lost resolve)
open Fe.Sonatina.Stage3.Place.AggSplit (Sp seedL seedsOf addNew isAgg)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)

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
  let I₁ := idSet f₁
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
  let I₂ := idSet f₂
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
    AdceH.checkFuncWithDom structs globals Sc₃.dom (ImmFold.mapFuncM L g₃) f₂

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

/-! ## The value of a load of a projection -/

/-- An initializer's value is the same at one more level of nesting. -/
theorem ginitToVal_succ (structs : List (String × List Ty)) (n : Nat) :
    ∀ (t : Ty) (i : GInit) (v : H.Val), ginitToVal structs n t i = some v → ginitToVal structs (n + 1) t i = some v := by
  induction n with
  | zero =>
    intro t i v h
    cases t <;> cases i <;> simp_all [ginitToVal]
  | succ n ih =>
    intro t i v h
    cases t with
    | array elem len =>
      cases i with
      | array items =>
        simp only [ginitToVal] at h ⊢
        split at h
        · next hl =>
          rw [ite_eq_left hl]
          cases hm : items.mapM (ginitToVal structs n elem) with
          | none => simp [hm] at h
          | some vs =>
            rw [ConstData.mapM_mono _ _ items (fun a _ b hb => ih elem a b hb) vs hm]
            simpa [hm] using h
        · cases h
      | _ => simp [ginitToVal] at h
    | struct name =>
      cases i with
      | struct fields =>
        simp only [ginitToVal] at h ⊢
        cases hl : structs.lookup name with
        | none => simp [hl] at h
        | some ftys =>
          simp only [hl, Option.bind_eq_bind, Option.bind_some] at h ⊢
          split at h
          · next hlen =>
            rw [ite_eq_left hlen]
            cases hm : (ftys.zip fields).mapM (fun x => match x with | (t, g) => ginitToVal structs n t g) with
            | none => simp [hm] at h
            | some vs =>
              rw [ConstData.mapM_mono _ _ _ (fun p _ b hb => by obtain ⟨t, g⟩ := p; exact ih t g b hb) vs hm]
              simpa [hm] using h
          · cases h
      | _ => simp [ginitToVal] at h
    | _ => cases i <;> simp_all [ginitToVal]

/-- The field `j` of the value of an initializer is the value of the initializer the path `[j]` reaches, at one level less. -/
theorem ginitToVal_field {structs : List (String × List Ty)} {n : Nat} {T fty : Ty} {init finit : GInit} {V : H.Val} {j : Nat}
    (hV : ginitToVal structs (n + 1) T init = some V) (hp : evalConstPath structs T init [j] = .ok fty finit) :
    ∃ vs u, V = .agg vs ∧ vs[j]? = some u ∧ ginitToVal structs n fty finit = some u := by
  cases T with
  | struct name =>
    cases init with
    | struct fields =>
      simp only [evalConstPath] at hp
      cases hl : structs.lookup name with
      | none => simp [hl] at hp
      | some ftys =>
        simp only [hl] at hp
        cases hf : ftys[j]? with
        | none => simp [hf] at hp
        | some fty' =>
          cases hi : fields[j]? with
          | none => simp [hf, hi] at hp
          | some finit' =>
            simp [hf, hi] at hp
            obtain ⟨rfl, rfl⟩ := hp
            simp only [ginitToVal, hl, Option.bind_eq_bind, Option.bind_some] at hV
            split at hV
            · cases hm : (ftys.zip fields).mapM (fun x => match x with | (t, g) => ginitToVal structs n t g) with
              | none => simp [hm] at hV
              | some vs =>
                simp [hm] at hV
                subst hV
                have hz : (ftys.zip fields)[j]? = some (fty', finit') := by simp [List.getElem?_zip_eq_some, hf, hi]
                obtain ⟨u, hu, hg⟩ := AggAlias.mapM_getElem? _ hm hz
                exact ⟨vs, u, rfl, hu, hg⟩
            · cases hV
    | _ => simp [evalConstPath] at hp
  | array elem len =>
    cases init with
    | array items =>
      simp only [evalConstPath] at hp
      split at hp
      · cases hp
      · split at hp
        · next hj =>
          simp only [CPathRes.ok.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          simp only [ginitToVal] at hV
          split at hV
          · cases hm : items.mapM (ginitToVal structs n elem) with
            | none => simp [hm] at hV
            | some vs =>
              simp [hm] at hV
              subst hV
              obtain ⟨u, hu, hg⟩ := AggAlias.mapM_getElem? _ hm (List.getElem?_eq_getElem hj)
              exact ⟨vs, u, rfl, hu, hg⟩
          · cases hV
        · cases hp
    | _ => simp [evalConstPath] at hp
  | _ => cases init <;> simp [evalConstPath] at hp

/-- A path `[j]` past the end is only an array's, at an index at or past its length. -/
theorem evalConstPath_one_oob {structs : List (String × List Ty)} {n : Nat} {T : Ty} {init : GInit} {V : H.Val} {j : Nat}
    (hV : ginitToVal structs (n + 1) T init = some V) (hp : evalConstPath structs T init [j] = .oob) :
    ∃ elem len, T = .array elem len ∧ len ≤ j := by
  cases T with
  | struct name =>
    cases init with
    | struct fields =>
      simp only [evalConstPath] at hp
      cases hl : structs.lookup name with
      | none => simp [hl] at hp
      | some ftys =>
        simp only [hl] at hp
        split at hp
        · simp at hp
        · cases hp
    | _ => simp [evalConstPath] at hp
  | array elem len =>
    cases init with
    | array items =>
      simp only [evalConstPath] at hp
      split at hp
      · cases hp
      · next hne =>
        split at hp
        · simp at hp
        · next hj =>
          refine ⟨elem, len, rfl, ?_⟩
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
          omega
    | _ => simp [evalConstPath] at hp
  | _ => cases init <;> simp [evalConstPath] at hp

/-! ## The definitions of the constant loads and projections -/

/-- The value of `const.proj B q [j]` and of `const.index [E; n] q j` (`j` an immediate) and of `const.load T q` at an environment, as
    `H.stepInst` gives it (`none` where it is stuck or `ub`, and for any other instruction).  It reads no state. -/
def constVal (c : H.Ctx) (e : HEnv) : HInst → Option H.Val
  | .constProj B (.var q) [.imm bits n] =>
    match e[q]?, H.Val.nonnegIdx (.int bits n) with
    | some (.cref vty g path), some k =>
      if vty == B then (H.constProjTy c.structs B [k]).map fun fty => .cref fty g (path ++ [k]) else none
    | _, _ => none
  | .constIndex (.array elem len) (.var q) (.imm _ n) =>
    match e[q]? with
    | some (.cref vty g path) => if vty == .array elem len then some (.cref elem g (path ++ [n])) else none
    | _ => none
  | .constLoad T (.var q) =>
    match e[q]? with
    | some (.cref vty g path) =>
      if vty == T && Ty.constData c.structs H.sizeFuel T then
        match c.global? g with
        | some gl => match H.evalConstPath c.structs gl.ty gl.init path with
          | .ok leafTy leafInit => if leafTy == T then H.ginitToVal c.structs H.sizeFuel leafTy leafInit else none
          | _ => none
        | none => none
      else none
    | _ => none
  | _ => none

/-- The statements `constVal` speaks of: one result. -/
def constSupp (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [_], .constProj _ (.var _) [.imm _ _] | [_], .constIndex (.array _ _) (.var _) (.imm _ _) | [_], .constLoad _ (.var _) => true
  | _, _ => false

theorem constSupp_cases {s : HStmt} (h : constSupp s = true) :
    (∃ t ty, s.dsts = [(t, ty)]) ∧
      ((∃ B q bits n, s.inst = .constProj B (.var q) [.imm bits n]) ∨
        (∃ elem len q bits n, s.inst = .constIndex (.array elem len) (.var q) (.imm bits n)) ∨
        ∃ T q, s.inst = .constLoad T (.var q)) := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨t, ty⟩, _ | ⟨d₂, ds⟩⟩
  · simp [constSupp] at h
  · refine ⟨⟨t, ty, rfl⟩, ?_⟩
    simp only [constSupp] at h
    split at h <;> simp_all
  · simp [constSupp] at h

/-- `projOf`: a projection at an immediate index, or an element of an array within its length. -/
theorem projOf_cases {s : HStmt} {q j : Nat} (h : projOf s = some (q, j)) :
    (∃ B bits n, s.inst = .constProj B (.var q) [.imm bits n] ∧ H.Val.nonnegIdx (.int bits n) = some j) ∨
      ∃ elem len bits, s.inst = .constIndex (.array elem len) (.var q) (.imm bits j) ∧ j < len := by
  rcases s with ⟨ds, i⟩
  simp only [projOf] at h
  split at h
  · rename_i B q' bits n
    cases hk : H.Val.nonnegIdx (.int bits n) with
    | none => simp [hk] at h
    | some k =>
      simp only [hk, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨B, bits, n, rfl, hk⟩
  · rename_i elem len q' bits n
    split at h
    · next hn =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨elem, len, bits, rfl, hn⟩
    · cases h
  · cases h

/-- `const.load T q` that gives values: the reference `q` holds, its global's initializer at the path, and the value. -/
theorem stepInst_constLoad_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {T : Ty} {o : Operand}
    {vals : List H.Val} (h : H.stepInst c I e st (.constLoad T o) = .ok vals st₁) :
    ∃ g path gl init v, H.evalOp e o = some (.cref T g path) ∧ Ty.constData c.structs H.sizeFuel T = true ∧
      c.global? g = some gl ∧ H.evalConstPath c.structs gl.ty gl.init path = .ok T init ∧
      H.ginitToVal c.structs H.sizeFuel T init = some v ∧ vals = [v] ∧ st₁ = st := by
  simp only [H.stepInst] at h
  split at h
  · next vty g path ho =>
    split at h
    · cases h
    · next hvty =>
      split at h
      · cases h
      · next hcd =>
        split at h
        · next gl hgl =>
          split at h
          · cases h
          · cases h
          · next leafTy leafInit hpath =>
            split at h
            · next hlt =>
              split at h
              · next v hv =>
                cases h
                have h1 : vty = T := by simpa using hvty
                have h2 : leafTy = T := by simpa using hlt
                subst h1 h2
                exact ⟨g, path, gl, leafInit, v, ho, by simpa using hcd, hgl, hpath, hv, rfl, rfl⟩
              · cases h
            · cases h
        · cases h
  · cases h

/-- `const.load T q` never exits, and it is `ub` only at a path past the end of an array. -/
theorem stepInst_constLoad_halt {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {T : Ty} {o : Operand} :
    (∀ x, H.stepInst c I e st (.constLoad T o) ≠ .exit x) ∧
      (H.stepInst c I e st (.constLoad T o) = .ub → ∃ vty g path gl, H.evalOp e o = some (.cref vty g path) ∧
        c.global? g = some gl ∧ H.evalConstPath c.structs gl.ty gl.init path = .oob) := by
  refine ⟨fun x h => ?_, fun h => ?_⟩ <;>
  · simp only [H.stepInst] at h
    split at h
    · next vty g path ho =>
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · next gl hgl =>
            split at h
            · next hpath => first | (cases h; done) | exact ⟨vty, g, path, gl, ho, hgl, hpath⟩
            · cases h
            · split at h
              · split at h <;> cases h
              · cases h
          · cases h
    · cases h

/-- The definition fact of the constant loads and projections. -/
def constSpec (c : H.Ctx) : DefSpec c where
  supp := constSupp
  val s e _ := constVal c e s.inst
  Q _ := True
  single h := (constSupp_cases h).1
  run {I e st st' s vals} h _ hs := by
    obtain ⟨-, hc⟩ := constSupp_cases h
    cases hs with
    | ok hi =>
      rcases hc with ⟨B, q, bits, n, hsi⟩ | ⟨elem, len, q, bits, n, hsi⟩ | ⟨T, q, hsi⟩
      · rw [hsi] at hi ⊢
        obtain ⟨vty, g, path, is, ks, fty, hb, his, hks, -, hvty, hfty, rfl, -⟩ := FoldRules.stepInst_constProj_ok hi
        simp only [H.evalOp, List.mapM_cons, List.mapM_nil] at hb his
        cases his
        simp only [List.mapM_cons, List.mapM_nil] at hks
        cases hk : H.Val.nonnegIdx (.int bits n) with
        | none => simp [hk] at hks
        | some k =>
          simp only [hk] at hks
          cases hks
          subst hvty
          exact ⟨_, by simp [constVal, hb, hk, hfty], rfl⟩
      · rw [hsi] at hi ⊢
        obtain ⟨vty, g, path, i, elem', n', hb, hi', hvty, harr, rfl, -⟩ := FoldRules.stepInst_constIndex_ok hi
        simp only [H.evalOp] at hb hi'
        cases hi'
        cases harr
        subst hvty
        exact ⟨_, by simp [constVal, hb, H.State.word, H.Val.word], rfl⟩
      · rw [hsi] at hi ⊢
        obtain ⟨g, path, gl, init, v, hb, hcd, hgl, hpath, hv, rfl, -⟩ := stepInst_constLoad_ok hi
        simp only [H.evalOp] at hb
        exact ⟨v, by simp [constVal, hb, hcd, hgl, hpath, hv], rfl⟩
    | alloca hs' => rcases hc with ⟨_, _, _, _, hsi⟩ | ⟨_, _, _, _, _, hsi⟩ | ⟨_, _, hsi⟩ <;> rw [hsi] at hs' <;> cases hs'
    | objAlloc hs' => rcases hc with ⟨_, _, _, _, hsi⟩ | ⟨_, _, _, _, _, hsi⟩ | ⟨_, _, hsi⟩ <;> rw [hsi] at hs' <;> cases hs'
    | malloc hs' => rcases hc with ⟨_, _, _, _, hsi⟩ | ⟨_, _, _, _, _, hsi⟩ | ⟨_, _, hsi⟩ <;> rw [hsi] at hs' <;> cases hs'
  agree {s e e' _} h hn := by
    obtain ⟨-, hc⟩ := constSupp_cases h
    rcases hc with ⟨B, q, bits, n, hsi⟩ | ⟨elem, len, q, bits, n, hsi⟩ | ⟨T, q, hsi⟩ <;>
    · have hq : e'[q]? = e[q]? := hn (.var q) (by simp [hsi, HInst.ops]) q (by simp [Operand.ids])
      simp only [hsi, constVal, hq]
  stab _ _ _ := rfl

/-! ## The rewrite: a load of a projection gives the field the extract gives -/

/-- Where `w` holds the load of `q` at `T` and `p` the projection `sp` of `q` at `j`, the load of `p` at any type is never `ub` and never
    exits, and when it gives values the extract of field `j` of `w` gives the same, in the same state. -/
theorem load_proj {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {T T' : Ty} {q p w j : Nat} {sp : HStmt}
    {ww wp : H.Val} (hw : e[w]? = some ww) (hwv : constVal c e (.constLoad T (.var q)) = some ww)
    (hp : e[p]? = some wp) (hpv : constVal c e sp.inst = some wp) (hproj : projOf sp = some (q, j)) :
    H.stepInst c I e st (.constLoad T' (.var p)) ≠ .ub ∧ (∀ x, H.stepInst c I e st (.constLoad T' (.var p)) ≠ .exit x) ∧
      ∀ vs st₁, H.stepInst c I e st (.constLoad T' (.var p)) = .ok vs st₁ →
        H.stepInst c I e st (.extractConst (.var w) j) = .ok vs st₁ := by
  -- the load of `q`
  have hL : ∃ g path gl init, e[q]? = some (.cref T g path) ∧ c.global? g = some gl ∧
      H.evalConstPath c.structs gl.ty gl.init path = .ok T init ∧ H.ginitToVal c.structs H.sizeFuel T init = some ww := by
    simp only [constVal] at hwv
    split at hwv
    · next vty g path hq =>
      split at hwv
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, -⟩ := hc
        split at hwv
        · next gl hgl =>
          split at hwv
          · next leafTy leafInit hpath =>
            split at hwv
            · next hlt =>
              have : leafTy = vty := by simpa using hlt
              subst this
              exact ⟨g, path, gl, leafInit, hq, hgl, hpath, hwv⟩
            · cases hwv
          · cases hwv
        · cases hwv
      · cases hwv
    · cases hwv
  obtain ⟨g, path, gl, init, hq, hgl, hpath, hww⟩ := hL
  -- the projection: a reference to the part `[j]`, which is no index past the end of an array
  have hP : ∃ fty, wp = .cref fty g (path ++ [j]) ∧ ∀ elem len, T = .array elem len → j < len := by
    rcases projOf_cases hproj with ⟨B, bits, n, hsi, hk⟩ | ⟨elem, len, bits, hsi, hn⟩
    · simp only [hsi, constVal, hq, hk] at hpv
      split at hpv
      · next hvty =>
        have hB : T = B := by simpa using hvty
        subst hB
        cases hf : H.constProjTy c.structs T [j] with
        | none => simp [hf] at hpv
        | some fty =>
          simp only [hf, Option.map_some, Option.some.injEq] at hpv
          refine ⟨fty, hpv.symm, fun elem len hT => ?_⟩
          subst hT
          simp [H.constProjTy] at hf
      · cases hpv
    · simp only [hsi, constVal, hq] at hpv
      split at hpv
      · next hvty =>
        have hT : T = .array elem len := by simpa using hvty
        cases hpv
        refine ⟨elem, rfl, fun elem' len' hT' => ?_⟩
        rw [hT] at hT'
        cases hT'
        exact hn
      · cases hpv
  obtain ⟨fty, rfl, hlen⟩ := hP
  have hpath' : H.evalConstPath c.structs gl.ty gl.init (path ++ [j]) = H.evalConstPath c.structs T init [j] := by
    rw [ConstData.evalConstPath_append, hpath]
    rfl
  have hfuel : H.sizeFuel = 63 + 1 := rfl
  refine ⟨fun h => ?_, fun x h => (stepInst_constLoad_halt.1 x h), fun vs st₁ h => ?_⟩
  · obtain ⟨vty, g', path', gl', ho, hgl', hoob⟩ := stepInst_constLoad_halt.2 h
    simp only [H.evalOp, hp, Option.some.injEq, H.Val.cref.injEq] at ho
    obtain ⟨-, rfl, rfl⟩ := ho
    rw [hgl] at hgl'
    cases hgl'
    rw [hpath'] at hoob
    rw [hfuel] at hww
    obtain ⟨elem, len, hT, hle⟩ := evalConstPath_one_oob hww hoob
    exact absurd (hlen elem len hT) (by omega)
  · obtain ⟨g', path', gl', init', v, ho, -, hgl', hpath'', hv, rfl, rfl⟩ := stepInst_constLoad_ok h
    simp only [H.evalOp, hp, Option.some.injEq, H.Val.cref.injEq] at ho
    obtain ⟨-, rfl, rfl⟩ := ho
    rw [hgl] at hgl'
    cases hgl'
    rw [hpath'] at hpath''
    rw [hfuel] at hww
    obtain ⟨vs, u, rfl, hu, hg⟩ := ginitToVal_field hww hpath''
    have hv' := ginitToVal_succ c.structs 63 _ _ _ hg
    rw [← hfuel, hv] at hv'
    cases hv'
    simp [H.stepInst, H.evalOp, hw, hu]

/-! ## The rewrite as a simulation -/

/-- A block with the rewrites of `cRw`. -/
def rwBlk (Ld : List (Nat × HInst)) (b : HBlock) : HBlock := { b with body := b.body.map fun s => (cRw Ld s).getD s }

theorem block?_rwFunc (Ld : List (Nat × HInst)) (g : HFunc) (b : Nat) :
    (rwFunc Ld g).block? b = (g.block? b).map (rwBlk Ld) := by
  simp only [HFunc.block?, rwFunc, List.find?_map]
  rfl

theorem cRw_eq {Ld : List (Nat × HInst)} {s s' : HStmt} (h : cRw Ld s = some s') :
    ∃ v w j i, extractOf s = some (v, w, j) ∧ Ld.lookup v = some i ∧ s' = ⟨s.dsts, i⟩ := by
  unfold cRw at h
  cases hx : extractOf s with
  | none => simp [hx] at h
  | some t =>
    obtain ⟨v, w, j⟩ := t
    cases hl : Ld.lookup v with
    | none => simp [hx, hl] at h
    | some i =>
      simp only [hx, hl, Option.bind_some, Option.map_some, Option.some.injEq] at h
      exact ⟨v, w, j, i, rfl, hl, h.symm⟩

theorem loadOf_cases {s : HStmt} {q : Nat} (h : loadOf s = some q) : ∃ T, s.inst = .constLoad T (.var q) := by
  rcases s with ⟨ds, i⟩
  simp only [loadOf] at h
  split at h
  · rename_i T q'
    cases h
    exact ⟨T, rfl⟩
  · cases h

theorem stmtsOf_lookup {g : HFunc} (hP : hPre g = true) {v : Nat} {s : HStmt} (h : (stmtsOf g).lookup v = some s) :
    ∃ (blk : HBlock) (k : Nat) (ty : Ty), g.block? blk.id = some blk ∧ blk.body[k]? = some s ∧ s.dsts = [(v, ty)] := by
  have hm := Steps.mem_of_lookup h
  simp only [stmtsOf, List.mem_flatMap, List.mem_filterMap] at hm
  obtain ⟨blk, hblk, s', hs', hm'⟩ := hm
  split at hm'
  · rename_i v' ty hd
    simp only [Option.some.injEq, Prod.mk.injEq] at hm'
    obtain ⟨rfl, rfl⟩ := hm'
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs'
    exact ⟨blk, k, ty, hblock?_of_mem hP hblk, hk, hd⟩
  · cases hm'

theorem rwOk_spec {DS : List (Nat × HStmt)} {D : Steps.NatMap Steps.Def} {Tr : Steps.DomTree} {b k : Nat} {s s' : HStmt}
    (h : rwOk DS D Tr b k s s' = true) :
    ∃ v w j T' p q sp sw, extractOf s = some (v, w, j) ∧ s'.inst = .constLoad T' (.var p) ∧ DS.lookup p = some sp ∧
      projOf sp = some (q, j) ∧ DS.lookup w = some sw ∧ loadOf sw = some q ∧ useOk D Tr b k (.var w) = true := by
  unfold rwOk at h
  split at h
  · rename_i v w j T' p hx hi
    split at h
    · rename_i q j' q' hp hw
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, rfl⟩, hu⟩ := h
      obtain ⟨sp, hsp, hpo⟩ := Option.bind_eq_some_iff.mp hp
      obtain ⟨sw, hsw, hlo⟩ := Option.bind_eq_some_iff.mp hw
      exact ⟨v, w, j', T', p, q', sp, sw, hx, hi, hsp, hpo, hsw, hlo, hu⟩
    · cases h
  · cases h

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {Ld : List (Nat × HInst)} {g : HFunc}

/-- The statements of a block of `g` with the rewrites run as the originals, from a point where the definition facts of the constant
    loads and projections of `rwFunc Ld g` hold, and those hold at the end. -/
theorem body_rw {C : CallRel (HLang c I)} (hP : hPre (rwFunc Ld g) = true) (hR : rwsOk Ld g (rwFunc Ld g) = true) {b : Nat}
    {blk : HBlock} (hb : g.block? b = some blk) (hr : ((rwFunc Ld g).dom.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State} {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → (∀ st, DefPoint (constSpec c) (rwFunc Ld g) b k e st) →
      ExecBodyO (HLang c I) C e (l.map fun s => (cRw Ld s).getD s) st o →
      ExecBodyO (HLang c I) C e l st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ → ∀ st, DefPoint (constSpec c) (rwFunc Ld g) b (k + l.length) e₂ st
  | [], k, post, e, st, o, hd, hpt, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h' => by
      obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'
      simpa using hpt⟩
  | s :: rest, k, post, e, st, o, hd, hpt, h => by
    simp only [List.map_cons] at h
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have hb' : (rwFunc Ld g).block? b = some (rwBlk Ld blk) := by rw [block?_rwFunc, hb]; rfl
    have hsk' : (rwBlk Ld blk).body[k]? = some ((cRw Ld s).getD s) := by simp [rwBlk, hsk]
    -- the rest of the block, after the statement bound its results
    have hnext : ∀ {vs : List H.Val} {e₁ : HEnv} {st₁ : H.State}, H.bindVals c.structs e s.dsts vs = some e₁ →
        (∀ st, DefPoint (constSpec c) (rwFunc Ld g) b (k + 1) e₁ st) →
        ExecBodyO (HLang c I) C e₁ (rest.map fun s => (cRw Ld s).getD s) st₁ o →
        ExecBodyO (HLang c I) C e₁ rest st₁ o ∧
          ∀ e₂ st₂, o = .cont e₂ st₂ → ∀ st, DefPoint (constSpec c) (rwFunc Ld g) b (k + (s :: rest).length) e₂ st := by
      intro vs e₁ st₁ hbv hpt₁ hrr
      obtain ⟨hr', hend⟩ := body_rw hP hR hb hr rest hd' hpt₁ hrr
      refine ⟨hr', fun e₂ st₂ h' st' => ?_⟩
      have := hend e₂ st₂ h' st'
      rwa [show k + 1 + rest.length = k + (s :: rest).length by simp; omega] at this
    -- the definition facts after the statement of `rwFunc Ld g`
    have hstep : ∀ {vs : List H.Val} {e₁ : HEnv}, H.bindVals c.structs e ((cRw Ld s).getD s).dsts vs = some e₁ →
        ((constSpec c).supp ((cRw Ld s).getD s) = true → ∀ st, ∃ w, (constSpec c).val ((cRw Ld s).getD s) e st = some w ∧
          vs = [w]) →
        ∀ st, DefPoint (constSpec c) (rwFunc Ld g) b (k + 1) e₁ st :=
      fun hbv hnew st => DefFacts.defPoint_succ hP hb' hr hsk' (hpt st) hbv (fun hsupp => hnew hsupp st)
    cases hrw : cRw Ld s with
    | none =>
      simp only [hrw, Option.getD_none] at h hstep
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
          ⟨g', as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g', as, vs, x, hi, ha, hc, rfl⟩
      · obtain ⟨hr', hend⟩ := hnext hbv (hstep hbv fun hsupp _ => let ⟨w, hw, hv⟩ := (constSpec c).run hsupp trivial hs; ⟨w, hw, hv⟩) hrr
        exact ⟨.step hs hbv hr', hend⟩
      · exact ⟨.halt hs, fun _ _ h' => by cases h'⟩
      · obtain ⟨hr', hend⟩ := hnext hbv (hstep hbv fun hsupp => by
          obtain ⟨-, hc'⟩ := constSupp_cases hsupp
          rcases hc' with ⟨_, _, _, _, hsi⟩ | ⟨_, _, _, _, _, hsi⟩ | ⟨_, _, hsi⟩ <;> rw [hsi] at hi <;> cases hi) hrr
        exact ⟨.call (hSyn_call.mpr hi) ha hc hbv hr', hend⟩
      · exact ⟨.callHalt (hSyn_call.mpr hi) ha hc, fun _ _ h' => by cases h'⟩
    | some s' =>
      simp only [hrw, Option.getD_some] at h hstep hsk'
      obtain ⟨v, w, j, i, hx, -, rfl⟩ := cRw_eq hrw
      -- the check of the rewrite
      have hok : rwOk (stmtsOf (rwFunc Ld g)) (Steps.defsOf (rwFunc Ld g).skel) (rwFunc Ld g).dom b k s ⟨s.dsts, i⟩ = true := by
        have hbm : blk ∈ g.blocks := List.mem_of_find?_eq_some hb
        have hid : blk.id = b := by simpa using List.find?_some hb
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp hR blk hbm) (s, k) (List.mem_zipIdx_iff_getElem?.mpr hsk)
        simp only [hrw] at h1
        rw [← hid]
        exact h1
      obtain ⟨v', w', j', T', p, q, sp, sw, hx', hi, hsp, hpo, hsw, hlo, hu⟩ := rwOk_spec hok
      rw [hx] at hx'
      simp only [Option.some.injEq, Prod.mk.injEq] at hx'
      obtain ⟨rfl, rfl, rfl⟩ := hx'
      simp only at hi
      obtain ⟨tyv, -, hsinst⟩ := AggAlias.extractOf_inst hx
      -- `p` and `w` are in scope at the statement, and hold the values of their definitions
      obtain ⟨blkp, kp, typ, hbp, hkp, hdp⟩ := stmtsOf_lookup hP hsp
      obtain ⟨blkw, kw, tyw, hbw, hkw, hdw⟩ := stmtsOf_lookup hP hsw
      obtain ⟨T, hswi⟩ := loadOf_cases hlo
      have hdomp : DomAt (rwFunc Ld g).skel (rwFunc Ld g).dom b k p :=
        ops_domAt hP hb' hr hsk' (.var p) (by rw [← HInst.ops_eq_args]; simp [hi, HInst.ops]) p rfl
      have hdomw : DomAt (rwFunc Ld g).skel (rwFunc Ld g).dom b k w := AggAlias.useOk_dom hP hu w rfl
      have hsuppp : (constSpec c).supp sp = true := by
        rcases projOf_cases hpo with ⟨B, bits, n, hsi, -⟩ | ⟨elem, len, bits, hsi, -⟩ <;>
          simp [constSpec, constSupp, hdp, hsi]
      have hsuppw : (constSpec c).supp sw = true := by simp [constSpec, constSupp, hdw, hswi]
      obtain ⟨-, wp, hep, hvp⟩ := hpt st blkp.id kp blkp sp hbp hkp hsuppp p (by simp [hdp]) hdomp
      obtain ⟨-, ww, hew, hvw⟩ := hpt st blkw.id kw blkw sw hbw hkw hsuppw w (by simp [hdw]) hdomw
      have hvw' : constVal c e (.constLoad T (.var q)) = some ww := by rw [← hswi]; exact hvw
      obtain ⟨hnub, hnex, hok'⟩ := load_proj (I := I) (st := st) (T' := T') hew hvw' hep hvp hpo
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
          ⟨g', as, vs, rs, st₁, e₁, hi', -⟩ | ⟨g', as, vs, x, hi', -⟩
      · have hs₀ : HStep c I e st s (.ok vs st₁) := by
          cases hs with
          | ok hi'' =>
            simp only [hi] at hi''
            exact .ok (by rw [hsinst]; exact hok' vs st₁ hi'')
          | alloca hs' => simp only [hi] at hs'; cases hs'
          | objAlloc hs' => simp only [hi] at hs'; cases hs'
          | malloc hs' => simp only [hi] at hs'; cases hs'
        obtain ⟨hr', hend⟩ := hnext hbv (hstep hbv fun hsupp _ => let ⟨w, hw, hv⟩ := (constSpec c).run hsupp trivial hs; ⟨w, hw, hv⟩) hrr
        exact ⟨.step hs₀ hbv hr', hend⟩
      · exfalso
        cases hs with
        | exit hi'' => simp only [hi] at hi''; exact hnex _ hi''
        | ub hi'' => simp only [hi] at hi''; exact hnub hi''
        | exhausted hs' => simp only [hi] at hs'; cases hs'
      · simp only [hi] at hi'; cases hi'
      · simp only [hi] at hi'; cases hi'

/-- One block of `rwFunc Ld g` is the block of `g`, from a block state where `BlockInv` and the definition facts hold; the facts
    hold at the next. -/
theorem oneBlock_rw {C : CallRel (HLang c I)} (hP : hPre (rwFunc Ld g) = true) (hR : rwsOk Ld g (rwFunc Ld g) = true)
    {s : (HLang c I).BState} {n : Next (HLang c I)} (hbi : BlockInv (rwFunc Ld g) c.structs s.1 s.2.1 s.2.2.1)
    (hdb : ∀ st, DefBlk (constSpec c) (rwFunc Ld g) s.1 st s.2.1) (h : OneBlock (HLang c I) C (rwFunc Ld g) s n) :
    OneBlock (HLang c I) C g s n ∧ ∀ t, n = .next t → ∀ st, DefBlk (constSpec c) (rwFunc Ld g) t.1 st t.2.1 := by
  obtain ⟨env, prev, id, st⟩ := s
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? (rwFunc Ld g) id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, g.block? id = some b ∧ b' = rwBlk Ld b ∧ (rwFunc Ld g).block? id = some (rwBlk Ld b) ∧
        ExecBodyO (HLang c I) C env₁ b.body st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ → ∀ st, DefPoint (constSpec c) (rwFunc Ld g) id (rwBlk Ld b).body.length e₂ st := by
    intro b' env₁ o hb he hbody
    have hb'' : (rwFunc Ld g).block? id = some b' := hb
    rw [block?_rwFunc] at hb''
    obtain ⟨b, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb''
    have hbr : (rwFunc Ld g).block? id = some (rwBlk Ld b) := by rw [block?_rwFunc, hb₀]; rfl
    have he' : H.enter c.structs env prev (rwBlk Ld b) = some env₁ := by rw [enter_eq c I]; exact he
    obtain ⟨hbody', hend⟩ := body_rw hP hR hb₀ hbi.reach b.body (k := 0) (post := []) (by simp)
      (fun st => DefFacts.defPoint_zero hP hbr hbi (hdb st) he') hbody
    exact ⟨b, hb₀, rfl, hbr, hbody', fun e₂ st₂ h st => by simpa [rwBlk] using hend e₂ st₂ h st⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, hbr, hbody₀, hend⟩ := core hb he hbody
    exact ⟨.goto hb₀ he hbody₀ ht, fun t ht' st' => by
      cases ht'
      exact DefFacts.defPoint_edge hbr (hend _ _ rfl st')⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, -, hbody₀, -⟩ := core hb he hbody
    exact ⟨.ret hb₀ he hbody₀ ht, fun t ht' => by cases ht'⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, -, hbody₀, -⟩ := core hb he hbody
    exact ⟨.halt hb₀ he hbody₀ ht, fun t ht' => by cases ht'⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl, -, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he hbody₀, fun t ht' => by cases ht'⟩

theorem execBlocks_rw {C : CallRel (HLang c I)} (hP : hPre (rwFunc Ld g) = true) (hR : rwsOk Ld g (rwFunc Ld g) = true)
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C (rwFunc Ld g) s o) :
    BlockInv (rwFunc Ld g) c.structs s.1 s.2.1 s.2.2.1 → (∀ st, DefBlk (constSpec c) (rwFunc Ld g) s.1 st s.2.1) →
      ExecBlocksO (HLang c I) C g s o := by
  induction h with
  | next h₁ _ ih =>
    intro hbi hdb
    obtain ⟨h₁', hnext⟩ := oneBlock_rw hP hR hbi hdb h₁
    exact .next h₁' (ih (oneBlock_inv hP hbi h₁) (hnext _ rfl))
  | done h₁ =>
    intro hbi hdb
    exact .done (oneBlock_rw hP hR hbi hdb h₁).1

/-- The extracts of the fields of constant loads made loads of projections: the same behaviour, for any calls. -/
theorem rwSim (hP : hPre (rwFunc Ld g) = true) (hR : rwsOk Ld g (rwFunc Ld g) = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (rwFunc Ld g) g := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (rwFunc Ld g) C C' hC ρ args' args st' st o' ha hs h
  have he' : (g.blocks.map (rwBlk Ld)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, g.blocks.head? = some b ∧ e = rwBlk Ld b := by
    cases hf : g.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  have hp' : H.bindVals c.structs {} (rwFunc Ld g).params args = some env := hp
  exact ⟨og, ⟨b, env, hb, hp, execBlocks_rw hP hR hr (entry_inv hP he hp') (fun _ _ hp0 => by cases hp0)⟩, hog⟩

end sim

/-! ## η: what the check gives -/

/-- `x = extract_value u j`: its value is field `j` of `u`'s aggregate.  It reads no state. -/
def extractSpec (c : H.Ctx) : DefSpec c where
  supp s := (extractOf s).isSome
  val s e _ := (extractOf s).bind fun t => match e[t.2.1]? with
    | some (.agg fs) => fs[t.2.2]?
    | _ => none
  Q _ := True
  single {s} h := by
    obtain ⟨⟨v, u, j⟩, hx⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ty, hd, -⟩ := AggAlias.extractOf_inst hx
    exact ⟨v, ty, hd⟩
  run {I e st st' s vals} h _ hs := by
    obtain ⟨⟨v, u, j⟩, hx⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ty, -, hi⟩ := AggAlias.extractOf_inst hx
    cases hs with
    | ok hi' =>
      rw [hi] at hi'
      obtain ⟨fs, w, hu, hfs, rfl⟩ := AggAlias.stepInst_extract_ok hi'
      exact ⟨w, by simp [hx, hu, hfs], rfl⟩
    | alloca hs' => rw [hi] at hs'; cases hs'
    | objAlloc hs' => rw [hi] at hs'; cases hs'
    | malloc hs' => rw [hi] at hs'; cases hs'
  agree {s e e' _} h hn := by
    obtain ⟨⟨v, u, j⟩, hx⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ty, -, hi⟩ := AggAlias.extractOf_inst hx
    have hu : e'[u]? = e[u]? := hn (.var u) (by simp [hi, HInst.ops]) u (by simp [Operand.ids])
    simp [hx, hu]
  stab _ _ _ := rfl

theorem extractSpec_not_call {c : H.Ctx} {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    (h : (extractSpec c).supp s = true) : False := by
  obtain ⟨⟨v, u, j⟩, hx⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨ty, -, hi⟩ := AggAlias.extractOf_inst hx
  rw [hi] at hsi
  cases hsi

/-- An η entry `v ↦ a`, as `etaOk` reads it: `v = agg.make T args` at `(b, k)`, `T` a struct or an array type, at least one field;
    `a` declared at `T` and in scope at the make; each field `i` the result `x` of `x = extract_value u i`, `u` the aggregate `a` or
    aliased to it, in scope at the make. -/
def EtaEntry (g : HFunc) (L : List (Nat × Operand)) (v : Nat) (o : Operand) : Prop :=
  ∃ (b k : Nat) (blk : HBlock) (ty T : Ty) (args : List AggArg) (a : Nat), g.block? b = some blk ∧
    blk.body[k]? = some ⟨[(v, ty)], .aggMake T args⟩ ∧ o = .var a ∧
    isAgg T = true ∧ args ≠ [] ∧ (Cfg.declsOf g).lookup a = some T ∧ DomAt g.skel g.dom b k a ∧
    ∀ (i : Nat) (ag : AggArg), args[i]? = some ag → ∃ (x u bx : Nat) (blkx : HBlock) (kx : Nat) (sx : HStmt),
      ag = .op (.var x) ∧ g.block? bx = some blkx ∧
      blkx.body[kx]? = some sx ∧ extractOf sx = some (x, u, i) ∧ srcOf L u = some a ∧ DomAt g.skel g.dom b k u

theorem etaEntry_of_etaOk {g : HFunc} (hP : hPre g = true) {L : List (Nat × Operand)} {v : Nat} {o : Operand}
    (h : etaOk g (Steps.defsOf g.skel) g.dom (Cfg.declsOf g) (extractsOf g) L v o = true) : EtaEntry g L v o := by
  obtain ⟨blk, hblk, hk⟩ := List.any_eq_true.mp h
  obtain ⟨⟨s, k⟩, hsk, hm⟩ := List.any_eq_true.mp hk
  have hs : blk.body[k]? = some s := List.mem_zipIdx_iff_getElem?.mp hsk
  rcases s with ⟨ds, i⟩
  simp only at hm
  split at hm
  · rename_i v' ty T args a
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at hm
    obtain ⟨⟨⟨⟨⟨rfl, hT⟩, hne⟩, hdecl⟩, hua⟩, hargs⟩ := hm
    refine ⟨blk.id, k, blk, ty, T, args, a, hblock?_of_mem hP hblk, hs, rfl, hT, hne, hdecl, AggAlias.useOk_dom hP hua a rfl,
      fun i ag hag => ?_⟩
    have h1 := hargs (ag, i) (List.mem_zipIdx_iff_getElem?.mpr hag)
    simp only at h1
    split at h1
    · rename_i x
      cases hX : (extractsOf g).lookup x with
      | none => simp [hX] at h1
      | some t =>
        obtain ⟨u, i'⟩ := t
        simp only [hX, Option.any_some, Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨⟨rfl, hsrc⟩, hu⟩ := h1
        have hm := Steps.mem_of_lookup hX
        simp only [extractsOf, List.mem_flatMap, List.mem_filterMap] at hm
        obtain ⟨blkx, hblkx, sx, hsx, hex⟩ := hm
        obtain ⟨kx, hkx⟩ := List.mem_iff_getElem?.mp hsx
        exact ⟨x, u, blkx.id, blkx, kx, sx, rfl, hblock?_of_mem hP hblkx, hkx, hex, hsrc, AggAlias.useOk_dom hP hu u rfl⟩
    · cases h1
  · cases hm

/-- `agg.make T args` that gives values: the aggregate of its fields' values, which fits `T`. -/
theorem stepInst_aggMake_fits {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st st₁ : H.State} {T : Ty} {args : List AggArg}
    {vs : List H.Val} (h : H.stepInst c I env st (.aggMake T args) = .ok vs st₁) :
    ∃ vals, args.mapM (H.evalAggArg c env) = some vals ∧ vs = [.agg vals] ∧ (H.Val.agg vals).fitsIn c.structs T = true := by
  simp only [H.stepInst] at h
  split at h
  · rename_i vals hvals
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      exact ⟨vals, hvals, rfl, hc.2⟩
    · split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true] at hc
        exact ⟨vals, hvals, rfl, hc.2⟩
      · cases h
  · cases h

/-- A value of a type with fields is an aggregate of as many fields. -/
theorem fits_agg_length {structs : List (String × List Ty)} {V : H.Val} {T : Ty} {tys : List Ty}
    (hT : T.fieldTys structs = some tys) (h : V.fitsIn structs T = true) : ∃ fs, V = .agg fs ∧ fs.length = tys.length := by
  cases V with
  | agg fs =>
    rw [H.Val.fitsIn_agg_of_fieldTys hT] at h
    exact ⟨fs, rfl, (H.fitsEach_spec h).1.symm⟩
  | _ => cases T <;> simp [Ty.fieldTys] at hT <;> simp [H.Val.fitsIn] at h

/-- The make of an η entry gives the aggregate `a` holds: each of its fields is field `i` of `a` (the extracts' definitions and the
    aliases), and `a`, declared at the make's type, has as many fields as the make. -/
theorem hid_eta {c : H.Ctx} {I : ExecutionEnv} {g : HFunc} {L : List (Nat × Operand)} (hP : hPre g = true) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st₁ : H.State} {vals : List H.Val} (hα : AliasGen.AliasPoint g L b k e)
    (hd : DefPoint (extractSpec c) g b k e st) (hF : EnvFits c.structs g e) (hst : HStep c I e st s (.ok vals st₁))
    {v : Nat} {o : Operand} (hE : EtaEntry g L v o) :
    ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v → ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w := by
  intro j hj
  obtain ⟨b₀, k₀, blk₀, ty, T, args, a, hb₀, hs₀, rfl, hT, hne, hdecl, hda, hfld⟩ := hE
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmt hP hb₀ hs₀ (by simp) hb hs (AliasGen.mem_of_idx hj)
  obtain rfl : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => simp at hj
  -- the make gives the aggregate of its fields' values, which fits `T`
  obtain ⟨vs₀, hvs, rfl, hfit⟩ : ∃ vs₀, args.mapM (H.evalAggArg c e) = some vs₀ ∧ vals = [.agg vs₀] ∧
      (H.Val.agg vs₀).fitsIn c.structs T = true := by
    cases hst with
    | ok hi => exact stepInst_aggMake_fits hi
    | alloca hs' => cases hs'
    | objAlloc hs' => cases hs'
    | malloc hs' => cases hs'
  obtain ⟨tys, htys⟩ : ∃ tys, T.fieldTys c.structs = some tys := by
    cases hft : T.fieldTys c.structs with
    | none =>
      rw [H.Val.fitsIn_agg_of_ne_enum (fun n hn => by subst hn; simp [isAgg] at hT), hft] at hfit
      cases hfit
    | some tys => exact ⟨tys, rfl⟩
  -- each field `i` of the make is field `i` of the aggregate `a` holds
  have hfield : ∀ (i : Nat) (ag : AggArg), args[i]? = some ag →
      ∃ (fs : List H.Val) (w : H.Val), e[a]? = some (.agg fs) ∧ fs[i]? = some w ∧ vs₀[i]? = some w := by
    intro i ag hag
    obtain ⟨x, u, bx, blkx, kx, sx, rfl, hbx, hsx, hex, hsrc, hdu⟩ := hfld i _ hag
    have hdx : DomAt g.skel g.dom b k x :=
      ops_domAt hP hb hr hs (.var x) (by
        rw [← HInst.ops_eq_args]
        simp only [HInst.ops, List.mem_filterMap]
        exact ⟨_, List.mem_of_getElem? hag, rfl⟩) x rfl
    obtain ⟨-, wx, hwx, hvx⟩ := hd bx kx blkx sx hbx hsx (by simp [extractSpec, hex]) x
      (by simp [AggAlias.extractOf_dsts hex]) hdx
    simp only [extractSpec, hex, Option.bind_some] at hvx
    cases heu : e[u]? with
    | none => simp [heu] at hvx
    | some U =>
      cases U with
      | agg fs =>
        simp only [heu] at hvx
        have hea : e[a]? = some (.agg fs) := by
          rcases AggAlias.srcOf_cases hsrc with ⟨-, rfl⟩ | hlk
          · exact heu
          · obtain ⟨val, h1, h2⟩ := hα u (.var a) hlk hdu fun y hy => by cases hy; exact hda
            rw [heu] at h1
            cases h1
            simpa [H.evalOp] using h2
        obtain ⟨w', hw', hom⟩ := AggAlias.mapM_getElem? _ hvs hag
        simp only [H.evalAggArg, H.evalOp, hwx, Option.some.injEq] at hom
        subst hom
        exact ⟨fs, _, hea, hvx, hw'⟩
      | _ => simp [heu] at hvx
  -- `a` holds an aggregate of as many fields as `T` has, and so as the make
  obtain ⟨ag₀, hag₀⟩ : ∃ ag₀, args[0]? = some ag₀ := by
    cases args with
    | nil => exact absurd rfl hne
    | cons ag _ => exact ⟨ag, rfl⟩
  obtain ⟨fs, -, hea, -, -⟩ := hfield 0 ag₀ hag₀
  obtain ⟨fs₁, hfs₁, hlen⟩ := fits_agg_length htys (hF a T _ (Steps.mem_of_lookup hdecl) hea)
  obtain ⟨fs₀, hfs₀, hlen₀⟩ := fits_agg_length htys hfit
  have e1 := congrArg List.length (H.Val.agg.inj hfs₁)
  have e0 := congrArg List.length (H.Val.agg.inj hfs₀)
  have hlenA : vs₀.length = args.length := AggSplit.mapM_length hvs
  have heq : vs₀ = fs := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < args.length
    · obtain ⟨fs₂, w, hea₂, hfw, hvw⟩ := hfield i args[i] (List.getElem?_eq_getElem hi)
      rw [hea] at hea₂
      cases hea₂
      rw [hvw, hfw]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  subst heq
  exact ⟨_, rfl, by simpa [H.evalOp] using hea⟩

/-! ## The aliases: the seeds, class A's, η's and the enum reads' -/

/-- The entries of `L`: the seeds of well formed splits, and the others class A's (`AggAlias.Entry`), η's (`EtaEntry`) or enum
    reads' (`AggEnum.EnumEntry`). -/
def Wf (g : HFunc) (L : List (Nat × Operand)) (S : List Sp) : Prop :=
  AggSplit.WfE (fun v o => AggAlias.Entry g L v o ∨ EtaEntry g L v o ∨ AggEnum.EnumEntry g L v o) g L S

theorem inferAux_seeds (M : List (Nat × List AggArg)) (X ls : List (Nat × Nat × Nat)) (EM : List (Nat × Nat × List AggArg))
    (ms : List (Nat × List AggArg)) (es : List HStmt) (seeds : List (Nat × Operand)) :
    ∀ (n : Nat) (L : List (Nat × Operand)), (∃ rest, L = seeds ++ rest) →
      ∃ rest, inferAux M X EM ls ms es seeds n L = seeds ++ rest
  | 0, L, h => h
  | n + 1, L, h => by
    simp only [inferAux]
    split
    · exact h
    · exact inferAux_seeds M X ls EM ms es seeds n _ ⟨_, rfl⟩

theorem aliases_seeds (g f₂ : HFunc) (S : List Sp) : ∃ rest, aliases g f₂ S = seedL S ++ rest :=
  inferAuxM_seeds _ _ _ _ _ _ _ _ _ ⟨[], by simp⟩

/-- The pieces of a check give `Wf`. -/
theorem wf_of_checks {g : HFunc} {L : List (Nat × Operand)} {S : List Sp} (hP : hPre g = true)
    (hS : S.all (AggSplit.splitOk g (Steps.defsOf g.skel) g.dom (makesOf g) L) = true)
    (he : entriesOk g (Steps.defsOf g.skel) S L = true) (hL : ∃ rest, L = seedL S ++ rest) : Wf g L S := by
  refine ⟨fun sd hsd => AggSplit.splitOk_sem hP (List.all_eq_true.mp hS sd hsd), fun v o hl => ?_⟩
  by_cases hv : v ∈ S.map (·.p)
  · obtain ⟨rest, hrest⟩ := hL
    rw [hrest, AggSplit.lookup_append_of_seed hv] at hl
    exact .inl (AggSplit.lookup_seedL hl)
  · refine .inr ⟨hv, ?_⟩
    have hmem : (v, o) ∈ L.filter fun p => !S.any (·.p == p.1) := by
      refine List.mem_filter.mpr ⟨Steps.mem_of_lookup hl, ?_⟩
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      intro sd hsd h
      exact hv (h ▸ List.mem_map_of_mem hsd)
    have h1 := List.all_eq_true.mp he (v, o) hmem
    simp only [Bool.or_eq_true] at h1
    rcases h1 with (h1 | h1) | h1
    · exact .inl (AggAlias.entry_of_entryOk hP h1)
    · exact .inr (.inl (etaEntry_of_etaOk hP h1))
    · exact .inr (.inr (AggEnum.enumEntry_of_enumOk hP h1))

theorem entry_defLocated {g : HFunc} {L : List (Nat × Operand)} {v : Nat} {o : Operand}
    (hE : AggAlias.Entry g L v o ∨ EtaEntry g L v o ∨ AggEnum.EnumEntry g L v o) : AliasGen.DefLocated g v o := by
  rcases hE with hE | ⟨b, k, blk, ty, T, args, a, hb, hs, rfl, -, -, -, hda, -⟩ | hE
  · exact AggSplit.entry_defLocated hE
  · exact ⟨b, k, blk, _, hb, hs, by simp, fun x hx => by cases hx; exact hda⟩
  · exact AggEnum.entry_defLocated hE

section client

variable {g : HFunc} {L : List (Nat × Operand)} {S : List Sp}

/-- What a statement that gives values completes: the seed its make defines, the extract, the η make or the enum read it defines. -/
theorem completes {c : H.Ctx} {I : ExecutionEnv} (hP : hPre g = true) (hW : Wf g L S) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e e₁ : HEnv} {st st₁ : H.State} {vals : List H.Val} (hα : AliasGen.AliasPoint g L b k e)
    (hd : DefPoint (AggAlias.makeSpec c) g b k e st) (hsp : AggSplit.SplitPt g S b k e) (hx : DefPoint (extractSpec c) g b k e st)
    (hF : EnvFits c.structs g e) (hn : DefPoint (AggEnum.enumSpec c) g b k e st) (hst : HStep c I e st s (.ok vals st₁))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) : AliasGen.Completes g L b k s e₁ :=
  AggSplit.completes_mixE hP hW (fun _ _ => entry_defLocated) hb hr hs hsp hst hbv fun v o hl hE j hj => by
    rcases hE with hE | hE | hE
    · -- `s` is the extract of `v`, which defines no other value
      have hEx : ∀ v' o', L.lookup v' = some o' → v' ∈ s.dsts.map (·.1) → AggAlias.Entry g L v' o' := by
        intro v' o' hl' hv'
        obtain ⟨b₀, k₀, blk₀, s₀, u, j₀, -, -, -, -, -, -, -, -, hb₀, hs₀, hx₀, -⟩ := id hE
        obtain ⟨rfl, rfl, rfl, rfl⟩ :=
          AliasGen.same_stmt hP hb₀ hs₀ (by simp [AggAlias.extractOf_dsts hx₀]) hb hs (AliasGen.mem_of_idx hj)
        have : v' = v := by simpa [AggAlias.extractOf_dsts hx₀] using hv'
        subst this
        rw [hl] at hl'
        cases hl'
        exact hE
      exact AggAlias.hid_extract hP hEx hb hr hs hα hd hst v o hl j hj
    · exact hid_eta hP hb hr hs hα hx hF hst hE j hj
    · exact AggEnum.hid_enum hP hb hr hs hα hn hst hbv hE j hj

/-- The same for a call: it defines no seed's make, no extract, no make and no enum read. -/
theorem completes_call {c : H.Ctx} (hP : hPre g = true) (hW : Wf g L S) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e₁ e : HEnv} {vals : List H.Val} {f : String} {as : List Operand} (hsi : s.inst = .base (.call f as))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) : AliasGen.Completes g L b k s e₁ :=
  AggSplit.completes_callE hP hW (fun _ _ => entry_defLocated) hb hr hs hsi hbv fun v o _ hE hv => by
    rcases hE with ⟨b₀, k₀, blk₀, s₀, u, j₀, -, -, -, -, -, -, -, -, hb₀, hs₀, hx₀, -⟩ |
      ⟨b₀, k₀, blk₀, ty, T, args, a, hb₀, hs₀, -⟩ | hE
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmt hP hb₀ hs₀ (by simp [AggAlias.extractOf_dsts hx₀]) hb hs hv
      obtain ⟨_, -, hi⟩ := AggAlias.extractOf_inst hx₀
      rw [hi] at hsi
      cases hsi
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmt hP hb₀ hs₀ (by simp) hb hs hv
      cases hsi
    · exact AggEnum.not_call hP hb hs hsi hE hv

/-- The facts along a run: the definitions of the makes and of the extracts, the split facts, the declared types, and the
    definitions of the enum makes. -/
def client {c : H.Ctx} {I : ExecutionEnv} (hP : hPre g = true) (hW : Wf g L S) : AliasGen.Client g L c I where
  P b k e := (∀ st, DefPoint (AggAlias.makeSpec c) g b k e st) ∧ AggSplit.SplitPt g S b k e ∧
    (∀ st, DefPoint (extractSpec c) g b k e st) ∧ EnvFits c.structs g e ∧ ∀ st, DefPoint (AggEnum.enumSpec c) g b k e st
  stepOk hb hr hs _ hd hst hbv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (AggAlias.makeSpec c).run hsupp trivial hst; ⟨w, hw, hv⟩,
      AggSplit.splitPt_succ hP hW.1 hb hs hbv hd.2.1,
      fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.2.2.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (extractSpec c).run hsupp trivial hst; ⟨w, hw, hv⟩,
      EnvFits.bindVals (SccpAlias.declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.2.2.1 hbv,
      fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.2.2.2.2 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (AggEnum.enumSpec c).run hsupp trivial hst; ⟨w, hw, hv⟩⟩
  stepCall hb hr hs _ hd hsi hbv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp => (SccpAlias.makeSpec_not_call hsi hsupp).elim,
      AggSplit.splitPt_succ hP hW.1 hb hs hbv hd.2.1,
      fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.2.2.1 _) hbv fun hsupp => (extractSpec_not_call hsi hsupp).elim,
      EnvFits.bindVals (SccpAlias.declsNodup_of_hPre hP)
        (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2.2.2.1 hbv,
      fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.2.2.2.2 _) hbv fun hsupp =>
        (AggEnum.enumSpec_not_call hsi hsupp).elim⟩
  hidStep hb hr hs hα hd hst hbv :=
    completes hP hW hb hr hs hα (hd.1 _) hd.2.1 (hd.2.2.1 _) hd.2.2.2.1 (hd.2.2.2.2 _) hst hbv
  hidCall hb hr hs _ _ hsi hbv := completes_call hP hW hb hr hs hsi hbv
  Pb e prev b := (∀ st, DefBlk (AggAlias.makeSpec c) g e st prev) ∧ AggSplit.SplitBlk g S e prev ∧
    AggSplit.EdgeBlk g S e prev b ∧ (∀ st, DefBlk (extractSpec c) g e st prev) ∧ EnvFits c.structs g e ∧
    ∀ st, DefBlk (AggEnum.enumSpec c) g e st prev
  zero hb hi _ hpb he :=
    ⟨fun _ => DefFacts.defPoint_zero hP hb hi (hpb.1 _) he,
      AggSplit.splitPt_zero hP hW hb hi hpb.2.1 hpb.2.2.1 he,
      fun _ => DefFacts.defPoint_zero hP hb hi (hpb.2.2.2.1 _) he,
      EnvFits.enter (SccpAlias.declsNodup_of_hPre hP) (List.mem_of_find?_eq_some hb) hpb.2.2.2.2.1
        (by rw [← enter_eq c I]; exact he),
      fun _ => DefFacts.defPoint_zero hP hb hi (hpb.2.2.2.2.2 _) he⟩
  edge {_ _ _ st _} hb _ hα hd _ :=
    ⟨fun _ => DefFacts.defPoint_edge hb (hd.1 _),
      fun p0 hp0 sd hsd hanc => by
        cases hp0
        exact hd.2.1 sd hsd ((domAt_phi (uniqueDefs_of hP) (hW.1 sd hsd).phiAt).mpr hanc),
      fun p0 hp0 sd hsd _ => by
        cases hp0
        exact AggSplit.edgeFact_of hP (hW.1 sd hsd) hb hα (hd.1 st),
      fun _ => DefFacts.defPoint_edge hb (hd.2.2.1 _), hd.2.2.2.1, fun _ => DefFacts.defPoint_edge hb (hd.2.2.2.2 _)⟩
  init _ hbv := ⟨(fun _ _ hp => by cases hp), (fun _ hp => by cases hp), (fun _ hp => by cases hp), (fun _ _ hp => by cases hp),
    EnvFits.entry (I := I) (SccpAlias.declsNodup_of_hPre hP) hbv, fun _ _ hp => by cases hp⟩

/-- The seeds, the extracts' aliases, η's and the enum reads' substituted: the same behaviour, for any calls. -/
theorem aliasSim {c : H.Ctx} {I : ExecutionEnv} (hP : hPre g = true) (hW : Wf g L S)
    (hC : AggSplit.coveredOk g (Steps.defsOf g.skel) S = true) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L g) g :=
  AliasGen.aliasSim_gen hP (AggSplit.WfE.located hP hW fun _ _ => entry_defLocated)
    (AggSplit.WfE.covered hP hW (fun _ _ => entry_defLocated) hC) (client hP hW)

end client

/-! ## The check is sound -/

/-- `const.proj` and `const.index` give a reference or are stuck: never `ub`, and they keep the state. -/
theorem stepInst_proj_cases {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst} (h : projInst i = true)
    {r : H.IRes} (hr : H.stepInst c I e st i = r) : (∃ vs, r = .ok vs st) ∨ ∃ w, r = .stuck w := by
  cases i <;> simp only [projInst] at h <;> try (exact absurd h (by decide))
  · simp only [H.stepInst] at hr
    split at hr
    · split at hr
      · exact .inr ⟨_, hr.symm⟩
      · split at hr
        · exact .inr ⟨_, hr.symm⟩
        · split at hr
          · exact .inr ⟨_, hr.symm⟩
          · split at hr
            · exact .inl ⟨_, hr.symm⟩
            · exact .inr ⟨_, hr.symm⟩
    · exact .inr ⟨_, hr.symm⟩
  · simp only [H.stepInst] at hr
    split at hr
    · split at hr
      · exact .inr ⟨_, hr.symm⟩
      · split at hr
        · exact .inr ⟨_, hr.symm⟩
        · split at hr
          · exact .inl ⟨_, hr.symm⟩
          · exact .inr ⟨_, hr.symm⟩
    · exact .inr ⟨_, hr.symm⟩

theorem pure_of_combInst {c : H.Ctx} {I : ExecutionEnv} {s : HStmt} (h : combInst s.inst = true) : AddFresh.Pure c I s := by
  simp only [combInst, Bool.or_eq_true] at h
  rcases h with h | h
  · exact AddFresh.pure_of_freshInst h
  refine ⟨fun g as hc => by rw [hc] at h; simp [projInst] at h, ?_⟩
  intro e st r hs
  cases hs with
  | ok hi =>
    rcases stepInst_proj_cases h hi with ⟨vs, hv⟩ | ⟨w, hw⟩
    · cases hv; exact ⟨_, rfl⟩
    · cases hw
  | exit hi => rcases stepInst_proj_cases h hi with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> cases hv
  | ub hi => rcases stepInst_proj_cases h hi with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> cases hv
  | alloca hs' => rw [hs'] at h; simp [projInst] at h
  | objAlloc hs' => rw [hs'] at h; simp [projInst] at h
  | malloc hs' => rw [hs'] at h; simp [projInst] at h
  | exhausted hs' => rw [hs'] at h; simp [projInst] at h

/-- **The check is sound**: `f₂` refines `f₁`, through `g` (fresh additions), `rwFunc Ld g` (the extracts of constant loads made loads
    of projections), the asserts of enums removed, the aliases substituted, and the dead code removed. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f₂ : HFunc}
    (h : checkFunc structs globals f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ := by
  unfold checkFunc at h
  dsimp only [DomScope.of] at h
  split at h; · cases h
  rename_i hnd0
  have hnd : ((AggSplit.planOf f₁ f₂).seeds.map (·.p)).Nodup := by simpa using hnd0
  split at h; · cases h
  rename_i hadd0
  have hadd : AddFresh.addOkWithB combInst f₁
      (addProjs (projsOf f₁ f₂) (loadsOf f₂) (AggSplit.addNewWith (AggSplit.planOf f₁ f₂) f₁ f₂)) = true := by
    simpa using hadd0
  split at h; · cases h
  rename_i hP₃0
  set g := addProjs (projsOf f₁ f₂) (loadsOf f₂) (AggSplit.addNewWith (AggSplit.planOf f₁ f₂) f₁ f₂)
  set g' := rwFunc (loadsOf f₂) g
  set K := AggEnum.keepOfM f₂.blockMap
  set g₃ := AggEnum.dropFunc K g'
  have hP₃ : hPre g₃ = true := by
    have h1 : hPreWith g₃.skel (Steps.domTree g₃.skel) = true := by simpa using hP₃0
    exact h1
  split at h; · cases h
  rename_i hP'0
  have hP : hPre g' = true := checkPre'_sound hP₃ (by simpa using hP'0)
  split at h; · cases h
  rename_i hR0
  have hR : rwsOk (loadsOf f₂) g g' = true := checkRw_sound (by
    have h1 : checkRw (loadsOf f₂) g g' g₃ (Steps.defsOf g₃.skel) (Steps.domTree g₃.skel) = true := by simpa using hR0
    exact h1)
  split at h; · cases h
  rename_i hD0
  have hD : AggEnum.dropsOk K g' = true := by
    have h1 : AggEnum.dropsOkM (Steps.NatMap.ofList g₃.decls) (Steps.defsOf g₃.skel) g₃.dom K g' = true := by
      simpa using hD0
    rwa [AggEnum.dropsOkM_eq] at h1
  simp only [Bool.and_eq_true, ImmFold.mapFuncM_eq] at h
  obtain ⟨⟨⟨hSm, hCm⟩, hEm⟩, hA⟩ := h
  rw [AdceH.checkFuncWithDom_eq (ImmFold.dom_mapFunc _ _).symm] at hA
  have hS : (AggSplit.planOf f₁ f₂).seeds.all
      (AggSplit.splitOk g₃ (Steps.defsOf g₃.skel) g₃.dom (makesOf g₃) (aliases g₃ f₂ (AggSplit.planOf f₁ f₂).seeds)) = true := by
    refine List.all_eq_true.mpr fun sd hsd => ?_
    have h1 := List.all_eq_true.mp hSm sd hsd
    rwa [AggSplit.splitOkM_eq] at h1
  have hC := AggSplit.coveredOk_of_M hnd hCm
  have hE : entriesOk g₃ (Steps.defsOf g₃.skel) (AggSplit.planOf f₁ f₂).seeds (aliases g₃ f₂ (AggSplit.planOf f₁ f₂).seeds) = true := by
    have hEm' : entriesOkM g₃.defMap (Steps.defsOf g₃.skel) g₃.dom (Steps.NatMap.ofList (Cfg.declsOf g₃))
        (Steps.NatMap.ofList (makesOf g₃)) (Steps.NatMap.ofList (extractsOf g₃))
        (Steps.NatMap.ofList (AggEnum.makesOf g₃)) (Steps.NatMap.ofList (aliases g₃ f₂ (AggSplit.planOf f₁ f₂).seeds))
        (AggSplit.planOf f₁ f₂).seeds (aliases g₃ f₂ (AggSplit.planOf f₁ f₂).seeds) = true := hEm
    exact entriesOk_of_M hEm'
  have hW := wf_of_checks hP₃ hS hE (aliases_seeds _ _ _)
  exact FuncSim.trans_eqWith (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (AdceH.checkFunc_sound hA c I hc hg)
    (FuncSim.trans_eqWith (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I)) (aliasSim hP₃ hW hC)
      (FuncSim.trans_eqWith (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I)) (AggEnum.dropSim hP₃ hD c I)
        (FuncSim.trans_eqWith (E₃ := Rel.subEnv (HLang c I)) (rwSim hP hR c I)
          (AddFresh.addFresh_sim (AddFresh.addOkWithB_sound (fun _ hs => pure_of_combInst hs) hadd)))))

end Fe.Sonatina.Stage3.Place.AggComb

namespace Fe.Sonatina.Stage3.Place.AggSplit

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AggAlias (srcOf makesOf extractOf lost resolve)
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.AliasGen (AliasPoint AliasBlk Located)
open Fe.Sonatina.Stage3.Place.MemLeg

/-! ## As a step -/

/-- A pair is accepted by class A alone (`AggAlias`), with phi splits (`AggSplit`), or with η and constant projections as well
    (`AggComb`). -/
def checkBoth (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  AggAlias.checkFunc structs globals f₁ f₂ || AggComb.checkFunc structs globals f₁ f₂ || checkFunc structs globals f₁ f₂

theorem checkBoth_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f₂ : HFunc}
    (h : checkBoth structs globals f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ := by
  simp only [checkBoth, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact AggAlias.checkFunc_sound h c I hc hg
  · exact AggComb.checkFunc_sound h c I hc hg
  · exact checkFunc_sound h c I hc hg

/-- Why a pair is refused: `AggAlias`'s reason when no phi is split, the split check's otherwise; an aggregate phi that is lost with
    no make rebuilt over its fields is said so (the output read is the object after the next pass when that is unread, and the text of
    a pass that has `zero.@layout_1` as a phi operand is unread: H has no such operand); then `AggComb`'s reason. -/
def whyBoth (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Option String :=
  let w₁ := match AggAlias.whyFunc structs globals f₁ f₂ with
    | none => none
    | some w =>
      let I₂ := idSet f₂
      if !(seedsOf f₁ f₂).isEmpty then whyFunc structs globals f₁ f₂
      else if f₁.blocks.any fun b => b.phis.any fun φ => (I₂.find? φ.dst).isNone && isAgg φ.ty then
        some s!"{w}; an aggregate phi is lost, and the output has no make over field phis and not as many new phis as the fields of its incoming makes (the \
          pass's own output is not read when the next pass is unread, as with `zero.@layout_1` as a phi operand: H has no such operand)"
      else some w
  w₁.bind fun w => (AggComb.whyFunc structs globals f₁ f₂).map fun w' => s!"{w}; with η and constant projections: {w'}"

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its aliases substituted (and phis split). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkBoth S'.module.structs S'.module.globals f f'

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eqSub (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl)
    (fun I out out₀ hh => by
      have : out = out₀ := hh
      subst this
      exact H.OutRefines.refl _) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundH (S'.update pre).ctx I) f' _⟩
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
      exact FuncSim.refl (fundH (S'.update pre).ctx I) f' _
    · exact checkBoth_sound hc (S'.update pre).ctx I rfl rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

end Fe.Sonatina.Stage3.Place.AggSplit
