import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Stage3.Steps.AliasGen
import Fe.Sonatina.Stage3.Steps.DefFacts

/-!
# The fields `aggregate_combine` reads off an `agg.make` (`s3/aggcomb`)

`aggregate_combine` removes the `v = extract_value A k` whose source `A` is an `agg.make T … x … ` (or the field of one that
is itself such a make) and uses the field operand `x` where `v` was used.  `checkFunc f₁ f₂` is, as `KbAlias`'s, two hops:

* `mapFunc L f₁` (**hop A**, `aliasSim`): the uses of each `v` that `f₂` no longer defines, an `extract_value` of a make, are
  replaced by the field operand (an immediate or a value); the environments and the states are equal.  It is
  `AliasGen.aliasSim_gen` with this checker's `client`;
* the removal of the dead statements (**hop B**) is `AdceH.checkFunc`.

The identity is read off the definition of `A`, which `KbAlias`'s is not: at a point `v`'s definition dominates, `v` holds the
field of the aggregate `A` holds (`A` is in scope), and the field is the value the operand has there (`DefFacts.DefPoint`:
the definition of a pure statement gives its value at every point it dominates, as the operands are not redefined).  That is
the client's fact along the run (`client`), from which the extract gives its alias's value (`hid_extract`).

`aliases f₁ f₂` infers `L`, a list `v ↦ o` of final aliases; `aliasWf` checks what the proof uses of it: each entry is an
`extract_value` of `f₁` of a value `u` that is the make `A` or has the final alias `.var A`, with the field `j` of the make
`A` an operand `om` whose final alias is `o`, and `A`, `om` and `o` in scope at the extract (`useOk`).  A `zero.T` field is no
operand: H has no operand for it, and the extract of it is refused.
-/

namespace Fe.Sonatina.Stage3.Place.AggAlias

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedDef AliasPoint aliasOp_agree same_stmt mem_of_idx completes_of_idx)

/-! ## The extracts and the makes -/

/-- `v = extract_value u j`, `u` a value. -/
def extractOf (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .extractConst (.var u) j => some (v, u, j)
  | _, _ => none

/-- The fields of each `a = agg.make T fields` of the function. -/
def makesOf (f : HFunc) : List (Nat × List AggArg) :=
  f.blocks.flatMap fun b => b.body.filterMap fun s => match s.dsts, s.inst with
    | [(a, _)], .aggMake _ args => some (a, args)
    | _, _ => none

/-! ## The aliases of a pair -/

/-- The extracts of `f₁` whose value `f₂` no longer defines: `(v, u, j)` for `v = extract_value u j`. -/
def lost (f₁ f₂ : HFunc) : List (Nat × Nat × Nat) :=
  let I₂ := idSet f₂
  f₁.blocks.flatMap fun b => b.body.filterMap fun s => match extractOf s with
    | some (v, u, j) => if (I₂.find? v).isSome then none else some (v, u, j)
    | none => none

/-- The make an extract of `u` reads: `u` itself, or the value `u` has the alias of. -/
def srcOf (L : List (Nat × Operand)) (u : Nat) : Option Nat :=
  match L.lookup u with
  | some (.var a) => some a
  | some _ => none
  | none => some u

/-- The field `j` of the make `a`, if it is an operand. -/
def fieldOf (M : List (Nat × List AggArg)) (a j : Nat) : Option Operand :=
  match M.lookup a with
  | some args => match args[j]? with
    | some (.op o) => some o
    | _ => none
  | none => none

/-- The alias of the lost extract `(v, u, j)` under the aliases `L` so far: the field operand, followed through `L`. -/
def resolve (M : List (Nat × List AggArg)) (L : List (Nat × Operand)) (t : Nat × Nat × Nat) : Option (Nat × Operand) :=
  (srcOf L t.2.1).bind fun a => (fieldOf M a t.2.2).map fun om => (t.1, aliasOp L om)

/-- Rounds of `resolve` until the aliases stop changing, at most `n`. -/
def inferAux (M : List (Nat × List AggArg)) (lost : List (Nat × Nat × Nat)) :
    Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let L' := lost.filterMap (resolve M L)
    if L' == L then L else inferAux M lost n L'

/-- The aliases of the extracts `f₂` lost. -/
def aliases (f₁ f₂ : HFunc) : List (Nat × Operand) :=
  let l := lost f₁ f₂
  inferAux (makesOf f₁) l (l.length + 1) []

/-- `v ↦ o` is an entry of `L` the proof can use: `v = extract_value u j` is a statement of `f`; `u` is the make `a`, or has the
    alias `.var a`; the field `j` of `a` is the operand `om`, whose alias is `o`; and `a`, `om` and `o` are in scope at the
    extract. -/
def entryOk (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (M : List (Nat × List AggArg)) (L : List (Nat × Operand))
    (v : Nat) (o : Operand) : Bool :=
  f.blocks.any fun b => b.body.zipIdx.any fun p => match extractOf p.1 with
    | some (v', u, j) => v' == v && (srcOf L u).any fun a => (fieldOf M a j).any fun om =>
        aliasOp L om == o && useOk D T b.id p.2 (.var a) && useOk D T b.id p.2 om && useOk D T b.id p.2 o
    | none => false

def aliasWf (f : HFunc) (L : List (Nat × Operand)) : Bool :=
  let D := Steps.defsOf f.skel
  let T := f.dom
  let M := makesOf f
  L.all fun p => entryOk f D T M L p.1 p.2

private def srcOfM (LM : Steps.NatMap Operand) (u : Nat) : Option Nat :=
  match LM.find? u with | some (.var a) => some a | some (.imm ..) => none | none => some u

private def fieldOfM (MM : Steps.NatMap (List AggArg)) (a j : Nat) : Option Operand :=
  match MM.find? a with | some args => (match args[j]? with | some (.op o) => some o | _ => none) | none => none

private def aliasOpM (LM : Steps.NatMap Operand) : Operand → Operand
  | .var x => (LM.find? x).getD (.var x)
  | .imm w n => .imm w n

private theorem srcOfM_eq (L : List (Nat × Operand)) (u : Nat) :
    srcOfM (Steps.NatMap.ofList L) u = srcOf L u := by
  simp only [srcOfM, srcOf, Steps.NatMap.find?_ofList]
  cases L.lookup u with
  | none => rfl
  | some o => cases o <;> rfl

private theorem fieldOfM_eq (M : List (Nat × List AggArg)) (a j : Nat) :
    fieldOfM (Steps.NatMap.ofList M) a j = fieldOf M a j := by
  simp only [fieldOfM, fieldOf, Steps.NatMap.find?_ofList]

private theorem aliasOpM_eq (L : List (Nat × Operand)) (o : Operand) :
    aliasOpM (Steps.NatMap.ofList L) o = aliasOp L o := by
  cases o <;> simp [aliasOpM, aliasOp, Steps.NatMap.find?_ofList]

def aliasWfWith (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (L : List (Nat × Operand)) : Bool :=
  let dm := f.defMap
  let MM := Steps.NatMap.ofList (makesOf f)
  let LM := Steps.NatMap.ofList L
  L.all fun p =>
    match dm.find? p.1 with
    | some (bid, idx, s) => match extractOf s with
      | some (v', u, j) => v' == p.1 &&
        (srcOfM LM u).any fun a => (fieldOfM MM a j).any fun om =>
          aliasOpM LM om == p.2 && useOk D T bid idx (.var a) && useOk D T bid idx om && useOk D T bid idx p.2
      | none => false
    | none => false

theorem aliasWfWith_sound {f : HFunc} {L : List (Nat × Operand)}
    (h : aliasWfWith f (Steps.defsOf f.skel) f.dom L = true) :
    aliasWf f L = true := by
  simp only [aliasWfWith, aliasWf, List.all_eq_true] at h ⊢
  intro p hp
  have hp' := h p hp
  cases hdm : f.defMap.find? p.1 with
  | none => rw [hdm] at hp'; cases hp'
  | some q =>
    obtain ⟨bid, idx, s⟩ := q
    rw [hdm] at hp'
    dsimp only at hp'
    obtain ⟨blk, hbm, hbid, hget, _⟩ := HFunc.defMap_mem hdm
    subst hbid
    unfold entryOk
    refine List.any_eq_true.mpr ⟨blk, hbm, List.any_eq_true.mpr ⟨(s, idx), List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩⟩
    cases hex : extractOf s with
    | none => rw [hex] at hp'; cases hp'
    | some t =>
      obtain ⟨v', u, j⟩ := t
      rw [hex] at hp'
      simpa only [srcOfM_eq, fieldOfM_eq, aliasOpM_eq] using hp'

/-! ## The check -/

/-- `f₂` is `f₁` with the extracts it lost substituted by their field operands (hop A) and the dead statements removed
    (hop B). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  let L := aliases f₁ f₂
  if L.isEmpty then AdceH.checkFunc structs globals f₁ f₂
  else
    let S := DomScope.of f₁
    hPreWith S.skel S.dom && aliasWfWith f₁ S.defs S.dom L && AdceH.checkFunc structs globals (mapFunc L f₁) f₂

/-- Why a pair is refused (a diagnostic). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Option String :=
  let L := aliases f₁ f₂
  if !hPre f₁ then some "the input fails hPre"
  else if !aliasWf f₁ L then some "a value the output lost is not the extract of a field of an agg.make in scope"
  else AdceH.whyFunc structs globals (mapFunc L f₁) f₂

/-! ## What the check gives -/

theorem extractOf_inst {s : HStmt} {v u j : Nat} (h : extractOf s = some (v, u, j)) :
    ∃ ty, s.dsts = [(v, ty)] ∧ s.inst = .extractConst (.var u) j := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
  · simp [extractOf] at h
  · cases i with
    | extractConst a k =>
      cases a with
      | var x =>
        simp only [extractOf, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨ty, rfl, rfl⟩
      | imm _ _ => simp [extractOf] at h
    | _ => simp [extractOf] at h
  · simp [extractOf] at h

theorem extractOf_dsts {s : HStmt} {v u j : Nat} (h : extractOf s = some (v, u, j)) :
    s.dsts.map (·.1) = [v] := by
  obtain ⟨ty, hd, -⟩ := extractOf_inst h
  simp [hd]

theorem srcOf_cases {L : List (Nat × Operand)} {u a : Nat} (h : srcOf L u = some a) :
    (L.lookup u = none ∧ a = u) ∨ L.lookup u = some (.var a) := by
  unfold srcOf at h
  split at h
  · next x hl =>
    cases h
    exact Or.inr hl
  · cases h
  · next hl =>
    cases h
    exact Or.inl ⟨hl, rfl⟩

theorem mem_makesOf {f : HFunc} (hP : hPre f = true) {a : Nat} {args : List AggArg}
    (h : (a, args) ∈ makesOf f) :
    ∃ (ba ka : Nat) (blk : HBlock) (T ty : Ty), f.block? ba = some blk ∧
      blk.body[ka]? = some (⟨[(a, ty)], .aggMake T args⟩ : HStmt) := by
  unfold makesOf at h
  obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
  obtain ⟨s, hs, h⟩ := List.mem_filterMap.mp h
  obtain ⟨ka, hka⟩ := List.mem_iff_getElem?.mp hs
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨a', ty⟩, _ | ⟨d₂, ds⟩⟩
  · simp at h
  · cases i with
    | aggMake T args' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨b.id, ka, b, T, ty, hblock?_of_mem hP hb, hka⟩
    | _ => simp at h
  · simp at h

/-- An entry of `L`: the statement `k` of block `b` of `f` is `v = extract_value u j`; `u` is the make `a` or has the alias
    `.var a`; the make statement `a = agg.make T args` has the operand `om` as field `j`, whose alias is `o`; `a`, `om` and `o`
    are in scope at the extract. -/
def Entry (f : HFunc) (L : List (Nat × Operand)) (v : Nat) (o : Operand) : Prop :=
  ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (u j a : Nat) (om : Operand) (ba ka : Nat) (blkm : HBlock) (T ty : Ty)
    (args : List AggArg), f.block? b = some blk ∧ blk.body[k]? = some s ∧
    extractOf s = some (v, u, j) ∧ srcOf L u = some a ∧ f.block? ba = some blkm ∧
    blkm.body[ka]? = some (⟨[(a, ty)], .aggMake T args⟩ : HStmt) ∧ args[j]? = some (.op om) ∧ aliasOp L om = o ∧
    DomAt f.skel f.dom b k a ∧ (∀ x, om = .var x → DomAt f.skel f.dom b k x) ∧
    (∀ x, o = .var x → DomAt f.skel f.dom b k x)

def Wf (f : HFunc) (L : List (Nat × Operand)) : Prop :=
  ∀ v o, L.lookup v = some o → Entry f L v o

theorem useOk_dom {f : HFunc} (hP : hPre f = true) {b k : Nat} {o : Operand}
    (h : useOk (Steps.defsOf f.skel) f.dom b k o = true) : ∀ x, o = .var x → DomAt f.skel f.dom b k x := by
  intro x hx
  subst hx
  exact Steps.useOk_sound (hPre_ids hP) h

theorem entry_of_entryOk {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)} {v : Nat} {o : Operand}
    (he0 : entryOk f (Steps.defsOf f.skel) f.dom (makesOf f) L v o = true) : Entry f L v o := by
  unfold entryOk at he0
  obtain ⟨b, hbm, he1⟩ := List.any_eq_true.mp he0
  obtain ⟨⟨s, k⟩, hsk, he2⟩ := List.any_eq_true.mp he1
  have hs : b.body[k]? = some s := List.mem_zipIdx_iff_getElem?.mp hsk
  have hb := hblock?_of_mem hP hbm
  cases hx : extractOf s with
  | none => simp [hx] at he2
  | some t =>
    obtain ⟨v', u, j⟩ := t
    have he3 : (v' == v && (srcOf L u).any fun a => (fieldOf (makesOf f) a j).any fun om =>
        aliasOp L om == o && useOk (Steps.defsOf f.skel) f.dom b.id k (.var a) &&
          useOk (Steps.defsOf f.skel) f.dom b.id k om && useOk (Steps.defsOf f.skel) f.dom b.id k o) = true := by
      simpa [hx] using he2
    obtain ⟨hv, he4⟩ := Bool.and_eq_true_iff.mp he3
    have hv' : v' = v := by simpa using hv
    subst hv'
    cases hsrc : srcOf L u with
    | none => simp [hsrc] at he4
    | some a =>
      rw [hsrc, Option.any_some] at he4
      cases hfo : fieldOf (makesOf f) a j with
      | none => simp [hfo] at he4
      | some om =>
        rw [hfo, Option.any_some] at he4
        obtain ⟨he5, huo⟩ := Bool.and_eq_true_iff.mp he4
        obtain ⟨he6, huom⟩ := Bool.and_eq_true_iff.mp he5
        obtain ⟨hao, hua⟩ := Bool.and_eq_true_iff.mp he6
        unfold fieldOf at hfo
        cases hlk : (makesOf f).lookup a with
        | none => simp [hlk] at hfo
        | some args =>
          simp only [hlk] at hfo
          cases hj : args[j]? with
          | none => simp [hj] at hfo
          | some ag =>
            cases ag with
            | zero T => simp [hj] at hfo
            | op o' =>
              simp only [hj, Option.some.injEq] at hfo
              subst hfo
              obtain ⟨ba, ka, blkm, T, ty, hbl, hbody⟩ := mem_makesOf hP (Steps.mem_of_lookup hlk)
              exact ⟨b.id, k, b, s, u, j, a, o', ba, ka, blkm, T, ty, args, hb, hs, hx, hsrc, hbl, hbody, hj,
                by simpa using hao, useOk_dom hP hua a rfl, useOk_dom hP huom, useOk_dom hP huo⟩

theorem wf_of_aliasWf {f : HFunc} (hP : hPre f = true) {L : List (Nat × Operand)} (h : aliasWf f L = true) :
    Wf f L := by
  intro v o hl
  have hm := Steps.mem_of_lookup hl
  unfold aliasWf at h
  exact entry_of_entryOk hP (List.all_eq_true.mp h (v, o) hm)

/-! ## The `agg.make` definitions -/

/-- `a = agg.make T args`: a statement of one result. -/
def makeSupp (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [_], .aggMake _ _ => true
  | _, _ => false

theorem makeSupp_inv {s : HStmt} (h : makeSupp s = true) :
    ∃ (a : Nat) (ty T : Ty) (args : List AggArg), s = ⟨[(a, ty)], .aggMake T args⟩ := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨a, ty⟩, _ | ⟨d₂, ds⟩⟩
  · simp [makeSupp] at h
  · cases i with
    | aggMake T args => exact ⟨a, ty, T, args, rfl⟩
    | _ => simp [makeSupp] at h
  · simp [makeSupp] at h

theorem stepInst_aggMake_ok {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st st₁ : H.State} {ty : Ty}
    {args : List AggArg} {vs : List H.Val} (h : H.stepInst c I env st (.aggMake ty args) = .ok vs st₁) :
    ∃ vals, args.mapM (H.evalAggArg c env) = some vals ∧ vs = [.agg vals] := by
  simp only [H.stepInst] at h
  split at h
  · next vals hvals =>
    split at h
    · cases h; exact ⟨vals, hvals, rfl⟩
    · split at h
      · cases h; exact ⟨vals, hvals, rfl⟩
      · cases h
  · cases h

/-- The value of an `agg.make` at an environment is the aggregate of its fields' values there. -/
def makeSpec (c : H.Ctx) : DefSpec c where
  supp := makeSupp
  val s e _ := match s.inst with
    | .aggMake _ args => (args.mapM (H.evalAggArg c e)).map H.Val.agg
    | _ => none
  Q _ := True
  single {s} h := by
    obtain ⟨a, ty, T, args, rfl⟩ := makeSupp_inv h
    exact ⟨a, ty, rfl⟩
  run {I e st st' s vals} h _ hs := by
    obtain ⟨a, ty, T, args, rfl⟩ := makeSupp_inv h
    cases hs with
    | ok hi =>
      obtain ⟨vs, hvs, rfl⟩ := stepInst_aggMake_ok hi
      exact ⟨.agg vs, by simp [hvs], rfl⟩
    | alloca hs _ _ _ => cases hs
    | objAlloc hs _ _ _ => cases hs
    | malloc hs _ _ _ _ _ => cases hs
  agree {s e e' _} h hn := by
    obtain ⟨a, ty, T, args, rfl⟩ := makeSupp_inv h
    simp only
    rw [mapM_evalAggArg_agree (c := c) (e := e) (e₁ := e') (args := args)
      (fun o ho x hx => hn o (by simpa [HInst.ops] using ho) x hx)]
  stab _ _ _ := rfl

theorem mapM_getElem? {α β : Type} (g : α → Option β) :
    ∀ {l : List α} {vs : List β}, l.mapM g = some vs → ∀ {j : Nat} {a : α}, l[j]? = some a →
      ∃ w, vs[j]? = some w ∧ g a = some w
  | [], vs, h, j, a, hj => by simp at hj
  | x :: l, vs, h, j, a, hj => by
    obtain ⟨w₁, ws, hw₁, hws, rfl⟩ := (mapM_cons_some g x l vs).mp h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      exact ⟨w₁, by simp, hw₁⟩
    | succ j =>
      obtain ⟨w, hw, hg⟩ := mapM_getElem? g hws (by simpa using hj)
      exact ⟨w, by simpa using hw, hg⟩

theorem stepInst_extract_ok {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st st₁ : H.State} {u j : Nat}
    {vals : List H.Val} (h : H.stepInst c I e st (.extractConst (.var u) j) = .ok vals st₁) :
    ∃ fs w, e[u]? = some (.agg fs) ∧ fs[j]? = some w ∧ vals = [w] := by
  cases hu : e[u]? with
  | none => simp [H.stepInst, H.evalOp, hu] at h
  | some x =>
    cases x with
    | agg fs =>
      cases hj : fs[j]? with
      | none => simp [H.stepInst, H.evalOp, hu, hj] at h
      | some w =>
        simp [H.stepInst, H.evalOp, hu, hj] at h
        exact ⟨fs, w, rfl, hj, h.1.symm⟩
    | _ => simp [H.stepInst, H.evalOp, hu] at h

/-! ## The aliases, a client of `AliasGen` -/

section inv

variable {f : HFunc} {L : List (Nat × Operand)}

/-- What `AliasGen` needs of an entry of `L`: `v` is the result of the extract, and its alias `o` is in scope there. -/
theorem Wf.locatedDef (hW : Wf f L) : LocatedDef f L := fun v o hl => by
  obtain ⟨b, k, blk, s, u, j, a, om, ba, ka, blkm, T, ty, args, hb, hs, hx, -, -, -, -, -, -, -, hdo⟩ := hW v o hl
  exact ⟨b, k, blk, s, hb, hs, by simp [extractOf_dsts hx], hdo⟩

/-- A statement that gives values and defines a value that has an alias is the extract of a field of a make, and gives
    the alias's value. -/
theorem hid_extract {c : H.Ctx} {I : ExecutionEnv} (hP : hPre f = true)
    {b k : Nat} {blk : HBlock} {s : HStmt}
    (hW : ∀ v o, L.lookup v = some o → v ∈ s.dsts.map (·.1) → Entry f L v o) (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st₁ : H.State} {vals : List H.Val}
    (hα : AliasPoint f L b k e) (hd : DefPoint (makeSpec c) f b k e st) (h : HStep c I e st s (.ok vals st₁)) :
    ∀ v o, L.lookup v = some o → ∀ i : Nat, (s.dsts[i]?).map (·.1) = some v →
      ∃ w, vals[i]? = some w ∧ H.evalOp e o = some w := by
  intro v o hl i hi
  obtain ⟨b₀, k₀, blk₀, s₀, u, j, a, om, ba, ka, blkm, T, ty, args, hb₀, hs₀, hx, hsrc, hbm, hsm, hargs, hao, hda,
    hdom, hdo⟩ := hW v o hl (mem_of_idx hi)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb₀ hs₀ (by simp [extractOf_dsts hx]) hb hs (mem_of_idx hi)
  obtain ⟨tyv, hdv, hinst⟩ := extractOf_inst hx
  obtain rfl : i = 0 := by
    rw [hdv] at hi
    cases i with
    | zero => rfl
    | succ i => simp at hi
  have hdomU : DomAt f.skel f.dom b k u :=
    ops_domAt hP hb hr hs (.var u) (by rw [← HInst.ops_eq_args, hinst]; simp [HInst.ops]) u rfl
  cases h with
  | ok hi =>
    rw [hinst] at hi
    obtain ⟨fs, w, hu, hfs, rfl⟩ := stepInst_extract_ok hi
    have hea : e[a]? = some (.agg fs) := by
      rcases srcOf_cases hsrc with ⟨-, rfl⟩ | hlk
      · exact hu
      · obtain ⟨val, h1, h2⟩ := hα u (.var a) hlk hdomU fun x hx => by cases hx; exact hda
        rw [hu] at h1
        cases h1
        simpa [H.evalOp] using h2
    have hsupp : (makeSpec c).supp ⟨[(a, ty)], .aggMake T args⟩ = true := rfl
    obtain ⟨-, w₀, hw₀, hv₀⟩ := hd ba ka blkm _ hbm hsm hsupp a (by simp) hda
    rw [hea] at hw₀
    cases hw₀
    have hmk : args.mapM (H.evalAggArg c e) = some fs := by
      simp only [makeSpec] at hv₀
      cases hm : args.mapM (H.evalAggArg c e) with
      | none => simp [hm] at hv₀
      | some vs => simpa [hm] using hv₀
    obtain ⟨w', hw', hom⟩ := mapM_getElem? _ hmk hargs
    rw [hfs] at hw'
    cases hw'
    simp only [H.evalAggArg] at hom
    refine ⟨w, by simp, ?_⟩
    rw [← hao, aliasOp_agree hα hdom fun x y hx hly => hdo y (by rw [← hao, hx]; simp [aliasOp, hly])]
    exact hom
  | alloca hs' _ _ _ => rw [hinst] at hs'; cases hs'
  | objAlloc hs' _ _ _ => rw [hinst] at hs'; cases hs'
  | malloc hs' _ _ _ _ _ => rw [hinst] at hs'; cases hs'

/-- A statement that is a call defines no value that has an alias. -/
theorem hid_call (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hW : ∀ v o, L.lookup v = some o → v ∈ s.dsts.map (·.1) → Entry f L v o)
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) {v : Nat} {o : Operand} (hl : L.lookup v = some o)
    (hvm : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨b₀, k₀, blk₀, s₀, u, j, a, om, ba, ka, blkm, T, ty, args, hb₀, hs₀, hx, -⟩ := hW v o hl hvm
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb₀ hs₀ (by simp [extractOf_dsts hx]) hb hs hvm
  obtain ⟨tyv, -, hinst⟩ := extractOf_inst hx
  rw [hinst] at hsi
  cases hsi

/-- The definitions of the makes (`DefFacts.DefPoint`) along a run: the client of the aliases.  `makeSpec` reads no state, so
    the definition fact holds at every state. -/
def client {c : H.Ctx} {I : ExecutionEnv} (hP : hPre f = true) (hW : Wf f L) : AliasGen.Client f L c I where
  P b k e := ∀ st, DefPoint (makeSpec c) f b k e st
  stepOk hb hr hs _ hd hst hbv _ :=
    DefFacts.defPoint_succ hP hb hr hs (hd _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (makeSpec c).run hsupp trivial hst; ⟨w, hw, hv⟩
  stepCall hb hr hs _ hd hsi hbv _ := DefFacts.defPoint_succ hP hb hr hs (hd _) hbv fun hsupp => by
    obtain ⟨_, _, _, _, rfl⟩ := makeSupp_inv hsupp
    cases hsi
  hidStep hb hr hs hα hd hst hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv (hid_extract hP (fun v o hl _ => hW v o hl) hb hr hs hα (hd _) hst)
  hidCall hb hr hs _ _ hsi hbv := completes_of_idx hP hW.locatedDef.mix hb hr hs hbv
    fun _ _ hl _ hj => (hid_call hP (fun v o hl _ => hW v o hl) hb hs hsi hl (mem_of_idx hj)).elim
  Pb e prev _ := ∀ st, DefBlk (makeSpec c) f e st prev
  zero hb hi _ hd he _ := DefFacts.defPoint_zero hP hb hi (hd _) he
  edge hb _ _ hd _ _ := DefFacts.defPoint_edge hb (hd _)
  init _ _ := fun _ _ hp => by cases hp

/-- The aliases substituted: the same behaviour, for any calls. -/
theorem aliasSim (hP : hPre f = true) (hW : Wf f L) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f :=
  AliasGen.aliasSim_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (client hP hW)

end inv

/-! ## The check -/

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f₂ : HFunc}
    (h : checkFunc structs globals f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ := by
  unfold checkFunc at h
  dsimp only at h
  split at h
  · exact AdceH.checkFunc_sound h c I hc hg
  · simp only [DomScope.of, Bool.and_eq_true] at h
    obtain ⟨⟨hP, hW⟩, hA⟩ := h
    exact FuncSim.trans_eqWith (AdceH.checkFunc_sound hA c I hc hg)
      (aliasSim hP (wf_of_aliasWf hP (aliasWfWith_sound hW)) c I)

/-- Witness-passing soundness for `AggAlias`: takes an explicit alias list `L` and separate
    `hPre`, `aliasWfWith`, and `AdceH` proofs, avoiding running untrusted `inferAux`/`makesOf`
    inside the kernel and allowing each conjunct to be checked in its own declaration. -/
theorem checkWitness_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {f₁ f₂ : HFunc} {L : List (Nat × Operand)}
    (hP : hPre f₁ = true)
    (hW : aliasWfWith f₁ (Steps.defsOf f₁.skel) f₁.dom L = true)
    (hA : AdceH.checkFunc structs globals (mapFunc L f₁) f₂ = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ :=
  FuncSim.trans_eqWith (AdceH.checkFunc_sound hA c I hc hg)
    (aliasSim hP (wf_of_aliasWf hP (aliasWfWith_sound hW)) c I)

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its extracts substituted. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals f f'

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
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when
    `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

end Fe.Sonatina.Stage3.Place.AggAlias
