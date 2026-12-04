import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Cfg.DomPhi
import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Stage3.Steps.MemLegBlock
import Fe.Sonatina.Stage3.Steps.MemLegLoad
import Fe.Sonatina.Stage3.Steps.S11a
import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Stage3.Steps.DefFacts

/-!
# The fields `aggregate_combine` reads off an `agg.make` (`s3/aggcomb`)

`aggregate_combine` removes the `v = extract_value A k` whose source `A` is an `agg.make T … x … ` (or the field of one that
is itself such a make) and uses the field operand `x` where `v` was used.  `checkFunc f₁ f₂` is, as `KbAlias`'s, two hops:

* `mapFunc L f₁` (**hop A**): the uses of each `v` that `f₂` no longer defines, an `extract_value` of a make, are replaced by the
  field operand (an immediate or a value); the environments and the states are equal;
* the removal of the dead statements (**hop B**) is `AdceH.checkFunc`.

The identity is read off the definition of `A`, which `KbAlias`'s is not: at a point `v`'s definition dominates, `v` holds the
field of the aggregate `A` holds (`A` is in scope), and the field is the value the operand has there (`DefFacts.DefPoint`:
the definition of a pure statement gives its value at every point it dominates, as the operands are not redefined).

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

/-! ## The map -/

def aliasOp (L : List (Nat × Operand)) : Operand → Operand
  | .var v => (L.lookup v).getD (.var v)
  | o => o

def mapBlock (L : List (Nat × Operand)) (b : HBlock) : HBlock :=
  { b with phis := b.phis.map (mapPhi (aliasOp L)), body := b.body.map (HStmt.mapOps (aliasOp L)),
           term := b.term.mapOps (aliasOp L) }

/-- `f` with each use of a value `v ↦ o` of `L` replaced by `o`. -/
def mapFunc (L : List (Nat × Operand)) (f : HFunc) : HFunc := { f with blocks := f.blocks.map (mapBlock L) }

/-! ## The aliases of a pair -/

/-- The extracts of `f₁` whose value `f₂` no longer defines: `(v, u, j)` for `v = extract_value u j`. -/
def lost (f₁ f₂ : HFunc) : List (Nat × Nat × Nat) :=
  f₁.blocks.flatMap fun b => b.body.filterMap fun s => match extractOf s with
    | some (v, u, j) => if f₂.ids.contains v then none else some (v, u, j)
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
  let M := makesOf f
  L.all fun p => entryOk f D f.dom M L p.1 p.2

/-! ## The check -/

/-- `f₂` is `f₁` with the extracts it lost substituted by their field operands (hop A) and the dead statements removed
    (hop B). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  let L := aliases f₁ f₂
  hPre f₁ && aliasWf f₁ L && AdceH.checkFunc structs globals (mapFunc L f₁) f₂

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
  val s e := match s.inst with
    | .aggMake _ args => (args.mapM (H.evalAggArg c e)).map H.Val.agg
    | _ => none
  single {s} h := by
    obtain ⟨a, ty, T, args, rfl⟩ := makeSupp_inv h
    exact ⟨a, ty, rfl⟩
  run {I e st st' s vals} h hs := by
    obtain ⟨a, ty, T, args, rfl⟩ := makeSupp_inv h
    cases hs with
    | ok hi =>
      obtain ⟨vs, hvs, rfl⟩ := stepInst_aggMake_ok hi
      exact ⟨.agg vs, by simp [hvs], rfl⟩
    | alloca hs _ _ _ => cases hs
    | objAlloc hs _ _ _ => cases hs
    | malloc hs _ _ _ _ _ => cases hs
  agree {s e e'} h hn := by
    obtain ⟨a, ty, T, args, rfl⟩ := makeSupp_inv h
    simp only
    rw [mapM_evalAggArg_agree (c := c) (e := e) (e₁ := e') (args := args)
      (fun o ho x hx => hn o (by simpa [HInst.ops] using ho) x hx)]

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

/-! ## The invariant -/

section inv

variable {f : HFunc} {L : List (Nat × Operand)}

/-- At the point before statement `k` of block `b` (before the terminator for `k` the statement count): each value in
    scope that has an alias holds the value of its alias. -/
def AliasPoint (f : HFunc) (L : List (Nat × Operand)) (b k : Nat) (e : HEnv) : Prop :=
  ∀ v o, L.lookup v = some o → DomAt f.skel f.dom b k v → ∃ val, e[v]? = some val ∧ H.evalOp e o = some val

/-- On entering a block from `prev` (before its phis): the same for the values defined in an ancestor-or-self of `prev`. -/
def AliasBlk (f : HFunc) (L : List (Nat × Operand)) (e : HEnv) (prev : Option Nat) : Prop :=
  ∀ p, prev = some p → ∀ v o, L.lookup v = some o → ∀ d, f.dom.Anc d p → DefinedIn f.skel d v →
    ∃ val, e[v]? = some val ∧ H.evalOp e o = some val

/-- What the check says of an entry of `L`: where `v` is defined, and its alias `o` is in scope there. -/
theorem Entry.stmt {v : Nat} {o : Operand} (h : Entry f L v o) :
    ∃ (ba ka : Nat) (blk : HBlock) (s : HStmt) (ty : Ty), f.block? ba = some blk ∧ blk.body[ka]? = some s ∧
      s.dsts = [(v, ty)] ∧ StmtAt f.skel ba ka v ∧ ∀ x, o = .var x → DomAt f.skel f.dom ba ka x := by
  obtain ⟨b, k, blk, s, u, j, a, om, ba, ka, blkm, T, ty, args, hb, hs, hx, hsrc, hbm, hsm, hargs, hao, hda, hdom, hdo⟩ := h
  obtain ⟨tyv, hd, -⟩ := extractOf_inst hx
  exact ⟨b, k, blk, s, tyv, hb, hs, hd, stmtAt_of_hblock hb hs (by simp [hd]), hdo⟩

/-- Entering a block: the point before its first statement. -/
theorem alias_zero (hP : hPre f = true) (hW : Wf f L) {structs : List (String × List Ty)} {env env₁ : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (ha : AliasBlk f L env prev)
    (he : H.enter structs env prev blk = some env₁) : AliasPoint f L b 0 env₁ := by
  intro v o hl hdom
  obtain ⟨ba, ka, bk, s, ty, hbl, hs, hsd, hSv, hdx⟩ := (hW v o hl).stmt
  have hU := uniqueDefs_of hP
  rcases (domAt_stmt hU hSv).mp hdom with ⟨-, hk⟩ | ⟨hne, hanc⟩
  · exact absurd hk (Nat.not_lt_zero _)
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hi.reach
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hvn : v ∉ blk.phis.map (·.dst) := fun hv => by
    obtain ⟨φ, hφ, hφv⟩ := List.mem_map.mp hv
    exact hSv.not_phi hU hmem (φ := φ) (by simpa [H.HBlock.skel] using hφ) hφv
  obtain ⟨val, hv, hx⟩ : ∃ val, env[v]? = some val ∧ H.evalOp env o = some val := by
    obtain ⟨-, -, hprev⟩ := hi
    cases prev with
    | none =>
      simp only at hprev
      rcases hanc.inv with h | ⟨i, hi', _⟩
      · exact absurd h hne
      · rw [hprev] at hi'; cases hi'
    | some p =>
      obtain ⟨hpr, hedge, -⟩ := hprev
      rcases Steps.DomTree.anc_of_edge (hPre_valid hP) hpr hedge hanc with h | hanc'
      · exact absurd h hne
      · exact ha p rfl v o hl ba hanc' (DefFacts.stmtAt_definedIn hSv)
  refine ⟨val, by rw [enter_get he v hvn]; exact hv, ?_⟩
  cases o with
  | imm n m => exact hx
  | var x =>
    have hxn : x ∉ blk.phis.map (·.dst) := fun hx' =>
      no_clobber_phi hU hroot hre hbs (by simpa [H.HBlock.skel] using hx') hSv hdom (hdx x rfl)
    simp only [H.evalOp] at hx ⊢
    rw [enter_get he x hxn]
    exact hx

/-- A statement of the block: from the point before it to the point after it.  `hid`: a value of `s` that has an alias
    is given the alias's value. -/
theorem alias_succ (hP : hPre f = true) (hW : Wf f L) {structs : List (String × List Ty)} {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {vals : List H.Val} (hα : AliasPoint f L b k e)
    (hbv : H.bindVals structs e s.dsts vals = some e₁)
    (hid : ∀ v o, L.lookup v = some o → v ∈ s.dsts.map (·.1) → ∃ w, vals = [w] ∧ H.evalOp e o = some w) :
    AliasPoint f L b (k + 1) e₁ := by
  intro v o hl hdom
  have hU := uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  obtain ⟨ba, ka, bk, sv, ty, hbl, hsv, hsd, hSv, hdx⟩ := (hW v o hl).stmt
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  by_cases hvm : v ∈ s.dsts.map (·.1)
  · have hSs : StmtAt f.skel b k v := stmtAt_of_hblock hb hs hvm
    obtain ⟨hba, hka⟩ := hSv.unique hU hSs
    subst hba hka
    have hbk : bk = blk := by rw [hb] at hbl; exact (Option.some.inj hbl).symm
    subst hbk
    have hsv' : sv = s := by rw [hs] at hsv; exact (Option.some.inj hsv).symm
    subst hsv'
    obtain ⟨w, hvals, hw⟩ := hid v o hl hvm
    rw [hsd, hvals] at hbv
    have he₁ := DefFacts.bindVals_single hbv
    refine ⟨w, by rw [he₁]; simp, ?_⟩
    cases o with
    | imm n m => exact hw
    | var x =>
      have hxn : x ∉ sv.dsts.map (·.1) := fun hxm =>
        Before.irrefl ((domAt_stmt hU (stmtAt_of_hblock hb hs hxm)).mp (hdx x rfl))
      simp only [H.evalOp] at hw ⊢
      rw [hframe x hxn]
      exact hw
  · have hd : DomAt f.skel f.dom b k v := (domAt_succ hbs hss hdom).resolve_right hvm
    obtain ⟨val, hv, hx⟩ := hα v o hl hd
    refine ⟨val, by rw [hframe v hvm]; exact hv, ?_⟩
    cases o with
    | imm n m => exact hx
    | var x =>
      have hxn : x ∉ s.dsts.map (·.1) := fun hxm =>
        no_clobber_stmt hU hroot hre hSv (stmtAt_of_hblock hb hs hxm) hd (hdx x rfl)
      simp only [H.evalOp] at hx ⊢
      rw [hframe x hxn]
      exact hx

/-- The end of a block: the entry condition of its successors. -/
theorem alias_edge {b : Nat} {blk : HBlock} (hb : f.block? b = some blk) {e : HEnv}
    (hα : AliasPoint f L b blk.body.length e) : AliasBlk f L e (some b) := by
  intro p hp v o hl d hanc hdef
  cases hp
  exact hα v o hl (domAt_end hb hanc hdef)

theorem aliasOp_agree {b k : Nat} {e : HEnv} (hα : AliasPoint f L b k e) {o : Operand}
    (hdom : ∀ u, o = .var u → DomAt f.skel f.dom b k u) : H.evalOp e (aliasOp L o) = H.evalOp e o := by
  cases o with
  | imm n m => rfl
  | var u =>
    simp only [aliasOp]
    cases hl : L.lookup u with
    | none => rfl
    | some x =>
      obtain ⟨val, hv, hx⟩ := hα u x hl (hdom u rfl)
      rw [Option.getD_some, hx]
      simp [H.evalOp, hv]

/-- The operands a statement reads are the same through the aliases. -/
theorem stmt_agree (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e : HEnv}
    (hα : AliasPoint f L b k e) : ∀ o ∈ s.inst.ops, H.evalOp e (aliasOp L o) = H.evalOp e o :=
  fun o ho => aliasOp_agree hα fun u hu =>
    ops_domAt hP hb hr hs o (by rw [← HInst.ops_eq_args]; exact ho) u hu

/-- The operands the terminator reads are the same through the aliases. -/
theorem term_agree (hP : hPre f = true) {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) {e : HEnv} (hα : AliasPoint f L b blk.body.length e) :
    ∀ o ∈ blk.term.ops, H.evalOp e (aliasOp L o) = H.evalOp e o :=
  fun o ho => aliasOp_agree hα fun u hu => term_ops_domAt hP hb hr o ho u hu

/-- The operand a phi takes from the predecessor is the same through the aliases. -/
theorem phi_agree (hP : hPre f = true) (hW : Wf f L) {structs : List (String × List Ty)} {env : HEnv}
    {p b : Nat} {blk : HBlock} (hb : f.block? b = some blk) (hi : BlockInv f structs env (some p) b)
    (ha : AliasBlk f L env (some p)) :
    ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, some p = some q.2 →
      H.evalOp env (aliasOp L q.1) = H.evalOp env q.1 := by
  intro φ hφ q hq hq2
  have hq2' : q.2 = p := (Option.some.inj hq2).symm
  cases hqo : q.1 with
  | imm n m => rfl
  | var u =>
    simp only [aliasOp]
    cases hl : L.lookup u with
    | none => rfl
    | some x =>
      obtain ⟨hpar, hr, hpr, hedge, -⟩ := hi
      have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
      have hid : blk.id = b := by simpa using List.find?_some hb
      have hr' : (f.dom.reach.find? blk.skel.id).isSome = true := by
        simpa [H.HBlock.skel, hid] using hr
      obtain ⟨hphis, -, -⟩ := Steps.ssa_block (hPre_ssa hP) hmem hr'
      have hu := hphis φ (by simpa [H.HBlock.skel] using hφ) q (by simpa [H.HBlock.skel] using hq)
        (by rw [hq2']; exact hpr)
      rw [hqo] at hu
      obtain ⟨ba, ka, bk, s, ty, hbl, hs, hsd, hSv, hdx⟩ := (hW u x hl).stmt
      rcases Steps.phiUseOk_sound (hPre_ids hP) hu with hpar' | ⟨d, hanc, hdef⟩
      · obtain ⟨pp, hpp, hppv⟩ := List.mem_map.mp hpar'
        exact absurd hppv (fun h => by
          exact (hSv.not_param (uniqueDefs_of hP) hpp h))
      · obtain ⟨val, hv, hx⟩ := ha p rfl u x hl d (by rw [← hq2']; exact hanc) hdef
        rw [Option.getD_some, hx]
        simp [H.evalOp, hv]

/-- Entering a block, its phis aliased take the values they took. -/
theorem enter_map (hP : hPre f = true) (hW : Wf f L) {structs : List (String × List Ty)} {env : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : f.block? b = some blk)
    (hi : BlockInv f structs env prev b) (ha : AliasBlk f L env prev) :
    H.enter structs env prev (mapBlock L blk) = H.enter structs env prev blk := by
  rw [enter_phiVals, enter_phiVals]
  have hphis : (mapBlock L blk).phis = blk.phis.map (mapPhi (aliasOp L)) := rfl
  rw [hphis]
  have hagree : ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, prev = some q.2 →
      H.evalOp env (aliasOp L q.1) = H.evalOp env q.1 := by
    intro φ hφ q hq hp
    cases prev with
    | none => cases hp
    | some p => exact phi_agree hP hW hb hi ha φ hφ q hq hp
  rw [phiVals_mapOps' prev blk.phis hagree]
  simp [List.map_map, Function.comp_def, mapPhi]

/-- A statement that gives values and has an alias is an extract of a field of a make, and gives the alias's value. -/
theorem hid_extract {c : H.Ctx} {I : ExecutionEnv} (hP : hPre f = true) (hW : Wf f L) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e : HEnv} {st st₁ : H.State} {vals : List H.Val}
    (hα : AliasPoint f L b k e) (hd : DefPoint (makeSpec c) f b k e) (h : HStep c I e st s (.ok vals st₁)) :
    ∀ v o, L.lookup v = some o → v ∈ s.dsts.map (·.1) → ∃ w, vals = [w] ∧ H.evalOp e o = some w := by
  intro v o hl hvm
  obtain ⟨b₀, k₀, blk₀, s₀, u, j, a, om, ba, ka, blkm, T, ty, args, hb₀, hs₀, hx, hsrc, hbm, hsm, hargs, hao, hda,
    hdom, hdo⟩ := hW v o hl
  have hSv : StmtAt f.skel b k v := stmtAt_of_hblock hb hs hvm
  have hSv₀ : StmtAt f.skel b₀ k₀ v := stmtAt_of_hblock hb₀ hs₀ (by simp [extractOf_dsts hx])
  obtain ⟨hbb, hkk⟩ := hSv.unique (uniqueDefs_of hP) hSv₀
  subst hbb hkk
  have hss : s₀ = s := by
    rw [hb] at hb₀
    cases hb₀
    rw [hs] at hs₀
    exact (Option.some.inj hs₀).symm
  subst hss
  obtain ⟨tyv, -, hinst⟩ := extractOf_inst hx
  have hdomU : DomAt f.skel f.dom b k u :=
    ops_domAt hP hb hr hs (.var u) (by rw [← HInst.ops_eq_args, hinst]; simp [HInst.ops]) u rfl
  cases h with
  | ok hi =>
    rw [hinst] at hi
    obtain ⟨fs, w, hu, hfs, rfl⟩ := stepInst_extract_ok hi
    have hea : e[a]? = some (.agg fs) := by
      rcases srcOf_cases hsrc with ⟨-, rfl⟩ | hlk
      · exact hu
      · obtain ⟨val, h1, h2⟩ := hα u (.var a) hlk hdomU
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
    refine ⟨w, rfl, ?_⟩
    rw [← hao]
    cases om with
    | imm n m => exact hom
    | var x =>
      simp only [aliasOp]
      cases hlx : L.lookup x with
      | none => simpa using hom
      | some o' =>
        obtain ⟨val, h1, h2⟩ := hα x o' hlx (hdom x rfl)
        rw [Option.getD_some, h2]
        simp only [H.evalOp] at hom
        rw [h1] at hom
        exact hom.symm ▸ rfl
  | alloca hs' _ _ _ => rw [hinst] at hs'; cases hs'
  | objAlloc hs' _ _ _ => rw [hinst] at hs'; cases hs'
  | malloc hs' _ _ _ _ _ => rw [hinst] at hs'; cases hs'

/-- A statement that is a call defines no value that has an alias. -/
theorem hid_call (hW : Wf f L) {b k : Nat} {blk : HBlock} {s : HStmt} (hP : hPre f = true)
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) :
    ∀ v o, L.lookup v = some o → v ∈ s.dsts.map (·.1) → False := by
  intro v o hl hvm
  obtain ⟨b₀, k₀, blk₀, s₀, u, j, a, om, ba, ka, blkm, T, ty, args, hb₀, hs₀, hx, -⟩ := hW v o hl
  have hSv : StmtAt f.skel b k v := stmtAt_of_hblock hb hs hvm
  have hSv₀ : StmtAt f.skel b₀ k₀ v := stmtAt_of_hblock hb₀ hs₀ (by simp [extractOf_dsts hx])
  obtain ⟨hbb, hkk⟩ := hSv.unique (uniqueDefs_of hP) hSv₀
  subst hbb hkk
  have hss : s₀ = s := by
    rw [hb] at hb₀
    cases hb₀
    rw [hs] at hs₀
    exact (Option.some.inj hs₀).symm
  subst hss
  obtain ⟨tyv, -, hinst⟩ := extractOf_inst hx
  rw [hinst] at hsi
  cases hsi

end inv

/-! ## The run -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {L : List (Nat × Operand)}

/-- The statements of a block with the aliases substituted run as the original, from a point where the aliases and the
    definitions hold, and they hold at the end. -/
theorem body_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Wf f L) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State}
      {o : BOut H.Val H.State H.Outcome},
      blk.body.drop k = l ++ post → AliasPoint f L b k e → DefPoint (makeSpec c) f b k e →
      ExecBodyO (HLang c I) C e (l.map (HStmt.mapOps (aliasOp L))) st o →
      ExecBodyO (HLang c I) C e l st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ →
          AliasPoint f L b (k + l.length) e₂ ∧ DefPoint (makeSpec c) f b (k + l.length) e₂
  | [], k, post, e, st, o, hd, hα, hdp, h => by
    simp only [List.map_nil] at h
    obtain rfl := S11a.execBody_nil h
    exact ⟨.nil, fun e₂ st₂ h' => by
      obtain ⟨rfl, rfl⟩ := BOut.cont.inj h'
      simpa using ⟨hα, hdp⟩⟩
  | s :: rest, k, post, e, st, o, hd, hα, hdp, h => by
    simp only [List.map_cons] at h
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = rest ++ post := by
      rw [← List.drop_drop, hd]; rfl
    have hag := stmt_agree hP hb hr hsk hα
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g, as, vs, x, hi, ha, hc, rfl⟩
    · have hs' : HStep c I e st s (.ok vs st₁) := hstep_mapOps hag hs
      have hbv' : H.bindVals c.structs e s.dsts vs = some e₁ := hbv
      have hα₁ := alias_succ hP hW hb hr hsk hα hbv' (hid_extract hP hW hb hr hsk hα hdp hs')
      have hd₁ := DefFacts.defPoint_succ hP hb hr hsk hdp hbv' fun hsupp => (makeSpec c).run hsupp hs'
      obtain ⟨hr', hend⟩ := body_map hP hW hb hr rest hd' hα₁ hd₁ hrr
      refine ⟨.step hs' hbv' hr', fun e₂ st₂ h' => ?_⟩
      have := hend e₂ st₂ h'
      rwa [show k + 1 + rest.length = k + (s :: rest).length by simp; omega] at this
    · exact ⟨.halt (hstep_mapOps hag hs), fun _ _ h' => by cases h'⟩
    · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (aliasOp L) as₀
          (fun o ho => hag o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      have hbv' : H.bindVals c.structs e s.dsts rs = some e₁ := hbv
      have hα₁ := alias_succ hP hW hb hr hsk hα hbv' fun v o hl hvm => (hid_call hW hP hb hsk hsi v o hl hvm).elim
      have hd₁ := DefFacts.defPoint_succ hP hb hr hsk hdp hbv' fun hsupp => by
        rcases s with ⟨ds, i⟩
        simp only at hsi
        subst hsi
        simp [makeSpec, makeSupp] at hsupp
      obtain ⟨hr', hend⟩ := body_map hP hW hb hr rest hd' hα₁ hd₁ hrr
      refine ⟨.call (hSyn_call.mpr hsi) ha' hc hbv' hr', fun e₂ st₂ h' => ?_⟩
      have := hend e₂ st₂ h'
      rwa [show k + 1 + rest.length = k + (s :: rest).length by simp; omega] at this
    · obtain ⟨as₀, hsi, rfl⟩ := S11a.HInst.mapOps_eq_call (g := aliasOp L) (i := s.inst) hi
      have ha' : as₀.mapM (H.evalOp e) = some vs := by
        rw [← mapM_agree (H.evalOp e) (H.evalOp e) (aliasOp L) as₀
          (fun o ho => hag o (by simp [hsi, HInst.ops, Inst.args, ho]))]
        exact ha
      exact ⟨.callHalt (hSyn_call.mpr hsi) ha' hc, fun _ _ h' => by cases h'⟩

theorem block_mapFunc {id : Nat} {b' : HBlock} (h : hSyn.block? (mapFunc L f) id = some b') :
    ∃ b, hSyn.block? f id = some b ∧ b' = mapBlock L b := by
  simp only [Syn.block?, hSyn, mapFunc] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none => simp [Function.comp_def, mapBlock, hf] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [Function.comp_def, mapBlock, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

/-- What a block state of a run of `f` has: the definedness, the aliases and the definitions. -/
def AInv (f : HFunc) (L : List (Nat × Operand)) (structs : List (String × List Ty)) (s : (HLang c I).BState) : Prop :=
  BlockInv f structs s.1 s.2.1 s.2.2.1 ∧ AliasBlk f L s.1 s.2.1 ∧ DefBlk (makeSpec c) f s.1 s.2.1

/-- One block of the output is one of the input, from the same state, and the next state has the invariant. -/
theorem oneBlock_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Wf f L)
    {s : (HLang c I).BState} {n : Next (HLang c I)} (hinv : AInv (c := c) (I := I) f L c.structs s)
    (h : OneBlock (HLang c I) C (mapFunc L f) s n) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → AInv (c := c) (I := I) f L c.structs t := by
  obtain ⟨env, prev, id, st⟩ := s
  obtain ⟨hbi, hal, hdf⟩ := hinv
  -- the part the four cases share
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? (mapFunc L f) id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, f.block? id = some b ∧ b' = mapBlock L b ∧ (HLang c I).enter env prev b = some env₁ ∧
        ExecBodyO (HLang c I) C env₁ b.body st o ∧
        ∀ e₂ st₂, o = .cont e₂ st₂ →
          AliasPoint f L id b.body.length e₂ ∧ DefPoint (makeSpec c) f id b.body.length e₂ := by
    intro b' env₁ o hb he hbody
    obtain ⟨b, hb₀, rfl⟩ := block_mapFunc hb
    have hb₀' : f.block? id = some b := hb₀
    have he₀ : H.enter c.structs env prev b = some env₁ := by
      rw [← enter_map hP hW hb₀' hbi hal, enter_eq c I]; exact he
    have hα₀ := alias_zero hP hW hb₀' hbi hal he₀
    have hd₀ := DefFacts.defPoint_zero hP hb₀' hbi hdf he₀
    have hrch := hbi.reach
    obtain ⟨hbody', hend⟩ := body_map hP hW hb₀' hrch b.body (k := 0) (post := []) (by simp) hα₀ hd₀ hbody
    exact ⟨b, hb₀', rfl, by rw [← enter_eq c I]; exact he₀, hbody', fun e₂ st₂ h => by
      simpa using hend e₂ st₂ h⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hα, hdp⟩ := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hb₀ hbi.reach hα)] at ht'
    have hone : OneBlock (HLang c I) C f (env, prev, id, st) (.next (_, some id, _, _)) :=
      .goto hb₀ he₀ hbody₀ ht'
    exact ⟨hone, fun t ht => by
      cases ht
      exact ⟨oneBlock_inv hP hbi hone, alias_edge hb₀ hα, DefFacts.defPoint_edge hb₀ hdp⟩⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hα, -⟩ := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hb₀ hbi.reach hα)] at ht'
    exact ⟨.ret hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hα, -⟩ := hend _ _ rfl
    have ht' : hTRes _ (H.stepTerm I _ _ (b.term.mapOps (aliasOp L))) = some _ := ht
    rw [stepTerm_mapOps I _ _ b.term (term_agree hP hb₀ hbi.reach hα)] at ht'
    exact ⟨.halt hb₀ he₀ hbody₀ ht', fun t ht => by cases ht⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl, he₀, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he₀ hbody₀, fun t ht => by cases ht⟩

theorem execBlocks_map {C : CallRel (HLang c I)} (hP : hPre f = true) (hW : Wf f L)
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C (mapFunc L f) s o) :
    AInv (c := c) (I := I) f L c.structs s → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hinv
    obtain ⟨h₁', hnext⟩ := oneBlock_map hP hW hinv h₁
    exact .next h₁' (ih (hnext _ rfl))
  | done h₁ =>
    intro hinv
    exact .done (oneBlock_map hP hW hinv h₁).1

/-- The aliases substituted: the same behaviour, for any calls. -/
theorem aliasSim (hP : hPre f = true) (hW : Wf f L) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L f) f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (mapFunc L f) C C' hC ρ args' args st' st
    o' ha hs h
  have he' : (f.blocks.map (mapBlock L)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = mapBlock L b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  have hp' : H.bindVals c.structs {} f.params args = some env := hp
  exact ⟨og, ⟨b, env, hb, hp, execBlocks_map hP hW hr
    ⟨entry_inv hP hb hp', ⟨(fun p hp => by cases hp), fun p hp => by cases hp⟩⟩⟩, hog⟩

end sim

/-! ## The check -/

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {f₁ f₂ : HFunc}
    (h : checkFunc structs globals f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ := by
  simp only [checkFunc, Bool.and_eq_true] at h
  obtain ⟨⟨hP, hW⟩, hA⟩ := h
  exact FuncSim.trans_eqWith (AdceH.checkFunc_sound hA c I hc hg) (aliasSim hP (wf_of_aliasWf hP hW) c I)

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
