import Fe.Sonatina.Cfg.EnvFacts
import Fe.Sonatina.Cfg.Scope
import Fe.Sonatina.Stage3.Steps.AliasGen
import Fe.Sonatina.Stage3.Steps.DefFacts
import Fe.Sonatina.Stage3.Steps.AggAlias

/-!
# `bitcast (bitcast x i256) i1` is `x` (`scalar_canonicalize`, `s3/aggcomb`)

`scalar_canonicalize` replaces each use of `u = bitcast t i1`, where `t = bitcast x i256` and `x` is a value declared `i1` (or an
`i1` immediate), by `x`: `eq u 1.i1` becomes `eq x 1.i1`, `br u` becomes `br x`, in any block, in phis and calls too, and the
casts that are then dead go (`AdceH`).  It is the alias of `AliasGen`: `u ↦ x` located at the definition of `u`.

**Why it is an identity.**  A value that fits `i1` is `.int 1 b` with `b < 2`; `bitcast` of it to `i256` is `.int 256 b`
(`CastOp.eval` wraps to the target width), and back to `i1` is `.int 1 (b % 2)`, which is `.int 1 b`.  Everything else is not an
identity: `x` of another width (`x : i8` with `b ≥ 2`: the round trip keeps the low bit only) is refused, `x` a pointer does not fit
`i1` (the declaration says `i1`, and `EnvFits` says the value fits it: a pointer does not), an immediate of `i1` is `0` or `1`.
So the client's fact (`P`) is `EnvFits` and the definition fact of the inner cast (`DefFacts.DefPoint` of `castSpec`), whose `run`
is the one that reads `EnvFits` (`DefSpec.Q`).
-/

namespace Fe.Sonatina.Stage3.Place.CastAlias

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AliasGen (LocatedDef AliasPoint same_stmt mem_of_idx completes_of_idx)
open Fe.Sonatina.Stage3.Place.AggAlias (useOk_dom)

/-! ## The statements -/

/-- `u = bitcast t i1`: `(u, t)`. -/
def outerOf (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(u, .int 1)], .base (.cast .bitcast (.var t) (.int 1)) => some (u, t)
  | _, _ => none

/-- What an operand of the inner cast is: a value declared `i1`, or an `i1` immediate below 2. -/
def OpOk (D : List (Nat × Ty)) (o : Operand) : Prop :=
  (∃ x, o = .var x ∧ (x, Ty.int 1) ∈ D) ∨ ∃ c, o = .imm 1 c ∧ c < 2

instance (D : List (Nat × Ty)) (o : Operand) : Decidable (OpOk D o) := by
  unfold OpOk
  cases o with
  | var x => exact decidable_of_iff ((x, Ty.int 1) ∈ D) (by simp)
  | imm w c => exact decidable_of_iff (w = 1 ∧ c < 2) (by simp)

/-- `t = bitcast o i256`, `o` a value declared `i1` or an `i1` immediate below 2: `(t, o)`. -/
def innerOf (D : List (Nat × Ty)) (s : HStmt) : Option (Nat × Operand) :=
  match s.dsts, s.inst with
  | [(t, .int 256)], .base (.cast .bitcast o (.int 256)) => if decide (OpOk D o) then some (t, o) else none
  | _, _ => none

theorem outerOf_eq {s : HStmt} {u t : Nat} (h : outerOf s = some (u, t)) :
    s = ⟨[(u, .int 1)], .base (.cast .bitcast (.var t) (.int 1))⟩ := by
  rcases s with ⟨ds, i⟩
  unfold outerOf at h
  split at h
  · next u' t' hd hi =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only at hd hi
    rw [hd, hi]
  · cases h

theorem innerOf_eq {D : List (Nat × Ty)} {s : HStmt} {t : Nat} {o : Operand} (h : innerOf D s = some (t, o)) :
    s = ⟨[(t, .int 256)], .base (.cast .bitcast o (.int 256))⟩ ∧ OpOk D o := by
  rcases s with ⟨ds, i⟩
  unfold innerOf at h
  split at h
  · next t' o' hd hi =>
    split at h
    · next hok =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only at hd hi
      exact ⟨by rw [hd, hi], of_decide_eq_true hok⟩
    · cases h
  · cases h

/-! ## The aliases of a pair -/

/-- The inner casts of `g`: `(t, o)` for `t = bitcast o i256` as `innerOf` reads it. -/
def innersOf (g : HFunc) : List (Nat × Operand) :=
  let D := Cfg.declsOf g
  g.blocks.flatMap fun b => b.body.filterMap (innerOf D)

/-- The outer casts of `g` that `f₂` no longer defines: `(u, t)`. -/
def lost (g f₂ : HFunc) : List (Nat × Nat) :=
  let ids₂ := f₂.idSet
  g.blocks.flatMap fun b => b.body.filterMap fun s => match outerOf s with
    | some (u, t) => if inSet ids₂ u then none else some (u, t)
    | none => none

/-- The aliases of the casts `f₂` lost: `u ↦ o` when `t = bitcast o i256` is an inner cast of `g`. -/
def aliases (g f₂ : HFunc) : List (Nat × Operand) :=
  let I := Steps.NatMap.ofList (innersOf g)
  (lost g f₂).filterMap fun (u, t) => (I.find? t).map fun o => (u, o)

/-- `u ↦ o` is an entry the proof can use: `u = bitcast t i1` is a statement of `g`, `t = bitcast o i256` is an inner cast, `o` is
    not itself aliased, and `o` is in scope at `u`'s statement. -/
def entryOk (g : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (I : Steps.NatMap Operand)
    (L : List (Nat × Operand)) (u : Nat) (o : Operand) : Bool :=
  g.blocks.any fun b => b.body.zipIdx.any fun p => match outerOf p.1 with
    | some (u', t) => u' == u && I.find? t == some o && aliasOp L o == o && useOk D T b.id p.2 o
    | none => false

def castWf (g : HFunc) (L : List (Nat × Operand)) : Bool :=
  let S := DomScope.of g
  let I := Steps.NatMap.ofList (innersOf g)
  L.all fun p => entryOk g S.defs S.dom I L p.1 p.2

/-- The check of a pair: `g` is well formed, its variables declared once, the entries are the casts of `g` `f₂` lost, and `f₂` is
    `g` with them substituted and the dead statements removed.  (No entry: refused, so that `AdceH` alone decides such pairs.) -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (g f₂ : HFunc) : Bool :=
  let L := aliases g f₂
  !L.isEmpty && hPre g && decide (DeclsNodup g) && castWf g L && AdceH.checkFunc structs globals (mapFunc L g) f₂

def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (g f₂ : HFunc) : Option String :=
  let L := aliases g f₂
  if L.isEmpty then some "no bitcast chain lost"
  else if !hPre g then some "the input fails hPre"
  else if !decide (DeclsNodup g) then some "a variable is declared twice"
  else if !castWf g L then some "a value the output lost is not `bitcast (bitcast x i256) i1` of a value declared i1 in scope"
  else AdceH.whyFunc structs globals (mapFunc L g) f₂

/-! ## What the check gives -/

/-- An entry of `L`: the statement `k` of block `b` of `g` is `u = bitcast t i1`, `t = bitcast o i256` is a statement of `g`
    (`innerOf`), and `o` is in scope at `u`'s statement. -/
def Wf (g : HFunc) (L : List (Nat × Operand)) : Prop :=
  ∀ u o, L.lookup u = some o → ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (t : Nat) (ba ka : Nat) (blki : HBlock) (si : HStmt),
    g.block? b = some blk ∧ blk.body[k]? = some s ∧ outerOf s = some (u, t) ∧ g.block? ba = some blki ∧
    blki.body[ka]? = some si ∧ innerOf (Cfg.declsOf g) si = some (t, o) ∧ (∀ x, o = .var x → DomAt g.skel g.dom b k x)

theorem mem_innersOf {g : HFunc} (hP : hPre g = true) {t : Nat} {o : Operand} (h : (innersOf g).lookup t = some o) :
    ∃ (ba ka : Nat) (blki : HBlock) (si : HStmt), g.block? ba = some blki ∧ blki.body[ka]? = some si ∧
      innerOf (Cfg.declsOf g) si = some (t, o) := by
  have hm := Steps.mem_of_lookup h
  unfold innersOf at hm
  obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨s, hs, hso⟩ := List.mem_filterMap.mp hm
  obtain ⟨ka, hka⟩ := List.mem_iff_getElem?.mp hs
  exact ⟨b.id, ka, b, s, hblock?_of_mem hP hb, hka, hso⟩

theorem wf_of_castWf {g : HFunc} (hP : hPre g = true) {L : List (Nat × Operand)} (h : castWf g L = true) : Wf g L := by
  intro u o hl
  have hm := Steps.mem_of_lookup hl
  unfold castWf at h
  have he0 := List.all_eq_true.mp h (u, o) hm
  unfold entryOk at he0
  obtain ⟨b, hbm, he1⟩ := List.any_eq_true.mp he0
  obtain ⟨⟨s, k⟩, hsk, he2⟩ := List.any_eq_true.mp he1
  have hs : b.body[k]? = some s := List.mem_zipIdx_iff_getElem?.mp hsk
  have hb := hblock?_of_mem hP hbm
  cases hx : outerOf s with
  | none => simp [hx] at he2
  | some r =>
    obtain ⟨u', t⟩ := r
    have he3 : (u' == u && (innersOf g).lookup t == some o && aliasOp L o == o &&
        useOk (Steps.defsOf g.skel) g.dom b.id k o) = true := by
      simpa [hx, DomScope.defs_of, DomScope.dom_of, Steps.NatMap.find?_ofList] using he2
    simp only [Bool.and_eq_true, beq_iff_eq] at he3
    obtain ⟨⟨⟨hu, hin⟩, -⟩, huse⟩ := he3
    subst hu
    obtain ⟨ba, ka, blki, si, hbl, hbody, hsi⟩ := mem_innersOf hP hin
    exact ⟨b.id, k, b, s, t, ba, ka, blki, si, hb, hs, hx, hbl, hbody, hsi, useOk_dom hP huse⟩

theorem Wf.locatedDef {g : HFunc} {L : List (Nat × Operand)} (hW : Wf g L) : LocatedDef g L := fun v o hl => by
  obtain ⟨b, k, blk, s, t, ba, ka, blki, si, hb, hs, hx, -, -, -, hdo⟩ := hW v o hl
  exact ⟨b, k, blk, s, hb, hs, by rw [outerOf_eq hx]; simp, hdo⟩

/-! ## The definition of the inner cast -/

/-- A value that fits `i1`: `.int 1 b`, `b < 2`. -/
theorem fits_i1 {structs : List (String × List Ty)} {v : H.Val} (h : v.fitsIn structs (.int 1) = true) :
    ∃ b, v = .int 1 b ∧ b < 2 := by
  cases v with
  | int bits n =>
    simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hn⟩ := h
    exact ⟨n, rfl, by simpa using hn⟩
  | ptr b o => simp [H.Val.fitsIn] at h
  | agg fs => simp [H.Val.fitsIn, Ty.fieldTys] at h
  | cref ty g p => simp [H.Val.fitsIn] at h

/-- The value of the inner cast: an `i1` below 2 as an `i256`. -/
def castInt : Option H.Val → Option H.Val
  | some (.int 1 b) => if b < 2 then some (.int 256 b) else none
  | _ => none

theorem castInt_eq {v : Option H.Val} {w : H.Val} (h : castInt v = some w) :
    ∃ b, v = some (.int 1 b) ∧ b < 2 ∧ w = .int 256 b := by
  unfold castInt at h
  split at h
  · next b =>
    split at h
    · next hlt => cases h; exact ⟨b, rfl, hlt, rfl⟩
    · cases h
  · cases h

theorem wrap_of_lt {w b : Nat} (hb : b < 2 ^ w) : wrap w b = b := by
  unfold wrap
  have h : ((b : Int) % (2 ^ w : Int)) = b := Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hb)
  rw [h]
  simp

/-- `bitcast` of an integer to a width its value fits is the same value at that width. -/
theorem castVal_bitcast_int (st : H.State) {bits b w : Nat} (hb : b < 2 ^ w) (hw : w ∈ H.widths) :
    H.castVal st .bitcast (.int bits b) (.int w) = some (.int w b) := by
  have hv : H.Ty.value (.int w) = true := by simpa [H.Ty.value] using hw
  simp [H.castVal, hv, CastOp.eval, wrap_of_lt hb, H.State.word, H.Val.word, Ty.bits]

theorem stepInst_cast_in {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {o : Operand} {b : Nat}
    (hev : H.evalOp e o = some (.int 1 b)) (hlt : b < 2) :
    H.stepInst c I e st (.base (.cast .bitcast o (.int 256))) = .ok [.int 256 b] st := by
  have hb : b < 2 ^ 256 := lt_of_lt_of_le hlt (by decide)
  simp [H.stepInst, hev, H.Val.isScalar, castVal_bitcast_int st hb (by decide)]

theorem stepInst_cast_back {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {t : Nat} {b : Nat}
    (hev : e[t]? = some (.int 256 b)) (hlt : b < 2) :
    H.stepInst c I e st (.base (.cast .bitcast (.var t) (.int 1))) = .ok [.int 1 b] st := by
  simp [H.stepInst, H.evalOp, hev, H.Val.isScalar, castVal_bitcast_int st (b := b) (w := 1) (by simpa using hlt) (by decide)]

theorem stepInst_cast_none {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {o : Operand} {ty : Ty}
    (hev : H.evalOp e o = none) :
    ∃ w, H.stepInst c I e st (.base (.cast .bitcast o ty)) = .stuck w := by
  simp [H.stepInst, hev]

/-- The spec of the inner casts: the value of `t = bitcast o i256` is the `i256` the `i1` `o` is. -/
def castSpec (c : H.Ctx) (g : HFunc) : DefSpec c where
  supp s := (innerOf (Cfg.declsOf g) s).isSome
  val s e _ := match s.inst with
    | .base (.cast _ o _) => castInt (H.evalOp e o)
    | _ => none
  Q e := EnvFits c.structs g e
  single {s} h := by
    obtain ⟨⟨t, o⟩, hs⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rfl, -⟩ := innerOf_eq hs
    exact ⟨t, .int 256, rfl⟩
  run {I e st st' s vals} h hQ hs := by
    obtain ⟨⟨t, o⟩, hso⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rfl, hok⟩ := innerOf_eq hso
    cases hs with
    | ok hi =>
      cases hev : H.evalOp e o with
      | none =>
        obtain ⟨w, hw⟩ := stepInst_cast_none (c := c) (I := I) (e := e) (st := st) (ty := .int 256) hev
        rw [hw] at hi; cases hi
      | some v =>
        obtain ⟨b, rfl, hlt⟩ : ∃ b, v = .int 1 b ∧ b < 2 := by
          rcases hok with ⟨x, rfl, hx⟩ | ⟨c', rfl, hc⟩
          · exact fits_i1 (hQ x (.int 1) v hx (by simpa [H.evalOp] using hev))
          · simp only [H.evalOp, Option.some.injEq] at hev
            subst hev
            exact ⟨c', rfl, hc⟩
        rw [stepInst_cast_in hev hlt] at hi
        cases hi
        exact ⟨.int 256 b, by simp [hev, castInt, hlt], rfl⟩
    | alloca hs' => cases hs'
    | objAlloc hs' => cases hs'
    | malloc hs' => cases hs'
  agree {s e e' _} h hn := by
    obtain ⟨⟨t, o⟩, hso⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨rfl, -⟩ := innerOf_eq hso
    simp only
    have : H.evalOp e' o = H.evalOp e o := by
      cases o with
      | imm _ _ => rfl
      | var x => exact hn (.var x) (by simp [HInst.ops, Inst.args]) x (by simp [Operand.ids])
    rw [this]
  stab _ _ _ := rfl

/-! ## The aliases, a client of `AliasGen` -/

section inv

variable {g : HFunc} {L : List (Nat × Operand)}

/-- A statement that gives values and defines a value that has an alias is the outer cast, and gives the alias's value. -/
theorem hid_outer {c : H.Ctx} {I : ExecutionEnv} (hP : hPre g = true) (hW : Wf g L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {e : HEnv} {st st₁ : H.State} {vals : List H.Val}
    (hd : DefPoint (castSpec c g) g b k e st) (h : HStep c I e st s (.ok vals st₁)) :
    ∀ v o, L.lookup v = some o → ∀ i : Nat, (s.dsts[i]?).map (·.1) = some v →
      ∃ w, vals[i]? = some w ∧ H.evalOp e o = some w := by
  intro v o hl i hi
  obtain ⟨b₀, k₀, blk₀, s₀, t, ba, ka, blki, si, hb₀, hs₀, hx, hbi, hsi, hin, hdo⟩ := hW v o hl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb₀ hs₀ (by rw [outerOf_eq hx]; simp) hb hs (mem_of_idx hi)
  have hseq := outerOf_eq hx
  subst hseq
  obtain rfl : i = 0 := by
    cases i with
    | zero => rfl
    | succ i => simp at hi
  have hdomT : DomAt g.skel g.dom b k t :=
    ops_domAt hP hb hr hs (.var t) (by rw [← HInst.ops_eq_args]; simp [HInst.ops, Inst.args]) t rfl
  have hsupp : (castSpec c g).supp si = true := by simp [castSpec, hin]
  obtain ⟨hsio, -⟩ := innerOf_eq hin
  obtain ⟨-, w, hw, hv⟩ := hd ba ka blki si hbi hsi hsupp t (by rw [hsio]; simp) hdomT
  have hv' : castInt (H.evalOp e o) = some w := by rw [hsio] at hv; exact hv
  obtain ⟨b', hev, hlt, rfl⟩ := castInt_eq hv'
  cases h with
  | ok hi' =>
    rw [stepInst_cast_back hw hlt] at hi'
    cases hi'
    exact ⟨.int 1 b', by simp, hev⟩
  | alloca hs' => cases hs'
  | objAlloc hs' => cases hs'
  | malloc hs' => cases hs'

/-- A call defines no value that has an alias. -/
theorem hid_call (hP : hPre g = true) (hW : Wf g L) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hs : blk.body[k]? = some s) {f : String} {as : List Operand}
    (hsi : s.inst = .base (.call f as)) {v : Nat} {o : Operand} (hl : L.lookup v = some o)
    (hvm : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨b₀, k₀, blk₀, s₀, t, -, -, -, -, hb₀, hs₀, hx, -⟩ := hW v o hl
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt hP hb₀ hs₀ (by rw [outerOf_eq hx]; simp) hb hs hvm
  rw [outerOf_eq hx] at hsi
  cases hsi

/-- The definition of the inner casts and `EnvFits` along a run: the client of the aliases.  `castSpec` reads no state, so the
    definition fact holds at every state. -/
def client {c : H.Ctx} {I : ExecutionEnv} (hP : hPre g = true) (hn : DeclsNodup g) (hW : Wf g L) :
    AliasGen.Client g L c I where
  P b k e := (∀ st, DefPoint (castSpec c g) g b k e st) ∧ EnvFits c.structs g e
  stepOk hb hr hs _ hd hst hbv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (castSpec c g).run hsupp hd.2 hst; ⟨w, hw, hv⟩,
      EnvFits.bindVals hn (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2 hbv⟩
  stepCall hb hr hs _ hd hsi hbv :=
    ⟨fun _ => DefFacts.defPoint_succ hP hb hr hs (hd.1 _) hbv fun hsupp => by
      simp [castSpec, innerOf, hsi] at hsupp,
      EnvFits.bindVals hn (fun _ hd' => declsOf_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd') hd.2 hbv⟩
  hidStep hb hr hs _ hd hst hbv :=
    completes_of_idx hP hW.locatedDef.mix hb hr hs hbv (hid_outer hP hW hb hr hs (hd.1 _) hst)
  hidCall hb hr hs _ _ hsi hbv := completes_of_idx hP hW.locatedDef.mix hb hr hs hbv
    fun _ _ hl _ hj => (hid_call hP hW hb hs hsi hl (mem_of_idx hj)).elim
  Pb e prev _ := (∀ st, DefBlk (castSpec c g) g e st prev) ∧ EnvFits c.structs g e
  zero hb hi _ hpb he :=
    ⟨fun _ => DefFacts.defPoint_zero hP hb hi (hpb.1 _) he,
      EnvFits.enter hn (List.mem_of_find?_eq_some hb) hpb.2 (by rw [← enter_eq c I]; exact he)⟩
  edge hb _ _ hd _ := ⟨fun _ => DefFacts.defPoint_edge hb (hd.1 _), hd.2⟩
  init _ hbv := ⟨(fun _ _ hp => by cases hp), EnvFits.entry (I := I) hn hbv⟩

/-- The aliases substituted: the same behaviour, for any calls. -/
theorem aliasSim (hP : hPre g = true) (hn : DeclsNodup g) (hW : Wf g L) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L g) g :=
  AliasGen.aliasSim_gen hP hW.locatedDef.located (hW.locatedDef.covered hP) (client hP hn hW)

end inv

/-! ## The check -/

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {g f₂ : HFunc}
    (h : checkFunc structs globals g f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ g := by
  simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, hP⟩, hn⟩, hW⟩, hA⟩ := h
  exact FuncSim.trans_eqWith (AdceH.checkFunc_sound hA c I hc hg) (aliasSim hP hn (wf_of_castWf hP hW) c I)

end Fe.Sonatina.Stage3.Place.CastAlias
