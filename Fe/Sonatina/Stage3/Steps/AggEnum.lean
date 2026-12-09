import Fe.Sonatina.Stage3.Steps.AggSplit

/-!
# The enum reads and asserts of `aggregate_combine` (`s4/passes`, AC-ENUM)

`aggregate_combine` folds the reads of an enum made in the function, `u = enum.make E V args`:

* `v = enum.tag u` becomes the immediate tag `V` (as `V.enumtag(@E)`, the result's width), `v = enum.is_variant u V'` the
  immediate `1` or `0`, `v = enum.extract u V' k` the field operand `args[k]`: the uses of `v` read the alias (`AliasGen`, entries
  `EnumEntry`, `hid_enum`), and a `br_table` on the tag reads the immediate;
* `enum.assert_variant u V` is removed (`dropFunc`, `dropSim`).  It gives nothing or is `ub` where `u` is bound to a value of the
  enum it is declared at (`PointInv`): the input that halts `ub` there excuses the output, so neither the make nor the variant is
  checked, and the same removal serves an enum phi's asserts.

Each read is checked at the make its enum is (directly, or through an alias of class A: `srcOf`), from the make's definition
(`enumSpec`: the value of `u` is `agg [V at the tag's width, agg (args' values)]`):

* the tag is `V` at the width of the enum's tags, which the result is declared at (`bindVals` fits the value to it);
* the extract of another variant than `V` is `ub`, so its alias is never read: no check of the variant.
-/

namespace Fe.Sonatina.Stage3.Place.AggEnum

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AggAlias (srcOf)
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)

/-! ## The reads -/

/-- The enum makes of `g`: `u ↦ (V, args)` for `u = enum.make E V args`. -/
def makesOf (g : HFunc) : List (Nat × Nat × List AggArg) :=
  g.blocks.flatMap fun b => b.body.filterMap fun s => match s.dsts, s.inst with
    | [(u, _)], .enumMake _ V args => some (u, V, args)
    | _, _ => none

/-- A read of the enum `u` that defines `v`: `enum.tag u`, `enum.is_variant u V'` or `enum.extract u V' k`. -/
def readOf (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .enumTag (.var u) => some (v, u)
  | [(v, _)], .enumIsVariant (.var u) _ => some (v, u)
  | [(v, _)], .enumExtract (.var u) _ _ => some (v, u)
  | _, _ => none

/-- The field operand an extract `s` reads of the fields `args`: field `k`, if an operand. -/
def fieldOf (s : HStmt) (args : List AggArg) : Option Operand :=
  match s.inst with
  | .enumExtract _ _ k => match args[k]? with
    | some (.op o) => some o
    | _ => none
  | _ => none

/-- The operand the read `s` gives of `enum.make E V args`: the tag `V` at the width the result is declared at, whether the
    variant is `V`, the field (followed through `L`). -/
def aliasOf (L : List (Nat × Operand)) (s : HStmt) (V : Nat) (args : List AggArg) : Option Operand :=
  match s.dsts, s.inst with
  | [(_, .int W)], .enumTag _ => some (.imm W V)
  | [_], .enumIsVariant _ V' => some (.imm 1 (if V == V' then 1 else 0))
  | [_], .enumExtract .. => (fieldOf s args).map (aliasOp L)
  | _, _ => none

/-- The alias of the read `s` under `L`: the make its enum is (`srcOf`), the operand the read gives of it. -/
def resolve (M : List (Nat × Nat × List AggArg)) (L : List (Nat × Operand)) (s : HStmt) : Option (Nat × Operand) :=
  (readOf s).bind fun t => (srcOf L t.2).bind fun a => (M.lookup a).bind fun m => (aliasOf L s m.1 m.2).map (t.1, ·)

/-- The reads of `g` whose result `f₂` no longer has. -/
def lostReads (g f₂ : HFunc) : List HStmt :=
  let I₂ := idSet f₂
  g.blocks.flatMap fun b => b.body.filter fun s => (readOf s).any fun t => (I₂.find? t.1).isNone

/-- `v ↦ o` is the entry of a read the proof can use: `v` is the result of a read at `(b, k)` of `g` whose enum is the make `a`
    (through `L`), `o` the operand the read gives of it; `a`, `o` and the field read are in scope at the read.  The variant `V'` of
    `enum.extract u V' k` is not checked against the make's `V`: an extract of another variant is `ub` in the input
    (`H/Inst.lean:626`), which excuses whatever the output's alias gives there. -/
def enumOk (g : HFunc) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree) (M : List (Nat × Nat × List AggArg))
    (L : List (Nat × Operand)) (v : Nat) (o : Operand) : Bool :=
  g.blocks.any fun b => b.body.zipIdx.any fun (s, k) => match readOf s with
    | some (v', u) => v' == v && (srcOf L u).any fun a => (M.lookup a).any fun m =>
        aliasOf L s m.1 m.2 == some o && useOk D Tr b.id k (.var a) && useOk D Tr b.id k o &&
          (fieldOf s m.2).all fun om => useOk D Tr b.id k om
    | none => false

/-- `aliasOf` looking up aliases in a `NatMap` (`aliasOfM_eq`). -/
def aliasOfM (LM : Steps.NatMap Operand) (s : HStmt) (V : Nat) (args : List AggArg) : Option Operand :=
  match s.dsts, s.inst with
  | [(_, .int W)], .enumTag _ => some (.imm W V)
  | [_], .enumIsVariant _ V' => some (.imm 1 (if V == V' then 1 else 0))
  | [_], .enumExtract .. => (fieldOf s args).map (ImmFold.aliasOpM LM)
  | _, _ => none

theorem aliasOfM_eq (L : List (Nat × Operand)) (s : HStmt) (V : Nat) (args : List AggArg) :
    aliasOfM (Steps.NatMap.ofList L) s V args = aliasOf L s V args := by
  simp only [aliasOfM, aliasOf, ImmFold.aliasOpM_eq]

/-- `resolve` using precomputed `NatMap`s for `M` and `L`. -/
def resolveM (MM : Steps.NatMap (Nat × List AggArg)) (LM : Steps.NatMap Operand) (s : HStmt) : Option (Nat × Operand) :=
  (readOf s).bind fun t => (AggAlias.srcOfM LM t.2).bind fun a => (MM.find? a).bind fun m => (aliasOfM LM s m.1 m.2).map (t.1, ·)

/-- `enumOk` using precomputed `defMap`, enum makes map, and `L` map (`enumOk_of_M`). -/
def enumOkM (dm : Steps.NatMap (Nat × Nat × HStmt)) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (MM : Steps.NatMap (Nat × List AggArg)) (LM : Steps.NatMap Operand) (v : Nat) (o : Operand) : Bool :=
  match dm.find? v with
  | some (bid, k, s) => match readOf s with
    | some (v', u) => v' == v && (AggAlias.srcOfM LM u).any fun a => (MM.find? a).any fun m =>
        aliasOfM LM s m.1 m.2 == some o && useOk D Tr bid k (.var a) && useOk D Tr bid k o &&
          (fieldOf s m.2).all fun om => useOk D Tr bid k om
    | none => false
  | none => false

theorem enumOk_of_M {g : HFunc} {D : Steps.NatMap Steps.Def} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    {v : Nat} {o : Operand}
    (h : enumOkM g.defMap D Tr (Steps.NatMap.ofList (makesOf g)) (Steps.NatMap.ofList L) v o = true) :
    enumOk g D Tr (makesOf g) L v o = true := by
  unfold enumOkM at h
  cases hdm : g.defMap.find? v with
  | none => rw [hdm] at h; cases h
  | some q =>
    obtain ⟨bid, k, s⟩ := q
    rw [hdm] at h
    dsimp only at h
    obtain ⟨blk, hbm, hbid, hget, _⟩ := HFunc.defMap_mem hdm
    subst hbid
    unfold enumOk
    refine List.any_eq_true.mpr ⟨blk, hbm, List.any_eq_true.mpr ⟨(s, k), List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩⟩
    cases hr : readOf s with
    | none => rw [hr] at h; cases h
    | some t =>
      obtain ⟨v', u⟩ := t
      rw [hr] at h
      simpa only [hr, AggAlias.srcOfM_eq, Steps.NatMap.find?_ofList, aliasOfM_eq] using h

/-! ## The asserts -/

/-- `enum.assert_variant u V`: `(u, V)`. -/
def assertOf (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [], .enumAssertVariant (.var u) V => some (u, V)
  | _, _ => none

/-- The statements of block `b` the output keeps: all but the asserts its block `b` does not have. -/
def keepOf (f₂ : HFunc) (b : Nat) (s : HStmt) : Bool :=
  (assertOf s).isNone || (f₂.block? b).any fun bb => bb.body.contains s

/-- `keepOf` using a precomputed `blockMap` of `f₂`. -/
def keepOfM (bm₂ : Steps.NatMap HBlock) (b : Nat) (s : HStmt) : Bool :=
  (assertOf s).isNone || (bm₂.find? b).any fun bb => bb.body.contains s

/-- A block without the statements `K` drops. -/
def dropBlk (K : Nat → HStmt → Bool) (b : HBlock) : HBlock := { b with body := b.body.filter (K b.id) }

/-- `g` without the statements `K` drops. -/
def dropFunc (K : Nat → HStmt → Bool) (g : HFunc) : HFunc := { g with blocks := g.blocks.map (dropBlk K) }

/-- An enum type. -/
def isEnum : Ty → Bool
  | .enum _ => true
  | _ => false

/-- Each statement of `body` that `K` drops is an assert of a value declared at an enum (`decls`), in scope at the point `k` of the
    block without the drops.  The variant is not checked: a failed assert is `ub` in the input (`H/Inst.lean:616`).  The declared
    enum type and the scope are what rule out the assert's `.stuck` cases, a value that is no enum (`H/Inst.lean:617`) and an
    operand with no value (`:618`), where removing the assert would not refine the input. -/
def dropsOkL (decls : List (Nat × Ty)) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree) (K : HStmt → Bool) (b : Nat) :
    List HStmt → Nat → Bool
  | [], _ => true
  | s :: rest, k =>
    if K s then dropsOkL decls D Tr K b rest (k + 1)
    else (assertOf s).any (fun t => (decls.lookup t.1).any isEnum && useOk D Tr b k (.var t.1)) &&
      dropsOkL decls D Tr K b rest k

/-- `dropsOkL` looking up variable types in a `NatMap` (`dropsOkLM_eq`). -/
def dropsOkLM (DcM : Steps.NatMap Ty) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree) (K : HStmt → Bool) (b : Nat) :
    List HStmt → Nat → Bool
  | [], _ => true
  | s :: rest, k =>
    if K s then dropsOkLM DcM D Tr K b rest (k + 1)
    else (assertOf s).any (fun t => (DcM.find? t.1).any isEnum && useOk D Tr b k (.var t.1)) &&
      dropsOkLM DcM D Tr K b rest k

theorem dropsOkLM_eq (decls : List (Nat × Ty)) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree) (K : HStmt → Bool)
    (b : Nat) : ∀ (body : List HStmt) (k : Nat),
    dropsOkLM (Steps.NatMap.ofList decls) D Tr K b body k = dropsOkL decls D Tr K b body k
  | [], _ => rfl
  | s :: rest, k => by
    simp only [dropsOkLM, dropsOkL, Steps.NatMap.find?_ofList, dropsOkLM_eq]

/-- The drops of `K` in `g`, checked in `dropFunc K g`. -/
def dropsOk (K : Nat → HStmt → Bool) (g : HFunc) : Bool :=
  let g' := dropFunc K g
  let Dc := g'.decls
  let D := Steps.defsOf g'.skel
  let T := g'.dom
  g.blocks.all fun b => dropsOkL Dc D T (K b.id) b.id b.body 0

/-- `dropsOk` reusing precomputed `DcM`, `D`, and `T` of `dropFunc K g` (`dropsOkM_eq`). -/
def dropsOkM (DcM : Steps.NatMap Ty) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (K : Nat → HStmt → Bool)
    (g : HFunc) : Bool :=
  g.blocks.all fun b => dropsOkLM DcM D T (K b.id) b.id b.body 0

theorem dropsOkM_eq (K : Nat → HStmt → Bool) (g : HFunc) :
    dropsOkM (Steps.NatMap.ofList (dropFunc K g).decls) (Steps.defsOf (dropFunc K g).skel) (dropFunc K g).dom K g =
      dropsOk K g := by
  simp only [dropsOkM, dropsOk, dropsOkLM_eq]

/-! ## The definitions of the enum makes -/

/-- `u = enum.make E V args`: a statement of one result. -/
def makeSupp (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [_], .enumMake .. => true
  | _, _ => false

theorem makeSupp_inv {s : HStmt} (h : makeSupp s = true) :
    ∃ (u : Nat) (ty : Ty) (E : String) (V : Nat) (args : List AggArg), s = ⟨[(u, ty)], .enumMake E V args⟩ := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨u, ty⟩, _ | ⟨d₂, ds⟩⟩
  · simp [makeSupp] at h
  · cases i with
    | enumMake E V args => exact ⟨u, ty, E, V, args, rfl⟩
    | _ => simp [makeSupp] at h
  · simp [makeSupp] at h

theorem stepInst_enumMake_ok {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st st₁ : H.State} {E : String} {V : Nat}
    {args : List AggArg} {vs : List H.Val} (h : H.stepInst c I env st (.enumMake E V args) = .ok vs st₁) :
    ∃ vals tb, args.mapM (H.evalAggArg c env) = some vals ∧ enumTagBits c.structs E = some tb ∧
      vs = [.agg [.int tb V, .agg vals]] := by
  simp only [H.stepInst] at h
  split at h
  · next vals hvals =>
    split at h
    · next tb htb =>
      split at h
      · cases h; exact ⟨vals, tb, hvals, htb, rfl⟩
      · cases h
    · cases h
  · cases h

/-- The value of an `enum.make` at an environment: its tag at the width of the enum's tags, and the aggregate of its fields'
    values. -/
def enumSpec (c : H.Ctx) : DefSpec c where
  supp := makeSupp
  val s e _ := match s.inst with
    | .enumMake E V args => (args.mapM (H.evalAggArg c e)).bind fun vs =>
        (enumTagBits c.structs E).map fun tb => .agg [.int tb V, .agg vs]
    | _ => none
  Q _ := True
  single {s} h := by
    obtain ⟨u, ty, E, V, args, rfl⟩ := makeSupp_inv h
    exact ⟨u, ty, rfl⟩
  run {I e st st' s vals} h _ hs := by
    obtain ⟨u, ty, E, V, args, rfl⟩ := makeSupp_inv h
    cases hs with
    | ok hi =>
      obtain ⟨vs, tb, hvs, htb, rfl⟩ := stepInst_enumMake_ok hi
      exact ⟨_, by simp [hvs, htb], rfl⟩
    | alloca hs _ _ _ => cases hs
    | objAlloc hs _ _ _ => cases hs
    | malloc hs _ _ _ _ _ => cases hs
  agree {s e e' _} h hn := by
    obtain ⟨u, ty, E, V, args, rfl⟩ := makeSupp_inv h
    simp only
    rw [mapM_evalAggArg_agree (c := c) (e := e) (e₁ := e') (args := args)
      (fun o ho x hx => hn o (by simpa [HInst.ops] using ho) x hx)]
  stab _ _ _ := rfl

theorem enumSpec_not_call {c : H.Ctx} {s : HStmt} {g : String} {as : List Operand} (hsi : s.inst = .base (.call g as))
    (h : (enumSpec c).supp s = true) : False := by
  obtain ⟨u, ty, E, V, args, rfl⟩ := makeSupp_inv h
  cases hsi

theorem mem_makesOf {f : HFunc} (hP : hPre f = true) {u V : Nat} {args : List AggArg} (h : (u, V, args) ∈ makesOf f) :
    ∃ (ba ka : Nat) (blk : HBlock) (E : String) (ty : Ty), f.block? ba = some blk ∧
      blk.body[ka]? = some (⟨[(u, ty)], .enumMake E V args⟩ : HStmt) := by
  obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
  obtain ⟨s, hs, hm⟩ := List.mem_filterMap.mp h
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨u', ty⟩, _ | ⟨d₂, ds⟩⟩
  · simp at hm
  · cases i with
    | enumMake E V' args' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      obtain ⟨ka, hka⟩ := List.mem_iff_getElem?.mp hs
      exact ⟨b.id, ka, b, E, ty, hblock?_of_mem hP hb, hka⟩
    | _ => simp at hm
  · simp at hm

/-- The enum `u` a make defines holds, where the make is in scope, its tag and the aggregate of its fields' values. -/
theorem make_val {c : H.Ctx} {g : HFunc} (hP : hPre g = true) {b k : Nat} {e : HEnv} {st : H.State}
    (hd : DefPoint (enumSpec c) g b k e st) {u V : Nat} {args : List AggArg} (hm : (makesOf g).lookup u = some (V, args))
    (hdu : DomAt g.skel g.dom b k u) :
    ∃ vs tb, args.mapM (H.evalAggArg c e) = some vs ∧ e[u]? = some (.agg [.int tb V, .agg vs]) := by
  obtain ⟨ba, ka, blkm, E, ty, hbm, hsm⟩ := mem_makesOf hP (Steps.mem_of_lookup hm)
  obtain ⟨-, w₀, hw₀, hv₀⟩ := hd ba ka blkm _ hbm hsm rfl u (by simp) hdu
  simp only [enumSpec] at hv₀
  cases hvs : args.mapM (H.evalAggArg c e) with
  | none => simp [hvs] at hv₀
  | some vs =>
    cases htb : enumTagBits c.structs E with
    | none => simp [hvs, htb] at hv₀
    | some tb =>
      simp only [hvs, htb, Option.bind_some, Option.map_some, Option.some.injEq] at hv₀
      exact ⟨vs, tb, rfl, by rw [hw₀, hv₀]⟩

/-! ## The reads as aliases -/

theorem readOf_inst {s : HStmt} {v u : Nat} (h : readOf s = some (v, u)) :
    ∃ ty, s.dsts = [(v, ty)] ∧ (s.inst = .enumTag (.var u) ∨ (∃ V', s.inst = .enumIsVariant (.var u) V') ∨
      ∃ V' k, s.inst = .enumExtract (.var u) V' k) := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
  · simp [readOf] at h
  · cases i with
    | enumTag a =>
      cases a with
      | var x =>
        simp only [readOf, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨ty, rfl, .inl rfl⟩
      | imm _ _ => simp [readOf] at h
    | enumIsVariant a V' =>
      cases a with
      | var x =>
        simp only [readOf, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨ty, rfl, .inr (.inl ⟨V', rfl⟩)⟩
      | imm _ _ => simp [readOf] at h
    | enumExtract a V' k =>
      cases a with
      | var x =>
        simp only [readOf, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨ty, rfl, .inr (.inr ⟨V', k, rfl⟩)⟩
      | imm _ _ => simp [readOf] at h
    | _ => simp [readOf] at h
  · simp [readOf] at h

/-- An entry of a read, as `enumOk` reads it: `v` is the result of the read `s` at `(b, k)` of the enum `u`, which is (through
    `L`) the make `a`, in scope at the read; `o` is the operand the read gives of the make, in scope, and so is the field read. -/
def EnumEntry (g : HFunc) (L : List (Nat × Operand)) (v : Nat) (o : Operand) : Prop :=
  ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (u a V : Nat) (args : List AggArg), g.block? b = some blk ∧
    blk.body[k]? = some s ∧ readOf s = some (v, u) ∧ srcOf L u = some a ∧ (makesOf g).lookup a = some (V, args) ∧
    aliasOf L s V args = some o ∧ DomAt g.skel g.dom b k a ∧ (∀ x, o = .var x → DomAt g.skel g.dom b k x) ∧
    ∀ om, fieldOf s args = some om → ∀ x, om = .var x → DomAt g.skel g.dom b k x

theorem enumEntry_of_enumOk {g : HFunc} (hP : hPre g = true) {L : List (Nat × Operand)} {v : Nat} {o : Operand}
    (h : enumOk g (Steps.defsOf g.skel) g.dom (makesOf g) L v o = true) : EnumEntry g L v o := by
  obtain ⟨blk, hblk, hk⟩ := List.any_eq_true.mp h
  obtain ⟨⟨s, k⟩, hsk, hm⟩ := List.any_eq_true.mp hk
  have hs : blk.body[k]? = some s := List.mem_zipIdx_iff_getElem?.mp hsk
  cases hrd : readOf s with
  | none => simp [hrd] at hm
  | some t =>
    obtain ⟨v', u⟩ := t
    simp only [hrd, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨rfl, hm⟩ := hm
    cases hsrc : srcOf L u with
    | none => simp [hsrc] at hm
    | some a =>
      simp only [hsrc, Option.any_some] at hm
      cases hlk : (makesOf g).lookup a with
      | none => simp [hlk] at hm
      | some m =>
        obtain ⟨V, args⟩ := m
        simp only [hlk, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨⟨hao, hua⟩, huo⟩, hf⟩ := hm
        refine ⟨blk.id, k, blk, s, u, a, V, args, hblock?_of_mem hP hblk, hs, hrd, hsrc, hlk, hao,
          AggAlias.useOk_dom hP hua a rfl, AggAlias.useOk_dom hP huo, fun om hom => ?_⟩
        rw [hom, Option.all_some] at hf
        exact AggAlias.useOk_dom hP hf

theorem entry_defLocated {g : HFunc} {L : List (Nat × Operand)} {v : Nat} {o : Operand} (hE : EnumEntry g L v o) :
    AliasGen.DefLocated g v o := by
  obtain ⟨b, k, blk, s, u, a, V, args, hb, hs, hrd, -, -, -, -, hdo, -⟩ := hE
  obtain ⟨ty, hd, -⟩ := readOf_inst hrd
  exact ⟨b, k, blk, s, hb, hs, by simp [hd], hdo⟩

/-- A read of an entry gives the operand its alias is: the make's tag (which fits the width the result is declared at), whether the
    variant is the make's, or the field the make has (an extract of another variant is `ub`). -/
theorem hid_enum {c : H.Ctx} {I : ExecutionEnv} {g : HFunc} {L : List (Nat × Operand)} (hP : hPre g = true) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {st st₁ : H.State} {vals : List H.Val} (hα : AliasGen.AliasPoint g L b k e)
    (hd : DefPoint (enumSpec c) g b k e st) (hst : HStep c I e st s (.ok vals st₁))
    (hbv : H.bindVals c.structs e s.dsts vals = some e₁) {v : Nat} {o : Operand} (hE : EnumEntry g L v o) :
    ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v → ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w := by
  intro j hj
  obtain ⟨b₀, k₀, blk₀, s₀, u, a, V, args, hb₀, hs₀, hrd, hsrc, hlk, hao, hda, hdo, hdf⟩ := hE
  obtain ⟨tyv, hdv, hinst⟩ := readOf_inst hrd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmt hP hb₀ hs₀ (by simp [hdv]) hb hs (AliasGen.mem_of_idx hj)
  obtain rfl : j = 0 := by
    rw [hdv] at hj
    cases j with
    | zero => rfl
    | succ j => simp at hj
  have hdomU : DomAt g.skel g.dom b k u :=
    ops_domAt hP hb hr hs (.var u) (by
      rw [← HInst.ops_eq_args]
      rcases hinst with h | ⟨V', h⟩ | ⟨V', k', h⟩ <;> simp [h, HInst.ops]) u rfl
  -- the enum `u` is the make `a`'s value
  obtain ⟨vs, tb, hvs, hea⟩ := make_val hP hd hlk hda
  have heu : e[u]? = some (.agg [.int tb V, .agg vs]) := by
    rcases AggAlias.srcOf_cases hsrc with ⟨-, rfl⟩ | hl
    · exact hea
    · obtain ⟨val, h1, h2⟩ := hα u (.var a) hl hdomU fun x hx => by cases hx; exact hda
      rw [h1]
      simpa [H.evalOp, hea] using h2.symm
  cases hst with
  | ok hi =>
    rcases hinst with h | ⟨V', h⟩ | ⟨V', k', h⟩ <;> rw [h] at hi
    · -- the tag: `V` at the width of the enum's tags, which the result is declared at
      simp only [H.stepInst, H.evalOp, heu, H.Val.enumParts, IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [hdv] at hbv
      cases tyv with
      | int W =>
        simp only [aliasOf, hdv, h, Option.some.injEq] at hao
        subst hao
        have hfit : (H.Val.int tb V).fitsIn c.structs (.int W) = true := by
          simp only [H.bindVals] at hbv
          split at hbv
          · next hc => simpa using hc
          · cases hbv
        simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at hfit
        obtain ⟨rfl, -⟩ := hfit
        exact ⟨_, rfl, rfl⟩
      | _ => simp [aliasOf, hdv, h] at hao
    · -- whether the variant is `V`
      simp only [H.stepInst, H.evalOp, heu, H.Val.enumParts, IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      simp only [aliasOf, hdv, h, Option.some.injEq] at hao
      subst hao
      exact ⟨_, rfl, rfl⟩
    · -- the field: the extract gives values only at the variant `V`
      simp only [H.stepInst, H.evalOp, heu, H.Val.enumParts] at hi
      split at hi
      · split at hi
        · next x hx =>
          simp only [IRes.ok.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have hfo : fieldOf s args = (match args[k']? with | some (.op o) => some o | _ => none) := by
            simp only [fieldOf, h]
          simp only [aliasOf, hdv, h, Option.map_eq_some_iff] at hao
          obtain ⟨om, hom, rfl⟩ := hao
          rw [hfo] at hom
          have hag : args[k']? = some (.op om) := by
            split at hom
            · next o' h' => cases hom; exact h'
            · cases hom
          obtain ⟨w', hw', hev⟩ := AggAlias.mapM_getElem? _ hvs hag
          rw [hx] at hw'
          cases hw'
          refine ⟨_, rfl, ?_⟩
          have hfo' : fieldOf s args = some om := by rw [hfo, hag]
          rw [AliasGen.aliasOp_agree hα (fun y hy => hdf om hfo' y hy) fun y x hy hly => hdo x (by simp [hy, aliasOp, hly])]
          simpa [H.evalAggArg] using hev
        · cases hi
      · cases hi
  | alloca hs' _ _ _ => rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hs' <;> cases hs'
  | objAlloc hs' _ _ _ => rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hs' <;> cases hs'
  | malloc hs' _ _ _ _ _ => rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hs' <;> cases hs'

/-- A call defines no read. -/
theorem not_call {g : HFunc} {L : List (Nat × Operand)} (hP : hPre g = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hs : blk.body[k]? = some s) {f : String} {as : List Operand}
    (hsi : s.inst = .base (.call f as)) {v : Nat} {o : Operand} (hE : EnumEntry g L v o) (hv : v ∈ s.dsts.map (·.1)) :
    False := by
  obtain ⟨b₀, k₀, blk₀, s₀, u, a, V, args, hb₀, hs₀, hrd, -⟩ := hE
  obtain ⟨ty, hd, hinst⟩ := readOf_inst hrd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmt hP hb₀ hs₀ (by simp [hd]) hb hs hv
  rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hsi <;> cases hsi

/-! ## The removal of the asserts as a simulation -/

theorem block?_dropFunc (K : Nat → HStmt → Bool) (g : HFunc) (b : Nat) :
    (dropFunc K g).block? b = (g.block? b).map (dropBlk K) := by
  simp only [HFunc.block?, dropFunc, List.find?_map]
  rfl

theorem assertOf_inst {s : HStmt} {u V : Nat} (h : assertOf s = some (u, V)) :
    s = ⟨[], .enumAssertVariant (.var u) V⟩ := by
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨d, ds⟩
  · cases i with
    | enumAssertVariant a V' =>
      cases a with
      | var x =>
        simp only [assertOf, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl
      | imm _ _ => simp [assertOf] at h
    | _ => simp [assertOf] at h
  · simp [assertOf] at h

section drop

variable {c : H.Ctx} {I : ExecutionEnv} {K : Nat → HStmt → Bool} {g : HFunc}

/-- An assert of a value bound to a value of the enum it is declared at gives nothing, or is `ub`. -/
theorem assert_run {f : HFunc} {e : HEnv} {st : H.State} {u V : Nat} {E : String} (hu : Bound f c.structs e u)
    (hdecl : f.decls.lookup u = some (.enum E)) :
    HStep c I e st ⟨[], .enumAssertVariant (.var u) V⟩ (.ok [] st) ∨
      HStep c I e st ⟨[], .enumAssertVariant (.var u) V⟩ (.halt .ub) := by
  obtain ⟨val, hval, hfit⟩ := hu
  obtain ⟨tb, vs, t, fs, tys, -, -, -, rfl, -, -⟩ := Val.fitsIn_enum_inv (hfit _ (decl_of_lookup hdecl))
  by_cases ht : t = V
  · subst ht
    exact .inl (.ok (by simp [H.stepInst, H.evalOp, hval, H.Val.enumParts]))
  · exact .inr (.ub (by simp [H.stepInst, H.evalOp, hval, H.Val.enumParts, ht]))

/-- The statements of a block of `g` without its drops run as the statements of `g`, from a point where the values in scope are
    bound (`PointInv`): to the same result, or the input halts `ub` at a dropped assert. -/
theorem body_drop {C : CallRel (HLang c I)} (hP : hPre (dropFunc K g) = true) {b : Nat} {blk : HBlock}
    (hb : g.block? b = some blk) :
    ∀ (l : List HStmt) {k : Nat} {post : List HStmt} {e : HEnv} {st : H.State} {o : BOut H.Val H.State H.Outcome},
      (dropBlk K blk).body.drop k = l.filter (K b) ++ post →
      dropsOkL (dropFunc K g).decls (Steps.defsOf (dropFunc K g).skel) (dropFunc K g).dom (K b) b l k = true →
      PointInv (dropFunc K g) c.structs b k e →
      ExecBodyO (HLang c I) C e (l.filter (K b)) st o →
      ExecBodyO (HLang c I) C e l st o ∨ ExecBodyO (HLang c I) C e l st (.halt .ub)
  | [], k, post, e, st, o, hd, _, hpi, h => by
    simp only [List.filter_nil] at h
    exact .inl h
  | s :: rest, k, post, e, st, o, hd, hok, hpi, h => by
    have hb' : (dropFunc K g).block? b = some (dropBlk K blk) := by rw [block?_dropFunc, hb]; rfl
    cases hK : K b s with
    | true =>
      simp only [List.filter_cons, hK, ↓reduceIte] at h hd
      simp only [dropsOkL, hK, ↓reduceIte] at hok
      have hsk : (dropBlk K blk).body[k]? = some s := by
        have := congrArg (·[0]?) hd
        simpa [List.getElem?_drop] using this
      have hd' : (dropBlk K blk).body.drop (k + 1) = rest.filter (K b) ++ post := by
        rw [← List.drop_drop, hd]; rfl
      -- the rest of the block, after the statement bound its results
      have hnext : ∀ {vs : List H.Val} {e₁ : HEnv} {st₁ : H.State}, H.bindVals c.structs e s.dsts vs = some e₁ →
          ExecBodyO (HLang c I) C e₁ (rest.filter (K b)) st₁ o →
          ExecBodyO (HLang c I) C e₁ rest st₁ o ∨ ExecBodyO (HLang c I) C e₁ rest st₁ (.halt .ub) :=
        fun hbv hrr => body_drop hP hb rest hd' hok (point_succ hP hb' hsk hpi hbv) hrr
      rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hs, hbv, hrr⟩ | ⟨x, hs, rfl⟩ |
          ⟨g', as, vs, rs, st₁, e₁, hi, ha, hc, hbv, hrr⟩ | ⟨g', as, vs, x, hi, ha, hc, rfl⟩
      · rcases hnext hbv hrr with hr' | hr'
        · exact .inl (.step hs hbv hr')
        · exact .inr (.step hs hbv hr')
      · exact .inl (.halt hs)
      · rcases hnext hbv hrr with hr' | hr'
        · exact .inl (.call (hSyn_call.mpr hi) ha hc hbv hr')
        · exact .inr (.call (hSyn_call.mpr hi) ha hc hbv hr')
      · exact .inl (.callHalt (hSyn_call.mpr hi) ha hc)
    | false =>
      simp only [List.filter_cons, hK, Bool.false_eq_true, ↓reduceIte] at h hd
      simp only [dropsOkL, hK, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨hdr, hok⟩ := hok
      cases ha : assertOf s with
      | none => simp [ha] at hdr
      | some t =>
        obtain ⟨u, V⟩ := t
        simp only [ha, Option.any_some, Bool.and_eq_true] at hdr
        obtain ⟨hen, hu⟩ := hdr
        cases hlk : (dropFunc K g).decls.lookup u with
        | none => simp [hlk] at hen
        | some ty =>
          cases ty with
          | enum E =>
            obtain rfl := assertOf_inst ha
            -- the assert gives nothing, or the input halts `ub` there
            rcases assert_run (I := I) (st := st) (V := V) (hpi u (AggAlias.useOk_dom hP hu u rfl)) hlk with hs | hs
            · have hbv : H.bindVals c.structs e [] [] = some e := by simp [H.bindVals]
              rcases body_drop hP hb rest hd hok hpi h with hr' | hr'
              · exact .inl (.step hs hbv hr')
              · exact .inr (.step hs hbv hr')
            · exact .inr (.halt hs)
          | _ => simp [hlk, isEnum] at hen

/-- One block of `dropFunc K g` from a block state where `BlockInv` holds: the block of `g` to the same next, or halting `ub`. -/
theorem oneBlock_drop {C : CallRel (HLang c I)} (hP : hPre (dropFunc K g) = true) (hD : dropsOk K g = true)
    {s : (HLang c I).BState} {n : Next (HLang c I)} (hbi : BlockInv (dropFunc K g) c.structs s.1 s.2.1 s.2.2.1)
    (h : OneBlock (HLang c I) C (dropFunc K g) s n) :
    OneBlock (HLang c I) C g s n ∨ OneBlock (HLang c I) C g s (.done (.halt .ub)) := by
  obtain ⟨env, prev, id, st⟩ := s
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? (dropFunc K g) id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, g.block? id = some b ∧ b' = dropBlk K b ∧
        (ExecBodyO (HLang c I) C env₁ b.body st o ∨ ExecBodyO (HLang c I) C env₁ b.body st (.halt .ub)) := by
    intro b' env₁ o hb he hbody
    have hb'' : (dropFunc K g).block? id = some b' := hb
    rw [block?_dropFunc] at hb''
    obtain ⟨b, hb₀, rfl⟩ := Option.map_eq_some_iff.mp hb''
    have hbr : (dropFunc K g).block? id = some (dropBlk K b) := by rw [block?_dropFunc, hb₀]; rfl
    have hid : b.id = id := by simpa using List.find?_some hb₀
    have hok : dropsOkL (dropFunc K g).decls (Steps.defsOf (dropFunc K g).skel) (dropFunc K g).dom (K id) id b.body 0 =
        true := by
      have h1 := List.all_eq_true.mp hD b (List.mem_of_find?_eq_some hb₀)
      rw [hid] at h1
      exact h1
    exact ⟨b, hb₀, rfl, body_drop hP hb₀ b.body (k := 0) (post := []) (by simp [dropBlk, hid]) hok
      (point_zero hP hbi hbr he) (by simpa [dropBlk, hid] using hbody)⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, hbody₀ | hbody₀⟩ := core hb he hbody
    · exact .inl (.goto hb₀ he hbody₀ ht)
    · exact .inr (.bodyHalt hb₀ he hbody₀)
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, hbody₀ | hbody₀⟩ := core hb he hbody
    · exact .inl (.ret hb₀ he hbody₀ ht)
    · exact .inr (.bodyHalt hb₀ he hbody₀)
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl, hbody₀ | hbody₀⟩ := core hb he hbody
    · exact .inl (.halt hb₀ he hbody₀ ht)
    · exact .inr (.bodyHalt hb₀ he hbody₀)
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl, hbody₀ | hbody₀⟩ := core hb he hbody
    · exact .inl (.bodyHalt hb₀ he hbody₀)
    · exact .inr (.bodyHalt hb₀ he hbody₀)

theorem execBlocks_drop {C : CallRel (HLang c I)} (hP : hPre (dropFunc K g) = true) (hD : dropsOk K g = true)
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C (dropFunc K g) s o) :
    BlockInv (dropFunc K g) c.structs s.1 s.2.1 s.2.2.1 →
      ExecBlocksO (HLang c I) C g s o ∨ ExecBlocksO (HLang c I) C g s (.halt .ub) := by
  induction h with
  | next h₁ _ ih =>
    intro hbi
    rcases oneBlock_drop hP hD hbi h₁ with h₁' | h₁'
    · rcases ih (oneBlock_inv hP hbi h₁) with hr | hr
      · exact .inl (.next h₁' hr)
      · exact .inr (.next h₁' hr)
    · exact .inr (.done h₁')
  | done h₁ =>
    intro hbi
    rcases oneBlock_drop hP hD hbi h₁ with h₁' | h₁'
    · exact .inl (.done h₁')
    · exact .inr (.done h₁')

/-- The asserts of values declared at enums removed: the same behaviour, or the input is `ub` (an excuse), for any calls. -/
theorem dropSim (hP : hPre (dropFunc K g) = true) (hD : dropsOk K g = true) (c : H.Ctx) (I : ExecutionEnv) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (dropFunc K g) g := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (dropFunc K g) C C' hC ρ args' args st' st o' ha hs h
  have he' : (g.blocks.map (dropBlk K)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, g.blocks.head? = some b ∧ e = dropBlk K b := by
    cases hf : g.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  have hp' : H.bindVals c.structs {} (dropFunc K g).params args = some env := hp
  rcases execBlocks_drop hP hD hr (entry_inv hP he hp') with hx | hx
  · exact ⟨og, ⟨b, env, hb, hp, hx⟩, hog⟩
  · exact ⟨_, ⟨b, env, hb, hp, hx⟩, .inl ⟨.ub, rfl, Or.inl rfl⟩⟩

end drop

end Fe.Sonatina.Stage3.Place.AggEnum
