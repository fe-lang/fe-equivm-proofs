import Fe.Sonatina.Stage3.Steps.AggSplitCheck

/-!
# Lightweight `AggEnum` checker definitions

Pure executable definitions and map-equivalence lemmas for `AggEnum` (zero dependency on `H.Sem`,
`EVMLean`, or `Mathlib`).
-/

namespace Fe.Sonatina.Stage3.Place.AggEnum

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AggAlias (srcOf)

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
  let I₂ := f₂.idSet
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

end Fe.Sonatina.Stage3.Place.AggEnum
