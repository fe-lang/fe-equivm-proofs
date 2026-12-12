import Fe.Sonatina.Steps.KnownBitsDemand
import Fe.Sonatina.Stage3.Steps.KbAliasCheck
import Fe.Sonatina.Cfg.AdceHCheck

/-!
# Lightweight `KbDemand` checker definitions

Pure executable definitions and map-equivalence lemmas for `KbDemand` (zero dependency on
`H.Sem`, `EVMLean`, or `Mathlib`).
-/

namespace Fe.Sonatina.Stage3.Place.KbDemand

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps.Schemas (W lowMask Op1 Op2 demand1 demand2)
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)

/-- Every bit of a word. -/
local notation "MW" => Fe.Sonatina.Steps.Schemas.M

/-! ## What a statement reads -/

/-- The declared width of a value (0 if `f` declares none). -/
def widthOf (f : HFunc) (y : Nat) : Nat := ((f.decls.lookup y).map Ty.bits).getD 0

/-- A 256-bit operand in range: a value declared at 256 bits, or an immediate of 256 bits below `2 ^ 256`. -/
def op256 (f : HFunc) : Operand → Bool
  | .var y => widthOf f y == 256
  | .imm w n => w == 256 && decide (n < W)

/-- An immediate's word. -/
def immOf : Operand → Option Nat
  | .imm _ n => some n
  | .var _ => none

/-- The statements whose operands may be read short of every bit. -/
inductive Shape where
  /-- Every operand read fully. -/
  | full
  /-- A binary operation of `i256` words, machine operation `o`: `demand2`. -/
  | bin (op : BinOp) (o : Op2) (a b : Operand)
  /-- A comparison whose result is not demanded: nothing. -/
  | cmpZ (cop : CmpOp) (a b : Operand)
  /-- `is_zero` whose result is not demanded: nothing. -/
  | isZeroZ (a : Operand)
  /-- `not` of an `i256` word: `demand1`. -/
  | not (a : Operand)
  /-- `trunc` or `zext` to an integer type: the bits of its width. -/
  | cast (op : CastOp) (a : Operand) (ty : Ty)
  /-- `evm_mstore8`: the address fully, the low byte of the value. -/
  | mstore8 (p v : Operand)

/-- The shape of statement `s` when `d` is demanded of its result. -/
def shapeOf (f : HFunc) (s : HStmt) (d : Nat) : Shape :=
  match s.dsts, s.inst with
  | [_], .base (.bin op a b) =>
    match binOp2? op with
    | some o => if op256 f a && op256 f b then .bin op o a b else .full
    | none => .full
  | [_], .base (.cmp cop a b) => if d &&& MW == 0 then .cmpZ cop a b else .full
  | [_], .base (.isZero a) => if d &&& MW == 0 then .isZeroZ a else .full
  | [_], .base (.not a) => if op256 f a then .not a else .full
  | [_], .base (.cast .trunc a ty) => if Ty.value ty then .cast .trunc a ty else .full
  | [_], .base (.cast .zext a ty) => if Ty.value ty then .cast .zext a ty else .full
  | [], .base (.evm .mstore8 [p, v]) => .mstore8 p v
  | _, _ => .full

/-- The bits each operand of `s` is read at, in the order of `s.inst.ops`. -/
def Shape.reads (s : HStmt) (d : Nat) : Shape → List Nat
  | .full => s.inst.ops.map fun _ => MW
  | .bin _ o a _ => [(demand2 o (immOf a) d).1, (demand2 o (immOf a) d).2]
  | .cmpZ .. => [0, 0]
  | .isZeroZ _ => [0]
  | .not _ => [demand1 .not d]
  | .cast _ _ ty => [d &&& lowMask ty.bits]
  | .mstore8 .. => [MW, 255]

/-- The bits statement `s` reads of its operands when `d` is demanded of its result. -/
def readBits (f : HFunc) (s : HStmt) (d : Nat) : List Nat := (shapeOf f s d).reads s d

/-- The declared width of a value from a precomputed type map `T`. -/
def widthOfM (T : Steps.NatMap Ty) (y : Nat) : Nat := ((T.find? y).map Ty.bits).getD 0

/-- A 256-bit operand in range, using a precomputed type map `T`. -/
def op256M (T : Steps.NatMap Ty) : Operand → Bool
  | .var y => widthOfM T y == 256
  | .imm w n => w == 256 && decide (n < W)

theorem op256M_eq (f : HFunc) (o : Operand) : op256M f.tyMap o = op256 f o := by
  cases o <;> simp [op256M, op256, widthOfM, widthOf, HFunc.tyMap_find?]

/-- `shapeOf` using a precomputed type map `T`. -/
def shapeOfM (T : Steps.NatMap Ty) (s : HStmt) (d : Nat) : Shape :=
  match s.dsts, s.inst with
  | [_], .base (.bin op a b) =>
    match binOp2? op with
    | some o => if op256M T a && op256M T b then .bin op o a b else .full
    | none => .full
  | [_], .base (.cmp cop a b) => if d &&& MW == 0 then .cmpZ cop a b else .full
  | [_], .base (.isZero a) => if d &&& MW == 0 then .isZeroZ a else .full
  | [_], .base (.not a) => if op256M T a then .not a else .full
  | [_], .base (.cast .trunc a ty) => if Ty.value ty then .cast .trunc a ty else .full
  | [_], .base (.cast .zext a ty) => if Ty.value ty then .cast .zext a ty else .full
  | [], .base (.evm .mstore8 [p, v]) => .mstore8 p v
  | _, _ => .full

/-- `readBits` using a precomputed type map `T`. -/
def readBitsM (T : Steps.NatMap Ty) (s : HStmt) (d : Nat) : List Nat := (shapeOfM T s d).reads s d

theorem readBitsM_eq (f : HFunc) (s : HStmt) (d : Nat) : readBitsM f.tyMap s d = readBits f s d := by
  have hsh : shapeOfM f.tyMap s d = shapeOf f s d := by
    unfold shapeOfM shapeOf
    rcases s with ⟨ds, i⟩
    cases ds with
    | nil => cases i <;> simp [op256M_eq]
    | cons _ tl =>
      cases tl with
      | nil => cases i <;> simp [op256M_eq]
      | cons _ _ => rfl
  simp [readBitsM, readBits, hsh]

/-- The demand of the result of a statement with one result (`0` for any other: what it reads does not depend on it). -/
def resDemand (D : Nat → Nat) (s : HStmt) : Nat :=
  match s.dsts with
  | [(r, _)] => D r
  | _ => 0

/-! ## The demand: derived, and checked inductive -/

/-- `a ⊆ b` as masks. -/
def subB (a b : Nat) : Bool := a &&& b == a

/-- The demand of a value in a map (`0` if it has none). -/
def getD (Dm : Steps.NatMap Nat) (y : Nat) : Nat := (Dm.find? y).getD 0

/-- The map with the demand of `y` grown by `r`, plus whether it changed. -/
def grow (st : Steps.NatMap Nat × Bool) (y r : Nat) : Steps.NatMap Nat × Bool :=
  let old := getD st.1 y
  let nw := old ||| r
  if nw == old then st else (st.1.insert y nw, true)

/-- One backward round over the function: every use grows its operand's demand by what it reads. -/
def round (T : Steps.NatMap Ty) (f : HFunc) (Dm : Steps.NatMap Nat) : Steps.NatMap Nat × Bool :=
  f.blocks.reverse.foldl (fun st b =>
    let st := b.term.ops.foldl (fun st o => match o with
      | .var y => grow st y MW
      | .imm .. => st) st
    let st := b.body.reverse.foldl (fun st s =>
      ((readBitsM T s (resDemand (getD st.1) s)).zip s.inst.ops).foldl (fun st (r, o) => match o with
        | .var y => grow st y r
        | .imm .. => st) st) st
    b.phis.foldl (fun st φ => φ.incoming.foldl (fun st (o, _) => match o with
      | .var y => grow st y (getD st.1 φ.dst)
      | .imm .. => st) st) st) (Dm, false)

/-- The least demand, by rounds to a fixpoint (at most `n`); not trusted: `usesOk` checks it. -/
def deriveLoop (T : Steps.NatMap Ty) (f : HFunc) : Nat → Steps.NatMap Nat → Steps.NatMap Nat
  | 0, Dm => Dm
  | n + 1, Dm =>
    match round T f Dm with
    | (Dm', true) => deriveLoop T f n Dm'
    | (Dm', false) => Dm'

/-- One backward round over pre-reversed blocks and bodies: every use grows its operand's demand by what it reads. -/
private def roundRev (T : Steps.NatMap Ty) (rblocks : List (HBlock × List HStmt)) (Dm : Steps.NatMap Nat) :
    Steps.NatMap Nat × Bool :=
  rblocks.foldl (fun st (b, rbody) =>
    let st := b.term.ops.foldl (fun st o => match o with
      | .var y => grow st y MW
      | .imm .. => st) st
    let st := rbody.foldl (fun st s =>
      ((readBitsM T s (resDemand (getD st.1) s)).zip s.inst.ops).foldl (fun st (r, o) => match o with
        | .var y => grow st y r
        | .imm .. => st) st) st
    b.phis.foldl (fun st φ => φ.incoming.foldl (fun st (o, _) => match o with
      | .var y => grow st y (getD st.1 φ.dst)
      | .imm .. => st) st) st) (Dm, false)

/-- Fixpoint loop over pre-reversed blocks and bodies. -/
private def deriveLoopRev (T : Steps.NatMap Ty) (rblocks : List (HBlock × List HStmt)) :
    Nat → Steps.NatMap Nat → Steps.NatMap Nat
  | 0, Dm => Dm
  | n + 1, Dm =>
    match roundRev T rblocks Dm with
    | (Dm', true) => deriveLoopRev T rblocks n Dm'
    | (Dm', false) => Dm'

def deriveDemand (f : HFunc) : Steps.NatMap Nat :=
  let rblocks := f.blocks.reverse.map fun b => (b, b.body.reverse)
  deriveLoopRev f.tyMap rblocks 256 .empty

/-- Each use reads within the demand of its operand: a statement's (`readBits` at the demand of its result), a phi's (the phi's
    demand), a terminator's (every bit). -/
def usesOk (f : HFunc) (D : Nat → Nat) : Bool :=
  let T := f.tyMap
  f.blocks.all fun b =>
    (b.phis.all fun φ => φ.incoming.all fun (o, _) => match o with
      | .var y => subB (D φ.dst) (D y)
      | .imm .. => true) &&
    (b.body.all fun s => ((readBitsM T s (resDemand D s)).zip s.inst.ops).all fun (r, o) => match o with
      | .var y => subB r (D y)
      | .imm .. => true) &&
    (b.term.ops.all fun o => match o with
      | .var y => subB MW (D y)
      | .imm .. => true)

/-! ## The removed masks -/

/-- `v = and x m` or `v = and m x`, `m` an immediate of 256 bits below `2 ^ 256`: `(v, x, m)`. -/
def maskDef? (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, _)], .base (.bin .and (.var x) (.imm 256 m)) => if m < W then some (v, x, m) else none
  | [(v, _)], .base (.bin .and (.imm 256 m) (.var x)) => if m < W then some (v, x, m) else none
  | _, _ => none

/-- The mask statement of `f` that defines `v`. -/
def maskOf? (f : HFunc) (v : Nat) : Option (Nat × Nat) :=
  f.blocks.findSome? fun b => b.body.findSome? fun s =>
    (maskDef? s).bind fun (v', x, m) => if v' == v then some (x, m) else none

/-- `v` reaches `t` through masks, each with its demand within its mask (at most `n` masks). -/
def reachB (f : HFunc) (D : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, v, t => match maskOf? f v with
    | some (x, m) => subB (D v) m && (x == t || reachB f D n x t)
    | none => false

/-- Precomputed map from mask destination variable to `(x, m)` for `maskDef?` statements in `f`. -/
def maskMapOf (f : HFunc) : Steps.NatMap (Nat × Nat) :=
  Steps.NatMap.ofList (f.blocks.flatMap fun b => b.body.filterMap fun s =>
    (maskDef? s).map fun (v, x, m) => (v, (x, m)))

private theorem findSome_body_eq_lookup : ∀ (ss : List HStmt) (v : Nat),
    (ss.findSome? fun s => (maskDef? s).bind fun (v', x, m) => if v' == v then some (x, m) else none) =
      (ss.filterMap fun s => (maskDef? s).map fun (v', x, m) => (v', (x, m))).lookup v
  | [], _ => rfl
  | s :: ss, v => by
    cases hm : maskDef? s with
    | none =>
      simp only [List.findSome?_cons, List.filterMap_cons, hm, Option.bind_none, Option.map_none]
      exact findSome_body_eq_lookup ss v
    | some p =>
      rcases p with ⟨v', x, m⟩
      simp only [List.findSome?_cons, List.filterMap_cons, hm, Option.bind_some, Option.map_some, List.lookup_cons]
      by_cases hv : v' = v
      · subst hv; simp
      · have h1 : (v' == v) = false := beq_false_of_ne hv
        have h2 : (v == v') = false := beq_false_of_ne (Ne.symm hv)
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
        exact findSome_body_eq_lookup ss v

private theorem lookup_append_eq {α : Type} : ∀ (l₁ l₂ : List (Nat × α)) (v : Nat),
    (l₁ ++ l₂).lookup v = (l₁.lookup v).or (l₂.lookup v)
  | [], l₂, v => by simp
  | (k, a) :: l₁, l₂, v => by
    simp only [List.cons_append, List.lookup_cons]
    cases (v == k)
    · exact lookup_append_eq l₁ l₂ v
    · rfl

private theorem findSome_blocks_eq_lookup : ∀ (bs : List HBlock) (v : Nat),
    (bs.findSome? fun b => b.body.findSome? fun s =>
        (maskDef? s).bind fun (v', x, m) => if v' == v then some (x, m) else none) =
      (bs.flatMap fun b => b.body.filterMap fun s =>
        (maskDef? s).map fun (v', x, m) => (v', (x, m))).lookup v
  | [], _ => rfl
  | b :: bs, v => by
    rw [List.findSome?_cons, List.flatMap_cons, lookup_append_eq, findSome_body_eq_lookup]
    cases (b.body.filterMap fun s => (maskDef? s).map fun (v', x, m) => (v', (x, m))).lookup v with
    | none => simp only [Option.none_or]; exact findSome_blocks_eq_lookup bs v
    | some p => rfl

theorem maskMapOf_find? (f : HFunc) (v : Nat) : (maskMapOf f).find? v = maskOf? f v := by
  rw [maskMapOf, Steps.NatMap.find?_ofList, ← findSome_blocks_eq_lookup]
  rfl

/-- `reachB` backed by precomputed `maskMap`. -/
def reachBM (M : Steps.NatMap (Nat × Nat)) (D : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, v, t => match M.find? v with
    | some (x, m) => subB (D v) m && (x == t || reachBM M D n x t)
    | none => false

theorem reachBM_eq (f : HFunc) (D : Nat → Nat) : ∀ n v t, reachBM (maskMapOf f) D n v t = reachB f D n v t
  | 0, _, _ => rfl
  | n + 1, v, t => by
    simp only [reachBM, reachB, maskMapOf_find?]
    cases maskOf? f v with
    | none => rfl
    | some p => simp only [reachBM_eq]

/-- The check of the demand and of the removed masks `L`. -/
def demandOk (f : HFunc) (Dm : Steps.NatMap Nat) (L : List (Nat × Operand)) : Bool :=
  let M := maskMapOf f
  usesOk f (getD Dm) && L.all fun (v, t) => match t with
    | .var t => reachBM M (getD Dm) L.length v t
    | .imm .. => false

/-- The masks of `f₁` that `f₂` no longer defines, each to the end of its chain of such masks (not trusted). -/
def demandAliases (f₁ f₂ : HFunc) : List (Nat × Operand) :=
  let ids₂ := f₂.idSet
  let D : List (Nat × Nat) := f₁.blocks.flatMap fun b => b.body.filterMap fun s =>
    (maskDef? s).bind fun (v, x, _) => if inSet ids₂ v then none else some (v, x)
  let Dm := Steps.NatMap.ofList D
  let rec final : Nat → Nat → Nat
    | 0, x => x
    | n + 1, x => match Dm.find? x with
      | some y => final n y
      | none => x
  D.map fun (v, x) => (v, .var (final D.length x))

/-- `f₂` is `f₁` with the uses of its removed masks reading past them (hop D) and the dead statements removed (hop B). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  let L := demandAliases f₁ f₂
  hPre f₁ && demandOk f₁ (deriveDemand f₁) L && AdceH.checkFunc structs globals (ImmFold.mapFuncM L f₁) f₂

/-- Why `checkFunc` refuses a pair (a diagnostic). -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Option String :=
  let L := demandAliases f₁ f₂
  let Dl := deriveDemand f₁
  if !hPre f₁ then some "the input fails hPre"
  else if !usesOk f₁ (getD Dl) then some "the derived demand is not inductive"
  else if !demandOk f₁ Dl L then some "a value the output lost is no mask whose demand is within it"
  else AdceH.whyFunc structs globals (mapFunc L f₁) f₂

end Fe.Sonatina.Stage3.Place.KbDemand
