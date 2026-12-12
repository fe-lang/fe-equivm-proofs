import Fe.Sonatina.Cfg.AddFreshCheck
import Fe.Sonatina.Cfg.AdceHCheck

/-!
# Pure executable checker definitions for `BrCanonX`

Split from `Fe/Sonatina/Stage3/Steps/BrCanonX.lean` so kernel leaf modules can run
`BrCanonX.checkFunc` and `BrCanonX.checkWitness` without importing `H.Sem`, `EVMLean`,
or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.BrCanonX

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The normal form of a condition -/

/-- What a condition's `≠ 0` is: a word that is not zero, or a comparison. -/
inductive Atom where
  | nz (x : Operand)
  | cmp (op : CmpOp) (a b : Operand)
  deriving DecidableEq, Repr

/-- The comparisons whose negation is another: `le` is `¬gt`, `ge` is `¬lt`, … -/
def invCmp : CmpOp → Option CmpOp
  | .le => some .gt
  | .ge => some .lt
  | .sle => some .sgt
  | .sge => some .slt
  | .ne => some .eq
  | _ => none

/-- A comparison of `x` with `0` that is `x ≠ 0` (`false`) or its negation (`true`). -/
def zeroCmp (op : CmpOp) (a b : Operand) : Option (Bool × Operand) :=
  match op, a, b with
  | .ne, x, .imm _ 0 | .ne, .imm _ 0, x | .gt, x, .imm _ 0 | .lt, .imm _ 0, x => some (false, x)
  | .eq, x, .imm _ 0 | .eq, .imm _ 0, x | .le, x, .imm _ 0 | .ge, .imm _ 0, x => some (true, x)
  | _, _, _ => none

/-- `eq x 1.i1` (`false`) and `ne x 1.i1` (`true`), in either order, of `x` declared `i1`. -/
def litCmp (tys : Nat → Option Ty) (op : CmpOp) (a b : Operand) : Option (Bool × Operand) :=
  match op, a, b with
  | .eq, .var x, .imm 1 1 | .eq, .imm 1 1, .var x => if tys x = some (.int 1) then some (false, .var x) else none
  | .ne, .var x, .imm 1 1 | .ne, .imm 1 1, .var x => if tys x = some (.int 1) then some (true, .var x) else none
  | _, _, _ => none

/-- An instruction whose value is `≠ 0` exactly when an operand's is (`false`) or is not (`true`). -/
def stepOf (tys : Nat → Option Ty) : HInst → Option (Bool × Operand)
  | .base (.isZero a) => some (true, a)
  | .base (.not (.var a)) => if tys a = some (.int 1) then some (true, .var a) else none
  | .base (.cmp op a b) => (zeroCmp op a b).or (litCmp tys op a b)
  | _ => none

/-- A comparison as an atom, its negation for `le`, `ge`, `sle`, `sge`, `ne`. -/
def atomOf : HInst → Option (Bool × Atom)
  | .base (.cmp op a b) =>
    some (match invCmp op with
      | some op' => (true, .cmp op' a b)
      | none => (false, .cmp op a b))
  | _ => none

/-- The instructions `normCond` reads, and the ones the check adds: comparisons, `is_zero`, `not`. -/
def condInst : HInst → Bool
  | .base (.cmp ..) | .base (.isZero _) | .base (.not _) => true
  | _ => false

/-- The single-result statements of `f` of `condInst`, by result. -/
def condList (f : HFunc) : List (Nat × HStmt) :=
  f.blocks.flatMap fun b => b.body.filterMap fun s =>
    match s.dsts with
    | [(v, _)] => if condInst s.inst then some (v, s) else none
    | _ => none

def condDefs (f : HFunc) : Steps.NatMap HStmt := Steps.NatMap.ofList (condList f)

/-- `c ≠ 0` as `(neg, atom)`: `neg ⊕ atom` (`normCond_spec`). -/
def normCond (defs : Steps.NatMap HStmt) (tys : Nat → Option Ty) : Nat → Operand → Bool × Atom
  | 0, c => (false, .nz c)
  | n + 1, c =>
    match c with
    | .var v =>
      match defs.find? v with
      | some s =>
        match stepOf tys s.inst with
        | some (ng, x) =>
          let r := normCond defs tys n x
          (ng != r.1, r.2)
        | none => (atomOf s.inst).getD (false, .nz c)
      | none => (false, .nz c)
    | .imm .. => (false, .nz c)

/-! ## The terminators -/

/-- What `termEqOk` reads of `f₁`: the definitions, the declared types, the fuel and the scope. -/
structure TCtx where
  defs : Steps.NatMap HStmt
  tys : Nat → Option Ty
  fuel : Nat
  D : Steps.NatMap Steps.Def
  dom : Steps.DomTree

/-- Build `TCtx` from `f` reusing precomputed `D` and `dom`, with a `NatMap`-backed type lookup. -/
def ctxOfWith (f : HFunc) (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree) : TCtx :=
  let tm := Steps.NatMap.ofList (Cfg.declsOf f)
  ⟨condDefs f, fun x => tm.find? x, f.blocks.foldl (fun n b => n + b.body.length) 1, D, dom⟩

def ctxOf (f : HFunc) : TCtx := ctxOfWith f (Steps.defsOf f.skel) f.dom

theorem ctxOf_defs (f : HFunc) : (ctxOf f).defs = condDefs f := rfl

/-- The terminator `t'` replaces the block `b`'s: it is `b`'s, or a `br c' T' F'` where `b` ends in `br c T F`, `c'` is in scope at the
    end of `b`, the two conditions have one atom, the targets are the same and the negations equal, or swapped and different. -/
def termEqOk (X : TCtx) (b : HBlock) (t' : HTerm) : Bool :=
  decide (t' = b.term) ||
    match b.term, t' with
    | .base (.br c nz z), .base (.br c' nz' z') =>
      Steps.useOkE X.D X.dom b.id b.body.length c' &&
        let r₁ := normCond X.defs X.tys X.fuel c
        let r₂ := normCond X.defs X.tys X.fuel c'
        decide (r₁.2 = r₂.2) && ((nz' == nz && z' == z && r₁.1 == r₂.1) || (nz' == z && z' == nz && r₁.1 != r₂.1))
    | _, _ => false

/-! ## The check -/

/-- The block's statements with the output's new ones (results the input lacks) put where the output has them (fuel: the two
    lengths; untrusted). -/
def addNew (fids : Steps.NatMap Unit) : Nat → List HStmt → List HStmt → List HStmt
  | 0, inp, _ => inp
  | _ + 1, [], out => out.filter fun o => !o.dsts.isEmpty && o.dsts.all fun d => (fids.find? d.1).isNone
  | n + 1, s :: inp, [] => s :: addNew fids n inp []
  | n + 1, s :: inp, o :: out =>
    if s = o then s :: addNew fids n inp out
    else if !o.dsts.isEmpty && o.dsts.all (fun d => (fids.find? d.1).isNone) then o :: addNew fids n (s :: inp) out
    else s :: addNew fids n inp (o :: out)

/-- `f` with the output's new statements, and that with the output's terminators (untrusted). -/
def mids (f f' : HFunc) : HFunc × HFunc :=
  let fids : Steps.NatMap Unit := f.ids.foldl (fun m x => m.insert x ()) .empty
  let f₁ : HFunc := { f with blocks := (f.blocks.zip f'.blocks).map fun (b, b') =>
    { b with body := addNew fids (b.body.length + b'.body.length + 1) b.body b'.body } }
  (f₁, { f₁ with blocks := (f₁.blocks.zip f'.blocks).map fun (b, b') => { b with term := b'.term } })

/-- `f₂` is `f₁` with terminators `termEqOk` accepts, reusing precomputed `D` and `dom`. -/
def termsOkWith (D : Steps.NatMap Steps.Def) (dom : Steps.DomTree) (f₁ f₂ : HFunc) : Bool :=
  let X := ctxOfWith f₁ D dom
  decide (f₂.params = f₁.params) && f₂.blocks.length == f₁.blocks.length &&
    (f₂.blocks.zip f₁.blocks).all fun (b', b) =>
      b'.id == b.id && decide (b'.phis = b.phis) && decide (b'.body = b.body) && termEqOk X b b'.term

/-- `f₂` is `f₁` with terminators `termEqOk` accepts. -/
def termsOk (f₁ f₂ : HFunc) : Bool := termsOkWith (Steps.defsOf f₁.skel) f₁.dom f₁ f₂

/-- `f'` is `f` with conditions of branches rewritten to say the same, perhaps negated with the targets swapped: the new statements
    added, the terminators replaced, the statements no longer needed removed.  `hPre`, the costliest, is checked last. -/
def checkFunc (S : HSection) (f f' : HFunc) : Bool :=
  let p := mids f f'
  AddFresh.addOkWithB condInst f p.1 &&
    let Sc := DomScope.of p.1
    termsOkWith Sc.defs Sc.dom p.1 p.2 && AdceH.checkFuncNoPre S.module.structs S.module.globals p.2 f' &&
      hPreWith Sc.skel Sc.dom

/-- Witness-passing `BrCanonX` check: takes precomputed intermediate functions `f₁` and `f₂`,
    skipping `mids` (`addNew`) in the kernel and reading only `structs` and `globals`. -/
def checkWitness (structs : List (String × List Ty)) (globals : List HGlobal) (f f' f₁ f₂ : HFunc) : Bool :=
  (decide (f₁ = f) || AddFresh.addOkWithB condInst f f₁) &&
    let Sc := DomScope.of f₁
    termsOkWith Sc.defs Sc.dom f₁ f₂ && AdceH.checkFuncNoPre structs globals f₂ f' &&
      hPreWith Sc.skel Sc.dom

/-- Same as `checkWitness`, verifying an explicit dominator tree `T` for `f₁` instead of computing `f₁.dom`. -/
def checkWitnessWithDom (structs : List (String × List Ty)) (globals : List HGlobal) (T : Steps.DomTree)
    (f f' f₁ f₂ : HFunc) : Bool :=
  (decide (f₁ = f) || AddFresh.addOkWithB condInst f f₁) &&
    let Sc := DomScope.ofWithDom f₁ T
    termsOkWith Sc.defs Sc.dom f₁ f₂ && AdceH.checkFuncNoPre structs globals f₂ f' &&
      hPreWith Sc.skel Sc.dom

end Fe.Sonatina.Stage3.Place.BrCanonX
