import Fe.Sonatina.Cfg.Rename
import Fe.Sonatina.Cfg.DefinedH
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# Signature changes of `aggregate_cleanup` (`s3/sigopt`): the checker

`uniform_const_arg`, `dead_arg_elim`, `dead_ret_elim` and `forwarded_ret_elim` change the signature of a function and every call
of it.  A `Plan` says, for each parameter of the input function, whether it is kept, dropped, or dropped because every call passes
one immediate that the body uses instead, and, for each result lane, whether it is kept, dropped, or dropped because every `ret`
returns one parameter that callers use as their own argument.  `inferPlans` reads the plans off the before and after functions
(untrusted); `xform P f` is the function the plans make of `f`; `checkFunc P f f'` is `xform P f = f'` with what the proof reads
of the plans.
-/

namespace Fe.Sonatina.Stage3.Place.SigOpt

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- What a pass does to a parameter: keeps it, drops it, keeps it and puts the immediate in its uses (`uniform_const_arg`: the
    body no longer reads it), or drops it and puts the immediate in its uses. -/
inductive PParam where
  | keep | drop | fix (o : Operand) | const (o : Operand)
  deriving DecidableEq, Repr, Inhabited

/-- What a pass does to a result lane: keeps it, drops it, or drops it and has callers use argument `i` in its place. -/
inductive PLane where
  | keep | drop | fwd (i : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Plan where
  /-- The input function's parameter types and result types. -/
  paramTys : List Ty
  retTys : List Ty
  params : List PParam
  lanes : List PLane
  deriving DecidableEq, Repr, Inhabited

/-- The plans of the functions that change signature, by name. -/
abbrev Plans := List (String × Plan)

def PParam.kept : PParam → Bool
  | .keep | .fix _ => true
  | _ => false

/-- The immediate a parameter's uses are replaced by. -/
def PParam.rep : PParam → Option Operand
  | .fix o | .const o => some o
  | _ => none

def PLane.kept : PLane → Bool
  | .keep => true
  | _ => false

/-- The elements of a list at the parameters a plan keeps. -/
def selP {α : Type} : List PParam → List α → List α
  | p :: ps, x :: xs => if p.kept then x :: selP ps xs else selP ps xs
  | _, _ => []

/-- The elements of a list at the lanes a plan keeps. -/
def selL {α : Type} : List PLane → List α → List α
  | p :: ps, x :: xs => if p.kept then x :: selL ps xs else selL ps xs
  | _, _ => []

/-! ## The function the plans make of `f` -/

/-- A call's callee and arguments. -/
def callOf (s : HStmt) : Option (String × List Operand) :=
  match s.inst with
  | .base (.call g as) => some (g, as)
  | _ => none

/-- `v ↦ o`: the immediates of the own plan's `const` parameters. -/
def constSub (P : Plans) (f : HFunc) : List (Nat × Operand) :=
  match P.lookup f.name with
  | some p => (f.params.zip p.params).filterMap fun (q, pp) => pp.rep.map (q.1, ·)
  | none => []

/-- The operand with the replacement of `σ` for a value, if it has one. -/
def resolve (σ : List (Nat × Operand)) : Operand → Operand
  | .var x => (σ.lookup x).getD (.var x)
  | o => o

/-- `d ↦ o`: a call's forwarded result lane `d` is the call's argument `o`, as the constants of `σc` replace it. -/
def fwdSub (P : Plans) (σc : List (Nat × Operand)) (f : HFunc) : List (Nat × Operand) :=
  f.blocks.flatMap fun b => b.body.flatMap fun s => match callOf s with
    | some (g, as) => match P.lookup g with
      | some p => (s.dsts.zip p.lanes).filterMap fun (d, l) => match l with
        | .fwd i => (as[i]?).map fun o => (d.1, resolve σc o)
        | _ => none
      | none => []
    | none => []

def sigma (P : Plans) (f : HFunc) : List (Nat × Operand) :=
  constSub P f ++ fwdSub P (constSub P f) f

/-- A statement with the replacements of `σ`, and a call with the signature its callee's plan gives. -/
def xstmt (P : Plans) (σ : List (Nat × Operand)) (s : HStmt) : HStmt :=
  match callOf s with
  | some (g, as) => match P.lookup g with
    | some p => ⟨selL p.lanes s.dsts, .base (.call g (selP p.params (as.map (resolve σ))))⟩
    | none => s.mapOps (resolve σ)
  | none => s.mapOps (resolve σ)

def xterm (σ : List (Nat × Operand)) (own : Option Plan) : HTerm → HTerm
  | .base (.ret os) => match own with
    | some p => .base (.ret (selL p.lanes (os.map (resolve σ))))
    | none => .base (.ret (os.map (resolve σ)))
  | t => t.mapOps (resolve σ)

def xform (P : Plans) (f : HFunc) : HFunc :=
  let σ := sigma P f
  let own := P.lookup f.name
  { f with
    params := match own with
      | some p => selP p.params f.params
      | none => f.params
    rets := match own with
      | some p => selL p.lanes f.rets
      | none => f.rets
    blocks := f.blocks.map fun b =>
      { b with phis := b.phis.map (mapPhi (resolve σ)), body := b.body.map (xstmt P σ), term := xterm σ own b.term } }

/-! ## What the proof reads of the plans -/

/-- The function has a plan, or calls a function that has one. -/
def involved (P : Plans) (f : HFunc) : Bool :=
  (P.lookup f.name).isSome || f.blocks.any fun b => b.body.any fun s => match callOf s with
    | some (g, _) => (P.lookup g).isSome
    | none => false

/-- The operand has the type: a value declared at it, or an immediate that fits it. -/
def opFits (f : HFunc) (o : Operand) (ty : Ty) : Bool :=
  match o with
  | .var x => f.decls.lookup x == some ty
  | .imm b n => ty == .int b && decide (n < 2 ^ b)

/-- The own plan has a lane or parameter for each of the function's, at the function's types; a `const` parameter's immediate
    fits it; and each `ret` has a value for each lane, of the lane's type where the lane is dropped, and returns the parameter a
    forwarded lane names. -/
def ownOk (P : Plans) (f : HFunc) : Bool :=
  match P.lookup f.name with
  | some p => p.params.length == f.params.length && p.lanes.length == f.rets.length &&
      p.paramTys == f.params.map (·.2) && p.retTys == f.rets &&
      ((f.params.zip p.params).all fun (q, pp) => match pp with
        | .const o => opFits f o q.2
        | _ => true) &&
      f.blocks.all fun b => match b.term with
        | .base (.ret os) => os.length == p.lanes.length &&
            (((os.zip p.lanes).zip p.retTys).all fun ((o, l), t) => match l with
              | .keep => true
              | .drop => opFits f o t
              | .fwd i => opFits f o t && match f.params[i]? with
                | some q => o == .var q.1
                | none => false)
        | _ => true
  | none => true

/-- Each call of a function with a plan has the arguments and results the plan has, passes its immediate to each `const` or `fix`
    parameter and an operand of the parameter's type to each dropped one, binds each dropped lane at its type, and names an
    argument for each forwarded lane. -/
def callsOk (P : Plans) (σ : List (Nat × Operand)) (f : HFunc) : Bool :=
  f.blocks.all fun b => b.body.all fun s => match callOf s with
    | some (g, as) => match P.lookup g with
      | some p => p.params.length == as.length && p.lanes.length == s.dsts.length &&
          (((as.zip p.params).zip p.paramTys).all fun ((a, pp), t) => match pp.rep with
            | some o => resolve σ a == o
            | none => match pp with
              | .drop => opFits f a t
              | _ => true) &&
          (((s.dsts.zip p.lanes).zip p.retTys).all fun ((d, l), t) => match l with
            | .keep => true
            | .drop => d.2 == t
            | .fwd i => d.2 == t && decide (i < as.length))
      | none => true
    | none => true

/-- No replacement's operand is itself replaced. -/
def sigmaFinal (σ : List (Nat × Operand)) : Bool :=
  σ.all fun (_, o) => match o with
    | .var y => (σ.lookup y).isNone
    | _ => true

def wf (P : Plans) (f : HFunc) : Bool :=
  ownOk P f && callsOk P (sigma P f) f && sigmaFinal (sigma P f) && hPre f

/-- `f'` is the function the plans make of `f`. -/
def checkFunc (P : Plans) (f f' : HFunc) : Bool :=
  if involved P f then wf P f && decide (xform P f = f') else decide (f' = f)

/-- Why not, if not. -/
def whyFunc (P : Plans) (f f' : HFunc) : Option String :=
  if !involved P f then (if decide (f' = f) then none else some "an unplanned function changed")
  else if !ownOk P f then some "the plan does not fit the function (lanes, a forwarded lane's parameter)"
  else if !callsOk P (sigma P f) f then some "a call does not fit its callee's plan (arguments, results, constant)"
  else if !sigmaFinal (sigma P f) then some "a replaced value is replaced by a replaced value"
  else if !hPre f then some "the input fails hPre"
  else
    let g := xform P f
    if decide (g = f') then none
    else if g.params != f'.params then some "parameters differ"
    else if g.rets != f'.rets then some "result types differ"
    else match (g.blocks.zip f'.blocks).findSome? fun (b, b') =>
        if b == b' then none
        else if b.phis != b'.phis then some s!"block{b.id}: phis differ"
        else if b.term != b'.term then some s!"block{b.id}: terminator differs"
        else some s!"block{b.id}: statements differ" with
      | some r => some r
      | none => some "blocks differ"

/-- The functions of the section the plans do not name are the input's, those listed are checked against the section's. -/
def secCheck (P : Plans) (S' : HSection) (pre : List HFunc) : Bool :=
  (P.lookup S'.entry).isNone &&
  P.all (fun (g, _) => pre.any (·.name == g)) &&
  pre.all (fun f => match S'.module.func? f.name with
    | some f' => checkFunc P f f'
    | none => false) &&
  S'.module.funcs.all fun g => pre.any (·.name == g.name) || checkFunc P g g

/-! ## The plans of a step, read off the functions before and after (untrusted) -/

/-- Which elements of `xs` a subsequence `ys` keeps. -/
def align {α : Type} [BEq α] : List α → List α → List Bool
  | x :: xs, y :: ys => if x == y then true :: align xs ys else false :: align xs (y :: ys)
  | xs, [] => xs.map fun _ => false
  | [], _ => []

/-- A call of `g` in a function of `I`, with the statement at the same place in the function of `O`. -/
def callPair (I O : HModule) (g : String) : Option (HStmt × HStmt) :=
  I.funcs.findSome? fun f => match O.func? f.name with
    | none => none
    | some f' => (f.blocks.zip f'.blocks).findSome? fun (b, b') => (b.body.zip b'.body).findSome? fun (s, s') =>
        match callOf s with
        | some (h, _) => if h == g then some (s, s') else none
        | none => none

/-- The value `v` occurs in the function (parameters excepted). -/
def occurs (f : HFunc) (v : Nat) : Bool :=
  f.blocks.any fun b => b.phis.any (fun φ => φ.incoming.any fun q => q.1 == .var v) ||
    b.body.any (fun s => s.inst.ops.any (· == .var v)) || b.term.ops.any (· == .var v)

/-- The parameter every `ret` of `f` returns at lane `j`, if there is one. -/
def fwdParam (f : HFunc) (j : Nat) : Option Nat :=
  let rets : List (List Operand) := f.blocks.filterMap fun b => match b.term with
    | .base (.ret os) => some os
    | _ => none
  match rets with
  | [] => none
  | os :: rest => match os[j]? with
    | some (.var v) => if rest.all (fun os' => os'[j]? == some (.var v)) then f.params.findIdx? (·.1 == v) else none
    | _ => none

def planOf (I O : HModule) (f f' : HFunc) : Plan :=
  let site := callPair I O f.name
  let pflags : List Bool := align f.params f'.params
  let params := (pflags.zipIdx).map fun (k, i) =>
    match f.params[i]?, site with
    | some q, some (s, _) => match callOf s with
      | some (_, as) => match as[i]? with
        | some (.imm b n) =>
          if k then (if occurs f q.1 && !occurs f' q.1 then PParam.fix (.imm b n) else .keep)
          else if occurs f q.1 then .const (.imm b n) else .drop
        | _ => if k then .keep else .drop
      | none => if k then .keep else .drop
    | _, _ => if k then .keep else .drop
  let lflags : List Bool := match site with
    | some (s, s') => align (α := Nat) (s.dsts.map (·.1)) (s'.dsts.map (·.1))
    | none => align f.rets f'.rets
  let lanes := (lflags.zipIdx).map fun (k, j) =>
    if k then PLane.keep
    else match fwdParam f j with
      | some i => .fwd i
      | none => .drop
  ⟨f.params.map (·.2), f.rets, params, lanes⟩

/-- The plans of the functions `pre` lists, against the section after. -/
def inferPlans (S' : HSection) (pre : List HFunc) : Plans :=
  let I := (S'.update pre).module
  pre.filterMap fun f => match S'.module.func? f.name with
    | some f' =>
      let p := planOf I S'.module f f'
      if p.params.all (· == .keep) && p.lanes.all (· == .keep) then none else some (f.name, p)
    | none => none

def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool := secCheck (inferPlans S' pre) S' pre

end Fe.Sonatina.Stage3.Place.SigOpt
