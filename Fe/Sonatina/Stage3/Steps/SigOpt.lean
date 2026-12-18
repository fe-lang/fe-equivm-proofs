import Fe.Sonatina.H.Layout
import Fe.Sonatina.Cfg.RenOp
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

/-- The elements of a list at the positions `kept` holds of in the plan list. -/
def selW {β α : Type} (kept : β → Bool) : List β → List α → List α
  | p :: ps, x :: xs => if kept p then x :: selW kept ps xs else selW kept ps xs
  | _, _ => []

/-- The elements of a list at the parameters a plan keeps. -/
abbrev selP {α : Type} (ps : List PParam) (xs : List α) : List α := selW PParam.kept ps xs

/-- The elements of a list at the lanes a plan keeps. -/
abbrev selL {α : Type} (ps : List PLane) (xs : List α) : List α := selW PLane.kept ps xs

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

/-- A block with the replacements of `σ`, and the signatures the plans give the calls (and the `ret`, of the function with plan
    `own`). -/
def xblock (P : Plans) (σ : List (Nat × Operand)) (own : Option Plan) (b : HBlock) : HBlock :=
  { b with phis := b.phis.map (mapPhi (resolve σ)), body := b.body.map (xstmt P σ), term := xterm σ own b.term }

def xform (P : Plans) (f : HFunc) : HFunc :=
  { f with
    params := match P.lookup f.name with
      | some p => selP p.params f.params
      | none => f.params
    rets := match P.lookup f.name with
      | some p => selL p.lanes f.rets
      | none => f.rets
    blocks := f.blocks.map (xblock P (sigma P f) (P.lookup f.name)) }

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

def _root_.Fe.Sonatina.Operand.isImm : Operand → Bool
  | .imm .. => true
  | .var _ => false

/-- The parameters of a function against their plans: a `const` parameter's immediate fits the parameter, a `fix` parameter's is an
    immediate. -/
def paramsCheck (f : HFunc) : List (Nat × Ty) → List PParam → Bool
  | q :: qs, pp :: pps => (match pp with
      | .const o => o.isImm && opFits f o q.2
      | .fix o => o.isImm
      | _ => true) && paramsCheck f qs pps
  | [], [] => true
  | _, _ => false

/-- The operands a `ret` returns against the plan's lanes: a dropped lane's operand has the lane's type, and a forwarded lane's
    is the parameter the lane names. -/
def retCheck (f : HFunc) : List Operand → List PLane → List Ty → Bool
  | o :: os, l :: ls, t :: ts => (match l with
      | .keep => true
      | .drop => opFits f o t
      | .fwd i => opFits f o t && match f.params[i]? with
        | some q => o == .var q.1
        | none => false) && retCheck f os ls ts
  | [], [], [] => true
  | _, _, _ => false

/-- The operand has the type: a value declared at it, or an immediate that fits it, via a type map `T`. -/
def opFitsM (T : Steps.NatMap Ty) (o : Operand) (ty : Ty) : Bool :=
  match o with
  | .var x => T.find? x == some ty
  | .imm b n => ty == .int b && decide (n < 2 ^ b)

theorem opFitsM_eq (f : HFunc) (o : Operand) (ty : Ty) : opFitsM f.tyMap o ty = opFits f o ty := by
  cases o <;> simp [opFitsM, opFits, HFunc.tyMap_find?]

/-- `paramsCheck` using a precomputed type map `T`. -/
def paramsCheckM (T : Steps.NatMap Ty) : List (Nat × Ty) → List PParam → Bool
  | q :: qs, pp :: pps => (match pp with
      | .const o => o.isImm && opFitsM T o q.2
      | .fix o => o.isImm
      | _ => true) && paramsCheckM T qs pps
  | [], [] => true
  | _, _ => false

theorem paramsCheckM_eq (f : HFunc) : ∀ (qs : List (Nat × Ty)) (pps : List PParam),
    paramsCheckM f.tyMap qs pps = paramsCheck f qs pps
  | q :: qs, pp :: pps => by
    simp only [paramsCheckM, paramsCheck, paramsCheckM_eq f qs pps]
    cases pp <;> simp [opFitsM_eq]
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

/-- `retCheck` using a precomputed type map `T`. -/
def retCheckM (T : Steps.NatMap Ty) (params : List (Nat × Ty)) : List Operand → List PLane → List Ty → Bool
  | o :: os, l :: ls, t :: ts => (match l with
      | .keep => true
      | .drop => opFitsM T o t
      | .fwd i => opFitsM T o t && match params[i]? with
        | some q => o == .var q.1
        | none => false) && retCheckM T params os ls ts
  | [], [], [] => true
  | _, _, _ => false

theorem retCheckM_eq (f : HFunc) : ∀ (os : List Operand) (ls : List PLane) (ts : List Ty),
    retCheckM f.tyMap f.params os ls ts = retCheck f os ls ts
  | o :: os, l :: ls, t :: ts => by
    simp only [retCheckM, retCheck, retCheckM_eq f os ls ts]
    cases l <;> simp [opFitsM_eq]
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl

/-- The own plan has a lane or parameter for each of the function's, at the function's types, and each `ret` fits the lanes. -/
def ownOk (P : Plans) (f : HFunc) : Bool :=
  match P.lookup f.name with
  | some p =>
    let T := f.tyMap
    p.paramTys == f.params.map (·.2) && p.retTys == f.rets && paramsCheckM T f.params p.params &&
      p.lanes.length == f.rets.length &&
      f.blocks.all fun b => match b.term with
        | .base (.ret os) => retCheckM T f.params os p.lanes p.retTys
        | _ => true
  | none => true

/-- The arguments of a call against the callee's plan: an operand that is a `fix` or `const` parameter's immediate once replaced,
    an operand of the parameter's type at a dropped one. -/
def argsCheck (f : HFunc) (σ : List (Nat × Operand)) : List Operand → List PParam → List Ty → Bool
  | a :: as, pp :: pps, t :: ts => (match pp.rep with
      | some o => resolve σ a == o && o.isImm
      | none => match pp with
        | .drop => opFits f a t
        | _ => true) && argsCheck f σ as pps ts
  | [], [], [] => true
  | _, _, _ => false

/-- `argsCheck` using a precomputed type map `T`. -/
def argsCheckM (T : Steps.NatMap Ty) (σ : List (Nat × Operand)) : List Operand → List PParam → List Ty → Bool
  | a :: as, pp :: pps, t :: ts => (match pp.rep with
      | some o => resolve σ a == o && o.isImm
      | none => match pp with
        | .drop => opFitsM T a t
        | _ => true) && argsCheckM T σ as pps ts
  | [], [], [] => true
  | _, _, _ => false

theorem argsCheckM_eq (f : HFunc) (σ : List (Nat × Operand)) :
    ∀ (as : List Operand) (pps : List PParam) (ts : List Ty),
      argsCheckM f.tyMap σ as pps ts = argsCheck f σ as pps ts
  | a :: as, pp :: pps, t :: ts => by
    simp only [argsCheckM, argsCheck, argsCheckM_eq f σ as pps ts]
    cases pp <;> simp [PParam.rep, opFitsM_eq]
  | [], [], [] => rfl
  | [], [], _ :: _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl

/-- The results of a call against the callee's plan: a dropped lane is bound at the lane's type. -/
def dstsCheck : List (Nat × Ty) → List PLane → List Ty → Bool
  | d :: ds, l :: ls, t :: ts => (match l with
      | .keep => true
      | _ => d.2 == t) && dstsCheck ds ls ts
  | [], [], [] => true
  | _, _, _ => false

/-- Each call of a function with a plan has the arguments and results the plan has: `argsCheck` and `dstsCheck`; a forwarded lane names an
    argument. -/
def callsOk (P : Plans) (σ : List (Nat × Operand)) (f : HFunc) : Bool :=
  let T := f.tyMap
  f.blocks.all fun b => b.body.all fun s => match callOf s with
    | some (g, as) => match P.lookup g with
      | some p => argsCheckM T σ as p.params p.paramTys && dstsCheck s.dsts p.lanes p.retTys &&
          p.lanes.all fun l => match l with
            | .fwd i => decide (i < as.length)
            | _ => true
      | none => true
    | none => true

/-- No replacement's operand is itself replaced. -/
def sigmaFinal (σ : List (Nat × Operand)) : Bool :=
  σ.all fun (_, o) => match o with
    | .var y => (σ.lookup y).isNone
    | _ => true

/-- The ids the plans drop from `f`: dead parameters and dead result lanes. -/
def dropIds (P : Plans) (f : HFunc) : List Nat :=
  (match P.lookup f.name with
    | some p => (f.params.zip p.params).filterMap fun (q, pp) => match pp with
      | .drop => some q.1
      | _ => none
    | none => []) ++
  f.blocks.flatMap fun b => b.body.flatMap fun s => match callOf s with
    | some (g, _) => match P.lookup g with
      | some p => (s.dsts.zip p.lanes).filterMap fun (d, l) => match l with
        | .drop => some d.1
        | _ => none
      | none => []
    | none => []

/-- The value `v` is an operand of the function. -/
def occurs (f : HFunc) (v : Nat) : Bool :=
  f.blocks.any fun b => b.phis.any (fun φ => φ.incoming.any fun q => q.1 == .var v) ||
    b.body.any (fun s => s.inst.ops.any (· == .var v)) || b.term.ops.any (· == .var v)

/-- Every variable operand of `f`, as a `NatMap` set. -/
def occursSet (f : HFunc) : Steps.NatMap Unit :=
  natSet (f.blocks.flatMap fun b =>
    b.phis.flatMap (fun φ => φ.incoming.flatMap (·.1.ids)) ++
    b.body.flatMap (fun s => s.inst.ops.flatMap Operand.ids) ++
    b.term.ops.flatMap Operand.ids)

private theorem mem_op_ids_iff (o : Operand) (v : Nat) : v ∈ o.ids ↔ o = .var v := by
  cases o <;> simp [Operand.ids, eq_comm]

private theorem op_beq_iff (a b : Operand) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqOperand.beq]

theorem in_occursSet (f : HFunc) (v : Nat) : inSet (occursSet f) v = occurs f v := by
  rw [occursSet, natSet_find?_isSome]
  apply Bool.eq_iff_iff.mpr
  simp [occurs, List.mem_flatMap, List.mem_append, mem_op_ids_iff, op_beq_iff, or_assoc]

/-- The ids a block's phis and statements define. -/
def dstIds (f : HFunc) : List Nat :=
  f.blocks.flatMap fun b => b.phis.map (·.dst) ++ b.body.flatMap fun s => s.dsts.map (·.1)

/-- Each operand a call passes to a forwarded lane, as the replaced parameters have it, is in scope at the call. -/
def fwdOk (P : Plans) (f : HFunc) : Bool :=
  let F := f.skel
  let D := Steps.defsOf F
  let T := Steps.domTree F
  let cs := constSub P f
  f.blocks.all fun b => b.body.zipIdx.all fun (s, k) => match callOf s with
    | some (g, as) => match P.lookup g with
      | some p => p.lanes.all fun l => match l with
        | .fwd i => match as[i]? with
          | some a => Steps.useOk D T b.id k (resolve cs a)
          | none => false
        | _ => true
      | none => true
    | none => true

/-- The plan fits the function, its calls, its replacements; the function is well formed (`hPre`: SSA and dominance, so every
    operand the output drops is bound where it is dropped); nothing the plans drop is read by the output; no phi or statement
    defines a parameter; the parameters have distinct ids. -/
def wf (P : Plans) (f : HFunc) : Bool :=
  let σ := sigma P f
  let xf := xform P f
  let occ := occursSet xf
  let ds := natSet (dstIds f)
  ownOk P f && callsOk P σ f && sigmaFinal σ && hPre f &&
    (dropIds P f).all (fun v => !inSet occ v) &&
    (constSub P f).all (fun (x, _) => !inSet ds x) && f.params.all (fun q => !inSet ds q.1) &&
    decide (f.params.map (·.1)).Nodup && fwdOk P f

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
  else if !(dropIds P f).all (fun v => !occurs (xform P f) v) then some "the output reads a value the plans drop"
  else if !(constSub P f).all (fun (x, _) => !(dstIds f).contains x) then some "a replaced parameter is defined by a phi or statement"
  else if !f.params.all (fun q => !(dstIds f).contains q.1) then some "a parameter is defined by a phi or statement"
  else if !decide (f.params.map (·.1)).Nodup then some "two parameters have one id"
  else if !fwdOk P f then some "an argument a forwarded lane takes is not in scope at its call"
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

/-- The entry keeps its signature; the plans are of listed functions; each listed function is checked against the section's; each
    function that is not listed is checked against itself (it may call a function whose parameter the plans replace). -/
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

/-- Any immediate argument passed at parameter `i` in a call to `g` in `I`. -/
def callImmAt (I : HModule) (g : String) (i : Nat) : Option Operand :=
  I.funcs.findSome? fun fn => fn.blocks.findSome? fun b => b.body.findSome? fun s =>
    match callOf s with
    | some (h, as) =>
      if h == g then match as[i]? with
        | some (.imm b n) => some (.imm b n)
        | _ => none
      else none
    | none => none

def planOf (I O : HModule) (f f' : HFunc) : Plan :=
  let site := callPair I O f.name
  let pflags : List Bool := align f.params f'.params
  let params := (pflags.zipIdx).map fun (k, i) =>
    match f.params[i]?, callImmAt I f.name i with
    | some q, some (.imm b n) =>
      if k then (if occurs f q.1 && !occurs f' q.1 then PParam.fix (.imm b n) else .keep)
      else if occurs f q.1 then .const (.imm b n) else .drop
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

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime


/-- Why `secCheckUpdate` refuses, if it does: the first listed function whose pair `whyFunc` refuses, or the entry or an unlisted
    function that is involved. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  if secCheckUpdate S' pre then none
  else
    let P := inferPlans S' pre
    if (P.lookup S'.entry).isSome then some s!"{S'.entry}: the entry function changes its signature"
    else
      match pre.findSome? fun f => match S'.module.func? f.name with
        | none => some s!"{f.name}: not in the object after the step"
        | some f' => (whyFunc P f f').map fun r => s!"{f.name}: {r}" with
      | some r => some r
      | none =>
        match S'.module.funcs.findSome? fun g =>
            if pre.any (·.name == g.name) then none else (whyFunc P g g).map fun r => s!"{g.name}: {r}" with
        | some r => some r
        | none => some "refused"

def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map ("init", ·)) <|> ((whySec h'.runtime runtime).map ("runtime", ·))

end Fe.Sonatina.Stage3.Place.SigOpt
