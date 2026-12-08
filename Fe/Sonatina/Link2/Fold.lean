import Fe.Sonatina.Link2.SpecSteps

/-!
# The evaluator of folds: pure mirrors of the specification's helpers (tip T4c1)

The compiler folds a statement whose operands it knows into a constant, and a call of a body it can run on known
arguments into the value the call returns (the lowering record's N2 bodies).  The checker reads N0, the program's own
bodies, and accepts an N0 `define` that no U instruction carries when it computes the value the plan holds for it
(`Templates.lean`, `foldOk`).  It computes that value here, with pure functions that mirror fe-spec's, each tied to the
helper it mirrors by an equality of monadic programs, for every host, `ρ` and `σ` (`FoldSound.lean`):

- `binaryP`, `unaryP`, `castP` (`castWrapP`), `constP`: `binaryValue` of integers and `bool`s, `unaryValue`, `castValue`
  between integer and `bool` types, `constValue` (no bytes constant: a `DynString` literal is fresh memory);
- `exprP`: `evalExpr` of the expressions that read only values and the program (`forward`, `const`, `unary`, `binary`,
  `scalarCast`, `aggregateMake`, `enumMake`, `structuralRepack`), the values read through a lookup `val`;
- `intrinsicP`: `intrinsic` of a bit cast or a numeric operator, of no reference argument;
- `enterP`: `enter` of a body whose roots are temporaries or capability representations (no cell, no effect), that
  updates no drop flag, on arguments of no capability type, none a reference copied for a session;
- `jumpP`: `jump`;
- `runS`: the machine's steps over a stack of such frames: `define`s of such expressions, calls with no effect argument
  of such bodies (a frame pushed) and intrinsics, `goto`, `branch`, `return` (a frame popped, its value the caller's).

`runS` takes fuel, one unit per step: when it runs out the evaluator gives `none`, and the checker refuses; so does any
step it does not mirror.  `callP`: the value a call of a body returns, run by `runS` from `enterP`'s frame.
-/

namespace Fe.Link2.Fold

open Fe.IR Fe.Sem

/-! ## Operators, casts, constants -/

/-- `liftOp`'s value: an operation that does not fail. -/
def opP {α : Type} : OpResult α → Option α
  | .ok a => some a
  | .error _ => none

/-- `binaryValue`. -/
def binaryP (P : Program) (ty : TypeId) (op : BinOp) (a b : Value) : Option Value :=
  match a, b, op with
  | .int x, .int y, .comp c => some (.bool (IntTy.compare c x y))
  | .int x, .int y, op => do return .int (← opP ((← intTy? P ty).arith op x y))
  | .bool x, .bool y, .bitAnd => some (.bool (x && y))
  | .bool x, .bool y, .bitOr => some (.bool (x || y))
  | .bool x, .bool y, .bitXor | .bool x, .bool y, .comp .notEq => some (.bool (x != y))
  | .bool x, .bool y, .comp .eq => some (.bool (x == y))
  | _, _, _ => none

/-- `unaryValue`. -/
def unaryP (P : Program) (ty : TypeId) (op : UnOp) (a : Value) : Option Value :=
  match op, a with
  | .not, .bool b => some (.bool !b)
  | .neg mode, .int n => do return .int (← opP ((← intTy? P ty).neg mode n))
  | .bitNot, .int n => do return .int ((← intTy? P ty).bitNot n)
  | _, _ => none

/-- `castWrap` of a scalar between integer and `bool` types. -/
def castWrapP (P : Program) (from_ dst : TypeId) (v : Value) : Option Value := do
  let fromInfo ← P.types[from_]?
  let toInfo ← P.types[dst]?
  match fromInfo.kind, toInfo.kind, v with
  | .int .., .int bits signed, .int n => some (.int ((⟨bits, signed⟩ : IntTy).wrap n))
  | .bool, .int .., .bool b => some (.int (if b then 1 else 0))
  | .int .., .bool, .int n => some (.bool (n != 0))
  | .bool, .bool, v => some v
  | _, _, _ => none

/-- `castValue` of a scalar of a type that is no one-field product (`peelScalar` peels nothing). -/
def castP (P : Program) (from_ dst : TypeId) (v : Value) : Option Value := do
  let info ← P.types[from_]?
  if (oneField info).isSome then none else castWrapP P from_ dst v

mutual

/-- `constValue` of a constant with no bytes. -/
def constP (P : Program) : ConstValue → Option Value
  | .unit => some unitValue
  | .bool _ b => some (.bool b)
  | .int ty n =>
    match intTy? P ty with
    | some t => if t.fits n.val then some (.int n.val) else none
    | none => none
  | .bytes .. => none
  | .tuple _ ⟨elems⟩ | .struct _ ⟨elems⟩ | .array _ ⟨elems⟩ => do return .agg (← constsP P elems).toArray
  | .enum _ variant ⟨fields⟩ => do return .variant variant (← constsP P fields).toArray

/-- `constValues`. -/
def constsP (P : Program) : List ConstValue → Option (List Value)
  | [] => some []
  | e :: es => do
    let v ← constP P e
    return v :: (← constsP P es)

end

/-! ## Expressions -/

/-- `evalExpr` in a frame of body `b` whose values `val` gives: an expression that reads only values and the
    program. -/
def exprP (P : Program) (b : Body) (val : ValueId → Option Value) : Expr → Option Value
  | .forward src => val src.value
  | .const (.value c) | .const (.description c) | .const (.evidence c) | .const (.ref _ _ (some c)) => constP P c
  | .unary op u => do unaryP P (← b.values[u.value]?).ty op (← val u.value)
  | .binary op x y => do binaryP P (← b.values[x.value]?).ty op (← val x.value) (← val y.value)
  | .scalarCast u dst => do castP P (← b.values[u.value]?).ty dst (← val u.value)
  | .aggregateMake _ fields => do return .agg (← fields.mapM (val ·.value))
  | .enumMake _ variant fields => do return .variant variant (← fields.mapM (val ·.value))
  | .structuralRepack src _ => val src.value
  | _ => none

/-- `scalarArgs` of arguments none a reference: each argument as it is, of its parameter's type, or of the target type
    of a capability parameter (a view given the value it views). -/
def scalarArgsP (P : Program) (params : Array TypeId) (args : Array Value) : Option (Array TypeId × Array Value) := do
  let typed ← (params.zip args).mapM fun (param, arg) => do
    let info ← P.types[param]?
    match info.kind, arg with
    | .capability _ _, .ref _ => none
    | .capability _ target, arg => some (target, arg)
    | _, arg => some (param, arg)
  return (typed.map (·.1), typed.map (·.2))

/-- `intrinsic` of a bit cast or a numeric operator (binary or unary). -/
def intrinsicP (P : Program) (kind : IntrinsicKind) (params : Array TypeId) (result : TypeId) (args : Array Value) :
    Option Value :=
  if params.size != args.size then none else do
  let (params, args) ← scalarArgsP P params args
  let param0 := (params[0]?).getD result
  match kind with
  | .bitcast => castP P param0 result (← args[0]?)
  | .numeric (.binary op) =>
    match args.toList with
    | [a, b] => binaryP P param0 op a b
    | _ => none
  | .numeric (.unary op) =>
    match args.toList with
    | [a] => unaryP P param0 op a
    | _ => none
  | _ => none

/-! ## Frames -/

/-- `Frame.value`. -/
def valP (fr : Frame) (v : ValueId) : Option Value :=
  match fr.env[v]? with
  | some (some x) => some x
  | _ => none

/-- A root `enter` makes no cell for and takes no effect for: a temporary or a capability's representation. -/
def pureRoot (info : RootInfo) : Bool :=
  match info.kind with
  | .temporary _ | .capabilityRepresentation _ => true
  | _ => false

/-- The body updates no drop flag. -/
def noFlags (b : Body) : Bool := b.drops.all (·.updates.isEmpty)

/-- The frame `enter` makes for a call of `func`, whose body is `b` and whose roots are all `pureRoot`, before its
    inputs. -/
def entryFrame (func : FuncId) (b : Body) : Frame :=
  { func, body := b, block := b.entry, stmt := 0, env := Array.replicate b.values.size none,
    roots := b.roots.map fun _ => none, borrows := #[], pending := none, sessions := #[],
    flags := (b.drops.map (·.flags)).getD #[] }

/-- A capability type. -/
def isCap : TyKind → Bool
  | .capability .. => true
  | _ => false

/-- A reference. -/
def isRef : Value → Bool
  | .ref _ => true
  | _ => false

/-- `enter`'s input: argument `index`, of no capability type and not a reference copied for a session, defines `v`. -/
def inputP (P : Program) (args : Array Value) (fr : Frame) (input : Input) : Option Frame :=
  match input.input, input.target with
  | .param index _ sessionCopy, .value v => do
    let info ← fr.body.values[v]?
    let arg ← args[index]?
    let tinfo ← P.types[info.ty]?
    if isCap tinfo.kind then none
    else if sessionCopy && isRef arg then none
    else if v < fr.env.size then some (fr.setVal v arg) else none
  | _, _ => none

/-- `enter` of the body `b` of `func` on `args`, with no effect argument. -/
def enterP (P : Program) (func : FuncId) (b : Body) (args : Array Value) : Option Frame :=
  if b.paramCount = args.size ∧ b.roots.all pureRoot = true ∧ noFlags b = true then
    b.inputs.foldlM (inputP P args) (entryFrame func b)
  else none

/-- `jump`, in a body that updates no drop flag. -/
def jumpP (fr : Frame) (target : Successor) : Option Frame := do
  let blk ← fr.body.blocks[target.block]?
  if blk.params.size != target.args.size then none else do
  let args ← target.args.mapM (valP fr ·.value)
  let fr ← (blk.params.zip args).foldlM (init := fr) fun fr (param, arg) =>
    if param < fr.env.size then some (fr.setVal param arg) else none
  return { fr with block := target.block, stmt := 0, work := [] }

/-- The value a `return` of `ret` returns from the frame. -/
def retP (fr : Frame) : Option Operand → Option Value
  | none => some unitValue
  | some o => valP fr o.value

/-- The machine's steps from the frame `fr`, its callers `stk` (innermost first, each with the value its call defines)
    above it, until the outermost returns: that value.  One unit of fuel per step. -/
def runS (P : Program) : Nat → Frame → List (Frame × ValueId) → Option Value
  | 0, _, _ => none
  | fuel + 1, fr, stk => do
    let blk ← fr.body.blocks[fr.block]?
    match blk.statements[fr.stmt]? with
    | some st =>
      match st.kind with
      | .define v (.call _ g args effects) =>
        if effects.isEmpty ∧ v < fr.env.size then do
          let argv ← args.mapM (valP fr ·.value)
          match (P.funcs[g]?).map (·.kind) with
          | some (FuncKind.body _ _ _ _ b) => runS P fuel (← enterP P g b argv) ((fr, v) :: stk)
          | some (FuncKind.intrinsic kind params result _) =>
            runS P fuel (fr.setVal v (← intrinsicP P kind params result argv)).succ stk
          | none => none
        else none
      | .define v e =>
        if v < fr.env.size then do runS P fuel (fr.setVal v (← exprP P fr.body (valP fr) e)).succ stk else none
      | _ => none
    | none =>
      match blk.terminator with
      | .return ret => do
        let x ← retP fr ret
        match stk with
        | [] => some x
        | (c, v) :: stk => runS P fuel (c.setVal v x).succ stk
      | .goto target => do runS P fuel (← jumpP fr target) stk
      | .branch cond a z =>
        match valP fr cond.value with
        | some (.bool c) => do runS P fuel (← jumpP fr (if c then a else z)) stk
        | _ => none
      | _ => none

/-- The value a call of the body of `g` on `args` returns, with no effect argument, `fuel` steps at most. -/
def callP (P : Program) (fuel : Nat) (g : FuncId) (args : Array Value) : Option Value :=
  match (P.funcs[g]?).map (·.kind) with
  | some (FuncKind.body _ _ _ _ b) => do runS P fuel (← enterP P g b args) []
  | _ => none

/-- The value a call of `g` on `args` defines, with no effect argument: an intrinsic's (`intrinsicP`) or a body's
    (`callP`). -/
def calleeP (P : Program) (fuel : Nat) (g : FuncId) (args : Array Value) : Option Value :=
  match (P.funcs[g]?).map (·.kind) with
  | some (FuncKind.intrinsic kind params result _) => intrinsicP P kind params result args
  | _ => callP P fuel g args

/-- The fuel of a fold: the steps of the calls it evaluates. -/
def foldFuel : Nat := 4096

/-- The value of the expression of a `define` in a frame of body `b` whose values `val` gives: a call's with no effect
    argument (`calleeP`), or `exprP`'s. -/
def foldP (P : Program) (b : Body) (val : ValueId → Option Value) : Expr → Option Value
  | .call _ g args effects => if effects.isEmpty then do calleeP P foldFuel g (← args.mapM (val ·.value)) else none
  | e => exprP P b val e

end Fe.Link2.Fold
