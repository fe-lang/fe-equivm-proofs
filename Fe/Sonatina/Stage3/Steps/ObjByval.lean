import Fe.Sonatina.Stage3.Steps.ExpandAbi
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# The by-value object ABI (`s3/s4b`, pass `obj_byval_abi`)

The check of Sonatina's `ObjectAggregateAbi` (`transform/aggregate/byval_object_abi.rs`) on a section,
one pass over all its functions.  A private function returns an aggregate through a hidden
`objref` parameter (a *hidden output*) and takes one by value through an `objref` that holds a
copy (a *by-value parameter*); every call is rewritten to match (`SigPlan`, read off the pairs of
functions: `sigMapOf`).

* **The callee.**  The hidden outputs come first among the parameters.  A by-value parameter `p` is
  one of three things: *loaded* (an `obj.load q` at the start of the entry block, in the reverse of the
  parameters' order, names `p`: mode L); *folded* (the entry block allocates a root `r`, later stores `p` in
  it, and nothing else uses `p`: both statements are deleted and `r` is named `q`: mode F); or unused.
  A hidden output `h` is either *stored* (an `obj.store h v` before each `return`: mode S) or *folded*
  (the function allocates a root `r` that each `return` loads as its last statement; the allocation is
  deleted and `r` is named `h`, and no store is made: mode R).
* **A call** of a planned function allocates a block for each hidden output and a copy of each
  by-value argument, passes them, and loads each used hidden output after the call.
* **Everything else** is the input's statement with its operands renamed.
* **The types** passed by object are structs, arrays and enums of H's value types (`Ty.vType`) that span some cells,
  enums and structs that hold one included.  A store at a type that holds an enum (`¬hType ∧ vType`) is `objStoreV`,
  as H's reader reads `obj.store` there (`storeInst`); its cells have poison for the inactive payload, and a load
  at such a type asks only the tag and the active variant's cells.
* **The renaming** `ren` is read off the output by `infer` (untrusted) and checked by the walk, which
  consumes exactly its entries.  The hints say where the folds are; the walk checks each.  An entry fold's alias
  holds from the statement after its store (its *activation*); a return fold's from the allocation.

Not accepted: a function that calls a planned one but keeps its signature unrewritten, one that takes
the address of a planned function, a planned entry, a fold after a call (the folded block is paired
with an input block, which is possible only before any call of the function) or in a loop, a function
that loads a folded root before another statement follows it.
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Steps

/-! ## Plans -/

/-- A parameter: passed as it is, or by value through an object. -/
inductive ArgMode where
  | direct (ty : Ty)
  | byval (ty : Ty)
  deriving DecidableEq, Repr

/-- A result: returned as it is, or through a hidden output object. -/
inductive RetMode where
  | direct (ty : Ty)
  | out (ty : Ty)
  deriving DecidableEq, Repr

def ArgMode.ty : ArgMode → Ty
  | .direct t | .byval t => t

def ArgMode.newTy : ArgMode → Ty
  | .direct t => t
  | .byval t => .objRef t

def ArgMode.isByval : ArgMode → Bool
  | .byval _ => true
  | .direct _ => false

def RetMode.ty : RetMode → Ty
  | .direct t | .out t => t

/-- The plan of a function whose signature the pass changes. -/
structure SigPlan where
  args : List ArgMode
  rets : List RetMode
  deriving DecidableEq, Repr

namespace SigPlan

def inParams (p : SigPlan) : List Ty := p.args.map ArgMode.ty

def inRets (p : SigPlan) : List Ty := p.rets.map RetMode.ty

/-- The types of the hidden outputs, in order. -/
def outTys (p : SigPlan) : List Ty :=
  p.rets.filterMap fun | .out t => some t | .direct _ => none

/-- The types of the results the output returns. -/
def outRetTys (p : SigPlan) : List Ty :=
  p.rets.filterMap fun | .direct t => some t | .out _ => none

def hiddenTys (p : SigPlan) : List Ty := p.outTys.map .objRef

end SigPlan

/-- A type the pass passes by object: a struct, an array or an enum of H's value types that spans some
    cells. -/
def abiTy (structs : List (String × List Ty)) (T : Ty) : Bool :=
  (match T with | .struct _ | .array _ _ | .enum _ => true | _ => false) && Ty.vType structs sizeFuel T &&
    (match H.sizeOf structs sizeFuel T with | some n => decide (0 < n) | none => false)

/-- The modes of the parameters from the input's types and the output's. -/
def argModes : List Ty → List Ty → Option (List ArgMode)
  | [], [] => some []
  | T :: ts, T' :: ts' =>
    if T' == T then (argModes ts ts').map (ArgMode.direct T :: ·)
    else if T' == .objRef T then (argModes ts ts').map (ArgMode.byval T :: ·)
    else none
  | _, _ => none

/-- The modes of the results from the input's types, the output's and the hidden outputs' (the first
    alignment). -/
def retModes : List Ty → List Ty → List Ty → Option (List RetMode)
  | [], [], [] => some []
  | R :: rs, ds, hs =>
    match (match ds with
      | d :: ds' => if d == R then (retModes rs ds' hs).map (RetMode.direct R :: ·) else none
      | [] => none) with
    | some r => some r
    | none =>
      match hs with
      | h :: hs' => if h == .objRef R then (retModes rs ds hs').map (RetMode.out R :: ·) else none
      | [] => none
  | [], _, _ => none

/-- The plan of a pair of functions whose signatures differ, `none` if they are equal. -/
def planOf (structs : List (String × List Ty)) (f f' : HFunc) : Except String (Option SigPlan) :=
  if f'.params.map (·.2) == f.params.map (·.2) && f'.rets == f.rets then .ok none
  else if f.rets.length < f'.rets.length then .error "the output returns more than the input"
  else
    let m := f.rets.length - f'.rets.length
    if f'.params.length != m + f.params.length then
      .error "the output's parameters are not the input's and one hidden output for each result it drops"
    else
      match argModes (f.params.map (·.2)) ((f'.params.drop m).map (·.2)),
          retModes f.rets f'.rets ((f'.params.take m).map (·.2)) with
      | some args, some rets =>
        let plan : SigPlan := ⟨args, rets⟩
        if plan.args.all (fun a => !a.isByval || abiTy structs a.ty) &&
            plan.rets.all (fun r => match r with | .out t => abiTy structs t | .direct _ => true) then
          .ok (some plan)
        else .error "a type passed by object is not an aggregate or enum of H's value types that spans a cell"
      | _, _ => .error "the signature is not the input's through hidden outputs and by-value parameters"

/-- The plans of the section's pairs, by function name. -/
def sigMapOf (structs : List (String × List Ty)) :
    List (HFunc × HFunc) → Except String (List (String × SigPlan))
  | [] => .ok []
  | (f, f') :: ps => do
    let rest ← sigMapOf structs ps
    match planOf structs f f' with
    | .error e => .error s!"{f.name}: {e}"
    | .ok none => .ok rest
    | .ok (some plan) => .ok ((f.name, plan) :: rest)

/-! ## Hints and the walk -/

/-- An entry copy-root fold: the by-value parameter `p`, stored in the root `r` (allocated at statement
    `ia` of the entry block, the store at `is`), is the output's parameter `q`. -/
structure Fold where
  p : Nat
  r : Nat
  q : Nat
  T : Ty
  ia : Nat
  is : Nat
  deriving Repr, DecidableEq

/-- A return-root fold: the root `r`, allocated at statement `ia` of block `b`, is the hidden output `h`. -/
structure RFold where
  r : Nat
  h : Nat
  T : Ty
  b : Nat
  ia : Nat
  deriving Repr, DecidableEq

/-- The ids of a call's window: the blocks of the hidden outputs, of the by-value copies, the new call's
    results and the loads of the used hidden outputs. -/
structure CallHint where
  os : List Nat
  cs : List Nat
  ds' : List Nat
  ls : List Nat
  deriving Repr, DecidableEq

/-- What `infer` reads off the output (untrusted). -/
structure Hints where
  /-- The by-value parameters loaded at the start of the entry block: the parameter, the output's, and
      the load's result, in the order of the loads. -/
  loads : List (Nat × Nat × Nat)
  folds : List Fold
  rfolds : List RFold
  /-- The windows of the calls of planned functions: block, statement, ids. -/
  calls : List (Nat × Nat × CallHint)
  /-- The call results and what replaces them. -/
  callRen : List (Nat × Nat)
  deriving Repr, DecidableEq

/-- The aliases the hints name: the input's value and the output's. -/
def Hints.ren (h : Hints) : List (Nat × Nat) :=
  h.loads.map (fun (p, _, v) => (p, v)) ++ h.folds.map (fun F => (F.r, F.q)) ++
    h.rfolds.map (fun R => (R.r, R.h)) ++ h.callRen

/-- From which statement of the entry block an alias holds: after its store for an entry fold's root, from the
    start for every other. -/
def Hints.act (h : Hints) (x : Nat) : Nat :=
  match h.folds.find? (·.r == x) with
  | some F => F.is + 1
  | none => 0

/-- The by-value parameters the entry folds delete the only use of. -/
def Hints.foldParams (h : Hints) : List Nat := h.folds.map (·.p)

/-- What the matching reads of the input function. -/
structure Cx where
  structs : List (String × List Ty)
  sigMap : List (String × SigPlan)
  hints : Hints
  /-- The aliases, as `renId` reads them. -/
  ren : List (Nat × Nat)
  /-- The values the operands of the input name. -/
  used : List Nat
  plan? : Option SigPlan
  entry : Nat
  /-- The hidden outputs' ids, the by-value parameters: input's, output's, type. -/
  hid : List Nat
  byvals : List (Nat × Nat × Ty)

namespace Cx

/-- The operand renamed by the aliases. -/
def rn (cx : Cx) (o : Operand) : Operand := renOp (S11a.renId cx.ren) o

end Cx

/-- The allocation of a block of type `T` named `o`. -/
def allocStmt (o : Nat) (T : Ty) : HStmt := ⟨[(o, .objRef T)], .objAlloc T⟩

/-- The store of `v` in the object `o` of type `T`: `obj.store`, which H reads as `objStoreV` at a type that
    holds an enum (`H/Parse.lean`). -/
def storeInst (structs : List (String × List Ty)) (T : Ty) (o v : Operand) : HInst :=
  if !Ty.hType structs sizeFuel T && Ty.vType structs sizeFuel T then .objStoreV T o v else .objStore T o v

/-- The store of `v` in the block `c` of type `T`. -/
def storeStmt (structs : List (String × List Ty)) (c : Nat) (T : Ty) (v : Operand) : HStmt :=
  ⟨[], storeInst structs T (.var c) v⟩

/-- The load, as `l`, of the block `o` at type `T`. -/
def loadStmt (l : Nat) (T : Ty) (o : Nat) : HStmt := ⟨[(l, T)], .objLoad T (.var o)⟩

/-- The by-value copies of a call and its new arguments, from the blocks `cs` of the copies. -/
def copyStmts (structs : List (String × List Ty)) (rn : Operand → Operand) :
    List (Operand × ArgMode) → List Nat → Option (List HStmt × List Operand)
  | [], [] => some ([], [])
  | (a, .direct _) :: l, cs =>
    (copyStmts structs rn l cs).map fun (ss, as) => (ss, rn a :: as)
  | (a, .byval T) :: l, c :: cs =>
    (copyStmts structs rn l cs).map fun (ss, as) =>
      (allocStmt c T :: storeStmt structs c T (rn a) :: ss, Operand.var c :: as)
  | _, _ => none

namespace Cx

/-- The loads after a call: for each used hidden output the load into the alias of the result, each
    direct result the alias of the new call's.  The loads, the aliases (the result's id and the output's)
    and the results of the hidden outputs that are not used. -/
def resultStmts (cx : Cx) : List ((Nat × Ty) × RetMode) → List Nat → List Nat → List Nat →
    Option (List HStmt × List (Nat × Nat) × List Nat)
  | [], [], [], [] => some ([], [], [])
  | ((d, _), .direct _) :: rest, d' :: ds', os, ls =>
    if cx.ren.lookup d == some d' then
      (resultStmts cx rest ds' os ls).map fun (ss, al, us) => (ss, (d, d') :: al, us)
    else none
  | ((d, _), .out T) :: rest, ds', o :: os, ls =>
    if cx.used.contains d then
      match ls with
      | l :: ls' =>
        if cx.ren.lookup d == some l then
          (resultStmts cx rest ds' os ls').map fun (ss, al, us) =>
            (loadStmt l T o :: ss, (d, l) :: al, us)
        else none
      | [] => none
    else if (cx.ren.lookup d).isNone then
      (resultStmts cx rest ds' os ls).map fun (ss, al, us) => (ss, al, d :: us)
    else none
  | _, _, _, _ => none

/-- The window of a call of a planned function `g`: the allocations of the hidden outputs, the copies
    of the by-value arguments, the new call and the loads of the used hidden outputs.  The rest of the
    output, the aliases consumed, the new ids and the results nobody uses. -/
def callWin (cx : Cx) (s : HStmt) (g : String) (args : List Operand) (gp : SigPlan) (h : CallHint)
    (out : List HStmt) : Except String (List HStmt × Nat × List Nat × List Nat) :=
  if s.dsts.map (·.2) != gp.inRets then .error "a call's results differ in type from the callee's"
  else if args.length != gp.args.length || h.os.length != gp.outTys.length ||
      h.ds'.length != gp.outRetTys.length || !decide (s.dsts.map (·.1)).Nodup then
    .error "a call's arguments differ in number from the callee's"
  else if !(args.all fun o => o.ids.all fun x => !cx.hints.foldParams.contains x) then
    .error "a call passes a parameter an entry fold deleted"
  else
    match copyStmts cx.structs cx.rn (args.zip gp.args) h.cs, cx.resultStmts (s.dsts.zip gp.rets) h.ds' h.os h.ls with
    | some (cps, newArgs), some (lds, al, us) =>
      let stmts := (h.os.zip gp.outTys).map (fun p => allocStmt p.1 p.2) ++ cps ++
        [⟨h.ds'.zip gp.outRetTys, .base (.call g (h.os.map Operand.var ++ newArgs))⟩] ++ lds
      if !((h.os ++ h.cs).all fun x => !(cx.ren.any fun p => p.2 == x)) then
        .error "a block of a call's window is the alias of a value"
      else if decide (out.take stmts.length = stmts) then
        .ok (out.drop stmts.length, al.length, h.os ++ h.cs ++ h.ds' ++ h.ls, us)
      else .error "the window of a call is not the plan's"
    | _, _ => .error "the window of a call is not the plan's"

/-- A statement the pass leaves: the output's is the input's with its operands renamed, it defines no alias,
    and it names no parameter an entry fold deleted the use of. -/
def keptWin (cx : Cx) (s : HStmt) (out : List HStmt) : Except String (List HStmt × Nat × List Nat × List Nat) :=
  match out with
  | s' :: rest =>
    if !(s.dsts.all fun d => (cx.ren.lookup d.1).isNone) then .error "a statement defines an alias"
    else if !(s.inst.ops.all fun o => o.ids.all fun x => !cx.hints.foldParams.contains x) then
      .error "a statement uses a parameter an entry fold deleted"
    else if decide (s' = s.mapOps cx.rn) then .ok (rest, 0, [], [])
    else .error "a statement differs"
  | [] => .error "the output lacks a statement"

/-- The window of one statement of the input at the head of the output, at statement `k` of block `b`:
    the rest of the output, the aliases consumed, the new ids and the results nobody uses. -/
def win (cx : Cx) (b k : Nat) (s : HStmt) (out : List HStmt) :
    Except String (List HStmt × Nat × List Nat × List Nat) :=
  match cx.hints.folds.find? (fun F => b == cx.entry && (k == F.ia || k == F.is)) with
  | some F =>
    if k == F.ia then
      if decide (s = allocStmt F.r F.T) then .ok (out, 0, [], [])
      else .error "an entry fold does not delete the allocation of its root"
    else if decide (s = storeStmt cx.structs F.r F.T (.var F.p)) then .ok (out, 1, [], [])
    else .error "an entry fold does not delete the store of its parameter"
  | none =>
    match cx.hints.rfolds.find? (fun R => b == R.b && k == R.ia) with
    | some R =>
      if decide (s = allocStmt R.r R.T) then .ok (out, 1, [], [])
      else .error "a return fold does not delete the allocation of its root"
    | none =>
      match s.inst with
      | .base (.call g args) =>
        match cx.sigMap.lookup g with
        | some gp =>
          match cx.hints.calls.find? (fun (b', k', _) => b' == b && k' == k) with
          | some (_, _, h) => cx.callWin s g args gp h out
          | none => .error "a call of a planned function has no window"
        | none => cx.keptWin s out
      | _ => cx.keptWin s out

/-- The statements of a block from statement `k` against the output's: the rest of the output, the
    aliases consumed, the new ids and the results nobody uses. -/
def body (cx : Cx) (b : Nat) : Nat → List HStmt → List HStmt →
    Except String (List HStmt × Nat × List Nat × List Nat)
  | _, [], out => .ok (out, 0, [], [])
  | k, s :: ss, out =>
    match cx.win b k s out with
    | .error e => .error e
    | .ok (rest, a, z, u) =>
      match body cx b (k + 1) ss rest with
      | .error e => .error e
      | .ok (rest', a', z', u') => .ok (rest', a + a', z ++ z', u ++ u')

/-- The returns of a function with a plan: the stores for the hidden outputs that are stored, the
    loads (as the last statements of the block) of those that are folded, and the operands returned. -/
def retSplit (cx : Cx) : List (RetMode × Operand) → List Nat →
    Except String (List HStmt × List HStmt × List Operand)
  | [], _ => .ok ([], [], [])
  | (.direct _, o) :: rest, hs =>
    match retSplit cx rest hs with
    | .ok (st, ld, ds) => .ok (st, ld, cx.rn o :: ds)
    | .error e => .error e
  | (.out T, o) :: rest, h :: hs =>
    match retSplit cx rest hs with
    | .error e => .error e
    | .ok (st, ld, ds) =>
      match cx.hints.rfolds.find? (·.h == h) with
      | none => .ok (storeStmt cx.structs h T (cx.rn o) :: st, ld, ds)
      | some R =>
        match o with
        | .var v =>
          if R.T == T then .ok (st, ⟨[(v, T)], .objLoad T (.var R.r)⟩ :: ld, ds)
          else .error "a folded root is of another type than its hidden output"
        | .imm .. => .error "a folded hidden output is returned an immediate"
  | (.out _, _) :: _, [] => .error "a result has no hidden output"

/-- A `return` of a function with a plan, at the end of block `b` with the rest `rest` of the output's
    statements. -/
def retWin (cx : Cx) (p : SigPlan) (b : HBlock) (ops : List Operand) (rest : List HStmt) (t' : HTerm) :
    Except String Unit :=
  if ops.length != p.rets.length then .error "a return has not as many operands as the function has results"
  else
    match cx.retSplit (p.rets.zip ops) cx.hid with
    | .error e => .error e
    | .ok (stores, loads, ds) =>
      if !decide (rest = stores) then .error "the returns' stores are not those of the plan"
      else if loads.length > b.body.length ||
          !decide (b.body.drop (b.body.length - loads.length) = loads) then
        .error "a folded hidden output is not loaded by the last statements of the block"
      else if !decide (t' = .base (.ret ds)) then .error "a return differs"
      else .ok ()

/-- The load of a by-value parameter `p`'s block `q` into `v`. -/
def loadOf (byvals : List (Nat × Nat × Ty)) : Nat × Nat × Nat → Except String HStmt
  | (p, q, v) =>
    match byvals.find? (·.1 == p) with
    | some (_, q', T) => if q' == q then .ok (loadStmt v T q) else .error "a load of another block"
    | none => .error "a load of a parameter that is not by value"

/-- The expected loads at the start of the entry block, and the aliases they name. -/
def entryPrefix (cx : Cx) : Except String (List HStmt) := cx.hints.loads.mapM (loadOf cx.byvals)

/-- A block against the output's: its phis, statements and terminator.  The aliases consumed, the new ids
    and the results nobody uses. -/
def block (cx : Cx) (first : Bool) (b b' : HBlock) : Except String (Nat × List Nat × List Nat) :=
  if b.id != b'.id then .error "block ids differ"
  else if b'.phis != b.phis.map (mapPhi cx.rn) then .error "phis differ"
  else if !(b.phis.all fun φ => (cx.ren.lookup φ.dst).isNone) then .error "a phi defines an alias"
  else if !(b.phis.all fun φ => φ.incoming.all fun q => q.1.ids.all fun x => !cx.hints.foldParams.contains x) ||
      !(b.term.ops.all fun o => o.ids.all fun x => !cx.hints.foldParams.contains x) then
    .error "a phi or a terminator uses a parameter an entry fold deleted"
  else
    let start : Except String (List HStmt × Nat × List Nat) :=
      if first then
        match cx.entryPrefix with
        | .error e => .error e
        | .ok pre =>
          if decide (b'.body.take pre.length = pre) then
            .ok (b'.body.drop pre.length, pre.length, pre.filterMap fun s => s.dsts.head?.map (·.1))
          else .error "the entry block does not start with the loads of the by-value parameters"
      else .ok (b'.body, 0, [])
    match start with
    | .error e => .error e
    | .ok (out₀, a₀, z₀) =>
      match cx.body b.id 0 b.body out₀ with
      | .error e => .error e
      | .ok (rest, a, z, u) =>
        let tm : Except String Unit :=
          match cx.plan?, b.term with
          | some p, .base (.ret ops) => cx.retWin p b ops rest b'.term
          | _, _ =>
            if rest.isEmpty && decide (b'.term = b.term.mapOps cx.rn) then .ok ()
            else .error "a terminator differs"
        match tm with
        | .error e => .error e
        | .ok () => .ok (a₀ + a, z₀ ++ z, u)

def blocks (cx : Cx) : Bool → List HBlock → List HBlock → Except String (Nat × List Nat × List Nat)
  | _, [], [] => .ok (0, [], [])
  | first, b :: bs, b' :: bs' =>
    match cx.block first b b' with
    | .error e => .error e
    | .ok (a, z, u) =>
      match blocks cx false bs bs' with
      | .error e => .error e
      | .ok (a', z', u') => .ok (a + a', z ++ z', u ++ u')
  | _, _, _ => .error "blocks differ"

end Cx

/-! ## What the function says about itself -/

/-- The value ids the operands of a function name (statements, terminators, phis). -/
def opIds (f : HFunc) : List Nat :=
  f.blocks.flatMap fun b =>
    b.phis.flatMap (fun φ => φ.incoming.flatMap fun q => q.1.ids) ++
      b.body.flatMap (fun s => s.inst.ops.flatMap Operand.ids) ++ b.term.ops.flatMap Operand.ids

/-- The value ids a function defines: parameters, phis and statements. -/
def defIds (f : HFunc) : List Nat :=
  f.params.map (·.1) ++ f.blocks.flatMap fun b => b.phis.map (·.dst) ++ b.body.flatMap fun s => s.dsts.map (·.1)

def useCount (f : HFunc) (x : Nat) : Nat := ((opIds f).filter (· == x)).length

/-- The blocks that end by going to block `b`. -/
def predsOf (f : HFunc) (b : Nat) : List Nat :=
  (f.blocks.filter fun c => c.term.succs.contains b).map (·.id)

/-- The statement is a call. -/
def isCallStmt : HStmt → Bool
  | ⟨_, .base (.call ..)⟩ => true
  | _ => false

/-- A return-root fold at statement `ia` of block `b` is at the entry block, or at a block that only the
    entry block goes to; no call is made before it (the whole entry block and the statements of `b` before
    the fold), so that the function has made none when the allocation is reached, and the block is on no
    cycle, so that the allocation is reached once. -/
def siteOk (f : HFunc) (b ia : Nat) : Bool :=
  match f.blocks.head?, f.block? b with
  | some e, some blk =>
    if b == e.id then !((blk.body.take ia).any isCallStmt)
    else decide (predsOf f b = [e.id]) && !(e.body.any isCallStmt) && !((blk.body.take ia).any isCallStmt)
  | _, _ => false

/-! ## Reading the hints off the output (untrusted) -/

/-- The object and the value of a store statement (`obj.store`, or `objStoreV` at a type that holds an enum). -/
def storeOf? : HStmt → Option (Operand × Operand)
  | ⟨[], .objStore _ o v⟩ | ⟨[], .objStoreV _ o v⟩ => some (o, v)
  | _ => none

/-- The loads at the head of the output's entry block that read a by-value parameter's block. -/
def inferLoads (byvals : List (Nat × Nat × Ty)) : List HStmt → List (Nat × Nat × Nat)
  | ⟨[(v, _)], .objLoad _ (.var q)⟩ :: rest =>
    match byvals.find? (·.2.1 == q) with
    | some (p, _, _) => (p, q, v) :: inferLoads byvals rest
    | none => []
  | _ => []

/-- The entry folds: a by-value parameter that is not loaded and is stored in an allocated root. -/
def inferFolds (f : HFunc) (byvals : List (Nat × Nat × Ty)) (loaded : List Nat) : List Fold :=
  match f.blocks.head? with
  | none => []
  | some e =>
    byvals.filterMap fun (p, q, T) =>
      if loaded.contains p then none
      else
        match e.body.zipIdx.find? (fun (s, _) => match storeOf? s with
            | some (.var _, .var p') => p' == p
            | _ => false) with
        | some (s, is) =>
          match storeOf? s with
          | some (.var r, _) =>
            match e.body.zipIdx.find? (fun (s, _) => match s with
                | ⟨[(r', _)], .objAlloc _⟩ => r' == r
                | _ => false) with
            | some (_, ia) => some ⟨p, r, q, T, ia, is⟩
            | none => none
          | _ => none
        | _ => none

/-- The position of the statement that allocates `r`, if one does. -/
def allocSite (f : HFunc) (r : Nat) : Option (Nat × Nat) :=
  f.blocks.findSome? fun blk =>
    (blk.body.zipIdx.find? (fun (s, _) => match s with
      | ⟨[(r', _)], .objAlloc _⟩ => r' == r
      | _ => false)).map fun (_, k) => (blk.id, k)

/-- The return folds: a hidden output that no return block of the output stores, and the root that the
    first return of the input loads for it. -/
def inferRFolds (f f' : HFunc) (p : SigPlan) (hid : List Nat) : List RFold :=
  let outs := (p.rets.zipIdx.filter fun (r, _) => match r with | .out _ => true | .direct _ => false)
  (outs.zip hid).filterMap fun ((r, idx), h) =>
    let stored := f'.blocks.any fun blk =>
      (match blk.term with | .base (.ret _) => true | _ => false) &&
        blk.body.any fun s => match storeOf? s with
          | some (.var h', _) => h' == h
          | _ => false
    if stored then none
    else
      f.blocks.findSome? fun blk =>
        match blk.term with
        | .base (.ret ops) =>
          match ops[idx]?, r with
          | some (.var v), .out T =>
            match blk.body.find? (fun s => match s with
                | ⟨[(v', _)], .objLoad _ (.var _)⟩ => v' == v
                | _ => false) with
            | some ⟨_, .objLoad _ (.var root)⟩ =>
              (allocSite f root).map fun (b, ia) => ⟨root, h, T, b, ia⟩
            | _ => none
          | _, _ => none
        | _ => none

/-- Whether the statement at `k` of block `b` is one an entry or return fold deletes. -/
def deletedAt (entry : Nat) (folds : List Fold) (rfolds : List RFold) (b k : Nat) : Bool :=
  folds.any (fun F => b == entry && (k == F.ia || k == F.is)) || rfolds.any (fun R => b == R.b && k == R.ia)

/-- The ids of a call's window at the head of `out`, read off it: the hint, the aliases of the results and
    the number of statements. -/
def inferCall (gp : SigPlan) (s : HStmt) (used : List Nat) (out : List HStmt) :
    Option (CallHint × List (Nat × Nat) × Nat) :=
  let nO := gp.outTys.length
  let nB := (gp.args.filter ArgMode.isByval).length
  let os := (out.take nO).filterMap fun t => t.dsts.head?.map (·.1)
  let cps := (out.drop nO).take (2 * nB)
  let cs := (cps.zipIdx.filter fun (_, i) => i % 2 == 0).filterMap fun (t, _) => t.dsts.head?.map (·.1)
  match out.drop (nO + 2 * nB) with
  | ⟨dsts', _⟩ :: after =>
    let ds' := dsts'.map (·.1)
    let usedOuts := (s.dsts.zip gp.rets).filter fun ((d, _), r) =>
      (match r with | .out _ => true | .direct _ => false) && used.contains d
    let loads := after.take usedOuts.length
    let ls := loads.filterMap fun t => t.dsts.head?.map (·.1)
    let directs := (s.dsts.zip gp.rets).filter fun ((_, _), r) => match r with | .direct _ => true | .out _ => false
    let ren := (directs.map fun ((d, _), _) => d).zip ds' ++ (usedOuts.map fun ((d, _), _) => d).zip ls
    some (⟨os, cs, ds', ls⟩, ren, nO + 2 * nB + 1 + usedOuts.length)
  | [] => none

def inferWalk (sigMap : List (String × SigPlan)) (del : Nat → Bool) (used : List Nat) (b : Nat) :
    Nat → List HStmt → List HStmt → List (Nat × Nat × CallHint) × List (Nat × Nat)
  | _, [], _ => ([], [])
  | k, s :: ss, out =>
    if del k then inferWalk sigMap del used b (k + 1) ss out
    else
      match s.inst with
      | .base (.call g _) =>
        match sigMap.lookup g with
        | some gp =>
          match inferCall gp s used out with
          | some (h, r, n) =>
            let (cs, rs) := inferWalk sigMap del used b (k + 1) ss (out.drop n)
            ((b, k, h) :: cs, r ++ rs)
          | none => ([], [])
        | none => inferWalk sigMap del used b (k + 1) ss (out.drop 1)
      | _ => inferWalk sigMap del used b (k + 1) ss (out.drop 1)

def inferBlocks (sigMap : List (String × SigPlan)) (entry : Nat) (folds : List Fold)
    (rfolds : List RFold) (used : List Nat) (nloads : Nat) :
    Bool → List HBlock → List HBlock → List (Nat × Nat × CallHint) × List (Nat × Nat)
  | first, b :: bs, b' :: bs' =>
    let (c1, r1) := inferWalk sigMap (fun k => deletedAt entry folds rfolds b.id k) used b.id 0 b.body
      (if first then b'.body.drop nloads else b'.body)
    let (c2, r2) := inferBlocks sigMap entry folds rfolds used nloads false bs bs'
    (c1 ++ c2, r1 ++ r2)
  | _, _, _ => ([], [])

/-- The hints `whyFn` is run with: untrusted, read off the output. -/
def infer (sigMap : List (String × SigPlan)) (byvals : List (Nat × Nat × Ty)) (hid : List Nat)
    (f f' : HFunc) : Hints :=
  match f'.blocks.head?, f.blocks.head? with
  | some e', some e =>
    let used := opIds f
    let loads := inferLoads byvals e'.body
    let folds := inferFolds f byvals (loads.map (·.1))
    let rfolds := match sigMap.lookup f.name with
      | some p => inferRFolds f f' p hid
      | none => []
    let (calls, callRen) := inferBlocks sigMap e.id folds rfolds used loads.length true f.blocks f'.blocks
    ⟨loads, folds, rfolds, calls, callRen⟩
  | _, _ => ⟨[], [], [], [], []⟩

/-! ## Functions and sections -/

/-- The output's parameters against the plan: the hidden outputs (ids and types), then each parameter as it
    is or by object.  The hidden outputs' ids and the by-value parameters. -/
def paramsOk (plan : SigPlan) (ps ps' : List (Nat × Ty)) :
    Except String (List Nat × List (Nat × Nat × Ty)) :=
  let m := plan.outTys.length
  if (ps'.take m).map (·.2) != plan.hiddenTys then .error "the hidden outputs are not the first parameters"
  else if ps.map (·.2) != plan.inParams || (ps'.drop m).length != ps.length then
    .error "the parameters are not the plan's"
  else
    let rec go : List ArgMode → List (Nat × Ty) → List (Nat × Ty) → Except String (List (Nat × Nat × Ty))
      | [], [], [] => .ok []
      | .direct _ :: ms, p :: ps, p' :: ps' =>
        if p == p' then go ms ps ps' else .error "a parameter passed as it is differs"
      | .byval T :: ms, p :: ps, p' :: ps' =>
        if p'.2 == .objRef T then
          match go ms ps ps' with
          | .ok r => .ok ((p.1, p'.1, T) :: r)
          | .error e => .error e
        else .error "a by-value parameter is not an object reference to its type"
      | _, _, _ => .error "the parameters are not the plan's"
    match go plan.args ps (ps'.drop m) with
    | .ok byvals => .ok ((ps'.take m).map (·.1), byvals)
    | .error e => .error e

/-- The hints are consistent with the by-value parameters: each is loaded, folded or unused, and the hints
    name no other. -/
def byvalsOk (f : HFunc) (hints : Hints) (byvals : List (Nat × Nat × Ty)) : Bool :=
  byvals.all (fun (p, q, T) =>
    match hints.loads.find? (·.1 == p), hints.folds.find? (·.p == p) with
    | some (_, q', _), none => q' == q
    | none, some F => F.q == q && F.T == T && useCount f p == 1
    | none, none => useCount f p == 0
    | some _, some _ => false) &&
    hints.loads.all (fun (p, _, _) => byvals.any (·.1 == p)) &&
    hints.folds.all (fun F => byvals.any fun (p, q, T) => p == F.p && q == F.q && T == F.T)

/-- A fold of the entry block: its allocation, its store of the parameter, no call before the store, and no
    use of the root before it. -/
def foldOk (structs : List (String × List Ty)) (f : HFunc) (F : Fold) : Bool :=
  match f.blocks.head? with
  | none => false
  | some e =>
    F.ia < F.is &&
      decide (e.body[F.ia]? = some ⟨[(F.r, .objRef F.T)], .objAlloc F.T⟩) &&
      decide (e.body[F.is]? = some (storeStmt structs F.r F.T (.var F.p))) &&
      !((e.body.take F.is).any isCallStmt) &&
      !((e.body.take F.is).any fun s => (s.inst.ops.flatMap Operand.ids).contains F.r)

/-- A return fold: the allocation, at a site (`siteOk`). -/
def rfoldOk (f : HFunc) (outs : List Ty) (hid : List Nat) (R : RFold) : Bool :=
  (hid.zip outs).any (fun (h, T) => h == R.h && T == R.T) &&
    (match f.block? R.b with
      | some blk => decide (blk.body[R.ia]? = some ⟨[(R.r, .objRef R.T)], .objAlloc R.T⟩)
      | none => false) &&
    siteOk f R.b R.ia

/-- The checks of a pair once its blocks have been walked, with what each says when it fails: the aliases,
    the new and the removed ids, the folds. -/
def chkList (f f' : HFunc) (cx : Cx) (a : Nat) (zs us : List Nat) : List (Bool × String) :=
  let hints := cx.hints
  let extra := cx.hid ++ cx.byvals.map (·.2.1) ++ zs
  let gone := cx.ren.map (·.1) ++ cx.byvals.map (·.1) ++ us
  let outs := match cx.plan? with | some p => p.outTys | none => []
  [(byvalsOk f hints cx.byvals, "a by-value parameter is neither loaded, folded nor unused"),
   (decide (f'.params.map (·.1)).Nodup, "two parameters have one id"),
   (hints.folds.all (foldOk cx.structs f), "an entry fold is not of the shape the pass folds"),
   (hints.rfolds.all (rfoldOk f outs cx.hid), "a return fold is not of the shape the pass folds"),
   (cx.ren.length == a && decide (cx.ren.map (·.1)).Nodup && decide (cx.ren.map (·.2)).Nodup,
    "the aliases are not those of the deleted and replaced statements"),
   (decide extra.Nodup && extra.all fun z => f.decls.lookup z == none, "a new id is not fresh"),
   (cx.ren.all fun p => extra.contains p.2, "an alias of an id that is not new"),
   (decide (hints.folds.map (·.is) ++ hints.folds.map (·.ia)).Nodup, "two folds delete one statement"),
   (hints.callRen.all fun (d, _) => !(f.params.any (·.1 == d)), "a call's result that is an alias is a parameter"),
   ((opIds f).all fun x => !gone.contains x || (cx.ren.lookup x).isSome || hints.foldParams.contains x,
    "the input names a value the pass removed and did not replace"),
   ((opIds f').all fun x => !gone.contains x, "the output names a value the pass removed"),
   ((defIds f').all fun x => !gone.contains x, "the output defines a value the pass removed"),
   (hPre f, "the input is not in strict SSA form")]

/-- What is checked of a pair once its blocks have been walked: the first check of `chkList` that fails. -/
def whyChecks (f f' : HFunc) (cx : Cx) (a : Nat) (zs us : List Nat) : Except String Unit :=
  match (chkList f f' cx a zs us).find? (·.1 == false) with
  | some c => .error c.2
  | none => .ok ()

/-- A pair once its header (the hidden outputs' ids, the by-value parameters) is read: the hints, the walk of
    the blocks and the checks after it. -/
def whyBody (structs : List (String × List Ty)) (sigMap : List (String × SigPlan)) (f f' : HFunc)
    (hid : List Nat) (byvals : List (Nat × Nat × Ty)) : Except String Unit :=
  match f.blocks.head? with
  | none => .error "a function without blocks"
  | some e =>
    let hints := infer sigMap byvals hid f f'
    let cx : Cx := ⟨structs, sigMap, hints, hints.ren, opIds f, sigMap.lookup f.name, e.id, hid, byvals⟩
    match cx.blocks true f.blocks f'.blocks with
    | .error err => .error err
    | .ok (a, zs, us) => whyChecks f f' cx a zs us

/-- Why the pair `(f, f')` is not the pass's rewrite of `f`: `structs` is the section's table and `sigMap`
    the plans of its functions. -/
def whyFn (structs : List (String × List Ty)) (sigMap : List (String × SigPlan)) (f f' : HFunc) :
    Except String Unit :=
  if f'.name != f.name then .error "function name"
  else
    let hdr : Except String (List Nat × List (Nat × Nat × Ty)) :=
      match sigMap.lookup f.name with
      | none => if f'.params == f.params && f'.rets == f.rets then .ok ([], []) else .error "the signature changes without a plan"
      | some plan =>
        if f'.rets != plan.outRetTys then .error "the results are not the plan's"
        else paramsOk plan f.params f'.params
    match hdr with
    | .error e => .error e
    | .ok (hid, byvals) => whyBody structs sigMap f f' hid byvals

/-- Whether `f` mentions a function of `G` other than as the callee of a call (its address). -/
def refsFunc := ExpandAbi.refsFunc

/-- The signatures of a section's functions agree with its plans; why `S'` is not the pass's rewrite of
    `S` before looking at the functions: the same entry, symbols, fixed limit, globals, function names and
    struct table. -/
def whyHead (S S' : HSection) : Option String :=
  if S'.entry != S.entry then some "the entry differs"
  else if S'.symbols != S.symbols then some "the symbols differ"
  else if S'.module.structs != S.module.structs then some "the struct types differ"
  else if S'.module.fixedLimit != S.module.fixedLimit then some "the fixed memory limit differs"
  else if S'.module.globals != S.module.globals then some "the globals differ"
  else if S'.module.funcs.map (·.name) != S.module.funcs.map (·.name) then some "the functions differ"
  else if !nodupN (S.module.funcs.map (·.name)) then some "two functions have one name"
  else none

/-- Why the pair is not the pass's rewrite: an unchanged function has no plan, calls and names no function
    with one; a changed one is checked. -/
def whyPair (structs : List (String × List Ty)) (sigMap : List (String × SigPlan)) (f f' : HFunc) :
    Option String :=
  if decide (f' = f) then
    if (sigMap.lookup f.name).isSome then some "an unchanged function whose signature changes"
    else if ExpandAbi.callsFunc (fun g => (sigMap.lookup g).isSome) f then
      some "an unchanged function calls a planned one"
    else if ExpandAbi.refsFunc (fun g => (sigMap.lookup g).isSome) f then
      some "an unchanged function takes the address of a planned one"
    else none
  else if ExpandAbi.refsFunc (fun g => (sigMap.lookup g).isSome) f then
    some "a function takes the address of a planned one"
  else match whyFn structs sigMap f f' with
    | .error e => some e
    | .ok () => none

/-- Why `S'` is not the pass's rewrite of `S`: the head, the plans, and every pair accepted. -/
def whySec (S S' : HSection) : Option String :=
  match whyHead S S' with
  | some e => some e
  | none =>
    let ps := S.module.funcs.zip S'.module.funcs
    match sigMapOf S.module.structs ps with
    | .error e => some e
    | .ok sigMap =>
      if (sigMap.lookup S.entry).isSome then some "the entry's signature changes"
      else ps.findSome? fun (f, f') =>
        (whyPair S.module.structs sigMap f f').map fun w => s!"{f.name}: {w}"

def checkSec (S S' : HSection) : Bool := (whySec S S').isNone

/-- The step on both sections of an object: the object before and after. -/
def check (h h' : H.Object) : Bool := checkSec h.init h'.init && checkSec h.runtime h'.runtime

/-- The step on a section of the object after the pass, with the functions it lists as they stood. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool := (whySec (S'.updateF pre) S').isNone

/-- The step on both sections of the object after the pass. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.ObjByval
