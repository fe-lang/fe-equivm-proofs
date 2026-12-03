import Fe.Sonatina.Stage3.Steps.ExpandAbi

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
* **The renaming** `ren` is read off the output by `infer` (untrusted) and checked by the walk, which
  consumes exactly its entries.  The hints say where the folds are; the walk checks each.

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

/-- A type the pass passes by object: a struct or an array of H's types that spans some cells. -/
def abiTy (structs : List (String × List Ty)) (T : Ty) : Bool :=
  (match T with | .struct _ | .array _ _ => true | _ => false) && Ty.hType structs sizeFuel T &&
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
        else .error "a type passed by object is not an aggregate of H's types that spans a cell"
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

/-- What `infer` reads off the output (untrusted). -/
structure Hints where
  /-- The by-value parameters loaded at the start of the entry block: the parameter, the output's, and
      the load's result, in the order of the loads. -/
  loads : List (Nat × Nat × Nat)
  folds : List Fold
  rfolds : List RFold
  /-- The call results and what replaces them. -/
  calls : List (Nat × Nat)
  deriving Repr, DecidableEq

/-- The aliases the hints name: the input's value, the output's, and from which statement of the entry
    block the alias holds (`0`, but for a fold: after its store). -/
def Hints.ren (h : Hints) : List (Nat × Nat × Nat) :=
  h.loads.map (fun (p, _, v) => (p, v, 0)) ++ h.folds.map (fun F => (F.r, F.q, F.is + 1)) ++
    h.rfolds.map (fun R => (R.r, R.h, 0)) ++ h.calls.map (fun (d, d') => (d, d', 0))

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

/-- `obj.alloc` of each type in turn at the head of `out`: the rest and the results. -/
def takeAllocs : List Ty → List HStmt → Except String (List HStmt × List Nat)
  | [], out => .ok (out, [])
  | T :: Ts, ⟨[(o, .objRef T')], .objAlloc T''⟩ :: out =>
    if T' == T && T'' == T then
      match takeAllocs Ts out with
      | .ok (rest, os) => .ok (rest, o :: os)
      | .error e => .error e
    else .error "a hidden output's block is allocated at another type"
  | _, _ => .error "a call lacks the allocation of a hidden output"

/-- The by-value copies and the arguments of a call: the rest of the output, the new arguments and
    the blocks of the copies. -/
def copies (cx : Cx) : List (Operand × ArgMode) → List HStmt →
    Except String (List HStmt × List Operand × List Nat)
  | [], out => .ok (out, [], [])
  | (a, .direct _) :: rest, out =>
    match copies cx rest out with
    | .ok (out', as, cs) => .ok (out', cx.rn a :: as, cs)
    | .error e => .error e
  | (a, .byval T) :: rest, ⟨[(c, .objRef T₁)], .objAlloc T₂⟩ :: ⟨[], .objStore T₃ (.var c') v⟩ :: out =>
    if T₁ == T && T₂ == T && T₃ == T && c' == c && v == cx.rn a then
      match copies cx rest out with
      | .ok (out', as, cs) => .ok (out', .var c :: as, c :: cs)
      | .error e => .error e
    else .error "a by-value argument is not copied into a block of its type"
  | (_, .byval _) :: _, _ => .error "a call lacks the copy of a by-value argument"

/-- The results of a call: each direct result is the new call's (`ds'` are its results), each used hidden
    output is loaded after it, an unused one is not.  The rest of the output, the aliases consumed and
    the new ids. -/
def results (cx : Cx) : List ((Nat × Ty) × RetMode) → List (Nat × Ty) → List Nat → List HStmt →
    Except String (List HStmt × Nat × List Nat)
  | [], _, _, out => .ok (out, 0, [])
  | ((d, _), .direct _) :: rest, d' :: ds', os, out =>
    if cx.ren.lookup d == some d'.1 then
      match results cx rest ds' os out with
      | .ok (out', a, zs) => .ok (out', a + 1, d'.1 :: zs)
      | .error e => .error e
    else .error "a direct result is not replaced by the new call's"
  | ((d, _), .out T) :: rest, ds', o :: os, out =>
    if cx.used.contains d then
      match out with
      | ⟨[(v, Tl)], .objLoad Tl' (.var o')⟩ :: out' =>
        if Tl == T && Tl' == T && o' == o && cx.ren.lookup d == some v then
          match results cx rest ds' os out' with
          | .ok (out'', a, zs) => .ok (out'', a + 1, v :: zs)
          | .error e => .error e
        else .error "a hidden output is not loaded into the result's alias"
      | _ => .error "a call lacks the load of a used hidden output"
    else if (cx.ren.lookup d).isNone then results cx rest ds' os out
    else .error "an unused result has an alias"
  | _, _, _, _ => .error "a call's results do not match the plan"

/-- The window of a call of a planned function `g`: the allocations of the hidden outputs, the copies
    of the by-value arguments, the new call and the loads of the used hidden outputs. -/
def callWin (cx : Cx) (s : HStmt) (g : String) (args : List Operand) (gp : SigPlan) (out : List HStmt) :
    Except String (List HStmt × Nat × List Nat) :=
  if s.dsts.map (·.2) != gp.inRets then .error "a call's results differ in type from the callee's"
  else if args.length != gp.args.length then .error "a call's arguments differ in number from the callee's"
  else
    match takeAllocs gp.outTys out with
    | .error e => .error e
    | .ok (out₁, os) =>
      match cx.copies (args.zip gp.args) out₁ with
      | .error e => .error e
      | .ok (out₂, newArgs, cs) =>
        match out₂ with
        | ⟨dsts', .base (.call g' args')⟩ :: out₃ =>
          if g' == g && args' == os.map Operand.var ++ newArgs && dsts'.map (·.2) == gp.outRetTys then
            match cx.results (s.dsts.zip gp.rets) dsts' os out₃ with
            | .error e => .error e
            | .ok (out₄, a, zs) => .ok (out₄, a, os ++ cs ++ zs)
          else .error "the new call differs from the callee's plan"
        | _ => .error "a call lacks the new call"

/-- The window of one statement of the input at the head of the output, at statement `k` of block `b`:
    the rest of the output, the aliases consumed and the new ids. -/
def win (cx : Cx) (b k : Nat) (s : HStmt) (out : List HStmt) :
    Except String (List HStmt × Nat × List Nat) :=
  match cx.hints.folds.find? (fun F => b == cx.entry && (k == F.ia || k == F.is)) with
  | some F =>
    if k == F.ia then
      if decide (s = ⟨[(F.r, .objRef F.T)], .objAlloc F.T⟩) then .ok (out, 0, [])
      else .error "an entry fold does not delete the allocation of its root"
    else if decide (s = ⟨[], .objStore F.T (.var F.r) (.var F.p)⟩) then .ok (out, 1, [])
    else .error "an entry fold does not delete the store of its parameter"
  | none =>
    match cx.hints.rfolds.find? (fun R => b == R.b && k == R.ia) with
    | some R =>
      if decide (s = ⟨[(R.r, .objRef R.T)], .objAlloc R.T⟩) then .ok (out, 1, [])
      else .error "a return fold does not delete the allocation of its root"
    | none =>
      match s.inst, cx.sigMap.lookup (match s.inst with | .base (.call g _) => g | _ => "") with
      | .base (.call g args), some gp => cx.callWin s g args gp out
      | _, _ =>
        match out with
        | s' :: rest =>
          if decide (s' = s.mapOps cx.rn) then .ok (rest, 0, []) else .error "a statement differs"
        | [] => .error "the output lacks a statement"

/-- The statements of a block from statement `k` against the output's: the rest of the output, the
    aliases consumed and the new ids. -/
def body (cx : Cx) (b : Nat) : Nat → List HStmt → List HStmt →
    Except String (List HStmt × Nat × List Nat)
  | _, [], out => .ok (out, 0, [])
  | k, s :: ss, out =>
    match cx.win b k s out with
    | .error e => .error e
    | .ok (rest, a, z) =>
      match body cx b (k + 1) ss rest with
      | .error e => .error e
      | .ok (rest', a', z') => .ok (rest', a + a', z ++ z')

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
      | none => .ok (⟨[], .objStore T (.var h) (cx.rn o)⟩ :: st, ld, ds)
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

/-- The expected loads at the start of the entry block, and the aliases they name. -/
def entryPrefix (cx : Cx) : Except String (List HStmt) :=
  cx.hints.loads.mapM fun (p, q, v) =>
    match cx.byvals.find? (·.1 == p) with
    | some (_, q', T) => if q' == q then .ok ⟨[(v, T)], .objLoad T (.var q)⟩ else .error "a load of another block"
    | none => .error "a load of a parameter that is not by value"

/-- A block against the output's: its phis, statements and terminator. -/
def block (cx : Cx) (first : Bool) (b b' : HBlock) : Except String (Nat × List Nat) :=
  if b.id != b'.id then .error "block ids differ"
  else if b'.phis != b.phis.map (mapPhi cx.rn) then .error "phis differ"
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
      | .ok (rest, a, z) =>
        let tm : Except String Unit :=
          match cx.plan?, b.term with
          | some p, .base (.ret ops) => cx.retWin p b ops rest b'.term
          | _, _ =>
            if rest.isEmpty && decide (b'.term = b.term.mapOps cx.rn) then .ok ()
            else .error "a terminator differs"
        match tm with
        | .error e => .error e
        | .ok () => .ok (a₀ + a, z₀ ++ z)

def blocks (cx : Cx) : Bool → List HBlock → List HBlock → Except String (Nat × List Nat)
  | _, [], [] => .ok (0, [])
  | first, b :: bs, b' :: bs' =>
    match cx.block first b b' with
    | .error e => .error e
    | .ok (a, z) =>
      match blocks cx false bs bs' with
      | .error e => .error e
      | .ok (a', z') => .ok (a + a', z ++ z')
  | _, _, _ => .error "blocks differ"

end Cx

/-! ## What the function says about itself -/

/-- The value ids the operands of a function name (statements, terminators, phis). -/
def opIds (f : HFunc) : List Nat :=
  f.blocks.flatMap fun b =>
    b.phis.flatMap (fun φ => φ.incoming.flatMap fun q => q.1.ids) ++
      b.body.flatMap (fun s => s.inst.ops.flatMap Operand.ids) ++ b.term.ops.flatMap Operand.ids

def useCount (f : HFunc) (x : Nat) : Nat := ((opIds f).filter (· == x)).length

def succsOf (f : HFunc) (b : Nat) : List Nat :=
  match f.block? b with
  | some blk => blk.term.succs
  | none => []

/-- The blocks reached from `frontier` in at most `fuel` more steps, with those already `seen`. -/
def reachFrom (f : HFunc) : Nat → List Nat → List Nat → List Nat
  | 0, seen, _ => seen
  | fuel + 1, seen, frontier =>
    let next := (frontier.flatMap (succsOf f)).eraseDups.filter (fun x => !seen.contains x)
    if next.isEmpty then seen else reachFrom f fuel (seen ++ next) next

/-- The blocks a block can reach by one step or more. -/
def reach (f : HFunc) (b : Nat) : List Nat :=
  let s := (succsOf f b).eraseDups
  reachFrom f (f.blocks.length + 1) s s

/-- The statement is a call. -/
def isCallStmt : HStmt → Bool
  | ⟨_, .base (.call ..)⟩ => true
  | _ => false

/-- A return-root fold at statement `ia` of block `b` is at a block no path goes through twice, with no
    call on any path before it: the folded block is paired with a fresh block of the input once. -/
def foldSiteOk (f : HFunc) (b ia : Nat) : Bool :=
  !(reach f b).contains b &&
    (match f.block? b with
      | some blk => !((blk.body.take ia).any isCallStmt)
      | none => false) &&
    f.blocks.all fun c => c.id == b || !(reach f c.id).contains b || !(c.body.any isCallStmt)

/-! ## Reading the hints off the output (untrusted) -/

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
        match e.body.zipIdx.find? (fun (s, _) => match s with
            | ⟨[], .objStore _ (.var _) (.var p')⟩ => p' == p
            | _ => false) with
        | some (⟨_, .objStore _ (.var r) _⟩, is) =>
          match e.body.zipIdx.find? (fun (s, _) => match s with
              | ⟨[(r', _)], .objAlloc _⟩ => r' == r
              | _ => false) with
          | some (_, ia) => some ⟨p, r, q, T, ia, is⟩
          | none => none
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
        blk.body.any fun s => match s with
          | ⟨[], .objStore _ (.var h') _⟩ => h' == h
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

/-- The aliases of a call's results read off the output's window. -/
def inferResults : List ((Nat × Ty) × RetMode) → List (Nat × Ty) → List Nat → List HStmt →
    List (Nat × Nat) × List HStmt
  | [], _, _, out => ([], out)
  | ((d, _), .direct _) :: rest, d' :: ds', used, out =>
    let (r, out') := inferResults rest ds' used out
    ((d, d'.1) :: r, out')
  | ((d, _), .out _) :: rest, ds', used, out =>
    if used.contains d then
      match out with
      | ⟨[(v, _)], _⟩ :: out' =>
        let (r, out'') := inferResults rest ds' used out'
        ((d, v) :: r, out'')
      | _ => ([], [])
    else inferResults rest ds' used out
  | _, _, _, out => ([], out)

def inferWalk (sigMap : List (String × SigPlan)) (del : Nat → Bool) (used : List Nat) (b : Nat) :
    Nat → List HStmt → List HStmt → List (Nat × Nat)
  | _, [], _ => []
  | k, s :: ss, out =>
    if del k then inferWalk sigMap del used b (k + 1) ss out
    else
      match s.inst with
      | .base (.call g _) =>
        match sigMap.lookup g with
        | some gp =>
          match out.drop (gp.outTys.length + 2 * (gp.args.filter ArgMode.isByval).length) with
          | ⟨dsts', _⟩ :: out₃ =>
            let (r, out₄) := inferResults (s.dsts.zip gp.rets) dsts' used out₃
            r ++ inferWalk sigMap del used b (k + 1) ss out₄
          | _ => []
        | none => inferWalk sigMap del used b (k + 1) ss (out.drop 1)
      | _ => inferWalk sigMap del used b (k + 1) ss (out.drop 1)

def inferBlocks (sigMap : List (String × SigPlan)) (entry : Nat) (folds : List Fold)
    (rfolds : List RFold) (used : List Nat) (nloads : Nat) :
    Bool → List HBlock → List HBlock → List (Nat × Nat)
  | first, b :: bs, b' :: bs' =>
    inferWalk sigMap (fun k => deletedAt entry folds rfolds b.id k) used b.id 0 b.body
        (if first then b'.body.drop nloads else b'.body) ++
      inferBlocks sigMap entry folds rfolds used nloads false bs bs'
  | _, _, _ => []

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
    let calls := inferBlocks sigMap e.id folds rfolds used loads.length true f.blocks f'.blocks
    ⟨loads, folds, rfolds, calls⟩
  | _, _ => ⟨[], [], [], []⟩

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
    hints.folds.all (fun F => byvals.any (·.1 == F.p))

/-- A fold of the entry block: its allocation, its store of the parameter, no call before the store, and no
    use of the root between them. -/
def foldOk (f : HFunc) (F : Fold) : Bool :=
  match f.blocks.head? with
  | none => false
  | some e =>
    F.ia < F.is &&
      decide (e.body[F.ia]? = some ⟨[(F.r, .objRef F.T)], .objAlloc F.T⟩) &&
      decide (e.body[F.is]? = some ⟨[], .objStore F.T (.var F.r) (.var F.p)⟩) &&
      !((e.body.take F.is).any isCallStmt) &&
      !(((e.body.take F.is).drop (F.ia + 1)).any fun s => (s.inst.ops.flatMap Operand.ids).contains F.r)

/-- A return fold: the allocation, a block no path goes through twice, no call before it. -/
def rfoldOk (f : HFunc) (outs : List Ty) (hid : List Nat) (R : RFold) : Bool :=
  (hid.zip outs).any (fun (h, T) => h == R.h && T == R.T) &&
    (match f.block? R.b with
      | some blk => decide (blk.body[R.ia]? = some ⟨[(R.r, .objRef R.T)], .objAlloc R.T⟩)
      | none => false) &&
    foldSiteOk f R.b R.ia

/-- Why the pair `(f, f')` is not the pass's rewrite of `f`: `structs` is the section's table and `sigMap`
    the plans of its functions. -/
def whyFn (structs : List (String × List Ty)) (sigMap : List (String × SigPlan)) (f f' : HFunc) :
    Except String Unit :=
  if f'.name != f.name then .error "function name"
  else
    let plan? := sigMap.lookup f.name
    let hdr : Except String (List Nat × List (Nat × Nat × Ty)) :=
      match plan? with
      | none => if f'.params == f.params && f'.rets == f.rets then .ok ([], []) else .error "the signature changes without a plan"
      | some plan =>
        if f'.rets != plan.outRetTys then .error "the results are not the plan's"
        else paramsOk plan f.params f'.params
    match hdr with
    | .error e => .error e
    | .ok (hid, byvals) =>
      let hints := infer sigMap byvals hid f f'
      let ren := hints.ren
      match f.blocks.head? with
      | none => .error "a function without blocks"
      | some e =>
        let cx : Cx := ⟨structs, sigMap, hints, ren.map (fun (x, y, _) => (x, y)), opIds f, plan?, e.id, hid, byvals⟩
        match cx.blocks true f.blocks f'.blocks with
        | .error err => .error err
        | .ok (a, zs) =>
          let extra := hid ++ byvals.map (·.2.1) ++ zs
          let outs := match plan? with | some p => p.outTys | none => []
          if !byvalsOk f hints byvals then .error "a by-value parameter is neither loaded, folded nor unused"
          else if !(hints.folds.all (foldOk f)) then .error "an entry fold is not of the shape the pass folds"
          else if !(hints.rfolds.all (rfoldOk f outs hid)) then .error "a return fold is not of the shape the pass folds"
          else if cx.ren.length != a || !(cx.ren.map (·.1)).Nodup then
            .error "the aliases are not those of the deleted and replaced statements"
          else if !decide extra.Nodup || !(extra.all fun z => f.decls.lookup z == none) then
            .error "a new id is not fresh"
          else if !(cx.ren.all fun p => extra.contains p.2) then .error "an alias of an id that is not new"
          else if !(hints.folds.map (·.is) ++ hints.folds.map (·.ia)).Nodup then .error "two folds delete one statement"
          else if !hPre f then .error "the input is not in strict SSA form"
          else .ok ()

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
  else if !(S.module.funcs.map (·.name)).Nodup then some "two functions have one name"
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
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool := (whySec (S'.update pre) S').isNone

/-- The step on both sections of the object after the pass. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.ObjByval
