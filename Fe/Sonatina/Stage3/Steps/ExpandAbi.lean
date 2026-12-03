import Fe.Sonatina.Stage3.Steps.MemLeg
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# The aggregate ABI expansion (`s3/s5`, pass `expand_abi`)

The check of Sonatina's `AggregateExpandAbi` (`transform/aggregate/abi.rs`) on a section, one pass
over all its functions: every private function with an aggregate parameter or result takes and
returns the aggregate's *runtime leaves* instead (`expandTy`: the scalar leaves in left-to-right
order, none for an empty sub-aggregate), and every call of such a function passes and receives
leaves.  Memory is untouched.

* **The plan** of a function whose signature the pass changes (`SigPlan`): the input's parameter and
  result types, the output's, which must be the leaves of the input's.  The plans are read off the
  pairs of functions (`sigMapOf`); the section's other functions have none.
* **The output** of a changed function (`checkFunc`), against the input's with the renaming `ren`:
  - the entry block starts with, for each aggregate parameter in order, the post-order `agg.make`s
    that rebuild it from its leaf parameters (`zero.T` for an empty sub-aggregate), and the old
    parameter is the outermost `agg.make` (`matchRebuild`); a scalar parameter is kept;
  - a call of a function with a plan is, for each aggregate argument, `extract_value`s of its leaves
    (`matchLeaf`: a leaf is either extracted, or, if the aggregate is an `agg.make` that dominates the
    use, its operand is used, or it is a `zero.T`, whose leaves are zeros), the call with the leaves, and
    the `agg.make`s that rebuild each aggregate result; a scalar result gets the new call's result
    (`matchCall`);
  - a `return` of a function with a plan returns the leaves of its aggregate operands, extracted at
    the end of the block in the same way (`matchRet`);
  - every other statement, phi and terminator is the input's with the renaming applied.
* **The renaming** `ren` maps an aggregate parameter to its outermost `agg.make` and a call result
  to the new call's result or the outermost `agg.make` of its rebuild; it is found by `infer`
  (untrusted, aligning the windows) and checked by the walk, which consumes exactly its entries.
* **Typing**: an operand a call passes or a `return` returns is declared at exactly the callee's
  parameter type or the function's result type (`opFits`), so that, with `DefinedH`, its value fits
  it: the input's own types are not checked by H at a `return`.

Not accepted: a parameter or result of a type with no runtime leaf (an empty struct, `unit`) at the top
level, a pointer leaf of a `zero.T`, a use of the address of a function with a plan (`get_function_ptr`,
`sym_addr`), an unchanged function that calls one, a section whose struct table, symbols, entry or
function names change.
-/

namespace Fe.Sonatina.Stage3.Place.ExpandAbi

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Steps
open Fe.Sonatina.Stage3.Place.MemLeg (Leaf aggLeaves)

/-- The plan of a function whose signature the pass changes: the input's parameter and result types,
    and the output's. -/
structure SigPlan where
  inParams : List Ty
  inRets : List Ty
  outParams : List Ty
  outRets : List Ty
  deriving Repr, BEq

/-- The leaves a parameter or result of type `ty` expands to: a value type is its own leaf; an
    aggregate of H's types has those of its fields, in order (an empty sub-aggregate has none), and
    at least one. -/
def expandTy (structs : List (String × List Ty)) (ty : Ty) : Option (List Leaf) :=
  if Ty.value ty then some [⟨[], ty⟩]
  else if Ty.hType structs sizeFuel ty then
    match aggLeaves structs sizeFuel ty with
    | some ls => if ls.isEmpty then none else some ls
    | none => none
  else none

/-- The plan of a pair of functions whose signatures differ: the output's is the input's expanded.
    `none` if the signatures are equal. -/
def planOf (structs : List (String × List Ty)) (f f' : HFunc) : Except String (Option SigPlan) :=
  if f.params.map (·.2) == f'.params.map (·.2) && f.rets == f'.rets then .ok none
  else match (f.params.map (·.2)).mapM (expandTy structs), f.rets.mapM (expandTy structs) with
    | some pss, some rss =>
      if f'.params.map (·.2) == (pss.flatten).map (·.ty) && f'.rets == (rss.flatten).map (·.ty) then
        .ok (some ⟨f.params.map (·.2), f.rets, f'.params.map (·.2), f'.rets⟩)
      else .error "the signature is not the expansion of the input's"
    | _, _ => .error "a parameter or result type that has no leaves or is not one of H's"

/-! ## What the output's windows are -/

/-- What the matching reads of the output function: the struct types, its definitions and
    dominator tree (`useOk`), and its `agg.make`s. -/
structure Out where
  structs : List (String × List Ty)
  D : NatMap Steps.Def
  T : DomTree
  makes : NatMap (Ty × List AggArg)
  /-- The ids the renaming leaves the input's values at: the ids of what the output defines for them.
      A value the windows define besides is none of these (`aux`). -/
  imgs : NatMap Unit

/-- The variables of the fields are in scope at statement `k` of block `b`. -/
def argsInScope (D : NatMap Steps.Def) (T : DomTree) (b k : Nat) (args : List AggArg) : Bool :=
  args.all fun a => match a with
    | .op o => useOk D T b k o
    | .zero _ => true

/-- The `agg.make`s of a function whose operands are all in scope where it is defined: the result, the
    type and the fields. -/
def makesOf (D : NatMap Steps.Def) (T : DomTree) (f : HFunc) : NatMap (Ty × List AggArg) :=
  .ofList (f.blocks.flatMap fun b => b.body.zipIdx.filterMap fun (s, k) => match s.dsts, s.inst with
    | [(d, _)], .aggMake ty args =>
      if argsInScope D T b.id k args then some (d, (ty, args)) else none
    | _, _ => none)

/-- One field `F` of an aggregate to rebuild from the statement `k` and the leaves `ids`: its
    argument for the `agg.make` (a leaf's variable, the rebuilt child, `zero.F` for an `F` with no
    leaf), the next statement and the leaves left.  `rec` rebuilds a child. -/
def rebuildField (structs : List (String × List Ty)) (imgs : NatMap Unit)
    (rec : Nat × List Nat → Ty → Option (Nat × List Nat × Nat)) (F : Ty) :
    Nat × List Nat × List AggArg → Option (Nat × List Nat × List AggArg)
  | (k, ids, args) =>
    match aggLeaves structs sizeFuel F with
    | some [] => if Ty.hType structs sizeFuel F then some (k, ids, args ++ [.zero F]) else none
    | some _ =>
      if Ty.value F then
        match ids with
        | x :: ids' => some (k, ids', args ++ [.op (.var x)])
        | [] => none
      else
        match rec (k, ids) F with
        | some (k₂, ids₂, r) =>
          if (imgs.find? r).isNone then some (k₂, ids₂, args ++ [.op (.var r)]) else none
        | none => none
    | none => none

/-- The fields `tys` of an aggregate to rebuild, one after the other. -/
def rebuildFields (structs : List (String × List Ty)) (imgs : NatMap Unit)
    (rec : Nat × List Nat → Ty → Option (Nat × List Nat × Nat)) :
    List Ty → Nat × List Nat × List AggArg → Option (Nat × List Nat × List AggArg)
  | [], st => some st
  | F :: Fs, st => (rebuildField structs imgs rec F st).bind (rebuildFields structs imgs rec Fs)

/-- The statement is the `agg.make T args` of one result, of type `T`: the result. -/
def makeRoot (T : Ty) (args : List AggArg) : HStmt → Option Nat
  | ⟨[(r, ty)], .aggMake ty' args'⟩ => if ty == T && ty' == T && args' == args then some r else none
  | _ => none

theorem makeRoot_spec {T : Ty} {args : List AggArg} {s : HStmt} {r : Nat}
    (h : makeRoot T args s = some r) : s = ⟨[(r, T)], .aggMake T args⟩ := by
  obtain ⟨dsts, inst⟩ := s
  rcases dsts with _ | ⟨⟨r', ty⟩, _ | ⟨q, qs⟩⟩ <;> cases inst <;> simp only [makeRoot] at h <;>
    first | (split at h <;> simp_all) | simp_all

/-- The post-order `agg.make`s from the statement `k` of `body'` that rebuild an aggregate of type `T`
    from the leaves `ids` (the first `n` of them for its `n` leaves): the next statement, the leaves
    left, and the outermost `agg.make`'s result.  The results of the inner ones are not images of the
    renaming. -/
def matchRebuild (structs : List (String × List Ty)) (imgs : NatMap Unit) (body' : List HStmt) :
    Nat → Ty → Nat × List Nat → Option (Nat × List Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, T, (k, ids) => do
    let fs ← T.fieldTys structs
    let (k₁, ids₁, args) ←
      rebuildFields structs imgs (fun st F => matchRebuild structs imgs body' fuel F st) fs (k, ids, [])
    match body'[k₁]? with
    | some s => (makeRoot T args s).map fun r => (k₁ + 1, ids₁, r)
    | none => none

/-- A `zero.F` field of an `agg.make` is the zero of the type the field has. -/
def zeroFits (childTy : Ty) : AggArg → Bool
  | .zero F => F == childTy
  | .op _ => true

/-- The leaf at `path` of the aggregate `cur`, of type `curTy`, used at the statement `k` of block `blk`
    of the output: the operand, and the next statement.  Either an `extract_value` of `cur` at the
    next index is the statement `k` (whose result is the aggregate at that index, or the leaf), or
    `cur` is an `agg.make` that dominates the use and the field is that of the `agg.make`, or `cur`
    is a `zero.T`, whose leaves are zero. -/
def matchLeaf (X : Out) (blk : Nat) (body' : List HStmt) :
    Nat → AggArg → Ty → List Nat → Option (Nat × Operand)
  | k, .op o, _, [] => some (k, o)
  | k, .zero (.int bits), _, [] => some (k, .imm bits 0)
  | _, .zero _, _, [] => none
  | k, cur, curTy, i :: rest => do
    let fs ← curTy.fieldTys X.structs
    let childTy ← fs[i]?
    match cur with
    | .zero _ => matchLeaf X blk body' k (.zero childTy) childTy rest
    | .op o =>
      (match body'[k]? with
        | some ⟨[(e, eTy)], .extractConst o' i'⟩ =>
          if o' == o && i' == i && eTy == childTy && (X.imgs.find? e).isNone then
            matchLeaf X blk body' (k + 1) (.op (.var e)) childTy rest
          else none
        | _ => none) <|>
      (match o with
        | .var v => do
          let (mTy, mArgs) ← X.makes.find? v
          if mTy == curTy && useOk X.D X.T blk k (.var v) then
            let next ← mArgs[i]?
            if zeroFits childTy next then
              matchLeaf X blk body' k next childTy rest
            else none
          else none
        | .imm .. => none)

/-- One leaf from the statement `k`: its operand, after those so far. -/
def leafStep (X : Out) (blk : Nat) (body' : List HStmt) (src : Operand) (ty : Ty)
    (st : Nat × List Operand) (l : Leaf) : Option (Nat × List Operand) := do
  let (k', o) ← matchLeaf X blk body' st.1 (.op src) ty l.path
  some (k', st.2 ++ [o])

/-- The leaves `ls` of the aggregate `src` of type `ty`, from the statement `k`. -/
def leafOps (X : Out) (blk : Nat) (body' : List HStmt) (src : Operand) (ty : Ty) (ls : List Leaf)
    (k : Nat) : Option (Nat × List Operand) :=
  ls.foldlM (leafStep X blk body' src ty) (k, [])

/-- The operand is declared at the type `T` (a variable), or fits it (an immediate). -/
def opFits (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (T : Ty) : Operand → Bool
  | .var x => decide (decls.lookup x = some T)
  | .imm b v => (H.Val.int b v).fitsIn structs T

/-- The operands `os` of the types `tys`, in the output: a scalar renamed, an aggregate (a variable
    declared at its type) as its leaves, from the statement `k`. -/
def expandOps (X : Out) (decls : List (Nat × Ty)) (ren : List (Nat × Nat)) (blk : Nat)
    (body' : List HStmt) :
    List Operand → List Ty → Nat × List Operand → Except String (Nat × List Operand)
  | [], [], r => .ok r
  | o :: os, T :: Ts, (k, acc) =>
    if !opFits X.structs decls T o then .error "an operand is not declared at the expected type"
    else if Ty.value T then expandOps X decls ren blk body' os Ts (k, acc ++ [renOp (S11a.renId ren) o])
    else match o, expandTy X.structs T with
      | .var x, some ls =>
        match leafOps X blk body' (.var (S11a.renId ren x)) T ls k with
        | some (k', ops) => expandOps X decls ren blk body' os Ts (k', acc ++ ops)
        | none => .error "the leaves of an aggregate operand differ"
      | _, _ => .error "an aggregate operand that is not a variable of H's types"
  | _, _, _ => .error "the number of operands differs"

/-- The results of a rewritten call from the statement `k`: a scalar is the new call's result, an
    aggregate is rebuilt from the leaves that follow; the renaming of each is an entry of `ren`.
    The next statement and the number of entries consumed. -/
def resultWin (X : Out) (ren : List (Nat × Nat)) (body' : List HStmt) :
    Nat → List (Nat × Ty) → List (Nat × Ty) → Except String (Nat × Nat)
  | k, [], [] => .ok (k, 0)
  | _, [], _ :: _ => .error "the new call has results the call lacks"
  | k, (d, T) :: ds, dsts' =>
    if Ty.value T then
      match dsts' with
      | (d', T') :: rest =>
        if T' == T && ren.lookup d == some d' then do
          let (k', n) ← resultWin X ren body' k ds rest
          pure (k', n + 1)
        else .error "a scalar result is not the new call's"
      | [] => .error "the new call lacks a result"
    else match expandTy X.structs T with
      | some ls =>
        let leaves := dsts'.take ls.length
        if leaves.length == ls.length && leaves.map (·.2) == ls.map (·.ty) &&
            leaves.all (fun p => (X.imgs.find? p.1).isNone) then
          match matchRebuild X.structs X.imgs body' sizeFuel T (k, leaves.map (·.1)) with
          | some (k', [], root) =>
            if ren.lookup d == some root then do
              let (k'', n) ← resultWin X ren body' k' ds (dsts'.drop ls.length)
              pure (k'', n + 1)
            else .error "an aggregate result is not the rebuilt aggregate"
          | _ => .error "an aggregate result is not rebuilt from the leaves"
        else .error "the new call's results are not the aggregate's leaves"
      | none => .error "a result type that has no leaves"

/-- A call of a function with a plan, from the statement `k` of the output: the leaves of its arguments,
    the call with them, the rebuilt results.  The next statement and the number of renaming entries
    consumed. -/
def matchCall (X : Out) (decls : List (Nat × Ty)) (ren : List (Nat × Nat)) (blk : Nat)
    (body' : List HStmt) (k : Nat) (s : HStmt) (g : String) (args : List Operand) (plan : SigPlan) :
    Except String (Nat × Nat) := do
  unless s.dsts.map (·.2) == plan.inRets do throw "the call's results are not the callee's"
  let (k₁, newArgs) ← expandOps X decls ren blk body' args plan.inParams (k, [])
  match body'[k₁]? with
  | some ⟨dsts', .base (.call g' newArgs')⟩ =>
    unless g' == g && newArgs' == newArgs do throw "the new call differs"
    unless dsts'.map (·.2) == plan.outRets do throw "the new call's results are not the callee's leaves"
    resultWin X ren body' (k₁ + 1) s.dsts dsts'
  | _ => throw "the call is not where its leaves end"

/-- The statements of a block from the statement `k` of the output: each is kept, renamed, or is a
    call of a function with a plan.  The next statement and the number of entries consumed. -/
def checkBody (X : Out) (decls : List (Nat × Ty)) (ren : List (Nat × Nat))
    (sigMap : List (String × SigPlan)) (blk : Nat) (body' : List HStmt) :
    Nat → List HStmt → Nat → Except String (Nat × Nat)
  | k, [], n => .ok (k, n)
  | k, s :: rest, n =>
    match s.inst with
    | .base (.call g args) =>
      match sigMap.lookup g with
      | some plan => do
        let (k', m) ← matchCall X decls ren blk body' k s g args plan
        checkBody X decls ren sigMap blk body' k' rest (n + m)
      | none =>
        match body'[k]? with
        | some s' =>
          if decide (s' = s.mapOps (renOp (S11a.renId ren))) && s.dsts.all (fun d => (ren.lookup d.1).isNone) then
            checkBody X decls ren sigMap blk body' (k + 1) rest n
          else .error "a statement differs"
        | none => .error "the output lacks a statement"
    | _ =>
      match body'[k]? with
      | some s' =>
        if decide (s' = s.mapOps (renOp (S11a.renId ren))) && s.dsts.all (fun d => (ren.lookup d.1).isNone) then
          checkBody X decls ren sigMap blk body' (k + 1) rest n
        else .error "a statement differs"
      | none => .error "the output lacks a statement"

/-- The parameters: a scalar is kept, an aggregate is its leaf parameters and, from the statement `k` of
    the entry block, the `agg.make`s that rebuild it.  The next statement and the number of entries
    consumed. -/
def checkParams (X : Out) (ren : List (Nat × Nat)) (body' : List HStmt) :
    Nat → List (Nat × Ty) → List (Nat × Ty) → Except String (Nat × Nat)
  | k, [], [] => .ok (k, 0)
  | _, [], _ :: _ => .error "the output has parameters the input lacks"
  | k, (p, T) :: ps, ps' =>
    if Ty.value T then
      match ps' with
      | (p', T') :: rest =>
        if p' == p && T' == T && (ren.lookup p).isNone then checkParams X ren body' k ps rest
        else .error "a scalar parameter is not kept"
      | [] => .error "the output lacks a parameter"
    else match expandTy X.structs T with
      | some ls =>
        let leaves := ps'.take ls.length
        if leaves.length == ls.length && leaves.map (·.2) == ls.map (·.ty) &&
            leaves.all (fun q => (X.imgs.find? q.1).isNone) then
          match matchRebuild X.structs X.imgs body' sizeFuel T (k, leaves.map (·.1)) with
          | some (k', [], root) =>
            if ren.lookup p == some root then do
              let (k'', n) ← checkParams X ren body' k' ps (ps'.drop ls.length)
              pure (k'', n + 1)
            else .error "an aggregate parameter is not the rebuilt aggregate"
          | _ => .error "an aggregate parameter is not rebuilt from its leaves"
        else .error "an aggregate parameter's leaves are not the output's parameters"
      | none => .error "a parameter type that has no leaves"

/-- A block against the output's, from the statement `k₀` of the output: the phis renamed, the
    statements, the terminator (a `return` of a function with a plan returns its operands' leaves).
    The number of entries consumed. -/
def checkBlock (X : Out) (decls : List (Nat × Ty)) (ren : List (Nat × Nat))
    (sigMap : List (String × SigPlan)) (plan? : Option SigPlan) (b b' : HBlock) (k₀ : Nat) :
    Except String Nat := do
  unless b.id == b'.id do throw "block ids differ"
  unless b'.phis == b.phis.map (mapPhi (renOp (S11a.renId ren))) &&
      b.phis.all (fun φ => (ren.lookup φ.dst).isNone) do
    throw "phis differ"
  let (k, n) ← checkBody X decls ren sigMap b.id b'.body k₀ b.body 0
  match plan?, b.term with
  | some plan, .base (.ret args) =>
    let (k', ops) ← expandOps X decls ren b.id b'.body args plan.inRets (k, [])
    unless k' == b'.body.length && decide (b'.term = .base (.ret ops)) do throw "a return differs"
    pure n
  | _, _ =>
    unless k == b'.body.length && decide (b'.term = b.term.mapOps (renOp (S11a.renId ren))) do
      throw "a terminator differs"
    pure n

def checkBlocks (X : Out) (decls : List (Nat × Ty)) (ren : List (Nat × Nat))
    (sigMap : List (String × SigPlan)) (plan? : Option SigPlan) (k₀ : Nat) :
    Bool → List HBlock → List HBlock → Except String Nat
  | _, [], [] => .ok 0
  | first, b :: bs, b' :: bs' => do
    let n ← checkBlock X decls ren sigMap plan? b b' (if first then k₀ else 0)
    let m ← checkBlocks X decls ren sigMap plan? k₀ false bs bs'
    pure (n + m)
  | _, _, _ => .error "blocks differ"

/-- What the matching reads of the output `f'` of `f` under the renaming `ren`. -/
def outOf (structs : List (String × List Ty)) (ren : List (Nat × Nat)) (f f' : HFunc) : Out :=
  let D' := Steps.defsOf f'.skel
  let T' := Steps.domTree f'.skel
  ⟨structs, D', T', makesOf D' T' f',
    NatMap.ofList (((Steps.defList f.skel).map (·.1)).map fun k => (S11a.renId ren k, ()))⟩

/-- Why the pair `(f, f')` is not the pass's rewrite of `f` under `sigMap` with the renaming `ren`. -/
def checkFuncE (structs : List (String × List Ty)) (sigMap : List (String × SigPlan))
    (f f' : HFunc) (ren : List (Nat × Nat)) : Except String Unit := do
  unless hPre f do throw "the input is not in strict SSA form"
  unless hPre f' do throw "the output is not in strict SSA form"
  unless f'.name == f.name do throw "function name"
  let some e' := f'.blocks.head? | throw "the output has no blocks"
  let X := outOf structs ren f f'
  unless Steps.distinct (((Steps.defList f.skel).map (·.1)).map (S11a.renId ren)) do
    throw "the renaming is not one-to-one"
  let decls := f.decls
  let plan? := sigMap.lookup f.name
  let (k₀, n₀) ← match plan? with
    | some plan =>
      unless f.params.map (·.2) == plan.inParams && f.rets == plan.inRets &&
          f'.params.map (·.2) == plan.outParams && f'.rets == plan.outRets do
        throw "the signature is not the plan's"
      checkParams X ren e'.body 0 f.params f'.params
    | none =>
      unless f'.params == f.params && f'.rets == f.rets do throw "the signature differs"
      unless f.params.all (fun p => (ren.lookup p.1).isNone) do throw "a parameter is renamed"
      pure (0, 0)
  let n ← checkBlocks X decls ren sigMap plan? k₀ true f.blocks f'.blocks
  unless n₀ + n == ren.length && (ren.map (·.1)).Nodup do throw "the renaming has other entries"

/-! ## The renaming -/

/-- The first statement from `k` that is not an `extract_value`. -/
def skipExtracts (body' : List HStmt) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k =>
    match body'[k]? with
    | some ⟨_, .extractConst ..⟩ => skipExtracts body' fuel (k + 1)
    | _ => k

/-- The renaming of the results of a call, read off the windows from the statement `k`. -/
def inferResults (structs : List (String × List Ty)) (body' : List HStmt) :
    Nat → List (Nat × Ty) → List (Nat × Ty) → List (Nat × Nat) → Nat × List (Nat × Nat)
  | k, [], _, acc => (k, acc)
  | k, (d, T) :: ds, dsts', acc =>
    if Ty.value T then
      match dsts' with
      | (d', _) :: rest => inferResults structs body' k ds rest (acc ++ [(d, d')])
      | [] => (k, acc)
    else match expandTy structs T with
      | some ls =>
        match matchRebuild structs .empty body' sizeFuel T (k, (dsts'.take ls.length).map (·.1)) with
        | some (k', _, root) => inferResults structs body' k' ds (dsts'.drop ls.length) (acc ++ [(d, root)])
        | none => (k, acc)
      | none => (k, acc)

/-- The renaming of a block's statements. -/
def inferBody (structs : List (String × List Ty)) (sigMap : List (String × SigPlan))
    (body' : List HStmt) : Nat → List HStmt → List (Nat × Nat) → List (Nat × Nat)
  | _, [], acc => acc
  | k, s :: rest, acc =>
    match s.inst with
    | .base (.call g _) =>
      match sigMap.lookup g with
      | some _ =>
        let k₁ := skipExtracts body' body'.length k
        match body'[k₁]? with
        | some ⟨dsts', .base (.call g' _)⟩ =>
          if g' == g then
            let (k₂, acc') := inferResults structs body' (k₁ + 1) s.dsts dsts' acc
            inferBody structs sigMap body' k₂ rest acc'
          else acc
        | _ => acc
      | none => inferBody structs sigMap body' (k + 1) rest acc
    | _ => inferBody structs sigMap body' (k + 1) rest acc

/-- The renaming of the parameters. -/
def inferParams (structs : List (String × List Ty)) (body' : List HStmt) :
    Nat → List (Nat × Ty) → List (Nat × Ty) → List (Nat × Nat) → Nat × List (Nat × Nat)
  | k, [], _, acc => (k, acc)
  | k, (p, T) :: ps, ps', acc =>
    if Ty.value T then inferParams structs body' k ps (ps'.drop 1) acc
    else match expandTy structs T with
      | some ls =>
        match matchRebuild structs .empty body' sizeFuel T (k, (ps'.take ls.length).map (·.1)) with
        | some (k', _, root) => inferParams structs body' k' ps (ps'.drop ls.length) (acc ++ [(p, root)])
        | none => (k, acc)
      | none => (k, acc)

def inferBlocks (structs : List (String × List Ty)) (sigMap : List (String × SigPlan)) (k₀ : Nat) :
    Bool → List HBlock → List HBlock → List (Nat × Nat)
  | first, b :: bs, b' :: bs' =>
    inferBody structs sigMap b'.body (if first then k₀ else 0) b.body [] ++
      inferBlocks structs sigMap k₀ false bs bs'
  | _, _, _ => []

/-- The renaming `checkFuncE` is run with: untrusted, read off the output's windows. -/
def infer (structs : List (String × List Ty)) (sigMap : List (String × SigPlan)) (f f' : HFunc) :
    List (Nat × Nat) :=
  match f'.blocks.head? with
  | none => []
  | some e' =>
    let (k₀, r₀) := match sigMap.lookup f.name with
      | some _ => inferParams structs e'.body 0 f.params f'.params []
      | none => (0, [])
    r₀ ++ inferBlocks structs sigMap k₀ true f.blocks f'.blocks

/-! ## Functions and sections -/

/-- The function names a function uses other than as the callee of a call. -/
def refsFunc (G : String → Bool) (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any fun s => match s.inst with
    | .base (.funcPtr g) => G g
    | .base (.symAddr y) | .base (.symSize y) => G y || G (y.drop 1).toString
    | _ => false

/-- The function calls a callee `g` with `G g`. -/
def callsFunc (G : String → Bool) (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any fun s => match s.inst with
    | .base (.call g _) => G g
    | _ => false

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

/-- Why the pair is not the pass's rewrite: an unchanged function has no plan, uses no function with
    one, and a changed one is checked. -/
def whyPair (structs : List (String × List Ty)) (sigMap : List (String × SigPlan)) (f f' : HFunc) :
    Option String :=
  if decide (f' = f) then
    if (sigMap.lookup f.name).isSome then some "an unchanged function whose signature is expanded"
    else if callsFunc (fun g => (sigMap.lookup g).isSome) f then
      some "an unchanged function calls an expanded one"
    else if refsFunc (fun g => (sigMap.lookup g).isSome) f then
      some "an unchanged function takes the address of an expanded one"
    else none
  else if refsFunc (fun g => (sigMap.lookup g).isSome) f then
    some "a function takes the address of an expanded one"
  else match checkFuncE structs sigMap f f' (infer structs sigMap f f') with
    | .error e => some e
    | .ok () => none

/-- The pass's step on a section: the same entry, symbols, struct types, globals and functions, and
    every pair is accepted.  The first function that is not, with the reason. -/
def whySec (S S' : HSection) : Option String :=
  if S'.entry != S.entry then some "the entry differs"
  else if S'.symbols != S.symbols then some "the symbols differ"
  else if S'.module.structs != S.module.structs then some "the struct types differ"
  else if S'.module.fixedLimit != S.module.fixedLimit then some "the fixed memory limit differs"
  else if S'.module.globals != S.module.globals then some "the globals differ"
  else if S'.module.funcs.map (·.name) != S.module.funcs.map (·.name) then some "the functions differ"
  else if !nodupN (S.module.funcs.map (·.name)) then some "two functions have one name"
  else
    let ps := S.module.funcs.zip S'.module.funcs
    match sigMapOf S.module.structs ps with
    | .error e => some e
    | .ok sigMap =>
      if (sigMap.lookup S.entry).isSome then some "the entry's signature is expanded"
      else ps.findSome? fun (f, f') =>
        (whyPair S.module.structs sigMap f f').map fun w => s!"{f.name}: {w}"

def checkSec (S S' : HSection) : Bool := (whySec S S').isNone

/-- The step on both sections of an object. -/
def check (h h' : H.Object) : Bool := checkSec h.init h'.init && checkSec h.runtime h'.runtime

/-- The step on both sections of `h'`, with the functions `init` and `runtime` as they stood before
    the pass put back (`HSection.update`: the pass changes no declarations, adds and drops no
    function). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool := (whySec (S'.updateF pre) S').isNone

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

end Fe.Sonatina.Stage3.Place.ExpandAbi
