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
  | ⟨[(r, ty)], .aggMake ty' args'⟩ => if ty = T ∧ ty' = T ∧ args' = args then some r else none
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

/-! ## Fast cursor & `NatMap`-backed `checkFuncE` (`checkFuncEM_eq`) -/

private theorem head?_drop {α : Type} : ∀ (l : List α) (k : Nat), (l.drop k).head? = l[k]?
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => head?_drop xs k

private theorem tail_drop {α : Type} : ∀ (l : List α) (k : Nat), (l.drop k).tail = l.drop (k + 1)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => tail_drop xs k

private theorem drop_eq_nil_iff_ge {α : Type} : ∀ (l : List α) (k : Nat), (l.drop k).isEmpty = decide (l.length ≤ k)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => by
    simp only [List.drop_succ_cons, List.length_cons, Nat.succ_le_succ_iff]
    exact drop_eq_nil_iff_ge xs k

/-- Fast `matchRebuild` using a statement tail cursor `rem'` (`rem' = body'.drop k`). -/
def matchRebuildC (structs : List (String × List Ty)) (imgs : NatMap Unit) :
    Nat → Ty → Nat × List HStmt × List Nat → Option (Nat × List HStmt × List Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, T, (k, rem', ids) => do
    let fs ← T.fieldTys structs
    let (k₁, rem₁, ids₁, args) ←
      rebuildFieldsC structs imgs (fun st F => matchRebuildC structs imgs fuel F st) fs (k, rem', ids, [])
    match rem₁ with
    | s :: rem₂ => (makeRoot T args s).map fun r => (k₁ + 1, rem₂, ids₁, r)
    | [] => none
where
  rebuildFieldC (structs : List (String × List Ty)) (imgs : NatMap Unit)
      (rec : Nat × List HStmt × List Nat → Ty → Option (Nat × List HStmt × List Nat × Nat)) (F : Ty) :
      Nat × List HStmt × List Nat × List AggArg → Option (Nat × List HStmt × List Nat × List AggArg)
    | (k, rem', ids, args) =>
      match aggLeaves structs sizeFuel F with
      | some [] => if Ty.hType structs sizeFuel F then some (k, rem', ids, args ++ [.zero F]) else none
      | some _ =>
        if Ty.value F then
          match ids with
          | x :: ids' => some (k, rem', ids', args ++ [.op (.var x)])
          | [] => none
        else
          match rec (k, rem', ids) F with
          | some (k₂, rem₂, ids₂, r) =>
            if (imgs.find? r).isNone then some (k₂, rem₂, ids₂, args ++ [.op (.var r)]) else none
          | none => none
      | none => none
  rebuildFieldsC (structs : List (String × List Ty)) (imgs : NatMap Unit)
      (rec : Nat × List HStmt × List Nat → Ty → Option (Nat × List HStmt × List Nat × Nat)) :
      List Ty → Nat × List HStmt × List Nat × List AggArg → Option (Nat × List HStmt × List Nat × List AggArg)
    | [], st => some st
    | F :: Fs, st => (rebuildFieldC structs imgs rec F st).bind (rebuildFieldsC structs imgs rec Fs)

private theorem matchRebuildC_eq (structs : List (String × List Ty)) (imgs : NatMap Unit)
    (body' : List HStmt) :
    ∀ (fuel : Nat) (T : Ty) (k : Nat) (ids : List Nat),
      matchRebuildC structs imgs fuel T (k, body'.drop k, ids) =
        (matchRebuild structs imgs body' fuel T (k, ids)).map fun (k', ids', r) => (k', body'.drop k', ids', r)
  | 0, _, _, _ => rfl
  | fuel + 1, T, k, ids => by
    unfold matchRebuildC matchRebuild
    simp only [Bind.bind, Option.bind]
    cases T.fieldTys structs with
    | none => rfl
    | some fs =>
      have hfields : ∀ (Fs : List Ty) (k : Nat) (ids : List Nat) (args : List AggArg),
          matchRebuildC.rebuildFieldsC structs imgs (fun st F => matchRebuildC structs imgs fuel F st)
            Fs (k, body'.drop k, ids, args) =
          (rebuildFields structs imgs (fun st F => matchRebuild structs imgs body' fuel F st)
            Fs (k, ids, args)).map fun (k', ids', args') => (k', body'.drop k', ids', args') := by
        intro Fs
        induction Fs with
        | nil => intros; rfl
        | cons F Fs ih =>
          intro k ids args
          unfold matchRebuildC.rebuildFieldsC rebuildFields matchRebuildC.rebuildFieldC rebuildField
          cases aggLeaves structs sizeFuel F with
          | none => rfl
          | some ls =>
            cases ls with
            | nil =>
              by_cases ht : Ty.hType structs sizeFuel F = true
              · simp only [ht, ↓reduceIte, Option.bind_some]; exact ih k ids (args ++ [.zero F])
              · simp [ht]
            | cons _ _ =>
              by_cases hv : Ty.value F = true
              · simp only [hv, ↓reduceIte]
                cases ids with
                | nil => rfl
                | cons x ids' => simp only [Option.bind_some]; exact ih k ids' (args ++ [.op (.var x)])
              · simp only [hv]
                rw [matchRebuildC_eq structs imgs body' fuel F k ids]
                cases matchRebuild structs imgs body' fuel F (k, ids) with
                | none => rfl
                | some res =>
                  rcases res with ⟨k₂, ids₂, r⟩
                  simp only [Option.map_some]
                  by_cases hi : (imgs.find? r).isNone = true
                  · simp only [hi, ↓reduceIte]; exact ih k₂ ids₂ (args ++ [.op (.var r)])
                  · simp [hi]
      dsimp only
      rw [hfields fs k ids []]
      cases rebuildFields structs imgs (fun st F => matchRebuild structs imgs body' fuel F st) fs (k, ids, []) with
      | none => rfl
      | some res =>
        rcases res with ⟨k₁, ids₁, args⟩
        simp only [Option.map_some]
        have hd := head?_drop body' k₁
        have ht := tail_drop body' k₁
        cases hrem : body'.drop k₁ with
        | nil =>
          rw [hrem] at hd
          simp only [List.head?_nil] at hd
          rw [← hd]
          rfl
        | cons s rem₂ =>
          rw [hrem] at hd ht
          simp only [List.head?_cons] at hd
          simp only [List.tail_cons] at ht
          rw [← hd, ht]
          dsimp only
          cases makeRoot T args s <;> rfl

/-- Fast `matchLeaf` using a statement tail cursor `rem'` (`rem' = body'.drop k`). -/
def matchLeafC (X : Out) (blk : Nat) :
    Nat → List HStmt → AggArg → Ty → List Nat → Option (Nat × List HStmt × Operand)
  | k, rem', .op o, _, [] => some (k, rem', o)
  | k, rem', .zero (.int bits), _, [] => some (k, rem', .imm bits 0)
  | _, _, .zero _, _, [] => none
  | k, rem', cur, curTy, i :: rest => do
    let fs ← curTy.fieldTys X.structs
    let childTy ← fs[i]?
    match cur with
    | .zero _ => matchLeafC X blk k rem' (.zero childTy) childTy rest
    | .op o =>
      (match rem' with
        | ⟨[(e, eTy)], .extractConst o' i'⟩ :: rem'' =>
          if o' == o && i' == i && eTy == childTy && (X.imgs.find? e).isNone then
            matchLeafC X blk (k + 1) rem'' (.op (.var e)) childTy rest
          else none
        | _ => none) <|>
      (match o with
        | .var v => do
          let (mTy, mArgs) ← X.makes.find? v
          if mTy == curTy && useOk X.D X.T blk k (.var v) then
            let next ← mArgs[i]?
            if zeroFits childTy next then
              matchLeafC X blk k rem' next childTy rest
            else none
          else none
        | .imm .. => none)

private theorem matchLeafC_eq (X : Out) (blk : Nat) (body' : List HStmt) :
    ∀ (path : List Nat) (k : Nat) (cur : AggArg) (curTy : Ty),
      matchLeafC X blk k (body'.drop k) cur curTy path =
        (matchLeaf X blk body' k cur curTy path).map fun (k', o) => (k', body'.drop k', o)
  | [], k, .op o, _ => rfl
  | [], k, .zero t, _ => by cases t <;> rfl
  | i :: rest, k, cur, curTy => by
    unfold matchLeafC matchLeaf
    simp only [Bind.bind, Option.bind]
    cases curTy.fieldTys X.structs with
    | none => rfl
    | some fs =>
      dsimp only
      cases fs[i]? with
      | none => rfl
      | some childTy =>
        dsimp only
        cases cur with
        | zero _ => exact matchLeafC_eq X blk body' rest k (.zero childTy) childTy
        | op o =>
          have h1 : (match body'.drop k with
              | ⟨[(e, eTy)], .extractConst o' i'⟩ :: rem'' =>
                if o' == o && i' == i && eTy == childTy && (X.imgs.find? e).isNone then
                  matchLeafC X blk (k + 1) rem'' (.op (.var e)) childTy rest
                else none
              | _ => none) =
            (match body'[k]? with
              | some ⟨[(e, eTy)], .extractConst o' i'⟩ =>
                if o' == o && i' == i && eTy == childTy && (X.imgs.find? e).isNone then
                  matchLeaf X blk body' (k + 1) (.op (.var e)) childTy rest
                else none
              | _ => none).map fun (k', o) => (k', body'.drop k', o) := by
            have hd := head?_drop body' k
            have ht := tail_drop body' k
            cases hrem : body'.drop k with
            | nil =>
              rw [hrem] at hd; simp only [List.head?_nil] at hd; rw [← hd]; rfl
            | cons s rem'' =>
              rw [hrem] at hd ht; simp only [List.head?_cons] at hd; simp only [List.tail_cons] at ht
              rw [← hd, ht]
              rcases s with ⟨ds, inst⟩
              cases ds with
              | nil => rfl
              | cons d ds' =>
                cases ds' with
                | cons _ _ => rfl
                | nil =>
                  cases inst with
                  | extractConst o' i' =>
                    by_cases hc : (o' == o && i' == i && d.2 == childTy && (X.imgs.find? d.1).isNone) = true
                    · simp only [hc, ↓reduceIte]
                      exact matchLeafC_eq X blk body' rest (k + 1) (.op (.var d.1)) childTy
                    · simp [hc]
                  | _ => rfl
          have h2 : (match o with
              | .var v => do
                let (mTy, mArgs) ← X.makes.find? v
                if mTy == curTy && useOk X.D X.T blk k (.var v) then
                  let next ← mArgs[i]?
                  if zeroFits childTy next then matchLeafC X blk k (body'.drop k) next childTy rest else none
                else none
              | .imm .. => none) =
            (match o with
              | .var v => do
                let (mTy, mArgs) ← X.makes.find? v
                if mTy == curTy && useOk X.D X.T blk k (.var v) then
                  let next ← mArgs[i]?
                  if zeroFits childTy next then matchLeaf X blk body' k next childTy rest else none
                else none
              | .imm .. => none).map fun (k', o) => (k', body'.drop k', o) := by
            cases o with
            | imm _ _ => rfl
            | var v =>
              simp only [Bind.bind, Option.bind]
              cases X.makes.find? v with
              | none => rfl
              | some p =>
                dsimp only
                cases hm : (p.1 == curTy && useOk X.D X.T blk k (.var v))
                · rfl
                · simp only [↓reduceIte]
                  cases p.2[i]? with
                  | none => rfl
                  | some next =>
                    dsimp only
                    cases hz : zeroFits childTy next
                    · rfl
                    · simp only [↓reduceIte]
                      exact matchLeafC_eq X blk body' rest k next childTy
          dsimp only
          simp only [Bind.bind, Option.bind] at h2
          rw [h1, h2]
          cases (match body'[k]? with
            | some ⟨[(e, eTy)], .extractConst o' i'⟩ =>
              if o' == o && i' == i && eTy == childTy && (X.imgs.find? e).isNone then
                matchLeaf X blk body' (k + 1) (.op (.var e)) childTy rest
              else none
            | _ => none) <;> rfl

/-- Fast `leafOps` using a statement tail cursor `rem'`. -/
def leafOpsC (X : Out) (blk : Nat) (src : Operand) (ty : Ty) (ls : List Leaf)
    (k : Nat) (rem' : List HStmt) : Option (Nat × List HStmt × List Operand) :=
  ls.foldlM (fun st l => do
    let (k', rem'', o) ← matchLeafC X blk st.1 st.2.1 (.op src) ty l.path
    some (k', rem'', st.2.2 ++ [o])) (k, rem', [])

private theorem leafOpsC_eq (X : Out) (blk : Nat) (body' : List HStmt) (src : Operand) (ty : Ty)
    (ls : List Leaf) (k : Nat) :
    leafOpsC X blk src ty ls k (body'.drop k) =
      (leafOps X blk body' src ty ls k).map fun (k', ops) => (k', body'.drop k', ops) := by
  unfold leafOpsC leafOps
  suffices ∀ (ls : List Leaf) (k : Nat) (acc : List Operand),
      ls.foldlM (fun st l => do
        let (k', rem'', o) ← matchLeafC X blk st.1 st.2.1 (.op src) ty l.path
        some (k', rem'', st.2.2 ++ [o])) (k, body'.drop k, acc) =
      (ls.foldlM (leafStep X blk body' src ty) (k, acc)).map fun (k', ops) => (k', body'.drop k', ops) from
    this ls k []
  intro ls
  induction ls with
  | nil => intros; rfl
  | cons l ls ih =>
    intro k acc
    simp only [List.foldlM_cons, leafStep, Option.bind_eq_bind]
    rw [matchLeafC_eq]
    cases matchLeaf X blk body' k (.op src) ty l.path with
    | none => rfl
    | some p => exact ih p.1 (acc ++ [p.2])

/-- Fast `opFits` reading declarations from a lookup function `df`. -/
def opFitsF (structs : List (String × List Ty)) (df : Nat → Option Ty) (T : Ty) : Operand → Bool
  | .var x => decide (df x = some T)
  | .imm b v => (H.Val.int b v).fitsIn structs T

private theorem opFitsF_eq (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (T : Ty) :
    opFitsF structs (fun x => decls.lookup x) T = opFits structs decls T := by
  funext o; cases o <;> rfl

/-- Fast `NatMap`-backed renaming lookup. -/
def renIdM (RM : NatMap Nat) (x : Nat) : Nat := (RM.find? x).getD x

private theorem renIdM_ofList (ren : List (Nat × Nat)) : renIdM (NatMap.ofList ren) = S11a.renId ren := by
  funext x; simp only [renIdM, S11a.renId, NatMap.find?_ofList]

/-- Fast `expandOps` using `df`, `renF`, and tail cursor `rem'`. -/
def expandOpsC (X : Out) (df : Nat → Option Ty) (renF : Nat → Nat) (blk : Nat) :
    List Operand → List Ty → Nat × List HStmt × List Operand → Except String (Nat × List HStmt × List Operand)
  | [], [], r => .ok r
  | o :: os, T :: Ts, (k, rem', acc) =>
    if !opFitsF X.structs df T o then .error "an operand is not declared at the expected type"
    else if Ty.value T then expandOpsC X df renF blk os Ts (k, rem', acc ++ [renOp renF o])
    else match o, expandTy X.structs T with
      | .var x, some ls =>
        match leafOpsC X blk (.var (renF x)) T ls k rem' with
        | some (k', rem'', ops) => expandOpsC X df renF blk os Ts (k', rem'', acc ++ ops)
        | none => .error "the leaves of an aggregate operand differ"
      | _, _ => .error "an aggregate operand that is not a variable of H's types"
  | _, _, _ => .error "the number of operands differs"

private theorem expandOpsC_eq (X : Out) (decls : List (Nat × Ty)) (ren : List (Nat × Nat))
    (blk : Nat) (body' : List HStmt) :
    ∀ (os : List Operand) (Ts : List Ty) (k : Nat) (acc : List Operand),
      expandOpsC X (fun x => decls.lookup x) (S11a.renId ren) blk os Ts (k, body'.drop k, acc) =
        (expandOps X decls ren blk body' os Ts (k, acc)).map fun (k', ops) => (k', body'.drop k', ops)
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | o :: os, T :: Ts, k, acc => by
    unfold expandOpsC expandOps
    rw [opFitsF_eq]
    cases hf : opFits X.structs decls T o
    · rfl
    · cases hv : Ty.value T
      · cases o with
        | imm _ _ => rfl
        | var x =>
          cases expandTy X.structs T with
          | none => rfl
          | some ls =>
            dsimp only
            rw [leafOpsC_eq]
            cases leafOps X blk body' (.var (S11a.renId ren x)) T ls k with
            | none => rfl
            | some p => exact expandOpsC_eq X decls ren blk body' os Ts p.1 (acc ++ p.2)
      · exact expandOpsC_eq X decls ren blk body' os Ts k (acc ++ [renOp (S11a.renId ren) o])

/-- Fast `resultWin` using `RM` and tail cursor `rem'`. -/
def resultWinC (X : Out) (RM : NatMap Nat) :
    Nat → List HStmt → List (Nat × Ty) → List (Nat × Ty) → Except String (Nat × List HStmt × Nat)
  | k, rem', [], [] => .ok (k, rem', 0)
  | _, _, [], _ :: _ => .error "the new call has results the call lacks"
  | k, rem', (d, T) :: ds, dsts' =>
    if Ty.value T then
      match dsts' with
      | (d', T') :: rest =>
        if T' == T && RM.find? d == some d' then do
          let (k', rem'', n) ← resultWinC X RM k rem' ds rest
          pure (k', rem'', n + 1)
        else .error "a scalar result is not the new call's"
      | [] => .error "the new call lacks a result"
    else match expandTy X.structs T with
      | some ls =>
        let leaves := dsts'.take ls.length
        if leaves.length == ls.length && leaves.map (·.2) == ls.map (·.ty) &&
            leaves.all (fun p => (X.imgs.find? p.1).isNone) then
          match matchRebuildC X.structs X.imgs sizeFuel T (k, rem', leaves.map (·.1)) with
          | some (k', rem'', [], root) =>
            if RM.find? d == some root then do
              let (k'', rem''', n) ← resultWinC X RM k' rem'' ds (dsts'.drop ls.length)
              pure (k'', rem''', n + 1)
            else .error "an aggregate result is not the rebuilt aggregate"
          | _ => .error "an aggregate result is not rebuilt from the leaves"
        else .error "the new call's results are not the aggregate's leaves"
      | none => .error "a result type that has no leaves"

private theorem resultWinC_eq (X : Out) (ren : List (Nat × Nat)) (body' : List HStmt) :
    ∀ (ds dsts' : List (Nat × Ty)) (k : Nat),
      resultWinC X (NatMap.ofList ren) k (body'.drop k) ds dsts' =
        (resultWin X ren body' k ds dsts').map fun (k', n) => (k', body'.drop k', n)
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | (d, T) :: ds, dsts', k => by
    unfold resultWinC resultWin
    cases hv : Ty.value T
    · cases expandTy X.structs T with
      | none => rfl
      | some ls =>
        dsimp only
        cases hl : ((dsts'.take ls.length).length == ls.length && (dsts'.take ls.length).map (·.2) == ls.map (·.ty) &&
            (dsts'.take ls.length).all (fun p => (X.imgs.find? p.1).isNone))
        · rfl
        · simp only [↓reduceIte]
          rw [matchRebuildC_eq]
          cases matchRebuild X.structs X.imgs body' sizeFuel T (k, (dsts'.take ls.length).map (·.1)) with
          | none => rfl
          | some res =>
            rcases res with ⟨k', ids', root⟩
            cases ids' with
            | cons _ _ => rfl
            | nil =>
              simp only [Option.map_some, NatMap.find?_ofList]
              cases hr : (ren.lookup d == some root)
              · rfl
              · simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
                rw [resultWinC_eq X ren body' ds (dsts'.drop ls.length) k']
                cases resultWin X ren body' k' ds (dsts'.drop ls.length) <;> rfl
    · cases dsts' with
      | nil => rfl
      | cons hd rest =>
        simp only [NatMap.find?_ofList]
        cases hc : (hd.2 == T && (ren.lookup d == some hd.1))
        · rfl
        · simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
          rw [resultWinC_eq X ren body' ds rest k]
          cases resultWin X ren body' k ds rest <;> rfl

/-- Fast `matchCall` using `df`, `RM`, `renF`, and tail cursor `rem'`. -/
def matchCallC (X : Out) (df : Nat → Option Ty) (RM : NatMap Nat) (renF : Nat → Nat) (blk : Nat)
    (k : Nat) (rem' : List HStmt) (s : HStmt) (g : String) (args : List Operand) (plan : SigPlan) :
    Except String (Nat × List HStmt × Nat) := do
  unless s.dsts.map (·.2) == plan.inRets do throw "the call's results are not the callee's"
  let (k₁, rem₁, newArgs) ← expandOpsC X df renF blk args plan.inParams (k, rem', [])
  match rem₁ with
  | ⟨dsts', .base (.call g' newArgs')⟩ :: rem₂ =>
    unless g' == g && newArgs' == newArgs do throw "the new call differs"
    unless dsts'.map (·.2) == plan.outRets do throw "the new call's results are not the callee's leaves"
    resultWinC X RM (k₁ + 1) rem₂ s.dsts dsts'
  | _ => throw "the call is not where its leaves end"

private theorem matchCallC_eq (X : Out) (decls : List (Nat × Ty)) (ren : List (Nat × Nat))
    (blk : Nat) (body' : List HStmt) (k : Nat) (s : HStmt) (g : String) (args : List Operand)
    (plan : SigPlan) :
    matchCallC X (fun x => decls.lookup x) (NatMap.ofList ren) (S11a.renId ren) blk k (body'.drop k) s g args plan =
      (matchCall X decls ren blk body' k s g args plan).map fun (k', n) => (k', body'.drop k', n) := by
  unfold matchCallC matchCall
  simp only [Bind.bind, Except.bind]
  cases hr : (s.dsts.map (·.2) == plan.inRets)
  · rfl
  · simp only [↓reduceIte]
    rw [expandOpsC_eq]
    cases expandOps X decls ren blk body' args plan.inParams (k, []) with
    | error e => rfl
    | ok p =>
      rcases p with ⟨k₁, newArgs⟩
      simp only [Except.map]
      have hd := head?_drop body' k₁
      have ht := tail_drop body' k₁
      cases hrem : body'.drop k₁ with
      | nil =>
        rw [hrem] at hd; simp only [List.head?_nil] at hd; rw [← hd]; rfl
      | cons st rem₂ =>
        rw [hrem] at hd ht; simp only [List.head?_cons] at hd; simp only [List.tail_cons] at ht
        rw [← hd, ht]
        rcases st with ⟨dsts', inst'⟩
        cases inst' with
        | base bi =>
          cases bi with
          | call g' newArgs' =>
            dsimp only
            cases hc : (g' == g && newArgs' == newArgs)
            · rfl
            · simp only [↓reduceIte]
              cases ho : (dsts'.map (·.2) == plan.outRets)
              · rfl
              · simp only [↓reduceIte]
                exact resultWinC_eq X ren body' s.dsts dsts' (k₁ + 1)
          | _ => rfl
        | _ => rfl

/-- Fast `checkBody` using `df`, `RM`, `renF`, and O(1) tail cursor `rem'`. -/
def checkBodyC (X : Out) (df : Nat → Option Ty) (RM : NatMap Nat) (renF : Nat → Nat)
    (sigMap : List (String × SigPlan)) (blk : Nat) :
    Nat → List HStmt → List HStmt → Nat → Except String (Nat × List HStmt × Nat)
  | k, rem', [], n => .ok (k, rem', n)
  | k, rem', s :: rest, n =>
    match s.inst with
    | .base (.call g args) =>
      match sigMap.lookup g with
      | some plan => do
        let (k', rem'', m) ← matchCallC X df RM renF blk k rem' s g args plan
        checkBodyC X df RM renF sigMap blk k' rem'' rest (n + m)
      | none =>
        match rem' with
        | s' :: rem'' =>
          if decide (s' = s.mapOps (renOp renF)) && s.dsts.all (fun d => (RM.find? d.1).isNone) then
            checkBodyC X df RM renF sigMap blk (k + 1) rem'' rest n
          else .error "a statement differs"
        | [] => .error "the output lacks a statement"
    | _ =>
      match rem' with
      | s' :: rem'' =>
        if decide (s' = s.mapOps (renOp renF)) && s.dsts.all (fun d => (RM.find? d.1).isNone) then
          checkBodyC X df RM renF sigMap blk (k + 1) rem'' rest n
        else .error "a statement differs"
      | [] => .error "the output lacks a statement"

private theorem checkBodyC_eq (X : Out) (decls : List (Nat × Ty)) (ren : List (Nat × Nat))
    (sigMap : List (String × SigPlan)) (blk : Nat) (body' : List HStmt) :
    ∀ (body : List HStmt) (k n : Nat),
      checkBodyC X (fun x => decls.lookup x) (NatMap.ofList ren) (S11a.renId ren) sigMap blk k (body'.drop k) body n =
        (checkBody X decls ren sigMap blk body' k body n).map fun (k', m) => (k', body'.drop k', m)
  | [], _, _ => rfl
  | s :: rest, k, n => by
    unfold checkBodyC checkBody
    have hplain :
        (match body'.drop k with
          | s' :: rem'' =>
            if decide (s' = s.mapOps (renOp (S11a.renId ren))) && s.dsts.all (fun d => ((NatMap.ofList ren).find? d.1).isNone) then
              checkBodyC X (fun x => decls.lookup x) (NatMap.ofList ren) (S11a.renId ren) sigMap blk (k + 1) rem'' rest n
            else .error "a statement differs"
          | [] => .error "the output lacks a statement") =
        (match body'[k]? with
          | some s' =>
            if decide (s' = s.mapOps (renOp (S11a.renId ren))) && s.dsts.all (fun d => (ren.lookup d.1).isNone) then
              checkBody X decls ren sigMap blk body' (k + 1) rest n
            else .error "a statement differs"
          | none => .error "the output lacks a statement").map fun (k', m) => (k', body'.drop k', m) := by
      have hd := head?_drop body' k
      have ht := tail_drop body' k
      cases hrem : body'.drop k with
      | nil => rw [hrem] at hd; simp only [List.head?_nil] at hd; rw [← hd]; rfl
      | cons s' rem'' =>
        rw [hrem] at hd ht; simp only [List.head?_cons] at hd; simp only [List.tail_cons] at ht
        rw [← hd, ht]
        simp only [NatMap.find?_ofList]
        cases hc : (decide (s' = s.mapOps (renOp (S11a.renId ren))) && s.dsts.all (fun d => (ren.lookup d.1).isNone))
        · rfl
        · exact checkBodyC_eq X decls ren sigMap blk body' rest (k + 1) n
    cases hi : s.inst with
    | base bi =>
      cases bi with
      | call g args =>
        dsimp only
        cases sigMap.lookup g with
        | none => exact hplain
        | some plan =>
          dsimp only
          simp only [Bind.bind, Except.bind]
          rw [matchCallC_eq]
          cases matchCall X decls ren blk body' k s g args plan with
          | error e => rfl
          | ok p => exact checkBodyC_eq X decls ren sigMap blk body' rest p.1 (n + p.2)
      | _ => exact hplain
    | _ => exact hplain

/-- Fast `checkParams` using `RM` and tail cursor `rem'`. -/
def checkParamsC (X : Out) (RM : NatMap Nat) :
    Nat → List HStmt → List (Nat × Ty) → List (Nat × Ty) → Except String (Nat × List HStmt × Nat)
  | k, rem', [], [] => .ok (k, rem', 0)
  | _, _, [], _ :: _ => .error "the output has parameters the input lacks"
  | k, rem', (p, T) :: ps, ps' =>
    if Ty.value T then
      match ps' with
      | (p', T') :: rest =>
        if p' == p && T' == T && (RM.find? p).isNone then checkParamsC X RM k rem' ps rest
        else .error "a scalar parameter is not kept"
      | [] => .error "the output lacks a parameter"
    else match expandTy X.structs T with
      | some ls =>
        let leaves := ps'.take ls.length
        if leaves.length == ls.length && leaves.map (·.2) == ls.map (·.ty) &&
            leaves.all (fun q => (X.imgs.find? q.1).isNone) then
          match matchRebuildC X.structs X.imgs sizeFuel T (k, rem', leaves.map (·.1)) with
          | some (k', rem'', [], root) =>
            if RM.find? p == some root then do
              let (k'', rem''', n) ← checkParamsC X RM k' rem'' ps (ps'.drop ls.length)
              pure (k'', rem''', n + 1)
            else .error "an aggregate parameter is not the rebuilt aggregate"
          | _ => .error "an aggregate parameter is not rebuilt from its leaves"
        else .error "an aggregate parameter's leaves are not the output's parameters"
      | none => .error "a parameter type that has no leaves"

private theorem checkParamsC_eq (X : Out) (ren : List (Nat × Nat)) (body' : List HStmt) :
    ∀ (ps ps' : List (Nat × Ty)) (k : Nat),
      checkParamsC X (NatMap.ofList ren) k (body'.drop k) ps ps' =
        (checkParams X ren body' k ps ps').map fun (k', n) => (k', body'.drop k', n)
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | (p, T) :: ps, ps', k => by
    unfold checkParamsC checkParams
    cases hv : Ty.value T
    · cases expandTy X.structs T with
      | none => rfl
      | some ls =>
        dsimp only
        cases hl : ((ps'.take ls.length).length == ls.length && (ps'.take ls.length).map (·.2) == ls.map (·.ty) &&
            (ps'.take ls.length).all (fun q => (X.imgs.find? q.1).isNone))
        · rfl
        · simp only [↓reduceIte]
          rw [matchRebuildC_eq]
          cases matchRebuild X.structs X.imgs body' sizeFuel T (k, (ps'.take ls.length).map (·.1)) with
          | none => rfl
          | some res =>
            rcases res with ⟨k', ids', root⟩
            cases ids' with
            | cons _ _ => rfl
            | nil =>
              simp only [Option.map_some, NatMap.find?_ofList]
              cases hr : (ren.lookup p == some root)
              · rfl
              · simp only [↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
                rw [checkParamsC_eq X ren body' ps (ps'.drop ls.length) k']
                cases checkParams X ren body' k' ps (ps'.drop ls.length) <;> rfl
    · cases ps' with
      | nil => rfl
      | cons hd rest =>
        simp only [NatMap.find?_ofList]
        cases hc : (hd.1 == p && hd.2 == T && (ren.lookup p).isNone)
        · rfl
        · exact checkParamsC_eq X ren body' ps rest k

/-- Fast `checkBlock` using `df`, `RM`, `renF`, and O(1) tail cursor `rem₀`. -/
def checkBlockC (X : Out) (df : Nat → Option Ty) (RM : NatMap Nat) (renF : Nat → Nat)
    (sigMap : List (String × SigPlan)) (plan? : Option SigPlan) (b b' : HBlock)
    (k₀ : Nat) (rem₀ : List HStmt) : Except String Nat := do
  unless b.id == b'.id do throw "block ids differ"
  unless b'.phis == b.phis.map (mapPhi (renOp renF)) &&
      b.phis.all (fun φ => (RM.find? φ.dst).isNone) do
    throw "phis differ"
  let (k, rem₁, n) ← checkBodyC X df RM renF sigMap b.id k₀ rem₀ b.body 0
  match plan?, b.term with
  | some plan, .base (.ret args) =>
    let (k', rem₂, ops) ← expandOpsC X df renF b.id args plan.inRets (k, rem₁, [])
    unless rem₂.isEmpty && k' == b'.body.length && decide (b'.term = .base (.ret ops)) do
      throw "a return differs"
    pure n
  | _, _ =>
    unless rem₁.isEmpty && k == b'.body.length && decide (b'.term = b.term.mapOps (renOp renF)) do
      throw "a terminator differs"
    pure n

private theorem checkBlockC_eq (X : Out) (decls : List (Nat × Ty)) (ren : List (Nat × Nat))
    (sigMap : List (String × SigPlan)) (plan? : Option SigPlan) (b b' : HBlock) (k₀ : Nat) :
    checkBlockC X (fun x => decls.lookup x) (NatMap.ofList ren) (S11a.renId ren) sigMap plan? b b' k₀ (b'.body.drop k₀) =
      checkBlock X decls ren sigMap plan? b b' k₀ := by
  unfold checkBlockC checkBlock
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, NatMap.find?_ofList]
  cases hid : (b.id == b'.id)
  · rfl
  · simp only [↓reduceIte]
    cases hph : (b'.phis == b.phis.map (mapPhi (renOp (S11a.renId ren))) &&
        b.phis.all (fun φ => (ren.lookup φ.dst).isNone))
    · rfl
    · simp only [↓reduceIte]
      rw [checkBodyC_eq]
      cases checkBody X decls ren sigMap b.id b'.body k₀ b.body 0 with
      | error e => rfl
      | ok p =>
        rcases p with ⟨k, n⟩
        simp only [Except.map]
        have hlen : ∀ (m : Nat), ((b'.body.drop m).isEmpty && (m == b'.body.length)) = (m == b'.body.length) := by
          intro m
          rw [drop_eq_nil_iff_ge]
          by_cases h : m = b'.body.length
          · subst h; simp
          · simp [beq_false_of_ne h]
        cases plan? with
        | none => simp only [hlen]
        | some plan =>
          cases b.term with
          | base bt =>
            cases bt with
            | ret args =>
              dsimp only
              rw [expandOpsC_eq]
              cases expandOps X decls ren b.id b'.body args plan.inRets (k, []) with
              | error e => rfl
              | ok q =>
                simp only [Except.map, hlen]
            | _ => simp only [hlen]
          | _ => simp only [hlen]

/-- Fast `checkBlocks` threading `k₀`/`rem₀` and `NatMap` tables. -/
def checkBlocksC (X : Out) (df : Nat → Option Ty) (RM : NatMap Nat) (renF : Nat → Nat)
    (sigMap : List (String × SigPlan)) (plan? : Option SigPlan) (k₀ : Nat) (rem₀ : List HStmt) :
    Bool → List HBlock → List HBlock → Except String Nat
  | _, [], [] => .ok 0
  | first, b :: bs, b' :: bs' => do
    let n ← checkBlockC X df RM renF sigMap plan? b b' (if first then k₀ else 0) (if first then rem₀ else b'.body)
    let m ← checkBlocksC X df RM renF sigMap plan? k₀ rem₀ false bs bs'
    pure (n + m)
  | _, _, _ => .error "blocks differ"

private theorem checkBlocksC_eq (X : Out) (decls : List (Nat × Ty)) (ren : List (Nat × Nat))
    (sigMap : List (String × SigPlan)) (plan? : Option SigPlan) (k₀ : Nat) :
    ∀ (first : Bool) (bs bs' : List HBlock) (rem₀ : List HStmt),
      (first = true → ∀ b' rest, bs' = b' :: rest → rem₀ = b'.body.drop k₀) →
      checkBlocksC X (fun x => decls.lookup x) (NatMap.ofList ren) (S11a.renId ren) sigMap plan? k₀ rem₀ first bs bs' =
        checkBlocks X decls ren sigMap plan? k₀ first bs bs'
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | first, b :: bs, b' :: bs', rem₀, hrem => by
    unfold checkBlocksC checkBlocks
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    have hblk : checkBlockC X (fun x => decls.lookup x) (NatMap.ofList ren) (S11a.renId ren) sigMap plan? b b'
        (if first then k₀ else 0) (if first then rem₀ else b'.body) =
        checkBlock X decls ren sigMap plan? b b' (if first then k₀ else 0) := by
      cases first
      · exact checkBlockC_eq X decls ren sigMap plan? b b' 0
      · simp only [↓reduceIte, hrem rfl b' bs' rfl]
        exact checkBlockC_eq X decls ren sigMap plan? b b' k₀
    rw [hblk, checkBlocksC_eq X decls ren sigMap plan? k₀ false bs bs' rem₀ (fun h => by cases h)]

/-- Fast `checkFuncE` reusing `f.skel`/`f'.skel`/`domTree` and using `NatMap` tables and tail cursors (`checkFuncEM_eq`). -/
def checkFuncEM (structs : List (String × List Ty)) (sigMap : List (String × SigPlan))
    (f f' : HFunc) (ren : List (Nat × Nat)) : Except String Unit := do
  let sk := f.skel
  unless hPreWith sk (Steps.domTree sk) do throw "the input is not in strict SSA form"
  let sk' := f'.skel
  let T' := Steps.domTree sk'
  unless hPreWith sk' T' do throw "the output is not in strict SSA form"
  unless f'.name == f.name do throw "function name"
  let some e' := f'.blocks.head? | throw "the output has no blocks"
  let RM := NatMap.ofList ren
  let renF := renIdM RM
  let defIds := (Steps.defList sk).map (·.1)
  let imgs := NatMap.ofList (defIds.map fun k => (renF k, ()))
  let D' := Steps.defsOf sk'
  let X : Out := ⟨structs, D', T', makesOf D' T' f', imgs⟩
  unless Steps.distinct (defIds.map renF) do
    throw "the renaming is not one-to-one"
  let DM := NatMap.ofList f.decls
  let plan? := sigMap.lookup f.name
  let (k₀, rem₀, n₀) ← match plan? with
    | some plan =>
      unless f.params.map (·.2) == plan.inParams && f.rets == plan.inRets &&
          f'.params.map (·.2) == plan.outParams && f'.rets == plan.outRets do
        throw "the signature is not the plan's"
      checkParamsC X RM 0 e'.body f.params f'.params
    | none =>
      unless f'.params == f.params && f'.rets == f.rets do throw "the signature differs"
      unless f.params.all (fun p => (RM.find? p.1).isNone) do throw "a parameter is renamed"
      pure (0, e'.body, 0)
  let n ← checkBlocksC X DM.find? RM renF sigMap plan? k₀ rem₀ true f.blocks f'.blocks
  unless n₀ + n == ren.length && Steps.distinct (ren.map (·.1)) do throw "the renaming has other entries"

private theorem distinctAux_of_nodup : ∀ (seen : NatMap Unit) (l : List Nat),
    l.Nodup → (∀ x ∈ l, seen.find? x = none) → Steps.distinctAux seen l = true
  | _, [], _, _ => rfl
  | seen, x :: xs, hn, hseen => by
    have ⟨hxn, hxs⟩ := List.nodup_cons.mp hn
    have hx0 : seen.find? x = none := hseen x (List.mem_cons_self ..)
    simp only [Steps.distinctAux, NatMap.insertNew_spec, hx0, Option.isNone_none, ↓reduceIte]
    refine distinctAux_of_nodup (seen.insert x ()) xs hxs fun y hy => ?_
    have hne : y ≠ x := fun h => hxn (h ▸ hy)
    rw [NatMap.find?_insert]
    simp [hne, hseen y (List.mem_cons_of_mem x hy)]

theorem checkFuncEM_eq (structs : List (String × List Ty)) (sigMap : List (String × SigPlan))
    (f f' : HFunc) (ren : List (Nat × Nat)) :
    checkFuncEM structs sigMap f f' ren = checkFuncE structs sigMap f f' ren := by
  unfold checkFuncEM checkFuncE outOf
  have hhp : ∀ (g : HFunc), hPreWith g.skel (Steps.domTree g.skel) = hPre g := fun _ => rfl
  have hD : (NatMap.ofList f.decls).find? = (fun x => f.decls.lookup x) := funext (NatMap.find?_ofList f.decls)
  have hdist : Steps.distinct (ren.map (·.1)) = decide (ren.map (·.1)).Nodup := by
    by_cases h : (ren.map (·.1)).Nodup
    · simp [h, Steps.distinct, distinctAux_of_nodup .empty _ h (fun _ _ => rfl)]
    · cases hd : Steps.distinct (ren.map (·.1))
      · simp [h]
      · exact absurd (Steps.distinct_nodup hd) h
  dsimp only
  simp only [hhp, renIdM_ofList, hD, hdist, Bind.bind, Except.bind, Pure.pure, Except.pure]
  cases h1 : hPre f
  · rfl
  · simp only [↓reduceIte]
    cases h2 : hPre f'
    · rfl
    · simp only [↓reduceIte]
      cases h3 : (f'.name == f.name)
      · rfl
      · simp only [↓reduceIte]
        cases hhd : f'.blocks with
        | nil => rfl
        | cons e' bs' =>
          simp only [List.head?_cons]
          cases h4 : Steps.distinct (((Steps.defList f.skel).map (·.1)).map (S11a.renId ren))
          · rfl
          · simp only [↓reduceIte]
            cases plan? : sigMap.lookup f.name with
            | none =>
              dsimp only
              cases h5 : (f'.params == f.params && f'.rets == f.rets)
              · rfl
              · simp only [↓reduceIte, NatMap.find?_ofList]
                cases h6 : f.params.all (fun p => (ren.lookup p.1).isNone)
                · rfl
                · simp only [↓reduceIte]
                  rw [checkBlocksC_eq _ _ _ _ _ 0 true f.blocks (e' :: bs') e'.body (fun _ b' _ h => by cases h; rfl)]
            | some plan =>
              dsimp only
              cases h5 : (f.params.map (·.2) == plan.inParams && f.rets == plan.inRets &&
                  f'.params.map (·.2) == plan.outParams && f'.rets == plan.outRets)
              · rfl
              · simp only [↓reduceIte]
                have hpc := checkParamsC_eq ⟨structs, Steps.defsOf f'.skel, Steps.domTree f'.skel,
                  makesOf (Steps.defsOf f'.skel) (Steps.domTree f'.skel) f',
                  NatMap.ofList (((Steps.defList f.skel).map (·.1)).map fun k => (S11a.renId ren k, ()))⟩
                  ren e'.body f.params f'.params 0
                simp only [List.drop_zero] at hpc
                rw [hpc]
                cases checkParams _ ren e'.body 0 f.params f'.params with
                | error e => rfl
                | ok p =>
                  rcases p with ⟨k₀, n₀⟩
                  simp only [Except.map]
                  rw [checkBlocksC_eq _ _ _ _ _ k₀ true f.blocks (e' :: bs') (e'.body.drop k₀)
                    (fun _ b' _ h => by cases h; rfl)]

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

/-- Tail-cursor `skipExtracts`: drops leading `extract_value` statements in O(1) per step. -/
private def skipExtractsC : List HStmt → List HStmt
  | ⟨_, .extractConst ..⟩ :: rest => skipExtractsC rest
  | rem => rem

/-- Tail-cursor `inferResults` (untrusted). -/
private def inferResultsC (structs : List (String × List Ty)) :
    List HStmt → List (Nat × Ty) → List (Nat × Ty) → List (Nat × Nat) → List HStmt × List (Nat × Nat)
  | rem', [], _, acc => (rem', acc)
  | rem', (d, T) :: ds, dsts', acc =>
    if Ty.value T then
      match dsts' with
      | (d', _) :: rest => inferResultsC structs rem' ds rest ((d, d') :: acc)
      | [] => (rem', acc)
    else match expandTy structs T with
      | some ls =>
        match matchRebuildC structs .empty sizeFuel T (0, rem', (dsts'.take ls.length).map (·.1)) with
        | some (_, rem'', _, root) => inferResultsC structs rem'' ds (dsts'.drop ls.length) ((d, root) :: acc)
        | none => (rem', acc)
      | none => (rem', acc)

/-- Tail-cursor `inferBody` (untrusted). -/
private def inferBodyC (structs : List (String × List Ty)) (sigMap : List (String × SigPlan)) :
    List HStmt → List HStmt → List (Nat × Nat) → List (Nat × Nat)
  | _, [], acc => acc.reverse
  | rem', s :: rest, acc =>
    match s.inst with
    | .base (.call g _) =>
      match sigMap.lookup g with
      | some _ =>
        match skipExtractsC rem' with
        | ⟨dsts', .base (.call g' _)⟩ :: rem'' =>
          if g' == g then
            let (rem''', acc') := inferResultsC structs rem'' s.dsts dsts' acc
            inferBodyC structs sigMap rem''' rest acc'
          else acc.reverse
        | _ => acc.reverse
      | none => inferBodyC structs sigMap rem'.tail rest acc
    | _ => inferBodyC structs sigMap rem'.tail rest acc

/-- Tail-cursor `inferParams` (untrusted). -/
private def inferParamsC (structs : List (String × List Ty)) :
    List HStmt → List (Nat × Ty) → List (Nat × Ty) → List (Nat × Nat) → List HStmt × List (Nat × Nat)
  | rem', [], _, acc => (rem', acc.reverse)
  | rem', (p, T) :: ps, ps', acc =>
    if Ty.value T then inferParamsC structs rem' ps (ps'.drop 1) acc
    else match expandTy structs T with
      | some ls =>
        match matchRebuildC structs .empty sizeFuel T (0, rem', (ps'.take ls.length).map (·.1)) with
        | some (_, rem'', _, root) => inferParamsC structs rem'' ps (ps'.drop ls.length) ((p, root) :: acc)
        | none => (rem', acc.reverse)
      | none => (rem', acc.reverse)

/-- Tail-cursor `inferBlocks` (untrusted). -/
private def inferBlocksC (structs : List (String × List Ty)) (sigMap : List (String × SigPlan))
    (rem₀ : List HStmt) : Bool → List HBlock → List HBlock → List (Nat × Nat)
  | first, b :: bs, b' :: bs' =>
    inferBodyC structs sigMap (if first then rem₀ else b'.body) b.body [] ++
      inferBlocksC structs sigMap rem₀ false bs bs'
  | _, _, _ => []

/-- The renaming `checkFuncE` is run with: untrusted, read off the output's windows. -/
def infer (structs : List (String × List Ty)) (sigMap : List (String × SigPlan)) (f f' : HFunc) :
    List (Nat × Nat) :=
  match f'.blocks.head? with
  | none => []
  | some e' =>
    let (rem₀, r₀) := match sigMap.lookup f.name with
      | some _ => inferParamsC structs e'.body f.params f'.params []
      | none => (e'.body, [])
    r₀ ++ inferBlocksC structs sigMap rem₀ true f.blocks f'.blocks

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
  else match checkFuncEM structs sigMap f f' (infer structs sigMap f f') with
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
