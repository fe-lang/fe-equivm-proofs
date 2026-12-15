import Fe.Sonatina.Link2.HeapWindow
import Fe.Sonatina.Link2.HeapHalt
import Fe.Sonatina.Link2.FuncCheck

/-!
# The walk of a function of the heap tier beside its body

`walk` runs along one variant's paths, the body's statements beside the instructions that carry them: the checker's
state `Abs` and the facts `AbsU` go through each statement (`segOk`, `callHOk`), through a checked operation to its next
block (`splitCheckedOk`), and along each edge the facts leave open, so a block is checked once for each path to it.  A
loop has no such walk.

The plan says which instructions carry a statement and where a block begins; nothing rests on that
(`HeapWalkSound.lean`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection BOut FOut)

/-! ## A statement -/

/-- The facts after instructions that write no heap. -/
def factsSteps (structs : List (String × List Fe.Sonatina.Ty)) : AbsU → List HStmt → Option AbsU
  | F, [] => some F
  | F, i :: is => (factsStep structs F i).bind fun F' => factsSteps structs F' is

/-- What a walk is of: a function's plan, body and code, what its callees are and promise, and the heap it may take. -/
structure HCtx where
  P : Program
  U : HModule
  fns : List FnRec
  specs : List HSpec
  budget : Nat
  b : Body
  r : FnRec
  f : HFunc
  /-- The objects the prologue made for no root, by name. -/
  dead : List Nat := []

/-- The drop of a buffer, carried by no instruction. -/
def dropOk (C : HCtx) (a : Abs) (F : AbsU) : Statement → List HStmt → Option (Abs × AbsU)
  | ⟨id, .drop t⟩, [] => if dropBufOk C.P C.b C.r a F id t then some (a, F) else none
  | _, _ => none

/-- A slice lent to a call, from a U block that has come to its jump. -/
def lentOk (C : HCtx) (a : Abs) (F : AbsU) (bN : Block) (k : Nat) :
    HTerm → List HStmt → Option (Abs × AbsU × Nat × HBlock × List HStmt)
  | .base (.jump d), [] => windowOk C.P C.U.structs C.f C.fns C.specs C.budget C.dead C.b C.r a F bN k d
  | _, _ => none

/-- A statement and the instructions that carry it, none a call. -/
def segOk (C : HCtx) (a : Abs) (F : AbsU) (τ : List (Nat × Class)) (st : Statement) (seg : List HStmt) :
    Option (Abs × AbsU) :=
  if seg.all noCall then
    match heapOk C.P C.b C.r C.U.structs C.budget a F st seg with
    | some x => some x
    | none => match objHeapOk C.U.structs C.P C.b C.r a F τ st seg with
      | some x => some x
      | none => match seg, aliasOk C.P C.b C.r a st with
        | [], some a' => some (a', F)
        | _, _ => match stmtNonWalkOk [] C.P C.fns C.b C.r a st seg C.U.structs, factsSteps C.U.structs F seg with
          | some a', some F' => some (a', F')
          | _, _ => dropOk C a F st seg
  else none

/-! ## Edges -/

/-- The checker's state in a block, entered from the state `a` by the successor `t`. -/
def edgeBase (r : FnRec) (a : Abs) (t : Successor) (bN : Block) (bU : HBlock) : Abs :=
  let ps := bN.params.toList
  { a with
    dN := (ps.zip t.args.toList).filterMap (fun (v, x) => (a.cls x.value).map (v, ·)) ++
      a.dN.filter fun p => !ps.contains p.1
    dU := phiDsts bU ++ a.dU
    slots := {
      slots := (bU.phis.zipIdx.filterMap fun (phi, i) => match r.phis.lookup (bU.id, i) with
          | some (.slot k) => (a.slots.slots.lookup k).map fun (_, c) => (k, .var phi.dst, c)
          | _ => none) ++ a.slots.slots.filter fun e => !(phiSlotRoots r bU).contains e.1
      extSnaps := a.slots.extSnaps.filter fun v => !ps.contains v } }

/-- A block reached, with its body's block and the checker's state at its start. -/
def targetOf (C : HCtx) (a : Abs) (t : Successor) (d : Nat) : Option BlockSh :=
  match C.b.blocks[t.block]?, C.f.block? d with
  | some bN, some bU =>
    let base := edgeBase C.r a t bN bU
    some ⟨t.block, d, bN, bU, base, [], base⟩
  | _, _ => none

/-- The successors of a block, each with the U block its edge goes to. -/
def succsOf (bN : Block) (tm : HTerm) : List (Successor × Nat) :=
  match bN.terminator, tm with
  | .goto t, .base (.jump d) => [(t, d)]
  | .branch _ t e, .base (.br _ nz z) => [(t, nz), (e, z)]
  | _, _ => []

/-- The facts say that the terminator does not go to block `d`. -/
def deadEdge (F : AbsU) (tm : HTerm) (d : Nat) : Bool := match tm with
  | .base (.br o nz z) => match F.op o with
    | .int 256 x | .int 1 x => d != if x != 0 then nz else z
    | _ => false
  | _ => false

/-- The block of `n` with terminator `tm`, its statements before that carried. -/
def endSh (n : BlockId) (bN : Block) (u : Nat) (tm : HTerm) (a : Abs) : BlockSh :=
  ⟨n, u, bN, ⟨u, [], [], tm⟩, a, (carried bN tm).map (·, []), a⟩

/-- A terminator that only halts. -/
def haltTerm : HTerm → Bool
  | .revertWord .. | .returnWord _ | .base (.evmRevert ..) | .base (.evmReturn ..) => true
  | _ => false

/-! ## A return -/

/-- The facts at a return of `o` give what the variant promises. -/
def retOk (sp : HSpec) (a : Abs) (F : AbsU) (o : Option Fe.Sonatina.Operand) : Bool := match sp.post with
  | none => false
  | some p =>
    let v := (o.map F.op).getD .top
    let γ := (F.number (List.range sp.pre.length) [v]).2.2.take p.blks.length
    decide (a.spent ≤ sp.budget) && γ.take sp.pre.length == List.range sp.pre.length && F.gives γ [v] [p.ret] p.blks

/-! ## The walk -/

/-- What the plan says of the statement `st` or the terminator (`none`) of block `n`: the U block it starts in, and how
    many instructions carry it. -/
def HCtx.hint (C : HCtx) (n : BlockId) (u : Nat) : Option Statement → Nat × Nat
  | some st => match C.r.stmts.lookup st.id with
    | some (g :: _) => (g.block, g.stop - g.start)
    | _ => (u, 0)
  | none => match C.r.blocks.lookup n with
    | some us => (us.getLastD u, 0)
    | none => (u, 0)

/-- The walk from before statement `k` of block `n`, in U block `u` of terminator `tm` before the instructions `is`. -/
def walk (C : HCtx) (sp : HSpec) :
    Nat → BlockId → Block → Nat → Nat → HTerm → List HStmt → Abs → AbsU → List (Nat × Class) → Bool
  | 0, _, _, _, _, _, _, _, _, _ => false
  | fuel + 1, n, bN, k, u, tm, is, a, F, τ =>
    let (u', len) := C.hint n u bN.statements[k]?
    if is.isEmpty && u' != u then
      -- U goes on in another block
      match tm with
      | .base (.jump d) => match C.f.block? d with
        | some bU => bU.phis.isEmpty && bU.id == d && walk C sp fuel n bN k d bU.term bU.body a F τ
        | none => false
      | _ => false
    else match bN.statements[k]? with
      | some st =>
        if is.isEmpty && haltTerm tm && k == (carried bN tm).length then
          -- the last statement does not return
          heapHaltOk C.P C.r a F st tm || blkTermOk C.P C.U C.r [] (endSh n bN u tm a)
        else match is.take len with
          | [i] =>
            if noCall i then
              match tm, is with
              | .base (.br _ _ d), [_] => match C.f.block? d with
                | some bU => match splitCheckedOk C.P C.b C.r ⟨u, [], [], tm⟩ d a st i, factsStep C.U.structs F i with
                  | some (_, a'), some F' =>
                    bU.phis.isEmpty && bU.id == d && walk C sp fuel n bN (k + 1) d bU.term bU.body a' F' τ
                  | _, _ => match segOk C a F τ st [i] with
                    | some (a', F') => walk C sp fuel n bN (k + 1) u tm [] a' F' τ
                    | none => false
                | none => false
              | _, _ => match segOk C a F τ st [i] with
                | some (a', F') => walk C sp fuel n bN (k + 1) u tm (is.drop len) a' F' τ
                | none => false
            else match callHOk C.P C.fns C.specs C.budget C.b C.r a F τ st i with
              | some (some (a', F')) => walk C sp fuel n bN (k + 1) u tm (is.drop len) a' F' τ
              | some none => true
              | none => false
          | seg => match segOk C a F τ st seg with
            | some (a', F') => walk C sp fuel n bN (k + 1) u tm (is.drop len) a' F' τ
            | none => match lentOk C a F bN k tm is with
              | some (a', F', d', bU, is') => walk C sp fuel n bN (k + 4) d' bU.term is' a' F' []
              | none => false
      | none =>
        is.isEmpty && k == (carried bN tm).length &&
        let bs := endSh n bN u tm a
        let blks := (succsOf bN tm).filterMap fun (t, d) => targetOf C a t d
        blkTermOk C.P C.U C.r blks bs &&
        match tm with
        | .base (.ret vs) => retOk sp a F vs.head?
        | _ => blks.all fun bt => blockPhisOk C.b C.r bt.n bt.u bt.blkN bt.bU bt.base &&
          (deadEdge F tm bt.u || match phiFacts F u bt.bU.phis F.vals with
            | some vals => walk C sp fuel bt.n bt.blkN 0 bt.u bt.bU.term bt.bU.body bt.base { F with vals } τ
            | none => false)

/-! ## A function -/

/-- A record read for the heap tier alone, as one of a body. -/
def FnRec.asBody (r : FnRec) : FnRec := match r.origin with
  | .heap f ps u => { r with origin := .body f ps u }
  | _ => r

/-- The references a body makes to its roots, each with the root. -/
def rootRefs (b : Body) : List (ValueId × RootId) :=
  b.blocks.toList.flatMap fun blk => blk.statements.toList.filterMap fun st => match st with
    | ⟨_, .define v (.makeView ⟨.root k, ⟨[]⟩, _⟩ _)⟩ | ⟨_, .define v (.borrow ⟨.root k, ⟨[]⟩, _⟩ _ _)⟩ => some (v, k)
    | _ => none

/-- The plan before the prologue: no root held in an object yet, and a reference to one that will be, which the plan
    does not record, held as the object. -/
def FnRec.atEntry (r : FnRec) (b : Body) : FnRec :=
  { r with
    roots := r.roots.map fun (k, src) => match src with
      | .obj _ => (k, .ssa)
      | _ => (k, src)
    values := ((rootRefs b).filterMap fun (v, k) => match r.val v, r.root k with
      | none, some (.obj u) => some (v, .value u)
      | _, _ => none) ++ r.values }

/-- What a walk starts from: the plan, the checker's state, the facts, the classes of the objects known, and the objects
    made for no root. -/
structure ProSt where
  r : FnRec
  a : Abs
  F : AbsU
  τ : List (Nat × Class)
  dead : List Nat := []

/-- No input of the body is put in root `k`. -/
def noInput (b : Body) (k : RootId) : Bool := b.inputs.toList.all fun q => match q.target with
  | .root k' => k' != k
  | _ => true

/-- The `obj.alloc` of the prologue that makes `u`, for the root `pro` says it holds, if any. -/
def proStep (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (pro : List (Nat × Nat))
    (x : ProSt) (i : HStmt) : Option ProSt :=
  match i.dsts, i.inst, (stepU structs x.F i).map (·.1) with
  | [(u, _)], .objAlloc ty, some F' => match pro.find? (·.2 == u) with
    | some (k, _) => match b.roots[k]? with
      | some info => match info.kind, classOf P info.ty with
        | .localSlot _, some c =>
          if u ∉ x.a.dU ∧ x.r.root k = some .ssa ∧ c.flat = true ∧
              tyMatchesClass structs Fe.Sonatina.H.sizeFuel ty c = true ∧ noInput b k = true then
            some {
              r := { x.r with roots := (k, .obj u) :: x.r.roots }
              a := { x.a with
                dU := u :: x.a.dU
                slots := { x.a.slots with slots := (k, .var u, .obj c) :: x.a.slots.slots } }
              F := F'
              τ := (x.F.blks.length, c) :: x.τ
              dead := x.dead }
          else none
        | _, _ => none
      | none => none
    | none =>
      if u ∉ x.a.dU then
        some { x with a := { x.a with dU := u :: x.a.dU }, F := F', dead := x.F.blks.length :: x.dead }
      else none
  | _, _, _ => none

/-- A variant holds of its function if those its calls use hold of theirs. -/
def specWalkOk (P : Program) (U : HModule) (fns : List FnRec) (specs : List HSpec) (sp : HSpec) : Bool :=
  match recOf fns sp.symbol, U.func? sp.symbol with
  | some r, some f =>
    match r.func?.bind (P.funcs[·]?) with
    | some func => match func.body? with
      | some b =>
        let r₀ := r.atEntry b
        match f.blocks.head?, b.blocks[b.entry]? with
        | some pro, some bN => match pro.term with
          | .base (.jump d) => match f.block? d, pro.body.foldlM (proStep U.structs P b r.prologue) ⟨r₀,
              entryAbsB true P b r₀ f.params, ⟨(f.params.map (·.1)).zip sp.args, sp.pre⟩, specTau r sp.args, []⟩ with
            | some bU, some x =>
              entryOk P b r₀ f.params && helpersOk f x.r.helpers && pro.phis.isEmpty && bU.phis.isEmpty &&
                bU.id == d && bN.params.isEmpty &&
                walk ⟨P, U, fns, specs, sp.budget, b, x.r, f, x.dead⟩ sp
                  ((b.blocks.toList.map (·.statements.size)).sum + 2 * b.blocks.size + f.blocks.length + 2)
                  b.entry bN 0 d bU.term bU.body x.a x.F x.τ
            | _, _ => false
          | _ => false
        | _, _ => false
      | none => false
    | none => false
  | _, _ => false

/-- Each variant holds if those before it do. -/
def specsWalkOk (P : Program) (U : HModule) (fns : List FnRec) : List HSpec → List HSpec → Bool
  | _, [] => true
  | done, sp :: specs => specWalkOk P U fns done sp && specsWalkOk P U fns (sp :: done) specs

/-- **The heap tier's check of a function**: the variants its calls use, found from U alone, each walked beside its
    body, and its own with nothing known of its arguments. -/
def heapFuncOk (P : Program) (U : HModule) (B : Budgets) (fns : List FnRec) (r : FnRec) : Bool :=
  match U.func? r.symbol with
  | some f =>
    let args := f.params.map fun _ => AVal.top
    let (res, st) := computeU U r.symbol args []
    match res, findSpec st.specs r.symbol args [] with
    | .ok _, some sp =>
      !B.isEmpty && ((r.func?.bind (P.funcs[·]?)).bind (·.body?)).isSome && decide (sp.budget ≤ budgetOf B r.symbol) &&
        sp.args.all (·.same .top) && sp.pre.isEmpty && r.ret.cellFree &&
        specsWalkOk P U (r :: fns.map FnRec.asBody) [] st.specs
    | _, _ => false
  | none => false

theorem heapFuncOk_body {P : Program} {U : HModule} {B : Budgets} {fns : List FnRec} {r : FnRec}
    (h : heapFuncOk P U B fns r = true) : ∃ f func owner proj dimpl res body,
      r.func? = some f ∧ P.funcs[f]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  unfold heapFuncOk at h
  split at h
  swap; · cases h
  dsimp only at h
  split at h
  swap; · cases h
  simp only [Bool.and_eq_true, Option.isSome_iff_exists, Option.bind_eq_some_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨-, b, func, ⟨f, hf, hfunc⟩, hb⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hb
  exact ⟨f, func, owner, proj, dimpl, res, b, hf, hfunc, hk⟩

end Fe.Link2
