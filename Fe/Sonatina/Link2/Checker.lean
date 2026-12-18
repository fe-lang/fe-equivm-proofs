import Fe.Sonatina.Link2.HeapWalk

/-!
# The checker of one U function

`checkFnB` accepts a function read statement by statement (`shapeOfB`, `Link2/FuncCheck.lean`), a library function
recognized whole (`libFuncOk`, `Link2/LibFunc.lean`), or a function the heap tier walks (`heapFuncOk`,
`Link2/HeapWalk.lean`): `checkFnB_cases`.  `checkFnsB` asks it of each record of a set, under the budgets
`computeBudgets` finds.  What an accepted function's runs must give is `FuncMotive`, the motive of the induction of
`FuncSim.lean`, with the form a call of one takes (`calleeRetB`, `calleeHaltB`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection stepInst stepTerm bindVals evalOp IRes TRes
  ExecBody ExecBlocks ExecFunc BOut FOut)

/-- Functions of `U` guaranteed to spend `0` heap on any returning run (computed purely syntactically from `U`,
    empty when `B` is empty). -/
def zeroRetSyms (B : Budgets) (U : HModule) : List String :=
  if B.isEmpty then [] else pureRetSyms U

/-- Side-condition on a non-`shapeOfB` checker when `r.symbol ∈ zr`: it must have budget `0` or no
    `.ret` terminator (`noRetU`, e.g. `revert_error`, `return_value_dyn`). -/
def specialZeroRetOkZ (zr : List String) (B : Budgets) (U : HModule) (r : FnRec) : Bool :=
  !zr.contains r.symbol || budgetOf B r.symbol == 0 ||
    match U.func? r.symbol with | some f => noRetU f | none => false

def specialZeroRetOk (B : Budgets) (U : HModule) (r : FnRec) : Bool :=
  specialZeroRetOkZ (zeroRetSyms B U) B U r

theorem specialZeroRetOk_spec {B : Budgets} {U : HModule} {r : FnRec} {f : HFunc}
    (hok : specialZeroRetOk B U r = true) (hz : (zeroRetSyms B U).contains r.symbol = true)
    (hf : U.func? r.symbol = some f) :
    budgetOf B r.symbol = 0 ∨ noRetU f = true := by
  unfold specialZeroRetOk specialZeroRetOkZ at hok
  simp only [hz, Bool.not_true, Bool.false_or, hf, Bool.or_eq_true, beq_iff_eq] at hok
  exact hok

theorem execBlocks_noRet {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {prev : Option Nat} {id : Nat}
    {hs : Fe.Sonatina.H.State} {o : FOut} (hnr : noRetU f = true) (h : ExecBlocks S I f env prev id hs o) :
    ∀ vals hs', o ≠ .ret vals hs' :=
  ExecBlocks.rec
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun f' _ _ _ _ o' _ => noRetU f' = true → ∀ vals hs', o' ≠ .ret vals hs')
    (motive_3 := fun _ _ _ _ _ => True)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial) (by intros; trivial) (by intros; trivial)
    (by intros; trivial) (by intros; trivial)
    (by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihr hnr'; exact ihr hnr')
    (by
      intro _ _ _ _ _ _ _ _ _ _ hb _ _ ht _ hnr' vals hs' _
      have hblk := List.all_eq_true.mp hnr' _ (List.mem_of_find?_eq_some hb)
      obtain ⟨ops, hterm⟩ := stepTerm_ret ht
      simp [isRetTerm, hterm] at hblk)
    (by intros; nofun)
    (by intros; nofun)
    (by intros; trivial)
    h hnr

/-- Budgeted per-function checker: accepts a regular body (`shapeOfB`), a library function recognized whole
    (`libFuncOk`), a delegating `SolSlot::write<T>` (`solSlotWriteRecOk`), or a function the heap tier walks
    (`heapFuncOk`).  A record of `Origin.heap` is none of them. -/
def checkFnBZ (B : Budgets) (P : Program) (U : HModule) (fns : List FnRec) (zr : List String) (r : FnRec) : Bool :=
  (shapeOfB B P U fns r zr).isSome ||
    (specialZeroRetOkZ zr B U r &&
      (mappingSlotOk P U B r || eventEmitRecOk P U B r ||
        SendValue.sendValueOk P U B r || RevertError.revertErrorOk P U B r ||
        DynString.dynStringStoreRecOk B P U r || DynString.dynStringLoadRecOk B P U r ||
        DynString.returnValueDynRecOk B P U r || BytesByteAt.bytesByteAtRecOk P U r ||
        BytesDecode.bytesDecodeRecOk B P U r || SolSlotWrite.solSlotWriteRecOk B P U fns r ||
        heapFuncOk P U B fns r))

def checkFnB (B : Budgets) (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Bool :=
  checkFnBZ B P U fns (zeroRetSyms B U) r

/-- Budgeted checker over a set of records: each accepted under `B`, but for those of `Origin.heap`, which say nothing
    by themselves: the heap tier reads them with the functions that call them. -/
def checkFnsB (B : Budgets) (P : Program) (U : HModule) (fs : List FnRec) : Bool :=
  let zr := zeroRetSyms B U
  fs.all fun r => r.isHeap || checkFnBZ B P U fs zr r

theorem checkFnB_of_checkFnsB {B : Budgets} {P : Program} {U : HModule} {fs : List FnRec} {r : FnRec}
    (hc : checkFnsB B P U fs = true) (hr : r ∈ fs) (hh : r.isHeap = false) : checkFnB B P U fs r = true := by
  simpa [checkFnsB, checkFnB, hh] using List.all_eq_true.mp hc r hr

/-- The per-function checker at zero budget: the plan `r` of a U function of `U` against `P`, the records of its
    callees in `fns`. -/
def checkFn (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : Bool := (shapeOf P U fns r).isSome

/-- The checker over a set of records at zero budget: each accepted, its callees' records in the set. -/
def checkFns (P : Program) (U : HModule) (fs : List FnRec) : Bool := fs.all (checkFn P U fs)

/-- The U functions the function `g` of `U` calls. -/
def callsOf (U : HModule) (g : String) : List String :=
  match U.func? g with
  | some f => f.blocks.flatMap fun blk => blk.body.filterMap fun st => match st.inst with
    | .base (.call h _) => some h
    | _ => none
  | none => []

/-- The blocks of `f` reached from those of `todo`, after those of `acc`, a branch on an immediate taken to its one
    side, in at most the given number of steps. -/
def liveReach (f : HFunc) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, todo, acc =>
    let next := todo.flatMap fun u => match f.block? u with
      | some b => match b.term with
        | .base (.br (.imm _ x) nz z) => [if x != 0 then nz else z]
        | tm => tm.succs
      | none => []
    let new := next.eraseDups.filter (!acc.contains ·)
    if new.isEmpty then acc else liveReach f n new (acc ++ new)

/-- The U functions the function `g` of `U` calls in blocks a run can reach. -/
def liveCallsOf (U : HModule) (g : String) : List String :=
  match U.func? g with
  | some f =>
    let start := (f.blocks.head?.map (·.id)).toList
    let live := liveReach f f.blocks.length start start
    f.blocks.flatMap fun blk => if live.contains blk.id then blk.body.filterMap fun st => match st.inst with
      | .base (.call h _) => some h
      | _ => none
    else []
  | none => []

/-- The functions of `heap`, those of the records read for the heap tier alone, that `r` calls in blocks a run
    can reach. -/
def heapCalls (U : HModule) (heap : List String) (r : FnRec) : List String :=
  if (callsOf U r.symbol).any heap.contains then (liveCallsOf U r.symbol).filter heap.contains else []

/-- The U functions whose records the checker reads with `r`'s: those it calls, but of `heap` only what a run can
    reach. -/
def callsFor (U : HModule) (heap : List String) (r : FnRec) : List String :=
  let cs := callsOf U r.symbol
  if cs.any heap.contains then cs.filter (!heap.contains ·) ++ heapCalls U heap r else cs

/-- The functions read for the heap tier alone. -/
def heapSyms (fns : List FnRec) : List String := (fns.filter (·.isHeap)).map (·.symbol)

/-- The records of `fns` reachable from the U functions `todo` through U's calls, after those of `acc`, layer by layer,
    each once, in at most the given number of layers. -/
def recsReach (U : HModule) (fns : List FnRec) : Nat → List String → List FnRec → List FnRec
  | 0, _, acc => acc
  | n + 1, todo, acc =>
    let new := (todo.eraseDups.filterMap fun g => fns.find? (·.symbol == g)).filter fun r =>
      !acc.any (·.symbol == r.symbol)
    if new.isEmpty then acc else recsReach U fns n (new.flatMap (callsFor U (heapSyms fns))) (acc ++ new)

/-- The records the checker reads with `r`: `r`, then the records of `fns` its calls reach. -/
def closure (U : HModule) (fns : List FnRec) (r : FnRec) : List FnRec :=
  recsReach U fns (fns.length + 1) (callsFor U (heapSyms fns) r) [r]

theorem mem_recsReach {U : HModule} {fns : List FnRec} {r : FnRec} :
    ∀ {n : Nat} {todo : List String} {acc : List FnRec}, r ∈ acc → r ∈ recsReach U fns n todo acc
  | 0, _, _, h => h
  | n + 1, todo, acc, h => by
    simp only [recsReach]
    split
    · exact h
    · exact mem_recsReach (List.mem_append_left _ h)

theorem mem_closure (U : HModule) (fns : List FnRec) (r : FnRec) : r ∈ closure U fns r :=
  mem_recsReach List.mem_cons_self

/-- Callees of `r` whose `FnRec`s must be checked in `fns`:
    - empty for whole-function folded library functions (`libFuncOk` with max budget),
    - `SolSlotWrite.solSlotWriteCallees U r.symbol` for `SolSlot::write<T>` (skipping `SolWord::set`),
    - `callsFor U heap r` for all other functions. -/
def closureCalls (P : Program) (U : HModule) (heap : List String) (r : FnRec) : List String :=
  if mappingSlotOk P U [(r.symbol, 64)] r ||
     eventEmitRecOk P U [(r.symbol, 32)] r ||
     SendValue.sendValueOk P U [(r.symbol, 32)] r ||
     RevertError.revertErrorOk P U [(r.symbol, 64)] r ||
     DynString.dynStringStoreRecOk [(r.symbol, 64)] P U r ||
     DynString.dynStringLoadRecOk [(r.symbol, 2 ^ 64)] P U r ||
     DynString.returnValueDynRecOk [(r.symbol, 2 ^ 64)] P U r ||
     BytesByteAt.bytesByteAtRecOk P U r ||
     BytesDecode.bytesDecodeRecOk [(r.symbol, 2 ^ 64)] P U r then
    []
  else
    let ssw := SolSlotWrite.solSlotWriteCallees U r.symbol
    if !ssw.isEmpty && (match r.params, r.ret with
      | [⟨.param 0, .stateRef .storage⟩, ⟨.param 1, .word 256 false⟩, ⟨.param 2, .word _ false⟩], .erased => true
      | _, _ => false) then ssw
    else callsFor U heap r

/-- Program-aware reachable closure: does not descend into internal helpers of folded whole-function recognizers. -/
def recsReachP (P : Program) (U : HModule) (fns : List FnRec) : Nat → List String → List FnRec → List FnRec
  | 0, _, acc => acc
  | n + 1, todo, acc =>
    let new := (todo.eraseDups.filterMap fun g => fns.find? (·.symbol == g)).filter fun r =>
      !acc.any (·.symbol == r.symbol)
    if new.isEmpty then acc
    else recsReachP P U fns n (new.flatMap (closureCalls P U (heapSyms fns))) (acc ++ new)

def closureP (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : List FnRec :=
  recsReachP P U fns (fns.length + 1) (closureCalls P U (heapSyms fns) r) [r]

theorem mem_recsReachP {P : Program} {U : HModule} {fns : List FnRec} {r : FnRec} :
    ∀ {n : Nat} {todo : List String} {acc : List FnRec}, r ∈ acc → r ∈ recsReachP P U fns n todo acc
  | 0, _, _, h => h
  | n + 1, todo, acc, h => by
    simp only [recsReachP]
    split
    · exact h
    · exact mem_recsReachP (List.mem_append_left _ h)

theorem mem_closureP (P : Program) (U : HModule) (fns : List FnRec) (r : FnRec) : r ∈ closureP P U fns r :=
  mem_recsReachP List.mem_cons_self

/-- Maximum aligned heap allocation across any `fail (.assert (some msg))` revert blocks in `r`. -/
def assertMsgMaxBudget (P : Program) (U : HModule) (r : FnRec) : Nat :=
  match U.func? r.symbol, r.func?.bind (P.funcs[·]?) |>.bind (·.body?) with
  | some f, some body =>
    r.blocks.foldl (fun acc (n, us) =>
      match us, body.blocks[n]? with
      | [u], some blkN =>
        match blkN.terminator, f.block? u with
        | .fail (.assert (some msg)), some bU =>
          match assertMsgBlockOk msg bU with
          | some allocLen => max acc (Fe.Sonatina.H.align32 allocLen)
          | none => acc
        | _, _ => acc
      | _, _ => acc) 0
  | _, _ => 0

/-- The budget of a function of the heap tier, by its variants: one that can come to a call of a function of `heap`,
    which no other check takes. -/
def heapBudget? (U : HModule) (heap : List String) (r : FnRec) : Option Nat :=
  if !r.isHeap && !(heapCalls U heap r).isEmpty then
    match U.func? r.symbol with
    | some f => match (computeU U r.symbol (f.params.map fun _ => .top) []).1 with
      | .ok sp => some sp.budget
      | .error _ => none
    | none => none
  else none

def computeBudgets (P : Program) (U : HModule) (fns : List FnRec) : Budgets :=
  let msSyms : List String := (fns.filter fun r => mappingSlotOk P U [(r.symbol, 64)] r).map (·.symbol)
  let evSyms : List String := (fns.filter fun r => eventEmitRecOk P U [(r.symbol, 32)] r).map (·.symbol)
  let svSyms : List String := (fns.filter fun r => SendValue.sendValueOk P U [(r.symbol, 32)] r).map (·.symbol)
  let reSyms : List String := (fns.filter fun r => RevertError.revertErrorOk P U [(r.symbol, 64)] r).map (·.symbol)
  let dsStoreSyms : List String := (fns.filter fun r => DynString.dynStringStoreRecOk [(r.symbol, 64)] P U r).map (·.symbol)
  let dsLoadSyms : List String := (fns.filter fun r => DynString.dynStringLoadRecOk [(r.symbol, 2 ^ 64)] P U r).map (·.symbol)
  let dsRetSyms : List String := (fns.filter fun r => DynString.returnValueDynRecOk [(r.symbol, 2 ^ 64)] P U r).map (·.symbol)
  let bytesByteAtSyms : List String := (fns.filter fun r => BytesByteAt.bytesByteAtRecOk P U r).map (·.symbol)
  let bytesDecodeSyms : List String := (fns.filter fun r => BytesDecode.bytesDecodeRecOk [(r.symbol, 2 ^ 64)] P U r).map (·.symbol)
  let heap := heapSyms fns
  let heapMap : List (String × Nat) := (fns.filter fun r => !(msSyms.contains r.symbol || evSyms.contains r.symbol ||
    svSyms.contains r.symbol || reSyms.contains r.symbol || dsStoreSyms.contains r.symbol ||
    dsLoadSyms.contains r.symbol || dsRetSyms.contains r.symbol ||
    bytesByteAtSyms.contains r.symbol || bytesDecodeSyms.contains r.symbol)).filterMap fun r =>
      (heapBudget? U heap r).map (r.symbol, ·)
  let assertMap : List (String × Nat) := fns.map fun r => (r.symbol, assertMsgMaxBudget P U r + DynString.dynStringLitBudget P r)
  let assertOf (sym : String) : Nat := (assertMap.lookup sym).getD 0
  let init : Budgets := fns.map fun r =>
    (r.symbol,
      if dsLoadSyms.contains r.symbol || dsRetSyms.contains r.symbol || bytesDecodeSyms.contains r.symbol then 2 ^ 64
      else if msSyms.contains r.symbol || reSyms.contains r.symbol || dsStoreSyms.contains r.symbol then 64
      else if evSyms.contains r.symbol || svSyms.contains r.symbol then 32
      else (heapMap.lookup r.symbol).getD (assertOf r.symbol))
  let callMap : List (String × List String) := fns.map fun r =>
    (r.symbol, callsOf U r.symbol ++ SolSlotWrite.solSlotWriteCallees U r.symbol)
  let step (B : Budgets) : Budgets :=
    callMap.map fun (sym, cs) =>
      if dsLoadSyms.contains sym || dsRetSyms.contains sym || bytesDecodeSyms.contains sym then (sym, 2 ^ 64)
      else if msSyms.contains sym || reSyms.contains sym || dsStoreSyms.contains sym then (sym, 64)
      else if evSyms.contains sym || svSyms.contains sym then (sym, 32)
      else match heapMap.lookup sym with
        | some n => (sym, n)
        | none =>
          let sum := cs.foldl (fun acc g => min Fe.Sonatina.H.heapBudget (acc + budgetOf B g)) (assertOf sym)
          (sym, max (budgetOf B sym) sum)
  (List.range (fns.length + 1)).foldl (fun B _ => step B) init

/-- What `checkFnB` accepts: a function read statement by statement, a library function recognized whole,
    a delegating `SolSlot::write<T>`, or a function the heap tier walks. -/
theorem checkFnB_cases {B : Budgets} {P : Program} {U : HModule} {fns : List FnRec} {r : FnRec}
    (h : checkFnB B P U fns r = true) :
    (∃ sh, shapeOfB B P U fns r (zeroRetSyms B U) = some sh) ∨
      (specialZeroRetOk B U r = true ∧
        (libFuncOk P U B r = true ∨ SolSlotWrite.solSlotWriteRecOk B P U fns r = true ∨
          heapFuncOk P U B fns r = true)) := by
  unfold checkFnB checkFnBZ at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Option.isSome_iff_exists] at h
  rcases h with h | ⟨hsp, (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h⟩
  · exact .inl h
  · exact .inr ⟨hsp, .inl (by simp [libFuncOk, h])⟩
  · exact .inr ⟨hsp, .inl (by simp [libFuncOk, h])⟩
  · exact .inr ⟨hsp, .inl (by simp [libFuncOk, h])⟩
  · exact .inr ⟨hsp, .inl (by simp [libFuncOk, h])⟩
  · exact .inr ⟨hsp, .inl (by simp [libFuncOk, h])⟩
  · exact .inr ⟨hsp, .inl (by simp [libFuncOk, h])⟩
  · exact .inr ⟨hsp, .inl (by simp [libFuncOk, h])⟩
  · exact .inr ⟨hsp, .inl (by simp [libFuncOk, h])⟩
  · exact .inr ⟨hsp, .inl (by simp [libFuncOk, h])⟩
  · exact .inr ⟨hsp, .inr (.inl h)⟩
  · exact .inr ⟨hsp, .inr (.inr h)⟩

theorem checkFnB_body {B : Budgets} {P : Program} {U : HModule} {fns : List FnRec} {r : FnRec}
    (h : checkFnB B P U fns r = true) :
    ∃ f func owner proj dimpl res body,
      r.func? = some f ∧ P.funcs[f]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  rcases checkFnB_cases h with ⟨sh, hsh⟩ | ⟨-, hlib | hssw | hheap⟩
  · have F := shapeFacts hsh
    obtain ⟨func, hfunc, hbody⟩ := F.body
    obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hbody
    exact ⟨sh.fid, func, owner, proj, dimpl, res, sh.body, F.fid, hfunc, hk⟩
  · exact libFuncOk_body hlib
  · exact SolSlotWrite.solSlotWriteRecOk_body hssw
  · exact heapFuncOk_body hheap

/-! ## What a run of an accepted function gives -/

/-- Like `FuncPost`, also guaranteeing `G'.spent ≤ G.spent` on return when `r ∈ fns` and `r.symbol ∈ zeroRet`. -/
def FuncPostZ (zeroRet : List String) (B : Budgets) (P : Program) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (r : FnRec) (fid : FuncId) (args : Array Value)
    (effects : Array (Nat × Ref)) (rest : List Frame) (G : W) (s : InterpState) (w : World) (o : FOut) : Prop :=
  (∀ vals hs', o = .ret vals hs' →
    ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
      (zeroRet.contains r.symbol = true → G'.spent ≤ G.spent) ∧ CellsKeep s.cells.size s s' G G' ∧
      ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
      ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
  (∀ out, o = .halt out → QuietB rest →
    ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧ OutMatches out e)

/-- What a run of an accepted function from its entry gives the spec: the motive of `ExecFunc`. -/
def FuncMotive (B : Budgets) (P : Program) (S : HSection) (fns : List FnRec) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (g : String) (vs : List Fe.Sonatina.H.Val)
    (hs : Fe.Sonatina.H.State) (o : FOut) : Prop :=
  ∀ (r : FnRec) (fid : FuncId) (G : W) (s : InterpState) (w : World) (args : Array Value) (effects : Array (Nat × Ref))
    (rest : List Frame),
    checkFnB B P S.module fns r = true → r.func? = some fid → g = r.symbol →
    (budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget) →
    ArgsRelB G s r args effects vs → (!B.isEmpty = true → ErasedCapsRel P r args) → StRel G s w hs →
    FuncPostZ (zeroRetSyms B S.module) B P regionLen creations I r fid args effects rest G s w o

variable {P : Program} {fns : List FnRec} {regionLen : Nat} {creations : List (String × ByteArray)}
  {I : ExecutionEnv}

/-- A callee's return with the zero-return-spend guarantee: what `call_soundBZ` needs. -/
theorem calleeRetBZ {B : Budgets} {S : HSection} {g : String} {vs vals : List Fe.Sonatina.H.Val}
    {hs hs' : Fe.Sonatina.H.State} {G : W} {s : InterpState} {w : World} {allowCap : Bool}
    (hallow : !B.isEmpty = true → allowCap = true)
    (hall : checkFnsB B P S.module fns = true)
    (ih : FuncMotive B P S fns regionLen creations I g vs hs (.ret vals hs')) (hrel : StRel G s w hs)
    (hbd : budgetOf B g > 0 → G.req0 + G.spent + budgetOf B g < Fe.Sonatina.H.heapBudget) :
    CalleeRetQ (fun G' => (zeroRetSyms B S.module).contains g = true → G'.spent ≤ G.spent)
      B P (specHost regionLen creations) I fns g vs G s w vals hs' allowCap := by
  intro r' hrec
  have hmem := recOf_mem hrec
  have hck := checkFnB_of_checkFnsB hall hmem (recOf_isHeap hrec)
  have hsym := recOf_symbol hrec
  obtain ⟨fid, func, owner, proj, dimpl, res, body, hfid, hfunc, hk⟩ := checkFnB_body hck
  refine ⟨fid, func, owner, proj, dimpl, res, body, hfid, hfunc, hk, fun argv effects rest hargs hec => ?_⟩
  obtain ⟨G', v, s', w', h1, h2, hzr, h3, h4, h5, h6⟩ :=
    (ih r' fid G s w argv effects rest hck hfid hsym.symm (by rw [hsym]; exact hbd) hargs
      (fun hne => hec (hallow hne)) hrel).1 vals hs' rfl
  rw [hsym] at h2 hzr
  exact ⟨G', v, s', w', h1, h2, h3, h4, h5, h6, hzr⟩

/-- A callee's return, by the induction's hypothesis for its run: what `call_soundB` & `HeadStateWalk.stepCall` need. -/
theorem calleeRetB {B : Budgets} {S : HSection} {g : String} {vs vals : List Fe.Sonatina.H.Val}
    {hs hs' : Fe.Sonatina.H.State} {G : W} {s : InterpState} {w : World} {allowCap : Bool}
    (hallow : !B.isEmpty = true → allowCap = true)
    (hall : checkFnsB B P S.module fns = true)
    (ih : FuncMotive B P S fns regionLen creations I g vs hs (.ret vals hs')) (hrel : StRel G s w hs)
    (hbd : budgetOf B g > 0 → G.req0 + G.spent + budgetOf B g < Fe.Sonatina.H.heapBudget) :
    CalleeRetB B P (specHost regionLen creations) I fns g vs G s w vals hs' allowCap := by
  intro r' hrec
  obtain ⟨fid, func, owner, proj, dimpl, res, body, hfid, hfunc, hk, hrun⟩ :=
    calleeRetBZ hallow hall ih hrel hbd r' hrec
  refine ⟨fid, func, owner, proj, dimpl, res, body, hfid, hfunc, hk, fun argv effects rest hargs hec => ?_⟩
  obtain ⟨G', v, s', w', h1, h2, h3, h4, h5, h6, -⟩ := hrun argv effects rest hargs hec
  exact ⟨G', v, s', w', h1, h2, h3, h4, h5, h6⟩

/-- A callee's halt, by the induction's hypothesis for its run (`CalleeHaltB`). -/
theorem calleeHaltB {B : Budgets} {S : HSection} {g : String} {vs : List Fe.Sonatina.H.Val}
    {hs : Fe.Sonatina.H.State} {o : Fe.Sonatina.H.Outcome} {G : W} {s : InterpState} {w : World} {allowCap : Bool}
    (hallow : !B.isEmpty = true → allowCap = true)
    (hall : checkFnsB B P S.module fns = true)
    (ih : FuncMotive B P S fns regionLen creations I g vs hs (.halt o)) (hrel : StRel G s w hs)
    (hbd : budgetOf B g > 0 → G.req0 + G.spent + budgetOf B g < Fe.Sonatina.H.heapBudget) :
    CalleeHaltB P (specHost regionLen creations) I fns g vs G s w o allowCap := by
  intro r' hrec
  have hck := checkFnB_of_checkFnsB hall (recOf_mem hrec) (recOf_isHeap hrec)
  have hsym := recOf_symbol hrec
  obtain ⟨fid, func, owner, proj, dimpl, res, body, hfid, hfunc, hk⟩ := checkFnB_body hck
  exact ⟨fid, func, owner, proj, dimpl, res, body, hfid, hfunc, hk, fun argv effects rest hargs hec hq =>
    (ih r' fid G s w argv effects rest hck hfid hsym.symm (by rw [hsym]; exact hbd) hargs
      (fun hne => hec (hallow hne)) hrel).2 o rfl hq⟩

end Fe.Link2
