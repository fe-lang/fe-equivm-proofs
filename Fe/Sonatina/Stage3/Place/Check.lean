import Fe.Sonatina.SpillLink
import Fe.Sonatina.Stage3.Place.Analysis

/-!
# The S14 check: rule set S and the translation (design §5.2)

`Place.check src low efp rec` accepts the lowering of section `src` (H dialect, the sidecar's
`source_ir`) to the module `low` (the lowered machine IR, link 4's start), whose run stores the
entry free pointer `efp` at `0x40` first (`Sidecar.runSectionWith`), under the placement record
`rec`.  `diagnose` names the first rule that fails.

The rules, in the order `diagnose` tries them (PLAN §3):

- **S1** no dynamic or lazy frame, call preserves or dynamic stack pointer clamp; if the section
  has a heap site, an entry free pointer `e ≥ 0x60`, and no `alloca` range meets `[0x40, 0x60)`.
- **S2** `alloca`s with a location; heap mallocs, bumping or transient (S10a), at an exact base
  (rule E) or not; fixed mallocs, a terminal one a buffer (S6), another (`program`,
  `private_static`, `exact_entry`) a block with a range (rule F); no free-pointer restore.
- **F** a fixed block that is not a terminal buffer has the range `[base, base + n)` of its bytes (a
  constant size) or `[base, 2^256)`; with a heap it ends at or below the entry free pointer, or the
  section has no malloc that bumps it (S4: then there is no heap block for it to meet).  It is an origin site like an `alloca`
  (S3, S7, S8), and its range is in its function's footprint.
- **E** an exact-base heap malloc lies in the section entry function, at a point where the free
  pointer still holds the entry value: no malloc that bumps it and no call to a function outside
  the summary has run since the entry (the summary: the functions all of whose returns end with
  the free pointer where the call found it, by the same analysis from their own starts).
- **S4** every `alloca` range ends at or below `e` when the section has a heap site.
- **S5** `e`, every `min_base`, fixed base and `alloca` end below `2 ^ 32`.
- **translation** (`funcLower`), for every source function against the machine function of its
  name.
- **liveness** certificate (`liveOk`), and no machine value a statement defines is the image of
  a source value live across it (`clobberOk`).
- **S3** origins certificate and flags; no value with origins is stored as data or returned.
- **S6** terminal fixed buffers: everything reachable after the site is pure, stores through
  the buffer, or halts with a payload in it, with none, or by a memory-free terminal
  (`evm_return_code`, `evm_revert_word`, which read no memory).
- **S7** footprints certificate; A1 at each `alloca` and heap malloc, A2 at each call (PLAN
  §3).  A heap malloc's range is the heap region from `heapLo`, which is in the footprint of every
  function that allocates in the heap: a transient block (S10a) is dropped by the next heap
  allocation, so no value live across one points into it (A1), nor across a call to a
  function that allocates (A2).
- **S8** when an `alloca` or fixed buffer is at address 0: derived certificate, no derived
  value observed.
- **entry**: the section entry is a source function without parameters.

Before the rules, the record's hints are checked (`hintsOk`): its functions are the source
module's, in order; each one's machine function is the first of its name in the lowered module;
each call's callee is the first source function of its name.  After that the check names
functions by place, never by comparing names again: comparing names is what costs the most when
the kernel runs the check.

S9 (spill reserves, `ruleS9`) is checked after S5: the lowered machine IR has no spills, but the
simulation is against `ExecSp`, whose runs may write the reserves between statements.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-- Each function of the section with its place and its record. -/
def placed (src : HSection) (r : Record) : List (Nat × HFunc × FuncRec) :=
  src.module.funcs.zipIdx.map fun (f, k) => (k, f, (r.funcs[k]?).getD { name := f.name })

/-- The `k`-th of a list of functions is the first of its name. -/
def firstOf {α : Type} (name : α → String) (l : List α) (k : Nat) (n : String) : Bool :=
  match l[k]? with
  | some x => name x == n && (l.take k).all fun y => name y != n
  | none => false

/-- The record's hints: its functions are the source module's in order, by name; each one's
    machine function (`mfunc`) is the first of its name in `low`; each call's callee (`calls`) is
    the first source function of its name, once per callee place used. -/
def hintsOk (src : HSection) (low : Module) (r : Record) : Bool :=
  let fs := src.module.funcs
  r.funcs.length == fs.length &&
  (r.funcs.zip fs).all (fun (fr, f) => fr.name == f.name && firstOf (·.name) low.funcs fr.mfunc f.name) &&
  let used := (r.funcs.flatMap fun fr => fr.calls.flatten).dedupB
  used.all fun k => match fs[k]? with
    | some g => firstOf (·.name) fs k g.name
    | none => false

/-- No function of the section has a malloc that bumps the free pointer. -/
def noBump (P : List (Nat × HFunc × FuncRec)) : Bool := P.all fun (_, _, fr) => fr.noBumpAll

/-- The section has a heap malloc. -/
def hasHeap (P : List (Nat × HFunc × FuncRec)) : Bool :=
  P.any fun (_, f, fr) => fr.mallocs.any fun (x, m) =>
    (m matches .heap ..) && f.blocks.any fun b => b.body.any (·.defs == [x])

/-- Every source `alloca` has a record location and a range; every `evm_malloc` a placement of
    rule set S. -/
def sitesRecorded (src : HSection) (r : Record) (P : List (Nat × HFunc × FuncRec)) : Option String :=
  P.findSome? fun (_, f, fr) =>
    let R := rangesOf r fr src.module.structs f
    f.blocks.findSome? fun b => b.body.findSome? fun s => match s.inst, s.dsts with
      | .base (.alloca _), [(x, _)] =>
        if (R.find? x).isSome then none else some s!"S2: alloca v{x} of {f.name} has no location"
      | .base (.malloc _), [(x, _)] => match fr.mallocs.lookup x with
        | none => some s!"S2: evm_malloc v{x} of {f.name} has no placement"
        | some _ => none
      | _, _ => none

/-- Rule S1, on the record's frame facts and the entry free pointer; `rs` are the section's
    `alloca` ranges. -/
def ruleS1 (P : List (Nat × HFunc × FuncRec)) (rs : List Range) (efp : Option Nat) : Option String :=
  match P.find? fun (_, _, fr) =>
      fr.dynFrame || fr.lazyFrame || fr.callPreserves != 0 || fr.dynSpClamp with
  | some (_, f, _) => some s!"S1: {f.name} has a dynamic or lazy frame, call preserves or a stack clamp"
  | none =>
    if hasHeap P then
      match efp with
      | some e =>
        if e < 0x60 then some "S1: entry free pointer below 0x60"
        else if rs.all (disjoint (0x40, 0x60)) then none
        else some "S1: an alloca range meets the free-pointer slot [0x40, 0x60)"
      | none => some "S1: a heap malloc without an entry free pointer"
    else none

/-- Rule S2's function facts: no free-pointer restore; one placement per site (review 25,
    L1). -/
def ruleS2 (src : HSection) (r : Record) (P : List (Nat × HFunc × FuncRec)) : Option String :=
  match P.find? fun (_, _, fr) => fr.restoresFp with
  | some (_, f, _) => some s!"S2: {f.name} restores the free pointer"
  | none =>
    match P.find? fun (_, _, fr) =>
        !(distinct (fr.allocas.map (·.1)) && distinct (fr.mallocs.map (·.1))) with
    | some (_, f, _) => some s!"S2: a site of {f.name} has two placements"
    | none => sitesRecorded src r P

/-- Rules S4 and S5. -/
def ruleS45 (P : List (Nat × HFunc × FuncRec)) (rs fx : List Range) (efp : Option Nat) : Option String :=
  let bases := P.flatMap fun (_, _, fr) => fr.mallocs.map fun (_, m) => match m with
    | .heap b _ _ => b
    | .fixed b _ => b
  if hasHeap P && !(rs.all fun x => x.2 ≤ efp.getD 0) then
    some "S4: an alloca range ends above the heap floor"
  else if hasHeap P && !(fx.all fun x => x.2 ≤ efp.getD 0 || noBump P) then
    some "S4: a fixed block ends above the heap floor in a section that bumps"
  else if !(efp.all (· < 2 ^ 32) && bases.all (· < 2 ^ 32) && rs.all (·.2 < 2 ^ 32) &&
      fx.all fun x => x.2 < 2 ^ 32 || x.2 == 2 ^ 256) then
    some "S5: an address of the record is not below 2^32"
  else none

/-- The byte ranges of a function's spill reserves (S9). -/
def reserveRanges (r : Record) (fr : FuncRec) : List Range :=
  fr.reserves.map fun (lo, hi) => (r.wordAddr lo, r.wordAddr hi)

/-- The bytes below `0x60` a function's word terminators write (machine lowering's stores before
    the halt): `[0, 36)` for `evm_revert_word`, `[0, 32)` for the word return and the bare
    revert. -/
def scratchRanges (f : HFunc) : List Range :=
  f.blocks.filterMap fun b => match b.term with
    | .revertWord .. => some (0, 36)
    | .returnWord .. | .revertBareWord .. => some (0, 32)
    | _ => none

/-- Rule S9 (spill reserves and fixed spill slots): in a section whose functions have spill
    reserves or fixed slots, each fixed slot is the word at 0 or 32, the record's `fixedSlots` says
    whether there are any, no function has `evm_return_code` (the machine's `codecopy` to 0 writes
    where H is not undefined), and with fixed slots no range of a site starts below `64`; each
    reserve starts at or above `0x60` (or `0x40` in a section without a heap) and below `2 ^ 32`,
    ends at or below the heap floor if the section has a heap, and meets none of its function's
    own ranges, fixed blocks, heap region or terminal buffers.  An exact-base malloc (rule E) needs
    nothing more: its block is a heap block, above every reserve, and the free-pointer word it reads
    lies below every reserve, so a write in a reserve keeps it.  A terminal buffer is in its
    function's footprint (`fpInput`), as are, with fixed slots, its slot words and the bytes its
    word terminators write, so the words the function's callers protect miss them as well. -/
def ruleS9 (r : Record) (P : List (Nat × HFunc × FuncRec)) (ranges : NatMap (NatMap Range))
    (efp : Option Nat) : Option String :=
  if (P.all fun (_, _, fr) => fr.reserves.isEmpty && fr.slots.isEmpty) && !r.fixedSlots then none
  else if !(P.all fun (_, _, fr) => fr.slots.all fun x => x == 0 || x == 32) ||
      (r.fixedSlots != P.any fun (_, _, fr) => !fr.slots.isEmpty) then
    some "S9: a fixed slot is not a scratch word, or the record's flag disagrees"
  else if P.any fun (_, f, _) => f.blocks.any fun b => b.term matches .returnCode .. then
    some "S9: evm_return_code in a section with spill reserves or fixed slots"
  else if r.fixedSlots && !(P.all fun (k, f, fr) =>
      (ownRanges ((ranges.find? k).getD .empty) f ++
        fixedRanges fr ((ranges.find? k).getD .empty) f ++
        heapRanges fr ((ranges.find? k).getD .empty) f ++ termRanges fr f).all fun x =>
          x.1 == x.2 || 64 ≤ x.1) then
    some "S9: a site below 64 in a section with fixed spill slots"
  else
    match P.find? fun (k, f, fr) => !(reserveRanges r fr).all fun rg =>
        (0x60 ≤ rg.1 || !hasHeap P && 0x40 ≤ rg.1) && rg.2 < 2 ^ 32 &&
          (!hasHeap P || rg.2 ≤ efp.getD 0) &&
          (ownRanges ((ranges.find? k).getD .empty) f ++
            fixedRanges fr ((ranges.find? k).getD .empty) f ++
            heapRanges fr ((ranges.find? k).getD .empty) f ++ termRanges fr f).all (disjoint rg) with
    | some (_, f, _) => some s!"S9: a spill reserve of {f.name} is out of place"
    | none => none

/-- The live sets of every point of every block of `f`. -/
def pointsOf (f : HFunc) (L : Live) : NatMap (List (List Nat)) :=
  f.blocks.foldl (fun M b => M.insert b.id (livePoints f L b)) .empty

def ptsAt (pts : NatMap (List (List Nat))) (b k : Nat) : List Nat :=
  (((pts.find? b).getD [])[k]?).getD []

/-- The liveness certificate on precomputed points. -/
def liveOkAt (f : HFunc) (L : Live) (pts : NatMap (List (List Nat))) : Bool :=
  f.blocks.all (fun b => (ptsAt pts b.id 0).all (liveGet L b.id).contains) &&
    match f.blocks.head? with
    | some e => (liveGet L e.id).all fun v => f.params.any (·.1 == v)
    | none => false

/-- No machine value a source statement defines is the machine value of a source value live
    before or after it, other than the statement's own results; nor a machine phi's of a source
    value live at its block's start other than the block's phis.  (With this the machine
    environment keeps every live value's machine value; PLAN §2.) -/
def clobberOk (f : HFunc) (L : Live) (pts : NatMap (List (List Nat))) (fl : FuncLower) : Bool :=
  let hits (live : List Nat) (own : List Nat) (ms : List Nat) : Bool :=
    live.any fun y => !own.contains y && ms.any fun m => fl.vm.find? y == some (.var m)
  f.blocks.all fun b =>
    let dss := (fl.defs.find? b.id).getD []
    !hits (liveGet L b.id) (b.phis.map (·.dst)) (b.phis.filterMap fun p => match fl.vm.find? p.dst with
      | some (.var m) => some m
      | _ => none) &&
    (b.body.zipIdx.zip dss).all fun ((s, k), ds) =>
      ds.isEmpty || !hits (ptsAt pts b.id k ++ ptsAt pts b.id (k + 1)) s.defs ds

/-- No statement reads a value it defines (session 3, T1).  With distinct definitions a statement
    that does is in a block no run reaches with the value defined; the simulation of a template
    reads the operands' machine values after some of its statements, which define the result's. -/
def selfFree (f : HFunc) : Bool :=
  f.blocks.all fun b => b.body.all fun s => s.defs.all fun y => !s.uses.contains y

/-- Rule S3's two uses: no value with origins is the value operand of a store, or returned. -/
def s3Uses (O : Orig) (f : HFunc) : Bool :=
  f.blocks.all fun b =>
    b.body.all (fun s => match s.inst with
      | .base (.mstore _ v _) | .base (.evm .mstore [_, v]) => (origOf O v).isEmpty
      | _ => true) &&
    match b.term with
    | .base (.ret vs) => vs.all fun v => (origOf O v).isEmpty
    | _ => true

/-- The blocks reachable from the blocks `R`, by rounds. -/
def reachIter (f : HFunc) : Nat → List Nat → List Nat
  | 0, R => R
  | n + 1, R =>
    let R' := nset (R ++ R.flatMap fun b => ((f.block? b).map (·.term.succs)).getD [])
    if R'.length == R.length then R else reachIter f n R'

/-- The statement's results are integers in every run of H: a comparison, `is_zero`, an
    operation on words other than the five that may keep a pointer (`ptrBin`), an overflow
    operation other than `uaddo`, `saddo`, `usubo` and `ssubo` (whose first results are `add`'s and
    `sub`'s), a cast that does not keep one, `evm_mload_bytes`, `trunc_nuw`, a symbol's offset or size, a memory-free EVM
    operation (`evmH`, `ofSonatina`). -/
def intStmt (s : HStmt) : Bool :=
  match s.inst with
  | .base (.cmp ..) | .base (.isZero _) | .base (.not _) | .base (.neg _) | .base (.clz _)
  | .base (.ctz _) | .base (.sat ..) | .base (.symAddr _) | .base (.symSize _)
  | .mloadBytes .. | .truncNuw .. => true
  | .base (.ovf op ..) => op == .umulo || op == .smulo
  | .base (.bin op _ _) => !(op == .add || op == .sub || op == .or || op == .xor || op == .and)
  | .base (.cast op _ t) => !keepsPtr op t
  | .base (.evm op _) => op.memFree
  | _ => false

/-- The integer operands of function `f`, whose values are integers in every run of H: an
    immediate; a value declared narrower than a word (`Val.fits`: a pointer has width 256); a
    result of an `intStmt` (each value of `f` is defined once, `funcLower`). -/
def intOperands (f : HFunc) : List Nat :=
  f.params.filterMap (fun (x, t) => if t.bits < 256 then some x else none) ++
  f.blocks.flatMap fun b =>
    b.phis.filterMap (fun p => if p.ty.bits < 256 then some p.dst else none) ++
    b.body.flatMap fun s => if intStmt s then s.defs else
      s.dsts.filterMap fun (x, t) => if t.bits < 256 then some x else none

/-- The values whose value is a pointer into fixed buffer `t` in every run of H (review 25,
    C1): its result, and `gep`s of them, `add`s of them and an integer (`I`, `intOperands`) in
    either order, `sub`s of an integer from them, the casts that keep a pointer and
    `black_box`es of them; never a `phi`. -/
def mustStep (I M : List Nat) (s : HStmt) : Bool :=
  let m := fun (a : Operand) => match a with
    | .var y => M.contains y
    | .imm .. => false
  let i := fun (a : Operand) => match a with
    | .var y => I.contains y
    | .imm .. => true
  match s.inst with
  | .gep _ b _ => m b
  | .base (.bin .add a b) => m a && i b || m b && i a
  | .base (.bin .sub a b) => m a && i b
  | .base (.cast op a t) => keepsPtr op t && m a
  | .base (.blackBox a) => m a
  | _ => false

def mustIter (f : HFunc) (I : List Nat) : Nat → List Nat → List Nat
  | 0, M => M
  | n + 1, M =>
    let M' := nset (M ++ f.blocks.flatMap fun b => b.body.flatMap fun s =>
      if mustStep I M s then s.defs else [])
    if M'.length == M.length then M else mustIter f I n M'

/-- Rule S6 for terminal fixed buffer `t` at statement `k` of block `b` of `f`. -/
def s6Site (O : Orig) (f : HFunc) (b : HBlock) (k t : Nat) : Bool :=
  let R := reachIter f (f.blocks.length + 1) (nset b.term.succs)
  let I := intOperands f
  let M := mustIter f I (f.blocks.length + 1) [t]
  let inM := fun (a : Operand) => match a with
    | .var y => M.contains y
    | .imm .. => false
  let noT := fun (a : Operand) => !(origOf O a).contains (t + 1)
  let stmtOk := fun (s : HStmt) => match s.inst with
    | .base (.bin ..) | .base (.not _) | .base (.neg _) | .base (.clz _) | .base (.ctz _)
    | .base (.ovf ..) | .base (.sat ..) | .base (.cast ..) | .base (.blackBox _)
    | .base (.symAddr _) | .base (.symSize _) | .gep .. | .truncNuw .. => true
    | .base (.cmp _ x y) => noT x && noT y
    | .base (.isZero x) => noT x
    | .base (.mstore a _ _) => inM a
    | .base (.evm .mstore [a, _]) | .base (.evm .mstore8 [a, _]) => inM a
    | _ => false
  let termOk := fun (tm : HTerm) => match tm with
    | .base (.jump _) | .base .evmStop | .base .evmInvalid | .base .unreachable | .returnCode ..
    | .revertWord .. | .returnWord .. | .revertBareWord .. => true
    | .base (.br c _ _) => noT c
    | .base (.brTable s _ cs) => noT s && cs.all (noT ·.1)
    | .base (.evmReturn a l) | .base (.evmRevert a l) => inM a || isZeroImm l
    | _ => false
  -- The must-origin set is justified member by member; the reach set is closed.
  (M.all fun y => y == t || f.blocks.any fun b => b.body.any fun s => s.defs.contains y && mustStep I M s) &&
  (R.all fun c => match f.block? c with
    | some cb => cb.term.succs.all R.contains && cb.body.all stmtOk && termOk cb.term
    | none => false) &&
  (b.body.drop (k + 1)).all stmtOk && termOk b.term

/-- Rule S6 for every terminal fixed buffer of `f`. -/
def ruleS6 (O : Orig) (fr : FuncRec) (f : HFunc) : Bool :=
  f.blocks.all fun b => b.body.zipIdx.all fun (s, k) => match s.inst, s.dsts with
    | .base (.malloc _), [(x, _)] => !fr.isTerminalBuf x || s6Site O f b k x
    | _, _ => true

/-- Rule S7 as A1 and A2 (PLAN §3): at an `alloca` with a nonempty range, the origins of every
    other value live after it are ranges disjoint from its own; likewise at a heap malloc, whose
    range is the heap region (S10a: a transient block's range); at a call, those of every value
    live after it other than its results, and of every argument, are disjoint from the callee's
    footprint.  A fixed buffer's origin conflicts with everything. -/
def ruleS7 (R : NatMap Range) (fr : FuncRec) (P : FP) (O : Orig) (pts : NatMap (List (List Nat)))
    (f : HFunc) : Bool :=
  let ok (y : Nat) (good : Range → Bool) : Bool :=
    (origOf O (.var y)).all fun o => o == 0 || (R.find? (o - 1)).any good
  (f.blocks.zip (withCallees fr f)).all fun (b, ss) =>
    (ss.zipIdx).all fun ((s, c), k) => match s.inst, s.dsts with
      | .base (.alloca _), [(x, _)] => match R.find? x with
        | some r => r.1 == r.2 || (ptsAt pts b.id (k + 1)).all fun y => y == x || ok y (disjoint r)
        | none => false
      | .base (.malloc _), [(x, _)] => match R.find? x with
        | some r => r.1 == r.2 || (ptsAt pts b.id (k + 1)).all fun y => y == x || ok y (disjoint r)
        | none => true
      | .base (.call _ args), _ => match c with
        | some g => ((ptsAt pts b.id (k + 1)).filter (!s.defs.contains ·) ++ varsOf args).all fun y =>
            ok y fun r => (fpOf P g).all (disjoint r)
        | none => false
      | _, _ => true

/-- The analyses of a section, computed once (untrusted: `diagnose` checks each). -/
structure Facts where
  ranges : NatMap (NatMap Range)
  flags : Flags
  orig : NatMap Orig
  fp : FP
  derived : Derived
  /-- Function place ↦ block id ↦ whether the free pointer is fresh at its start (rule E). -/
  fresh : NatMap (NatMap Bool)
  /-- The functions (by name) that leave the free pointer where the call found it (rule E). -/
  keeps : List String

def Facts.rangesAt (X : Facts) (k : Nat) : NatMap Range := (X.ranges.find? k).getD .empty
def Facts.origAt (X : Facts) (k : Nat) : Orig := (X.orig.find? k).getD .empty
def Facts.freshAt (X : Facts) (k : Nat) : NatMap Bool := (X.fresh.find? k).getD .empty

/-- The functions with place, own ranges (the frame's, the fixed blocks, the heap region, the spill
    reserves, the terminal buffers, and in a section with fixed slots the slot words and the bytes
    of the word terminators) and callees, for footprints. -/
def fpInput (r : Record) (P : List (Nat × HFunc × FuncRec)) (ranges : NatMap (NatMap Range)) :
    List (Nat × List Range × List Nat) :=
  P.map fun (k, f, fr) => (k, ownRanges ((ranges.find? k).getD .empty) f ++
    fixedRanges fr ((ranges.find? k).getD .empty) f ++ heapRanges fr ((ranges.find? k).getD .empty) f ++
    reserveRanges r fr ++ termRanges fr f ++
    (if r.fixedSlots then slotRanges fr.slots ++ scratchRanges f else []), callees fr f)

def derivedInput (P : List (Nat × HFunc × FuncRec)) :
    List (Nat × HFunc × List (List (HStmt × Option Nat))) :=
  P.map fun (k, f, fr) => (k, f, withCallees fr f)

/-- The place, function and record of the section entry. -/
def entryOf (src : HSection) (P : List (Nat × HFunc × FuncRec)) : Option (Nat × HFunc × FuncRec) := do
  let ke ← src.module.funcs.findIdx? (·.name == src.entry)
  let (_, f, fr) ← P.find? (·.1 == ke)
  some (ke, f, fr)

/-- The summary of the functions that leave the free pointer where the call found it (rule E), in
    a section with an exact-base malloc. -/
def keepsOf (P : List (Nat × HFunc × FuncRec)) : List String :=
  if P.any fun (_, f, fr) => fr.hasExact f then keepIter P (P.length + 2) (P.map fun (_, f, _) => f.name)
  else []

/-- The fresh sets of the section's functions (rule E), by rounds, under the summary. -/
def freshOf (P : List (Nat × HFunc × FuncRec)) : NatMap (NatMap Bool) :=
  if P.any fun (_, f, fr) => fr.hasExact f then
    P.foldl (fun M (k, f, fr) => M.insert k (freshFn fr (keepsOf P) f)) .empty
  else .empty

/-- Compute the analyses, or take the record's certificates. -/
def facts (src : HSection) (r : Record) (P : List (Nat × HFunc × FuncRec)) : Facts :=
  let n := P.length + 2
  let ranges := P.foldl (fun M (k, f, fr) => M.insert k (rangesOf r fr src.module.structs f)) .empty
  let fresh := freshOf P
  let keeps := keepsOf P
  match r.flagsCert, r.fpCert, r.derivedCert,
      P.mapM (fun (k, _, fr) => fr.origCert.map fun l => (k, NatMap.ofList l)) with
  | some fl, some fp, some (dv, dp, dr), some os =>
    { ranges, flags := NatMap.ofList fl, orig := NatMap.ofList os, fp := NatMap.ofList fp
      derived := ⟨NatMap.ofList dv, NatMap.ofList dp, dr⟩, fresh, keeps }
  | _, _, _, _ =>
  let origAll (F : Flags) : NatMap Orig := P.foldl (fun M (k, f, fr) =>
    M.insert k (origIter fr F k f (f.blocks.length + 2) .empty)) .empty
  let rec flagIter : Nat → Flags → Flags
    | 0, F => F
    | m + 1, F =>
      let O := origAll F
      let (F', changed) := P.foldl (fun (F', ch) (k, f, fr) =>
        (callFlags fr f ((O.find? k).getD .empty)).foldl (fun (F', ch) (g, is) =>
          let old := (F'.find? g).getD []
          let new := nset (old ++ is)
          (F'.insert g new, ch || new.length != old.length)) (F', ch)) (F, false)
      if changed then flagIter m F' else F'
  let F := flagIter n .empty
  { ranges, flags := F, orig := origAll F, fp := fpIter (fpInput r P ranges) n .empty
    derived := derivedIter (derivedInput P) (derivedFuel (derivedInput P)) ⟨.empty, .empty, []⟩, fresh,
    keeps }

/-- Rule E, the exact-base heap mallocs (design S5): they lie in the section entry function, which
    takes no parameter and which no function calls; the fresh sets of the functions' blocks are a
    certificate, under a summary of the functions that leave the free pointer where the call found
    it (each of whose returns ends fresh, from its start fresh); each exact malloc is at a fresh
    point, with the base the entry free pointer. -/
def ruleExact (src : HSection) (P : List (Nat × HFunc × FuncRec)) (efp : Option Nat) (X : Facts) :
    Option String :=
  if !(P.any fun (_, f, fr) => fr.hasExact f) then none
  else match entryOf src P, efp with
  | some (ke, f, fr), some e =>
    if !(P.all fun (k, g, gr) => k == ke || !gr.hasExact g) then
      some "E: an exact_base heap malloc outside the section entry"
    else if !(P.all fun (_, g, gr) => !(callees gr g).contains ke) then some "E: the section entry is called"
    else if !f.params.isEmpty then some "E: the section entry has parameters"
    else if !(P.all fun (k, g, gr) => freshOk gr X.keeps g.blocks (X.freshAt k)) then
      some "E: the fresh sets of a function"
    else if !(P.all fun (k, g, gr) => !X.keeps.contains g.name ||
        retsFresh gr X.keeps g.blocks (X.freshAt k)) then
      some "E: a function the summary says keeps the free pointer returns with it moved"
    else if !exactOk e fr X.keeps f.blocks (X.freshAt ke) then
      some s!"E: an exact_base heap malloc of {f.name} is not at the entry free pointer"
    else none
  | _, _ => some "E: an exact_base heap malloc without a section entry or an entry free pointer"

/-- The spill reserves of the section's functions by name, as byte ranges. -/
def resTable (src : HSection) (r : Record) : RangeTable :=
  (placed src r).map fun (_, f, fr) => (f.name, reserveRanges r fr)

/-- The fixed spill slots of the section's functions by name. -/
def slotTable (src : HSection) (r : Record) : SlotTable :=
  (placed src r).map fun (_, f, fr) => (f.name, fr.slots)

/-- The footprints of the section's functions by name. -/
def fpTable (src : HSection) (r : Record) : RangeTable :=
  let P := placed src r
  let X := facts src r P
  P.map fun (k, f, _) => (f.name, fpOf X.fp k)

/-- Some `alloca` or fixed buffer of the section is at address 0 (rule S8 applies). -/
def zeroMode (P : List (Nat × HFunc × FuncRec)) (rs : List Range) : Bool :=
  rs.any (·.1 == 0) || P.any fun (_, _, fr) => fr.mallocs.any fun (_, m) => m matches .fixed 0 _

/-- The context of function `f`'s translation check. -/
def fctx (src : HSection) (r : Record) (fr : FuncRec) (f : HFunc) (mf : Func) : FCtx :=
  { prec := r, frec := fr, src := src.module, symbols := src.symbols
    decls := declsOf f, bm := blockMapOf fr f, mf }

/-- The per-function rules: translation, liveness and clobbering, S3, S6, S7, S8. -/
def funcDiag (src : HSection) (low : Module) (r : Record) (X : Facts) (z : Bool)
    (kf : Nat × HFunc × FuncRec) : Option String :=
  let (k, f, fr) := kf
  match low.funcs[fr.mfunc]? with
  | none => some s!"translation: no machine function {f.name}"
  | some mf =>
  match funcLower (fctx src r fr f mf) f with
  | none => some s!"translation: {f.name}"
  | some fl =>
    let L := match fr.liveCert with
      | some l => NatMap.ofList l
      | none => liveOf f
    let pts := pointsOf f L
    let O := X.origAt k
    if !liveOkAt f L pts then some s!"liveness: {f.name}"
    else if !clobberOk f L pts fl then some s!"translation: {f.name} redefines a live value's machine value"
    else if !selfFree f then some s!"translation: {f.name} has a statement that reads its own result"
    else if !(origOk fr X.flags k f O && flagsOk X.flags fr f O) then some s!"S3: origins of {f.name}"
    else if !s3Uses O f then some s!"S3: {f.name} stores or returns a value with origins"
    else if !ruleS6 O fr f then some s!"S6: a terminal buffer of {f.name}"
    else if !ruleS7 (X.rangesAt k) fr X.fp O pts f then some s!"S7: {f.name}"
    else if z && !notObserved X.derived k f then some s!"S8: {f.name} observes a derived value"
    else none

/-- The first rule the lowering of `src` to `low` under `r` fails, if any. -/
def diagnose (src : HSection) (low : Module) (efp : Option Nat) (r : Record) : Option String :=
  if !hintsOk src low r then some "record: functions, machine functions or callees do not match"
  else if r.heapLo != efp.getD 0 then some "record: the heap floor is not the entry free pointer"
  else
  let P := placed src r
  let X := facts src r P
  let rs := P.flatMap fun (k, f, _) => ownRanges (X.rangesAt k) f
  let fx := P.flatMap fun (k, f, fr) => fixedRanges fr (X.rangesAt k) f
  (ruleS1 P (rs ++ fx) efp) <|> (ruleS2 src r P) <|> (ruleExact src P efp X) <|> (ruleS45 P rs fx efp) <|>
  (ruleS9 r P X.ranges efp) <|>
  (let z := zeroMode P rs
   if !fpOk (fpInput r P X.ranges) X.fp then some "S7: footprints"
   else if z && !derivedOk (derivedInput P) X.derived then some "S8: derived values"
   else P.findSome? (funcDiag src low r X z) <|>
     match src.module.funcs.findIdx? (·.name == src.entry) with
     | some k => match src.module.funcs[k]? with
       | some e => if e.params.isEmpty then none else some "entry: the section entry has parameters"
       | none => some "entry: no section entry"
     | none => some "entry: no section entry")

/-- S14 for one section: the placement record `r` and the rules of S accept lowering `src` (H
    dialect) to `low` (machine IR), entered with the free pointer `efp`. -/
def check (src : HSection) (low : Module) (efp : Option Nat) (r : Record) : Bool :=
  (diagnose src low efp r).isNone

/-- Section-level checks of `diagnose` excluding the per-function `funcDiag` loop. -/
def checkHeader (src : HSection) (low : Module) (efp : Option Nat) (r : Record) : Bool :=
  if !hintsOk src low r then false
  else if r.heapLo != efp.getD 0 then false
  else
  let P := placed src r
  let X := facts src r P
  let rs := P.flatMap fun (k, f, _) => ownRanges (X.rangesAt k) f
  let fx := P.flatMap fun (k, f, fr) => fixedRanges fr (X.rangesAt k) f
  ((ruleS1 P (rs ++ fx) efp) <|> (ruleS2 src r P) <|> (ruleExact src P efp X) <|>
    (ruleS45 P rs fx efp) <|> (ruleS9 r P X.ranges efp)).isNone &&
  (let z := zeroMode P rs
   fpOk (fpInput r P X.ranges) X.fp &&
   (!z || derivedOk (derivedInput P) X.derived) &&
   (match src.module.funcs.findIdx? (·.name == src.entry) with
    | some k => match src.module.funcs[k]? with
      | some e => e.params.isEmpty
      | none => false
    | none => false))

/-- Per-function `funcDiag` check on functions `[lo, hi)` of `placed src r`. -/
def checkFuncRange (src : HSection) (low : Module) (r : Record) (lo hi : Nat) : Bool :=
  let P := placed src r
  let X := facts src r P
  let rs := P.flatMap fun (k, f, _) => ownRanges (X.rangesAt k) f
  let z := zeroMode P rs
  (((P.drop lo).take (hi - lo)).findSome? (funcDiag src low r X z)).isNone

private theorem foldl_range_none_place (rs : List (Nat × Nat)) :
    rs.foldl (fun acc (p : Nat × Nat) => if acc = some p.1 ∧ p.1 ≤ p.2 then some p.2 else none)
      none = none := by
  induction rs with
  | nil => rfl
  | cons _ _ ih => simpa using ih

private theorem findSome?_of_ranges {α β : Type} (f : α → Option β) (xs : List α) :
    ∀ (lo : Nat) (rs : List (Nat × Nat)),
      rs.foldl (fun acc (p : Nat × Nat) => if acc = some p.1 ∧ p.1 ≤ p.2 then some p.2 else none)
        (some lo) = some xs.length →
      (∀ r ∈ rs, (((xs.drop r.1).take (r.2 - r.1)).findSome? f).isNone = true) →
      ((xs.drop lo).findSome? f).isNone = true
  | lo, [], hcov, _ => by
    simp only [List.foldl_nil, Option.some.injEq] at hcov
    rw [hcov, List.drop_length]; rfl
  | lo, (a, b) :: rs, hcov, hr => by
    simp only [List.foldl_cons] at hcov
    split at hcov
    · next hc =>
      obtain ⟨heq, hab⟩ := hc
      injection heq with hlo; subst hlo
      have hsplit : xs.drop lo = (xs.drop lo).take (b - lo) ++ xs.drop b := by
        have := (List.take_append_drop (b - lo) (xs.drop lo)).symm
        rwa [List.drop_drop, Nat.add_sub_of_le hab] at this
      rw [hsplit, List.findSome?_append]
      have h1 := Option.isNone_iff_eq_none.mp (hr (lo, b) (List.mem_cons_self ..))
      have h2 := Option.isNone_iff_eq_none.mp
        (findSome?_of_ranges f xs b rs hcov (fun r hm => hr r (List.mem_cons_of_mem _ hm)))
      rw [h1, h2]; rfl
    · rw [foldl_range_none_place] at hcov; cases hcov

private theorem check_of_ranges_aux (src : HSection) (low : Module) (efp : Option Nat) (r : Record)
    (P : List (Nat × HFunc × FuncRec)) (X : Facts) (own fx : List (Nat × Nat))
    (rs : List (Nat × Nat))
    (hcov : rs.foldl
      (fun acc (p : Nat × Nat) => if acc = some p.1 ∧ p.1 ≤ p.2 then some p.2 else none)
      (some 0) = some P.length)
    (hr : ∀ p ∈ rs,
      (((P.drop p.1).take (p.2 - p.1)).findSome? (funcDiag src low r X (zeroMode P own))).isNone = true)
    (hh : (((ruleS1 P (own ++ fx) efp) <|> (ruleS2 src r P) <|> (ruleExact src P efp X) <|>
      (ruleS45 P own fx efp) <|> (ruleS9 r P X.ranges efp)).isNone &&
      (fpOk (fpInput r P X.ranges) X.fp &&
       (!zeroMode P own || derivedOk (derivedInput P) X.derived) &&
       (match src.module.funcs.findIdx? (·.name == src.entry) with
        | some k => match src.module.funcs[k]? with
          | some e => e.params.isEmpty
          | none => false
        | none => false))) = true) :
    ((ruleS1 P (own ++ fx) efp <|> ruleS2 src r P <|> ruleExact src P efp X <|>
      ruleS45 P own fx efp <|> ruleS9 r P X.ranges efp <|>
      (let z := zeroMode P own
       if !fpOk (fpInput r P X.ranges) X.fp then some "S7: footprints"
       else if z && !derivedOk (derivedInput P) X.derived then some "S8: derived values"
       else P.findSome? (funcDiag src low r X z) <|>
         match src.module.funcs.findIdx? (·.name == src.entry) with
         | some k => match src.module.funcs[k]? with
           | some e => if e.params.isEmpty then none else some "entry: the section entry has parameters"
           | none => some "entry: no section entry"
         | none => some "entry: no section entry"))).isNone = true := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hh
  obtain ⟨hpre, ⟨hfp, hder⟩, hent⟩ := hh
  have orElse_none : ∀ {a b : Option String}, (a <|> b) = none → a = none ∧ b = none := by
    intro a b h; cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h
  have none_orElse : ∀ {o : Option String}, (none <|> o) = o := fun {_} => rfl
  obtain ⟨hs1, hrest⟩ := orElse_none (Option.isNone_iff_eq_none.mp hpre)
  obtain ⟨hs2, hrest⟩ := orElse_none hrest
  obtain ⟨hex, hrest⟩ := orElse_none hrest
  obtain ⟨hs45, hs9⟩ := orElse_none hrest
  rw [hs1, hs2, hex, hs45, hs9, none_orElse, none_orElse, none_orElse, none_orElse, none_orElse]
  dsimp only
  simp only [hfp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hzd : (zeroMode P own && !derivedOk (derivedInput P) X.derived) = false := by
    rcases hder with hz | hd
    · simp [hz]
    · simp [hd]
  rw [hzd]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hfuncs : P.findSome? (funcDiag src low r X (zeroMode P own)) = none := by
    have := findSome?_of_ranges (funcDiag src low r X (zeroMode P own)) P 0 rs hcov hr
    exact Option.isNone_iff_eq_none.mp (by simpa using this)
  rw [hfuncs, none_orElse]
  cases hidx : src.module.funcs.findIdx? (·.name == src.entry) with
  | none => rw [hidx] at hent; cases hent
  | some k =>
    rw [hidx] at hent
    dsimp only at hent ⊢
    cases hf : src.module.funcs[k]? with
    | none => rw [hf] at hent; cases hent
    | some e => rw [hf] at hent; simp [hent]

/-- Prove `Place.check` by checking `checkHeader` and a partition `rs` of `placed src r` via
    `checkFuncRange`. -/
theorem check_of_ranges {src : HSection} {low : Module} {efp : Option Nat} {r : Record}
    {rs : List (Nat × Nat)}
    (hh : checkHeader src low efp r = true)
    (hcov : (rs.foldl
      (fun acc (p : Nat × Nat) => if acc = some p.1 ∧ p.1 ≤ p.2 then some p.2 else none)
      (some 0) == some (placed src r).length) = true)
    (hr : ∀ p ∈ rs, checkFuncRange src low r p.1 p.2 = true) :
    check src low efp r = true := by
  unfold checkHeader at hh
  unfold check diagnose
  by_cases hhints : hintsOk src low r = true
  · simp only [hhints, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hh ⊢
    by_cases hheap : (r.heapLo != efp.getD 0) = true
    · simp only [hheap, ↓reduceIte] at hh; cases hh
    · simp only [hheap, Bool.false_eq_true, ↓reduceIte] at hh ⊢
      exact check_of_ranges_aux src low efp r (placed src r) (facts src r (placed src r)) _ _ rs
        (beq_iff_eq.mp hcov) hr hh
  · simp only [hhints, Bool.not_false, ↓reduceIte] at hh; cases hh

/-- The values `f` declares. -/
def declared (f : HFunc) : List Nat :=
  f.params.map (·.1) ++ f.blocks.flatMap fun b => b.phis.map (·.dst) ++ b.body.flatMap HStmt.defs

/-- The record with its hints filled in from `src` and `low` (compiled use: it compares names
    freely), its functions put in the source module's order (a function the record does not list
    gets an empty one), and its certificates computed.  The checker checks all of it. -/
def Record.withHints (src : HSection) (low : Module) (r : Record) : Record :=
  let fs := src.module.funcs
  let idx (n : String) : Nat := (fs.findIdx? (·.name == n)).getD fs.length
  let r1 : Record := { r with funcs := fs.map fun f =>
      let fr := (r.funcs.find? (·.name == f.name)).getD { name := f.name }
      { fr with
        mfunc := (low.funcs.findIdx? (·.name == f.name)).getD low.funcs.length
        calls := f.blocks.map fun b => b.body.filterMap fun s => match s.inst with
          | .base (.call g _) => some (idx g)
          | _ => none } }
  let P := placed src r1
  let X := facts src { r1 with flagsCert := none } P
  let keys (M : NatMap (List Nat)) (xs : List Nat) : List (Nat × List Nat) :=
    xs.filterMap fun x => (M.find? x).bind fun l => if l.isEmpty then none else some (x, l)
  let ks := P.map (·.1)
  { r1 with
    funcs := P.map fun (k, f, fr) =>
      let vm := match low.funcs[fr.mfunc]? with
        | some mf =>
          let c := fctx src r1 fr f mf
          let bcs := f.blocks.zipIdx.map fun (b, j) => (b, (fr.calls[j]?).getD [])
          let v := inferVm c f (f.blocks.length + 1) (paramVm f mf) bcs
          some ((declared f).filterMap fun x => (v.find? x).map (x, ·))
        | none => none
      let L := liveOf f
      { fr with vmCert := vm, liveCert := some (f.blocks.map fun b => (b.id, liveGet L b.id))
                origCert := some (keys (X.origAt k) (declared f)) }
    flagsCert := some (keys X.flags ks)
    fpCert := some (ks.map fun k => (k, fpOf X.fp k))
    derivedCert := some (keys X.derived.vals ks, keys X.derived.params ks, X.derived.rets) }

end Fe.Sonatina.Stage3.Place
