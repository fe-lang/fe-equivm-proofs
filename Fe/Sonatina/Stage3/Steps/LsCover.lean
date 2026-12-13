import Fe.Sonatina.Stage3.Steps.LsPlan

/-!
# Overwritten `memzero`s and `mstore`s: the check (`load_store`, hop E1)

`load_store` removes a `memzero p n` whose bytes the statements after it overwrite before anything can read or observe
memory, in its block or in the blocks after it: the zero-fill of a fresh `evm_malloc` buffer that the `mstore`s after it fill
(`memzero v21 32; mstore v21 v20; evm_return v21 32`).  It also removes a `memzero p 0`, which writes nothing, an `mstore`
that the statements after it overwrite, and a `memzero` or an `mstore` whose bytes no run reads before it ends at an exit
that reads no memory (`memzero v114 1; evm_revert_word 1313373041 50`).

`covOk structs f f'` accepts `f'` when `f` is in strict SSA form (`hPre`) and `f'` is `f` with some statements removed (`go`,
block by block: the same name, parameters, return types, block ids, phis and terminators), each `memzero (var a) (imm n)` or
`mstore (var a) v ty` (`n = 32`) with `a` declared at a value type (`AdceH.scalarOp`: strict SSA binds `a` there to a value that
fits it) and, for the `mstore`, `v` a value of the value type `ty` (`AdceH.valOp`, `AdceH.opTy`), so that the input steps at the
statement: it writes `n` bytes, or it is `ub`.  A removed statement of `n > 0` bytes opens a **window** (`Win`): the values it
knows (`Track`, `a` at offset 0) and its pending bytes (`Pend`, `[0, n)`).  Several windows may be open at once; a statement
removed while windows are open opens one more.  While a window is open, each statement the output keeps must be

- a binary operation, a comparison, an `is_zero`, a cast, a `gep` or an `agg.make`: it reads no memory and keeps the state
  (`H.stepInst` reads the state only through `State.word`);
- an `mstore` or a `memzero`: it writes memory and reads none; it may be `ub` (out of its block), which the input, at the same
  statement with the same address, is too.  Its address, like every operand, is a value of the environment, which is the
  same in both runs: no statement of a window loads, so no value is computed from the bytes the runs differ in;
- an `evm_malloc` or an `alloca`: it adds the same block to both runs (`HStep.malloc`, `HStep.alloca`: the address and the
  fresh bytes are the output's), or is `exhausted` in both;
- an `evm_mcopy d s m` of an immediate length `m` to a `d` every open window knows, from an `s` that reads back to another
  root than `d` (`srcOk`: `MemAvail.norm` of both gives a root, and the two roots differ): it reads only the block of `s`'s
  root, which two distinct roots make another block than the windows' (`LsAvail.RootInv`), where the two runs agree.  A
  source that is not root-derived (a parameter, a loaded pointer) is refused.

Nothing else (`winInst`): no load, no call, no other `evm_*` instruction (no `evm_keccak256`, `evm_log*`, `evm_call`, ...).
An `mstore` of a value type at an operand a window knows at offset `d` rewrites its bytes `[d, d + 32)`, a `memzero` or an
`evm_mcopy` of an immediate `m` bytes the bytes `[d, d + m)`; any other write (an aggregate `mstore`, a `memzero` of a
variable length, an address the window does not know) rewrites nothing the check counts.  A window knows each result of one
of the statements after it that is `add y k` or `add k y` of a known `y` and an `i256` immediate `k` (offset of `y` plus `k`),
or a cast that keeps a pointer of a known `y` (`bitcast` to a pointer or to `i256`, `ptr_to_int` to `i256`, `int_to_ptr` to a
pointer: the offset of `y`); a statement that defines a known value makes it unknown first.  A window closes when no byte is
pending.

At the end of a block (`termOk`) the open windows must be

- discharged by an exit that reads no memory (`quietExit`): `evm_return_word`, `evm_revert_word`, `evm_revert_bare_word`,
  `evm_return_code`, `evm_stop`, `evm_invalid`, `unreachable`, and `evm_return a l` / `evm_revert a l` of the immediate length
  `l = 0` (`H.stepTerm`: these read the environment, the code and the accounts; an `evm_return` or `evm_revert` reads its bytes
  with `State.range` and `State.readBytes`, and a range of no bytes is `.empty`, of no cells); or
- carried by a `jump`, `br` or `br_table` to each block it may go to (`edgeOk`), whose **claims** (`Claims`, the windows open
  at its entry, after its phis) take them: each window it carries is in a claimed window that knows only values it knows, at
  the same offsets, none of them a phi of the block, and pends all its pending bytes.  Back edges are checked as any other.
  A claim only adds cells where the runs may differ, so an edge that carries no window, as the function's entry, takes any.

Any other terminator (`ret`, an `evm_return` or `evm_revert` of other lengths, `evm_self_destruct`) needs no window open.
The claims are found by `claims` (untrusted): only `covWith` of them counts.  `covOk` tries no claims first, and `claims` only
if a window is carried over an edge.

Freshness of the buffer is not needed: every byte a removed statement would write is rewritten, in the input and the output
alike, before the run can read or observe it, or never read.
-/

namespace Fe.Sonatina.Stage3.Place.LsCover

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Byte ranges `[lo, hi)`, as offsets from the removed statement's address. -/
abbrev Pend := List (Nat × Nat)

/-- The ranges without the bytes `[lo, hi)`. -/
def Pend.sub (U : Pend) (lo hi : Nat) : Pend :=
  U.flatMap fun p => [(p.1, min p.2 lo), (max p.1 hi, p.2)].filter fun q => decide (q.1 < q.2)

/-- The values a window knows, each with its offset from the removed statement's address. -/
abbrev Track := List (Nat × Nat)

/-- A window: the values it knows and its pending bytes. -/
abbrev Win := Track × Pend

/-- The offset of an operand the window knows. -/
def offOf (T : Track) : Operand → Option Nat
  | .var x => T.lookup x
  | .imm _ _ => none

/-- A cast that keeps a pointer (`H.castVal`). -/
def keepsPtr : CastOp → Ty → Bool
  | .bitcast, .ptr _ | .bitcast, .int 256 | .ptrToInt, .int 256 | .intToPtr, .ptr _ => true
  | _, _ => false

/-- The offset of the value an instruction computes from a known one: `add` of a known value and an `i256` immediate (the
    offset plus the immediate), a cast that keeps a pointer (the offset), or an `obj.proj` with immediate indices. -/
def resOff (structs : List (String × List Ty)) (T : Track) : HInst → Option Nat
  | .base (.bin .add (.var y) (.imm 256 k)) | .base (.bin .add (.imm 256 k) (.var y)) => (T.lookup y).map (· + k)
  | .base (.cast op (.var y) ty) => if keepsPtr op ty then T.lookup y else none
  | .objProj baseTy (.var y) idxs =>
    (T.lookup y).bind fun dy => (MemAvail.gepImm structs (.ptr baseTy) (.imm 256 0 :: idxs)).map (dy + ·)
  | _ => none

/-- The known values after a statement: its results are forgotten, then its one result is known if `resOff` gives its offset. -/
def trackStep (structs : List (String × List Ty)) (T : Track) (s : HStmt) : Track :=
  let T' := T.filter fun p => !(s.dsts.any (·.1 == p.1))
  match s.dsts, resOff structs T s.inst with
  | [(x, _)], some d => (x, d) :: T'
  | _, _ => T'

/-- The bytes a statement of a window rewrites at a known offset: the offset and the count. -/
def written (T : Track) (s : HStmt) : Option (Nat × Nat) :=
  match s.inst with
  | .base (.mstore p _ ty) | .objStore ty p _ => if Ty.value ty then (offOf T p).map (·, 32) else none
  | .base (.memzero p (.imm _ m)) | .base (.evm .mcopy [p, _, .imm _ m]) => (offOf T p).map (·, m)
  | _ => none

/-- The destination and the source of an `evm_mcopy` read back to two roots (`MemAvail.norm`), and the two differ. -/
def srcOk (structs : List (String × List Ty)) (f : HFunc) : Operand → Operand → Bool
  | .var d, .var s =>
    match MemAvail.norm structs f MemAvail.normFuel (.var d), MemAvail.norm structs f MemAvail.normFuel (.var s) with
    | some (rd, _), some (rs, _) => rd != rs
    | _, _ => false
  | _, _ => false

/-- The instructions a statement may hold while the windows `W` are open: they call nothing, cannot exit, and read no memory
    but, for an `evm_mcopy` to a value every window knows, the block of another root than its destination's. -/
def winInst (structs : List (String × List Ty)) (f : HFunc) (W : List Win) : HInst → Bool
  | .base (.bin ..) | .base (.cmp ..) | .base (.isZero _) | .base (.cast ..) | .base (.mstore ..) | .base (.memzero ..)
  | .base (.malloc _) | .base (.alloca _) | .gep .. | .aggMake .. | .extractConst ..
  | .objProj .. | .objStore .. => true
  | .base (.evm .mcopy [d, s, .imm _ _]) => W.all (fun w => (offOf w.1 d).isSome) && srcOk structs f d s
  | _ => false

/-- The bytes still pending after the output's statement `s`. -/
def pendAfter (T : Track) (U : Pend) (s : HStmt) : Pend :=
  match written T s with
  | some (d, m) => U.sub d (d + m)
  | none => U

/-- The windows after the output's statement `s`: each without the bytes `s` rewrites, and closed once none is pending. -/
def winAfter (structs : List (String × List Ty)) (W : List Win) (s : HStmt) : List Win :=
  W.filterMap fun w => if (pendAfter w.1 w.2 s).isEmpty then none else some (trackStep structs w.1 s, pendAfter w.1 w.2 s)

/-- A statement the output may lack, `a` declared at a value type: `memzero (var a) (imm n)`, or `mstore (var a) v ty` /
    `obj.store ty (var a) v` of a value `v` of the value type `ty` (`AdceH.valOp`), which writes 32 bytes; its tracked base,
    start offset from the base, and byte count.  For `obj.store`, normalizing `a` to a root `(r, d)` lets the window track the
    root `r` at offset 0 with pending `[d, d + 32)`. -/
def dropOf (structs : List (String × List Ty)) (f : HFunc) (decls : List (Nat × Ty)) (s : HStmt) : Option (Nat × Nat × Nat) :=
  match s.dsts, s.inst with
  | [], .base (.memzero (.var a) (.imm _ n)) => if AdceH.scalarOp decls (.var a) then some (a, 0, n) else none
  | [], .base (.mstore (.var a) v ty) =>
    if AdceH.scalarOp decls (.var a) && AdceH.valOp decls v && decide (AdceH.opTy decls v = some ty) then some (a, 0, 32)
    else none
  | [], .objStore ty (.var a) v =>
    if (AdceH.opTy decls (.var a)).any (fun t => Ty.value t || Ty.isObjRef t) &&
        AdceH.valOp decls v && decide (AdceH.opTy decls v = some ty) then
      match MemAvail.norm structs f MemAvail.normFuel (.var a) with
      | some (r, d) => if d + 32 < 2 ^ 256 then some (r, d, 32) else some (a, 0, 32)
      | none => some (a, 0, 32)
    else none
  | _, _ => none

/-- The window a removed statement of `n` bytes at `(a, d)` opens, if any. -/
def openWin (a d n : Nat) (W : List Win) : List Win :=
  if n = 0 then W else ([(a, 0)], [(d, d + n)]) :: W

/-- The input's statements `inp` against the output's `out`, from the open windows `W`: an input statement that is the
    output's next is kept (while a window is open, `winInst` must allow it; `winAfter`); any other is removed if `dropOf` of the
    declarations `D` (`f.decls`, listed once by the caller) allows it, and opens a window for its bytes, if it has any.  The
    windows open at the block's end. -/
def go (structs : List (String × List Ty)) (f : HFunc) (D : List (Nat × Ty)) :
    List Win → List HStmt → List HStmt → Option (List Win)
  | W, [], out => if out.isEmpty then some W else none
  | W, s :: ss, out =>
    if out.head? = some s then
      if W.isEmpty || winInst structs f W s.inst then go structs f D (winAfter structs W s) ss out.tail else none
    else match dropOf structs f D s with
      | some (a, d, n) => go structs f D (openWin a d n W) ss out
      | none => none

/-- An exit that reads no memory: `evm_stop`, `evm_invalid`, `unreachable`, `evm_return` and `evm_revert` of the immediate
    length 0, `evm_return_code`, `evm_revert_word`, `evm_return_word` and `evm_revert_bare_word` (`H.stepTerm`). -/
def quietExit : HTerm → Bool
  | .base .evmStop | .base .evmInvalid | .base .unreachable | .base (.evmReturn _ (.imm _ 0))
  | .base (.evmRevert _ (.imm _ 0)) | .returnCode .. | .revertWord .. | .returnWord _ | .revertBareWord _ => true
  | _ => false

/-- A `jump`, `br` or `br_table`. -/
def jumps : HTerm → Bool
  | .base (.jump _) | .base (.br ..) | .base (.brTable ..) => true
  | _ => false

/-- The windows open at the entry of each block, after its phis (untrusted claims, checked by `edgeOk`). -/
abbrev Claims := List (Nat × List Win)

/-- The windows claimed at the entry of block `b`, from the claims indexed by block id (`NatMap.ofList` of the `Claims`). -/
def claimAt (M : Steps.NatMap (List Win)) (b : Nat) : List Win := (M.find? b).getD []

/-- The pending bytes `U` are pending in `V` too. -/
def pendSub (U V : Pend) : Bool := (V.foldl (fun U p => U.sub p.1 p.2) U).isEmpty

/-- Each value `T` knows, `T'` knows at the same offset. -/
def trackSub (T T' : Track) : Bool := T.all (T'.contains ·)

/-- The windows `W` without the phis `ph` of the block they go to. -/
def unPhi (ph : List Nat) (W : List Win) : List Win := W.map fun w => (w.1.filter fun p => !ph.contains p.1, w.2)

/-- The windows `W` open at a terminator that may go to block `d` of the blocks `B` (`HFunc.blockMap`): `d`'s claims (`M`) take
    them.  Each carried window is in a claimed window that knows only values it knows (none a phi of `d`), at the same offsets,
    and pends its pending bytes. -/
def edgeOk (M : Steps.NatMap (List Win)) (B : Steps.NatMap HBlock) (W : List Win) (d : Nat) : Bool :=
  (B.find? d).all fun blk =>
    (unPhi (blk.phis.map (·.dst)) W).all fun w => (claimAt M d).any fun c => trackSub c.1 w.1 && pendSub w.2 c.2

/-- The windows `W` open at the terminator `t`: an exit that reads no memory discharges them, a `jump`, `br` or `br_table`
    carries them to each block it may go to (`edgeOk`), and any other terminator needs none. -/
def termOk (M : Steps.NatMap (List Win)) (B : Steps.NatMap HBlock) (W : List Win) (t : HTerm) : Bool :=
  quietExit t || if jumps t then t.succs.all (edgeOk M B W) else W.isEmpty

/-- The blocks of `f'` against `f`'s, given the claims `R`: as many; pairwise the same id, phis and terminator; each body
    `f`'s with statements removed (`go`, from the block's claims), and the windows open at its end taken by its terminator
    (`termOk`).  The claims and the blocks are indexed once (`NatMap`), the declarations listed once. -/
def blocksOk (structs : List (String × List Ty)) (f f' : HFunc) (R : Claims) : Bool :=
  let M := Steps.NatMap.ofList R
  let B := f.blockMap
  let D := f.decls
  f'.blocks.length == f.blocks.length && (f'.blocks.zip f.blocks).all fun p =>
    p.1.id == p.2.id && decide (p.1.phis = p.2.phis) && decide (p.1.term = p.2.term) &&
      match go structs f D (claimAt M p.2.id) p.2.body p.1.body with
      | some W => termOk M B W p.2.term
      | none => false

/-- `f'` is `f` with overwritten `memzero`s and `mstore`s, and `memzero`s of no bytes, removed, given the claims `R`. -/
def covWith (structs : List (String × List Ty)) (f f' : HFunc) (R : Claims) : Bool :=
  hPre f && f'.name == f.name && decide (f'.params = f.params) && decide (f'.rets = f.rets) && blocksOk structs f f' R

/-! ## The claims (untrusted) -/

/-- The claims at a block with the window `w` carried in: joined into a claimed window that shares a known value (the values
    both know, the bytes either pends), else claimed apart. -/
def joinWin (C : List Win) (w : Win) : List Win :=
  match C.findIdx? (fun c => c.1.any (w.1.contains ·)) with
  | some i => C.modify i fun c => (c.1.filter (w.1.contains ·), if pendSub w.2 c.2 then c.2 else c.2 ++ w.2)
  | none => C ++ [w]

/-- The claims with the windows `W` carried to block `d` of the blocks `B`. -/
def carry (B : Steps.NatMap HBlock) (R : Claims) (W : List Win) (d : Nat) : Claims :=
  match B.find? d with
  | some blk =>
    let C := (unPhi (blk.phis.map (·.dst)) W).foldl joinWin ((R.lookup d).getD [])
    if R.any (·.1 == d) then R.map fun e => if e.1 == d then (d, C) else e else R ++ [(d, C)]
  | none => R

/-- One pass over the blocks: each carries the windows open at its end to the blocks it may go to (`D`: `f.decls`). -/
def claimsStep (structs : List (String × List Ty)) (f f' : HFunc) (D : List (Nat × Ty)) (B : Steps.NatMap HBlock)
    (R : Claims) : Claims :=
  (f'.blocks.zip f.blocks).foldl (fun R' p =>
    match go structs f D ((R'.lookup p.2.id).getD []) p.2.body p.1.body with
    | some (w :: W) => if quietExit p.2.term then R' else p.2.term.succs.foldl (fun R'' d => carry B R'' (w :: W) d) R'
    | _ => R') R

/-- Passes until the claims settle, at most `n`. -/
def claimsIter (structs : List (String × List Ty)) (f f' : HFunc) (D : List (Nat × Ty)) (B : Steps.NatMap HBlock) :
    Nat → Claims → Claims
  | 0, R => R
  | n + 1, R => let R' := claimsStep structs f f' D B R; if R' == R then R else claimsIter structs f f' D B n R'

/-- The claims, found by passes from none (untrusted: only `covWith` of them counts). -/
def claims (structs : List (String × List Ty)) (f f' : HFunc) : Claims :=
  claimsIter structs f f' f.decls f.blockMap (f.blocks.length + 1) []

/-- `f'` is `f` with overwritten `memzero`s and `mstore`s, and `memzero`s of no bytes, removed: `covWith` with no claims, as
    when every window closes in its block or meets an exit that reads no memory, else with the claims `claims` finds.  Strict
    SSA form and the signature are checked once. -/
def covOk (structs : List (String × List Ty)) (f f' : HFunc) : Bool :=
  hPre f && f'.name == f.name && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
    (blocksOk structs f f' [] || blocksOk structs f f' (claims structs f f'))

/-- Why `covOk` refuses (a diagnostic). -/
def whyCov (structs : List (String × List Ty)) (f f' : HFunc) : Option String :=
  let M := Steps.NatMap.ofList (claims structs f f')
  let B := f.blockMap
  let D := f.decls
  if !hPre f then some "the input is not in strict SSA form"
  else if !(f'.name == f.name && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
      f'.blocks.length == f.blocks.length) then some "the signatures or the block counts differ"
  else (f'.blocks.zip f.blocks).findSome? fun p =>
    if !(p.1.id == p.2.id && decide (p.1.phis = p.2.phis) && decide (p.1.term = p.2.term)) then
      some s!"block {p.2.id}: the ids, phis or terminators differ"
    else match go structs f D (claimAt M p.2.id) p.2.body p.1.body with
      | none => some s!"block {p.2.id}: a removed statement is not a memzero of no bytes, or a memzero or mstore the \
          statements after it rewrite before a read"
      | some W =>
        if termOk M B W p.2.term then none
        else some s!"block {p.2.id}: a window is open at a terminator that may read it, or the claims of a block it goes to \
          do not take it"

/-! ## The function after the hop (untrusted) -/

/-- The window `w` over the statements `ss`: `some none` once it closes, `some (some w')` if it is open after them. -/
def winOver (structs : List (String × List Ty)) (f : HFunc) : Win → List HStmt → Option (Option Win)
  | w, [] => some (some w)
  | w, s :: ss =>
    if winInst structs f [w] s.inst then
      if (pendAfter w.1 w.2 s).isEmpty then some none else winOver structs f (trackStep structs w.1 s, pendAfter w.1 w.2 s) ss
    else none

/-- The window `w`, open at the terminator `t`, closes on every path within `k` more blocks of the blocks `B`, or meets an exit
    that reads no memory. -/
def reaches (structs : List (String × List Ty)) (f : HFunc) (B : Steps.NatMap HBlock) : Nat → Win → HTerm → Bool
  | 0, _, t => quietExit t
  | k + 1, w, t => quietExit t || jumps t && t.succs.all fun d => match B.find? d with
    | some blk => match winOver structs f (w.1.filter fun p => !(blk.phis.map (·.dst)).contains p.1, w.2) blk.body with
      | some none => true
      | some (some w') => reaches structs f B k w' blk.term
      | none => false
    | none => false

/-- The input may lack the statement `s` of a block that ends in `t`, followed by `ss`: a `dropOf` statement (of the
    declarations `D`, `f.decls`) of no bytes, or whose window closes or reaches an exit that reads no memory within 8 blocks of
    the blocks `B`. -/
def droppable (structs : List (String × List Ty)) (f : HFunc) (D : List (Nat × Ty)) (B : Steps.NatMap HBlock) (s : HStmt)
    (ss : List HStmt) (t : HTerm) : Bool :=
  match dropOf structs f D s with
  | some (a, d, n) => n == 0 || match winOver structs f ([(a, 0)], [(d, d + n)]) ss with
    | some none => true
    | some (some w) => reaches structs f B 8 w t
    | none => false
  | none => false

/-- The statements of `f`'s block, which ends in `t`, without the statements the output's block lacks that `p` may drop. -/
def mergeCov (p : HTerm → HStmt → List HStmt → Bool) (t : HTerm) : List HStmt → List HStmt → List HStmt
  | [], _ => []
  | s :: ss, [] => if p t s ss then mergeCov p t ss [] else s :: mergeCov p t ss []
  | s :: ss, u :: us =>
    if s = u then s :: mergeCov p t ss us
    else if p t s ss then mergeCov p t ss (u :: us)
    else s :: mergeCov p t ss (u :: us)

/-- `f` without the statements `f'` lacks that `p` may drop. -/
def dropWith (f f' : HFunc) (p : HTerm → HStmt → List HStmt → Bool) : HFunc :=
  { f with blocks := f.blocks.map fun b =>
    { b with body := mergeCov p b.term b.body ((f'.blocks.find? (·.id == b.id)).map (·.body) |>.getD []) } }

/-- `f` without the statements `f'` lacks: every `dropOf` statement if there is none (every body keeps its length) or
    `blocksOk` takes them all, with no claims or the claims `claims` finds (as `covOk`, which also checks strict SSA form),
    else the droppable ones.  The declarations are listed once. -/
def dropCov (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  let D := f.decls
  let g := dropWith f f' fun _ s _ => (dropOf structs f D s).isSome
  if (g.blocks.zip f.blocks).all (fun p => p.1.body.length == p.2.body.length) || blocksOk structs f g [] ||
    blocksOk structs f g (claims structs f g)
  then g
  else
    let B := f.blockMap
    dropWith f f' fun t s ss => droppable structs f D B s ss t

/-- `dropCov` keeps `f`'s name (`LoadStore.stage2_name`). -/
theorem dropCov_name (structs : List (String × List Ty)) (f f' : HFunc) : (dropCov structs f f').name = f.name := by
  unfold dropCov
  dsimp only
  split <;> rfl

end Fe.Sonatina.Stage3.Place.LsCover
