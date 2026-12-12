import Fe.Sonatina.Stage3.Steps.LsCover
import Fe.Sonatina.Cfg.EntryHint

/-!
# Storage loads forwarded: the check (`load_store`, E2, E3 and the store variant's checks)

`load_store` replaces an `evm_sload` (`evm_tload`) by the value a store of the same kind and slot, or an earlier load of the same
kind and slot, gave it, in the same block or in the blocks before it.  Along each block's statements the check keeps **storage
facts** (`SFact`): "a load of this kind at this slot operand gives the value of `val`".  It starts each block with the facts
claimed at its entry (`Entry`: none for E2 alone), and

* `evm_sstore a v` (`evm_tstore a v`) kills the facts of its kind whose slot is not provably another (`slotNe`: two `i256`
  immediates of different words), keeps the facts of the other kind (persistent and transient storage are two maps), and, if
  its value passes `sv` (`svOf`: with facts from stores, a value of the integer class, else none), makes one;
* a load of a slot with no fact of its kind makes one, its own result (`i256`);
* a statement that writes no storage and runs no code (`quiet`: the pure instructions, memory accesses and allocations, the EVM
  reads, a log, which writes only the world's logs) keeps them; every other statement (a call, a creation, `selfdestruct`, `gas`,
  any instruction not listed) kills every fact.

The claims at a block's entry are checked, not trusted (`hintOk`, by `EntryHint.hintOk`): the entry block claims none; each
claim's slot and value are in scope at the block's entry and no phi of it (`SFact.entryOk`); and each claim is a fact at the end
of every reachable predecessor, back edges included, so a loop whose body stores the slot or calls kills the claim at its
header.  `stoHint` finds the claims (untrusted).

A load a fact matches, of an `i256` result, is **forwardable**: its uses may read the fact's value.  `fwdList f f' R` lists the
forwardable loads `f'` lacks, from the claims `R`.  The facts are syntactic: two slots are the same if their operands are equal
(one SSA value, or one immediate), so a fact never survives a store whose slot may equal its own.

**Facts from stores.**  With `stores = true` a store makes a fact; with `false` only loads do.  A store-to-load fact needs two
things of the run.  The account of the code owner must exist in the world: `Fe.EVM.sstore` (`storeWord`) drops the write
otherwise, and the load then reads 0.  And the stored value must be the value the load gives: a load gives an integer
(`.int 256 w`), and an `i256` value may be a pointer (`Val.fitsIn` admits one at `i256`; `ptr_to_int`, `bitcast`, an `add` of a
pointer, a memory load of a pointer's bytes keep it one), which the store writes as its word and a load reads back as an
integer.  So a store makes a fact only of a value of the **integer class**: an `i256` immediate, or a variable of `classOf`, each
the one result, at `i256`, of a statement whose rule gives no pointer (`intInst`: arithmetic and comparisons, an `and`, `or` or
`xor` with an immediate that drops a pointer (`ptrKeepAt`), a `select` or a pointer-keeping `add`/`sub`/`and`/`or`/`xor` or cast
of class operands, `zext`/`sext`/`trunc`, the EVM reads and storage loads, hashes, ...), or a cast of a variable declared at a
narrower integer type (`narrowCast`: strict SSA typing makes its value an integer), never a parameter, a phi, a call's result or
a memory load.  `intClass` finds the class (untrusted); `intOk` checks it, as part of `hintOk`.

A store's value may itself be a forwarded load (`sstore b y` after `y = sload a` forwarded to `o`): its fact names `y`, which the
output no longer defines.  `fwdList` resolves such chains (`resolve`: `v ↦ y`, `y ↦ o` becomes `v ↦ o`), checking the result
(`chainOk`: each value is the scan's, or the resolved value of the scan's variable); with facts from loads only there are none.

`LoadStore` uses `true`: `StoFwdSim.fwdSim` proves the facts at the relation that keeps the code owner's account
(`Rel.eqSubVO`).
-/

namespace Fe.Sonatina.Stage3.Place.StoFwd

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- A storage load: transient (`true`) or persistent, and the slot. -/
def loadOf : HInst → Option (Bool × Operand)
  | .base (.evm .sload [a]) => some (false, a)
  | .base (.evm .tload [a]) => some (true, a)
  | _ => none

/-- A storage store: transient (`true`) or persistent, the slot and the value. -/
def storeOf : HInst → Option (Bool × Operand × Operand)
  | .base (.evm .sstore [a, v]) => some (false, a, v)
  | .base (.evm .tstore [a, v]) => some (true, a, v)
  | _ => none

/-- Two slots that are provably different words: two `i256` immediates below `2 ^ 256` that differ. -/
def slotNe : Operand → Operand → Bool
  | .imm 256 a, .imm 256 b => decide (a < 2 ^ 256) && decide (b < 2 ^ 256) && a != b
  | _, _ => false

/-- An operand whose value is a word as a load gives it: declared at `i256`, or an `i256` immediate below `2 ^ 256`. -/
def wordOp (decls : List (Nat × Ty)) : Operand → Bool
  | .var x => decls.lookup x == some (.int 256)
  | .imm w n => w == 256 && decide (n < 2 ^ 256)

/-- Map-backed `wordOp` using `f.tyMap` (`wordOpM_eq`). -/
def wordOpM (tys : Steps.NatMap Ty) : Operand → Bool
  | .var x => tys.find? x == some (.int 256)
  | .imm w n => w == 256 && decide (n < 2 ^ 256)

theorem wordOpM_eq (f : HFunc) (o : Operand) : wordOpM f.tyMap o = wordOp f.decls o := by
  cases o with
  | imm w n => rfl
  | var x =>
    simp only [wordOpM, wordOp, HFunc.tyMap]
    rw [Steps.NatMap.find?_ofList]

/-- Instructions that write no storage and run no code: a log writes only the world's logs. -/
def quiet : HInst → Bool
  | .base (.evm op _) =>
    AdceH.evmReadOp op || op == .mload || op == .mstore || op == .mstore8 || op == .keccak256 || op == .mcopy ||
      op == .calldataCopy || op == .codeCopy || op == .returnDataCopy || (op matches .log _)
  | .base (.mload ..) | .base (.mstore ..) | .base (.memzero ..) | .base (.alloca _) | .base (.malloc _) => true
  | i => MemAvail.writeFree i

/-- "A load of kind `tr` at `slot` gives the value of `val`"; `src` is whether a store made it. -/
structure SFact where
  tr : Bool
  slot : Operand
  val : Operand
  src : Bool
  deriving Repr, DecidableEq

/-- The fact is about a load of kind `t` at `a`. -/
def SFact.at (φ : SFact) (t : Bool) (a : Operand) : Bool := φ.tr == t && φ.slot == a

/-- The facts after a statement; a store makes one if its value passes `sv`. -/
def tr (sv : Operand → Bool) (decls : List (Nat × Ty)) (F : List SFact) (s : HStmt) : List SFact :=
  match storeOf s.inst with
  | some (t, a, v) =>
    let F' := F.filter fun φ => φ.tr != t || slotNe φ.slot a
    if wordOp decls a && sv v then ⟨t, a, v, true⟩ :: F' else F'
  | none =>
    match loadOf s.inst, s.dsts with
    | some (t, a), [(y, τ)] =>
      if τ == .int 256 && wordOp decls a && !(F.any (·.at t a)) then ⟨t, a, .var y, false⟩ :: F else F
    | some _, _ => F
    | none, _ => if quiet s.inst then F else []

/-- Map-backed `tr` using `f.tyMap` (`trM_eq`). -/
def trM (sv : Operand → Bool) (tys : Steps.NatMap Ty) (F : List SFact) (s : HStmt) : List SFact :=
  match storeOf s.inst with
  | some (t, a, v) =>
    let F' := F.filter fun φ => φ.tr != t || slotNe φ.slot a
    if wordOpM tys a && sv v then ⟨t, a, v, true⟩ :: F' else F'
  | none =>
    match loadOf s.inst, s.dsts with
    | some (t, a), [(y, τ)] =>
      if τ == .int 256 && wordOpM tys a && !(F.any (·.at t a)) then ⟨t, a, .var y, false⟩ :: F else F
    | some _, _ => F
    | none, _ => if quiet s.inst then F else []

theorem trM_eq (sv : Operand → Bool) (f : HFunc) (F : List SFact) (s : HStmt) :
    trM sv f.tyMap F s = tr sv f.decls F s := by
  simp only [trM, tr, wordOpM_eq]

/-- The value a load is forwardable to, with its result, and whether a store made the fact. -/
def fwdAt (F : List SFact) (s : HStmt) : Option (Nat × Operand × Bool) :=
  match loadOf s.inst, s.dsts with
  | some (t, a), [(y, τ)] => if τ == .int 256 then (F.find? (·.at t a)).map fun φ => (y, φ.val, φ.src) else none
  | _, _ => none

/-- The forwardable loads of a block's statements, from the facts `F`, that `rm` names (the loads the output lacks). -/
def scanBody (sv : Operand → Bool) (decls : List (Nat × Ty)) (rm : Nat → Bool) :
    List SFact → List HStmt → List (Nat × Operand × Bool)
  | _, [] => []
  | F, s :: ss =>
    (match fwdAt F s with
      | some (y, v, b) => if rm y then [(y, v, b)] else []
      | none => []) ++ scanBody sv decls rm (tr sv decls F s) ss

/-- Map-backed `scanBody` using `f.tyMap` (`scanBodyM_eq`). -/
def scanBodyM (sv : Operand → Bool) (tys : Steps.NatMap Ty) (rm : Nat → Bool) :
    List SFact → List HStmt → List (Nat × Operand × Bool)
  | _, [] => []
  | F, s :: ss =>
    (match fwdAt F s with
      | some (y, v, b) => if rm y then [(y, v, b)] else []
      | none => []) ++ scanBodyM sv tys rm (trM sv tys F s) ss

theorem scanBodyM_eq (sv : Operand → Bool) (f : HFunc) (rm : Nat → Bool) :
    ∀ (F : List SFact) (ss : List HStmt), scanBodyM sv f.tyMap rm F ss = scanBody sv f.decls rm F ss
  | _, [] => rfl
  | F, s :: ss => by
    simp only [scanBodyM, scanBody, trM_eq, scanBodyM_eq]

/-! ## The integer class: the values a store makes a fact of -/

/-- The binary operations that keep a pointer operand's origin (`H.ptrBin`): every other gives an integer. -/
def ptrKeep : BinOp → Bool
  | .add | .sub | .or | .xor | .and => true
  | _ => false

/-- `ptrKeep`, with an immediate operand read: `H.ptrBin` keeps a pointer through `and` only with `2 ^ 256 - 1`, through `or` and
    `xor` only with `0`. -/
def ptrKeepAt (op : BinOp) (a b : Operand) : Bool :=
  match op, a, b with
  | .and, _, .imm _ k | .and, .imm _ k, _ => k == 2 ^ 256 - 1
  | .or, _, .imm _ k | .or, .imm _ k, _ | .xor, _, .imm _ k | .xor, .imm _ k, _ => k == 0
  | op, _, _ => ptrKeep op

/-- The casts that keep a pointer (`H.castVal`): every other gives an integer. -/
def castKeep : CastOp → Bool
  | .ptrToInt | .intToPtr | .bitcast => true
  | _ => false

/-- An operand whose value is no pointer, given that the variables of `C` hold none: an immediate, or a variable of `C`. -/
def intOp (C : Nat → Bool) : Operand → Bool
  | .var x => C x
  | .imm .. => true

/-- An instruction whose results are no pointers, given that the variables of `C` hold none (`H.stepInst`): arithmetic,
    comparisons, the casts that do not keep a pointer, the EVM operations that read no memory (the environment's reads, storage
    loads) and `evm_keccak256`, the hashes, `sym_addr`/`sym_size`, `evm_mload_bytes`, `trunc_nuw`, `bswap`, an enum's tag, an
    `and` with an immediate other than `2 ^ 256 - 1`, an `or` or `xor` with an immediate other than `0` (`ptrKeepAt`); and, of
    operands in the class, a pointer-keeping binary operation or cast, a `select`, a `black_box`, and an offset or reference
    computed from an integer base.  A memory load is not one: `mload` at `i256` gives a pointer whose bytes the cells hold. -/
def intInst (C : Nat → Bool) : HInst → Bool
  | .base (.bin op a b) => !ptrKeepAt op a b || (intOp C a && intOp C b)
  | .base (.cmp ..) | .base (.isZero _) | .base (.not _) | .base (.neg _) | .base (.clz _) | .base (.ctz _)
  | .base (.sat ..) | .base (.symAddr _) | .base (.symSize _) | .base (.keccakWords _) => true
  | .base (.cast op a _) => !castKeep op || intOp C a
  | .base (.select _ a b) => intOp C a && intOp C b
  | .base (.evm .keccak256 _) => true
  | .base (.evm op _) => op.memFree
  | .base (.blackBox a) => intOp C a
  | .mloadBytes .. | .truncNuw .. | .bswap _ | .enumTag _ | .enumIsVariant .. | .enumGetTag .. => true
  | .gep _ b _ | .objProj _ b _ | .objIndex _ b _ | .enumProj _ b .. | .enumAssertVariantRef _ b _ => intOp C b
  | _ => false

/-- A cast of a variable declared at an integer type other than `i256`: the variable's value fits its type, and `Val.fitsIn`
    admits a pointer only at `i256`, so the value is an integer, which no cast makes a pointer of. -/
def narrowCast (decls : List (Nat × Ty)) : HInst → Bool
  | .base (.cast _ (.var a) _) => match decls.lookup a with
    | some (.int w) => w != 256
    | _ => false
  | _ => false

/-- The class `C` is closed: no parameter or phi of `f` is in it, and a statement with a result in it has that one result, at
    `i256`, and an instruction of `intInst C` or a `narrowCast`. -/
def intOk (C : Nat → Bool) (f : HFunc) : Bool :=
  f.params.all (fun p => !C p.1) && f.blocks.all fun b => b.phis.all (fun φ => !C φ.dst) &&
    b.body.all fun s => s.dsts.all (fun d => !C d.1) ||
      (s.dsts.length == 1 && s.dsts.all (·.2 == .int 256) && (intInst C s.inst || narrowCast f.decls s.inst))

/-- One pass over the statements: those whose one `i256` result `intInst` of the class so far, or `narrowCast`, admits join it;
    with whether one did.  A `Steps.NatMap`, which the kernel reduces (the checks run there, `decide +kernel`). -/
def classStep (f : HFunc) (C : Steps.NatMap Unit) : Steps.NatMap Unit × Bool :=
  f.blocks.foldl (fun acc b => b.body.foldl (fun acc s => match s.dsts with
    | [(x, .int 256)] =>
      if (acc.1.find? x).isNone &&
          (intInst (fun y => (acc.1.find? y).isSome) s.inst || narrowCast f.decls s.inst) then
        (acc.1.insert x (), true)
      else acc
    | _ => acc) acc) (C, false)

/-- Passes until the class stops growing (at most `n`). -/
def classFix (f : HFunc) : Nat → Steps.NatMap Unit → Steps.NatMap Unit
  | 0, C => C
  | n + 1, C => match classStep f C with
    | (C', true) => classFix f n C'
    | (_, false) => C

/-- Map-backed `narrowCast` using `f.tyMap` (`narrowCastM_eq`). -/
def narrowCastM (tys : Steps.NatMap Ty) : HInst → Bool
  | .base (.cast _ (.var a) _) => match tys.find? a with
    | some (.int w) => w != 256
    | _ => false
  | _ => false

theorem narrowCastM_eq (f : HFunc) (i : HInst) : narrowCastM f.tyMap i = narrowCast f.decls i := by
  cases i with
  | base bi =>
    cases bi with
    | cast op a ty =>
      cases a with
      | imm _ _ => rfl
      | var x => simp only [narrowCastM, narrowCast, HFunc.tyMap, Steps.NatMap.find?_ofList]
    | _ => rfl
  | _ => rfl

/-- Map-backed `intOk` using `f.tyMap` (`intOkM_eq`). -/
def intOkM (C : Nat → Bool) (tys : Steps.NatMap Ty) (f : HFunc) : Bool :=
  f.params.all (fun p => !C p.1) && f.blocks.all fun b => b.phis.all (fun φ => !C φ.dst) &&
    b.body.all fun s => s.dsts.all (fun d => !C d.1) ||
      (s.dsts.length == 1 && s.dsts.all (·.2 == .int 256) && (intInst C s.inst || narrowCastM tys s.inst))

theorem intOkM_eq (C : Nat → Bool) (f : HFunc) : intOkM C f.tyMap f = intOk C f := by
  simp only [intOkM, intOk, narrowCastM_eq]

/-- Map-backed `classStep` using precomputed `tys := f.tyMap`. -/
def classStepM (tys : Steps.NatMap Ty) (f : HFunc) (C : Steps.NatMap Unit) : Steps.NatMap Unit × Bool :=
  f.blocks.foldl (fun acc b => b.body.foldl (fun acc s => match s.dsts with
    | [(x, .int 256)] =>
      if (acc.1.find? x).isNone &&
          (intInst (fun y => (acc.1.find? y).isSome) s.inst || narrowCastM tys s.inst) then
        (acc.1.insert x (), true)
      else acc
    | _ => acc) acc) (C, false)

/-- Map-backed `classFix` using precomputed `tys := f.tyMap`. -/
def classFixM (tys : Steps.NatMap Ty) (f : HFunc) : Nat → Steps.NatMap Unit → Steps.NatMap Unit
  | 0, C => C
  | n + 1, C => match classStepM tys f C with
    | (C', true) => classFixM tys f n C'
    | (_, false) => C

/-- The integer class of `f` (untrusted: `intOk` checks it). -/
def intClass (f : HFunc) : Steps.NatMap Unit :=
  classFixM f.tyMap f (f.blocks.foldl (fun n b => n + b.body.length) 1) .empty

/-- A value a store makes a fact of, of the class `C`: an `i256` immediate below `2 ^ 256`, or a variable of `C`. -/
def storeVal (C : Nat → Bool) : Operand → Bool
  | .var x => C x
  | .imm w n => w == 256 && decide (n < 2 ^ 256)

/-- The class of the values stores make facts of, from the integer class `K` of the function: `K` with facts from stores,
    else none. -/
def classIn (stores : Bool) (K : Steps.NatMap Unit) : Nat → Bool :=
  if stores then fun x => (K.find? x).isSome else fun _ => false

/-- The values a store makes a fact of, from the integer class `K`: with facts from stores, those of `classIn` (`storeVal`),
    else none. -/
def svIn (stores : Bool) (K : Steps.NatMap Unit) : Operand → Bool :=
  let C := classIn stores K
  fun v => stores && storeVal C v

/-- `classIn` of the function's integer class.  The checks compute `intClass f` once and pass it to `classIn` and `svIn`: a
    closure built from `intClass f` would compute the class again at each query. -/
def classOf (stores : Bool) (f : HFunc) : Nat → Bool := classIn stores (intClass f)

/-- `svIn` of the function's integer class. -/
def svOf (stores : Bool) (f : HFunc) : Operand → Bool := svIn stores (intClass f)

/-! ## The facts at the entry of a block -/

/-- An operand in scope at the entry of `blk` and no phi of it, or an immediate. -/
def entryOp (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) : Operand → Bool
  | .var x => MemAvail.inScopeAt D T blk x
  | .imm .. => true

/-- The fact's slot and value are in scope at the entry of `blk`, and no phi of it. -/
def SFact.entryOk (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (blk : HBlock) (φ : SFact) : Bool :=
  entryOp D T blk φ.slot && entryOp D T blk φ.val

/-- The storage facts claimed at the entry of each block, after its phis. -/
abbrev Entry := EntryHint.Entry SFact

/-- Whether `f` contains any storage load (`sload`/`tload`). -/
def hasStoLoad (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any fun s => (loadOf s.inst).isSome

/-- Whether `f` contains any storage load or store. -/
def hasStoOp (f : HFunc) : Bool :=
  f.blocks.any fun b => b.body.any fun s => (loadOf s.inst).isSome || (storeOf s.inst).isSome

/-- `hintOk` reusing precomputed `DomScope` (`defs`, `dom`), `tys := f.tyMap`, and `K := intClass f`. -/
def hintOkWithK (stores : Bool) (f : HFunc) (tys : Steps.NatMap Ty) (K : Steps.NatMap Unit)
    (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (R : Entry) : Bool :=
  intOkM (classIn stores K) tys f && EntryHint.hintOkM (trM (svIn stores K) tys) (SFact.entryOk D T) f T.reach R

theorem hintOkWithK_eq (stores : Bool) (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (R : Entry) :
    hintOkWithK stores f f.tyMap (intClass f) D T R =
      (intOk (classIn stores (intClass f)) f &&
        EntryHint.hintOkM (tr (svIn stores (intClass f)) f.decls) (SFact.entryOk D T) f T.reach R) := by
  have htr : trM (svIn stores (intClass f)) f.tyMap = tr (svIn stores (intClass f)) f.decls := by
    funext F s; exact trM_eq _ f F s
  simp only [hintOkWithK, intOkM_eq, htr]

/-- `hintOk` reusing precomputed `DomScope` (`defs`, `dom`) and forward-pass `EntryHint.hintOkM`. -/
def hintOkWith (stores : Bool) (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (R : Entry) : Bool :=
  let tys := f.tyMap
  let K := classFixM tys f (f.blocks.foldl (fun n b => n + b.body.length) 1) .empty
  hintOkWithK stores f tys K D T R

/-- The class of stored values is closed (`intOk`), and the claims are inductive (`EntryHint.hintOk`): none at the entry block,
    each in scope at its block, and each a fact at the end of every reachable predecessor, back edges included. -/
def hintOk (stores : Bool) (f : HFunc) (R : Entry) : Bool :=
  let S := DomScope.of f
  hintOkWith stores f S.defs S.dom R

/-- `stoHint` reusing a precomputed `DomScope`, returning `[]` immediately when `f` has no storage ops. -/
def stoHintWith (stores : Bool) (f : HFunc) (S : DomScope) : Entry :=
  if !hasStoOp f then []
  else
    let tys := f.tyMap
    let K := classFixM tys f (f.blocks.foldl (fun n b => n + b.body.length) 1) .empty
    EntryHint.hintWith (trM (svIn stores K) tys) (SFact.entryOk S.defs S.dom) f S.dom.reach

/-- The checker's claims (untrusted: `hintOk` checks them). -/
def stoHint (stores : Bool) (f : HFunc) : Entry :=
  if !hasStoOp f then []
  else stoHintWith stores f (DomScope.of f)

/-- `fwdListB` reusing precomputed `tys := f.tyMap` and `K := intClass f`. -/
def fwdListBK (stores : Bool) (f f' : HFunc) (tys : Steps.NatMap Ty) (K : Steps.NatMap Unit)
    (R : Entry) : List (Nat × Operand × Bool) :=
  if !hasStoLoad f then []
  else
    let ids := natSet f'.ids
    let rmM := Steps.NatMap.ofList R
    let sv := svIn stores K
    f.blocks.flatMap fun b => scanBodyM sv tys (fun y => !inSet ids y) ((rmM.find? b.id).getD []) b.body

/-- The forwardable loads of `f` that `f'` lacks, each block from the facts `R` claims at its entry, with whether a store made
    the fact. -/
def fwdListB (stores : Bool) (f f' : HFunc) (R : Entry) : List (Nat × Operand × Bool) :=
  if !hasStoLoad f then []
  else
    let tys := f.tyMap
    let K := classFixM tys f (f.blocks.foldl (fun n b => n + b.body.length) 1) .empty
    fwdListBK stores f f' tys K R

theorem fwdListBK_eq (stores : Bool) (f f' : HFunc) (R : Entry) :
    fwdListBK stores f f' f.tyMap (intClass f) R =
      if !hasStoLoad f then []
      else
        let ids := natSet f'.ids
        let rmM := Steps.NatMap.ofList R
        let sv := svIn stores (intClass f)
        f.blocks.flatMap fun b => scanBody sv f.decls (fun y => !inSet ids y) ((rmM.find? b.id).getD []) b.body := by
  unfold fwdListBK
  split
  · rfl
  · simp only [scanBodyM_eq]

/-- The value an operand resolves to through the aliases `L`, following at most `n` of them. -/
def chase (L : List (Nat × Operand)) : Nat → Operand → Operand
  | n + 1, .var y => match L.lookup y with
    | some o => chase L n o
    | none => .var y
  | _, o => o

/-- Each entry of `L'` has the value of its key's entry in `L`, or the value `L'` gives that value's variable. -/
def chainOk (L L' : List (Nat × Operand)) : Bool :=
  L'.all fun p => match L.lookup p.1 with
    | some (.var y) => p.2 == .var y || L'.lookup y == some p.2
    | some o => p.2 == o
    | none => false

/-- The aliases with their chains resolved (`chase`), if `chainOk` accepts them; else as they are. -/
def resolve (L : List (Nat × Operand)) : List (Nat × Operand) :=
  let L' := L.map fun p => (p.1, chase L L.length p.2)
  if chainOk L L' then L' else L

/-- The forwardable loads of `f` that `f'` lacks, with their values, chains resolved. -/
def fwdList (stores : Bool) (f f' : HFunc) (R : Entry) : List (Nat × Operand) :=
  resolve ((fwdListB stores f f' R).map fun p => (p.1, p.2.1))

end Fe.Sonatina.Stage3.Place.StoFwd
