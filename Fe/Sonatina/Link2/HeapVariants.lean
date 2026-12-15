import Fe.Sonatina.Link2.HeapFacts

/-!
# Variants of a function: what its heap accesses need, and where the facts prove it

A U function is walked once per variant (`HSpec`): what is known of its arguments and of the blocks they reach, and what
it promises at a return.  `stepU` runs a statement on the facts and answers `none` where the facts do not prove a heap
access lies in its block and reads written bytes; `walkU` follows a function from its entry as a tree, a known branch to
its side only.

`computeU` finds the variants of the functions a call reaches, and `specOk` checks one against the list.  Both run the
same walk: the first is a hint, the second is what the kernel decides.  They see U alone: that U's accesses are the
spec's is the statement rules' business.
-/

namespace Fe.Link2

open Fe.Sonatina Fe.Sonatina.H

/-! ## Heap accesses -/

/-- The block, its length and written ranges, and the offset, if `p` points at `n` bytes of a heap block. -/
def AbsU.range (F : AbsU) (p : AVal) (n : Nat) : Option (Nat × Nat × List (Nat × Nat) × Nat) :=
  match p with
  | .ptr a o => match F.blks[a]? with
    | some (.heap len wr) => if o + n ≤ len then some (a, len, wr, o) else none
    | _ => none
  | _ => none

/-- The facts after `n` bytes at `p` are written; none are for `n = 0`, wherever `p` points. -/
def AbsU.write (F : AbsU) (p : AVal) (n : Nat) : Option AbsU :=
  if n = 0 then some F
  else (F.range p n).map fun (a, len, wr, o) => { F with blks := F.blks.set a (.heap len (addRange o (o + n) wr)) }

/-- The `n` bytes at `p` are written ones; there are none for `n = 0`, wherever `p` points. -/
def AbsU.reads (F : AbsU) (p : AVal) (n : Nat) : Bool :=
  n == 0 || match F.range p n with
    | some (_, _, wr, o) => covers wr o (o + n)
    | none => false

/-- The `n` bytes at `p` lie in a heap block; there are none for `n = 0`. -/
def AbsU.inBounds (F : AbsU) (p : AVal) (n : Nat) : Bool := n == 0 || (F.range p n).isSome

/-- The word a value is known to be. -/
def AVal.word? : AVal → Option Nat
  | .int _ x => some x
  | _ => none

/-- `AbsU.reads` of a length known by its fact. -/
def AbsU.readsV (F : AbsU) (p n : AVal) : Bool := match n.word? with
  | some n => F.reads p n
  | none => false

def AbsU.writeV (F : AbsU) (p n : AVal) : Option AbsU := n.word?.bind fun n => F.write p n

def AbsU.inBoundsV (F : AbsU) (p n : AVal) : Bool := match n.word? with
  | some n => F.inBounds p n
  | none => false

/-- Nothing known of the results. -/
def AbsU.forget (F : AbsU) (dsts : List (Nat × Ty)) : AbsU := { F with vals := bindFacts dsts [] F.vals }

/-- The facts after an EVM operation on raw memory, `none` if they do not prove its accesses. -/
def evmU (F : AbsU) (dsts : List (Nat × Ty)) : EvmOp → List AVal → Option AbsU
  | .mstore8, [p, _] => F.write p 1
  | .keccak256, [p, n] => if F.readsV p n then some (F.forget dsts) else none
  | .log _, p :: n :: _ => if F.readsV p n then some (F.forget dsts) else none
  | .mcopy, [d, s, n] => if F.readsV s n then F.writeV d n else none
  | .calldataCopy, [d, _, n] | .codeCopy, [d, _, n] | .returnDataCopy, [d, _, n] => F.writeV d n
  | .create, [_, p, n] | .create2, [_, p, n, _] => if F.readsV p n then some (F.forget dsts) else none
  | .call, [_, _, _, ap, al, rp, rl] => if F.readsV ap al && F.inBoundsV rp rl then some (F.forget dsts) else none
  | .staticCall, [_, _, ap, al, rp, rl] | .delegateCall, [_, _, ap, al, rp, rl] =>
    if F.readsV ap al && F.inBoundsV rp rl then some (F.forget dsts) else none
  | _, _ => none

/-- The operation reads or writes raw memory. -/
def touchesHeap : EvmOp → Bool
  | .mload | .mstore | .mstore8 | .keccak256 | .log _ | .mcopy | .calldataCopy | .codeCopy | .extCodeCopy
  | .returnDataCopy | .create | .create2 | .call | .staticCall | .delegateCall | .callCode => true
  | _ => false

/-- The facts after a statement that is no call, and the heap it takes.  `none`: the facts do not prove its heap access,
    or a size they do not know. -/
def stepU (structs : List (String × List Ty)) (F : AbsU) (i : HStmt) : Option (AbsU × Nat) :=
  match i.inst with
  | .base (.malloc n) => match F.op n with
    | .int _ k => some ({ vals := bindFacts i.dsts [.ptr F.blks.length 0] F.vals, blks := F.blks ++ [.heap k []] },
        align32 k)
    | _ => none
  | .objAlloc ty => (sizeOf structs sizeFuel ty).map fun k =>
      ({ vals := bindFacts i.dsts [.ptr F.blks.length 0] F.vals, blks := F.blks ++ [.obj k []] }, 0)
  | .base (.mstore p v ty) =>
    if Ty.value ty && (match F.op v with | .ptr .. => false | _ => true) then (F.write (F.op p) 32).map (·, 0) else none
  | .base (.mload p ty) => if Ty.value ty && F.reads (F.op p) 32 then some (F.forget i.dsts, 0) else none
  | .mloadBytes p n => if F.readsV (F.op p) (F.op n) then some (F.forget i.dsts, 0) else none
  | .base (.memzero p n) => (F.writeV (F.op p) (F.op n)).map (·, 0)
  | .base (.evm op args) =>
    if touchesHeap op then (evmU F i.dsts op (args.map F.op)).map (·, 0) else (factsStep structs F i).map (·, 0)
  | _ => (factsStep structs F i).map (·, 0)

/-! ## Blocks in the order a value reaches them -/

mutual
/-- `v` with each block named by its place in `γ`, the new ones added at its end. -/
def AVal.number (γ : List Nat) : AVal → AVal × List Nat
  | .ptr a o => match γ.idxOf? a with
    | some i => (.ptr i o, γ)
    | none => (.ptr γ.length o, γ ++ [a])
  | .agg vs => let (vs, γ) := AVal.numberAll γ vs; (.agg vs, γ)
  | .top => (.top, γ)
  | .int b x => (.int b x, γ)

def AVal.numberAll (γ : List Nat) : List AVal → List AVal × List Nat
  | [] => ([], γ)
  | v :: vs =>
    let (v, γ) := AVal.number γ v
    let (vs, γ) := AVal.numberAll γ vs
    (v :: vs, γ)
end

/-- `l` put in its place by offset. -/
def insertLeaf (l : Nat × AVal) : List (Nat × AVal) → List (Nat × AVal)
  | [] => [l]
  | q :: ls => if l.1 < q.1 then l :: q :: ls else q :: insertLeaf l ls

def insertRange (r : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [r]
  | q :: rs => if r.1 < q.1 then r :: q :: rs else q :: insertRange r rs

/-- The leaves of an object with the blocks numbered. -/
def numberLeaves (γ : List Nat) : List (Nat × AVal) → List (Nat × AVal) × List Nat
  | [] => ([], γ)
  | (o, v) :: ls =>
    let (v, γ) := AVal.number γ v
    let (ls, γ) := numberLeaves γ ls
    ((o, v) :: ls, γ)

/-- The blocks `γ` names from its place `i` on, and those they reach. -/
def numberBlks (F : AbsU) : Nat → Nat → List Nat → List ABlk × List Nat
  | 0, _, γ => ([], γ)
  | fuel + 1, i, γ => match γ[i]? with
    | none => ([], γ)
    | some a => match F.blks[a]? with
      | none => ([], γ)
      | some (.heap n wr) =>
        let (bs, γ) := numberBlks F fuel (i + 1) γ
        (.heap n (wr.foldr insertRange []) :: bs, γ)
      | some (.obj n ls) =>
        let (ls, γ) := numberLeaves γ (ls.foldr insertLeaf [])
        let (bs, γ) := numberBlks F fuel (i + 1) γ
        (.obj n ls :: bs, γ)

/-- `vs` and the blocks they reach beside `γ`'s, numbered, and which they are. -/
def AbsU.number (F : AbsU) (γ : List Nat) (vs : List AVal) : List AVal × List ABlk × List Nat :=
  let (vs, γ) := AVal.numberAll γ vs
  let (bs, γ) := numberBlks F (F.blks.length + 1) 0 γ
  (vs, bs, γ)

/-! ## Variants -/

/-- What a function promises at a return: the value, and its blocks, the first those it was given, then new ones. -/
structure HPost where
  ret : AVal
  blks : List ABlk
  deriving Repr, Inhabited

/-- A variant of a function. -/
structure HSpec where
  symbol : String
  /-- What is known of the arguments, and of the blocks they reach. -/
  args : List AVal
  pre : List ABlk
  /-- What holds at a return, `none` if the function does not return. -/
  post : Option HPost
  /-- No run of it takes more heap. -/
  budget : Nat
  deriving Repr, Inhabited

/-- `B` in `F.blks` after a call that had the block and gives it back as `B`: what was written stays written. -/
def mergeBlk : ABlk → ABlk → ABlk
  | .heap _ wr, .heap n wr' => .heap n (wr.foldl (fun rs r => addRange r.1 r.2 rs) wr')
  | _, B => B

/-- The callee's blocks in the caller's: those it had, then the new ones after the caller's `n`. -/
def callNames (n : Nat) (γ : List Nat) (p : HPost) : List Nat :=
  γ ++ (List.range (p.blks.length - γ.length)).map (n + ·)

/-- The facts after a call of `s`, its blocks being `γ`'s. -/
def AbsU.call (F : AbsU) (dsts : List (Nat × Ty)) (γ : List Nat) (p : HPost) : AbsU :=
  let γ' := callNames F.blks.length γ p
  { vals := bindFacts dsts [p.ret.rename γ'] F.vals
    blks := (F.blks.zipIdx.map fun (A, a) => match γ.idxOf? a with
        | some i => match p.blks[i]? with
          | some B => mergeBlk A (B.rename γ')
          | none => A
        | none => A) ++ (p.blks.drop γ.length).map (ABlk.rename γ') }

/-- The arguments `vs` of a call and the blocks that go with them, numbered, and which they are: those the arguments
    reach, and every object, which the callee is told of so that what it leaves alone stays known. -/
def AbsU.callArgs (F : AbsU) (vs : List AVal) : List AVal × List ABlk × List Nat :=
  let objs := F.blks.zipIdx.filterMap fun (B, a) => match B with
    | .obj .. => some (.ptr a 0)
    | .heap .. => none
  let (args, pre, γ) := F.number [] (vs ++ objs)
  (args.take vs.length, pre, γ)

/-! ## The walk -/

/-- How a walk asks for what it does not find by itself: a call's variant, a step's count, a refusal; and how it tells
    the heap taken. -/
structure WalkOps (m : Type → Type) where
  call : String → List AVal → List ABlk → m HSpec
  tick : m Unit
  spend : Nat → m Unit
  fail : {α : Type} → String → m α

/-- The facts of a block's phis, entered from block `prev`. -/
def phiFacts (F : AbsU) (prev : Nat) : List Phi → List (Nat × AVal) → Option (List (Nat × AVal))
  | [], vals => some vals
  | p :: ps, vals => match p.incoming.find? (·.2 == prev) with
    | some (o, _) => phiFacts F prev ps ((p.dst, F.op o) :: vals)
    | none => none

section Walk

variable {m : Type → Type} [Monad m] (W : WalkOps m) (U : HModule)

/-- The facts after the statements of a block, and the heap they take; `none` if a call does not return. -/
def stmtsU (f : HFunc) : List HStmt → AbsU → Nat → m (Option (AbsU × Nat))
  | [], F, sp => pure (some (F, sp))
  | i :: is, F, sp => match i.inst with
    | .base (.call g ops) => do
      let (args, pre, γ) := F.callArgs (ops.map F.op)
      let s ← W.call g args pre
      W.spend (sp + s.budget)
      match s.post with
      | some p => stmtsU f is (F.call i.dsts γ p) (sp + s.budget)
      | none => pure none
    | _ => match stepU U.structs F i with
      | some (F', k) => do
        W.spend (sp + k)
        stmtsU f is F' (sp + k)
      | none => W.fail s!"{f.name}: {reprStr i.inst}"

/-- The blocks a terminator goes to, a known condition to its side only. -/
def succsU (F : AbsU) : Term → List Nat
  | .jump d => [d]
  | .br c nz z => match F.op c with
    | .int _ x => [if x != 0 then nz else z]
    | _ => [nz, z]
  | t => t.succs.eraseDups

omit W U in
/-- The returns `k` gives from each block of a list. -/
def eachU (k : Nat → m (List (AVal × AbsU × Nat))) : List Nat → m (List (AVal × AbsU × Nat))
  | [] => pure []
  | d :: ds => do
    let r ← k d
    let rs ← eachU k ds
    pure (r ++ rs)

/-- The returns of a function from block `b` on, entered from `prev`: the value, the facts and the heap taken. -/
def blockU (f : HFunc) : Nat → Nat → Nat → AbsU → Nat → m (List (AVal × AbsU × Nat))
  | 0, _, _, _, _ => W.fail s!"{f.name}: a loop"
  | fuel + 1, prev, b, F, sp => do
    W.tick
    match f.block? b with
    | none => W.fail s!"{f.name}: no block {b}"
    | some blk => match phiFacts F prev blk.phis F.vals with
      | none => W.fail s!"{f.name}: a phi of block {b}"
      | some vals => do
        match ← stmtsU W U f blk.body { F with vals } sp with
        | none => pure []
        | some (F, sp) => match blk.term with
          | .base (.ret vs) => match vs with
            | [] => pure [(.top, F, sp)]
            | [v] => pure [(F.op v, F, sp)]
            | _ => W.fail s!"{f.name}: several results"
          | .base (.evmReturn p n) | .base (.evmRevert p n) =>
            if F.readsV (F.op p) (F.op n) then pure [] else W.fail s!"{f.name}: the bytes a halt gives"
          | .base t => eachU (fun d => blockU f fuel b d F sp) (succsU F t)
          | _ => pure []

/-- The returns of `f` from what is known of its arguments. -/
def funcU (f : HFunc) (args : List AVal) (pre : List ABlk) : m (List (AVal × AbsU × Nat)) :=
  match f.blocks with
  | [] => W.fail s!"{f.name}: no block"
  | b :: _ => blockU W U f (f.blocks.length + 1) b.id b.id { vals := (f.params.map (·.1)).zip args, blks := pre } 0

end Walk

/-! ## Checking a variant -/

mutual
/-- `AVal`'s equality, which the kernel computes. -/
def AVal.same : AVal → AVal → Bool
  | .top, .top => true
  | .int b x, .int b' x' => b == b' && x == x'
  | .ptr a o, .ptr a' o' => a == a' && o == o'
  | .agg vs, .agg vs' => AVal.sameAll vs vs'
  | _, _ => false

def AVal.sameAll : List AVal → List AVal → Bool
  | [], [] => true
  | v :: vs, v' :: vs' => AVal.same v v' && AVal.sameAll vs vs'
  | _, _ => false
end

def ABlk.same : ABlk → ABlk → Bool
  | .heap n wr, .heap n' wr' => n == n' && wr == wr'
  | .obj n ls, .obj n' ls' => n == n' && ls.map (·.1) == ls'.map (·.1) && AVal.sameAll (ls.map (·.2)) (ls'.map (·.2))
  | _, _ => false

/-- The variant of `g` for a call with these arguments and blocks. -/
def findSpec (specs : List HSpec) (g : String) (args : List AVal) (pre : List ABlk) : Option HSpec :=
  specs.find? fun s => AVal.sameAll s.args args && s.pre.length == pre.length &&
    (s.pre.zip pre).all (fun (a, b) => ABlk.same a b) && s.symbol == g

/-- The walk against a list of variants. -/
def checkOps (specs : List HSpec) : WalkOps Option where
  call g args pre := findSpec specs g args pre
  tick := some ()
  spend _ := some ()
  fail _ := none

/-- The return `(v, F, sp)` gives what `s` promises. -/
def returnOk (s : HSpec) (r : AVal × AbsU × Nat) : Bool := match s.post with
  | none => false
  | some p =>
    let (vs, bs, γ) := r.2.1.number (List.range s.pre.length) [r.1]
    r.2.2 ≤ s.budget && p.blks.length ≤ bs.length && γ.length == bs.length &&
      (vs.headD .top).gives (List.range bs.length) p.ret &&
      (bs.zip p.blks).all fun (c, b) => c.gives (List.range bs.length) b

/-- `s` holds of its function, if the variants its calls use hold of theirs. -/
def specOk (U : HModule) (specs : List HSpec) (s : HSpec) : Bool := match U.func? s.symbol with
  | some f => match funcU (checkOps specs) U f s.args s.pre with
    | some rs => rs.all (returnOk s)
    | none => false
  | none => false

/-! ## Finding the variants -/

mutual
/-- What two values have in common, the blocks below `n`. -/
def AVal.join (n : Nat) : AVal → AVal → AVal
  | .int b x, .int b' x' => if b == b' && x == x' then .int b x else .top
  | .ptr a o, .ptr a' o' => if a == a' && o == o' && a < n then .ptr a o else .top
  | .agg vs, .agg vs' => .agg (AVal.joinAll n vs vs')
  | _, _ => .top

def AVal.joinAll (n : Nat) : List AVal → List AVal → List AVal
  | v :: vs, v' :: vs' => AVal.join n v v' :: AVal.joinAll n vs vs'
  | _, _ => []
end

/-- The blocks agree in kind and length. -/
def ABlk.alike : ABlk → ABlk → Bool
  | .heap n _, .heap n' _ | .obj n _, .obj n' _ => n == n'
  | _, _ => false

def ABlk.join (n : Nat) : ABlk → ABlk → ABlk
  | .heap k wr, .heap _ wr' => .heap k <| wr.flatMap fun r => wr'.filterMap fun r' =>
      let lo := max r.1 r'.1
      let hi := min r.2 r'.2
      if lo < hi then some (lo, hi) else none
  | .obj k ls, .obj _ ls' => .obj k <| ls.filterMap fun (o, v) => (ls'.lookup o).map fun v' => (o, v.join n v')
  | b, _ => b

def HPost.join (p q : HPost) : HPost :=
  let n := ((p.blks.zip q.blks).takeWhile fun (a, b) => a.alike b).length
  { ret := p.ret.join n q.ret, blks := ((p.blks.zip q.blks).take n).map fun (a, b) => a.join n b }

/-- What the returns `rs` of a function given `n` blocks have in common, and the most heap one of them takes. -/
def joinReturns (n : Nat) : List (AVal × AbsU × Nat) → Option HPost × Nat
  | [] => (none, 0)
  | (v, F, sp) :: rs =>
    let (vs, bs, _) := F.number (List.range n) [v]
    let p : HPost := ⟨vs.headD .top, bs⟩
    match joinReturns n rs with
    | (none, k) => (some p, max sp k)
    | (some q, k) => (some (p.join q), max sp k)

/-- The state of the search: the variants found, those that failed and why, the calls being walked, the blocks visited
    in the current variant and the most heap it takes. -/
structure FindState where
  specs : List HSpec := []
  failed : List (HSpec × String) := []
  stack : List String := []
  steps : Nat := 0
  most : Nat := 0
  deriving Inhabited

abbrev FindM := ExceptT String (StateM FindState)

/-- The search's walk: a variant not found yet is walked, `depth` calls deep at most. -/
def findOps (U : HModule) : Nat → WalkOps FindM
  | 0 => { call := fun _ _ _ => throw "calls too deep", tick := pure (), spend := fun _ => pure (),
           fail := fun s => throw s }
  | depth + 1 =>
    { call := fun g args pre => do
        let st ← get
        if let some s := findSpec st.specs g args pre then return s
        if let some (_, why) := st.failed.find? fun p => (findSpec [p.1] g args pre).isSome then throw why
        if st.stack.contains g then throw "recursion"
        let some f := U.func? g | throw s!"no function {g}"
        set { st with stack := g :: st.stack, steps := 0, most := 0 }
        try
          let rs ← funcU (findOps U depth) U f args pre
          let (post, _) := joinReturns pre.length rs
          let s : HSpec := { symbol := g, args, pre, post, budget := (← get).most }
          modify fun st' => { st' with
            specs := st'.specs ++ [s], stack := st.stack, steps := st.steps, most := st.most }
          return s
        catch why =>
          modify fun st' => { st' with
            failed := ({ symbol := g, args, pre, post := none, budget := 0 }, why) :: st'.failed
            stack := st.stack, steps := st.steps, most := st.most }
          throw why
      tick := do
        let st ← get
        if st.steps > 3000 then throw "too many paths"
        set { st with steps := st.steps + 1 }
      spend := fun n => modify fun st => { st with most := max st.most n }
      fail := fun s => throw s }

/-- The variants a call of `g` with these arguments needs, beside those of `st`, or why there are none. -/
def computeU (U : HModule) (g : String) (args : List AVal) (pre : List ABlk) (st : FindState := {}) :
    Except String HSpec × FindState :=
  ((findOps U 200).call g args pre).run.run st

end Fe.Link2
