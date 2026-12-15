import Fe.Sonatina.Term.Check
import Std.Data.HashMap

/-!
# The finder of `Term.check`'s certificate

Untrusted: `Term.check` checks what it returns.  `find` follows the code from its start with `Term.exec`, joins the
states that reach an offset with the same return addresses on the stack, and gives each the largest gas a path from it
needs.  Where joining loses a loop's counter it tries once more with no joining, which unrolls a loop of constant trip
count.  `find` returns the limits too, with the smallest `words` the code needs.
-/

namespace Fe.Sonatina.Term

open Ethereum Ethereum.EVM Fe.Sonatina.Check

namespace Find

/-- Why the finder gives up: the checker's reason, at an offset, or a limit of its own. -/
inductive Refusal where
  | at (pc : Nat) (op : Nat) (r : Reason)
  | loop
  | tooMany
  deriving Repr, Inhabited

abbrev Tree := PcTree (Operation × Option Nat × Nat)

/-- The cost of the block that starts at `s` and the states it goes to. -/
def exits (lim : Limits) (code : ByteArray) (tree : Tree) : Nat → Bool → Nat → AState →
    Except Refusal (Nat × List AState)
  | 0, _, _, s => .error (.at s.pc 0 .fuel)
  | fuel + 1, first, acc, s =>
    match opAt code tree s.pc with
    | none => .error (.at s.pc 0 .offCode)
    | some (op, arg, nx) =>
      if !first && op == .JUMPDEST then .ok (acc, [s])
      else if 1024 ≤ s.stack.length then .error (.at s.pc 0 .overflow)
      else match exec lim op arg nx s with
        | .error e => .error (.at s.pc (serializeInstr op).toNat e)
        | .ok (c, .halt) => .ok (acc + c, [])
        | .ok (c, .next t) => exits lim code tree fuel false (acc + c) t
        | .ok (c, .jump ts) => .ok (acc + c, ts)

def joinIv (a b : Iv) : Iv := ⟨min a.lo b.lo, max a.hi b.hi⟩

def join (a b : AState) : AState :=
  { pc := a.pc
    stack := List.zipWith joinIv a.stack b.stack
    mem := a.mem.filterMap fun (p, v) => (b.mem.lookup p).map fun u => (p, joinIv v u) }

/-- What two states must share to be one node: the offset, the height and the constants that are jump destinations. -/
def key (tree : Tree) (s : AState) : List Nat :=
  s.pc :: s.stack.map fun a =>
    if a.isConst && a.lo != 0 && (tree.find a.lo).any (fun (op, _, _) => op == .JUMPDEST) then a.lo else 0

/-- What tells two states apart when nothing is joined. -/
def keyExact (s : AState) : List Nat :=
  s.pc :: (s.stack.flatMap fun a => [a.lo, a.hi]) ++ [0] ++ s.mem.flatMap fun (p, v) => [p, v.lo, v.hi]

/-- The nodes by a fixpoint over the states that reach each key, at most `cap` blocks run. -/
def states (lim : Limits) (code : ByteArray) (tree : Tree) (exact : Bool) (cap : Nat) :
    Except Refusal (Array (AState × Nat × List Nat)) := do
  let keyOf := fun s => if exact then keyExact s else key tree s
  let start : AState := ⟨0, [], []⟩
  let mut ids : Std.HashMap (List Nat) Nat := {(keyOf start, 0)}
  let mut nodes : Array (AState × Nat × List Nat) := #[(start, 0, [])]
  let mut joins : Array Nat := #[0]
  let mut work := [0]
  for _ in [:cap] do
    match work with
    | [] => return nodes
    | i :: rest =>
      work := rest
      let (cost, ts) ← exits lim code tree (code.size + 1) true 0 nodes[i]!.1
      let mut next := []
      for t in ts do
        let k := keyOf t
        match ids[k]? with
        | none =>
          let j := nodes.size
          ids := ids.insert k j
          nodes := nodes.push (t, 0, [])
          joins := joins.push 0
          work := j :: work
          next := j :: next
        | some j =>
          next := j :: next
          let old := nodes[j]!.1
          unless t.le old do
            if joins[j]! ≥ 40 then throw .loop
            joins := joins.modify j (· + 1)
            nodes := nodes.modify j fun (_, c, n) => (join old t, c, n)
            unless work.contains j do work := j :: work
      nodes := nodes.modify i fun (s, _, _) => (s, cost, next.reverse)
  throw .tooMany

/-- Each node's gas, the costliest path from it; `loop` if the nodes have a cycle. -/
def gases (nodes : Array (AState × Nat × List Nat)) : Except Refusal (List Node) := do
  let n := nodes.size
  let mut preds : Array (List Nat) := Array.replicate n []
  let mut left : Array Nat := Array.replicate n 0
  let mut gas : Array Nat := Array.replicate n 0
  let mut ready := []
  for i in [:n] do
    let succs := nodes[i]!.2.2
    left := left.set! i succs.length
    for j in succs do preds := preds.modify j (i :: ·)
    if succs.isEmpty then ready := i :: ready
  let mut done := 0
  for _ in [:n] do
    match ready with
    | [] => throw .loop
    | j :: rest =>
      ready := rest
      done := done + 1
      let (_, cost, succs) := nodes[j]!
      gas := gas.set! j (cost + succs.foldl (fun m k => max m gas[k]!) 0)
      for i in preds[j]! do
        left := left.modify i (· - 1)
        if left[i]! == 0 then ready := i :: ready
  return (nodes.toList.zip gas.toList).map fun ((s, _, next), g) => ⟨s, g, next⟩

/-- The smallest `words` between `lo` and `hi` at which `check` accepts, as it does at `hi`. -/
def leastWords (lim : Limits) (code : ByteArray) (nodes : List Node) : Nat → Nat → Nat → Nat
  | 0, _, hi => hi
  | f + 1, lo, hi =>
    if lo ≥ hi then hi else
      let mid := (lo + hi) / 2
      if (check { lim with words := mid } code nodes).isSome then leastWords lim code nodes f lo mid
      else leastWords lim code nodes f (mid + 1) hi

end Find

/-- A certificate of `code` for calldata of at most `calldata` bytes and code of at most `codeMax`, with its limits and
    the gas `check` gives; or why there is none. -/
def find (code : ByteArray) (calldata codeMax : Nat) (cap : Nat := 4000) :
    Except Find.Refusal (Limits × List Node × Nat) := do
  let lim : Limits := ⟨calldata, codeMax, code.size, 2 ^ 20⟩
  let tree := codeTree code
  let run (exact : Bool) := Find.states lim code tree exact cap >>= Find.gases
  let nodes ← match run false with
    | .ok ns => pure ns
    | .error e => match run true with
      | .ok ns => pure ns
      | .error _ => throw e
  let lim := { lim with words := Find.leastWords lim code nodes 24 0 lim.words }
  match check lim code nodes with
  | some g => return (lim, nodes, g)
  | none => throw (.at 0 0 .node)

end Fe.Sonatina.Term
