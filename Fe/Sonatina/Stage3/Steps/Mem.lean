import Fe.Sonatina.Stage3.Steps.Group
import Fe.Sonatina.Stage3.Steps.MemLegSound
import Fe.Sonatina.Stage3.Steps.MemLegTunnel
import Fe.Sonatina.Stage3.Steps.Pre
import Fe.Sonatina.Stage3.Steps.S13
import Fe.Sonatina.Stage3.Steps.Tunnel

/-!
# The memory legalization (sidecar version 13)

A sidecar of version 13 records, before the passes of `Pre.lean` and after the forty-one passes of the EVM pipeline before the
memory legalization (kept as strings, `S13Read.lean`'s `EarlyRec`), the memory legalization (`legalize_edge_split`,
`mem_legalize`, `mem_cleanup`: steps `dead_slots`, `mem_adce` and `mem_cfg_cleanup`, as many as it has) and the raw memory
cleanup after it, twenty-two passes (`Group.rawPasses`: `cfg_cleanup`, `branch_canonicalize`, ..., `dead_alloca_trees`,
`reuse_terminal_word_buffers`, `sccp`, `load_store`), at `-O1` and `-Os` only.  The IR before the end of `mem_cleanup`
has aggregate values, which H has, so each of these texts is read into an object.  They are checked as four records
(`reviews/review-52-aggregates-design.md`, §5, and `reviews/review-59-compiler-side-help.md`, Part A): `mem_cleanup` removes
what `mem_legalize` leaves behind, and its `mem_cfg_cleanup` steps (the `CfgCleanup` that ends each run of the dead code
elimination: empty `jump` blocks removed, edges retargeted) are the blocks the statement-level steps leave, checked apart,
with a checker of their own:

- `legalizeEdgeSplit`: the functions `legalize_edge_split` lists, as they were before it (as the
  early passes leave them: `MemRec.lowered`).  The split of the critical edges of a function with an aggregate `phi`.
- `memLegalize`: ONE composite step, the rewrite of the aggregates into memory and its statement
  cleanup, from the IR after `legalize_edge_split` to the IR before the first `mem_cfg_cleanup` of each
  function: the functions that `mem_legalize` or any `dead_slots` or `mem_adce` step lists, as they were
  after `legalize_edge_split` (that pass's output if it lists the function, else the `lowered` text).
  The texts between the rewrite and the cleanup are not objects, and the rounds of `mem_adce` (one step per round, with the
  round's `finite_loops` facts, which are read and counted and not used) are inside the composite check, not checked one by one.
- `memCfgCleanup`: the functions `mem_cfg_cleanup` lists, as they were before their first such step (the
  last output of an earlier step that lists them, else the text after `legalize_edge_split`).  The reader
  rejects a sidecar where a function has a `dead_slots` or `mem_adce` step after a `mem_cfg_cleanup`
  step: the composite step would not be the one that precedes it.  (`mem_adce` itself still removes
  empty blocks when the dead code elimination deletes dead blocks; `MemLeg` refuses those functions
  until a checker composes it with `memCfgCleanup`'s.)
- `rawMemoryCleanup`: one `Group.Step` per pass of `Group.rawPasses`: the pass's sub-steps, the functions each lists as they were
  before it, each checked by the checker of its kind (`Group.lean`: `adce` by `AdceNorm`, `cfg_cleanup` by `Merge`, ...; a step of
  another kind is refused with its kind).

`Mem.Rec` is the `Pre.Changed` of the first three and the group's steps, in execution order.  `Mem.Rec.before m h₀` is the object
before the memory legalization (every function as the early passes leave it), from the object `h₀` before
`fold_fresh` (`Pre.Rec.before r h`): the functions each step lists put back, last step first.
`Mem.check m h₀` has a checker for each step, each given the object after its step and the
step's `Changed` (as `Pre.checkKeccakWords` is); `Mem.check_sound` is `Slice3b.lean`.
`checkLegalizeEdgeSplit` is `S13.checkUpdate` (`S13.lean`: each function the step lists against the
function of its name in the object after the step, which is the function or its edge split, as
`S13.check` checks the last edge split of the pipeline; the input has aggregate `phi`s and values,
which that check does not look into).  `checkMemLegalize` is `MemLeg.checkUpdate` (`MemLeg.lean`: the
rewrite of the aggregates of tier 2b into memory, with the cleanup that follows it, function by
function).  The raw cleanup's passes are `Group.check Group.rawPasses`.  `checkMemCfgCleanup` is
`Tunnel.checkUpdate` (`Tunnel.lean`: each function the step lists against the function of its name in
the object after it, which is the function with some empty `jump` blocks removed and their edges and
`phi`s retargeted, `Cfg/Tunnel.lean`).

An empty step costs nothing in the kernel, as in `Pre.lean`: `Rec.before` is built from the one
object `h₀` and the lists of functions, a checker that reads the lists only never makes the kernel
evaluate an object (`Mem.check_empty`, proved by `rfl` for an object that is a variable, which
nothing can evaluate: the checkers run `List.all` over the lists and the group's checker never reads the object), and
for an empty record the object before the legalization is `h₀` (`Rec.before_of_isEmpty`).
-/

namespace Fe.Sonatina.Stage3.Place.Mem

open Fe.Sonatina Fe.Sonatina.H

/-- The steps of the memory legalization and the raw memory cleanup after it, in the order the compiler runs them: what
    each changed, as it stood before the step; the cleanup is the twenty-two passes of `Group.rawPasses` (places 44 to
    65), one step each (`Group.Step`). -/
structure Rec where
  legalizeEdgeSplit : Pre.Changed
  memLegalize : Pre.Changed
  memCfgCleanup : Pre.Changed
  rawMemoryCleanup : List Group.Step
  deriving Repr, DecidableEq

/-- No step changed a function. -/
def Rec.isEmpty (m : Rec) : Bool :=
  m.legalizeEdgeSplit.isEmpty && m.memLegalize.isEmpty && m.memCfgCleanup.isEmpty &&
    Group.allEmpty m.rawMemoryCleanup

/-- The object before the memory legalization, from the object `h₀` before `fold_fresh`. -/
def Rec.before (m : Rec) (h₀ : H.Object) : H.Object :=
  m.legalizeEdgeSplit.before (m.memLegalize.before (m.memCfgCleanup.before (Group.before m.rawMemoryCleanup h₀)))

/-- `legalize_edge_split` is accepted if each function it lists, as it was before the pass, is the
    function of its name in the object after the pass (the first argument) or that function is its
    edge split (`S13.checkUpdate`). -/
def checkLegalizeEdgeSplit (h : H.Object) (c : Pre.Changed) : Bool := S13.checkUpdate h c.init c.runtime

/-- The composite legalization (`mem_legalize` with the `dead_slots` and `mem_adce` steps of
    `mem_cleanup`) is accepted if each function it lists, as it was after `legalize_edge_split`, is the
    function of its name in the object after the last of those steps (the first argument) or that
    function is its legalization (`MemLeg.checkFunc`, tier 2b). -/
def checkMemLegalize (h : H.Object) (c : Pre.Changed) : Bool :=
  MemLegTunnel.checkUpdate h c.init c.runtime

/-- The `mem_cfg_cleanup` steps are accepted if each function they list, as it was before its first
    such step, is the function of its name in the object after them (the first argument) or that
    function is it with some empty `jump` blocks removed (`Tunnel.checkUpdate`). -/
def checkMemCfgCleanup (h : H.Object) (c : Pre.Changed) : Bool := Tunnel.checkUpdate h c.init c.runtime

/-- Each of the four steps is accepted, `h₀` being the object before `fold_fresh`: the object after
    a step is the object before the next. -/
def check (m : Rec) (h₀ : H.Object) : Bool :=
  let h₃ := Group.before m.rawMemoryCleanup h₀
  let h₂ := m.memCfgCleanup.before h₃
  let h₁ := m.memLegalize.before h₂
  checkLegalizeEdgeSplit h₁ m.legalizeEdgeSplit && checkMemLegalize h₂ m.memLegalize &&
    checkMemCfgCleanup h₃ m.memCfgCleanup && Group.check Group.rawPasses m.rawMemoryCleanup h₀

/-- A record with no step is accepted whatever the object is, without reading it. -/
theorem check_empty (h₀ : H.Object) :
    check ⟨⟨[], []⟩, ⟨[], []⟩, ⟨[], []⟩, Group.empty Group.rawPasses⟩ h₀ = true := rfl

end Fe.Sonatina.Stage3.Place.Mem
