import Fe.Sonatina.Link2.Check
import Fe.Sonatina.Link2.Read
import Fe.Sonatina.Stage3.Steps.S13ExamplesIr
import Fe.IR.Load

/-!
# FeConstant's deployment against fe-spec, by link 2's checker (`s4/link2/POC-PLAN.md` §3.2, tips T0 and T3)

The first theorem that some bytes behave as the Fe program means: `deploy_refines_fe`, the deployment of FeConstant as
corpus v23 builds it at `-O0`, against fe-spec's `initEntry` of its program (`feModel`), under each deployment's real
feed, with no excuse but running out of gas or of stack.  It is the chain's instance `refines_bin_ir_unoptimized`
(`slice3g_sound`, `S13ExamplesIr.lean`) composed by `RefinesDeployH.toFe` with link 2 for this object,
`deploy_hrefines_fe`, which the checker gives (`check_deploy_sound`): the plan table `plan`, the compiler's lowering
record of the same compile (`Tests/FeConstant.O0.link2.json`) read by `link2_plan`, is accepted by the kernel
(`check_ok`).

- The program `P` is the spec-ir of the same compile as the chain instance's sidecar
  (`S13Tests/FeConstant.O0.sidecar.json` is corpus v23's, byte-identical to corpus v23-l2's, whose spec-ir this is),
  loaded by `fe_program`.  `1891` and `1863` are the sizes of the symbol `.` in the init and runtime sections' symbol
  tables; on this path neither is read.
- The init section is B1 and B2 with no user init: FeConstant declares no `init`, so the compiler omits its call, and
  the checker accepts the omission because the body fe-spec calls has nothing to do (POC-PLAN §0.1 item 3).
- The runtime section is B4 with FeConstant's one arm, `answer`, left out (`uncovered`): its ABI function decodes the
  message (a call on the root object, tip T5, of a library body, tip T4) and returns a value (`return_value`, memory).
- The deployed code: the runtime bytes sit at the runtime embed of any code that starts with the init bytes
  (`code_read`, from the chain instance's `deployTail`).
-/

namespace Fe.Link2.FeConstant

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

fe_library lib from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.library.json"
fe_program P from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json" using lib

/-- The init bytes of FeConstant's chain instance. -/
abbrev initBin : ByteArray := Examples.FeConstant.initBin

/-- The runtime bytes of FeConstant's chain instance. -/
abbrev runtimeBin : ByteArray := Examples.FeConstant.runtimeBin

/-- The handover module, `ir_unoptimized`, of FeConstant's chain instance. -/
abbrev irU : Select.Handover := S13.Examples.FeConstant.irU

/- The compiler's lowering record of the same compile (`Tests/FeConstant.O0.link2.json`, corpus v23-l2's): a record per
    function of `irU` with no gap but located ones in dead code (`Read.gapsWhy`), `records.«symbol»`. -/
link2_plan records from "Fe/Sonatina/Link2/Tests/FeConstant.O0.link2.json"
  for P from "Fe/Sonatina/Link2/Tests/FeConstant.O0.spec-ir.json" using lib
  on irU from "Fe/Sonatina/Stage3/Steps/S13Tests/FeConstant.O0.sidecar.json"

/-- FeConstant's plan table: the compiler's records, its one arm left out. -/
def plan : Plan where
  fns := records
  uncovered := [0]

/-- The checker accepts FeConstant's plan, by the kernel. -/
theorem check_ok : check P irU plan = true := by decide +kernel

/-- The init section returns the code of the runtime embed. -/
theorem embed : initEmbed? irU.module irU.initEntry = some "&FeConstant_runtime" := by decide +kernel

/-- The runtime symbol in the init symbol table of the chain instance's object. -/
theorem si_runtime :
    (S13.Examples.FeConstant.front.before (S13.Examples.FeConstant.head.before
      (S13.Examples.FeConstant.early.before (S13.Examples.FeConstant.mem.before
      (S13.Examples.FeConstant.pre.before S13.Examples.FeConstant.before))))).init.symbols.lookup
      "&FeConstant_runtime" = some (28, 1863) := by
  decide +kernel

/-- Any code that starts with the init bytes holds the runtime bytes at the runtime symbol: `deployTail`'s
    `embedsRuntime`, decided by the kernel for the chain instance, and the symbol's place and size. -/
theorem code_read (args : ByteArray) : (initBin ++ args).readWithPadding 28 1863 = runtimeBin := by
  obtain ⟨off, size, hat, hread⟩ := embedsRuntime_read (Sidecar.deployTail_embeds Examples.FeConstant.deployTail)
  have hat' : Examples.FeConstant.s.runtimeAt = some (28, 1863) := by decide +kernel
  rw [hat'] at hat
  cases hat
  rw [Examples.FeConstant.code_init, Examples.FeConstant.code_runtime] at hread
  exact hread args

/-- Link 2 for FeConstant's deployment: every run of the init section of the object its handover module denotes, under
    an init symbol table with the runtime symbol where the chain instance's has it, ends as fe-spec's `initEntry` of
    FeConstant's program does on the EVM host, its result put after the runtime bytes.  By the checker. -/
theorem deploy_hrefines_fe {si sr : List (String × Nat × Nat)}
    (hsym : si.lookup "&FeConstant_runtime" = some (28, 1863)) :
    HRefinesDeployFe (Object.ofModule irU.module irU.initEntry irU.runtimeEntry si sr) (feModel P 1891 1863) initBin
      runtimeBin (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) :=
  check_deploy_sound check_ok embed hsym code_read 1891 1863 [] _ _

/-- **FeConstant's deployment behaves as the Fe program means**: deployment by the init bytes of corpus v23's
    FeConstant (`-O0`), with any argument bytes, at an account that exists, not in a static frame, with calldata and
    code under `2 ^ 64` bytes, runs out of gas or of stack, or, under the call's real feed, ends as fe-spec's
    `initEntry` of FeConstant's program on the EVM host does, its result put after the runtime bytes.  The chain's
    instance (`refines_bin_ir_unoptimized`, through `slice3g_sound`) composed with link 2 (`deploy_hrefines_fe`). -/
theorem deploy_refines_fe :
    RefinesDeployFutOn .P1 initBin runtimeBin (feModel P 1891 1863) (fun _ => True)
      (fun I => CalldataFits I ∧ CodeFits I) :=
  S13.Examples.FeConstant.refines_bin_ir_unoptimized.2.toFe (deploy_hrefines_fe si_runtime)

end Fe.Link2.FeConstant
