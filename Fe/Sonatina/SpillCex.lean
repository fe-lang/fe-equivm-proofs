import Fe.Sonatina.FrameSafe
import Fe.Sonatina.Sidecar

/-!
# `FrameSafeAt` is false on a call with no undefined behaviour (spill route, Stage 0)

`s3/design.md` §5.4's plan for the spilled sidecars (Slice 7) proves, per call, `FrameSafeAt`: the machine
IR with its spills, under the plan `Sidecar.spillPlan` finds, ends as the machine IR does.  This file is a
counterexample to that statement, computed through the real definitions (`runFuncG`,
`Func.instrument`, `SpillPlan.prepare`, `Sidecar.spillPlan`):

* `g(v0) = v0` spills `v0` at word `0x60`, its scratch reserve; `main` calls `g 0xDEAD` and returns the
  32 bytes at `0x60`, where the source program has an `alloca`, which H lets hold any bytes
  (`ExecBody.alloca`), not `ub`.  The machine IR has no `alloca`: the address is a constant.
* The machine IR's run returns 32 zero bytes (nothing wrote `0x60`); the run with the spills returns
  `be32 0xDEAD` (`g`'s spill store wrote it, and no statement changed a word the plan protects).
* `not_frameSafeAt`: for every call, `FrameSafeAt sc I σ A feed` is false, where `sc` is a sidecar whose
  `spillPlan` is the real walk's (`plan_eq`: no bytes, so no reload; `not_endsAs_reload` shows a reload at
  `g`'s terminator changes nothing: the store kills the value, so the guard is empty).

The machine IR with its spills does refine H on this program (H may choose `0xDEAD` for the `alloca`'s
bytes): it is `FrameSafeAt`, which compares the two machine models, that cannot be proved.
-/

namespace Fe.Sonatina.SpillCex
open Ethereum Fe Fe.EVM Fe.Sonatina

abbrev W : Nat := 2 ^ 256

def gB : Block := { id := 0, phis := [], body := [], term := .ret [.var 0] }
def mainB : Block := { id := 0, phis := [], term := .evmReturn (.imm 256 0x60) (.imm 256 32)
                       body := [⟨[(1, .int 256)], .call "g" [.imm 256 0xDEAD]⟩] }
def gF : Func where
  name := "g"
  params := [(0, .int 256)]
  rets := [.int 256]
  blocks := [gB]
def mainF : Func where
  name := "main"
  params := []
  rets := []
  blocks := [mainB]
def mm : Module := { structs := [], funcs := [gF, mainF] }
def ctx : Ctx := ⟨(([] : List (String × Nat × Nat)).lookup ·), mm.fixedEnd, mm.structs⟩

def lowering : Lowering where
  source := none
  machine := mm
  codeSize := 0
  arenaBase := 96
  dynBase := 256
  entryFreePtr := none
  funcs := [{ name := "g", offset := none, blocks := []
              spills := [⟨0, .memory 0x60, [], []⟩]
              frame := ⟨false, false, false, 0⟩ }]
  units := []
  redirects := []
  machineSteps := default

def sc : Sidecar where
  object := "o"
  objects := [⟨"o", [⟨"runtime", "main", []⟩]⟩]
  module := none
  sections := [⟨"runtime", ByteArray.empty, [], some lowering⟩]

def plan0 : SpillPlan := [("g", [⟨0, 0x60, []⟩])]

/-- The spill plan the real walk finds for `sc` (its bytes are empty: no reload). -/
theorem plan_eq : sc.spillPlan "runtime" = plan0 := by rfl

/-! ### The runs -/

theorem bind_one (env : Env) (r v : Nat) :
    bind env [(r, .int 256)] [.int 256 v] = pure (env.insert r (.int 256 (v % W))) := by
  simp [bind, Val.as, Ty.bits, W]

theorem g_run (I : ExecutionEnv) (w : World) (x : Nat) :
    (runFuncG Guard.none mm ctx [] "g" [.int 256 x]).exec I w =
      some (.ok ([.int 256 (x % W)], w)) := by
  rw [runFuncG.eq_1]
  have h1 : mm.func? "g" = some gF := rfl
  have h2 : gF.blocks.head? = some gB := rfl
  simp only [guarded, h1, h2]
  have h3 : gF.block? gB.id = some gB := rfl
  have hb : bind ∅ gF.params [Val.int 256 x] = pure ((∅ : Env).insert 0 (.int 256 (x % W))) := bind_one ∅ 0 x
  simp only [hb, pure_bind]
  rw [runBlocksG.eq_1]
  simp only [h3]
  simp [gB, enter, runBodyG.eq_1, evalOperand, bind]

/-- The machine IR's run of `main`: the call changes no memory, and `main` returns the 32 bytes
    at `0x60`, which it never wrote. -/
theorem main_run (I : ExecutionEnv) (w : World) :
    (runFuncG Guard.none mm ctx [] "main" []).exec I w =
      some (.error (.stop (w.memory.readWithPadding 0x60 32) w)) := by
  rw [runFuncG.eq_1]
  have h1 : mm.func? "main" = some mainF := rfl
  have h2 : mainF.blocks.head? = some mainB := rfl
  simp only [guarded, h1, h2]
  have h3 : mainF.block? mainB.id = some mainB := rfl
  have hb : bind ∅ mainF.params [] = pure ∅ := by simp [bind, mainF]
  simp only [hb, pure_bind]
  rw [runBlocksG.eq_1]
  simp only [h3]
  have hg : ∀ n b, Guard.at Guard.none n b = [] := fun _ _ => rfl
  have t96 : (UInt256.ofNat 96).toNat = 96 := rfl
  have t32 : (UInt256.ofNat 32).toNat = 32 := rfl
  simp [mainB, enter, runBodyG.eq_2, runBodyG.eq_1, hg, evalOperand, bind, g_run, guarded,
    evalWord, evalInt, returnData, t96, t32]

/-! ### The instrumented run -/

def gB' : Block :=
  { id := 0, phis := [], body := [⟨[], .evm .mstore [.imm 256 0x60, .var 0]⟩], term := .ret [.var 0] }
def gF' : Func where
  name := "g"
  params := [(0, .int 256)]
  rets := [.int 256]
  blocks := [gB']
def mm' : Module := { structs := [], funcs := [gF', mainF] }
def G : Guard := [("g", [(0, [[]])])]

theorem prepare_mod : (plan0.prepare mm).1 = mm' := by rfl
theorem prepare_guard : (plan0.prepare mm).2 = G := by decide +kernel

theorem g_run' (I : ExecutionEnv) (w : World) (x : Nat) :
    (runFuncG G mm' ctx [] "g" [.int 256 x]).exec I w =
      some (.ok ([.int 256 (x % W)],
        { w with memory := (UInt256.ofNat (x % W)).toByteArray.write 0 w.memory 0x60 32 })) := by
  rw [runFuncG.eq_1]
  have h1 : mm'.func? "g" = some gF' := rfl
  have h2 : gF'.blocks.head? = some gB' := rfl
  simp only [guarded, h1, h2]
  have h3 : gF'.block? gB'.id = some gB' := rfl
  have hb : bind ∅ gF'.params [Val.int 256 x] = pure ((∅ : Env).insert 0 (.int 256 (x % W))) := bind_one ∅ 0 x
  simp only [hb, pure_bind]
  rw [runBlocksG.eq_1]
  simp only [h3]
  have hg : Guard.at G "g" 0 = [[]] := rfl
  have t96 : (UInt256.ofNat 96).toNat = 96 := rfl
  have t96' : (UInt256.ofNat 0x60).toNat = 96 := rfl
  simp [gB', gF', enter, runBodyG.eq_2, runBodyG.eq_1, hg, evalOperand, bind, guarded, runInst, EvmOp.run,
    Fe.EVM.mstore, evalWord, evalInt, t96]

theorem main_run' (I : ExecutionEnv) (w : World) :
    (runFuncG G mm' ctx [] "main" []).exec I w =
      some (.error (.stop
        (((UInt256.ofNat (0xDEAD % W)).toByteArray.write 0 w.memory 96 32).readWithPadding 96 32)
        { w with memory := (UInt256.ofNat (0xDEAD % W)).toByteArray.write 0 w.memory 96 32 })) := by
  rw [runFuncG.eq_1]
  have h1 : mm'.func? "main" = some mainF := rfl
  have h2 : mainF.blocks.head? = some mainB := rfl
  simp only [guarded, h1, h2]
  have h3 : mainF.block? mainB.id = some mainB := rfl
  have hb : bind ∅ mainF.params [] = pure ∅ := by simp [bind, mainF]
  simp only [hb, pure_bind]
  rw [runBlocksG.eq_1]
  simp only [h3]
  have hg : Guard.at G "main" 0 = [] := rfl
  have hg2 : Guard.at G mainF.name 0 = [] := rfl
  have t96 : (UInt256.ofNat 96).toNat = 96 := rfl
  have t32 : (UInt256.ofNat 32).toNat = 32 := rfl
  simp [mainB, enter, runBodyG.eq_2, runBodyG.eq_1, hg2, evalOperand, bind, g_run', guarded,
    evalWord, evalInt, returnData, t96, t32]

theorem run_eq (prep : Module → Module × Guard) :
    sc.runSectionWith "runtime" .machine prep =
      (do let _ ← runFuncG (prep mm).2 (prep mm).1 ctx [] "main" []; stuck : FeM ByteArray) := by
  rfl

/-- The run of `sc`'s runtime under any plan that prepares `mm` as `mm'` under the guard `G`. -/
theorem spilled_exec (plan : SpillPlan) (h1 : (plan.prepare mm).1 = mm') (h2 : (plan.prepare mm).2 = G)
    (I : ExecutionEnv) (w : World) :
    (sc.runSectionWith "runtime" .machine plan.prepare).exec I w =
      some (.error (.stop
        (((UInt256.ofNat (0xDEAD % W)).toByteArray.write 0 w.memory 96 32).readWithPadding 96 32)
        { w with memory := (UInt256.ofNat (0xDEAD % W)).toByteArray.write 0 w.memory 96 32 })) := by
  rw [run_eq, h1, h2]
  simp only [Fe.M.exec_bind]
  rw [main_run']

theorem plain_exec (I : ExecutionEnv) (w : World) :
    (sc.runSectionWith "runtime" .machine fun m => (m, .none)).exec I w =
      some (.error (.stop (w.memory.readWithPadding 0x60 32) w)) := by
  rw [run_eq]
  simp only [Fe.M.exec_bind]
  have := main_run I w
  simp only [Guard.none] at this ⊢
  rw [this]

theorem endsAs_stop {a b : ByteArray} {w w' : World}
    (h : EndsAs (some (.error (.stop a w))) (some (.error (.stop b w')))) : a = b := by
  cases h <;> rfl

/-- The two runs return different bytes, under any plan that prepares as `plan0` does. -/
theorem not_endsAs (plan : SpillPlan) (h1 : (plan.prepare mm).1 = mm') (h2 : (plan.prepare mm).2 = G)
    (I : ExecutionEnv) (σ : AccountMap) (A : Substate) (feed : List Supply) :
    ¬ EndsAs ((sc.runSectionWith "runtime" .machine fun m => (m, .none)).exec I (World.init σ A feed))
      ((sc.runSectionWith "runtime" .machine plan.prepare).exec I (World.init σ A feed)) := by
  intro h
  rw [plain_exec, spilled_exec plan h1 h2] at h
  have := endsAs_stop h
  have hm : (World.init σ A feed).memory = ByteArray.empty := rfl
  rw [hm] at this
  revert this
  decide +kernel

/-- On every call, the machine IR with its spills, under the plan the walk finds, returns
    `0xDEAD` where the machine IR returns `0`: `FrameSafeAt` is false. -/
theorem not_frameSafeAt (I : ExecutionEnv) (σ : AccountMap) (A : Substate) (feed : List Supply) :
    ¬ FrameSafeAt sc I σ A feed := by
  unfold FrameSafeAt
  show ¬ EndsAs ((sc.runSectionWith "runtime" .machine fun m => (m, .none)).exec I (World.init σ A feed))
    ((sc.runSectionWith "runtime" .machine (sc.spillPlan "runtime").prepare).exec I (World.init σ A feed))
  rw [plan_eq]
  exact not_endsAs plan0 prepare_mod prepare_guard I σ A feed

/-- The same with a reload of `v0` at `g`'s terminator, which the bytes make: the spill store kills
    the value, so no word is protected. -/
def plan1 : SpillPlan := [("g", [⟨0, 0x60, [(0, 1)]⟩])]

theorem not_endsAs_reload (I : ExecutionEnv) (σ : AccountMap) (A : Substate) (feed : List Supply) :
    ¬ EndsAs ((sc.spilledModel (fun _ => []) ).runtime.exec I (World.init σ A feed))
      ((sc.spilledModel fun _ => plan1).runtime.exec I (World.init σ A feed)) := by
  show ¬ EndsAs ((sc.runSectionWith "runtime" .machine fun m => ((SpillPlan.prepare [] m))).exec I (World.init σ A feed))
    ((sc.runSectionWith "runtime" .machine plan1.prepare).exec I (World.init σ A feed))
  have e : (fun m => SpillPlan.prepare [] m) = fun m => (m, Guard.none) := by
    funext m; rfl
  rw [e]
  exact not_endsAs plan1 (by rfl) (by decide +kernel) I σ A feed

end Fe.Sonatina.SpillCex
