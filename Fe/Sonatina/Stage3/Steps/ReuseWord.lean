import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Cfg.Tunnel
import Fe.Sonatina.Cfg.RunFacts
import Fe.Sonatina.Cfg.EnvFacts
import Fe.Sonatina.H.MemoryFacts

/-!
# `reuse_terminal_word_buffers` as a step (`s3/wordterm`)

Sonatina's `reuse_terminal_word_buffers` (`transform/evm/terminal_payload.rs`) turns, in a block,

    p = evm_malloc 32; a = ptr_to_int p i256; …; mstore a w i256; evm_return a 32

into the same block without the store and with `evm_return_word w` for the return (`evm_revert_bare_word w` for the
revert).  The allocation and the cast stay, dead.  So at this step the output allocates what the input does, and the
two end alike: the return of the 32 bytes of `a` is the return of the 32 bytes of the word `w` it stored.

`checkFunc fb fa` checks that the function `fa` after the pass is the function `fb` before it, but for some blocks:
each is the input's, or the input's block of statements `pre ++ [mstore a w i256]` and terminator `evm_return a 32`
(`evm_revert a 32`), where `pre` is the output's block of statements, its terminator `evm_return_word w`
(`evm_revert_bare_word w`), and

- `pre` defines `a` as the address of a 32-byte block (`winOk`: `p = evm_malloc 32`, then `a = p` or
  `a = ptr_to_int p`, neither redefined later in `pre`),
- `w` is an immediate of width 256 in range, or a variable the function declares of type `i256` (the store is stuck
  on a value of another type, and H does not check the width of the word a terminal returns, as for `revertWord`),
- every variable of the function is declared once (`DeclsNodup`).

`checkUpdate` is the step, in the shape of `Tunnel.checkUpdate`: the functions a pass lists, each as it was before the
pass, against the function of its name in the object after it; `checkUpdate_sound` says that the object after the pass,
with those functions put back, is refined by it.  Plugging it into `Group.rawPasses` as the pass's `PassCheck` is a
separate commit.

`reuse_funcSimAt`: the output refines the input as a `FuncSimAt` at equality, the input's calls
answered by the module's own.  The simulation is block by block (`Sim`): equal environments and states, a block that is
the input's run the same way, a block that is not run to its terminator by the shared statements `pre`, after which
the input stores the word in its block (it is there, of 32 bytes, however the statements of `pre` ran: runs never
resize a block, `Cfg/RunFacts.lean`; and the variable holds a value of its type, `Cfg/EnvFacts.lean`) and returns it.
-/

namespace Fe.Sonatina.Stage3.Place.ReuseWord

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The window -/

/-- `s` is `p = evm_malloc 32`. -/
def mallocOf (s : HStmt) : Option Nat :=
  match s.dsts, s.inst with
  | [(p, _)], .base (.malloc (.imm 256 32)) => some p
  | _, _ => none

/-- `s` is `a = ptr_to_int p i256`: the result and the pointer. -/
def castOf (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(a, _)], .base (.cast .ptrToInt (.var p) (.int 256)) => some (a, p)
  | _, _ => none

/-- No statement of `ss` defines `x`. -/
def freeIn (x : Nat) (ss : List HStmt) : Bool := ss.all fun s => s.dsts.all fun d => d.1 != x

/-- `a = ptr_to_int p` is in the list, and not defined again after it. -/
def castOk (a p : Nat) : List HStmt → Bool
  | [] => false
  | s :: rest => (castOf s == some (a, p) && freeIn a rest) || castOk a p rest

/-- The statements define `a` as the address of a 32-byte block: `p = evm_malloc 32`, which no later statement
    defines again, and then `a` is `p` or `a = ptr_to_int p`. -/
def winOk (a : Nat) : List HStmt → Bool
  | [] => false
  | s :: rest =>
    (match mallocOf s with
      | some p => freeIn p rest && (a == p || castOk a p rest)
      | none => false) || winOk a rest

/-- The statement `mstore a w i256`. -/
def storeStmt (a : Nat) (w : Operand) : HStmt := ⟨[], .base (.mstore (.var a) w (.int 256))⟩

/-- The word is of width 256: an immediate in range, or a variable declared `i256`. -/
def wordOk (f : HFunc) : Operand → Bool
  | .imm 256 n => decide (n < 2 ^ 256)
  | .var y => (Cfg.declsOf f).contains (y, .int 256)
  | _ => false

/-- The block `a` of the output is the block `b` of the input with the pair replaced. -/
def changedOk (fb : HFunc) (b a : HBlock) : Bool :=
  match a.term, b.term with
  | .returnWord w, .base (.evmReturn (.var x) (.imm 256 32)) =>
    decide (b.body = a.body ++ [storeStmt x w]) && winOk x a.body && wordOk fb w
  | .revertBareWord w, .base (.evmRevert (.var x) (.imm 256 32)) =>
    decide (b.body = a.body ++ [storeStmt x w]) && winOk x a.body && wordOk fb w
  | _, _ => false

/-- The output's block `a` is the input's block `b`, or the pair's replacement. -/
def blockOk (fb : HFunc) (b a : HBlock) : Bool :=
  b.id == a.id && decide (b.phis = a.phis) && (decide (b = a) || changedOk fb b a)

/-- The function `fa` after the pass is the function `fb` before it, but for the blocks `blockOk` accepts. -/
def checkFunc (fb fa : HFunc) : Bool :=
  fa.name == fb.name && decide (fa.params = fb.params) && decide (fa.rets = fb.rets) &&
    decide (DeclsNodup fb) && (fa.blocks.head?.map (·.id) == fb.blocks.head?.map (·.id)) &&
    fa.blocks.all fun a => match fb.block? a.id with
      | some b => blockOk fb b a
      | none => false

/-! ## Runs of the statements before the pair -/

section run

variable {c : H.Ctx} {I : ExecutionEnv}

/-- A run of statements that halts halts so with more statements after them. -/
theorem body_append_halt {C : CallRel (HLang c I)} {env : (HLang c I).Env} {xs : List H.HStmt} {st : (HLang c I).St}
    {o : (HLang c I).BO} (h : ExecBodyO (HLang c I) C env xs st o) (ys : List H.HStmt) :
    ∀ x, o = .halt x → ExecBodyO (HLang c I) C env (xs ++ ys) st o := by
  induction h with
  | nil => intro x hx; cases hx
  | step hs hb _ ih => intro x hx; exact .step hs hb (ih x hx)
  | halt hs => intro x hx; exact .halt hs
  | call hs ha hc hb _ ih => intro x hx; exact .call hs ha hc hb (ih x hx)
  | callHalt hs ha hc => intro x hx; exact .callHalt hs ha hc

/-- A run of statements that goes on, followed by a run of the rest. -/
theorem body_append_cont {C : CallRel (HLang c I)} {env env₂ : (HLang c I).Env} {xs ys : List H.HStmt}
    {st st₂ : (HLang c I).St} {o : (HLang c I).BO} (h₁ : ExecBodyO (HLang c I) C env xs st (.cont env₂ st₂))
    (h₂ : ExecBodyO (HLang c I) C env₂ ys st₂ o) : ExecBodyO (HLang c I) C env (xs ++ ys) st o := by
  generalize ho : (BOut.cont env₂ st₂ : (HLang c I).BO) = o₁ at h₁
  induction h₁ generalizing env₂ st₂ with
  | nil => cases ho; exact h₂
  | step hs hb _ ih => exact .step hs hb (ih h₂ ho)
  | halt hs => cases ho
  | call hs ha hc hb _ ih => exact .call hs ha hc hb (ih h₂ ho)
  | callHalt hs ha hc => cases ho

/-- What the first statement of a run that goes on did: bound its results, in a state it made (`HStep`) or a call
    the state of which the run took. -/
theorem body_cons_inv {C : CallRel (HLang c I)} {env env' : (HLang c I).Env} {s : H.HStmt} {rest : List H.HStmt}
    {st st' : (HLang c I).St} (h : ExecBodyO (HLang c I) C env (s :: rest) st (.cont env' st')) :
    ∃ vs env₁ st₁, H.bindVals c.structs env s.dsts vs = some env₁ ∧
      ExecBodyO (HLang c I) C env₁ rest st₁ (.cont env' st') ∧
      (HStep c I env st s (.ok vs st₁) ∨ ∃ g as vs', s.inst = .base (.call g as) ∧ C g vs' st (.ret vs st₁)) := by
  cases h with
  | step hs hb hr => exact ⟨_, _, _, hb, hr, .inl hs⟩
  | call hs ha hc hb hr =>
    simp only [hSyn] at hs
    split at hs
    · next g' as' heq =>
      cases hs
      exact ⟨_, _, _, hb, hr, .inr ⟨_, _, _, heq, hc⟩⟩
    · cases hs

theorem foldl_insert_ne {x : Nat} :
    ∀ (l : List ((Nat × Ty) × H.Val)) (env : H.HEnv), (∀ p ∈ l, p.1.1 ≠ x) →
      (l.foldl (fun env p => env.insert p.1.1 p.2) env)[x]? = env[x]?
  | [], _, _ => rfl
  | p :: l, env, h => by
    have hp : p.1.1 ≠ x := h p (List.mem_cons_self ..)
    rw [List.foldl_cons, foldl_insert_ne l _ (fun q hq => h q (List.mem_cons_of_mem _ hq)), insert_get]
    simp [hp]

/-- Binding values to variables other than `x` leaves `x`. -/
theorem bindVals_free {structs : List (String × List Ty)} {env env' : (HLang c I).Env} {dsts : List (Nat × Ty)}
    {vals : List H.Val} {x : Nat} (hb : H.bindVals structs env dsts vals = some env')
    (hx : ∀ d ∈ dsts, d.1 ≠ x) : env'[x]? = env[x]? := by
  unfold H.bindVals at hb
  split at hb
  · cases hb
    exact foldl_insert_ne _ _ fun p hp => hx _ (List.of_mem_zip hp).1
  · cases hb

theorem freeIn_dsts {x : Nat} {s : H.HStmt} {rest : List H.HStmt} (h : freeIn x (s :: rest) = true) :
    (∀ d ∈ s.dsts, d.1 ≠ x) ∧ freeIn x rest = true := by
  simp only [freeIn, List.all_cons, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h ⊢
  exact h

/-- A run of statements that define no `x` leaves `x`. -/
theorem body_frame {C : CallRel (HLang c I)} {x : Nat} {env : (HLang c I).Env} {ss : List H.HStmt} {st : (HLang c I).St}
    {o : (HLang c I).BO} (h : ExecBodyO (HLang c I) C env ss st o) :
    freeIn x ss = true → ∀ env' st', o = .cont env' st' → env'[x]? = env[x]? := by
  induction h with
  | nil => intro _ env' st' h; cases h; rfl
  | step hs hb _ ih =>
    intro hf env' st' h
    obtain ⟨h1, h2⟩ := freeIn_dsts hf
    rw [ih h2 env' st' h]
    exact bindVals_free hb h1
  | halt hs => intro _ env' st' h; cases h
  | call hs ha hc hb _ ih =>
    intro hf env' st' h
    obtain ⟨h1, h2⟩ := freeIn_dsts hf
    rw [ih h2 env' st' h]
    exact bindVals_free hb h1
  | callHalt hs ha hc => intro _ env' st' h; cases h

/-! ### The window: the block is there, of 32 bytes, and the address names it -/

theorem mallocOf_spec {s : H.HStmt} {p : Nat} (h : mallocOf s = some p) :
    ∃ t, s.dsts = [(p, t)] ∧ s.inst = .base (.malloc (.imm 256 32)) := by
  unfold mallocOf at h
  split at h
  · next q t h1 h2 => cases h; exact ⟨t, h1, h2⟩
  · cases h

theorem castOf_spec {s : H.HStmt} {a p : Nat} (h : castOf s = some (a, p)) :
    ∃ t, s.dsts = [(a, t)] ∧ s.inst = .base (.cast .ptrToInt (.var p) (.int 256)) := by
  unfold castOf at h
  split at h
  · next q t r h1 h2 => cases h; exact ⟨t, h1, h2⟩
  · cases h

theorem mem256 : 256 ∈ H.widths := by decide

theorem value256 : H.Ty.value (.int 256) = true := by decide

theorem world_write (st : H.State) (r : H.Range) (cs : List H.MByte) : (st.write r cs).world = st.world := by
  cases r <;> rfl

/-- `p = evm_malloc 32` binds a pointer to a new block of 32 bytes. -/
theorem malloc_step {env : (HLang c I).Env} {st st₁ : H.State} {s : H.HStmt} {p : Nat} {vs : List H.Val}
    (hm : mallocOf s = some p) (h : HStep c I env st s (.ok vs st₁)) :
    vs = [.ptr st.blocks.size 0] ∧ st₁.dims st.blocks.size = some (32, 32) := by
  obtain ⟨t, -, hi⟩ := mallocOf_spec hm
  cases h with
  | ok h => rw [hi] at h; simp [H.stepInst] at h
  | alloca hs => rw [hi] at hs; cases hs
  | objAlloc hs => rw [hi] at hs; cases hs
  | malloc hs hv hsc hbud ha hf =>
    rw [hi] at hs
    cases hs
    simp only [H.evalOp, Option.some.injEq] at hv
    subst hv
    refine ⟨rfl, ?_⟩
    simp only [H.State.word, H.Val.word] at ha hf
    simp [H.State.dims, H.alloc_get?, hf, H.State.word, H.Val.word]

/-- `a = ptr_to_int p i256` of a pointer `p` binds `a` to it. -/
theorem cast_step {env : (HLang c I).Env} {st st₁ : H.State} {s : H.HStmt} {a p k : Nat} {vs : List H.Val}
    (hm : castOf s = some (a, p)) (hp : env[p]? = some (.ptr k 0))
    (h : HStep c I env st s (.ok vs st₁)) : vs = [.ptr k 0] ∧ st₁ = st := by
  obtain ⟨t, -, hi⟩ := castOf_spec hm
  cases h with
  | ok h =>
    rw [hi] at h
    simp [H.stepInst, H.evalOp, hp, H.Val.isScalar, H.castVal, H.Ty.value, mem256] at h
    exact ⟨h.1.symm, h.2.symm⟩
  | alloca hs => rw [hi] at hs; cases hs
  | objAlloc hs => rw [hi] at hs; cases hs
  | malloc hs => rw [hi] at hs; cases hs

theorem bindVals_get_self {structs : List (String × List Ty)} {env env₁ : H.HEnv} {a : Nat} {t : Ty}
    {v : H.Val} (hb : H.bindVals structs env [(a, t)] [v] = some env₁) : env₁[a]? = some v := by
  unfold H.bindVals at hb
  split at hb
  · cases hb
    simp
  · cases hb

/-- A run of statements in which `p` is `a`'s source: from the pointer `p` holds, `a = ptr_to_int p` binds it. -/
theorem cast_run {C : CallRel (HLang c I)} {a p k : Nat} :
    ∀ (l : List H.HStmt) {env env' : (HLang c I).Env} {st st' : (HLang c I).St},
      castOk a p l = true → freeIn p l = true → env[p]? = some (.ptr k 0) →
      ExecBodyO (HLang c I) C env l st (.cont env' st') → env'[a]? = some (.ptr k 0)
  | [], _, _, _, _, hc, _, _, _ => by simp [castOk] at hc
  | s :: rest, env, env', st, st', hc, hf, hp, hr => by
    obtain ⟨vs, env₁, st₁, hb, hr', hs⟩ := body_cons_inv hr
    obtain ⟨hf1, hf2⟩ := freeIn_dsts hf
    have hp₁ : env₁[p]? = some (.ptr k 0) := by rw [bindVals_free hb hf1]; exact hp
    simp only [castOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨hco, hfa⟩ | hc
    · obtain ⟨t, hd, hi⟩ := castOf_spec hco
      rcases hs with hs | ⟨g, as, vs', hi', -⟩
      · obtain ⟨rfl, -⟩ := cast_step hco hp hs
        rw [hd] at hb
        rw [body_frame hr' hfa env' st' rfl]
        exact bindVals_get_self hb
      · rw [hi] at hi'; cases hi'
    · exact cast_run rest hc hf2 hp₁ hr'

/-- A run of statements that define `a` as the address of a 32-byte block leaves `a` a pointer to a block of 32
    bytes (the pointer is `p`'s or its cast: `a = ptr_to_int p`). -/
theorem win_run {C : CallRel (HLang c I)} (hCe : CallExt C) {a : Nat} :
    ∀ (l : List H.HStmt) {env env' : (HLang c I).Env} {st st' : (HLang c I).St},
      winOk a l = true → ExecBodyO (HLang c I) C env l st (.cont env' st') →
      ∃ k, env'[a]? = some (.ptr k 0) ∧ st'.dims k = some (32, 32)
  | [], _, _, _, _, hw, _ => by simp [winOk] at hw
  | s :: rest, env, env', st, st', hw, hr => by
    obtain ⟨vs, env₁, st₁, hb, hr', hs⟩ := body_cons_inv hr
    simp only [winOk, Bool.or_eq_true] at hw
    rcases hw with hw | hw
    · rcases hm : mallocOf s with _ | p
      · rw [hm] at hw; cases hw
      rw [hm] at hw
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hw
      obtain ⟨hfp, hap⟩ := hw
      obtain ⟨t, hdst, hi⟩ := mallocOf_spec hm
      rcases hs with hs | ⟨g, as, vs', hi', -⟩
      · obtain ⟨rfl, hd⟩ := malloc_step hm hs
        rw [hdst] at hb
        have hp : env₁[p]? = some (.ptr st.blocks.size 0) := bindVals_get_self hb
        have hp' : env'[p]? = some (.ptr st.blocks.size 0) := by
          rw [body_frame hr' hfp env' st' rfl]; exact hp
        have hext := ExecBodyO.ext hCe hr' env' st' rfl
        have hlt : st.blocks.size < st₁.blocks.size := by
          have := hd
          simp only [H.State.dims, Option.map_eq_some_iff] at this
          obtain ⟨blk, hblk, -⟩ := this
          exact (Array.getElem?_eq_some_iff.mp hblk).1
        have hd' : st'.dims st.blocks.size = some (32, 32) := (hext.2 _ hlt).trans hd
        rcases hap with hap | hap
        · subst hap
          exact ⟨_, hp', hd'⟩
        · exact ⟨_, cast_run rest hap hfp hp hr', hd'⟩
      · rw [hi] at hi'; cases hi'
    · exact win_run hCe rest hw hr'

/-! ### Storing the word and returning it -/

theorem dims_lt {st : H.State} {k n m : Nat} (hd : st.dims k = some (n, m)) :
    ∃ blk, st.blocks[k]? = some blk ∧ blk.size = n ∧ blk.bytes.size = m := by
  simp only [H.State.dims, Option.map_eq_some_iff, Prod.mk.injEq] at hd
  obtain ⟨blk, hblk, h1, h2⟩ := hd
  exact ⟨blk, hblk, h1, h2⟩

/-- A range of at most the size of the block is the block's, from its start. -/
theorem range_of_dims {st : H.State} {k n m len : Nat} (hd : st.dims k = some (n, m)) (hl : len ≤ n)
    (hlen : len ≠ 0) (hw : len < 2 ^ 256) : st.range (.ptr k 0) len = some (.at k 0) := by
  obtain ⟨blk, hblk, rfl, -⟩ := dims_lt hd
  simp [H.State.range, hlen, hblk, hl, hw, -Nat.reducePow]

/-- The bytes read back from the 32 cells of a scalar stored at the start of a block of 32 bytes are the word's. -/
theorem readBytes_after_store {st : H.State} {k : Nat} (hd : st.dims k = some (32, 32)) {v : H.Val}
    (hv : v.isScalar = true) :
    (st.write (.at k 0) v.cells).readBytes (.at k 0) 32 = some (H.wordBytes (st.word v)) := by
  obtain ⟨blk, hblk, -, hsz⟩ := dims_lt hd
  have hb : k < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
  have hblk' : st.blocks[k] = blk := (Array.getElem?_eq_some_iff.mp hblk).2
  have hlen := H.cells_length v hv
  have hcells : (st.write (.at k 0) v.cells).cells (.at k 0) 32 = v.cells := by
    have hb' : k < (st.write (.at k 0) v.cells).blocks.size := by rw [H.write_blocks_size]; exact hb
    simp only [H.State.cells]
    rw [H.cellsAt_eq hb']
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      have hi : i < 32 := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [Nat.zero_add, H.cell_write st k 0 v.cells k i hb (by rw [hlen, hblk']; omega)]
      simp [List.getElem?_eq_getElem (by omega : i < v.cells.length)]
  unfold H.State.readBytes
  rw [hcells, H.addrOf_write, H.cells_val st v hv]
  simp [Reasoning.Theory.byteArray_toList_eq]

/-- `mstore a w i256` of a word that fits, into the block `a` points to. -/
theorem store_step {env : H.HEnv} {st : H.State} {a k : Nat} {w : Operand} {v : H.Val}
    (ha : env[a]? = some (.ptr k 0)) (hd : st.dims k = some (32, 32)) (hv : H.evalOp env w = some v)
    (hf : v.fits (.int 256) = true) :
    H.stepInst c I env st (storeStmt a w).inst = .ok [] (st.write (.at k 0) v.cells) := by
  have hr := range_of_dims hd (le_refl 32) (by omega) (by norm_num)
  have ha' : H.evalOp env (.var a) = some (.ptr k 0) := ha
  simp [storeStmt, H.stepInst, ha', hv, H.Val.isScalar, hf, hr, value256]

/-- `evm_return a 32` after the store: the 32 bytes of the word, the state's world. -/
theorem return_step {env : H.HEnv} {st : H.State} {a k : Nat} {v : H.Val}
    (ha : env[a]? = some (.ptr k 0)) (hd : st.dims k = some (32, 32)) (hs : v.isScalar = true) :
    H.stepTerm I env (st.write (.at k 0) v.cells) (.base (.evmReturn (.var a) (.imm 256 32))) =
      .halt (.ends (.error (.stop (H.wordBytes (st.word v)) st.world))) := by
  have hd' : (st.write (.at k 0) v.cells).dims k = some (32, 32) := by rw [H.dims_write]; exact hd
  have hr := range_of_dims hd' (le_refl 32) (by omega) (by norm_num)
  simp [H.stepTerm, H.evalOp, ha, H.Val.isScalar, H.State.word, H.Val.word, hr, readBytes_after_store hd hs, world_write]

/-- `evm_revert a 32` after the store. -/
theorem revert_step {env : H.HEnv} {st : H.State} {a k : Nat} {v : H.Val}
    (ha : env[a]? = some (.ptr k 0)) (hd : st.dims k = some (32, 32)) (hs : v.isScalar = true) :
    H.stepTerm I env (st.write (.at k 0) v.cells) (.base (.evmRevert (.var a) (.imm 256 32))) =
      .halt (.ends (.error (.revert (H.wordBytes (st.word v))))) := by
  have hd' : (st.write (.at k 0) v.cells).dims k = some (32, 32) := by rw [H.dims_write]; exact hd
  have hr := range_of_dims hd' (le_refl 32) (by omega) (by norm_num)
  simp [H.stepTerm, H.evalOp, ha, H.Val.isScalar, H.State.word, H.Val.word, hr, readBytes_after_store hd hs]

/-! ## The simulation -/

/-- What `changedOk` accepts. -/
theorem changedOk_spec {fb : HFunc} {b a : HBlock} (h : changedOk fb b a = true) :
    ∃ x w, b.body = a.body ++ [storeStmt x w] ∧ winOk x a.body = true ∧ wordOk fb w = true ∧
      ((a.term = .returnWord w ∧ b.term = .base (.evmReturn (.var x) (.imm 256 32))) ∨
       (a.term = .revertBareWord w ∧ b.term = .base (.evmRevert (.var x) (.imm 256 32)))) := by
  unfold changedOk at h
  split at h
  · next w x h1 h2 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨x, w, h.1.1, h.1.2, h.2, .inl ⟨h1, h2⟩⟩
  · next w x h1 h2 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨x, w, h.1.1, h.1.2, h.2, .inr ⟨h1, h2⟩⟩
  · cases h

/-- The word terminal of the output halts with the 32 bytes of its operand's word. -/
theorem wordTerm_halts {env : H.HEnv} {st : H.State} {w : Operand} {r : TRes H.Val H.State H.Outcome}
    (h : (HLang c I).term env st (.returnWord w) r) :
    ∃ v, H.evalOp env w = some v ∧ v.isScalar = true ∧
      r = .halt (.ends (.error (.stop (H.wordBytes (st.word v)) st.world))) := by
  have h' : hTRes st (H.stepTerm I env st (.returnWord w)) = some r := h
  simp only [H.stepTerm] at h'
  split at h'
  · next v hv =>
    split at h'
    · next hs => exact ⟨v, hv, hs, by simpa [hTRes] using h'.symm⟩
    · simp [hTRes] at h'
  · simp [hTRes] at h'

theorem wordTermRevert_halts {env : H.HEnv} {st : H.State} {w : Operand} {r : TRes H.Val H.State H.Outcome}
    (h : (HLang c I).term env st (.revertBareWord w) r) :
    ∃ v, H.evalOp env w = some v ∧ v.isScalar = true ∧
      r = .halt (.ends (.error (.revert (H.wordBytes (st.word v))))) := by
  have h' : hTRes st (H.stepTerm I env st (.revertBareWord w)) = some r := h
  simp only [H.stepTerm] at h'
  split at h'
  · next v hv =>
    split at h'
    · next hs => exact ⟨v, hv, hs, by simpa [hTRes] using h'.symm⟩
    · simp [hTRes] at h'
  · simp [hTRes] at h'

theorem wordOk_imm {fb : HFunc} {bits n : Nat} (h : wordOk fb (.imm bits n) = true) : bits = 256 ∧ n < 2 ^ 256 := by
  by_cases hb : bits = 256
  · subst hb
    refine ⟨rfl, ?_⟩
    simpa [wordOk] using h
  · exfalso
    unfold wordOk at h
    split at h <;> simp_all

/-- A value of a variable declared `i256` fits `i256`; an immediate in range does. -/
theorem word_fits {fb : HFunc} {w : Operand} {env : H.HEnv} {v : H.Val}
    (hw : wordOk fb w = true) (hfit : EnvFits c.structs fb env) (hv : H.evalOp env w = some v)
    (hs : v.isScalar = true) : v.fits (.int 256) = true := by
  cases w with
  | imm bits n =>
    obtain ⟨rfl, hn⟩ := wordOk_imm hw
    simp only [H.evalOp, Option.some.injEq] at hv
    subst hv
    simpa [H.Val.fits] using hn
  | var y =>
    have hy : (y, Ty.int 256) ∈ Cfg.declsOf fb := List.mem_of_elem_eq_true hw
    have := hfit y (.int 256) v hy hv
    cases v with
    | int bits n => simpa [H.Val.fitsIn, H.Val.fits] using this
    | ptr b o => simpa [H.Val.fitsIn, H.Val.fits] using this
    | agg fs => simp [H.Val.isScalar] at hs
    | cref ty g p => simp [H.Val.isScalar] at hs

theorem oneBlock_congr {C : CallRel (HLang c I)} {f f' : HFunc} {s : (HLang c I).BState}
    {n : Next (HLang c I)} (hf : f'.block? s.2.2.1 = f.block? s.2.2.1)
    (h : OneBlock (HLang c I) C f' s n) : OneBlock (HLang c I) C f s n := by
  obtain ⟨e, p, id, st⟩ := s
  have hf' : hSyn.block? f' id = hSyn.block? f id := hf
  cases h with
  | goto hb he hbody ht => exact .goto (hf' ▸ hb) he hbody ht
  | ret hb he hbody ht => exact .ret (hf' ▸ hb) he hbody ht
  | halt hb he hbody ht => exact .halt (hf' ▸ hb) he hbody ht
  | bodyHalt hb he hbody => exact .bodyHalt (hf' ▸ hb) he hbody

theorem enter_congr {e : H.HEnv} {p : Option Nat} {b b' : HBlock} (h : b.phis = b'.phis) :
    (HLang c I).enter e p b = (HLang c I).enter e p b' := by
  unfold Lang.enter
  have : hSyn.phis b = hSyn.phis b' := h
  rw [this]

/-- A function that `checkFunc` accepts refines the input's: block by block. -/
theorem reuse_sim {fb fa : HFunc} (hc : checkFunc fb fa = true) {C' C : CallRel (HLang c I)}
    (hC : CallLe (Rel.eq (HLang c I)) C' C) (hCe : CallExt C) {args : List H.Val} {st : H.State}
    {o' : (HLang c I).FO} (h : ExecFuncO (HLang c I) C' fa args st o') :
    ∃ o, ExecFuncO (HLang c I) C fb args st o ∧ ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ o' = o) := by
  simp only [checkFunc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hname, hparams⟩, hrets⟩, hnd⟩, hentry⟩, hblocks⟩ := hc
  let Q : (HLang c I).BState → (HLang c I).BState → Prop := fun s' s =>
    s' = s ∧ EnvFits c.structs fb s.1
  have sim : Sim (HLang c I) C' C fa fb Q Eq := by
    intro s' s n' ⟨hs, hfit⟩ h₁
    subst hs
    obtain ⟨e, p, b, st₁⟩ := s'
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    have hmem : ob ∈ fa.blocks := List.mem_of_find?_eq_some hob
    have hid : ob.id = b := by
      have h := List.find?_some hob
      simp only [beq_iff_eq] at h
      exact h
    obtain ⟨bb, hbb, hbo⟩ : ∃ bb, fb.block? ob.id = some bb ∧ blockOk fb bb ob = true := by
      have hok := hblocks ob hmem
      cases hh : fb.block? ob.id with
      | none => rw [hh] at hok; cases hok
      | some bb => rw [hh] at hok; exact ⟨bb, rfl, hok⟩
    rw [hid] at hbb
    have hbm : bb ∈ fb.blocks := List.mem_of_find?_eq_some hbb
    simp only [blockOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at hbo
    obtain ⟨⟨hbid, hphis⟩, hcase⟩ := hbo
    rcases hcase with heq | hch
    · -- the block is the input's: it runs the same way
      subst heq
      have hf : fa.block? b = fb.block? b := by rw [hbb]; exact hob
      have h₁' : OneBlock (HLang c I) C' fb (e, p, b, st₁) n' := oneBlock_congr hf h₁
      rcases h₁'.fund (Rel.eq_fund _) hC () (e, p, b, st₁) ⟨rfl, rfl, rfl, rfl⟩ with
        ⟨x, hx, h₂⟩ | ⟨n, h₂, hn⟩
      · exact .inl ⟨x, hx, .done h₂⟩
      · right
        cases n' with
        | next t' =>
          cases n with
          | next t =>
            obtain ⟨ρ', hle, hcfg⟩ := hn
            obtain ⟨h1, h2, h3, h4⟩ := hcfg
            obtain ⟨e', p', b', s'⟩ := t'
            obtain ⟨e₂, p₂, b₂, s₂⟩ := t
            have h3' : e' = e₂ := h3
            have h4' : s' = s₂ := h4
            simp only at h1 h2
            subst h1 h2 h3' h4'
            exact ⟨_, ⟨rfl, EnvFits.oneBlock hnd h₂ hfit _ rfl⟩, fun o ho => .next h₂ ho⟩
          | done o => exact hn.elim
        | done o₁ =>
          cases n with
          | next t => exact hn.elim
          | done o => exact ⟨o, .done h₂, Rel.eqWith_fres hn⟩
    · -- the block ends in a word terminal where the input stores the word and returns (reverts) it
      obtain ⟨x, w, hbody, hwin, hword, hterm⟩ := changedOk_spec hch
      have he₁ : (HLang c I).enter e p bb = some e₁' := by
        rw [enter_congr (c := c) (I := I) hphis]; exact he₁'
      have hfit₁ := EnvFits.enter hnd hbm hfit he₁
      have hbb' : hSyn.block? fb b = some bb := hbb
      have hbodyb : hSyn.body bb = hSyn.body ob ++ [storeStmt x w] := hbody
      rcases hrest with ⟨x', hbody', rfl⟩ | ⟨e₂', st₂', r', hbody', ht', rfl⟩
      · -- the shared statements halt
        obtain ⟨bo, hbo, hbr⟩ := hbody'.fund (Rel.eq_fund _) hC () e₁' st₁ rfl rfl
        rcases hbr with ⟨x₀, rfl, hx₀⟩ | hbr
        · exact .inl ⟨x₀, hx₀, .done (.bodyHalt hbb he₁ (hbodyb ▸ body_append_halt hbo _ x₀ rfl))⟩
        · cases bo with
          | cont _ _ => simp [Rel.bres] at hbr
          | halt x₀ =>
            have hx₀ : x' = x₀ := hbr
            subst hx₀
            exact .inr ⟨_, .done (.bodyHalt hbb he₁ (hbodyb ▸ body_append_halt hbo _ x' rfl)), rfl⟩
      · -- the shared statements go on, and then the word terminal
        obtain ⟨bo, hbo, hbr⟩ := hbody'.fund (Rel.eq_fund _) hC () e₁' st₁ rfl rfl
        rcases hbr with ⟨x₀, rfl, hx₀⟩ | hbr
        · exact .inl ⟨x₀, hx₀, .done (.bodyHalt hbb he₁ (hbodyb ▸ body_append_halt hbo _ x₀ rfl))⟩
        cases bo with
        | halt _ => simp [Rel.bres] at hbr
        | cont e₂ st₂ =>
          obtain ⟨ρ₂, hle₂, he₂, hst₂⟩ := hbr
          have hee : e₂' = e₂ := he₂
          have hss : st₂' = st₂ := hst₂
          subst hee hss
          have hfit₂ := EnvFits.execBodyO hnd hbm hbo
            (fun s hs => by rw [show bb.body = ob.body ++ [storeStmt x w] from hbody]; exact List.mem_append_left _ hs)
            hfit₁ _ _ rfl
          obtain ⟨k, ha, hd⟩ := win_run hCe ob.body hwin hbo
          rcases hterm with ⟨hot, hbt⟩ | ⟨hot, hbt⟩
          · have ht'' : (HLang c I).term e₂' st₂' (.returnWord w) r' := by
              rw [← hot]; exact ht'
            obtain ⟨v, hv, hs, rfl⟩ := wordTerm_halts ht''
            have hf := word_fits hword hfit₂ hv hs
            have hbody₃ : ExecBodyO (HLang c I) C e₁' (hSyn.body bb) st₁
                (.cont e₂' (st₂'.write (.at k 0) v.cells)) := by
              rw [hbodyb]
              refine body_append_cont hbo (.step (.ok (store_step ha hd hv hf)) ?_ .nil)
              show H.bindVals c.structs e₂' [] [] = some e₂'
              simp [H.bindVals]
            have ht₃ : (HLang c I).term e₂' (st₂'.write (.at k 0) v.cells) (hSyn.term bb)
                (.halt (.ends (.error (.stop (H.wordBytes (st₂'.word v)) st₂'.world)))) := by
              show hTRes _ (H.stepTerm I _ _ bb.term) = _
              rw [hbt, return_step ha hd hs]
              rfl
            exact .inr ⟨_, .done (OneBlock.of_term (Y := hSyn) hbb' he₁ hbody₃ ht₃), rfl⟩
          · have ht'' : (HLang c I).term e₂' st₂' (.revertBareWord w) r' := by
              rw [← hot]; exact ht'
            obtain ⟨v, hv, hs, rfl⟩ := wordTermRevert_halts ht''
            have hf := word_fits hword hfit₂ hv hs
            have hbody₃ : ExecBodyO (HLang c I) C e₁' (hSyn.body bb) st₁
                (.cont e₂' (st₂'.write (.at k 0) v.cells)) := by
              rw [hbodyb]
              refine body_append_cont hbo (.step (.ok (store_step ha hd hv hf)) ?_ .nil)
              show H.bindVals c.structs e₂' [] [] = some e₂'
              simp [H.bindVals]
            have ht₃ : (HLang c I).term e₂' (st₂'.write (.at k 0) v.cells) (hSyn.term bb)
                (.halt (.ends (.error (.revert (H.wordBytes (st₂'.word v)))))) := by
              show hTRes _ (H.stepTerm I _ _ bb.term) = _
              rw [hbt, revert_step ha hd hs]
              rfl
            exact .inr ⟨_, .done (OneBlock.of_term (Y := hSyn) hbb' he₁ hbody₃ ht₃), rfl⟩
  -- the entry
  obtain ⟨e₀', env', he₀', hp', hr'⟩ := h
  have he₀'' : fa.blocks.head? = some e₀' := he₀'
  rcases hh : fb.blocks.head? with _ | e₀
  · rw [he₀'', hh] at hentry; simp at hentry
  rw [he₀'', hh] at hentry
  have hid : e₀'.id = e₀.id := by simpa using hentry
  have hp : (HLang c I).bindV {} (hSyn.params fb) args = some env' := by
    show H.bindVals c.structs {} fb.params args = some env'
    rw [← hparams]; exact hp'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env', none, hSyn.bid e₀', st) ⟨rfl, EnvFits.entry hnd hp⟩
  refine ⟨o, ⟨e₀, env', hh, hp, ?_⟩, hor⟩
  have : hSyn.bid e₀' = hSyn.bid e₀ := hid
  rw [← this]; exact ho

/-- The function the check accepts is a `FuncSimAt` of the input's, at equality, the input's calls the module's. -/
theorem reuse_funcSimAt {P : String → Option HFunc} {fb fa : HFunc} (hc : checkFunc fb fa = true) :
    FuncSimAt (HLang c I) (Rel.eq _) (ExecFunc (HLang c I) P) fa fb := by
  intro C' hC ρ args' args st' st o' ha hs h
  obtain rfl := Rel.eqWith_vals ha
  obtain rfl : st' = st := hs
  obtain ⟨o, ho, hor⟩ := reuse_sim hc hC ExecFunc.ext_calls h
  refine ⟨o, ho, ?_⟩
  rcases hor with hx | rfl
  · exact .inl hx
  · exact .inr (Rel.eqWith_fres_refl _)

end run

/-! ## The step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pass's rewrite of it. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eq (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl) (fun _ out out₀ hh => ?_) rfl rfl rfl rfl fun g f' hg => ?_
  · obtain rfl : out = out₀ := hh
    exact OutRefines.refl out
  have hname : f'.name = g := by simpa using List.find?_some hg
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (Rel.eq_fund _) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (Rel.eq_fund _) f' _
    · exact reuse_funcSimAt hc

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why the output's block `a` is not accepted. -/
def whyBlock (fb : HFunc) (a : HBlock) : Option String :=
  match fb.block? a.id with
  | none => some s!"block{a.id} is not a block of the input"
  | some b =>
    if !decide (b.phis = a.phis) then some s!"block{a.id}: the phis differ"
    else if decide (b = a) then none
    else match a.term, b.term with
      | .returnWord w, .base (.evmReturn (.var x) (.imm 256 32))
      | .revertBareWord w, .base (.evmRevert (.var x) (.imm 256 32)) =>
        if !decide (b.body = a.body ++ [storeStmt x w]) then
          some s!"block{a.id}: the input's statements are not the output's and the store of the word"
        else if !winOk x a.body then
          some s!"block{a.id}: the store's address is not a 32-byte evm_malloc of the block (or its ptr_to_int)"
        else if !wordOk fb w then
          some s!"block{a.id}: the word is neither an i256 variable nor an immediate of width 256 in range"
        else none
      | _, _ => some s!"block{a.id}: the block differs, and is not the replacement of the return or revert of 32 bytes"

/-- Why `checkFunc fb fa` fails. -/
def whyFunc (fb fa : HFunc) : Option String :=
  if fa.name != fb.name then some "the function names differ"
  else if !decide (fa.params = fb.params) then some "the parameters differ"
  else if !decide (fa.rets = fb.rets) then some "the return types differ"
  else if !decide (DeclsNodup fb) then some "a variable is declared twice"
  else if fa.blocks.head?.map (·.id) != fb.blocks.head?.map (·.id) then some "the entry blocks differ"
  else fa.blocks.findSome? (whyBlock fb)

/-- Why `secCheckUpdate S' pre` fails: the function and the reason. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' => if decide (f' = f) then none else (whyFunc f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map fun d => ("init", d)) <|> ((whySec h'.runtime runtime).map fun d => ("runtime", d))

/-- The code reads each global of `h'`'s sections at its symbol, so it does those of `h'` with the functions put back:
    putting functions back keeps the globals, struct types and symbols (the three things `GlobalsRead` reads). -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

end Fe.Sonatina.Stage3.Place.ReuseWord
