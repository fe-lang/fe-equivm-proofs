import Fe.Sonatina.Cfg.MiniAdce
import Fe.Sonatina.Cfg.Tunnel

/-!
# Cutting a block after a call that never returns (`s3/merge`)

`CfgCleanup`'s `trim_after_noreturn_call` (`optim/cfg_cleanup.rs`), the one edit of the second cleanup
pass (`post_evm_legalize_cfg_cleanup`) that the removal and merging of blocks (`Cfg/MergeCheck.lean`)
does not cover: where a block calls a function whose effects say it never returns to its caller
(`func_behavior`, `noreturn`), everything after the call is dropped and the block ends in
`unreachable`.  At `-O0` every pair of the pass is this and nothing else (66 function steps, one block
each, no block removed: `s3/merge/HANDOFF.md`).

**The check.**  `checkTrimH nr f f'`: the two functions have the same name, parameters and return types,
the same blocks in the same order, and each output block is the input's or is cut after a call (`trimBlock`):
the same id and phis, the output's statements a nonempty prefix of the input's that ends in a call to a
function `g` with `nr g`, and the terminator `unreachable`.  `nr` says which functions never return: the
section-level check (`Stage3/Steps/Trim.lean`) takes it from the input section, as the functions with
no `return` terminator at all (`neverReturns`).  The compiler's effect analysis knows more (a function
whose every `return` follows a call that never returns), and `func_behavior`'s record is not read: the
fact is proved of the module, not trusted of the record.

**The proof.**  `trim_funcSimAt`: an accepted pair is a `FuncSimAt` the input's calls `C`, for any `C`
that never returns from a function `nr` names (`NeverRet`): the output block's run is the input's as
far as the call; the call's answer in the input is a halt (the output's call returned, so the input's
call, which cannot return, halts with an excuse by `CallLe`), or the output halts there.  `neverRet_module`:
a function with no `return` terminator never returns in the module's own runs, by depth.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-! ## The check -/

/-- A terminator that is not a `return`. -/
def noRet : H.HTerm → Bool
  | .base (.ret _) => false
  | _ => true

/-- The functions of `M` with no `return` terminator: they never return. -/
def neverReturns (M : H.HModule) (g : String) : Bool :=
  match M.func? g with
  | some f => f.blocks.all fun b => noRet b.term
  | none => false

/-- The callee of a call statement. -/
def calleeOf (s : H.HStmt) : Option String :=
  match s.inst with
  | .base (.call g _) => some g
  | _ => none

theorem calleeOf_spec {s : H.HStmt} {g : String} (h : calleeOf s = some g) :
    ∃ as, s.inst = .base (.call g as) := by
  unfold calleeOf at h
  split at h
  · next g' as heq => cases h; exact ⟨as, heq⟩
  · cases h

/-- The output block is the input's cut after a call to a function that never returns, and ended with
    `unreachable`, or the input's. -/
def trimBlock (nr : String → Bool) (b b' : H.HBlock) : Bool :=
  decide (b' = b) ||
    (b'.id == b.id && decide (b'.phis = b.phis) && decide (b'.term = .base .unreachable) &&
      (match b'.body.getLast?.bind calleeOf with
        | some g => nr g
        | none => false) &&
      decide (b.body.take b'.body.length = b'.body))

def trimBlocks (nr : String → Bool) : List H.HBlock → List H.HBlock → Bool
  | [], [] => true
  | b :: bs, b' :: bs' => b'.id == b.id && trimBlock nr b b' && trimBlocks nr bs bs'
  | _, _ => false

/-- The check of cutting blocks after calls to functions that never return, from `f` to `f'`. -/
def checkTrimH (nr : String → Bool) (f f' : H.HFunc) : Bool :=
  f'.name == f.name && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
    trimBlocks nr f.blocks f'.blocks

/-! ## What the check says -/

/-- The output block is the input's cut after a call: the statements are a prefix that ends in the
    call, the rest are the input's. -/
structure Trimmed (nr : String → Bool) (b b' : H.HBlock) : Prop where
  id : b'.id = b.id
  phis : b'.phis = b.phis
  term : b'.term = .base .unreachable
  cut : ∃ (pre : List H.HStmt) (s : H.HStmt) (g : String) (as : List Operand) (rest : List H.HStmt),
    b'.body = pre ++ [s] ∧ s.inst = .base (.call g as) ∧ nr g = true ∧ b.body = pre ++ [s] ++ rest

theorem trimBlock_spec {nr : String → Bool} {b b' : H.HBlock} (h : trimBlock nr b b' = true) :
    b' = b ∨ Trimmed nr b b' := by
  unfold trimBlock at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact .inl (of_decide_eq_true h)
  · refine .inr ?_
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hid, hphis⟩, hterm⟩, hlast⟩, htake⟩ := h
    rcases hl : b'.body.getLast? with _ | s
    · rw [hl] at hlast; cases hlast
    rw [hl] at hlast
    obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.1 hl
    rcases hg : calleeOf s with _ | g
    · simp only [Option.bind_some, hg] at hlast; cases hlast
    · simp only [Option.bind_some, hg] at hlast
      obtain ⟨as, has⟩ := calleeOf_spec hg
      have hsplit : b.body = b'.body ++ b.body.drop b'.body.length := by
        have := List.take_append_drop b'.body.length b.body
        rw [htake] at this
        exact this.symm
      refine ⟨hid, hphis, hterm, pre, s, g, as, b.body.drop b'.body.length, hpre, has, hlast, ?_⟩
      calc b.body = b'.body ++ b.body.drop b'.body.length := hsplit
        _ = pre ++ [s] ++ b.body.drop b'.body.length := by rw [hpre]

theorem trimBlocks_find {nr : String → Bool} :
    ∀ {bs bs' : List H.HBlock}, trimBlocks nr bs bs' = true → ∀ {n : Nat} {ob : H.HBlock},
      bs'.find? (·.id == n) = some ob → ∃ ib, bs.find? (·.id == n) = some ib ∧ trimBlock nr ib ob = true
  | [], [], _, n, ob, h => by simp at h
  | b :: bs, b' :: bs', h, n, ob, hf => by
    simp only [trimBlocks, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hid, hb⟩, hrest⟩ := h
    rw [List.find?_cons] at hf ⊢
    by_cases hn : (b'.id == n) = true
    · simp only [hn, Option.some.injEq] at hf
      have hn' : (b.id == n) = true := by rw [← hid]; exact hn
      subst hf
      exact ⟨b, by simp [hn'], hb⟩
    · have hn' : (b.id == n) = false := by rw [← hid]; simpa using hn
      simp only [hn] at hf
      rw [hn']
      exact trimBlocks_find hrest hf
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => by simp [trimBlocks] at h

theorem trimBlocks_head {nr : String → Bool} :
    ∀ {bs bs' : List H.HBlock}, trimBlocks nr bs bs' = true → ∀ {b' : H.HBlock}, bs'.head? = some b' →
      ∃ b, bs.head? = some b ∧ b'.id = b.id
  | [], [], _, b', h => by simp at h
  | b :: bs, b' :: bs', h, c, hc => by
    simp only [trimBlocks, Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.head?_cons, Option.some.injEq] at hc ⊢
    subst hc
    exact ⟨b, rfl, h.1.1⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [trimBlocks] at h

/-! ## Calls that never return -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

/-- A call relation never returns from a function that `nr` names. -/
def NeverRet (nr : String → Bool) (C : CallRel (HLang c I)) : Prop :=
  ∀ g, nr g = true → ∀ vs st rs st', ¬ C g vs st (.ret rs st')

/-- A call is not a statement that steps. -/
theorem call_not_stmt {e : H.HEnv} {st : H.State} {s : H.HStmt} {g : String} {as : List Operand}
    (hs : s.inst = .base (.call g as)) {r : SRes H.Val H.State H.Outcome}
    (h : HStep c I e st s r) : False := by
  cases h with
  | ok h => rw [hs] at h; simp [H.stepInst] at h
  | exit h => rw [hs] at h; simp [H.stepInst] at h
  | ub h => rw [hs] at h; simp [H.stepInst] at h
  | alloca hs₂ => rw [hs] at hs₂; cases hs₂
  | objAlloc hs₂ => rw [hs] at hs₂; cases hs₂
  | objStoreEnum hs₂ => rw [hs] at hs₂; cases hs₂
  | malloc hs₂ => rw [hs] at hs₂; cases hs₂
  | exhausted hs₂ => rw [hs] at hs₂; cases hs₂

/-- Statements that end in a call to a function that never returns do not run to the end. -/
theorem body_cut_false {nr : String → Bool} {C : CallRel (HLang c I)} (hN : NeverRet nr C)
    {pre : List H.HStmt} {s : H.HStmt} {g : String} {as : List Operand}
    (hs : s.inst = .base (.call g as)) (hg : nr g = true) {e : H.HEnv} {st : H.State}
    {e₂ : H.HEnv} {st₂ : H.State}
    (h : ExecBodyO (HLang c I) C e (pre ++ [s]) st (.cont e₂ st₂)) : False := by
  rcases ExecBodyO.split h with ⟨x, hx, _⟩ | ⟨e₃, st₃, _, h₂⟩
  · cases hx
  · cases h₂ with
    | step hs' _ _ => exact call_not_stmt hs hs'
    | call hs' _ hc _ _ =>
      have := hSyn_call.mp hs'
      rw [hs] at this
      cases this
      exact hN g hg _ _ _ _ hc

theorem enter_phis {L : Lang hSyn} {e : L.Env} {p : Option Nat} {b b' : H.HBlock}
    (h : b.phis = b'.phis) : L.enter e p b = L.enter e p b' := by
  have h' : hSyn.phis b = hSyn.phis b' := h
  unfold Lang.enter
  rw [h']

/-- An accepted cutting of blocks is a refinement, from equal arguments and states, with calls related by
    equality, where no call to a function `nr` names returns. -/
theorem trim_sim {nr : String → Bool} {f f' : H.HFunc} (hc : checkTrimH nr f f' = true)
    {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.eq (HLang c I)) C' C) (hN : NeverRet nr C)
    {args : List H.Val} {st : H.State} {o' : FOut H.Val H.State H.Outcome}
    (h : ExecFuncO (HLang c I) C' f' args st o') :
    ∃ o, ExecFuncO (HLang c I) C f args st o ∧ ((∃ x, o = .halt x ∧ (HLang c I).Excuse x) ∨ o' = o) := by
  simp only [checkTrimH, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨_, hparams⟩, hrets⟩, hblocks⟩ := hc
  have hF := Rel.eq_fund (HLang c I)
  have sim : Sim (HLang c I) C' C f' f (fun s' s => s' = s) Eq := by
    rintro ⟨e, p, b, st⟩ _ n' rfl h₁
    obtain ⟨ob, e₁, hob, hen, hrest⟩ := h₁.parts
    obtain ⟨ib, hib, hok⟩ := trimBlocks_find hblocks (n := b) (ob := ob) hob
    rcases trimBlock_spec hok with rfl | ⟨hid, hphis, hterm, pre, s, g, as, rest, hbody', hs, hg, hbody⟩
    · -- the same block
      rcases hrest with ⟨x, hbody₁, rfl⟩ | ⟨e₂, st₂, r, hbody₁, ht, rfl⟩
      · obtain ⟨bo, hbo, hbr⟩ := hbody₁.fund hF hC () e₁ st rfl rfl
        rcases hbr with ⟨x', rfl, hx'⟩ | hbr
        · exact .inl ⟨x', hx', .done (.bodyHalt hib hen hbo)⟩
        cases bo with
        | cont _ _ => simp [Rel.bres] at hbr
        | halt x' =>
          have hx : x = x' := hbr
          subst hx
          exact .inr ⟨_, .done (.bodyHalt hib hen hbo), rfl⟩
      · obtain ⟨bo, hbo, hbr⟩ := hbody₁.fund hF hC () e₁ st rfl rfl
        rcases hbr with ⟨x', rfl, hx'⟩ | hbr
        · exact .inl ⟨x', hx', .done (.bodyHalt hib hen hbo)⟩
        cases bo with
        | halt x => simp [Rel.bres] at hbr
        | cont e₂' st₂' =>
          obtain ⟨ρ₂, -, he₂, hst₂⟩ := hbr
          have hee : e₂ = e₂' := he₂
          have hss : st₂ = st₂' := hst₂
          subst hee hss
          obtain ⟨r₀, hr₀, hrr⟩ := hF.term he₂ hst₂ ht
          cases r with
          | goto d' st₃' =>
            cases r₀ with
            | goto d st₃ =>
              obtain ⟨rfl, ρ₃, -, hst₃⟩ := hrr
              have hst₃' : st₃' = st₃ := hst₃
              subst hst₃'
              exact .inr ⟨(e₂, some b, d', st₃'), rfl, fun o ho => .next (.goto hib hen hbo hr₀) ho⟩
            | ret _ _ => exact hrr.elim
            | halt _ => exact hrr.elim
          | ret vs' st₃' =>
            cases r₀ with
            | ret vs st₃ =>
              obtain ⟨ρ₃, -, hvs, hst₃⟩ := hrr
              have hvs' := Rel.eqWith_vals hvs
              have hst₃' : st₃' = st₃ := hst₃
              subst hvs' hst₃'
              exact .inr ⟨_, .done (.ret hib hen hbo hr₀), rfl⟩
            | goto _ _ => exact hrr.elim
            | halt _ => exact hrr.elim
          | halt x' =>
            cases r₀ with
            | halt x =>
              have hx : x' = x := hrr
              subst hx
              exact .inr ⟨_, .done (.halt hib hen hbo hr₀), rfl⟩
            | goto _ _ => exact hrr.elim
            | ret _ _ => exact hrr.elim
    · -- the block cut after a call that never returns
      have hen' : (HLang c I).enter e p ib = some e₁ := by
        rw [enter_phis hphis.symm]; exact hen
      have hhalt : ∀ {x : H.Outcome}, ExecBodyO (HLang c I) C e₁ (pre ++ [s]) st (.halt x) →
          ExecBodyO (HLang c I) C e₁ ib.body st (.halt x) := fun hh => by
        rw [hbody]; exact ExecBodyO.append_halt hh
      rcases hrest with ⟨x, hbody₁, rfl⟩ | ⟨e₂, st₂, r, hbody₁, ht, rfl⟩
      · have hcut : hSyn.body ob = pre ++ [s] := hbody'
        rw [hcut] at hbody₁
        obtain ⟨bo, hbo, hbr⟩ := hbody₁.fund hF hC () e₁ st rfl rfl
        rcases hbr with ⟨x', rfl, hx'⟩ | hbr
        · exact .inl ⟨x', hx', .done (.bodyHalt hib hen' (hhalt hbo))⟩
        cases bo with
        | cont _ _ => simp [Rel.bres] at hbr
        | halt x' =>
          have hx : x = x' := hbr
          subst hx
          exact .inr ⟨_, .done (.bodyHalt hib hen' (hhalt hbo)), rfl⟩
      · have hcut : hSyn.body ob = pre ++ [s] := hbody'
        rw [hcut] at hbody₁
        obtain ⟨bo, hbo, hbr⟩ := hbody₁.fund hF hC () e₁ st rfl rfl
        rcases hbr with ⟨x', rfl, hx'⟩ | hbr
        · exact .inl ⟨x', hx', .done (.bodyHalt hib hen' (hhalt hbo))⟩
        cases bo with
        | halt x => simp [Rel.bres] at hbr
        | cont e₂' st₂' => exact (body_cut_false hN hs hg hbo).elim
  -- the entry
  obtain ⟨e₀', env', he₀', hp', hr'⟩ := h
  obtain ⟨e₀, he₀, hid₀⟩ := trimBlocks_head hblocks he₀'
  have hpar : hSyn.params f' = hSyn.params f := hparams
  rw [hpar] at hp'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env', none, e₀'.id, st) rfl
  exact ⟨o, ⟨e₀, env', he₀, hp', by rw [hid₀] at ho; exact ho⟩, hor⟩

/-- An accepted cutting of blocks is a `FuncSimAt` the input's calls, for any call relation that never
    returns from a function `nr` names. -/
theorem trim_funcSimAt {nr : String → Bool} {f f' : H.HFunc} (hc : checkTrimH nr f f' = true)
    {C : CallRel (HLang c I)} (hN : NeverRet nr C) : FuncSimAt (HLang c I) (Rel.eq _) C f' f := by
  intro C' hC ρ args' args st' st o' ha hs h
  obtain rfl := Rel.eqWith_vals ha
  obtain rfl : st' = st := hs
  obtain ⟨o, ho, hor⟩ := trim_sim hc hC hN h
  refine ⟨o, ho, ?_⟩
  rcases hor with hx | rfl
  · exact .inl hx
  · exact .inr (Rel.eqWith_fres_refl _)

/-! ## Functions with no `return` never return -/

theorem stepTerm_ret_noRet {I : ExecutionEnv} {e : H.HEnv} {st : H.State} {t : H.HTerm} {vs : List H.Val}
    (h : H.stepTerm I e st t = .ret vs) : noRet t = false := by
  cases t with
  | base t =>
    cases t with
    | ret os => rfl
    | _ =>
      simp only [H.stepTerm] at h
      repeat' split at h
      all_goals simp_all
  | returnCode o l =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals simp_all
  | revertWord s w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals simp_all
  | returnWord w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals simp_all
  | revertBareWord w =>
    simp only [H.stepTerm] at h
    repeat' split at h
    all_goals simp_all

/-- A run of the blocks of a function with no `return` does not end in a return. -/
theorem blocks_no_ret {C : CallRel (HLang c I)} {f : H.HFunc}
    (hf : f.blocks.all (fun b => noRet b.term) = true) {s : (HLang c I).BState}
    {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f s o) :
    ∀ vs st', o ≠ .ret vs st' := by
  induction h with
  | next _ _ ih => exact ih
  | done h₁ =>
    intro vs st' ho
    cases h₁ with
    | ret hb _ _ ht =>
      cases ho
      have hmem := List.mem_of_find?_eq_some hb
      have h1 : noRet (hSyn.term _) = true := List.all_eq_true.1 hf _ hmem
      obtain ⟨hx, -⟩ := hTRes_ret ht
      have h2 := stepTerm_ret_noRet hx
      rw [h1] at h2
      cases h2
    | halt => cases ho
    | bodyHalt => cases ho

/-- Calls of the module `P` answered within depth `n` never return from a function `nr` names, when
    `P` has no `return` in it. -/
theorem depth_noRet {P : String → Option H.HFunc} {nr : String → Bool}
    (hnr : ∀ g, nr g = true → ∃ f, P g = some f ∧ f.blocks.all (fun b => noRet b.term) = true) :
    ∀ n g, nr g = true → ∀ vs st rs st', ¬ Depth (HLang c I) P n g vs st (.ret rs st')
  | 0, _, _, _, _, _, _, h => h
  | n + 1, g, hg, vs, st, rs, st', ⟨f, hf, e, env, he, hp, hr⟩ => by
    obtain ⟨f₀, hf₀, hall⟩ := hnr g hg
    rw [hf] at hf₀
    cases hf₀
    exact blocks_no_ret hall hr rs st' rfl

/-- The module's own runs never return from a function it has no `return` in. -/
theorem neverRet_module {P : String → Option H.HFunc} {nr : String → Bool}
    (hnr : ∀ g, nr g = true → ∃ f, P g = some f ∧ f.blocks.all (fun b => noRet b.term) = true) :
    NeverRet (c := c) (I := I) nr (ExecFunc (HLang c I) P) := by
  intro g hg vs st rs st' h
  obtain ⟨n, hd⟩ := h.depth
  exact depth_noRet hnr n g hg vs st rs st' hd

end sim

end Fe.Sonatina.Cfg
