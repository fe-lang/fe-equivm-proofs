import Fe.Sonatina.Cfg.EdgeSplit
import Fe.Sonatina.H.Refines
import Fe.Sonatina.H.StepSyntax

/-!
# H as an instance (`s3/slice2/SHARED.md` §1.5, §8.3)

`hSyn` reads H's syntax; `HLang c I` is H's semantics in the context `c` (a section's symbols
and struct types) and the execution environment `I`: a statement that is not a call steps by
`HStep`, which is `stepInst`'s results with the allocation rules of `H.ExecBody`; a terminator
by `stepTerm`, keeping the state; `ub` and `exhausted` excuse.

`fundH`: H's primitives respect equality with environments where the output binds less
(`Rel.eqSub`): `stepInst`, `stepTerm` and the allocations read the environment only through
`evalOp` (`stepInst_mono`, `stepTerm_mono`).  Edge split needs no such law: it relates equal
environments (`Rel.eq`, `Rel.eq_fund`).

The bridge (`execFunc_gen`, `gen_execFunc`): H's own `ExecFunc` (`H/Sem.lean`, unchanged) is the
generic inline form at `HLang P.ctx I`, the module's functions by name.

`edgeSplitH_stepRefines`: a section whose functions are those of another, each the same or an
edge split the check accepts (`checkEdgeSplitH`, the generic check at H with no collapse),
refines it (`StepRefines`, `H/Refines.lean`), through the relational C1
(`ExecFunc.of_funcs_at`, in `stepRefinesH_of_funcSim`, which takes the relation as a family `R I`
with the one world and the two facts about it that the step's statement needs).  This is what
`S13.check` (`s3/slice2/PLAN.md` §4, §5) concludes from.
-/

namespace Fe.Sonatina.Cfg

open Ethereum Fe Fe.EVM Fe.Sonatina

/-! ## The syntax and the semantics -/

/-- H's control-flow syntax. -/
def hSyn : Syn H.HFunc H.HBlock H.HStmt H.HTerm where
  name := H.HFunc.name
  params := H.HFunc.params
  blocks := H.HFunc.blocks
  bid := H.HBlock.id
  phis := H.HBlock.phis
  body := H.HBlock.body
  term := H.HBlock.term
  dsts := H.HStmt.dsts
  call? := fun s => match s.inst with
    | .base (.call g as) => some (g, as)
    | _ => none
  succs := H.HTerm.succs
  jumpTo := fun t k => match t with
    | .base (.jump d) => k d
    | _ => false
  termRel := H.termRelH

/-- A statement of H that is not a call: `stepInst`'s results, and the rules of `H.ExecBody`
    for `alloca`, `obj.alloc` and `evm_malloc`. -/
inductive HStep (c : H.Ctx) (I : ExecutionEnv) :
    H.HEnv → H.State → H.HStmt → SRes H.Val H.State H.Outcome → Prop
  | ok {env : H.HEnv} {st st' : H.State} {s : H.HStmt} {vals : List H.Val}
      (h : H.stepInst c I env st s.inst = .ok vals st') : HStep c I env st s (.ok vals st')
  | exit {env : H.HEnv} {st : H.State} {s : H.HStmt} {e : Exit World}
      (h : H.stepInst c I env st s.inst = .exit e) : HStep c I env st s (.halt (.ends (.error e)))
  | ub {env : H.HEnv} {st : H.State} {s : H.HStmt}
      (h : H.stepInst c I env st s.inst = .ub) : HStep c I env st s (.halt .ub)
  | alloca {env : H.HEnv} {st : H.State} {s : H.HStmt} {ty : Ty} {n addr : Nat}
      {fresh : List UInt8} (hs : s.inst = .base (.alloca ty))
      (hn : H.sizeOf c.structs H.sizeFuel ty = some n) (ha : H.AddrOk addr n)
      (hf : fresh.length = n) :
      HStep c I env st s (.ok [.ptr st.blocks.size 0] (st.alloc .alloca n addr fresh))
  | objAlloc {env : H.HEnv} {st : H.State} {s : H.HStmt} {ty : Ty} {n addr : Nat}
      {fresh : List UInt8} (hs : s.inst = .objAlloc ty)
      (hn : H.sizeOf c.structs H.sizeFuel ty = some n) (ha : H.AddrOk addr n)
      (hf : fresh.length = n) :
      HStep c I env st s (.ok [.ptr st.blocks.size 0] (st.allocObj n addr fresh))
  | objStoreEnum {env : H.HEnv} {st : H.State} {s : H.HStmt} {ty : Ty} {obj val : Operand}
      {x y : H.Val} {n : Nat} {r : H.Range} {pad : List UInt8} {cs : List H.MByte}
      (hs : s.inst = .objStoreV ty obj val) (hx : H.evalOp env obj = some x)
      (hxs : x.isScalar = true) (hy : H.evalOp env val = some y)
      (hty : (!H.Ty.hType c.structs H.sizeFuel ty && H.Ty.vType c.structs H.sizeFuel ty &&
        y.fitsIn c.structs ty) = true)
      (hn : H.sizeOf c.structs H.sizeFuel ty = some n) (hr : st.range x n = some r)
      (hc : H.Val.cellsOf c.structs H.sizeFuel ty y pad = some (cs, [])) :
      HStep c I env st s (.ok [] (st.write r cs))
  | malloc {env : H.HEnv} {st : H.State} {s : H.HStmt} {a : Operand} {v : H.Val} {addr : Nat}
      {fresh : List UInt8} (hs : s.inst = .base (.malloc a)) (hv : H.evalOp env a = some v)
      (hsc : v.isScalar = true)
      (hbud : st.heapReq + H.align32 (st.word v) < H.heapBudget)
      (ha : H.AddrOk addr (st.word v)) (hf : fresh.length = st.word v) :
      HStep c I env st s (.ok [.ptr st.blocks.size 0]
        { st.alloc .malloc (st.word v) addr fresh with
          heapReq := st.heapReq + H.align32 (st.word v) })
  | exhausted {env : H.HEnv} {st : H.State} {s : H.HStmt} {a : Operand} {v : H.Val}
      (hs : s.inst = .base (.malloc a)) (hv : H.evalOp env a = some v) (hsc : v.isScalar = true)
      (hbud : H.heapBudget ≤ st.heapReq + H.align32 (st.word v)) :
      HStep c I env st s (.halt .exhausted)

/-- A terminator's result of H as the relation's: H's terminators keep the state. -/
def hTRes (st : H.State) : H.TRes → Option (TRes H.Val H.State H.Outcome)
  | .goto d => some (.goto d st)
  | .ret vs => some (.ret vs st)
  | .halt o => some (.halt o)
  | _ => none

/-- H's semantics in the context `c` and the execution environment `I`. -/
abbrev HLang (c : H.Ctx) (I : ExecutionEnv) : Lang hSyn where
  V := H.Val
  St := H.State
  H := H.Outcome
  evalOp := H.evalOp
  bindV := H.bindVals c.structs
  stmt := HStep c I
  term := fun env st t r => hTRes st (H.stepTerm I env st t) = some r
  Excuse := fun o => o = .ub ∨ o = .exhausted

/-! ## Reading the environment only through `evalOp` -/

/-- `stepInst` is stuck. -/
def stuckI : H.IRes → Bool
  | .stuck _ => true
  | _ => false

/-- `stepTerm` is stuck. -/
def stuckT : H.TRes → Bool
  | .stuck _ => true
  | _ => false

theorem insert_get {α : Type} {m : Std.TreeMap Nat α} {k id : Nat} {v : α} :
    (m.insert k v)[id]? = if k = id then some v else m[id]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : k = id
  · subst h; simp
  · have : ¬compare k id = .eq := by rw [compare_eq_iff_eq]; exact h
    simp [this, h]

theorem fold_insert_le {β : Type} {g : H.HEnv → β → H.HEnv} (key : β → Nat) (val : β → H.Val)
    (hg : ∀ m x, g m x = m.insert (key x) (val x)) :
    ∀ (l : List β) {e' e : H.HEnv}, (∀ (k : Nat) (v : H.Val), e'[k]? = some v → e[k]? = some v) →
      ∀ (k : Nat) (v : H.Val), (l.foldl g e')[k]? = some v → (l.foldl g e)[k]? = some v
  | [], _, _, h => h
  | x :: l, e', e, h => by
    refine fold_insert_le key val hg l (fun k v hk => ?_)
    rw [hg, insert_get] at hk ⊢
    by_cases hc : key x = k
    · rw [if_pos hc] at hk ⊢; exact hk
    · rw [if_neg hc] at hk ⊢; exact h k v hk

/-- A list mapped by a partial function that only gains values as the environment grows. -/
theorem mapM_some_mono {α β : Type} {f g : α → Option β} (h : ∀ a b, f a = some b → g a = some b) :
    ∀ (l : List α) {vs : List β}, l.mapM f = some vs → l.mapM g = some vs
  | [], _, h' => h'
  | a :: l, vs, h' => by
    rw [List.mapM_cons] at h' ⊢
    rcases hfa : f a with _ | b
    · rw [hfa] at h'; simp at h'
    rcases hl : l.mapM f with _ | bs
    · rw [hfa, hl] at h'; simp at h'
    rw [hfa, hl] at h'
    rw [h a b hfa, mapM_some_mono h l hl]
    exact h'

section mono

variable {e' e : H.HEnv} (hle : ∀ (k : Nat) (v : H.Val), e'[k]? = some v → e[k]? = some v)
include hle

theorem evalOp_mono {o : Operand} {v : H.Val} (h : H.evalOp e' o = some v) :
    H.evalOp e o = some v := by
  cases o with
  | var id => exact hle id v h
  | imm => exact h

theorem evalOp_mono' (o : Operand) (h : (H.evalOp e' o).isSome = true) :
    H.evalOp e o = H.evalOp e' o := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [hv, evalOp_mono hle hv]

theorem mapM_mono : ∀ {os : List Operand} {vs : List H.Val},
    os.mapM (H.evalOp e') = some vs → os.mapM (H.evalOp e) = some vs
  | [], _, h => h
  | o :: os, vs, h => by
    rw [List.mapM_cons] at h ⊢
    rcases ho : H.evalOp e' o with _ | v
    · rw [ho] at h; simp at h
    rcases hl : os.mapM (H.evalOp e') with _ | ws
    · rw [ho, hl] at h; simp at h
    rw [evalOp_mono hle ho, mapM_mono hl]
    rw [ho, hl] at h
    exact h

theorem mapM_mono' (os : List Operand) (h : (os.mapM (H.evalOp e')).isSome = true) :
    os.mapM (H.evalOp e) = os.mapM (H.evalOp e') := by
  obtain ⟨vs, hv⟩ := Option.isSome_iff_exists.mp h
  rw [hv, mapM_mono hle hv]

theorem evalAggArg_mono (c : H.Ctx) {a : H.AggArg} {v : H.Val} (h : H.evalAggArg c e' a = some v) :
    H.evalAggArg c e a = some v := by
  cases a with
  | op o => exact evalOp_mono hle h
  | zero ty => exact h

theorem mapM_aggArg_mono' (c : H.Ctx) (as : List H.AggArg)
    (h : (as.mapM (H.evalAggArg c e')).isSome = true) :
    as.mapM (H.evalAggArg c e) = as.mapM (H.evalAggArg c e') := by
  obtain ⟨vs, hv⟩ := Option.isSome_iff_exists.mp h
  rw [hv, mapM_some_mono (fun _ _ => evalAggArg_mono hle c) as hv]

/-- An instruction's result, not stuck, in an environment that binds less is its result. -/
theorem stepInst_mono (c : H.Ctx) (I : ExecutionEnv) (st : H.State) (i : H.HInst)
    (hd : stuckI (H.stepInst c I e' st i) = false) :
    H.stepInst c I e st i = H.stepInst c I e' st i := by
  have h₁ := evalOp_mono' hle
  have h₂ := mapM_mono' hle
  have h₄ := mapM_aggArg_mono' hle c
  clear hle
  cases i with
  | base i =>
    cases i <;> simp only [H.stepInst] at hd ⊢ <;> (repeat' split at hd) <;> simp_all [stuckI, stuckT]
  | _ => simp only [H.stepInst] at hd ⊢ <;> (repeat' split at hd) <;> simp_all [stuckI, stuckT]

/-- The cases of a `br_table`, evaluated, in an environment that binds less. -/
theorem cases_mono (F : H.Val → Nat) (cs : List (Operand × Nat)) (vs : List (Nat × Nat))
    (h : cs.mapM (H.caseEval F e') = some vs) : cs.mapM (H.caseEval F e) = some vs :=
  mapM_some_mono (fun c p hc => by
    rcases c with ⟨o, b⟩
    simp only [H.caseEval] at hc ⊢
    rcases ho : H.evalOp e' o with _ | v
    · simp [ho] at hc
    · rw [evalOp_mono hle ho]; simpa [ho] using hc) cs h

/-- A terminator's result, not stuck, in an environment that binds less is its result. -/
theorem stepTerm_mono (I : ExecutionEnv) (st : H.State) (t : H.HTerm)
    (hd : stuckT (H.stepTerm I e' st t) = false) :
    H.stepTerm I e st t = H.stepTerm I e' st t := by
  have h₁ := evalOp_mono' hle
  have h₂ := mapM_mono' hle
  have h₃ := cases_mono hle
  clear hle
  cases t with
  | base t =>
    cases t
    case brTable s d cs =>
      simp only [H.stepTerm] at hd ⊢
      rcases hs' : H.evalOp e' s with _ | x
      · simp [hs', stuckT] at hd
      rcases hm' : cs.mapM (H.caseEval st.word e') with _ | vs
      · simp [hs', hm', stuckT] at hd
      rw [h₁ s (by simp [hs']), hs', h₃ st.word cs vs hm']
    all_goals
      simp only [H.stepTerm] at hd ⊢ <;> (repeat' split at hd) <;> simp_all [stuckI, stuckT]
  | _ => simp only [H.stepTerm] at hd ⊢ <;> (repeat' split at hd) <;> simp_all [stuckI, stuckT]

theorem bindVals_mono {structs : List (String × List Ty)} {ds : List (Nat × Ty)}
    {vs : List H.Val} {e₁' : H.HEnv} (h : H.bindVals structs e' ds vs = some e₁') :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧
      ∀ (k : Nat) (v : H.Val), e₁'[k]? = some v → e₁[k]? = some v := by
  unfold H.bindVals at h ⊢
  split at h
  · next hc =>
    cases h
    rw [if_pos hc]
    exact ⟨_, rfl, fold_insert_le (fun x => x.1.1) (fun x => x.2)
      (fun m x => by rcases x with ⟨⟨_, _⟩, _⟩; rfl) _ hle⟩
  · cases h

theorem hstep_mono {c : H.Ctx} {I : ExecutionEnv} {st : H.State} {s : H.HStmt}
    {r : SRes H.Val H.State H.Outcome} (h : HStep c I e' st s r) : HStep c I e st s r := by
  cases h with
  | ok hi => exact .ok ((stepInst_mono hle c I st _ (by rw [hi]; rfl)).trans hi)
  | exit hi => exact .exit ((stepInst_mono hle c I st _ (by rw [hi]; rfl)).trans hi)
  | ub hi => exact .ub ((stepInst_mono hle c I st _ (by rw [hi]; rfl)).trans hi)
  | alloca hs hn ha hf => exact .alloca hs hn ha hf
  | objAlloc hs hn ha hf => exact .objAlloc hs hn ha hf
  | objStoreEnum hs hx hxs hy hty hn hr hc =>
    exact .objStoreEnum hs (evalOp_mono hle hx) hxs (evalOp_mono hle hy) hty hn hr hc
  | malloc hs hv hsc hbud ha hf => exact .malloc hs (evalOp_mono hle hv) hsc hbud ha hf
  | exhausted hs hv hsc hbud => exact .exhausted hs (evalOp_mono hle hv) hsc hbud

theorem hterm_mono {I : ExecutionEnv} {st : H.State} {t : H.HTerm}
    {r : TRes H.Val H.State H.Outcome} (h : hTRes st (H.stepTerm I e' st t) = some r) :
    hTRes st (H.stepTerm I e st t) = some r := by
  rw [stepTerm_mono hle I st t ?_]
  · exact h
  · revert h
    cases H.stepTerm I e' st t <;> simp [hTRes, stuckT]

end mono

/-! ## Equality where the output binds less -/

/-- The fundamental law of H for equality with environments where the output binds less: H's
    primitives read the environment only through `evalOp`. -/
theorem fundH (c : H.Ctx) (I : ExecutionEnv) : (Rel.eqSub (HLang c I)).Fund where
  env_mono _ he := he
  env_empty _ := fun k v hk => by simp at hk
  evalOp he h := ⟨_, evalOp_mono (Rel.eqSub_env he) h, rfl⟩
  bindV he hvs h := by
    obtain rfl := Rel.eqWith_vals hvs
    obtain ⟨e₁, h₁, hle⟩ := bindVals_mono (Rel.eqSub_env he) h
    exact ⟨e₁, h₁, Rel.eqSub_env_of hle⟩
  stmt he hs h := by
    cases hs
    exact ⟨_, hstep_mono (Rel.eqSub_env he) h, Rel.eqWith_sres _⟩
  term he hs h := by
    cases hs
    exact ⟨_, hterm_mono (Rel.eqSub_env he) h, Rel.eqWith_tres _⟩

/-! ## The bridge to H's own relation -/

/-- H's results of a run of statements as the relation's. -/
def bOut : H.BOut → BOut H.Val H.State H.Outcome
  | .cont env st => .cont env st
  | .halt o => .halt o

/-- H's results of a function as the relation's. -/
def fOut : H.FOut → FOut H.Val H.State H.Outcome
  | .ret vs st => .ret vs st
  | .halt o => .halt o

def bIn : BOut H.Val H.State H.Outcome → H.BOut
  | .cont env st => .cont env st
  | .halt o => .halt o

def fIn : FOut H.Val H.State H.Outcome → H.FOut
  | .ret vs st => .ret vs st
  | .halt o => .halt o

theorem fIn_fOut (o : H.FOut) : fIn (fOut o) = o := by cases o <;> rfl

theorem hSyn_call {s : H.HStmt} {g : String} {as : List Operand} :
    hSyn.call? s = some (g, as) ↔ s.inst = .base (.call g as) := by
  constructor
  · intro h
    simp only [hSyn] at h
    split at h
    · next g' as' heq => cases h; exact heq
    · cases h
  · intro h
    simp only [hSyn, h]

theorem enter_eq (c : H.Ctx) (I : ExecutionEnv) (env : H.HEnv) (prev : Option Nat)
    (b : H.HBlock) : H.enter c.structs env prev b = (HLang c I).enter env prev b := by
  unfold H.enter Lang.enter
  congr 1
  congr 1
  funext φ
  cases prev with
  | none => rfl
  | some p =>
    show (φ.incoming.find? (·.2 == p) >>= fun x => H.evalOp env x.1) = (Steps.inc φ p >>= H.evalOp env)
    unfold Steps.inc
    rcases hf : φ.incoming.find? (·.2 == p) with _ | ⟨o, q⟩ <;> simp [hf]

theorem hTRes_goto {st st' : H.State} {x : H.TRes} {d : Nat}
    (h : hTRes st x = some (.goto d st')) : x = .goto d ∧ st' = st := by
  cases x <;> simp [hTRes] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem hTRes_ret {st st' : H.State} {x : H.TRes} {vs : List H.Val}
    (h : hTRes st x = some (.ret vs st')) : x = .ret vs ∧ st' = st := by
  cases x <;> simp [hTRes] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem hTRes_halt {st : H.State} {x : H.TRes} {o : H.Outcome}
    (h : hTRes st x = some (.halt o)) : x = .halt o := by
  cases x <;> simp [hTRes] at h
  rw [h]

section bridge

variable {P : H.HSection} {I : ExecutionEnv}

/-- A run of H is a run of the relation at `HLang P.ctx I`. -/
theorem execFunc_gen {g : String} {args : List H.Val} {st : H.State} {o : H.FOut}
    (h : H.ExecFunc P I g args st o) :
    ExecFunc (HLang P.ctx I) P.module.func? g args st (fOut o) := by
  refine H.ExecFunc.rec (P := P) (I := I)
    (motive_1 := fun env body st b _ => ExecBody (HLang P.ctx I) P.module.func? env body st (bOut b))
    (motive_2 := fun f env prev id st o _ =>
      ExecBlocks (HLang P.ctx I) P.module.func? f (env, prev, id, st) (fOut o))
    (motive_3 := fun g args st o _ => ExecFunc (HLang P.ctx I) P.module.func? g args st (fOut o))
    (nil := .nil)
    (step := fun hi hb _ ih => .step (HStep.ok hi) hb ih)
    (exit := fun hi => .halt (HStep.exit hi))
    (ub := fun hi => .halt (HStep.ub hi))
    (alloca := fun hs hn ha hf hb _ ih => .step (HStep.alloca hs hn ha hf) hb ih)
    (objAlloc := fun hs hn ha hf hb _ ih => .step (HStep.objAlloc hs hn ha hf) hb ih)
    (objStoreEnum := fun hs hx hxs hy hty hn hr hc hb _ ih =>
      .step (HStep.objStoreEnum hs hx hxs hy hty hn hr hc) hb ih)
    (malloc := fun hs hv hsc hbud ha hf hb _ ih => .step (HStep.malloc hs hv hsc hbud ha hf) hb ih)
    (exhausted := fun hs hv hsc hbud => .halt (HStep.exhausted hs hv hsc hbud))
    (call := fun hs ha _ hb _ ihc ihr => .call (hSyn_call.mpr hs) ha ihc hb ihr)
    (callHalt := fun hs ha _ ihc => .callHalt (hSyn_call.mpr hs) ha ihc)
    (goto := fun hb he _ ht _ ihb ihr =>
      .goto hb ((enter_eq _ _ _ _ _).symm.trans he) ihb ((congrArg (hTRes _) ht).trans rfl) ihr)
    (ret := fun hb he _ ht ihb =>
      .ret hb ((enter_eq _ _ _ _ _).symm.trans he) ihb ((congrArg (hTRes _) ht).trans rfl))
    (halt := fun hb he _ ht ihb =>
      .thalt hb ((enter_eq _ _ _ _ _).symm.trans he) ihb ((congrArg (hTRes _) ht).trans rfl))
    (bodyHalt := fun hb he _ ihb => .bodyHalt hb ((enter_eq _ _ _ _ _).symm.trans he) ihb)
    (mk := fun hf he hp _ ih => .mk hf he hp ih)
    h

theorem HStep.body {c : H.Ctx} (hc : P.ctx = c) {env env' : H.HEnv} {st st' : H.State}
    {s : H.HStmt} {rest : List H.HStmt} {vs : List H.Val} {o : H.BOut}
    (h : HStep c I env st s (.ok vs st')) (hb : H.bindVals c.structs env s.dsts vs = some env')
    (hr : H.ExecBody P I env' rest st' o) : H.ExecBody P I env (s :: rest) st o := by
  subst hc
  cases h with
  | ok hi => exact .step hi hb hr
  | alloca hs hn ha hf => exact .alloca hs hn ha hf hb hr
  | objAlloc hs hn ha hf => exact .objAlloc hs hn ha hf hb hr
  | objStoreEnum hs hx hxs hy hty hn hr' hc => exact .objStoreEnum hs hx hxs hy hty hn hr' hc hb hr
  | malloc hs hv hsc hbud ha hf => exact .malloc hs hv hsc hbud ha hf hb hr

theorem HStep.halt {c : H.Ctx} (hc : P.ctx = c) {env : H.HEnv} {st : H.State}
    {s : H.HStmt} {rest : List H.HStmt} {x : H.Outcome}
    (h : HStep c I env st s (.halt x)) : H.ExecBody P I env (s :: rest) st (.halt x) := by
  subst hc
  cases h with
  | exit hi => exact .exit hi
  | ub hi => exact .ub hi
  | exhausted hs hv hsc hbud => exact .exhausted hs hv hsc hbud

/-- A run of the relation at `HLang P.ctx I` is a run of H. -/
theorem gen_execFunc {g : String} {args : List H.Val} {st : H.State} {o : FOut H.Val H.State H.Outcome}
    (h : ExecFunc (HLang P.ctx I) P.module.func? g args st o) :
    H.ExecFunc P I g args st (fIn o) := by
  refine ExecFunc.rec (L := HLang P.ctx I) (P := P.module.func?)
    (motive_1 := fun env body st b _ => H.ExecBody P I env body st (bIn b))
    (motive_2 := fun f s o _ => H.ExecBlocks P I f s.1 s.2.1 s.2.2.1 s.2.2.2 (fIn o))
    (motive_3 := fun g args st o _ => H.ExecFunc P I g args st (fIn o))
    (nil := .nil)
    (step := fun hs hb _ ih => HStep.body rfl hs hb ih)
    (halt := fun hs => HStep.halt rfl hs)
    (call := fun hs ha _ hb _ ihc ihr => .call (hSyn_call.mp hs) ha ihc hb ihr)
    (callHalt := fun hs ha _ ihc => .callHalt (hSyn_call.mp hs) ha ihc)
    (goto := fun hb he _ ht _ ihb ihr => by
      obtain ⟨ht', rfl⟩ := hTRes_goto ht
      exact .goto hb ((enter_eq _ _ _ _ _).trans he) ihb ht' ihr)
    (ret := fun hb he _ ht ihb => by
      obtain ⟨ht', rfl⟩ := hTRes_ret ht
      exact .ret hb ((enter_eq _ _ _ _ _).trans he) ihb ht')
    (thalt := fun hb he _ ht ihb => .halt hb ((enter_eq _ _ _ _ _).trans he) ihb (hTRes_halt ht))
    (bodyHalt := fun hb he _ ihb => .bodyHalt hb ((enter_eq _ _ _ _ _).trans he) ihb)
    (mk := fun hf he hp _ ih => .mk hf he hp ih)
    h

end bridge

/-! ## Edge split on H -/

/-- H's edge-split check: the generic check at H's syntax, which has no collapse
    (`termRelH`), and nothing to check of the input alone. -/
def checkEdgeSplitH (f f' : H.HFunc) : Bool := checkEdgeSplit hSyn (fun _ => true) f f'

theorem esLangH (c : H.Ctx) (I : ExecutionEnv) : ESLang (HLang c I) where
  bindV_nil e := by simp [H.bindVals]
  jump {t k} h := by
    cases t with
    | base t =>
      cases t with
      | jump d =>
        refine ⟨d, h, fun e st r hr => ?_⟩
        change hTRes st (H.stepTerm I e st (.base (.jump d))) = some r at hr
        simp only [H.stepTerm, hTRes, Option.some.injEq] at hr
        exact hr.symm
      | _ => cases h
    | _ => cases h

theorem esLawsH (c : H.Ctx) (I : ExecutionEnv) (C : CallRel (HLang c I)) (f : H.HFunc) :
    ESLaws (HLang c I) (Rel.eq _) C f fun _ => True where
  fund := Rel.eq_fund _
  term := by
    intro P ρ e e₁ e₂ e₂' prev id st st₂ st₂' b t' r' _ _ _ _ hrel he hs ht'
    have hs' : st₂' = st₂ := hs
    subst st₂'
    change hTRes st₂ (H.stepTerm I e₂' st₂ t') = some r' at ht'
    have key := H.stepTerm_rel hrel I e₂' st₂
    have hee : e₂' = e₂ := he
    subst hee
    rcases hx : H.stepTerm I e₂' st₂ t' with d' | vs | o | why | _ <;> rw [hx] at key ht' <;>
      simp only [hTRes, reduceCtorEq, Option.some.injEq] at ht' <;> subst ht' <;>
      rcases hy : H.stepTerm I e₂' st₂ (hSyn.term b) with d | vs₂ | o₂ | why | _ <;>
      rw [hy] at key <;>
      simp only [H.TRes.Rel, reduceCtorEq, H.TRes.ret.injEq, H.TRes.halt.injEq] at key
    · exact ⟨.goto _ st₂, by change hTRes st₂ (H.stepTerm I e₂' st₂ (hSyn.term b)) = _; rw [hy]; rfl,
        key, (), trivial, rfl⟩
    · subst key
      exact ⟨.ret _ st₂, by change hTRes st₂ (H.stepTerm I e₂' st₂ (hSyn.term b)) = _; rw [hy]; rfl,
        (), trivial, Rel.forall₂_eq _, rfl⟩
    · subst key
      exact ⟨.halt _, by change hTRes st₂ (H.stepTerm I e₂' st₂ (hSyn.term b)) = _; rw [hy]; rfl, rfl⟩
  inv _ _ := trivial

/-- A step whose output section has the input's entry, symbols and struct types, each of whose
    functions is a `FuncSimAt` the input's calls (in every execution environment) of the input's
    function of its name, under a relation `R I` the caller builds, refines (`StepRefines`).  The
    relation is used at one world `ρ₀ I`, at which equal arguments and equal states are related
    (`hρ₀`) and a related result is the output's (`hres`): every run of the output is a run of
    the input, from the same function, arguments and state, that ends the same or excuses. -/
theorem stepRefinesH_of_funcSim {S S' : H.HSection} {R : ∀ I, Rel (HLang S.ctx I)}
    (ρ₀ : ∀ I, (R I).W)
    (hρ₀ : ∀ I (args : List H.Val) (st : H.State),
      List.Forall₂ ((R I).val (ρ₀ I)) args args ∧ (R I).st (ρ₀ I) st st)
    (hres : ∀ I (o : H.FOut) (o₀ : FOut H.Val H.State H.Outcome),
      (R I).fres (ρ₀ I) (fOut o) o₀ → fIn o₀ = o)
    (hentry : S'.entry = S.entry)
    (hsym : S'.symbols = S.symbols) (hstr : S'.module.structs = S.module.structs)
    (hglob : S'.module.globals = S.module.globals)
    (hf : ∀ g f', S'.module.func? g = some f' → ∃ f, S.module.func? g = some f ∧
      ∀ I, FuncSimAt (HLang S.ctx I) (R I) (ExecFunc (HLang S.ctx I) S.module.func?) f' f) :
    H.StepRefines S S' := by
  have hctx : S'.ctx = S.ctx := by simp only [H.HSection.ctx, hsym, hstr, hglob]
  refine ⟨hentry, fun I name args st o h => ?_⟩
  have h' := execFunc_gen h
  rw [hctx] at h'
  have hC : CallLe (R I) (ExecFunc (HLang S.ctx I) S'.module.func?)
      (ExecFunc (HLang S.ctx I) S.module.func?) := by
    refine ExecFunc.of_funcs_at fun g f' hg => ?_
    obtain ⟨f, hfS, hsim⟩ := hf g f' hg
    exact ⟨f, hfS, hsim I⟩
  obtain ⟨hargs, hst⟩ := hρ₀ I args st
  obtain ⟨o₀, h₀, hr⟩ := hC (ρ₀ I) name args args st st _ hargs hst h'
  refine ⟨fIn o₀, gen_execFunc h₀, ?_⟩
  rcases hr with ⟨x, rfl, rfl | rfl⟩ | hr
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · rw [hres I o o₀ hr]
    exact .inr (.inr rfl)

/-- The entry-level sibling of `stepRefinesH_of_funcSim`: a section whose functions are each a
    `FuncSimAt` the input's calls (in every execution environment) of the input's function of its
    name, under a relation `R I`, refines the input at its entry (`SecRefines`).  The relation is
    used at one world `ρ₀ I w` that relates the initial state of `w` to itself (`hρ₀`), and a
    related halting outcome refines (`hres`).  States at the returns of internal functions need
    only be related at an extended world, not equal, so a step that adds or removes `alloca`s
    fits. -/
theorem secRefinesH_of_funcSim {S S' : H.HSection} {R : ∀ I, Rel (HLang S.ctx I)}
    (ρ₀ : ∀ I (_ : World), (R I).W)
    (hρ₀ : ∀ I (w : World), (R I).st (ρ₀ I w) (H.State.init w) (H.State.init w))
    (hres : ∀ I (out out₀ : H.Outcome), (R I).halt out out₀ → H.OutRefines out₀ out)
    (hentry : S'.entry = S.entry)
    (hsym : S'.symbols = S.symbols) (hstr : S'.module.structs = S.module.structs)
    (hglob : S'.module.globals = S.module.globals)
    (hf : ∀ g f', S'.module.func? g = some f' → ∃ f, S.module.func? g = some f ∧
      ∀ I, FuncSimAt (HLang S.ctx I) (R I) (ExecFunc (HLang S.ctx I) S.module.func?) f' f) :
    H.SecRefines S S' := by
  have hctx : S'.ctx = S.ctx := by simp only [H.HSection.ctx, hsym, hstr, hglob]
  intro I w out h
  have h' := execFunc_gen h
  rw [hctx, hentry] at h'
  have hC : CallLe (R I) (ExecFunc (HLang S.ctx I) S'.module.func?)
      (ExecFunc (HLang S.ctx I) S.module.func?) := by
    refine ExecFunc.of_funcs_at fun g f' hg => ?_
    obtain ⟨f, hfS, hsim⟩ := hf g f' hg
    exact ⟨f, hfS, hsim I⟩
  obtain ⟨o₀, h₀, hr⟩ := hC (ρ₀ I w) S.entry [] [] (H.State.init w) (H.State.init w) (.halt out)
    .nil (hρ₀ I w) h'
  rcases hr with ⟨x, rfl, rfl | rfl⟩ | hr
  · exact ⟨.ub, gen_execFunc h₀, .inl rfl⟩
  · exact ⟨.exhausted, gen_execFunc h₀, .inr (.inl rfl)⟩
  · cases o₀ with
    | ret _ _ => exact hr.elim
    | halt out₀ => exact ⟨out₀, gen_execFunc h₀, hres I out out₀ hr⟩

/-- Edge split on H (Slice 2a's step, S13 and S9a): a step whose output section has the input's
    entry, symbols and struct types, and each of whose functions is the input's function of its
    name or an edge split of it the check accepts, refines. -/
theorem edgeSplitH_stepRefines {S S' : H.HSection} (hentry : S'.entry = S.entry)
    (hsym : S'.symbols = S.symbols) (hstr : S'.module.structs = S.module.structs)
    (hglob : S'.module.globals = S.module.globals)
    (hf : ∀ g f', S'.module.func? g = some f' →
      ∃ f, S.module.func? g = some f ∧ (f' = f ∨ checkEdgeSplitH f f' = true)) :
    H.StepRefines S S' := by
  refine stepRefinesH_of_funcSim (R := fun _ => Rel.eq _) (fun _ => ())
    (fun _ args _ => ⟨Rel.forall₂_eq args, rfl⟩)
    (fun _ _ _ h => by rw [← Rel.eqWith_fres h, fIn_fOut]) hentry hsym hstr hglob fun g f' hg => ?_
  obtain ⟨f, hfS, hor⟩ := hf g f' hg
  refine ⟨f, hfS, fun I => ?_⟩
  rcases hor with rfl | hc
  · exact FuncSim.refl (Rel.eq_fund _) _ _
  · exact edgeSplit_funcSim hc (esLangH _ _) (fun C => esLawsH _ _ C _) _

end Fe.Sonatina.Cfg
