import Fe.Sonatina.Stage3.Steps.BrCanon
import Fe.Sonatina.Stage3.Steps.KbAlias
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# `gep v 0 … 0` to `bitcast v` in `sccp_fold` (`s3/brcanon`)

Sonatina's `sccp` replaces a `gep` whose indices are all the constant zero by a `bitcast` of its base (`SimplifyAction::Bitcast`,
`crates/codegen/src/optim/sccp.rs`): `d.*T = gep b 0.i64 0.i64` becomes `d.*T = bitcast b *T`, the result id unchanged.
`GepFold.checkFunc structs f f'` checks that `f'` is `f` with some such statements rewritten, and `checkFunc_sound` that a pair it
accepts is a refinement (`FuncSim` at `Rel.eqSub`: the same environments and states, as `KbAlias`'s first hop).

**What `checkFunc` checks.**  `mapFunc structs G f` rewrites each statement of `f` that is *eligible* and whose result is among
`G`; `checkFunc structs f f'` is `mapFunc structs G f = f'` for the `G` that `guess` reads off `f'` (the results `f'` defines by a
`bitcast`).  A statement is eligible if it is `d.*T = gep ty b i₁ … iₙ` with `T` and `ty` pointer types, every `iₖ` an immediate
zero, and `gepOffset` (`H/Inst.lean`) defined at `ty` for those indices: then the `gep` adds the offset `0`.

**Why it is a refinement.**  `bitcast b T` to a pointer type is `b` for a pointer and `.int 256 n` for an integer `n`
(`castVal`); `gep ty b 0 … 0` is `.ptr blk ((o + 0) % 2 ^ 256)` for `b = .ptr blk o` and `.int 256 ((n + 0) % 2 ^ 256)` for
`b = .int _ n` (`stepInst`).  The two differ only for an offset or an integer of `2 ^ 256` or more, which `bindVals` does not bind
to a pointer type (`Val.fitsIn`), and for a `gep` H is stuck on (`gepOffset = none`, which an eligible statement is not).  So the
output's statement, when it runs and binds, gives what the input's gives: a run of the output is a run of the input.
-/

namespace Fe.Sonatina.Stage3.Place.GepFold

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.S11a (dstOf execBody_nil execBody_full)
open Fe.Sonatina.Stage3.Place.BrCanon (bindVals_single_inv)

/-! ## The rewrite -/

/-- An immediate zero. -/
def zeroIdx : Operand → Bool
  | .imm _ 0 => true
  | _ => false

/-- The value an index that `zeroIdx` accepts evaluates to. -/
def zv : Operand → H.Val
  | .imm bits _ => .int bits 0
  | .var _ => .int 0 0

/-- `d.*T = gep ty b 0 … 0` with the offset defined: it adds `0`. -/
def eligible (structs : List (String × List Ty)) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, .ptr _)], .gep (.ptr p) _ idxs =>
    idxs.all zeroIdx && decide (gepOffset structs (fun _ => 0) (.ptr p) (idxs.map zv) = some 0)
  | _, _ => false

/-- The `bitcast` of the base of a `gep`, to its result's type. -/
def bitcastOf (s : HStmt) : HStmt :=
  match s.dsts, s.inst with
  | [(d, T)], .gep _ b _ => ⟨[(d, T)], .base (.cast .bitcast b T)⟩
  | _, _ => s

/-- The statement rewritten if it is eligible and its result is among `G`. -/
def mapStmt (structs : List (String × List Ty)) (G : List Nat) (s : HStmt) : HStmt :=
  if eligible structs s && G.contains (dstOf s) then bitcastOf s else s

def mapBlock (structs : List (String × List Ty)) (G : List Nat) (b : HBlock) : HBlock :=
  { b with body := b.body.map (mapStmt structs G) }

/-- `f` with the statements of `G` rewritten. -/
def mapFunc (structs : List (String × List Ty)) (G : List Nat) (f : HFunc) : HFunc :=
  { f with blocks := f.blocks.map (mapBlock structs G) }

/-- The results the output defines by a `bitcast`: the guess of which statements were rewritten. -/
def guess (f' : HFunc) : List Nat :=
  f'.blocks.flatMap fun b => b.body.filterMap fun s => match s.inst with
    | .base (.cast .bitcast _ _) => some (dstOf s)
    | _ => none

/-- `f'` is `f` with some `gep v 0 … 0` rewritten to `bitcast v`. -/
def checkFunc (structs : List (String × List Ty)) (f f' : HFunc) : Bool :=
  decide (mapFunc structs (guess f') f = f')

/-! ## What an eligible statement does -/

theorem eligible_spec {structs : List (String × List Ty)} {s : HStmt} (h : eligible structs s = true) :
    ∃ d q p b idxs, s = ⟨[(d, .ptr q)], .gep (.ptr p) b idxs⟩ ∧ idxs.all zeroIdx = true ∧
      gepOffset structs (fun _ => 0) (.ptr p) (idxs.map zv) = some 0 := by
  rcases s with ⟨ds, i⟩
  unfold eligible at h
  split at h
  · rename_i d q p b idxs hd hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only at hd hi
    subst hd hi
    exact ⟨d, q, p, b, idxs, rfl, h.1, h.2⟩
  · cases h

theorem gepOffset_congr (structs : List (String × List Ty)) {w w' : H.Val → Nat} :
    ∀ (vs : List H.Val) (ty : Ty), (∀ v ∈ vs, w v = w' v) →
      gepOffset structs w ty vs = gepOffset structs w' ty vs
  | [], ty, _ => by cases ty <;> rfl
  | i :: rest, ty, h => by
    have hi : w i = w' i := h i (List.mem_cons_self ..)
    have hr : ∀ t, gepOffset structs w t rest = gepOffset structs w' t rest := fun t =>
      gepOffset_congr structs rest t (fun v hv => h v (List.mem_cons_of_mem _ hv))
    cases ty <;> simp [gepOffset, hi, hr]

theorem mapM_zero {e : HEnv} :
    ∀ {idxs : List Operand}, idxs.all zeroIdx = true → idxs.mapM (H.evalOp e) = some (idxs.map zv)
  | [], _ => rfl
  | o :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.mapM_cons, mapM_zero h.2]
    rcases o with x | ⟨bits, v⟩
    · simp [zeroIdx] at h
    · cases v with
      | zero => simp [H.evalOp, zv]
      | succ v => simp [zeroIdx] at h

/-- An eligible `gep` is stuck on no scalar base, and adds `0`. -/
theorem stepInst_gep_zero {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {p : Ty} {b : Operand}
    {idxs : List Operand} (hz : idxs.all zeroIdx = true)
    (hoff : gepOffset c.structs (fun _ => 0) (.ptr p) (idxs.map zv) = some 0) {x : H.Val}
    (hx : H.evalOp e b = some x) (hs : x.isScalar = true) :
    H.stepInst c I e st (.gep (.ptr p) b idxs) =
      match x with
      | .ptr blk o => .ok [.ptr blk ((o + 0) % 2 ^ 256)] st
      | .int _ n => .ok [.int 256 ((n + 0) % 2 ^ 256)] st
      | _ => .stuck "an aggregate operand of a scalar instruction" := by
  have hoff' : gepOffset c.structs st.word (.ptr p) (idxs.map zv) = some 0 := by
    rw [gepOffset_congr c.structs (w' := fun _ => 0) (idxs.map zv) _ (fun v hv => by
      obtain ⟨o, -, rfl⟩ := List.mem_map.mp hv
      rcases o with _ | ⟨bits, _⟩ <;> rfl)]
    exact hoff
  have hall : (idxs.map zv).all H.Val.isScalar = true := by
    rw [List.all_eq_true]
    intro v hv
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hv
    rcases o with _ | ⟨bits, _⟩ <;> rfl
  cases x <;> simp_all [H.stepInst, mapM_zero hz, H.Val.isScalar]

/-! ## The run -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

theorem stepInst_cast_cases (e : HEnv) (st : H.State) (op : CastOp) (a : Operand) (ty : Ty) :
    (∃ vs st₁, H.stepInst c I e st (.base (.cast op a ty)) = .ok vs st₁) ∨
      stuckI (H.stepInst c I e st (.base (.cast op a ty))) = true := by
  rcases ha : H.evalOp e a with _ | x
  · right; simp [H.stepInst, ha, stuckI]
  by_cases hx : x.isScalar = true
  · rcases hc : H.castVal st op x ty with _ | v
    · right; simp [H.stepInst, ha, hx, hc, stuckI]
    · left; exact ⟨[v], st, by simp [H.stepInst, ha, hx, hc]⟩
  · right; simp [H.stepInst, ha, hx, stuckI]

/-- The `bitcast` of a statement the pass rewrote gives what the `gep` gives, when its result binds. -/
theorem gep_of_bitcast {structs : List (String × List Ty)} (hs : c.structs = structs) {e : HEnv} {st st₁ : H.State}
    {d : Nat} {q p : Ty} {b : Operand} {idxs : List Operand} {vals : List H.Val} {e₁ : HEnv}
    (hel : eligible structs ⟨[(d, .ptr q)], .gep (.ptr p) b idxs⟩ = true)
    (hi : H.stepInst c I e st (.base (.cast .bitcast b (.ptr q))) = .ok vals st₁)
    (hb : H.bindVals c.structs e [(d, .ptr q)] vals = some e₁) :
    H.stepInst c I e st (.gep (.ptr p) b idxs) = .ok vals st₁ := by
  obtain ⟨d', q', p', b', idxs', heq, hz, hoff⟩ := eligible_spec hel
  simp only [HStmt.mk.injEq, List.cons.injEq, Prod.mk.injEq, and_true, HInst.gep.injEq, Ty.ptr.injEq] at heq
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := heq
  subst hs
  rcases hx : H.evalOp e b with _ | x
  · simp [H.stepInst, hx] at hi
  by_cases hsc : x.isScalar = true
  swap
  · simp [H.stepInst, hx, hsc] at hi
  rw [stepInst_gep_zero hz hoff hx hsc]
  cases x with
  | ptr blk o =>
    simp [H.stepInst, hx, hsc, H.castVal, H.Ty.value] at hi
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨-, hfit⟩ := bindVals_single_inv hb
    simp [H.Val.fitsIn] at hfit
    simp [Nat.mod_eq_of_lt hfit]
  | int bits n =>
    simp [H.stepInst, hx, hsc, H.castVal, H.Ty.value] at hi
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨-, hfit⟩ := bindVals_single_inv hb
    simp [H.Val.fitsIn] at hfit
    simp [Nat.mod_eq_of_lt hfit]
  | agg fs => simp [H.Val.isScalar] at hsc
  | cref g ty pa => simp [H.Val.isScalar] at hsc

theorem mapStmt_cases (structs : List (String × List Ty)) (G : List Nat) (s : HStmt) :
    mapStmt structs G s = s ∨
      ∃ d q p b idxs, s = ⟨[(d, .ptr q)], .gep (.ptr p) b idxs⟩ ∧
        mapStmt structs G s = ⟨[(d, .ptr q)], .base (.cast .bitcast b (.ptr q))⟩ ∧
        eligible structs s = true := by
  unfold mapStmt
  by_cases h : (eligible structs s && G.contains (dstOf s)) = true
  · right
    rw [ite_eq_left h]
    have hel : eligible structs s = true := (Bool.and_eq_true _ _ |>.mp h).1
    obtain ⟨d, q, p, b, idxs, rfl, -⟩ := eligible_spec hel
    exact ⟨d, q, p, b, idxs, rfl, rfl, hel⟩
  · left; rw [ite_eq_right h]

theorem mapStmt_dsts (structs : List (String × List Ty)) (G : List Nat) (s : HStmt) :
    (mapStmt structs G s).dsts = s.dsts := by
  rcases mapStmt_cases structs G s with h | ⟨d, q, p, b, idxs, hs, hm, -⟩
  · rw [h]
  · rw [hm, hs]

/-- The statements with the `gep`s rewritten run as the originals, from the same environment and state, to the same end. -/
theorem execBody_map {C : CallRel (HLang c I)} {structs : List (String × List Ty)} (hs : c.structs = structs)
    {G : List Nat} :
    ∀ (body : List HStmt) {e : HEnv} {st : H.State} {o : BOut H.Val H.State H.Outcome},
      ExecBodyO (HLang c I) C e (body.map (mapStmt structs G)) st o → ExecBodyO (HLang c I) C e body st o
  | [], _, _, _, h => h
  | s :: rest, e, st, o, h => by
    simp only [List.map_cons] at h
    rcases mapStmt_cases structs G s with hsame | ⟨d, q, p, b, idxs, hsg, hm, hel⟩
    · rw [hsame] at h
      rcases execBody_full h with ⟨vs, st₁, e₁, hstep, hbind, hr⟩ | ⟨x, hstep, rfl⟩ |
          ⟨g, as, vs, rs, st₁, e₁, hcall, ha, hc, hbind, hr⟩ | ⟨g, as, vs, x, hcall, ha, hc, rfl⟩
      · exact .step hstep hbind (execBody_map hs rest hr)
      · exact .halt hstep
      · exact .call (hSyn_call.mpr hcall) ha hc hbind (execBody_map hs rest hr)
      · exact .callHalt (hSyn_call.mpr hcall) ha hc
    · rw [hm] at h
      rcases execBody_full h with ⟨vs, st₁, e₁, hstep, hbind, hr⟩ | ⟨x, hstep, rfl⟩ |
          ⟨g, as, vs, rs, st₁, e₁, hcall, ha, hc, hbind, hr⟩ | ⟨g, as, vs, x, hcall, ha, hc, rfl⟩
      · subst hsg
        refine .step (.ok (gep_of_bitcast hs hel ?_ hbind)) hbind (execBody_map hs rest hr)
        cases hstep with
        | ok hi => exact hi
        | alloca hs' => simp at hs'
        | objAlloc hs' => simp at hs'
        | malloc hs' => simp at hs'
      · cases hstep with
        | exit hi =>
          rcases stepInst_cast_cases (c := c) (I := I) e st .bitcast b (.ptr q) with ⟨vs, st₁, h1⟩ | h1
          · rw [h1] at hi; cases hi
          · rw [hi] at h1; simp [stuckI] at h1
        | ub hi =>
          rcases stepInst_cast_cases (c := c) (I := I) e st .bitcast b (.ptr q) with ⟨vs, st₁, h1⟩ | h1
          · rw [h1] at hi; cases hi
          · rw [hi] at h1; simp [stuckI] at h1
        | exhausted hs' => simp at hs'
      · simp at hcall
      · simp at hcall

theorem block_mapFunc {structs : List (String × List Ty)} {G : List Nat} {f : HFunc} {id : Nat} {b' : HBlock}
    (h : hSyn.block? (mapFunc structs G f) id = some b') :
    ∃ b, hSyn.block? f id = some b ∧ b' = mapBlock structs G b := by
  simp only [Syn.block?, hSyn, mapFunc] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none => simp [Function.comp_def, mapBlock, hf] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [Function.comp_def, mapBlock, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

theorem oneBlock_map {C : CallRel (HLang c I)} {structs : List (String × List Ty)} (hs : c.structs = structs)
    {G : List Nat} {f : HFunc} {s : (HLang c I).BState} {n : Next (HLang c I)}
    (h : OneBlock (HLang c I) C (mapFunc structs G f) s n) : OneBlock (HLang c I) C f s n := by
  obtain ⟨env, prev, id, st⟩ := s
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, rfl⟩ := block_mapFunc hb
    exact .goto hb₀ he (execBody_map hs b.body hbody) ht
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, rfl⟩ := block_mapFunc hb
    exact .ret hb₀ he (execBody_map hs b.body hbody) ht
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, rfl⟩ := block_mapFunc hb
    exact .halt hb₀ he (execBody_map hs b.body hbody) ht
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, rfl⟩ := block_mapFunc hb
    exact .bodyHalt hb₀ he (execBody_map hs b.body hbody)

theorem execBlocks_map {C : CallRel (HLang c I)} {structs : List (String × List Ty)} (hs : c.structs = structs)
    {G : List Nat} {f : HFunc} {s : (HLang c I).BState} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C (mapFunc structs G f) s o) : ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih => exact .next (oneBlock_map hs h₁) ih
  | done h₁ => exact .done (oneBlock_map hs h₁)

/-- The `gep`s rewritten: the same behaviour, for any calls. -/
theorem mapSim {structs : List (String × List Ty)} (hs : c.structs = structs) (G : List Nat) (f : HFunc) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc structs G f) f := by
  intro C C' hC ρ args' args st' st o' ha hst h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) (mapFunc structs G f) C C' hC ρ args' args st' st
    o' ha hst h
  have he' : (f.blocks.map (mapBlock structs G)).head? = some e := he
  obtain ⟨b, hb, rfl⟩ : ∃ b, f.blocks.head? = some b ∧ e = mapBlock structs G b := by
    cases hf : f.blocks with
    | nil => simp [hf] at he'
    | cons b bs =>
      simp only [hf, List.map_cons, List.head?_cons, Option.some.injEq] at he'
      exact ⟨b, rfl, he'.symm⟩
  exact ⟨og, ⟨b, env, hb, hp, execBlocks_map hs hr⟩, hog⟩

end sim

theorem checkFunc_sound {structs : List (String × List Ty)} {f f' : HFunc} (h : checkFunc structs f f' = true)
    (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  have h' : mapFunc structs (guess f') f = f' := of_decide_eq_true h
  rw [← h']
  exact mapSim hc _ f

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its rewrite. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs f f'

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eqSub (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl)
    (fun I out out₀ hh => by
      have : out = out₀ := hh
      subst this
      exact H.OutRefines.refl _) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g =
      some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundH (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundH (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when
    `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-- Why a pair is refused (a diagnostic). -/
def whyFunc (structs : List (String × List Ty)) (f f' : HFunc) : Option String :=
  if checkFunc structs f f' then none
  else some "a change other than a `gep` with zero indices rewritten to a `bitcast` of its base"

end Fe.Sonatina.Stage3.Place.GepFold
