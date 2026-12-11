import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Cfg.Rename

/-!
# Renaming one defined id of a function is a refinement (`s3/licm`)

`renameFunc v' v f` is `f` with every occurrence of the id `v'` made `v`: the parameter `v'`, the
destination of a phi or a statement, and a variable operand of a phi, a statement or a terminator.
`renameFunc_sim`: when `v` is no id of `f` (`HFunc.ids`: parameters, and the destinations and operands
of phis, statements and terminators), the renamed function refines `f`, output first,

    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (renameFunc v' v f) f.

`renameOkB v' v f g` is the decidable check (`g` is `renameFunc v' v f`, and `v` is no id of `f`),
`renameOkB_sound` its soundness, and `renameAll_sim` the renaming of a list of pairs, one after the
other (`renameAll`), the targets distinct and no id of `f`.

**The relation.**  The two runs do not have equal environments: the output binds `v` where the input
binds `v'`.  `RenEnv v' v e' e` says `e'[ren x] = e[x]` for every `x ≠ v` (`ren x = v` if `x = v'`, else
`x`): the output's environment, read at the renamed id, is the input's.  It is kept by a binding
(`ren` is injective away from `v`, `RenEnv.insert`), and the instructions and terminators read the
environment only through `evalOp` (`stepInst_mapOps`, `stepTerm_mapOps`, `phiVal_mapOps` of
`Rename.lean`), at operands that are not `v` (`v` is no id of `f`).  The simulation is `Sim` at
`Q s' s := s'.2 = s.2 ∧ RenEnv v' v s'.1 s.1`, as `AdceH.adce_sim`: `oneBlock_sim` matches one block
(`enter_ren`, `body_ren`, the terminator), `Sim.run` the whole run.

**How it composes.**  `FuncSim` at `Rel.eqWith L E` does not mention `E` (`FuncSimAt` reads the values,
states and outcomes, which `Rel.eqWith` makes equalities, and `CallLe`), so `RenEnv` appears only
inside the proof and the statement is at `Rel.eqSub`, as `BranchPrune.checkFunc_sound`'s hops are.
The hops on both sides compose with it by `FuncSim.trans_eqWith` at `Rel.subEnv`:

    FuncSim.trans_eqWith (E₁ := Rel.subEnv L) (E₂ := Rel.subEnv L) (E₃ := Rel.subEnv L) s₂
      (FuncSim.trans_eqWith (E₁ := Rel.subEnv L) (E₂ := Rel.subEnv L) (E₃ := Rel.subEnv L)
        (renameOkB_sound hok c I) s₁)

with `L = HLang c I`, `s₁` the hop to the renamed function's input and `s₂` the hop from its output.

**What it does not need.**  That `v'` is defined, or mentioned (a renaming of an id `f` does not
name is the identity): the hypothesis is `v ∉ f.ids`.  Not proved: the other direction (`f` refines
`renameFunc v' v f`), which no pass of this chain needs.
-/

namespace Fe.Sonatina.Cfg.RenameDef

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-! ## The renaming -/

/-- The id `x` with `v'` renamed to `v`. -/
def renId (v' v x : Nat) : Nat := if x = v' then v else x

/-- The phi with its destination and the variables of its operands renamed. -/
def renamePhi (v' v : Nat) (φ : Phi) : Phi :=
  { mapPhi (renOp (renId v' v)) φ with dst := renId v' v φ.dst }

/-- The statement with its destinations and the variables of its operands renamed. -/
def renameStmt (v' v : Nat) (s : HStmt) : HStmt :=
  { s.mapOps (renOp (renId v' v)) with dsts := s.dsts.map fun d => (renId v' v d.1, d.2) }

/-- The block with every id renamed: phis, statements, terminator. -/
def renameBlock (v' v : Nat) (b : HBlock) : HBlock :=
  { b with
    phis := b.phis.map (renamePhi v' v)
    body := b.body.map (renameStmt v' v)
    term := b.term.mapOps (renOp (renId v' v)) }

/-- The function with every occurrence of the id `v'` made `v`: a parameter, the destination of a
    phi or a statement, and a variable operand of a phi, a statement or a terminator. -/
def renameFunc (v' v : Nat) (f : HFunc) : HFunc :=
  { f with
    params := f.params.map fun p => (renId v' v p.1, p.2)
    blocks := f.blocks.map (renameBlock v' v) }

/-! ## The ids of the renamed function -/

/-- The operands of the fields of `agg.make` or `enum.make`, mapped. -/
theorem filterMap_mapOp (g : Operand → Operand) :
    ∀ args : List AggArg, (args.map (AggArg.mapOp g)).filterMap AggArg.operand? =
      (args.filterMap AggArg.operand?).map g
  | [] => rfl
  | .op o :: args => by
    simp only [AggArg.operand?, List.map_cons, AggArg.mapOp, Option.some.injEq,
      List.filterMap_cons_some, filterMap_mapOp g args]
  | .zero ty :: args => by
    simp only [List.map_cons,
      List.filterMap_cons_none (rfl : AggArg.operand? (AggArg.mapOp g (.zero ty)) = none),
      List.filterMap_cons_none (rfl : AggArg.operand? (.zero ty) = none), filterMap_mapOp g args]

/-- The operands of an instruction with `g` applied are its operands mapped by `g`. -/
theorem ops_mapOps (g : Operand → Operand) (i : HInst) : (i.mapOps g).ops = i.ops.map g := by
  cases i with
  | base i =>
    cases i <;>
      simp only [HInst.ops, HInst.mapOps, Inst.mapOps, Inst.args, List.map_cons, List.map_nil]
  | aggMake ty args => simp only [HInst.mapOps, HInst.ops, filterMap_mapOp]
  | enumMake name variant args => simp only [HInst.mapOps, HInst.ops, filterMap_mapOp]
  | _ => simp only [HInst.ops, HInst.mapOps, List.map_cons, List.map_nil]

/-- The same for a terminator. -/
theorem term_ops_mapOps (g : Operand → Operand) (t : HTerm) : (t.mapOps g).ops = t.ops.map g := by
  cases t with
  | base t => simp only [HTerm.ops, HTerm.mapOps, Term.args_mapOps]
  | _ => simp only [HTerm.ops, HTerm.mapOps, List.map_cons, List.map_nil]

/-- The variables of a renamed operand. -/
theorem renOp_ids (v' v : Nat) (o : Operand) :
    (renOp (renId v' v) o).ids = o.ids.map (renId v' v) := by
  cases o <;> rfl

/-- The ids of the renamed function are the function's, renamed. -/
theorem renameFunc_ids (v' v : Nat) (f : HFunc) :
    (renameFunc v' v f).ids = f.ids.map (renId v' v) := by
  simp only [HFunc.ids, renameFunc, renameBlock, renamePhi, renameStmt, HStmt.mapOps, mapPhi,
    ops_mapOps, term_ops_mapOps, renOp_ids, List.map_append, List.map_flatMap, List.flatMap_map,
    List.map_map, List.map_cons, Function.comp_def]

/-! ## The environments of the two runs -/

/-- `renId` is injective away from the target. -/
theorem renId_inj {v' v d x : Nat} (hd : d ≠ v) (hx : x ≠ v) (h : renId v' v d = renId v' v x) :
    d = x := by
  unfold renId at h
  split_ifs at h <;> omega

/-- The output's environment, read at the renamed ids, is the input's: every id but the target. -/
def RenEnv (v' v : Nat) (e' e : HEnv) : Prop := ∀ x, x ≠ v → e'[renId v' v x]? = e[x]?

/-- Empty environments are related. -/
theorem RenEnv.empty (v' v : Nat) : RenEnv v' v {} {} := fun x _ => by
  simp only [Std.TreeMap.not_mem_emptyc, not_false_eq_true, getElem?_neg]

/-- Binding the same value to `d` in the input and to its renamed id in the output keeps the
    environments related, when `d` is not the target. -/
theorem RenEnv.insert {v' v : Nat} {e' e : HEnv} (he : RenEnv v' v e' e) {d : Nat} (hd : d ≠ v)
    (w : H.Val) : RenEnv v' v (e'.insert (renId v' v d) w) (e.insert d w) := by
  intro x hx
  rw [insert_get, insert_get]
  by_cases h : d = x
  · subst h; simp only [↓reduceIte]
  · have h' : renId v' v d ≠ renId v' v x := fun h' => h (renId_inj hd hx h')
    simp only [h, h', ↓reduceIte]
    exact he x hx

/-- An operand that is not the target reads the same in related environments, renamed in the
    output's. -/
theorem evalOp_ren {v' v : Nat} {e' e : HEnv} (he : RenEnv v' v e' e) {o : Operand}
    (ho : ∀ x ∈ o.ids, x ≠ v) : H.evalOp e' (renOp (renId v' v) o) = H.evalOp e o := by
  cases o with
  | var x =>
    exact he x (ho x (by simp only [Operand.ids, List.mem_cons, List.not_mem_nil, or_false]))
  | imm b n => rfl

/-- Binding values to the renamed destinations and to the destinations keeps the environments
    related. -/
theorem foldl_insert_ren (v' v : Nat) :
    ∀ (ds : List (Nat × Ty)) (vs : List H.Val) {e' e : HEnv}, RenEnv v' v e' e →
      (∀ d ∈ ds, d.1 ≠ v) →
      RenEnv v' v
        (((ds.map fun d => (renId v' v d.1, d.2)).zip vs).foldl
          (fun env (d, w) => env.insert d.1 w) e')
        ((ds.zip vs).foldl (fun env (d, w) => env.insert d.1 w) e)
  | [], _, _, _, he, _ => he
  | _ :: _, [], _, _, he, _ => he
  | d :: ds, w :: vs, _, _, he, hd =>
    foldl_insert_ren v' v ds vs (he.insert (hd d (List.mem_cons_self ..)) w)
      (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd'))

/-- The values fit the types of the renamed destinations as they fit the destinations'. -/
theorem all_zip_ren (v' v : Nat) (structs : List (String × List Ty)) :
    ∀ (ds : List (Nat × Ty)) (vs : List H.Val),
      (((ds.map fun d => (renId v' v d.1, d.2)).zip vs).all fun (d, w) => w.fitsIn structs d.2) =
        ((ds.zip vs).all fun (d, w) => w.fitsIn structs d.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | d :: ds, w :: vs => by
    simp only [List.map_cons, List.zip_cons_cons, List.all_cons, all_zip_ren v' v structs ds vs]

/-- Binding the values to the renamed destinations in the output binds them to the destinations in
    the input, when none is the target, and keeps the environments related. -/
theorem bindVals_ren {v' v : Nat} (structs : List (String × List Ty)) {e' e : HEnv}
    (he : RenEnv v' v e' e) {ds : List (Nat × Ty)} (hd : ∀ d ∈ ds, d.1 ≠ v) {vs : List H.Val}
    {e₁' : HEnv} (h : H.bindVals structs e' (ds.map fun d => (renId v' v d.1, d.2)) vs = some e₁') :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧ RenEnv v' v e₁' e₁ := by
  unfold H.bindVals at h ⊢
  rw [List.length_map, all_zip_ren] at h
  split at h
  · next hc =>
    rw [ite_eq_left hc]
    cases h
    exact ⟨_, rfl, foldl_insert_ren v' v ds vs he hd⟩
  · cases h

/-! ## Statements and terminators -/

/-- An instruction whose operands were mapped and is a call was a call, with the arguments
    mapped. -/
theorem mapOps_eq_call {g : Operand → Operand} {i : HInst} {callee : String}
    {as' : List Operand} (h : i.mapOps g = .base (.call callee as')) :
    ∃ as, i = .base (.call callee as) ∧ as' = as.map g := by
  cases i with
  | base i =>
    cases i with
    | call callee' as =>
      simp only [HInst.mapOps, Inst.mapOps, HInst.base.injEq, Inst.call.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨as, rfl, rfl⟩
    | _ => simp only [HInst.mapOps, Inst.mapOps, HInst.base.injEq, reduceCtorEq] at h
  | _ => simp only [HInst.mapOps, reduceCtorEq] at h

/-- A statement not a call steps by its instruction alone. -/
theorem hstep_congr_inst {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {s s' : HStmt}
    {r : SRes H.Val H.State H.Outcome} (h : HStep c I e st s r) (hi : s.inst = s'.inst) :
    HStep c I e st s' r := by
  cases h with
  | ok h => exact .ok (hi ▸ h)
  | exit h => exact .exit (hi ▸ h)
  | ub h => exact .ub (hi ▸ h)
  | alloca hs hn ha hf => exact .alloca (hi ▸ hs) hn ha hf
  | objAlloc hs hn ha hf => exact .objAlloc (hi ▸ hs) hn ha hf
  | malloc hs hv hsc hbud ha hf => exact .malloc (hi ▸ hs) hv hsc hbud ha hf
  | exhausted hs hv hsc hbud => exact .exhausted (hi ▸ hs) hv hsc hbud

/-- A renamed statement, in the output's environment, steps as the original in the input's. -/
theorem hstep_ren {c : H.Ctx} {I : ExecutionEnv} {v' v : Nat} {e' e : HEnv}
    (he : RenEnv v' v e' e) {st : H.State} {s : HStmt}
    (ho : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ≠ v) {r : SRes H.Val H.State H.Outcome} (h : HStep c I e' st (renameStmt v' v s) r) :
    HStep c I e st s r :=
  hstep_mapOps (g := renOp (renId v' v)) (fun o hm => evalOp_ren he (ho o hm))
    (hstep_congr_inst h rfl)

/-! ## A block -/

section run

variable {c : H.Ctx} {I : ExecutionEnv}

/-- The renamed statements run in the output's environment as the original ones in the input's: the
    input halts with an excuse, or ends the same way, in related environments (`bref` at
    `RenEnv`), the output's calls answered as the input's, related. -/
theorem body_ren {v' v : Nat} {C' C : CallRel (HLang c I)}
    (hC : CallLe (Rel.eqSub (HLang c I)) C' C) :
    ∀ (l : List HStmt), (∀ s ∈ l, ∀ d ∈ s.dsts, d.1 ≠ v) →
      (∀ s ∈ l, ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ≠ v) →
      ∀ {e' e : (HLang c I).Env} {st : (HLang c I).St} {b' : (HLang c I).BO}, RenEnv v' v e' e →
        ExecBodyO (HLang c I) C' e' (l.map (renameStmt v' v)) st b' →
        ∃ b, ExecBodyO (HLang c I) C e l st b ∧
          (Rel.eqWith (HLang c I) (RenEnv v' v)).bref () b' b
  | [], _, _, e', e, st, b', he, h => by
    cases h
    exact ⟨_, .nil, .inr ⟨(), trivial, he, rfl⟩⟩
  | s :: l, hd, ho, e', e, st, b', he, h => by
    have hdl : ∀ s' ∈ l, ∀ d ∈ s'.dsts, d.1 ≠ v :=
      fun s' hs' => hd s' (List.mem_cons_of_mem _ hs')
    have hol : ∀ s' ∈ l, ∀ o ∈ s'.inst.ops, ∀ x ∈ o.ids, x ≠ v :=
      fun s' hs' => ho s' (List.mem_cons_of_mem _ hs')
    have hds : ∀ d ∈ s.dsts, d.1 ≠ v := hd s (List.mem_cons_self ..)
    have hos : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ≠ v := ho s (List.mem_cons_self ..)
    rw [List.map_cons] at h
    cases h with
    | step hs hb hr =>
      obtain ⟨e₁, hb₁, he₁⟩ := bindVals_ren c.structs he hds hb
      obtain ⟨b, hb₂, hbr⟩ := body_ren hC l hdl hol he₁ hr
      exact ⟨b, .step (hstep_ren he hos hs) hb₁ hb₂, hbr⟩
    | halt hs => exact ⟨_, .halt (hstep_ren he hos hs), .inr rfl⟩
    | call hs ha hc hb hr =>
      have hi' : s.inst.mapOps (renOp (renId v' v)) = _ := hSyn_call.mp hs
      obtain ⟨as, hi, rfl⟩ := mapOps_eq_call hi'
      have hag : ∀ o ∈ as, H.evalOp e' (renOp (renId v' v) o) = H.evalOp e o := fun o hm =>
        evalOp_ren he (hos o (by simp only [HInst.ops, hi, Inst.args, hm]))
      have ha' : as.mapM (H.evalOp e) = some _ := (mapM_agree _ _ _ as hag).symm.trans ha
      obtain ⟨o, hc₀, hor⟩ := hC () _ _ _ _ _ _ (Rel.forall₂_eq _) rfl hc
      rcases hor with ⟨x, rfl, hx⟩ | hor
      · exact ⟨_, .callHalt (hSyn_call.mpr hi) ha' hc₀, .inl ⟨x, rfl, hx⟩⟩
      · obtain rfl := Rel.eqWith_fres hor
        obtain ⟨e₁, hb₁, he₁⟩ := bindVals_ren c.structs he hds hb
        obtain ⟨b, hb₂, hbr⟩ := body_ren hC l hdl hol he₁ hr
        exact ⟨b, .call (hSyn_call.mpr hi) ha' hc₀ hb₁ hb₂, hbr⟩
    | callHalt hs ha hc =>
      have hi' : s.inst.mapOps (renOp (renId v' v)) = _ := hSyn_call.mp hs
      obtain ⟨as, hi, rfl⟩ := mapOps_eq_call hi'
      have hag : ∀ o ∈ as, H.evalOp e' (renOp (renId v' v) o) = H.evalOp e o := fun o hm =>
        evalOp_ren he (hos o (by simp only [HInst.ops, hi, Inst.args, hm]))
      have ha' : as.mapM (H.evalOp e) = some _ := (mapM_agree _ _ _ as hag).symm.trans ha
      obtain ⟨o, hc₀, hor⟩ := hC () _ _ _ _ _ _ (Rel.forall₂_eq _) rfl hc
      rcases hor with ⟨x, rfl, hx⟩ | hor
      · exact ⟨_, .callHalt (hSyn_call.mpr hi) ha' hc₀, .inl ⟨x, rfl, hx⟩⟩
      · obtain rfl := Rel.eqWith_fres hor
        exact ⟨_, .callHalt (hSyn_call.mpr hi) ha' hc₀, .inr rfl⟩

/-- Entering the renamed block from the output's environment is entering the original from the
    input's, when the phis name no target. -/
theorem enter_ren {v' v : Nat} {e' e : HEnv} (he : RenEnv v' v e' e) {b : HBlock} {p : Option Nat}
    (hp : ∀ φ ∈ b.phis, φ.dst ≠ v)
    (ho : ∀ φ ∈ b.phis, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ≠ v) {e₁' : HEnv}
    (h : (HLang c I).enter e' p (renameBlock v' v b) = some e₁') :
    ∃ e₁, (HLang c I).enter e p b = some e₁ ∧ RenEnv v' v e₁' e₁ := by
  rw [← enter_eq c I, enter_phiVals] at h ⊢
  have hv : phiVals e' p (renameBlock v' v b).phis = phiVals e p b.phis :=
    mapM_map_agree (renamePhi v' v) (phiVal e' p) (phiVal e p) b.phis fun φ hφ =>
      phiVal_mapOps p (fun q hq => evalOp_ren he (ho φ hφ q hq))
  rw [hv] at h
  have hm : (renameBlock v' v b).phis.map (fun φ => (φ.dst, φ.ty)) =
      (b.phis.map fun φ => (φ.dst, φ.ty)).map fun d => (renId v' v d.1, d.2) := by
    simp only [renameBlock, renamePhi, mapPhi, List.map_map, Function.comp_def]
  rw [hm] at h
  cases hp' : phiVals e p b.phis with
  | none => rw [hp'] at h; cases h
  | some vals =>
    rw [hp'] at h
    simp only [Option.bind_some] at h ⊢
    exact bindVals_ren c.structs he (fun d hd => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      exact hp φ hφ) h

/-- A block of the renamed function is a renamed block of the function. -/
theorem block_rename {v' v : Nat} {f : HFunc} {id : Nat} {b' : HBlock}
    (h : hSyn.block? (renameFunc v' v f) id = some b') :
    ∃ b, hSyn.block? f id = some b ∧ b' = renameBlock v' v b := by
  simp only [Syn.block?, hSyn, renameFunc] at h ⊢
  rw [List.find?_map] at h
  cases hf : f.blocks.find? (fun b => b.id == id) with
  | none =>
    simp only [Function.comp_apply, renameBlock, Function.comp_def, hf, Option.map_none, reduceCtorEq] at h
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [Function.comp_def, renameBlock, hf, Option.map_some, Option.some.injEq] at h
    exact h.symm

/-- One block of the renamed function is matched by the input: from block states with the same
    predecessor, block and state and related environments, the input halts with an excuse, or goes
    on to a related state, or ends as the output does. -/
theorem oneBlock_sim {v' v : Nat} {f : HFunc} (hv : v ∉ f.ids) {C' C : CallRel (HLang c I)}
    (hC : CallLe (Rel.eqSub (HLang c I)) C' C) :
    Sim (HLang c I) C' C (renameFunc v' v f) f
      (fun s' s => s'.2 = s.2 ∧ RenEnv v' v s'.1 s.1) ((Rel.eqSub (HLang c I)).fres ()) := by
  rintro ⟨e', p', id', st'⟩ ⟨e, p, id, st⟩ n' ⟨hs, he⟩ h₁
  have hs' : (p, id, st) = (p', id', st') := hs.symm
  simp only [Prod.mk.injEq] at hs'
  obtain ⟨rfl, rfl, rfl⟩ := hs'
  obtain ⟨b', e₁', hb', he₁', hrest⟩ := h₁.parts
  obtain ⟨b, hb, rfl⟩ := block_rename hb'
  have hin := HFunc.blockIn (List.mem_of_find?_eq_some hb)
  have hne : ∀ x ∈ f.ids, x ≠ v := fun x hx hxv => hv (hxv ▸ hx)
  obtain ⟨e₁, he₁, hr₁⟩ := enter_ren he (fun φ hφ => hne _ (hin.phiDst φ hφ))
    (fun φ hφ q hq x hx => hne x (hin.phiOps φ hφ q hq x hx)) he₁'
  have hd : ∀ s ∈ b.body, ∀ d ∈ s.dsts, d.1 ≠ v := fun s hs d hd => hne _ (hin.dsts s hs d hd)
  have ho : ∀ s ∈ b.body, ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ≠ v :=
    fun s hs o ho x hx => hne x (hin.ops s hs o ho x hx)
  rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
  · obtain ⟨bo, hbo, hbr⟩ := body_ren hC b.body hd ho hr₁ hb'
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .done (.bodyHalt hb he₁ hbo)⟩
    · cases bo with
      | cont _ _ => exact hbr.elim
      | halt x => exact .inr ⟨_, .done (.bodyHalt hb he₁ hbo), hbr⟩
  · obtain ⟨bo, hbo, hbr⟩ := body_ren hC b.body hd ho hr₁ hb'
    rcases hbr with ⟨x, rfl, hx⟩ | hbr
    · exact .inl ⟨x, hx, .done (.bodyHalt hb he₁ hbo)⟩
    · cases bo with
      | halt x => exact hbr.elim
      | cont e₂ st₂ =>
        obtain ⟨_, -, hr₂, hst⟩ := hbr
        have hst' : st₂' = st₂ := hst
        subst hst'
        have ht : hTRes st₂' (H.stepTerm I e₂ st₂' b.term) = some r' := by
          rw [← stepTerm_mapOps I st₂' (renOp (renId v' v)) b.term fun o hm =>
            evalOp_ren hr₂ fun x hx => hne x (hin.term o hm x hx)]
          exact ht'
        have hob := OneBlock.of_term hb he₁ hbo ht
        cases r' with
        | goto d st₃ => exact .inr ⟨(e₂, some id, d, st₃), ⟨rfl, hr₂⟩, fun o ho => .next hob ho⟩
        | ret vs st₃ => exact .inr ⟨.ret vs st₃, .done hob, Rel.eqWith_fres_refl _⟩
        | halt x => exact .inr ⟨.halt x, .done hob, Rel.eqWith_fres_refl _⟩

end run

/-! ## The function -/

/-- Renaming one id of a function to an id it does not mention is a refinement: every run of the
    renamed function, from the same arguments and state, with calls answered as the original's are,
    is a run of the original that ends the same way or halts with an excuse.  The relation is
    `Rel.eqSub`: `FuncSim` does not mention its environment relation (the one the proof carries
    is `RenEnv`), so the statement composes with the other steps' `FuncSim`s at `Rel.eqSub` by
    `FuncSim.trans_eqWith`. -/
theorem renameFunc_sim (c : H.Ctx) (I : ExecutionEnv) {f : HFunc} {v' v : Nat} (hv : v ∉ f.ids) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (renameFunc v' v f) f := by
  intro C C' hC ρ args' args st' st o' ha hs ⟨e₀', env', he₀', hp', hr'⟩
  obtain rfl := Rel.eqWith_vals ha
  have hst : st' = st := hs
  subst hst
  have he' : (f.blocks.map (renameBlock v' v)).head? = some e₀' := he₀'
  rw [List.head?_map] at he'
  obtain ⟨e₀, hh, rfl⟩ : ∃ e₀, f.blocks.head? = some e₀ ∧ renameBlock v' v e₀ = e₀' := by
    cases hf : f.blocks.head? with
    | none => rw [hf] at he'; simp only [Option.map_none, reduceCtorEq] at he'
    | some e₀ => rw [hf] at he'; exact ⟨e₀, rfl, Option.some.inj he'⟩
  have hp'' : H.bindVals c.structs {} (f.params.map fun p => (renId v' v p.1, p.2)) args' =
      some env' := hp'
  obtain ⟨env, hp, henv⟩ := bindVals_ren c.structs (RenEnv.empty v' v)
    (fun d hd hdv => hv (hdv ▸ HFunc.param_mem hd)) hp''
  obtain ⟨o, ho, hor⟩ := (oneBlock_sim hv hC).run hr' (env, none, hSyn.bid e₀, st') ⟨rfl, henv⟩
  exact ⟨o, ⟨e₀, env, hh, hp, ho⟩, hor⟩

/-- The check: `g` is `f` with `v'` renamed to `v`, and `v` is an id `f` does not mention. -/
def renameOkB (v' v : Nat) (f g : HFunc) : Bool :=
  decide (g = renameFunc v' v f) && !f.ids.contains v

/-- An accepted pair is a refinement, output first. -/
theorem renameOkB_sound {v' v : Nat} {f g : HFunc} (h : renameOkB v' v f g = true) (c : H.Ctx)
    (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) g f := by
  obtain ⟨hg, hc⟩ := Bool.and_eq_true_iff.mp h
  obtain rfl := of_decide_eq_true hg
  exact renameFunc_sim c I fun hm => by
    simp only [List.contains_eq_mem, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at hc
    exact hc hm

/-- The renamings of the pairs, one after the other. -/
def renameAll (ps : List (Nat × Nat)) (f : HFunc) : HFunc :=
  ps.foldl (fun f p => renameFunc p.1 p.2 f) f

/-- Renaming each pair's source to its target, the targets distinct and none an id of `f`, is a
    refinement. -/
theorem renameAll_sim (c : H.Ctx) (I : ExecutionEnv) :
    ∀ (ps : List (Nat × Nat)) {f : HFunc}, (∀ p ∈ ps, p.2 ∉ f.ids) → (ps.map (·.2)).Nodup →
      FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (renameAll ps f) f
  | [], f, _, _ => FuncSim.refl (fundH c I) f
  | p :: ps, f, hf, hnd => by
    have hfresh : ∀ q ∈ ps, q.2 ∉ (renameFunc p.1 p.2 f).ids := by
      intro q hq hmem
      rw [renameFunc_ids] at hmem
      obtain ⟨y, hy, hyq⟩ := List.mem_map.mp hmem
      by_cases hyp : y = p.1
      · rw [List.map_cons, List.nodup_cons] at hnd
        refine hnd.1 (List.mem_map.mpr ⟨q, hq, ?_⟩)
        simp only [renId, hyp, ↓reduceIte] at hyq
        exact hyq.symm
      · simp only [renId, hyp, ↓reduceIte] at hyq
        exact hf q (List.mem_cons_of_mem _ hq) (hyq ▸ hy)
    exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
      (E₃ := Rel.subEnv (HLang c I)) (renameAll_sim c I ps hfresh (List.nodup_cons.mp hnd).2)
      (renameFunc_sim c I (hf p (List.mem_cons_self ..)))

/-- `renameFunc` preserves the dominator tree of `f`. -/
theorem dom_renameFunc (v' v : Nat) (f : HFunc) : (renameFunc v' v f).dom = f.dom := by
  apply HFunc.dom_eq_of_blocks
  simp only [renameFunc, List.map_map, Function.comp_def]
  congr 1; funext b
  simp [renameBlock, HTerm.skel_succs_mapOps]

/-- `renameAll` preserves the dominator tree of `f`. -/
theorem dom_renameAll (ps : List (Nat × Nat)) (f : HFunc) : (renameAll ps f).dom = f.dom := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    simp only [renameAll, List.foldl_cons]
    exact (ih _).trans (dom_renameFunc p.1 p.2 f)

/-! ## Single-pass map-backed renaming -/

/-- Apply an id renaming `g` to a phi's destination and operand variables. -/
def mapIdsPhi (g : Nat → Nat) (φ : Phi) : Phi :=
  { mapPhi (renOp g) φ with dst := g φ.dst }

/-- Apply an id renaming `g` to a statement's destinations and operand variables. -/
def mapIdsStmt (g : Nat → Nat) (s : HStmt) : HStmt :=
  { s.mapOps (renOp g) with dsts := s.dsts.map fun d => (g d.1, d.2) }

/-- Apply an id renaming `g` to every id in a block. -/
def mapIdsBlock (g : Nat → Nat) (b : HBlock) : HBlock :=
  { b with
    phis := b.phis.map (mapIdsPhi g)
    body := b.body.map (mapIdsStmt g)
    term := b.term.mapOps (renOp g) }

/-- Apply an id renaming `g` to every parameter, destination, and operand variable in a function. -/
def mapIds (g : Nat → Nat) (f : HFunc) : HFunc :=
  { f with
    params := f.params.map fun p => (g p.1, p.2)
    blocks := f.blocks.map (mapIdsBlock g) }

/-- Map-backed id lookup: replaces `x` by `M.find? x`, defaulting to `x`. -/
def renIdM (M : Steps.NatMap Nat) (x : Nat) : Nat := (M.find? x).getD x

/-- Single-pass renaming of `f` using a precomputed `NatMap` of `(source, target)` pairs. -/
def renameFuncM (M : Steps.NatMap Nat) (f : HFunc) : HFunc := mapIds (renIdM M) f

private theorem renOp_comp (g₁ g₂ : Nat → Nat) (o : Operand) :
    renOp g₂ (renOp g₁ o) = renOp (g₂ ∘ g₁) o := by
  cases o <;> rfl

private theorem aggArg_mapOp_comp (g₁ g₂ : Operand → Operand) (a : AggArg) :
    (a.mapOp g₁).mapOp g₂ = a.mapOp (g₂ ∘ g₁) := by
  cases a <;> rfl

private theorem inst_mapOps_comp (g₁ g₂ : Operand → Operand) (i : Inst) :
    (i.mapOps g₁).mapOps g₂ = i.mapOps (g₂ ∘ g₁) := by
  cases i <;> simp [Inst.mapOps, List.map_map]

private theorem hinst_mapOps_comp (g₁ g₂ : Operand → Operand) (i : HInst) :
    (i.mapOps g₁).mapOps g₂ = i.mapOps (g₂ ∘ g₁) := by
  cases i with
  | base i => simp only [HInst.mapOps, inst_mapOps_comp]
  | aggMake ty args => simp only [HInst.mapOps, List.map_map]; congr 2; funext a; exact aggArg_mapOp_comp g₁ g₂ a
  | enumMake name variant args => simp only [HInst.mapOps, List.map_map]; congr 2; funext a; exact aggArg_mapOp_comp g₁ g₂ a
  | _ => simp [HInst.mapOps, List.map_map]

private theorem term_mapOps_comp (g₁ g₂ : Operand → Operand) (t : Term) :
    (t.mapOps g₁).mapOps g₂ = t.mapOps (g₂ ∘ g₁) := by
  cases t with
  | brTable s d bs => simp [Term.mapOps, List.map_map]
  | _ => simp [Term.mapOps, List.map_map]

private theorem hterm_mapOps_comp (g₁ g₂ : Operand → Operand) (t : HTerm) :
    (t.mapOps g₁).mapOps g₂ = t.mapOps (g₂ ∘ g₁) := by
  cases t with
  | base t => simp only [HTerm.mapOps, term_mapOps_comp]
  | _ => simp [HTerm.mapOps]

private theorem mapIds_comp (g₁ g₂ : Nat → Nat) (f : HFunc) :
    mapIds g₂ (mapIds g₁ f) = mapIds (g₂ ∘ g₁) f := by
  have hren : renOp g₂ ∘ renOp g₁ = renOp (g₂ ∘ g₁) := funext (renOp_comp g₁ g₂)
  cases f with
  | mk name params ret blocks =>
    simp only [mapIds, List.map_map, HFunc.mk.injEq, true_and]
    constructor
    · rfl
    · congr 1; funext b
      cases b with
      | mk id phis body term =>
        simp only [Function.comp_def, mapIdsBlock, List.map_map, HBlock.mk.injEq, true_and]
        refine ⟨?_, ?_, ?_⟩
        · congr 1; funext φ
          cases φ with
          | mk dst ty inc =>
            simp only [Function.comp_def, mapIdsPhi, mapPhi, List.map_map, Phi.mk.injEq, true_and]
            congr 1; funext p
            simp only [Prod.mk.injEq, and_true]
            exact renOp_comp g₁ g₂ p.1
        · congr 1; funext s
          cases s with
          | mk dsts inst =>
            simp only [Function.comp_def, mapIdsStmt, HStmt.mapOps, List.map_map, HStmt.mk.injEq, true_and]
            rw [hinst_mapOps_comp, hren]; rfl
        · rw [hterm_mapOps_comp, hren]; rfl

private theorem foldl_renId_comp :
    ∀ (ps : List (Nat × Nat)) (g : Nat → Nat) (x : Nat),
      (ps.foldl (fun h p => renId p.1 p.2 ∘ h) g) x =
        (ps.foldl (fun h p => renId p.1 p.2 ∘ h) id) (g x)
  | [], _, _ => rfl
  | p :: ps, g, x => by
    simp only [List.foldl_cons]
    rw [foldl_renId_comp ps (renId p.1 p.2 ∘ g) x, foldl_renId_comp ps (renId p.1 p.2 ∘ id) (g x)]
    rfl

private theorem foldl_renId_eq_lookup :
    ∀ (ps : List (Nat × Nat)),
      (∀ p ∈ ps, ∀ q ∈ ps, p.2 ≠ q.1) →
      ∀ x, (ps.foldl (fun h p => renId p.1 p.2 ∘ h) id) x = (ps.lookup x).getD x
  | [], _, _ => rfl
  | (a, b) :: ps, hdisj, x => by
    have hdisj' : ∀ p ∈ ps, ∀ q ∈ ps, p.2 ≠ q.1 :=
      fun p hp q hq => hdisj p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons]
    rw [foldl_renId_comp ps (renId a b ∘ id) x, foldl_renId_eq_lookup ps hdisj']
    by_cases hxa : x = a
    · subst hxa
      have hnone : ps.lookup b = none := by
        cases hl : ps.lookup b with
        | none => rfl
        | some v =>
          have hmem : (b, v) ∈ ps := Steps.mem_of_lookup hl
          exact absurd rfl (hdisj (x, b) (List.mem_cons_self ..) (b, v) (List.mem_cons_of_mem _ hmem))
      simp [renId, List.lookup, hnone]
    · have hne : (x == a) = false := beq_false_of_ne hxa
      simp [renId, hxa, List.lookup, hne]

private theorem renameAll_eq_mapIds_aux :
    ∀ (ps : List (Nat × Nat)) (g : Nat → Nat) (f : HFunc),
      renameAll ps (mapIds g f) = mapIds (ps.foldl (fun h p => renId p.1 p.2 ∘ h) g) f
  | [], _, _ => rfl
  | p :: ps, g, f => by
    simp only [renameAll, List.foldl_cons]
    change renameAll ps (mapIds (renId p.1 p.2) (mapIds g f)) = _
    rw [mapIds_comp, renameAll_eq_mapIds_aux ps (renId p.1 p.2 ∘ g) f]

/-- Single-pass `renameFuncM (.ofList ps) f` equals `renameAll ps f` whenever no target id of `ps`
    is also a source id of `ps`. -/
theorem renameAll_eq_renameFuncM {ps : List (Nat × Nat)} (hdisj : ∀ p ∈ ps, ∀ q ∈ ps, p.2 ≠ q.1)
    (f : HFunc) : renameAll ps f = renameFuncM (.ofList ps) f := by
  have hid : mapIds id f = f := by
    have hren : renOp id = id := funext fun o => by cases o <;> rfl
    cases f with
    | mk name params ret blocks =>
      simp only [mapIds, HFunc.mk.injEq, true_and]
      constructor
      · simp
      · refine List.map_id'' (fun b => ?_) blocks
        cases b with
        | mk id phis body term =>
          simp only [mapIdsBlock, HBlock.mk.injEq, true_and]
          refine ⟨?_, ?_, ?_⟩
          · refine List.map_id'' (fun φ => ?_) phis
            cases φ with
            | mk dst ty inc =>
              simp only [mapIdsPhi, mapPhi, hren, id_eq, Phi.mk.injEq, true_and]
              exact List.map_id'' (fun p => rfl) inc
          · refine List.map_id'' (fun s => ?_) body
            cases s with
            | mk dsts inst =>
              simp only [mapIdsStmt, HStmt.mapOps, hren, HStmt.mk.injEq]
              refine ⟨List.map_id'' (fun d => rfl) dsts, ?_⟩
              cases inst with
              | base i =>
                cases i <;> simp [HInst.mapOps, Inst.mapOps]
              | aggMake ty args =>
                simp only [HInst.mapOps, HInst.aggMake.injEq, true_and]
                exact List.map_id'' (fun a => by cases a <;> rfl) args
              | enumMake name variant args =>
                simp only [HInst.mapOps, HInst.enumMake.injEq, true_and]
                exact List.map_id'' (fun a => by cases a <;> rfl) args
              | _ => simp [HInst.mapOps]
          · cases term with
            | base t =>
              cases t with
              | brTable s d bs =>
                simp only [HTerm.mapOps, Term.mapOps, hren, id_eq, HTerm.base.injEq, Term.brTable.injEq, true_and]
                exact List.map_id'' (fun p => rfl) bs
              | _ => simp [HTerm.mapOps, Term.mapOps, hren]
            | _ => simp [HTerm.mapOps, hren]
  have hfun : ps.foldl (fun h p => renId p.1 p.2 ∘ h) id = renIdM (.ofList ps) := by
    funext x
    rw [foldl_renId_eq_lookup ps hdisj x, renIdM, Steps.NatMap.find?_ofList]
  calc renameAll ps f
      = renameAll ps (mapIds id f) := by rw [hid]
    _ = mapIds (ps.foldl (fun h p => renId p.1 p.2 ∘ h) id) f := renameAll_eq_mapIds_aux ps id f
    _ = renameFuncM (.ofList ps) f := by rw [hfun]; rfl

end Fe.Sonatina.Cfg.RenameDef
