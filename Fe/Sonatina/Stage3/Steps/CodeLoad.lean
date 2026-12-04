import Fe.Sonatina.Stage3.Steps.CodeLoadWin
import Fe.Sonatina.Stage3.Steps.UpdateF
import Fe.Sonatina.Stage3.Place.Globals

/-!
# `evm_code_load` (`s3/s7c`)

Sonatina's `evm_legalize` replaces `vD.i256 = evm_code_load off` by `alloca i256`,
`evm_code_copy`, `mload` (`CodeLoadWin.lean`), and renames the result.  `EvmLeg` reads the first
statement as one `evm_code_load` with the result renamed (`RK.codeLoad`); `CodeLoad.checkFunc f f'`
checks that `f'` is `f` with some `evm_code_load`s expanded to the window, nothing else changed, and
`checkFunc_sound` that a pair it accepts is a refinement (`FuncSim` at `Rel.injSub`, `Cfg/InjH.lean`:
the scratch block is outside the injection and dead after the `mload`).  There is no renaming: the
window defines the result's own id `vD`.

**What `checkFunc` checks.**
- the same name, parameters and return types, the same blocks in the same order with the same ids,
  phis and terminators;
- each block's statements are the input's, except that an `evm_code_load off` may be, at its place,
  the window for the same `off` and `vD` (`winOk`, the scratch id `vP` read off the output), when
  `off` is a variable or an immediate below `2 ^ 256` (`immOk`);
- the scratch ids `vP` are not named anywhere in `f`;
- no declaration of `f'` binds an integer wider than 256 bits (`declsWB`).

**Why.**  `evm_code_load` reads the code at `st.uword v` (the offset modulo `2 ^ 256`),
`evm_code_copy` at `st.word v`; they agree for an offset below `2 ^ 256`.  An immediate is checked; a
variable's value is below `2 ^ 256` because a declaration binds only values that fit its type
(`bindVals`) and no declaration has an integer type above 256 bits (`WB`, `declsWB`).  The scratch
ids not being in `f` keeps the window's definition of `vP` from overwriting an id the rest of the
function reads, so the environments stay related (`EnvM`) on the input's ids.

**No dominance fact is needed.**  An unbound operand is `stuck`, which has no derivation: the
window and the `evm_code_load` read the same operand, bound in both or in neither.
-/

namespace Fe.Sonatina.Stage3.Place.CodeLoad

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.S11a

/-! ## No renaming -/

theorem renOp_id' : renOp id = (id : Operand → Operand) := funext renOp_id

theorem AggArg.mapOp_id : AggArg.mapOp id = id := by funext a; cases a <;> rfl

theorem Inst.mapOps_id (i : Inst) : i.mapOps id = i := by
  cases i <;> simp [Inst.mapOps]

theorem HInst.mapOps_id (i : HInst) : i.mapOps (renOp id) = i := by
  rw [renOp_id']
  cases i <;> simp [HInst.mapOps, Inst.mapOps_id, AggArg.mapOp_id]

theorem HStmt.mapOps_id (s : HStmt) : s.mapOps (renOp id) = s := by
  simp [HStmt.mapOps, HInst.mapOps_id]

theorem Term.mapOps_id (t : Term) : t.mapOps id = t := by
  cases t <;> simp [Term.mapOps]

theorem HTerm.mapOps_id (t : HTerm) : t.mapOps (renOp id) = t := by
  rw [renOp_id']
  cases t <;> simp [HTerm.mapOps, Term.mapOps_id]

theorem mapPhi_id (φ : Phi) : mapPhi (renOp id) φ = φ := by
  rw [renOp_id']
  simp [mapPhi]

theorem mapPhi_id_list : ∀ l : List Phi, l.map (mapPhi (renOp id)) = l
  | [] => rfl
  | φ :: l => by rw [List.map_cons, mapPhi_id, mapPhi_id_list l]

/-! ## The check -/

/-- The window at the head of `body` for the offset `off` and result `vD`, with the scratch id `vP`
    read off it (not trusted), and the statements that follow. -/
def winOk (off : Operand) (vD : Nat) (body : List HStmt) : Option (Nat × List HStmt) :=
  let vP := dstOf (body.getD 0 default)
  if body.take 3 = win vP off vD then some (vP, body.drop 3) else none

theorem winOk_spec {off : Operand} {vD : Nat} {body : List HStmt} {vP : Nat} {rest : List HStmt}
    (h : winOk off vD body = some (vP, rest)) : body = win vP off vD ++ rest := by
  simp only [winOk] at h
  split at h
  · rename_i hc
    cases h
    rw [← hc]
    exact (List.take_append_drop _ _).symm
  · cases h

/-- A block's statements against the output's: each is the input's, or an `evm_code_load off` whose
    offset is a word is the window for it.  The scratch ids the windows define. -/
def bodyOk : List HStmt → List HStmt → Except String (List Nat)
  | [], [] => .ok []
  | [], _ :: _ => .error "statements differ"
  | _ :: _, [] => .error "statements differ"
  | s :: rest, s' :: rest' =>
    if s' = s then bodyOk rest rest'
    else match s.dsts, s.inst with
      | [(vD, .int 256)], .base (.evm .codeLoad [off]) =>
        if immOk off then
          match winOk off vD (s' :: rest') with
          | some (vP, rest'') => Except.map (vP :: ·) (bodyOk rest rest'')
          | none => .error "window differs"
        else .error "an immediate offset is not below 2^256"
      | _, _ => .error "statements differ"

/-- The blocks, one by one: the same id, phis and terminator, statements (`bodyOk`).  The scratch ids
    the windows define. -/
def blocksOk : List HBlock → List HBlock → Except String (List Nat)
  | [], [] => .ok []
  | b :: bs, b' :: bs' =>
    if b'.id ≠ b.id then .error "block ids differ"
    else if b'.phis ≠ b.phis then .error "phis differ"
    else if b'.term ≠ b.term then .error "terminator differs"
    else
      match bodyOk b.body b'.body with
      | .error e => .error e
      | .ok sc =>
        match blocksOk bs bs' with
        | .error e => .error e
        | .ok sc' => .ok (sc ++ sc')
  | _, _ => .error "blocks differ"

/-- No declaration of the function binds an integer of more than 256 bits. -/
def declsWB (f : HFunc) : Bool :=
  f.params.all (fun d => tyWB d.2) &&
    f.blocks.all fun b => b.phis.all (fun φ => tyWB φ.ty) &&
      b.body.all fun s => s.dsts.all fun d => tyWB d.2

/-- Why `checkFunc` rejects the pair, if it does. -/
def whyFunc (f f' : HFunc) : Option String :=
  if f'.name ≠ f.name then some "function name"
  else if f'.params ≠ f.params then some "parameters differ"
  else if f'.rets ≠ f.rets then some "return types differ"
  else if !declsWB f' then some "a declaration binds an integer of more than 256 bits"
  else match blocksOk f.blocks f'.blocks with
    | .error e => some e
    | .ok sc =>
      let K := idSet f
      if !sc.all (fun x => (K.find? x).isNone) then some "a scratch id is in the input"
      else none

/-- `f'` is `f` with some `evm_code_load`s expanded to windows. -/
def checkFunc (f f' : HFunc) : Bool := (whyFunc f f').isNone

/-! ### What an accepted pair gives -/

theorem checkFunc_spec {f f' : HFunc} (h : checkFunc f f' = true) :
    f'.name = f.name ∧ f'.params = f.params ∧ declsWB f' = true ∧
      ∃ sc, blocksOk f.blocks f'.blocks = .ok sc ∧ ∀ x ∈ sc, x ∉ f.ids := by
  unfold checkFunc whyFunc at h
  simp only [Option.isNone_iff_eq_none] at h
  by_cases h1 : f'.name = f.name
  swap; · simp [h1] at h
  by_cases h2 : f'.params = f.params
  swap; · simp [h1, h2] at h
  by_cases h3 : f'.rets = f.rets
  swap; · simp [h1, h2, h3] at h
  by_cases h4 : declsWB f' = true
  swap; · simp [h1, h2, h3, h4] at h
  simp only [h1, h2, h3, h4, ne_eq, not_true_eq_false, ↓reduceIte, Bool.not_true,
    Bool.false_eq_true] at h
  rcases hb : blocksOk f.blocks f'.blocks with e | sc
  · rw [hb] at h; simp at h
  rw [hb] at h
  refine ⟨h1, h2, h4, sc, rfl, ?_⟩
  simp only [] at h
  by_cases h6 : sc.all (fun x => ((idSet f).find? x).isNone) = true
  swap; · simp [h6] at h
  intro x hx hxf
  have := List.all_eq_true.mp h6 x hx
  simp [idSet_find, hxf] at this

/-! ### The statements and blocks the check accepts -/

theorem bodyOk_nil {body' : List HStmt} {sc : List Nat} (h : bodyOk [] body' = .ok sc) :
    body' = [] ∧ sc = [] := by
  cases body' with
  | nil => simp [bodyOk] at h; exact ⟨rfl, h⟩
  | cons _ _ => simp [bodyOk] at h

theorem bodyOk_cons {s : HStmt} {rest body' : List HStmt} {scb : List Nat}
    (h : bodyOk (s :: rest) body' = .ok scb) :
    ∃ s' rest', body' = s' :: rest' ∧
      ((s' = s ∧ bodyOk rest rest' = .ok scb) ∨
        ∃ vD off vP rest'' scb', s = cl vD off ∧ immOk off = true ∧
          winOk off vD (s' :: rest') = some (vP, rest'') ∧ bodyOk rest rest'' = .ok scb' ∧
          scb = vP :: scb') := by
  cases body' with
  | nil => simp [bodyOk] at h
  | cons s' rest' =>
    refine ⟨s', rest', rfl, ?_⟩
    unfold bodyOk at h
    split at h
    · rename_i hs'
      exact .inl ⟨hs', h⟩
    · right
      split at h
      · rename_i vD off hd hi
        split at h
        · rename_i hio
          split at h
          · rename_i vP rest'' hw
            rcases hb : bodyOk rest rest'' with e | scb'
            · rw [hb] at h; simp [Except.map] at h
            · rw [hb] at h
              simp only [Except.map, Except.ok.injEq] at h
              refine ⟨vD, off, vP, rest'', scb', ?_, hio, hw, hb, h.symm⟩
              cases s
              simp_all [cl]
          · cases h
        · cases h
      · cases h

theorem declsWB_spec {f : HFunc} (h : declsWB f = true) :
    (∀ d ∈ f.params, tyWB d.2 = true) ∧
      ∀ b ∈ f.blocks, (∀ φ ∈ b.phis, tyWB φ.ty = true) ∧
        ∀ s ∈ b.body, ∀ d ∈ s.dsts, tyWB d.2 = true := by
  simp only [declsWB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1, fun b hb => ⟨(h.2 b hb).1, fun s hs => (h.2 b hb).2 s hs⟩⟩

/-- An aligned block: the same id, phis and terminator, statements accepted by `bodyOk` with ids
    outside `f`. -/
def BlkSpec (f : HFunc) (b' b : HBlock) : Prop :=
  b'.id = b.id ∧ b'.phis = b.phis ∧ b'.term = b.term ∧
    ∃ scb, bodyOk b.body b'.body = .ok scb ∧ ∀ x ∈ scb, x ∉ f.ids

theorem blocksOk_spec {f : HFunc} :
    ∀ {bs bs' : List HBlock} {sc : List Nat}, blocksOk bs bs' = .ok sc →
      (∀ x ∈ sc, x ∉ f.ids) → List.Forall₂ (BlkSpec f) bs' bs
  | [], [], sc, h, _ => .nil
  | [], _ :: _, sc, h, _ => by simp [blocksOk] at h
  | _ :: _, [], sc, h, _ => by simp [blocksOk] at h
  | b :: bs, b' :: bs', sc, h, hk => by
    unfold blocksOk at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        split at h
        · cases h
        · rename_i h3
          rcases hb : bodyOk b.body b'.body with e | scb
          · rw [hb] at h; simp at h
          · rw [hb] at h
            rcases hr : blocksOk bs bs' with e | scr
            · rw [hr] at h; simp at h
            · rw [hr] at h
              simp only [Except.ok.injEq] at h
              subst h
              exact .cons ⟨by simpa using h1, by simpa using h2, by simpa using h3, scb, hb,
                fun x hx => hk x (List.mem_append_left _ hx)⟩
                (blocksOk_spec hr fun x hx => hk x (List.mem_append_right _ hx))

theorem find_aligned {f : HFunc} {id : Nat} :
    ∀ {bs' bs : List HBlock}, List.Forall₂ (BlkSpec f) bs' bs → ∀ {ob : HBlock},
      bs'.find? (·.id == id) = some ob →
      ∃ bb, bs.find? (·.id == id) = some bb ∧ BlkSpec f ob bb
  | _, _, .nil, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, _, hb => by
    simp only [List.find?_cons] at hb ⊢
    rw [hr.1] at hb
    cases hid : (a.id == id) with
    | true => rw [hid] at hb; cases hb; exact ⟨a, rfl, hr⟩
    | false => rw [hid] at hb; exact find_aligned hl hb

theorem head_aligned {f : HFunc} :
    ∀ {bs' bs : List HBlock}, List.Forall₂ (BlkSpec f) bs' bs → ∀ {b' : HBlock},
      bs'.head? = some b' → ∃ b, bs.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

/-! ## The simulation -/

section sim

variable {c : H.Ctx} {I : ExecutionEnv}

/-- The statements' definitions are declared at types without integers above 256 bits. -/
def BodyWB (body : List HStmt) : Prop := ∀ s ∈ body, ∀ d ∈ s.dsts, tyWB d.2 = true

theorem mapM_pull {keys : List Nat} {e : HEnv} {as : List Operand}
    (hk : ∀ o ∈ as, ∀ x ∈ o.ids, x ∈ keys) :
    as.mapM (H.evalOp (pullEnv keys id e)) = as.mapM (H.evalOp e) := by
  have := mapM_agree (H.evalOp e) (H.evalOp (pullEnv keys id e)) (renOp id) as
    (fun o ho => (evalOp_pull (hk o ho)).symm)
  rw [renOp_id', List.map_id] at this
  exact this.symm

theorem WB.enter {structs : List (String × List Ty)} {e e₁ : HEnv} {prev : Option Nat} {b : HBlock}
    (he : WB e) (hph : ∀ φ ∈ b.phis, tyWB φ.ty = true) (h : H.enter structs e prev b = some e₁) :
    WB e₁ := by
  rw [enter_phiVals] at h
  rcases hv : phiVals e prev b.phis with _ | vs
  · rw [hv] at h; simp at h
  · rw [hv] at h
    simp only [Option.bind_some] at h
    exact he.bindVals (fun d hd => by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
      exact hph φ hφ) h

/-- A block's statements keep every integer of the environment below `2 ^ 256`. -/
theorem WB_exec {C : CallRel (HLang c I)} :
    ∀ (body : List HStmt), BodyWB body → ∀ {e : HEnv} {st : H.State} {e₂ : HEnv} {st₂ : H.State},
      WB e → ExecBodyO (HLang c I) C e body st (.cont e₂ st₂) → WB e₂
  | [], _, e, st, e₂, st₂, hw, h => by
    have := execBody_nil h
    cases this
    exact hw
  | s :: rest, hb, e, st, e₂, st₂, hw, h => by
    have hs : ∀ d ∈ s.dsts, tyWB d.2 = true := hb s (List.mem_cons_self ..)
    have hrest : BodyWB rest := fun t ht => hb t (List.mem_cons_of_mem _ ht)
    rcases execBody_full h with ⟨vs, st₁, e₁, hstep, hbind, hr⟩ | ⟨x, _, ho⟩ |
        ⟨g, as, vs, rs, st₁, e₁, _, _, _, hbind, hr⟩ | ⟨g, as, vs, x, _, _, _, ho⟩
    · exact WB_exec rest hrest (hw.bindVals hs hbind) hr
    · cases ho
    · exact WB_exec rest hrest (hw.bindVals hs hbind) hr
    · cases ho

/-- An unchanged statement: the output runs it as the input does, the environments and states stay
    related, and the rest is matched by `K`. -/
theorem unch_sim {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injSub c I) C' C) {f : HFunc}
    {s : HStmt} {rest rest' : List HStmt} {ρ : Inj} {e' e : HEnv} {st' st : H.State}
    {o' : BOut H.Val H.State H.Outcome}
    (hins : KeysOps f.ids s.inst.ops ∧ ∀ d ∈ s.dsts, d.1 ∈ f.ids)
    (hwbd : ∀ d ∈ s.dsts, tyWB d.2 = true) (hwb : WB e') (he : EnvM f.ids id ρ e' e)
    (hs : StRel ρ st' st) (h : ExecBodyO (HLang c I) C' e' (s :: rest') st' o')
    (K : ∀ (ρ' : Inj) (e₁' e₁ : HEnv) (st₁' st₁ : H.State), Inj.le ρ ρ' → WB e₁' →
      EnvM f.ids id ρ' e₁' e₁ → StRel ρ' st₁' st₁ → ExecBodyO (HLang c I) C' e₁' rest' st₁' o' →
      ∃ b, ExecBodyO (HLang c I) C e₁ rest st₁ b ∧
        (Rel.injWith c I (EnvM f.ids id)).bref ρ' o' b) :
    ∃ b, ExecBodyO (HLang c I) C e (s :: rest) st b ∧
      (Rel.injWith c I (EnvM f.ids id)).bref ρ o' b := by
  have hplain : ∀ d ∈ s.dsts, Plain f.ids id d.1 := fun d hd =>
    ⟨hins.2 d hd, rfl, fun k _ hk => hk⟩
  rcases execBody_full h with ⟨vs', st₁', e₁', hstep, hb, hr⟩ | ⟨x', hstep, rfl⟩ |
      ⟨g, as', vs', rs', st₁', e₁', hcall, ha, hc, hb, hr⟩ | ⟨g, as', vs', x', hcall, ha, hc, rfl⟩
  · have hstep' : HStep c I e' st' (s.mapOps (renOp id)) (.ok vs' st₁') := by
      rw [HStmt.mapOps_id]; exact hstep
    obtain ⟨r, hr₀, hrel⟩ := S11a.stmt_sim hs he hins.1 hstep'
    cases r with
    | halt x => exact ⟨_, .halt hr₀, .inl ⟨x, rfl, hrel⟩⟩
    | ok vs st₁ =>
      obtain ⟨ρ', hle, hvs, hst₁⟩ := hrel
      obtain ⟨e₁, he₁, hrel₁⟩ := (he.mono hle).bindVals c.structs hvs hplain hb
      obtain ⟨b, hb₀, hbr⟩ := K ρ' e₁' e₁ st₁' st₁ hle (hwb.bindVals hwbd hb) hrel₁ hst₁ hr
      exact ⟨b, .step hr₀ he₁ hb₀, Rel.bref_weaken hle hbr⟩
  · have hstep' : HStep c I e' st' (s.mapOps (renOp id)) (.halt x') := by
      rw [HStmt.mapOps_id]; exact hstep
    obtain ⟨r, hr₀, hrel⟩ := S11a.stmt_sim hs he hins.1 hstep'
    cases r with
    | ok vs st₁ => exact hrel.elim
    | halt x =>
      have hx : x' = x := hrel
      subst hx
      exact ⟨_, .halt hr₀, .inr rfl⟩
  · have hargs : as'.mapM (H.evalOp (pullEnv f.ids id e')) = some vs' := by
      rw [mapM_pull (fun o ho => hins.1 o (by simpa [hcall, HInst.ops, Inst.args] using ho))]
      exact ha
    obtain ⟨vs, hvs, hrel⟩ := mapM_evalOp_rel he.pull as' hargs
    obtain ⟨o, ho, hor⟩ := hC ρ g vs' vs st' st _ hrel hs hc
    have hcs : hSyn.call? s = some (g, as') := hSyn_call.mpr hcall
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact ⟨_, .callHalt hcs hvs ho, .inl ⟨x, rfl, hx⟩⟩
    · cases o with
      | halt x => exact hor.elim
      | ret rs st₁ =>
        obtain ⟨ρ', hle, hrs, hst₁⟩ := hor
        obtain ⟨e₁, he₁, hrel₁⟩ := (he.mono hle).bindVals c.structs hrs hplain hb
        obtain ⟨b, hb₀, hbr⟩ := K ρ' e₁' e₁ st₁' st₁ hle (hwb.bindVals hwbd hb) hrel₁ hst₁ hr
        exact ⟨b, .call hcs hvs ho he₁ hb₀, Rel.bref_weaken hle hbr⟩
  · have hargs : as'.mapM (H.evalOp (pullEnv f.ids id e')) = some vs' := by
      rw [mapM_pull (fun o ho => hins.1 o (by simpa [hcall, HInst.ops, Inst.args] using ho))]
      exact ha
    obtain ⟨vs, hvs, hrel⟩ := mapM_evalOp_rel he.pull as' hargs
    obtain ⟨o, ho, hor⟩ := hC ρ g vs' vs st' st _ hrel hs hc
    have hcs : hSyn.call? s = some (g, as') := hSyn_call.mpr hcall
    rcases hor with ⟨x, rfl, hx⟩ | hor
    · exact ⟨_, .callHalt hcs hvs ho, .inl ⟨x, rfl, hx⟩⟩
    · cases o with
      | ret rs st₁ => exact hor.elim
      | halt x =>
        have hx : x' = x := hor
        subst hx
        exact ⟨_, .callHalt hcs hvs ho, .inr rfl⟩

/-- A block's statements: from the output's run, the input's run relates to it. -/
theorem body_sim {f : HFunc} {C' C : CallRel (HLang c I)} (hC : CallLe (Rel.injSub c I) C' C) :
    ∀ (body body' : List HStmt) (scb : List Nat), bodyOk body body' = .ok scb →
      (∀ x ∈ scb, x ∉ f.ids) → BodyIn f.ids body → BodyWB body' →
      ∀ (ρ : Inj) (e' e : HEnv) (st' st : H.State) (o' : BOut H.Val H.State H.Outcome),
        WB e' → EnvM f.ids id ρ e' e → StRel ρ st' st →
        ExecBodyO (HLang c I) C' e' body' st' o' →
        ∃ b, ExecBodyO (HLang c I) C e body st b ∧
          (Rel.injWith c I (EnvM f.ids id)).bref ρ o' b := by
  intro body
  induction body with
  | nil =>
    intro body' scb hok hsc hin hwbw ρ e' e st' st o' hwb he hs h
    obtain ⟨rfl, rfl⟩ := bodyOk_nil hok
    have := execBody_nil h
    subst this
    exact ⟨_, .nil, .inr ⟨ρ, Inj.le_refl ρ, he, hs⟩⟩
  | cons s rest ih =>
    intro body' scb hok hsc hin hwbw ρ e' e st' st o' hwb he hs h
    obtain ⟨s', rest', rfl, hcase⟩ := bodyOk_cons hok
    have hins := hin s (List.mem_cons_self ..)
    have hin' : BodyIn f.ids rest := fun t ht => hin t (List.mem_cons_of_mem _ ht)
    rcases hcase with ⟨rfl, hrest⟩ | ⟨vD, off, vP, rest'', scb', rfl, hio, hw, hrest, rfl⟩
    · -- an unchanged statement
      exact unch_sim hC hins (hwbw s' (List.mem_cons_self ..)) hwb he hs h
        fun ρ' e₁' e₁ st₁' st₁ hle hwb₁ he₁ hs₁ hr =>
          ih rest' scb hrest hsc hin' (fun t ht => hwbw t (List.mem_cons_of_mem _ ht)) ρ' e₁' e₁
            st₁' st₁ o' hwb₁ he₁ hs₁ hr
    · -- an `evm_code_load` expanded to its window
      have hbody := winOk_spec hw
      rw [hbody] at h hwbw
      have hk : ∀ x ∈ off.ids, x ∈ f.ids := hins.1 off (by simp [cl, HInst.ops, Inst.args])
      obtain ⟨e₁', st₁', x, hstep, hx, he₁, hs₁, hwb₁, hrun⟩ :=
        codeLoadWin_sim hio hk (hsc vP (List.mem_cons_self ..)) hwb he hs h
      have hbind : H.bindVals c.structs e [(vD, .int 256)] [.int 256 x] =
          some (e.insert vD (.int 256 x)) :=
        bindVals_single _ _ _ _ _ (by simpa [H.Val.fits] using hx)
      obtain ⟨b, hb₀, hbr⟩ := ih rest'' scb' hrest
        (fun y hy => hsc y (List.mem_cons_of_mem _ hy)) hin'
        (fun t ht => hwbw t (List.mem_append_right _ ht)) ρ e₁' _ st₁' st o' hwb₁ he₁ hs₁ hrun
      exact ⟨b, .step hstep hbind hb₀, hbr⟩

/-! ### A function -/

/-- An accepted pair of functions is a refinement: every run of `f'`, from related arguments and
    states, is matched by a run of `f` from them, whose result relates (or which is `ub`). -/
theorem codeLoad_funcSimAt {sc : List Nat} {f f' : HFunc} (hp : f'.params = f.params)
    (hd : declsWB f' = true) (hb : blocksOk f.blocks f'.blocks = .ok sc)
    (hsc : ∀ x ∈ sc, x ∉ f.ids) (C : CallRel (HLang c I)) :
    FuncSimAt (HLang c I) (Rel.injSub c I) C f' f := by
  have hF : List.Forall₂ (BlkSpec f) f'.blocks f.blocks := blocksOk_spec hb hsc
  obtain ⟨hdp, hdb⟩ := declsWB_spec hd
  intro C' hC ρ args' args st' st o' hargs hst ⟨e₀', env', he₀', hp', hr'⟩
  let R : Rel (HLang c I) := Rel.injWith c I (EnvM f.ids id)
  let Q : (HLang c I).BState → (HLang c I).BState → Prop :=
    fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ => p' = p ∧ b' = b ∧ WB e' ∧
      ∃ ρ', Inj.le ρ ρ' ∧ EnvM f.ids id ρ' e' e ∧ StRel ρ' st' st
  have sim : Sim (HLang c I) C' C f' f Q (R.fres ρ) := by
    rintro ⟨e', p, bi, st₁'⟩ ⟨e, p₀, bi₀, st₁⟩ n' ⟨hp₀, hid, hwb, ρ₁, hle, he, hst₁⟩ h₁
    subst p₀
    subst bi₀
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, hid', hph, htm, scb, hbody, hsub⟩ := find_aligned hF hob
    have hbbmem := List.mem_of_find?_eq_some hbb
    have hobmem := List.mem_of_find?_eq_some hob
    have hkb := HFunc.blockIn hbbmem
    have he₁'' : H.enter c.structs e' p ob = some e₁' := (enter_eq c I e' p ob).trans he₁'
    obtain ⟨e₁, hen, hrel₁⟩ := S11a.enter_sim (ren := id) hkb.phiOps
      (by rw [hph, mapPhi_id_list]) (fun φ hφ => ⟨hkb.phiDst φ hφ, rfl, fun k _ hk => hk⟩) he he₁''
    have he₁ : (HLang c I).enter e p bb = some e₁ := (enter_eq c I e p bb).symm.trans hen
    have hwb₁ : WB e₁' := hwb.enter (hdb ob hobmem).1 he₁''
    have hbin : BodyIn f.ids bb.body := fun s hs => ⟨hkb.ops s hs, hkb.dsts s hs⟩
    have hbw : BodyWB ob.body := (hdb ob hobmem).2
    rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
    · obtain ⟨b, hbo, hbr⟩ := body_sim hC bb.body ob.body scb hbody hsub hbin hbw ρ₁ e₁' e₁
        st₁' st₁ (.halt x') hwb₁ hrel₁ hst₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases b with
      | cont _ _ => exact hbr.elim
      | halt x => exact .inr ⟨_, .done (.bodyHalt hbb he₁ hbo), hbr⟩
    · obtain ⟨b, hbo, hbr⟩ := body_sim hC bb.body ob.body scb hbody hsub hbin hbw ρ₁ e₁' e₁
        st₁' st₁ (.cont e₂' st₂') hwb₁ hrel₁ hst₁ hb'
      rcases hbr with ⟨x, rfl, hx⟩ | hbr
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hbo)⟩
      cases b with
      | halt x => exact hbr.elim
      | cont e₂ st₂ =>
        obtain ⟨ρ₂, hle₂, he₂, hst₂⟩ := hbr
        have hwb₂ : WB e₂' := WB_exec ob.body hbw hwb₁ hb'
        have ht'' : hTRes st₂' (H.stepTerm I e₂' st₂' (bb.term.mapOps (renOp id))) =
            some r' := by
          rw [HTerm.mapOps_id, ← htm]; exact ht'
        obtain ⟨r, hr, hrr⟩ := S11a.term_sim hst₂ he₂ hkb.term ht''
        cases r' with
        | goto d' st₃' =>
          cases r with
          | goto d st₃ =>
            obtain ⟨hdd, ρ₃, hle₃, hst₃⟩ := hrr
            subst hdd
            exact .inr ⟨(e₂, some bi, d', st₃), ⟨rfl, rfl, hwb₂, ρ₃,
              Inj.le_trans hle (Inj.le_trans hle₂ hle₃), he₂.mono hle₃, hst₃⟩,
              fun o ho => .next (.goto hbb he₁ hbo hr) ho⟩
          | ret _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | ret vs' st₃' =>
          cases r with
          | ret vs st₃ =>
            obtain ⟨ρ₃, hle₃, hvs, hst₃⟩ := hrr
            exact .inr ⟨_, .done (.ret hbb he₁ hbo hr), ρ₃,
              Inj.le_trans hle (Inj.le_trans hle₂ hle₃), hvs, hst₃⟩
          | goto _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | halt x' =>
          cases r with
          | halt x => exact .inr ⟨_, .done (.halt hbb he₁ hbo hr), hrr⟩
          | goto _ _ => exact hrr.elim
          | ret _ _ => exact hrr.elim
  -- the entry
  have hplain : ∀ d ∈ f.params, Plain f.ids id d.1 := fun d hd =>
    ⟨HFunc.param_mem hd, rfl, fun k _ hk => hk⟩
  have hp'' : H.bindVals c.structs {} f.params args' = some env' := by rw [← hp]; exact hp'
  obtain ⟨env, hpe, henv⟩ := (EnvM.empty f.ids id ρ).bindVals c.structs hargs hplain hp''
  obtain ⟨e₀, hh, hid⟩ := head_aligned hF he₀'
  have hwb₀ : WB env' := WB.empty.bindVals hdp hp'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env, none, e₀.id, st)
    ⟨rfl, hid, hwb₀, ρ, Inj.le_refl ρ, henv, hst⟩
  exact ⟨o, ⟨e₀, env, hh, hpe, ho⟩, hor⟩

/-- An accepted pair of functions is a refinement, at every call relation. -/
theorem checkFunc_sound {f f' : HFunc} (h : checkFunc f f' = true) (c : H.Ctx)
    (I : ExecutionEnv) : FuncSim (HLang c I) (Rel.injSub c I) f' f := by
  obtain ⟨-, hp, hd, sc, hb, hsc⟩ := checkFunc_spec h
  exact fun C => codeLoad_funcSimAt hp hd hb hsc C

end sim

/-! ## Sections -/

/-- Why `S'` is not `S` with some `evm_code_load`s expanded: the first function of `S'` that is
    neither the input's of its name nor accepted by `checkFunc`, and the reason. -/
def secWhy (S S' : HSection) : Option (String × String) :=
  S'.module.funcs.findSome? fun f' =>
    match S.module.funcN f'.name with
    | none => some (f'.name, "a function the input does not have")
    | some f => if decide (f' = f) then none else (whyFunc f f').map (f'.name, ·)

/-- A section whose functions each are the input's or accepted by `checkFunc` is a refinement. -/
theorem secWhy_sound {S S' : HSection} (h : secWhy S S' = none) (hent : S'.entry = S.entry)
    (hsym : S'.symbols = S.symbols) (hstr : S'.module.structs = S.module.structs)
    (hglob : S'.module.globals = S.module.globals) : H.SecRefines S S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.injSub S.ctx I) (fun _ _ => Inj.empty)
    (fun _ w => StRel.init w) (fun I _ _ hh => Rel.injSub_halt S.ctx I hh) hent hsym hstr hglob
    fun g f' hg => ?_
  have hmem := List.mem_of_find?_eq_some hg
  have hname : f'.name = g := by simpa using List.find?_some hg
  have := List.findSome?_eq_none_iff.mp h f' hmem
  simp only [HModule.funcN_eq] at this
  rcases hf : S.module.func? f'.name with _ | f
  · simp [hf] at this
  · rw [hf] at this
    refine ⟨f, hname ▸ hf, fun I => ?_⟩
    by_cases hd : f' = f
    · subst hd
      exact FuncSim.refl (fundInjSub S.ctx I) f' _
    · have hw : whyFunc f f' = none := by simpa [hd] using this
      exact checkFunc_sound (by simp [checkFunc, hw]) S.ctx I _

/-! ## Inferring the input of the check

The check's input is read off the output (not trusted: `secWhy` checks the pair): each window whose
ids the input does not name is collapsed to its `evm_code_load`.  A window the input has (`const_data`
emits the same three statements for a constant read, before this pass) names ids the input names, and
stays. -/

/-- The statements with each window of ids outside `K` collapsed to the `evm_code_load` it expands. -/
def unfoldBody (K : List Nat) : List HStmt → List HStmt
  | s₀ :: s₁ :: s₂ :: rest =>
    match s₁.inst with
    | .base (.evm .codeCopy [_, off, _]) =>
      if [s₀, s₁, s₂] = win (dstOf s₀) off (dstOf s₂) && !K.contains (dstOf s₀) &&
          !K.contains (dstOf s₂) then
        cl (dstOf s₂) off :: unfoldBody K rest
      else s₀ :: unfoldBody K (s₁ :: s₂ :: rest)
    | _ => s₀ :: unfoldBody K (s₁ :: s₂ :: rest)
  | body => body

/-- The function `f'` with the windows that are not the input `f`'s collapsed. -/
def unfoldFunc (f f' : HFunc) : HFunc :=
  { f' with blocks := f'.blocks.map fun b => { b with body := unfoldBody f.ids b.body } }

/-- The section `S'` with each function's windows that are not the input's collapsed. -/
def unfoldSec (S S' : HSection) : HSection :=
  ⟨{ S'.module with funcs := S'.module.funcs.map fun g =>
      (S.module.funcN g.name).elim g fun f => unfoldFunc f g }, S'.entry, S'.symbols⟩

end Fe.Sonatina.Stage3.Place.CodeLoad
