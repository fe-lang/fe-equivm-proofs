import Fe.Sonatina.Stage3.Steps.AliasGenV
import Fe.Sonatina.Cfg.AddFresh

/-!
# Terminators replaced by ones that go where they go (`s4/passes/DESIGN-EXT-CONTROL.md` §4.5, tip C6)

`f₂` is `f` with some terminators replaced (`Spec ok f f₂`: the same parameters, the same blocks in the same order with the same ids,
phis and statements, and each terminator of `f₂` related by `ok` to `f`'s block), and a client of `f`'s runs (an `AliasGen.ClientV` with no
aliases, at any `SimInv`) carries a fact `P` from which, at the end of a reachable block, a replaced terminator that runs runs to what
`f`'s does (`TermOk`).  Then `f₂` simulates `f` at the relation of the `SimInv` (`termSim`): the runs are the same, block by block;
the statements are `f`'s, run by `AliasGen.body_mapV` with no alias, which carries the client's fact to the end of the block, where
`TermOk` gives `f`'s terminator the result of `f₂`'s.  `branch_canonicalize` (`BrCanonX`) is the client: a `br` whose condition says the
same as the original's, its targets swapped if it says the opposite.
-/

namespace Fe.Sonatina.Stage3.Place.TermEq

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp)
open Fe.Sonatina.Stage3.Place.AliasGen

/-- Block `b'` is block `b` with its terminator replaced by one `ok` relates to the block. -/
def BlockRel (ok : HBlock → HTerm → Prop) (b' b : HBlock) : Prop :=
  b'.id = b.id ∧ b'.phis = b.phis ∧ b'.body = b.body ∧ ok b b'.term

/-- `f₂` is `f` with some terminators replaced by ones `ok` relates to them. -/
structure Spec (ok : HBlock → HTerm → Prop) (f f₂ : HFunc) : Prop where
  params : f₂.params = f.params
  blocks : List.Forall₂ (BlockRel ok) f₂.blocks f.blocks

theorem blocks_find {ok : HBlock → HTerm → Prop} :
    ∀ {l' l : List HBlock}, List.Forall₂ (BlockRel ok) l' l → ∀ {id : Nat} {b' : HBlock},
      l'.find? (hSyn.bid · == id) = some b' → ∃ b, l.find? (hSyn.bid · == id) = some b ∧ BlockRel ok b' b
  | _, _, .nil, _, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, id, b', hb => by
    simp only [List.find?_cons] at hb ⊢
    have hid : (hSyn.bid a' == id) = (hSyn.bid a == id) := by
      simp only [hSyn]; rw [hr.1]
    rw [hid] at hb
    cases hh : (hSyn.bid a == id) with
    | true => rw [hh] at hb; cases hb; exact ⟨a, rfl, hr⟩
    | false => rw [hh] at hb; exact blocks_find hl hb

theorem blocks_head {ok : HBlock → HTerm → Prop} :
    ∀ {l' l : List HBlock}, List.Forall₂ (BlockRel ok) l' l → ∀ {b' : HBlock},
      l'.head? = some b' → ∃ b, l.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

/-! ## No aliases -/

theorem aliasOp_nil (o : Operand) : aliasOp [] o = o := by cases o <;> rfl

theorem body_map_nil : ∀ l : List HStmt, l.map (HStmt.mapOps (aliasOp [])) = l
  | [] => rfl
  | s :: l => by
    have h : aliasOp [] = fun o => o := funext aliasOp_nil
    rw [List.map_cons, body_map_nil l, h, AddFresh.hstmt_mapOps_id]

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {f f₂ : HFunc}

theorem located_nil : AliasGen.Located f [] := fun _ _ hl => by simp at hl

theorem covered_nil : AliasGen.Covered f [] := fun _ _ hl => by simp at hl

theorem aliasPoint_nil {b k : Nat} {e : HEnv} : AliasGen.AliasPoint f [] b k e := fun _ _ hl => by simp at hl

theorem aliasBlk_nil {e : HEnv} {prev : Option Nat} : AliasGen.AliasBlk f [] e prev := fun _ _ _ _ => aliasPoint_nil

/-- What the client guarantees of the replaced terminators: at the end of a reachable block of `f`, where the invariant and the
    client's fact hold, a terminator `ok` relates to `f`'s that runs to `r` (not stuck) is one `f`'s runs to `r` too. -/
def TermOk {S : AliasGen.SimInv c I} (K : ClientV f [] c I S) (ok : HBlock → HTerm → Prop) : Prop :=
  ∀ {b : Nat} {blk : HBlock} {e : HEnv} {st : H.State} {t' : HTerm} {r : TRes H.Val H.State H.Outcome},
    f.block? b = some blk → (f.dom.reach.find? b).isSome = true → S.V e st → K.P b blk.body.length e st →
    ok blk t' → hTRes st (H.stepTerm I e st t') = some r → hTRes st (H.stepTerm I e st blk.term) = some r

/-- What a block state of a run of `f` has: the definedness, the invariant and the client's entry fact. -/
def TInv {S : AliasGen.SimInv c I} (K : ClientV f [] c I S) (s : (HLang c I).BState) : Prop :=
  BlockInv f c.structs s.1 s.2.1 s.2.2.1 ∧ S.V s.1 s.2.2.2 ∧ K.Pb s.1 s.2.2.2 s.2.1 s.2.2.1

/-- One block of `f₂` is one of `f`, from the same state, and the next state has the invariant. -/
theorem oneBlock_term {S : AliasGen.SimInv c I} {C : CallRel (HLang c I)} (hP : hPre f = true) (K : ClientV f [] c I S)
    (hCk : S.CallOk C) {ok : HBlock → HTerm → Prop} (hS : Spec ok f f₂) (hT : TermOk K ok)
    {s : (HLang c I).BState} {n : Next (HLang c I)} (hinv : TInv K s) (h : OneBlock (HLang c I) C f₂ s n) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → TInv K t := by
  obtain ⟨env, prev, id, st⟩ := s
  obtain ⟨hbi, hV, hpb⟩ := hinv
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? f₂ id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, f.block? id = some b ∧ ok b b'.term ∧ (HLang c I).enter env prev b = some env₁ ∧
        ExecBodyO (HLang c I) C env₁ b.body st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ →
          S.V e₂ st₂ ∧ K.P id b.body.length e₂ st₂ := by
    intro b' env₁ o hb he hbody
    obtain ⟨b, hb₀, hid, hph, hbd, hok⟩ := blocks_find hS.blocks hb
    have hb₀' : f.block? id = some b := hb₀
    have he' : (HLang c I).enter env prev b = some env₁ := by
      have h₁ : hSyn.phis b' = hSyn.phis b := hph
      unfold Lang.enter at he ⊢
      rw [h₁] at he
      exact he
    have he₀ : H.enter c.structs env prev b = some env₁ := by rw [enter_eq c I]; exact he'
    rw [hbd] at hbody
    rw [← body_map_nil b.body] at hbody
    obtain ⟨hbody', hend⟩ := body_mapV hP covered_nil K.toBodyClientV hCk hb₀' hbi.reach b.body (k := 0) (post := [])
      (by simp) aliasPoint_nil (S.enter hV he₀) (K.zero hb₀' hbi aliasBlk_nil hV hpb he₀) hbody
    exact ⟨b, hb₀', hok, he', hbody', fun e₂ st₂ h => by
      obtain ⟨-, hV₂, hK⟩ := hend e₂ st₂ h
      simpa using And.intro hV₂ hK⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, hok, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hV₂, hK⟩ := hend _ _ rfl
    have ht' := hT hb₀ hbi.reach hV₂ hK hok ht
    have hone : OneBlock (HLang c I) C f (env, prev, id, st) (.next (_, some id, _, _)) := .goto hb₀ he₀ hbody₀ ht'
    obtain ⟨hgo, rfl⟩ := hTRes_goto ht'
    exact ⟨hone, fun t ht => by
      cases ht
      exact ⟨oneBlock_inv hP hbi hone, hV₂, K.edge hb₀ hbi.reach aliasPoint_nil hV₂ hK hgo⟩⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, hok, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hV₂, hK⟩ := hend _ _ rfl
    exact ⟨.ret hb₀ he₀ hbody₀ (hT hb₀ hbi.reach hV₂ hK hok ht), fun t ht => by cases ht⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, hok, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hV₂, hK⟩ := hend _ _ rfl
    exact ⟨.halt hb₀ he₀ hbody₀ (hT hb₀ hbi.reach hV₂ hK hok ht), fun t ht => by cases ht⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, -, he₀, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he₀ hbody₀, fun t ht => by cases ht⟩

theorem execBlocks_term {S : AliasGen.SimInv c I} {C : CallRel (HLang c I)} (hP : hPre f = true) (K : ClientV f [] c I S)
    (hCk : S.CallOk C) {ok : HBlock → HTerm → Prop} (hS : Spec ok f f₂) (hT : TermOk K ok)
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f₂ s o) :
    TInv K s → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hinv
    obtain ⟨h₁', hnext⟩ := oneBlock_term hP K hCk hS hT hinv h₁
    exact .next h₁' (ih (hnext _ rfl))
  | done h₁ =>
    intro hinv
    exact .done (oneBlock_term hP K hCk hS hT hinv h₁).1

/-- The terminators replaced: the same behaviour, for the calls `S` is stated for, given a client whose fact justifies them. -/
theorem termSim (S : AliasGen.SimInv c I) (hP : hPre f = true) (K : ClientV f [] c I S) {ok : HBlock → HTerm → Prop}
    (hS : Spec ok f f₂) (hT : TermOk K ok) : ∀ C, S.CallOk C → FuncSimAt (HLang c I) S.R C f₂ f := by
  intro C hCk C' hCC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl S.fund f₂ C C' hCC ρ args' args st' st o' ha hs h
  obtain ⟨b, hb, hid⟩ := blocks_head hS.blocks he
  have hp' : H.bindVals c.structs {} f.params args = some env := by
    have : H.bindVals c.structs {} f₂.params args = some env := hp
    rwa [hS.params] at this
  have hV := S.init hs ha hp'
  refine ⟨og, ⟨b, env, hb, hp', ?_⟩, hog⟩
  have hr' : ExecBlocksO (HLang c I) C f₂ (env, none, b.id, st) og := by
    have : hSyn.bid e = b.id := hid
    rw [← this]; exact hr
  exact execBlocks_term hP K hCk hS hT hr' ⟨entry_inv hP hb hp', hV, K.init hb hp' hV⟩

/-- At `Rel.eqSubV` (`SimInv.eqSubV`). -/
theorem termSimV (hP : hPre f = true) (K : ClientV f [] c I (AliasGen.SimInv.eqSubV c I)) {ok : HBlock → HTerm → Prop}
    (hS : Spec ok f f₂) (hT : TermOk K ok) : FuncSimV c I f₂ f :=
  fun C hCk => termSim (AliasGen.SimInv.eqSubV c I) hP K hS hT C hCk

/-- Witness-parameterized `covered_nil`. -/
theorem coveredW_nil {T : Steps.DomTree} : AliasGen.CoveredW f T [] := fun _ _ hl => by simp at hl

/-- Witness-parameterized `aliasPoint_nil`. -/
theorem aliasPointW_nil {T : Steps.DomTree} {b k : Nat} {e : HEnv} : AliasGen.AliasPointW f T [] b k e :=
  fun _ _ hl => by simp at hl

/-- Witness-parameterized `aliasBlk_nil`. -/
theorem aliasBlkW_nil {T : Steps.DomTree} {e : HEnv} {prev : Option Nat} : AliasGen.AliasBlkW f T [] e prev :=
  fun _ _ _ _ => aliasPointW_nil

/-- Witness-parameterized `TermOk` using an explicit validated dominator tree `T`. -/
def TermOkW {T : Steps.DomTree} {S : AliasGen.SimInv c I} (K : ClientVW f T [] c I S) (ok : HBlock → HTerm → Prop) : Prop :=
  ∀ {b : Nat} {blk : HBlock} {e : HEnv} {st : H.State} {t' : HTerm} {r : TRes H.Val H.State H.Outcome},
    f.block? b = some blk → (T.reach.find? b).isSome = true → S.V e st → K.P b blk.body.length e st →
    ok blk t' → hTRes st (H.stepTerm I e st t') = some r → hTRes st (H.stepTerm I e st blk.term) = some r

/-- Witness-parameterized `TInv` using an explicit validated dominator tree `T`. -/
def TInvW {T : Steps.DomTree} {S : AliasGen.SimInv c I} (K : ClientVW f T [] c I S) (s : (HLang c I).BState) : Prop :=
  BlockInvW f T c.structs s.1 s.2.1 s.2.2.1 ∧ S.V s.1 s.2.2.2 ∧ K.Pb s.1 s.2.2.2 s.2.1 s.2.2.1

/-- Witness-parameterized `oneBlock_term`. -/
theorem oneBlock_termW {T : Steps.DomTree} {S : AliasGen.SimInv c I} {C : CallRel (HLang c I)}
    (hP : hPreWith f.skel T = true) (K : ClientVW f T [] c I S)
    (hCk : S.CallOk C) {ok : HBlock → HTerm → Prop} (hS : Spec ok f f₂) (hT : TermOkW K ok)
    {s : (HLang c I).BState} {n : Next (HLang c I)} (hinv : TInvW K s) (h : OneBlock (HLang c I) C f₂ s n) :
    OneBlock (HLang c I) C f s n ∧ ∀ t, n = .next t → TInvW K t := by
  obtain ⟨env, prev, id, st⟩ := s
  obtain ⟨hbi, hV, hpb⟩ := hinv
  have core : ∀ {b' : HBlock} {env₁ : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? f₂ id = some b' → (HLang c I).enter env prev b' = some env₁ →
      ExecBodyO (HLang c I) C env₁ b'.body st o →
      ∃ b, f.block? id = some b ∧ ok b b'.term ∧ (HLang c I).enter env prev b = some env₁ ∧
        ExecBodyO (HLang c I) C env₁ b.body st o ∧ ∀ e₂ st₂, o = .cont e₂ st₂ →
          S.V e₂ st₂ ∧ K.P id b.body.length e₂ st₂ := by
    intro b' env₁ o hb he hbody
    obtain ⟨b, hb₀, hid, hph, hbd, hok⟩ := blocks_find hS.blocks hb
    have hb₀' : f.block? id = some b := hb₀
    have he' : (HLang c I).enter env prev b = some env₁ := by
      have h₁ : hSyn.phis b' = hSyn.phis b := hph
      unfold Lang.enter at he ⊢
      rw [h₁] at he
      exact he
    have he₀ : H.enter c.structs env prev b = some env₁ := by rw [enter_eq c I]; exact he'
    rw [hbd] at hbody
    rw [← body_map_nil b.body] at hbody
    obtain ⟨hbody', hend⟩ := body_mapVW hP coveredW_nil K.toBodyClientVW hCk hb₀' hbi.reach b.body (k := 0) (post := [])
      (by simp) aliasPointW_nil (S.enter hV he₀) (K.zero hb₀' hbi aliasBlkW_nil hV hpb he₀) hbody
    exact ⟨b, hb₀', hok, he', hbody', fun e₂ st₂ h => by
      obtain ⟨-, hV₂, hK⟩ := hend e₂ st₂ h
      simpa using And.intro hV₂ hK⟩
  cases h with
  | goto hb he hbody ht =>
    obtain ⟨b, hb₀, hok, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hV₂, hK⟩ := hend _ _ rfl
    have ht' := hT hb₀ hbi.reach hV₂ hK hok ht
    have hone : OneBlock (HLang c I) C f (env, prev, id, st) (.next (_, some id, _, _)) := .goto hb₀ he₀ hbody₀ ht'
    obtain ⟨hgo, rfl⟩ := hTRes_goto ht'
    exact ⟨hone, fun t ht => by
      cases ht
      exact ⟨oneBlock_invW hP hbi hone, hV₂, K.edge hb₀ hbi.reach aliasPointW_nil hV₂ hK hgo⟩⟩
  | ret hb he hbody ht =>
    obtain ⟨b, hb₀, hok, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hV₂, hK⟩ := hend _ _ rfl
    exact ⟨.ret hb₀ he₀ hbody₀ (hT hb₀ hbi.reach hV₂ hK hok ht), fun t ht => by cases ht⟩
  | halt hb he hbody ht =>
    obtain ⟨b, hb₀, hok, he₀, hbody₀, hend⟩ := core hb he hbody
    obtain ⟨hV₂, hK⟩ := hend _ _ rfl
    exact ⟨.halt hb₀ he₀ hbody₀ (hT hb₀ hbi.reach hV₂ hK hok ht), fun t ht => by cases ht⟩
  | bodyHalt hb he hbody =>
    obtain ⟨b, hb₀, -, he₀, hbody₀, -⟩ := core hb he hbody
    exact ⟨.bodyHalt hb₀ he₀ hbody₀, fun t ht => by cases ht⟩

/-- Witness-parameterized `execBlocks_term`. -/
theorem execBlocks_termW {T : Steps.DomTree} {S : AliasGen.SimInv c I} {C : CallRel (HLang c I)}
    (hP : hPreWith f.skel T = true) (K : ClientVW f T [] c I S)
    (hCk : S.CallOk C) {ok : HBlock → HTerm → Prop} (hS : Spec ok f f₂) (hT : TermOkW K ok)
    {s : (HLang c I).BState} {o : (HLang c I).FO} (h : ExecBlocksO (HLang c I) C f₂ s o) :
    TInvW K s → ExecBlocksO (HLang c I) C f s o := by
  induction h with
  | next h₁ _ ih =>
    intro hinv
    obtain ⟨h₁', hnext⟩ := oneBlock_termW hP K hCk hS hT hinv h₁
    exact .next h₁' (ih (hnext _ rfl))
  | done h₁ =>
    intro hinv
    exact .done (oneBlock_termW hP K hCk hS hT hinv h₁).1

/-- Witness-parameterized `termSim`. -/
theorem termSimW {T : Steps.DomTree} (S : AliasGen.SimInv c I) (hP : hPreWith f.skel T = true)
    (K : ClientVW f T [] c I S) {ok : HBlock → HTerm → Prop}
    (hS : Spec ok f f₂) (hT : TermOkW K ok) : ∀ C, S.CallOk C → FuncSimAt (HLang c I) S.R C f₂ f := by
  intro C hCk C' hCC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl S.fund f₂ C C' hCC ρ args' args st' st o' ha hs h
  obtain ⟨b, hb, hid⟩ := blocks_head hS.blocks he
  have hp' : H.bindVals c.structs {} f.params args = some env := by
    have : H.bindVals c.structs {} f₂.params args = some env := hp
    rwa [hS.params] at this
  have hV := S.init hs ha hp'
  refine ⟨og, ⟨b, env, hb, hp', ?_⟩, hog⟩
  have hr' : ExecBlocksO (HLang c I) C f₂ (env, none, b.id, st) og := by
    have : hSyn.bid e = b.id := hid
    rw [← this]; exact hr
  exact execBlocks_termW hP K hCk hS hT hr' ⟨entry_invW hP hb hp', hV, K.init hb hp' hV⟩

/-- Witness-parameterized `termSimV` at `Rel.eqSubV`. -/
theorem termSimVW {T : Steps.DomTree} (hP : hPreWith f.skel T = true)
    (K : ClientVW f T [] c I (AliasGen.SimInv.eqSubV c I)) {ok : HBlock → HTerm → Prop}
    (hS : Spec ok f f₂) (hT : TermOkW K ok) : FuncSimV c I f₂ f :=
  fun C hCk => termSimW (AliasGen.SimInv.eqSubV c I) hP K hS hT C hCk

end sim

end Fe.Sonatina.Stage3.Place.TermEq
