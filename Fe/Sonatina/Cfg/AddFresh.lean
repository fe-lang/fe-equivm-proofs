import Fe.Sonatina.Cfg.Compose
import Fe.Sonatina.Cfg.InjWFrame2
import Fe.Sonatina.Cfg.AdceH
import Fe.Sonatina.Stage3.Steps.S11a

/-!
# Adding fresh definitions is a refinement (`s3/aggcomb`, class B hop 1)

`g` is `f` with some phis and some statements added to its blocks, anywhere in the lists, whose values
nothing of `f` reads.  Then `g` refines `f` (`addFresh_sim : FuncSim … g f`, the output first): the added
definitions bind names `f` never mentions (`FreshPhi`, `FreshStmt`), so on the names of `f` the two runs
have the same environment (`Ext`); and an added statement is `Pure`, so it does not change the run.

**The direction.**  `g` is the OUTPUT, `f` the INPUT of the hop: every behaviour of `g` is a behaviour of `f`.
That is the direction of the refinement a pass has to prove (the output refines the input), and it is the
reverse of `AdceH`'s construction: dead code elimination removes statements from the input, the input's own
halts excuse whatever the output does (`ub`, `exhausted`), and the removed statements have to be run by the
input.  Adding is the opposite: a statement that `g` has and `f` does not is run by `g` alone, and an
excuse of `f` does not help.

**What an added statement must be (`Pure`).**
* it is no call (a call is answered by the call relation, which `f` does not ask);
* every step of it, from any environment and state, gives values and keeps the state: it is never `ub`, an
  `exit`, an `alloca`/`obj.alloc`/`evm_malloc` (they change the state, so every later pointer of `g` would
  differ from `f`'s), `exhausted`.  It MAY be stuck: a stuck statement has no step, so `g` has no run from there
  and nothing needs matching.  `trunc_nuw` (`ub` when a dropped bit is set) is not `Pure`: `g` would halt
  `ub` where `f` goes on, and `ub` of the output is not excused (`Rel.sres`: only the input's is).
`freshInst` is the syntactic class of instructions the checker accepts (`agg.make`, `extract_value`);
`pure_of_freshInst` proves it `Pure`.  Any other instruction that is `Pure` can be added by proving it.

**What it does not need.**  No dominance, no definedness (`hPre`), no types: a new phi whose operand does not
evaluate, or whose value does not fit its type, makes `enter` of `g` fail, so `g` has no run there.

`addOkB f g` is the decidable check (blockwise `AdceH.mergeOk` with the freshness as the removable test);
`addOkB_sound` says it gives `AddOk`.
-/

namespace Fe.Sonatina.Cfg.AddFresh

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place

/-! ## Definitions -/

/-- `small` is `big` with elements that satisfy `P` put in anywhere. -/
inductive Added {α : Type} (P : α → Prop) : List α → List α → Prop
  | nil : Added P [] []
  | keep {a : α} {s b : List α} : Added P s b → Added P (a :: s) (a :: b)
  | add {a : α} {s b : List α} : P a → Added P s b → Added P s (a :: b)

theorem Added.mono {α : Type} {P Q : α → Prop} (hPQ : ∀ a, P a → Q a) :
    ∀ {s b : List α}, Added P s b → Added Q s b
  | _, _, .nil => .nil
  | _, _, .keep h => .keep (Added.mono hPQ h)
  | _, _, .add hp h => .add (hPQ _ hp) (Added.mono hPQ h)

theorem Added.of_merge {α : Type} {P : α → Prop} :
    ∀ {out inp : List α}, AdceH.Merge P out inp → Added P out inp
  | _, _, .last (ds := ds) h => by
    induction ds with
    | nil => exact .nil
    | cons d ds ih => exact .add (h d (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  | _, _, .cons (ds := ds) (a := a) h hm => by
    have hr := Added.of_merge hm
    induction ds with
    | nil => exact .keep hr
    | cons d ds ih => exact .add (h d (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem Added.all {α : Type} {P : α → Prop} {b : α → Bool} :
    ∀ {s l : List α}, Added P s l → l.all b = true → s.all b = true
  | _, _, .nil, h => h
  | _, _, .keep hA, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, Added.all hA h.2⟩
  | _, _, .add _ hA, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact Added.all hA h.2

/-- The environments agree on the names of `f`. -/
def Ext (f : HFunc) (e' e : HEnv) : Prop := ∀ k ∈ f.ids, e'[k]? = e[k]?

/-- A statement that can be added: its instruction is no call, and every step of it from any environment
    and state gives values and keeps the state. -/
def Pure (c : H.Ctx) (I : ExecutionEnv) (s : HStmt) : Prop :=
  (∀ g as, s.inst ≠ .base (.call g as)) ∧
    ∀ {e : HEnv} {st : H.State} {r : SRes H.Val H.State H.Outcome}, HStep c I e st s r → ∃ vs, r = .ok vs st

/-- A phi that can be added to a block of `f`: it binds a name `f` does not mention. -/
def FreshPhi (f : HFunc) (φ : Phi) : Prop := φ.dst ∉ f.ids

/-- A statement that can be added to a block of `f`: it binds names `f` does not mention and is `Pure`. -/
def FreshStmt (c : H.Ctx) (I : ExecutionEnv) (f : HFunc) (s : HStmt) : Prop :=
  (∀ d ∈ s.dsts, d.1 ∉ f.ids) ∧ Pure c I s

/-- A block `bg` of `g` is the block `bf` of `f` with fresh phis and statements added. -/
structure BlockAdd (c : H.Ctx) (I : ExecutionEnv) (f : HFunc) (bf bg : HBlock) : Prop where
  id : bg.id = bf.id
  term : bg.term = bf.term
  phis : Added (FreshPhi f) bf.phis bg.phis
  body : Added (FreshStmt c I f) bf.body bg.body

/-- `g` is `f` with fresh phis and statements added to its blocks (the same parameters, the same blocks in the same
    order). -/
structure AddOk (c : H.Ctx) (I : ExecutionEnv) (f g : HFunc) : Prop where
  params : g.params = f.params
  blocks : List.Forall₂ (BlockAdd c I f) f.blocks g.blocks

/-! ## Environments -/

theorem evalOp_ext {f : HFunc} {e' e : HEnv} (h : Ext f e' e) {o : Operand}
    (ho : ∀ x ∈ o.ids, x ∈ f.ids) : H.evalOp e' o = H.evalOp e o := by
  cases o with
  | imm n m => rfl
  | var x => exact h x (ho x (by simp [Operand.ids]))

theorem mapM_evalOp_ext {f : HFunc} {e' e : HEnv} (h : Ext f e' e) :
    ∀ {os : List Operand}, (∀ o ∈ os, ∀ x ∈ o.ids, x ∈ f.ids) → os.mapM (H.evalOp e') = os.mapM (H.evalOp e)
  | [], _ => rfl
  | o :: os, ho => by
    rw [List.mapM_cons, List.mapM_cons, evalOp_ext h (ho o (List.mem_cons_self ..)),
      mapM_evalOp_ext h fun o' ho' => ho o' (List.mem_cons_of_mem _ ho')]

theorem ext_insert {f : HFunc} {e' e : HEnv} (h : Ext f e' e) (k : Nat) (v : H.Val) :
    Ext f (e'.insert k v) (e.insert k v) := by
  intro x hx
  rw [insert_get, insert_get, h x hx]

theorem ext_insert_fresh {f : HFunc} {e' e : HEnv} (h : Ext f e' e) {k : Nat} (hk : k ∉ f.ids) (v : H.Val) :
    Ext f (e'.insert k v) e := by
  intro x hx
  have hne : k ≠ x := fun hkx => hk (by subst hkx; exact hx)
  rw [insert_get, if_neg hne, h x hx]

theorem ext_foldl {f : HFunc} :
    ∀ (l : List ((Nat × Ty) × H.Val)) {e' e : HEnv}, Ext f e' e →
      Ext f (l.foldl (fun env (p : (Nat × Ty) × H.Val) => match p with | (d, v) => env.insert d.1 v) e')
        (l.foldl (fun env (p : (Nat × Ty) × H.Val) => match p with | (d, v) => env.insert d.1 v) e)
  | [], _, _, h => h
  | (d, v) :: l, _, _, h => ext_foldl l (ext_insert h d.1 v)

theorem ext_foldl_fresh {f : HFunc} :
    ∀ (l : List ((Nat × Ty) × H.Val)), (∀ p ∈ l, p.1.1 ∉ f.ids) → ∀ {e' e : HEnv}, Ext f e' e →
      Ext f (l.foldl (fun env (p : (Nat × Ty) × H.Val) => match p with | (d, v) => env.insert d.1 v) e') e
  | [], _, _, _, h => h
  | (d, v) :: l, hl, _, _, h =>
    ext_foldl_fresh l (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (ext_insert_fresh h (hl (d, v) (List.mem_cons_self ..)) v)

/-- Binding the same values to the same names keeps the environments agreeing. -/
theorem bindVals_ext {f : HFunc} {structs : List (String × List Ty)} {e' e : HEnv} (h : Ext f e' e)
    {ds : List (Nat × Ty)} {vs : List H.Val} {e₁' : HEnv} (hb : H.bindVals structs e' ds vs = some e₁') :
    ∃ e₁, H.bindVals structs e ds vs = some e₁ ∧ Ext f e₁' e₁ := by
  unfold H.bindVals at hb ⊢
  split at hb
  · next hc =>
    rw [if_pos hc]
    cases hb
    exact ⟨_, rfl, ext_foldl _ h⟩
  · cases hb

/-- Binding values to names `f` does not mention keeps the environment's agreement with `f`'s. -/
theorem bindVals_fresh {f : HFunc} {structs : List (String × List Ty)} {e' e : HEnv} (h : Ext f e' e)
    {ds : List (Nat × Ty)} (hd : ∀ d ∈ ds, d.1 ∉ f.ids) {vs : List H.Val} {e₁' : HEnv}
    (hb : H.bindVals structs e' ds vs = some e₁') : Ext f e₁' e := by
  unfold H.bindVals at hb
  split at hb
  · cases hb
    exact ext_foldl_fresh _ (fun p hp => hd p.1 (List.of_mem_zip (a := p.1) (b := p.2) hp).1) h
  · cases hb

/-! ## Statements and terminators -/

theorem hstmt_mapOps_id (s : HStmt) : s.mapOps (fun o => o) = s := by
  cases s with
  | mk ds i => simp [HStmt.mapOps, hinst_mapOps_id]

theorem hterm_mapOps_id (t : HTerm) : t.mapOps (fun o => o) = t := by
  cases t with
  | base t => cases t <;> simp [HTerm.mapOps, Term.mapOps]
  | _ => simp [HTerm.mapOps]

/-- A statement steps the same in environments that agree on its operands. -/
theorem hstep_ext {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {e' e : HEnv} (h : Ext f e' e) {st : H.State}
    {s : HStmt} (hs : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∈ f.ids) {r : SRes H.Val H.State H.Outcome}
    (hst : HStep c I e' st s r) : HStep c I e st s r := by
  refine hstep_mapOps (g := fun o => o) (e₁ := e') (e₂ := e) (fun o ho => evalOp_ext h (hs o ho)) ?_
  rw [hstmt_mapOps_id]
  exact hst

theorem stepTerm_ext {I : ExecutionEnv} {f : HFunc} {e' e : HEnv} (h : Ext f e' e) {st : H.State} {t : HTerm}
    (ht : ∀ o ∈ t.ops, ∀ x ∈ o.ids, x ∈ f.ids) : H.stepTerm I e' st t = H.stepTerm I e st t := by
  have := stepTerm_mapOps I st (fun o => o) (e₁ := e') (e₂ := e) t fun o ho => evalOp_ext h (ht o ho)
  rwa [hterm_mapOps_id] at this

/-! ## Entering a block -/

theorem mapM_cons_eq_some {α β : Type} {F : α → Option β} {a : α} {l : List α} {vs : List β}
    (h : (a :: l).mapM F = some vs) : ∃ v vs', F a = some v ∧ l.mapM F = some vs' ∧ vs = v :: vs' := by
  rw [List.mapM_cons] at h
  cases hv : F a with
  | none => rw [hv] at h; simp at h
  | some v =>
    cases hl : l.mapM F with
    | none => rw [hv, hl] at h; simp at h
    | some vs' =>
      rw [hv, hl] at h
      simp at h
      exact ⟨v, vs', rfl, rfl, h.symm⟩

theorem phiVal_ext {f : HFunc} {prev : Option Nat} {e' e : HEnv} (he : Ext f e' e) {φ : Phi}
    (h : ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∈ f.ids) : phiVal e' prev φ = phiVal e prev φ := by
  cases prev with
  | none => rfl
  | some p =>
    simp only [phiVal]
    cases hq : φ.incoming.find? (·.2 == p) with
    | none => simp [hq]
    | some q =>
      obtain ⟨o, b⟩ := q
      simp [hq]
      exact evalOp_ext he (h (o, b) (List.mem_of_find?_eq_some hq))

/-- The phis of `f`, with fresh ones added, take on entry the values of `f`'s, and the added bind fresh names. -/
theorem phiVals_added {f : HFunc} {prev : Option Nat} {e' e : HEnv} (he : Ext f e' e) :
    ∀ {pf pg : List Phi}, Added (FreshPhi f) pf pg → (∀ φ ∈ pf, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∈ f.ids) →
      ∀ {vg : List H.Val}, phiVals e' prev pg = some vg →
        ∃ vf, phiVals e prev pf = some vf ∧ vf.length = pf.length ∧
          Added (fun p : (Nat × Ty) × H.Val => p.1.1 ∉ f.ids)
            ((pf.map fun φ => (φ.dst, φ.ty)).zip vf) ((pg.map fun φ => (φ.dst, φ.ty)).zip vg)
  | _, _, .nil, _, vg, h => by
    simp only [phiVals, List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl, .nil⟩
  | _, _, .keep (a := φ) (s := pf') (b := pg') hA, hops, vg, h => by
    obtain ⟨v, vs, hv, hr, rfl⟩ := mapM_cons_eq_some h
    obtain ⟨vf, hvf, hlen, hadd⟩ := phiVals_added he hA (fun ψ hψ => hops ψ (List.mem_cons_of_mem _ hψ)) hr
    have hφ : phiVal e prev φ = some v := by
      rw [← phiVal_ext he (hops φ (List.mem_cons_self ..))]
      exact hv
    refine ⟨v :: vf, ?_, by simp [hlen], ?_⟩
    · simp only [phiVals, List.mapM_cons, hφ] at hvf ⊢
      simp [hvf]
    · simpa using Added.keep (a := ((φ.dst, φ.ty), v)) hadd
  | _, _, .add (a := φ) (s := pf') (b := pg') hfr hA, hops, vg, h => by
    obtain ⟨v, vs, hv, hr, rfl⟩ := mapM_cons_eq_some h
    obtain ⟨vf, hvf, hlen, hadd⟩ := phiVals_added he hA hops hr
    exact ⟨vf, hvf, hlen, by simpa using Added.add (a := ((φ.dst, φ.ty), v)) hfr hadd⟩

theorem Added.foldl {f : HFunc} :
    ∀ {s l : List ((Nat × Ty) × H.Val)}, Added (fun p : (Nat × Ty) × H.Val => p.1.1 ∉ f.ids) s l →
      ∀ {e' e : HEnv}, Ext f e' e →
        Ext f (l.foldl (fun env (p : (Nat × Ty) × H.Val) => match p with | (d, v) => env.insert d.1 v) e')
          (s.foldl (fun env (p : (Nat × Ty) × H.Val) => match p with | (d, v) => env.insert d.1 v) e)
  | _, _, .nil, _, _, h => h
  | _, _, .keep (a := (d, v)) hA, _, _, h => Added.foldl hA (ext_insert h d.1 v)
  | _, _, .add (a := (d, v)) hp hA, _, _, h => Added.foldl hA (ext_insert_fresh h hp v)

/-- Entering a block of `g` from `prev` gives the environment of entering the block of `f`, on `f`'s names. -/
theorem enter_added {f : HFunc} {structs : List (String × List Ty)} {bf bg : HBlock}
    (hA : Added (FreshPhi f) bf.phis bg.phis) (hops : ∀ φ ∈ bf.phis, ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∈ f.ids)
    {e' e : HEnv} (he : Ext f e' e) {prev : Option Nat} {e₁' : HEnv}
    (h : H.enter structs e' prev bg = some e₁') :
    ∃ e₁, H.enter structs e prev bf = some e₁ ∧ Ext f e₁' e₁ := by
  rw [enter_phiVals] at h ⊢
  cases hv : phiVals e' prev bg.phis with
  | none => rw [hv] at h; simp at h
  | some vg =>
    rw [hv] at h
    simp only [Option.bind_some] at h
    obtain ⟨vf, hvf, hlen, hadd⟩ := phiVals_added he hA hops hv
    rw [hvf]
    simp only [Option.bind_some]
    unfold H.bindVals at h ⊢
    split at h
    · next hc =>
      obtain ⟨hl, hall⟩ := Bool.and_eq_true_iff.mp hc
      cases h
      have hcf : ((bf.phis.map fun φ => (φ.dst, φ.ty)).length == vf.length &&
          ((bf.phis.map fun φ => (φ.dst, φ.ty)).zip vf).all fun (d, v) => v.fitsIn structs d.2) = true :=
        Bool.and_eq_true_iff.mpr ⟨by simp [hlen], hadd.all hall⟩
      rw [if_pos hcf]
      exact ⟨_, rfl, Added.foldl hadd he⟩
    · cases h

/-! ## Running the statements -/

/-- How runs of statements relate: the same state, agreeing environments, the same halt. -/
def BoRel (f : HFunc) : BOut H.Val H.State H.Outcome → BOut H.Val H.State H.Outcome → Prop
  | .cont e' st', .cont e st => Ext f e' e ∧ st' = st
  | .halt x', .halt x => x' = x
  | _, _ => False

/-- The statements of `f` read only names of `f`. -/
def StmtsIn (f : HFunc) (l : List HStmt) : Prop := ∀ s ∈ l, ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∈ f.ids

theorem body_added {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f : HFunc} :
    ∀ {sf sg : List HStmt}, Added (FreshStmt c I f) sf sg → StmtsIn f sf → ∀ {e' e : HEnv} {st : H.State}
      {o : BOut H.Val H.State H.Outcome}, Ext f e' e → ExecBodyO (HLang c I) C e' sg st o →
        ∃ o', ExecBodyO (HLang c I) C e sf st o' ∧ BoRel f o o'
  | _, _, .nil, _, e', e, st, o, he, h => by
    obtain rfl := S11a.execBody_nil h
    exact ⟨_, .nil, he, rfl⟩
  | _, _, .keep (a := s) hA, hin, e', e, st, o, he, h => by
    have hs : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, x ∈ f.ids := hin s (List.mem_cons_self ..)
    have hrest : StmtsIn f _ := fun s' hs' => hin s' (List.mem_cons_of_mem _ hs')
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hst, hb, hr⟩ | ⟨x, hst, rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁, hsi, ha, hc, hb, hr⟩ | ⟨g, as, vs, x, hsi, ha, hc, rfl⟩
    · obtain ⟨e₁', hb', he₁⟩ := bindVals_ext he hb
      obtain ⟨o', hr', hrel⟩ := body_added hA hrest he₁ hr
      exact ⟨o', .step (hstep_ext he hs hst) hb' hr', hrel⟩
    · exact ⟨_, .halt (hstep_ext he hs hst), rfl⟩
    · have hag : ∀ o ∈ as, ∀ x ∈ o.ids, x ∈ f.ids := fun o ho => hs o (by simp [hsi, HInst.ops, Inst.args, ho])
      obtain ⟨e₁', hb', he₁⟩ := bindVals_ext he hb
      obtain ⟨o', hr', hrel⟩ := body_added hA hrest he₁ hr
      exact ⟨o', .call (hSyn_call.mpr hsi) (by rw [← mapM_evalOp_ext he hag]; exact ha) hc hb' hr', hrel⟩
    · have hag : ∀ o ∈ as, ∀ x ∈ o.ids, x ∈ f.ids := fun o ho => hs o (by simp [hsi, HInst.ops, Inst.args, ho])
      exact ⟨_, .callHalt (hSyn_call.mpr hsi) (by rw [← mapM_evalOp_ext he hag]; exact ha) hc, rfl⟩
  | _, _, .add (a := s) hfr hA, hin, e', e, st, o, he, h => by
    obtain ⟨hdf, hnc, hpure⟩ := hfr
    rcases S11a.execBody_full h with ⟨vs, st₁, e₁, hst, hb, hr⟩ | ⟨x, hst, rfl⟩ |
        ⟨g, as, vs, rs, st₁, e₁, hsi, ha, hc, hb, hr⟩ | ⟨g, as, vs, x, hsi, ha, hc, rfl⟩
    · obtain ⟨vs', hr'⟩ := hpure hst
      cases hr'
      exact body_added hA hin (bindVals_fresh he hdf hb) hr
    · obtain ⟨vs', hr'⟩ := hpure hst
      cases hr'
    · exact absurd hsi (hnc _ _)
    · exact absurd hsi (hnc _ _)

/-! ## Blocks -/

theorem find_added {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {id : Nat} :
    ∀ {l₁ l₂ : List HBlock}, List.Forall₂ (BlockAdd c I f) l₁ l₂ → ∀ {bg : HBlock},
      l₂.find? (fun b => b.id == id) = some bg →
        ∃ bf, l₁.find? (fun b => b.id == id) = some bf ∧ BlockAdd c I f bf bg
  | _, _, .nil, bg, hb => by simp at hb
  | _, _, .cons (a := bf₀) (b := bg₀) hab hr, bg, hb => by
    by_cases hid : (bg₀.id == id) = true
    · rw [List.find?_cons_of_pos (p := fun b : HBlock => b.id == id) (a := bg₀) hid] at hb
      cases hb
      have : (bf₀.id == id) = true := by simpa [hab.id] using hid
      exact ⟨bf₀, List.find?_cons_of_pos (p := fun b : HBlock => b.id == id) (a := bf₀) this, hab⟩
    · rw [List.find?_cons_of_neg (p := fun b : HBlock => b.id == id) (a := bg₀) hid] at hb
      obtain ⟨bf, hbf, hba⟩ := find_added hr hb
      have : ¬ (bf₀.id == id) = true := by simpa [hab.id] using hid
      exact ⟨bf, by rw [List.find?_cons_of_neg (p := fun b : HBlock => b.id == id) (a := bf₀) this]; exact hbf, hba⟩

/-- Where a block of `g` goes: the block `f` takes, with agreeing environments. -/
def NextRel (f : HFunc) {c : H.Ctx} {I : ExecutionEnv} : Next (HLang c I) → Next (HLang c I) → Prop
  | .next (e', p', d', st'), .next (e, p, d, st) => Ext f e' e ∧ p' = p ∧ d' = d ∧ st' = st
  | .done o', .done o => o' = o
  | _, _ => False

theorem oneBlock_added {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f g : HFunc}
    (hA : AddOk c I f g) {e' e : HEnv} {prev : Option Nat} {id : Nat} {st : H.State} {n : Next (HLang c I)}
    (he : Ext f e' e) (h : OneBlock (HLang c I) C g (e', prev, id, st) n) :
    ∃ n', OneBlock (HLang c I) C f (e, prev, id, st) n' ∧ NextRel f (c := c) (I := I) n n' := by
  -- the part the four cases share: the block of `f`, its entry and its body
  have core : ∀ {bg : HBlock} {e₁' : HEnv} {o : BOut H.Val H.State H.Outcome},
      hSyn.block? g id = some bg → (HLang c I).enter e' prev bg = some e₁' →
      ExecBodyO (HLang c I) C e₁' bg.body st o →
      ∃ bf e₁ o', hSyn.block? f id = some bf ∧ BlockAdd c I f bf bg ∧ bf ∈ f.blocks ∧
        (HLang c I).enter e prev bf = some e₁ ∧ ExecBodyO (HLang c I) C e₁ bf.body st o' ∧ BoRel f o o' := by
    intro bg e₁' o hb he₀ hbody
    obtain ⟨bf, hbf, hba⟩ := find_added hA.blocks hb
    have hbm : bf ∈ f.blocks := List.mem_of_find?_eq_some hbf
    have hin := HFunc.blockIn hbm
    rw [← enter_eq c I] at he₀
    obtain ⟨e₁, he₁, hext₁⟩ := enter_added hba.phis hin.phiOps he he₀
    obtain ⟨o', hbody', hrel⟩ := body_added hba.body (fun s hs => hin.ops s hs) hext₁ hbody
    exact ⟨bf, e₁, o', hbf, hba, hbm, by rw [← enter_eq c I]; exact he₁, hbody', hrel⟩
  cases h with
  | @goto _ e₁' e₂' _ _ _ st₂ st₃ bg d hb he₀ hbody ht =>
    obtain ⟨bf, e₁, o', hbf, hba, hbm, he₁, hbody', hrel⟩ := core hb he₀ hbody
    cases o' with
    | halt x => exact hrel.elim
    | cont e₂ st₂' =>
      obtain ⟨he₂, rfl⟩ := hrel
      have hin := HFunc.blockIn hbm
      have ht' : hTRes st₂ (H.stepTerm I e₂ st₂ bf.term) = some (TRes.goto d st₃) := by
        rw [← stepTerm_ext he₂ hin.term, ← hba.term]
        exact ht
      exact ⟨_, .goto hbf he₁ hbody' ht', he₂, rfl, rfl, rfl⟩
  | @ret _ e₁' e₂' _ _ _ st₂ st₃ bg vs hb he₀ hbody ht =>
    obtain ⟨bf, e₁, o', hbf, hba, hbm, he₁, hbody', hrel⟩ := core hb he₀ hbody
    cases o' with
    | halt x => exact hrel.elim
    | cont e₂ st₂' =>
      obtain ⟨he₂, rfl⟩ := hrel
      have hin := HFunc.blockIn hbm
      have ht' : hTRes st₂ (H.stepTerm I e₂ st₂ bf.term) = some (TRes.ret vs st₃) := by
        rw [← stepTerm_ext he₂ hin.term, ← hba.term]
        exact ht
      exact ⟨_, .ret hbf he₁ hbody' ht', rfl⟩
  | @halt _ e₁' e₂' _ _ _ st₂ bg x hb he₀ hbody ht =>
    obtain ⟨bf, e₁, o', hbf, hba, hbm, he₁, hbody', hrel⟩ := core hb he₀ hbody
    cases o' with
    | halt x' => exact hrel.elim
    | cont e₂ st₂' =>
      obtain ⟨he₂, rfl⟩ := hrel
      have hin := HFunc.blockIn hbm
      have ht' : hTRes st₂ (H.stepTerm I e₂ st₂ bf.term) = some (TRes.halt x) := by
        rw [← stepTerm_ext he₂ hin.term, ← hba.term]
        exact ht
      exact ⟨_, .halt hbf he₁ hbody' ht', rfl⟩
  | bodyHalt hb he₀ hbody =>
    obtain ⟨bf, e₁, o', hbf, hba, hbm, he₁, hbody', hrel⟩ := core hb he₀ hbody
    cases o' with
    | cont e₂ st₂ => exact hrel.elim
    | halt x =>
      cases hrel
      exact ⟨_, .bodyHalt hbf he₁ hbody', rfl⟩

theorem execBlocks_added {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)} {f g : HFunc}
    (hA : AddOk c I f g) {s' : (HLang c I).BState} {o : (HLang c I).FO}
    (h : ExecBlocksO (HLang c I) C g s' o) :
    ∀ {e : HEnv}, Ext f s'.1 e → ExecBlocksO (HLang c I) C f (e, s'.2) o := by
  induction h with
  | @next s t o' h₁ _ ih =>
    intro e he
    obtain ⟨e', prev, id, st⟩ := s
    obtain ⟨n', hn', hrel⟩ := oneBlock_added hA he h₁
    cases n' with
    | done o₂ => exact hrel.elim
    | next t₂ =>
      obtain ⟨e₂', p', d', st'⟩ := t
      obtain ⟨e₂, p, d, st₂⟩ := t₂
      obtain ⟨he₂, rfl, rfl, rfl⟩ := hrel
      exact .next hn' (ih he₂)
  | @done s o' h₁ =>
    intro e he
    obtain ⟨e', prev, id, st⟩ := s
    obtain ⟨n', hn', hrel⟩ := oneBlock_added hA he h₁
    cases n' with
    | next t₂ => exact hrel.elim
    | done o₂ =>
      cases hrel
      exact .done hn'

theorem head_added {c : H.Ctx} {I : ExecutionEnv} {f : HFunc} {l₁ l₂ : List HBlock}
    (h : List.Forall₂ (BlockAdd c I f) l₁ l₂) {e : HBlock} (he : l₂.head? = some e) :
    ∃ bf, l₁.head? = some bf ∧ BlockAdd c I f bf e := by
  cases h with
  | nil => simp at he
  | cons hab _ =>
    simp only [List.head?_cons, Option.some.injEq] at he
    subst he
    exact ⟨_, rfl, hab⟩

/-- Fresh phis and statements added: the same behaviour, for any calls. -/
theorem addFresh_sim {c : H.Ctx} {I : ExecutionEnv} {f g : HFunc} (hA : AddOk c I f g) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) g f := by
  intro C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨og, ⟨e, env, he, hp, hr⟩, hog⟩ := FuncSim.refl (fundH c I) g C C' hC ρ args' args st' st o' ha hs h
  obtain ⟨bf, hbf, hba⟩ := head_added hA.blocks he
  refine ⟨og, ⟨bf, env, hbf, ?_, ?_⟩, hog⟩
  · have hp' : H.bindVals c.structs {} g.params args = some env := hp
    rw [hA.params] at hp'
    exact hp'
  · have := execBlocks_added hA hr (e := env) (fun _ _ => rfl)
    rw [show hSyn.bid bf = hSyn.bid e from hba.id.symm]
    exact this

/-! ## The instructions the checker adds -/

/-- The instructions the checker accepts as added: `agg.make` and `extract_value`. -/
def freshInst : HInst → Bool
  | .aggMake _ _ => true
  | .extractConst _ _ => true
  | _ => false

theorem stepInst_fresh_cases {c : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst}
    (h : freshInst i = true) {r : H.IRes} (hr : H.stepInst c I e st i = r) :
    (∃ vs, r = .ok vs st) ∨ ∃ w, r = .stuck w := by
  cases i <;> simp only [freshInst] at h <;> try (exact absurd h (by decide))
  · rename_i ty args
    simp only [H.stepInst] at hr
    split at hr
    · split at hr
      · exact .inl ⟨_, hr.symm⟩
      · split at hr
        · exact .inl ⟨_, hr.symm⟩
        · exact .inr ⟨_, hr.symm⟩
    · exact .inr ⟨_, hr.symm⟩
  · rename_i a k
    simp only [H.stepInst] at hr
    split at hr
    · split at hr
      · exact .inl ⟨_, hr.symm⟩
      · exact .inr ⟨_, hr.symm⟩
    · exact .inr ⟨_, hr.symm⟩
    · exact .inr ⟨_, hr.symm⟩

theorem pure_of_freshInst {c : H.Ctx} {I : ExecutionEnv} {s : HStmt} (h : freshInst s.inst = true) :
    Pure c I s := by
  refine ⟨fun g as hc => by rw [hc] at h; simp [freshInst] at h, ?_⟩
  intro e st r hs
  cases hs with
  | ok hi =>
    rcases stepInst_fresh_cases h hi with ⟨vs, hv⟩ | ⟨w, hw⟩
    · cases hv; exact ⟨_, rfl⟩
    · cases hw
  | exit hi => rcases stepInst_fresh_cases h hi with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> cases hv
  | ub hi => rcases stepInst_fresh_cases h hi with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> cases hv
  | alloca hs' => rw [hs'] at h; simp [freshInst] at h
  | objAlloc hs' => rw [hs'] at h; simp [freshInst] at h
  | malloc hs' => rw [hs'] at h; simp [freshInst] at h
  | exhausted hs' => rw [hs'] at h; simp [freshInst] at h

/-! ## The check

The simulation above is independent of the class of instructions that are added: `AddOk` asks each added statement to be `Pure`.  The
Bool check takes the class as a parameter (`cls`): `addOkWithB cls` is sound when every instruction of the class is `Pure`; `addOkB`
is its instance for `freshInst`. -/

def freshPhiB (ids : Steps.NatMap Unit) (φ : Phi) : Bool := (ids.find? φ.dst).isNone

/-- An added statement of the class `cls` that defines no id of `f`. -/
def freshStmtWithB (cls : HInst → Bool) (ids : Steps.NatMap Unit) (s : HStmt) : Bool :=
  cls s.inst && s.dsts.all fun d => (ids.find? d.1).isNone

def blockAddWithB (cls : HInst → Bool) (ids : Steps.NatMap Unit) (bf bg : HBlock) : Bool :=
  bg.id == bf.id && decide (bg.term = bf.term) && AdceH.mergeOk (freshPhiB ids) bg.phis bf.phis &&
    AdceH.mergeOk (freshStmtWithB cls ids) bg.body bf.body

/-- `g` is `f` with fresh phis and statements of the class `cls` added, decided. -/
def addOkWithB (cls : HInst → Bool) (f g : HFunc) : Bool :=
  let ids := f.idSet
  decide (g.params = f.params) && f.blocks.length == g.blocks.length &&
    (f.blocks.zip g.blocks).all fun p => blockAddWithB cls ids p.1 p.2

/-- `addOkWithB cls` is sound when every statement of the class is `Pure`. -/
theorem addOkWithB_sound {c : H.Ctx} {I : ExecutionEnv} {cls : HInst → Bool}
    (hcls : ∀ s : HStmt, cls s.inst = true → Pure c I s) {f g : HFunc} (h : addOkWithB cls f g = true) :
    AddOk c I f g := by
  simp only [addOkWithB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hp, hl⟩, hall⟩ := h
  refine ⟨hp, List.forall₂_iff_zip.mpr ⟨hl, fun {bf bg} hm => ?_⟩⟩
  have hb := List.all_eq_true.mp hall _ hm
  simp only [blockAddWithB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨⟨hid, hterm⟩, hphis⟩, hbody⟩ := hb
  refine ⟨hid, hterm, ?_, ?_⟩
  · refine Added.mono (fun φ hφ => ?_) (Added.of_merge (AdceH.mergeOk_spec hphis))
    simp only [freshPhiB, HFunc.not_in_idSet] at hφ
    simpa [FreshPhi] using hφ
  · refine Added.mono (fun s hs => ?_) (Added.of_merge (AdceH.mergeOk_spec hbody))
    simp only [freshStmtWithB, HFunc.not_in_idSet, Bool.and_eq_true, List.all_eq_true] at hs
    refine ⟨fun d hd => ?_, hcls s hs.1⟩
    simpa using hs.2 d hd

def freshStmtB (ids : Steps.NatMap Unit) (s : HStmt) : Bool := freshStmtWithB freshInst ids s

def blockAddB (ids : Steps.NatMap Unit) (bf bg : HBlock) : Bool := blockAddWithB freshInst ids bf bg

/-- `g` is `f` with fresh phis and statements added, decided. -/
def addOkB (f g : HFunc) : Bool := addOkWithB freshInst f g

theorem addOkB_sound {c : H.Ctx} {I : ExecutionEnv} {f g : HFunc} (h : addOkB f g = true) : AddOk c I f g :=
  addOkWithB_sound (fun _ hs => pure_of_freshInst hs) h

end Fe.Sonatina.Cfg.AddFresh
