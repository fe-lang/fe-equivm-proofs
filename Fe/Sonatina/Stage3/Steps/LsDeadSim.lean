import Fe.Sonatina.Stage3.Steps.LsDeadStep
import Fe.Sonatina.Cfg.AdceAllocSim

/-!
# The dead stores' hop is a refinement (`s3/loops`, `load_store`, hop D2)

The simulation of `f₃` (the input `f₂` without the dead stores) by `f₂`, at `Rel.injW`, with its own environment relation
`DRel D` (S11a's pattern: `FuncSimAt` never reads the relation's environment).  `BConc` is what the input does for the rest of
a block the output is running: it halts in an excuse, or as the output does, or it goes on to an environment and a state related
to the output's at an extension of the world, with its definedness (`PointInv`) at the point reached.  The removed stores are
run by the input before the next kept statement (`drops_run`); a kept statement is matched by the class `kept_cases` gives it.
-/

namespace Fe.Sonatina.Stage3.Place.LsDeadSim

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH Fe.Sonatina.Cfg.MemAvail
open Fe.Sonatina.Stage3.Place.LsAvail Fe.Sonatina.Stage3.Place.LsDeadEnv Fe.Sonatina.Stage3.Place.LsDeadStatic
open Fe.Sonatina.Stage3.Place.LsDeadStep Fe.Sonatina.Stage3.Place.LsPlan Fe.Sonatina.Stage3.Place.LsDead
open Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.MemLeg

section run

variable {c : H.Ctx} {I : ExecutionEnv}

/-- What the input does for the rest `l` of a block while the output's run of its rest is `bo'`. -/
def BConc (D : List Nat) (f : HFunc) (b : Nat) (C : CallRel (HLang c I)) (w : InjW) (bo' : (HLang c I).BO) (e : HEnv)
    (st : H.State) (l : List HStmt) (n : Nat) : Prop :=
  (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBodyO (HLang c I) C e l st (.halt x)) ∨
  (∃ x', bo' = .halt x' ∧ ExecBodyO (HLang c I) C e l st (.halt x')) ∨
  ∃ e₂' st₂' e₂ st₂ w₂, bo' = .cont e₂' st₂' ∧ ExecBodyO (HLang c I) C e l st (.cont e₂ st₂) ∧ InjW.le w w₂ ∧
    DRel D w₂ e₂' e₂ ∧ StRelW w₂ st₂' st₂ ∧ PointInv f c.structs b n e₂

variable {D : List Nat} {f : HFunc} {b n : Nat} {C : CallRel (HLang c I)} {w : InjW} {bo' : (HLang c I).BO}

/-- A statement the input runs first, to values that bind. -/
theorem BConc.cons {w₁ : InjW} {e e₁ : HEnv} {st st₁ : H.State} {s : HStmt} {vs : List H.Val} {rest : List HStmt}
    (hle : InjW.le w w₁) (hin : HStep c I e st s (.ok vs st₁)) (hbv : H.bindVals c.structs e s.dsts vs = some e₁)
    (h : BConc D f b C w₁ bo' e₁ st₁ rest n) : BConc D f b C w bo' e st (s :: rest) n := by
  rcases h with ⟨x, hx, h⟩ | ⟨x', hb, h⟩ | ⟨e₂', st₂', e₂, st₂, w₂, hb, h, hle', hD, hS, hp⟩
  · exact .inl ⟨x, hx, .step hin hbv h⟩
  · exact .inr (.inl ⟨x', hb, .step hin hbv h⟩)
  · exact .inr (.inr ⟨e₂', st₂', e₂, st₂, w₂, hb, .step hin hbv h, InjW.le_trans hle hle', hD, hS, hp⟩)

/-- A call the input runs first. -/
theorem BConc.call {w₁ : InjW} {e e₁ : HEnv} {st st₁ : H.State} {s : HStmt} {g : String} {as : List Operand}
    {vs rs : List H.Val} {rest : List HStmt} (hle : InjW.le w w₁) (hs : hSyn.call? s = some (g, as))
    (ha : as.mapM (H.evalOp e) = some vs) (hc : C g vs st (.ret rs st₁))
    (hbv : H.bindVals c.structs e s.dsts rs = some e₁) (h : BConc D f b C w₁ bo' e₁ st₁ rest n) :
    BConc D f b C w bo' e st (s :: rest) n := by
  rcases h with ⟨x, hx, h⟩ | ⟨x', hb, h⟩ | ⟨e₂', st₂', e₂, st₂, w₂, hb, h, hle', hD, hS, hp⟩
  · exact .inl ⟨x, hx, .call hs ha hc hbv h⟩
  · exact .inr (.inl ⟨x', hb, .call hs ha hc hbv h⟩)
  · exact .inr (.inr ⟨e₂', st₂', e₂, st₂, w₂, hb, .call hs ha hc hbv h, InjW.le_trans hle hle', hD, hS, hp⟩)

/-- The input halts where the output does. -/
theorem BConc.halt {e : HEnv} {st : H.State} {s : HStmt} {x : H.Outcome} {rest : List HStmt}
    (hin : HStep c I e st s (.halt x)) (hb : bo' = .halt x) : BConc D f b C w bo' e st (s :: rest) n :=
  .inr (.inl ⟨x, hb, .halt hin⟩)

/-- The input halts in a call where the output does. -/
theorem BConc.callHalt {e : HEnv} {st : H.State} {s : HStmt} {g : String} {as : List Operand} {vs : List H.Val}
    {x : H.Outcome} {rest : List HStmt} (hs : hSyn.call? s = some (g, as)) (ha : as.mapM (H.evalOp e) = some vs)
    (hc : C g vs st (.halt x)) (hb : bo' = .halt x) : BConc D f b C w bo' e st (s :: rest) n :=
  .inr (.inl ⟨x, hb, .callHalt hs ha hc⟩)

/-- The input halts in an excuse in a call. -/
theorem BConc.callExcuse {e : HEnv} {st : H.State} {s : HStmt} {g : String} {as : List Operand} {vs : List H.Val}
    {x : H.Outcome} {rest : List HStmt} (hs : hSyn.call? s = some (g, as)) (ha : as.mapM (H.evalOp e) = some vs)
    (hc : C g vs st (.halt x)) (hx : x = .ub ∨ x = .exhausted) : BConc D f b C w bo' e st (s :: rest) n :=
  .inl ⟨x, hx, .callHalt hs ha hc⟩

/-- Removed statements the input runs first, then the rest. -/
theorem BConc.drops {e : HEnv} {st st₂ : H.State} {ds rest : List HStmt}
    (hrun : ExecBodyO (HLang c I) C e ds st (.cont e st₂)) (h : BConc D f b C w bo' e st₂ rest n) :
    BConc D f b C w bo' e st (ds ++ rest) n := by
  rcases h with ⟨x, hx, h⟩ | ⟨x', hb, h⟩ | ⟨e₂', st₂', e₂, st₂', w₂, hb, h, hle', hD, hS, hp⟩
  · exact .inl ⟨x, hx, ExecBodyO.append hrun h⟩
  · exact .inr (.inl ⟨x', hb, ExecBodyO.append hrun h⟩)
  · exact .inr (.inr ⟨e₂', _, e₂, st₂', w₂, hb, ExecBodyO.append hrun h, hle', hD, hS, hp⟩)

/-- The input halts in an excuse in a removed statement. -/
theorem BConc.dropsHalt {e : HEnv} {st : H.State} {ds rest : List HStmt} {x : H.Outcome}
    (hrun : ExecBodyO (HLang c I) C e ds st (.halt x)) (hx : x = .ub ∨ x = .exhausted) :
    BConc D f b C w bo' e st (ds ++ rest) n :=
  .inl ⟨x, hx, ExecBodyO.append_halt hrun⟩

theorem storeOk_dsts {structs : List (String × List Ty)} {decls : List (Nat × Ty)} {s : HStmt}
    (h : storeOk structs decls s = true) : s.dsts = [] := by
  unfold storeOk at h
  split at h
  · rename_i a v ty hd hi
    exact hd
  · rename_i ty a v hd hi
    exact hd
  · cases h

/-- The removed stores are run by the input, one after the other. -/
theorem drops_run (hP : hPre f = true) {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) :
    ∀ (ds : List HStmt), (∀ s ∈ ds, isDeadStore D s = true ∧ storeOk c.structs f.decls s = true) →
      ∀ {k : Nat} {post : List HStmt}, blk.body.drop k = ds ++ post → ∀ {w : InjW} {e' e : HEnv} {st' st : H.State},
      DRel D w e' e → StRelW w st' st → PointInv f c.structs b k e →
      (∃ x, (x = .ub ∨ x = .exhausted) ∧ ExecBodyO (HLang c I) C e ds st (.halt x)) ∨
        ∃ st₂, ExecBodyO (HLang c I) C e ds st (.cont e st₂) ∧ StRelW w st' st₂ ∧
          PointInv f c.structs b (k + ds.length) e
  | [], _, k, post, _, _, _, _, _, st, _, hS, hpi => .inr ⟨st, .nil, hS, by simpa using hpi⟩
  | s :: ds, hds, k, post, hd, w, e', e, st', st, hD, hS, hpi => by
    have hsk : blk.body[k]? = some s := by
      have := congrArg (·[0]?) hd
      simpa [List.getElem?_drop] using this
    have hd' : blk.body.drop (k + 1) = ds ++ post := by
      rw [← List.drop_drop, hd]; rfl
    obtain ⟨hdead, hok⟩ := hds s (List.mem_cons_self ..)
    have hbv : H.bindVals c.structs e s.dsts [] = some e := by
      rw [storeOk_dsts hok]; simp [H.bindVals]
    have hpi' := point_succ hP hb hsk hpi hbv
    rcases drop_store (c := c) (I := I) hP hb hr hsk hD hS hpi hdead hok with hub | ⟨st₂, hin, hS₂⟩
    · exact .inl ⟨.ub, .inl rfl, .halt hub⟩
    · rcases drops_run hP hb hr ds (fun s' hs' => hds s' (List.mem_cons_of_mem _ hs')) hd' hD hS₂ hpi' with
        ⟨x, hx, hrun⟩ | ⟨st₃, hrun, hS₃, hp₃⟩
      · exact .inl ⟨x, hx, .step hin hbv hrun⟩
      · exact .inr ⟨st₃, .step hin hbv hrun, hS₃, by simpa [Nat.add_assoc, Nat.add_comm 1] using hp₃⟩

/-- A kept statement that names no value of `D` and halts: the input halts alike. -/
theorem kept_halt {e' e : HEnv} {st' st : H.State} {a : HStmt} {x' : H.Outcome}
    (hD : DRel D w e' e) (hS : StRelW w st' st) (hops : ∀ o ∈ a.inst.ops, ∀ x ∈ o.ids, x ∉ D)
    (hs' : HStep c I e' st' a (.halt x')) : HStep c I e st a (.halt x') := by
  obtain ⟨r, hin, hres⟩ := stmt_nonD hD hS hops hs'
  cases r with
  | ok vs st₁ => exact hres.elim
  | halt x =>
    have : x' = x := hres
    subst this
    exact hin

/-- A kept statement: matched by the class `kept_cases` gives it, whatever the output's run of it is. -/
theorem kept_sim (hP : hPre f = true) {blk : HBlock} (hb : f.block? b = some blk) {p : Nat} {a : HStmt}
    (hsa : blk.body[p]? = some a)
    (hcl : ((∀ o ∈ a.inst.ops, ∀ x ∈ o.ids, x ∉ D) ∧ ∀ d ∈ a.dsts, d.1 ∉ D) ∨
      (isRoot a = true ∧ (∀ o ∈ a.inst.ops, ∀ x ∈ o.ids, x ∉ D) ∧ ∀ d ∈ a.dsts, d.1 ∈ D) ∨
      ∃ ad, addrStep c.structs a = some ad ∧ ad.base ∈ D ∧ ∀ d ∈ a.dsts, d.1 ∈ D)
    {C' : CallRel (HLang c I)} (hC : CallLe (Rel.injWWith c I (fun w e' e => DRel D w e' e)) C' C)
    {e' e : HEnv} {st' st : H.State} (hD : DRel D w e' e) (hS : StRelW w st' st) (hpi : PointInv f c.structs b p e)
    {out' rest : List HStmt}
    (ih : ∀ {w₁ : InjW} {e₁' e₁ : HEnv} {st₁' st₁ : H.State} {bo'' : (HLang c I).BO}, InjW.le w w₁ →
      DRel D w₁ e₁' e₁ → StRelW w₁ st₁' st₁ → PointInv f c.structs b (p + 1) e₁ →
      ExecBodyO (HLang c I) C' e₁' out' st₁' bo'' → BConc D f b C w₁ bo'' e₁ st₁ rest n)
    (h : ExecBodyO (HLang c I) C' e' (a :: out') st' bo') : BConc D f b C w bo' e st (a :: rest) n := by
  have hnc : ∀ g as, a.inst = .base (.call g as) → (∀ o ∈ a.inst.ops, ∀ x ∈ o.ids, x ∉ D) ∧ ∀ d ∈ a.dsts, d.1 ∉ D := by
    intro g as hinst
    rcases hcl with hh | ⟨hroot, -⟩ | ⟨ad, hast, -⟩
    · exact hh
    · rcases isRoot_inst hroot with ⟨ty, h⟩ | ⟨a₀, h⟩ | ⟨ty, h⟩ <;> rw [h] at hinst <;> cases hinst
    · exact absurd hinst (addrStep_not_call hast g as)
  rcases S11a.execBody_full h with ⟨vs', st₁', e₁', hs', hbv, hr'⟩ | ⟨x', hs', rfl⟩ |
      ⟨g, as, vs', rs', st₁', e₁', hi, ha, hc, hbv, hr'⟩ | ⟨g, as, vs', x', hi, ha, hc, rfl⟩
  · rcases hcl with ⟨hops, hdD⟩ | ⟨hroot, hops, hyD⟩ | ⟨ad, hast, hbase, hyD⟩
    · obtain ⟨r, hin, hres⟩ := stmt_nonD hD hS hops hs'
      cases r with
      | halt x => exact hres.elim
      | ok vs st₁ =>
        obtain ⟨w₁, hle, -, hvs, hS₁, -⟩ := hres
        obtain ⟨e₁, hbv₁, hD₁⟩ := (hD.mono hle).bind_nonD c.structs hdD hvs hbv
        exact BConc.cons hle hin hbv₁ (ih hle hD₁ hS₁ (point_succ hP hb hsa hpi hbv₁) hr')
    · obtain ⟨w₁, st₁, e₁, hle, hin, hbv₁, hD₁, hS₁⟩ := stmt_root_ok hD hS hroot hyD hops hs' hbv
      exact BConc.cons hle hin hbv₁ (ih hle hD₁ hS₁ (point_succ hP hb hsa hpi hbv₁) hr')
    · obtain ⟨rfl, vs, e₁, hin, hbv₁, hD₁⟩ := stmt_addr_ok hD hast hbase hyD hs' hbv
      exact BConc.cons (InjW.le_refl w) hin hbv₁ (ih (InjW.le_refl w) hD₁ hS (point_succ hP hb hsa hpi hbv₁) hr')
  · rcases hcl with ⟨hops, -⟩ | ⟨-, hops, -⟩ | ⟨ad, hast, -⟩
    · exact BConc.halt (kept_halt hD hS hops hs') rfl
    · exact BConc.halt (kept_halt hD hS hops hs') rfl
    · exact (stmt_addr_nohalt hast hs').elim
  · obtain ⟨hops, hdD⟩ := hnc _ _ hi
    obtain ⟨vs, hvsm, hvs⟩ := mapM_evalOp_D hD (fun o ho => hops o (by rw [hi]; simpa [HInst.ops, Inst.args] using ho)) ha
    obtain ⟨o, hco, hrel⟩ := injW_call hC hS hvs (S := []) (fun b' hb' => by cases hb') hc
    rcases hrel with ⟨x, rfl, hx⟩ | hres
    · exact BConc.callExcuse (hSyn_call.mpr hi) hvsm hco hx
    · cases o with
      | halt x => exact hres.elim
      | ret rs st₁ =>
        obtain ⟨w₁, hle, -, hrs, hS₁, -⟩ := hres
        obtain ⟨e₁, hbv₁, hD₁⟩ := (hD.mono hle).bind_nonD c.structs hdD hrs hbv
        exact BConc.call hle (hSyn_call.mpr hi) hvsm hco hbv₁ (ih hle hD₁ hS₁ (point_succ hP hb hsa hpi hbv₁) hr')
  · obtain ⟨hops, hdD⟩ := hnc _ _ hi
    obtain ⟨vs, hvsm, hvs⟩ := mapM_evalOp_D hD (fun o ho => hops o (by rw [hi]; simpa [HInst.ops, Inst.args] using ho)) ha
    obtain ⟨o, hco, hrel⟩ := injW_call hC hS hvs (S := []) (fun b' hb' => by cases hb') hc
    rcases hrel with ⟨x, rfl, hx⟩ | hres
    · exact BConc.callExcuse (hSyn_call.mpr hi) hvsm hco hx
    · cases o with
      | ret rs st₁ => exact hres.elim
      | halt x =>
        have : x' = x := hres
        subst this
        exact BConc.callHalt (hSyn_call.mpr hi) hvsm hco rfl

/-- The block bodies of the output and the input are related by the removal of dead stores, none of which the output keeps. -/
def BlkD (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (D : List Nat) (b' b : HBlock) : Prop :=
  b'.id = b.id ∧ b'.phis = b.phis ∧ b'.term = b.term ∧
    AdceH.Merge (fun s => isDeadStore D s = true ∧ storeOk structs decls s = true) b'.body b.body ∧
    ∀ s ∈ b'.body, isDeadStore D s = false

/-- What an accepted pair is. -/
structure DSpec (structs : List (String × List Ty)) (D : List Nat) (f f' : HFunc) : Prop where
  hP : hPre f = true
  roots : rootsOk structs f D = true
  uses : usesOk structs D f = true
  params : f'.params = f.params
  blocks : List.Forall₂ (BlkD structs f.decls D) f'.blocks f.blocks

theorem deadOk_spec {structs : List (String × List Ty)} {D : List Nat} {f f' : HFunc}
    (h : deadOk structs D f f' = true) : DSpec structs D f f' := by
  simp only [deadOk, rootsOkM_eq, usesOkM_eq, isDeadStoreM_eq, storeOkM_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hP, hR⟩, hU⟩, -⟩, hparams⟩, -⟩, hlen⟩, hall⟩ := h
  refine ⟨hP, hR, hU, hparams, ?_⟩
  rw [List.forall₂_iff_zip]
  refine ⟨hlen, fun {b' b} hm => ?_⟩
  have hb := hall (b', b) hm
  simp only [Bool.not_eq_true'] at hb
  obtain ⟨⟨⟨⟨hid, hphis⟩, hterm⟩, hmerge⟩, hnd⟩ := hb
  exact ⟨hid, hphis, hterm, AdceH.Merge.mono (fun s hs => by simpa [Bool.and_eq_true] using hs) (AdceH.mergeOk_spec hmerge), hnd⟩

/-- The input's statements, given the output's (a `Merge` of dead stores), the output's run of the block's statements. -/
theorem body_sim (hP : hPre f = true) {blk : HBlock} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hU : usesOk c.structs D f = true) (hR : rootsOk c.structs f D = true)
    {C' : CallRel (HLang c I)} (hC : CallLe (Rel.injWWith c I (fun w e' e => DRel D w e' e)) C' C) :
    ∀ {out inp : List HStmt},
      AdceH.Merge (fun s => isDeadStore D s = true ∧ storeOk c.structs f.decls s = true) out inp →
      (∀ s ∈ out, isDeadStore D s = false) → ∀ {k : Nat}, blk.body.drop k = inp →
      ∀ {w : InjW} {e' e : HEnv} {st' st : H.State}, DRel D w e' e → StRelW w st' st → PointInv f c.structs b k e →
      ∀ {bo' : (HLang c I).BO}, ExecBodyO (HLang c I) C' e' out st' bo' →
        BConc D f b C w bo' e st inp (k + inp.length)
  | _, _, .last hds, _, k, hd, w, e', e, st', st, hD, hS, hpi, bo', h => by
    obtain rfl := S11a.execBody_nil h
    rcases drops_run hP hb hr _ hds (post := []) (by rw [List.append_nil]; exact hd) (C := C) hD hS hpi with
      ⟨x, hx, hrun⟩ | ⟨st₂, hrun, hS₂, hp₂⟩
    · exact .inl ⟨x, hx, hrun⟩
    · exact .inr (.inr ⟨e', st', e, st₂, w, rfl, hrun, InjW.le_refl w, hD, hS₂, hp₂⟩)
  | _, _, .cons (ds := ds) (a := a) (out := out') (inp := inp') hds hm, hnd, k, hd, w, e', e, st', st, hD, hS, hpi,
      bo', h => by
    have hlen : (ds ++ a :: inp').length = ds.length + (inp'.length + 1) := by simp
    have hdd : blk.body.drop k = ds ++ (a :: inp') := hd
    rcases drops_run hP hb hr _ hds hdd (C := C) hD hS hpi with ⟨x, hx, hrun⟩ | ⟨st₂, hrun, hS₂, hp₂⟩
    · exact BConc.dropsHalt hrun hx
    · have hsa : blk.body[k + ds.length]? = some a := by
        have := congrArg (·[ds.length]?) hdd
        simpa [List.getElem?_drop] using this
      have hd' : blk.body.drop (k + ds.length + 1) = inp' := by
        rw [← List.drop_drop, ← List.drop_drop, hdd]
        simp
      have hcl := kept_cases hP hU hR hb hsa (hnd a (List.mem_cons_self ..))
      have key : BConc D f b C w bo' e st₂ (a :: inp') (k + (ds ++ a :: inp').length) := by
        have := kept_sim (n := k + ds.length + 1 + inp'.length) hP hb hsa hcl hC hD hS₂ hp₂
          (rest := inp') (out' := out') (fun {w₁ e₁' e₁ st₁' st₁ bo''} hle hD₁ hS₁ hpi₁ hrun₁ =>
            body_sim hP hb hr hU hR hC hm (fun s hs => hnd s (List.mem_cons_of_mem _ hs)) hd' hD₁ hS₁ hpi₁ hrun₁) h
        rw [hlen]
        have e1 : k + (ds.length + (inp'.length + 1)) = k + ds.length + 1 + inp'.length := by omega
        rw [e1]
        exact this
      exact BConc.drops hrun key

/-! ## The function -/

/-- A value of `D` is the result of a statement, so it is no parameter and no phi. -/
theorem dvar_def {structs : List (String × List Ty)} (hR : rootsOk structs f D = true) {y : Nat} (hy : y ∈ D) :
    ∃ s, defStmt f y = some s := by
  have := List.all_eq_true.mp hR y hy
  cases h : defStmt f y with
  | none => rw [h] at this; cases this
  | some s => exact ⟨s, rfl⟩

theorem dvar_not_param {structs : List (String × List Ty)} (hP : hPre f = true) (hR : rootsOk structs f D = true)
    {y : Nat} (hy : y ∈ D) : y ∉ f.params.map (·.1) := by
  intro hm
  obtain ⟨s, hd⟩ := dvar_def hR hy
  obtain ⟨ba, ka, bl, hbA, hsA, hxA⟩ := defStmt_pos hP hd
  obtain ⟨p, hp', hpx⟩ := List.mem_map.mp hm
  exact (stmtAt_of_hblock hbA hsA hxA).not_param (uniqueDefs_of hP) hp' hpx

theorem dvar_not_phi {structs : List (String × List Ty)} (hP : hPre f = true) (hR : rootsOk structs f D = true)
    {y : Nat} (hy : y ∈ D) {blk : HBlock} (hb : f.block? b = some blk) : y ∉ blk.phis.map (·.dst) := by
  intro hm
  obtain ⟨s, hd⟩ := dvar_def hR hy
  obtain ⟨ba, ka, bl, hbA, hsA, hxA⟩ := defStmt_pos hP hd
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  obtain ⟨φ, hφ, hφx⟩ := List.mem_map.mp hm
  exact (stmtAt_of_hblock hbA hsA hxA).not_phi (uniqueDefs_of hP) hmem (φ := φ) (by simpa [H.HBlock.skel] using hφ) hφx

theorem blocks_find {structs : List (String × List Ty)} {decls : List (Nat × Ty)} {D : List Nat} {id : Nat} :
    ∀ {l' l : List HBlock}, List.Forall₂ (BlkD structs decls D) l' l → ∀ {b' : HBlock},
      l'.find? (hSyn.bid · == id) = some b' → ∃ b, l.find? (hSyn.bid · == id) = some b ∧ BlkD structs decls D b' b
  | _, _, .nil, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, b', hb => by
    simp only [List.find?_cons] at hb ⊢
    have hid : (hSyn.bid a' == id) = (hSyn.bid a == id) := by
      simp only [hSyn]; rw [hr.1]
    rw [hid] at hb
    cases hh : (hSyn.bid a == id) with
    | true => rw [hh] at hb; cases hb; exact ⟨a, rfl, hr⟩
    | false => rw [hh] at hb; exact blocks_find hl hb

theorem blocks_head {structs : List (String × List Ty)} {decls : List (Nat × Ty)} {D : List Nat} :
    ∀ {l' l : List HBlock}, List.Forall₂ (BlkD structs decls D) l' l → ∀ {b' : HBlock},
      l'.head? = some b' → ∃ b, l.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

/-- An accepted pair is a refinement at the injection with private blocks, at every call relation. -/
theorem dead_sim {structs : List (String × List Ty)} {f f' : HFunc} (hs : DSpec structs D f f') (C : CallRel (HLang c I))
    (hc : c.structs = structs) : FuncSimAt (HLang c I) (Rel.injW c I) C f' f := by
  subst hc
  intro C' hC ρ args' args st' st o' hargs hst ⟨e₀', env', he₀', hp', hr'⟩
  have hP := hs.hP
  have hC' : CallLe (Rel.injWWith c I (fun w e' e => DRel D w e' e)) C' C := hC
  let Q : (HLang c I).BState → (HLang c I).BState → Prop := fun ⟨e', p', b', st'⟩ ⟨e, p, b, st⟩ =>
    p' = p ∧ b' = b ∧ BlockInv f c.structs e p b ∧ ∃ ρ', InjW.le ρ ρ' ∧ DRel D ρ' e' e ∧ StRelW ρ' st' st
  have sim : Sim (HLang c I) C' C f' f Q ((Rel.injWWith c I (fun w e' e => DRel D w e' e)).fres ρ) := by
    rintro ⟨e', p, id, st₁'⟩ ⟨e, p₀, id₀, st₁⟩ n' ⟨hp, hid, hbi, ρ₁, hle, hD, hS⟩ h₁
    subst p₀
    subst id₀
    obtain ⟨ob, e₁', hob, he₁', hrest⟩ := h₁.parts
    obtain ⟨bb, hbb, -, hph, htm, hmerge, hnod⟩ := blocks_find hs.blocks hob
    have hbbm : f.block? id = some bb := hbb
    have hr : (f.dom.reach.find? id).isSome = true := hbi.reach
    have hbmem : bb ∈ f.blocks := List.mem_of_find?_eq_some hbbm
    have huse : (bb.phis.all (fun φ => !(φ.incoming.any fun q => inD D q.1)) = true ∧
        bb.body.all (stmtUseOk c.structs D) = true) ∧ (!(bb.term.ops.any (inD D))) = true := by
      have := List.all_eq_true.mp hs.uses bb hbmem
      simpa [Bool.and_eq_true] using this
    have hphD : ∀ φ ∈ ob.phis, φ.dst ∉ D ∧ ∀ q ∈ φ.incoming, ∀ x ∈ q.1.ids, x ∉ D := by
      intro φ hφ
      rw [hph] at hφ
      refine ⟨fun hd => dvar_not_phi hP hs.roots hd hbbm (List.mem_map_of_mem hφ), fun q hq => ?_⟩
      have := List.all_eq_true.mp huse.1.1 φ hφ
      simp only [Bool.not_eq_true', List.any_eq_false] at this
      exact inD_false_ids (by simpa using this q hq)
    have hterm : ∀ o ∈ bb.term.ops, ∀ x ∈ o.ids, x ∉ D :=
      not_of_any_false (by simpa using huse.2)
    have he₁'' : H.enter c.structs e' p ob = some e₁' := (enter_eq c I e' p ob).trans he₁'
    obtain ⟨e₁, hen, hD₁⟩ := enter_D (hD) hphD he₁''
    have he₁ : (HLang c I).enter e p bb = some e₁ := by
      rw [← enter_eq c I]
      have : H.enter c.structs e p bb = H.enter c.structs e p ob := by unfold H.enter; rw [hph]
      rw [this]; exact hen
    have hpi₀ : PointInv f c.structs id 0 e₁ := point_zero hP hbi hbbm he₁
    have hdrop : bb.body.drop 0 = bb.body := List.drop_zero
    rcases hrest with ⟨x', hb', rfl⟩ | ⟨e₂', st₂', r', hb', ht', rfl⟩
    · rcases body_sim hP hbbm hr hs.uses hs.roots hC' hmerge hnod hdrop hD₁ hS hpi₀ hb' with
        ⟨x, hx, hrun⟩ | ⟨x'', hbo, hrun⟩ | ⟨_, _, _, _, _, hbo, -⟩
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hrun)⟩
      · cases hbo
        exact .inr ⟨_, .done (.bodyHalt hbb he₁ hrun), rfl⟩
      · cases hbo
    · rcases body_sim hP hbbm hr hs.uses hs.roots hC' hmerge hnod hdrop hD₁ hS hpi₀ hb' with
        ⟨x, hx, hrun⟩ | ⟨x'', hbo, hrun⟩ | ⟨e₂'', st₂'', e₂, st₂, ρ₂, hbo, hrun, hle₂, hD₂, hS₂, hpi₂⟩
      · exact .inl ⟨x, hx, .done (.bodyHalt hbb he₁ hrun)⟩
      · cases hbo
      · injection hbo with h1 h2
        subst h1 h2
        have ht'' : hTRes st₂' (H.stepTerm I e₂' st₂' bb.term) = some r' := by rw [← htm]; exact ht'
        obtain ⟨r, hr₂, hrr⟩ := term_D (c := c) (I := I) (env := fun w e' e => DRel D w e' e) hD₂ hS₂ hterm ht''
        cases r' with
        | goto d' st₃' =>
          cases r with
          | goto d st₃ =>
            obtain ⟨hdd, ρ₃, hle₃, hst₃⟩ := hrr
            subst hdd
            have hpi' := blockInv_of_point hP hbbm hr (by simpa using hpi₂) (stepTerm_goto (hTRes_goto hr₂).1)
            exact .inr ⟨(e₂, some id, d', st₃), ⟨rfl, rfl, hpi', ρ₃, InjW.le_trans hle (InjW.le_trans hle₂ hle₃),
              hD₂.mono hle₃, hst₃⟩, fun o ho => .next (.goto hbb he₁ hrun hr₂) ho⟩
          | ret _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | ret vs' st₃' =>
          cases r with
          | ret vs st₃ =>
            obtain ⟨ρ₃, hle₃, hvs, hst₃⟩ := hrr
            exact .inr ⟨_, .done (.ret hbb he₁ hrun hr₂), ρ₃, InjW.le_trans hle (InjW.le_trans hle₂ hle₃), hvs, hst₃⟩
          | goto _ _ => exact hrr.elim
          | halt _ => exact hrr.elim
        | halt x' =>
          cases r with
          | halt x => exact .inr ⟨_, .done (.halt hbb he₁ hrun hr₂), hrr⟩
          | goto _ _ => exact hrr.elim
          | ret _ _ => exact hrr.elim
  -- the entry
  have hpar : ∀ d ∈ f.params, d.1 ∉ D := fun d hd hdD =>
    dvar_not_param hP hs.roots hdD (List.mem_map_of_mem hd)
  have hp'' : H.bindVals c.structs {} f.params args' = some env' := by rw [← hs.params]; exact hp'
  obtain ⟨env, hpe, hDe⟩ := (DRel.empty D ρ).bind_nonD c.structs hpar hargs hp''
  obtain ⟨e₀, hh, hid⟩ := blocks_head hs.blocks he₀'
  obtain ⟨o, ho, hor⟩ := sim.run hr' (env, none, e₀.id, st)
    ⟨rfl, hid, entry_inv hP hh hpe, ρ, InjW.le_refl ρ, hDe, hst⟩
  exact ⟨o, ⟨e₀, env, hh, hpe, ho⟩, hor⟩

/-- The dead stores' hop is a refinement, at every call relation. -/
theorem deadOk_sound {D : List Nat} {f f' : HFunc} (h : deadOk c.structs D f f' = true) :
    FuncSim (HLang c I) (Rel.injW c I) f' f :=
  fun C => dead_sim (deadOk_spec h) C rfl

end run

end Fe.Sonatina.Stage3.Place.LsDeadSim
