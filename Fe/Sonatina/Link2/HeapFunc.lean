import Fe.Sonatina.Link2.HeapEntry
import Fe.Sonatina.Link2.LibFunc

/-!
# The heap tier's functions are simulated

A variant `specWalkOk` accepts holds of its function (`SpecHolds`), if those its calls use hold of theirs
(`specWalkOk_sound`): the body's frame (`enter_soundB`), the prologue's objects (`proFold_sound`), then the walk
(`walk_sound`).  So each of a list of variants holds (`specsWalkOk_sound`), and the function `heapFuncOk` accepts is
simulated (`heapFunc_sound`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection BOut FOut MByte stepTerm bindVals evalOp
  ExecBody ExecBlocks ExecFunc)

/-! ## Facts of a ghost world's heap -/

/-- The facts speak of the ghost world's heap and what is written of it only. -/
theorem HFacts.world {β : List Nat} {F : AbsU} {G G' : W} {env : HEnv} {hs : Fe.Sonatina.H.State}
    (hf : HFacts β F G env hs) (hh : G'.heap = G.heap) (hw : G'.written = G.written) : HFacts β F G' env hs :=
  ⟨hf.len, hf.inj, hf.lt, hf.vals, fun i B hi => by
    obtain ⟨b, hb, h⟩ := hf.blks i B hi
    refine ⟨b, hb, ?_⟩
    cases B with
    | heap n wr => exact ⟨hh ▸ h.1, fun r hr o h1 h2 => by simpa only [Written, hw] using h.2 r hr o h1 h2⟩
    | obj n ls => exact h⟩

theorem Typed.objs {β : List Nat} {G G' : W} {τ : List (Nat × Class)} (h : Typed β G τ) (ho : G'.objs = G.objs) :
    Typed β G' τ := fun a c hm => ho ▸ h a c hm

/-- A function's first block is the one of its name. -/
theorem head_block {f : HFunc} {e : HBlock} (h : f.blocks.head? = some e) : f.block? e.id = some e := by
  obtain ⟨l, hl⟩ := List.head?_eq_some_iff.mp h
  simp [HFunc.block?, hl]

/-- The parameters' values are as the variant's arguments say. -/
theorem params_hold {structs : List (String × List Fe.Sonatina.Ty)} {β : List Nat} {args : List AVal}
    {params : List (Nat × Fe.Sonatina.Ty)} {vs : List Fe.Sonatina.H.Val} {env : HEnv}
    (hp : bindVals structs {} params vs = some env) (hnd : (params.map (·.1)).Nodup) (ha : AHoldsAll β args vs) :
    ∀ k v, ((params.map (·.1)).zip args).lookup k = some v → ∃ h, env[k]? = some h ∧ AHolds β v h := by
  intro k v hk
  have hlen : params.length = vs.length := by
    unfold bindVals at hp
    split at hp
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact hc.1
    · cases hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (mem_of_lookup hk)
  rw [List.getElem?_zip_eq_some, List.getElem?_map, Option.map_eq_some_iff] at hj
  obtain ⟨⟨⟨k', ty⟩, hpj, rfl⟩, haj⟩ := hj
  have hjl : j < vs.length := hlen ▸ (List.getElem?_eq_some_iff.mp hpj).1
  refine ⟨vs[j], bindVals_get hp hnd hpj (List.getElem?_eq_getElem hjl), ?_⟩
  have h := ha.get (List.getElem?_eq_getElem hjl)
  rwa [List.getD_eq_getElem?_getD, haj] at h

/-! ## A variant -/

theorem proStep_ret {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {b : Body} {pro : List (Nat × Nat)}
    {x x' : ProSt} {i : HStmt} (h : proStep structs P b pro x i = some x') : x'.r.ret = x.r.ret := by
  unfold proStep at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

theorem proFold_ret {structs : List (String × List Fe.Sonatina.Ty)} {P : Program} {b : Body} {pro : List (Nat × Nat)} :
    ∀ {is : List HStmt} {x x' : ProSt}, is.foldlM (proStep structs P b pro) x = some x' → x'.r.ret = x.r.ret
  | [], _, _, h => by cases h; rfl
  | i :: is, x, x', h => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x₁, h1, h2⟩ := h
    exact (proFold_ret h2).trans (proStep_ret h1)

section Variant

variable {P : Program} {S : HSection} {fns : List FnRec} {regionLen : Nat} {creations : List (String × ByteArray)}
  {I : ExecutionEnv} {specs : List HSpec} {sp : HSpec}

/-- **A variant the checker accepts holds**, if those its calls use hold. -/
theorem specWalkOk_sound (hspecs : ∀ sp ∈ specs, SpecHolds P S fns regionLen creations I sp)
    (hok : specWalkOk P S.module fns specs sp = true) : SpecHolds P S fns regionLen creations I sp := by
  intro r hr
  unfold specWalkOk at hok
  rw [hr] at hok
  dsimp only at hok
  split at hok
  swap; · cases hok
  next r' f hr' hf =>
  cases hr'
  split at hok
  swap; · cases hok
  next func hfunc =>
  split at hok
  swap; · cases hok
  next b hbody =>
  split at hok
  swap; · cases hok
  next pro bN hpro hbN =>
  split at hok
  swap; · cases hok
  next d hterm =>
  split at hok
  swap; · cases hok
  next bU x hbU hfold =>
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨hent, hhelp⟩, hphi⟩, hphiU⟩, hid⟩, -⟩, hwalk⟩ := hok
  obtain ⟨fid, hfid, hfunc⟩ := Option.bind_eq_some_iff.mp hfunc
  obtain ⟨owner, proj, dimpl, res, hk⟩ := body?_some hbody
  refine ⟨fid, func, owner, proj, dimpl, res, b, hfid, hfunc, hk, ?_⟩
  intro vs hs o G s w args effects rest β hrun ha hec hrel hfz hbd hfacts hvs hτ
  obtain @⟨_, _, _, f', e₀, env, _, hf', he, hp, hblocks⟩ := hrun
  rw [hf] at hf'
  cases hf'
  rw [hpro] at he
  cases he
  -- the frame
  have ha' : ArgsRelB (G.forCall G.frozen hs.heapReq) s (r.atEntry b) args effects vs := ha.forCall hs.heapReq
  obtain ⟨fr₀, G₀, s₀, w₀, henter, hG₀, hk₀, hblk, hst0, hinv, hrel₀⟩ :=
    enter_soundB (allowCap := true) (host := specHost regionLen creations) (I := I) hfunc hk hent ha'
      (fun _ _ => hec) hp hrel.forCall rfl (fun _ => hfid)
  have hfz₀ : ∀ id ∈ G₀.frozen, id < s.cells.size := by
    rw [hG₀.2.2.2.1]
    exact hfz
  have hEF := entryFacts hent
  have hat : ProAt P b s.cells.size fr₀ s₀ w₀ G₀ β
      ⟨r.atEntry b, entryAbsB true P b (r.atEntry b) f.params, ⟨(f.params.map (·.1)).zip sp.args, sp.pre⟩,
        specTau r sp.args, []⟩ β G₀ env hs := by
    have hfacts' : HFacts β { blks := sp.pre } G₀ {} hs :=
      (hfacts.world (G' := G.forCall G.frozen hs.heapReq) rfl rfl).mono hG₀ (Nat.le_refl _) fun _ _ => rfl
    refine ⟨hinv, ⟨hfacts'.len, hfacts'.inj, hfacts'.lt, params_hold hp hEF.nodup hvs, hfacts'.blks⟩,
      (hτ.objs (G' := G.forCall G.frozen hs.heapReq) rfl).mono (List.prefix_refl _) hG₀, hrel₀, List.prefix_refl _,
      W.le_refl _, CellsKeep.refl _ _ _, fun k info hi _ hs' hno => enter_empty hfunc hk hent ha' henter hi hs' hno,
      (fun _ h => nomatch h), fun e he => ?_⟩
    obtain ⟨_, _, blk, hblk, _⟩ := hrel₀.objs.block e he
    exact (Array.getElem?_eq_some_iff.mp hblk).1
  -- the prologue
  obtain ⟨pro', env₁, hpro', hen, hrun⟩ := RestRun.of_blocks hblocks
  rw [head_block hpro] at hpro'
  cases hpro'
  obtain rfl := enter_noPhi (by simpa using hphi) hen
  obtain ⟨β₁, G₁, env₁, hs₁, hat₁, hrun₁⟩ : ∃ β₁ G₁ env₁ hs₁, ProAt P b s.cells.size fr₀ s₀ w₀ G₀ β x β₁ G₁ env₁ hs₁ ∧
      ExecBlocks S I f env₁ (some pro.id) d hs₁ o := by
    cases hrun with
    | goto hbody ht hr =>
      obtain ⟨β₁, G₁, env₁, hs₁, heq, h⟩ := proFold_sound hfz₀ hat hfold hbody
      cases heq
      rw [hterm] at ht
      cases ht
      exact ⟨_, _, _, _, h, hr⟩
    | ret hbody ht =>
      rw [hterm] at ht
      cases ht
    | halt hbody ht =>
      rw [hterm] at ht
      cases ht
    | bodyHalt hbody =>
      obtain ⟨_, _, _, _, heq, -⟩ := proFold_sound hfz₀ hat hfold hbody
      cases heq
  -- the body
  obtain ⟨bU', env₂, hbU', hen, hrun⟩ := RestRun.of_blocks hrun₁
  rw [hbU] at hbU'
  cases hbU'
  obtain rfl := enter_noPhi (by simpa using hphiU) hen
  have hres := walk_sound (C := ⟨P, S.module, fns, specs, sp.budget, b, x.r, f, x.dead⟩) (sp := sp) (rest := rest)
    (c₀ := ⟨fr₀ :: rest⟩) (β₀ := β) rfl hspecs hhelp (fun h0 => by
      have h1 := hbd h0
      have h2 : G₀.req0 = hs.heapReq := hG₀.2.2.2.2.1
      have h3 := hrel.req
      dsimp only
      omega) hfz₀ hat₁.pre hfacts.len _ hwalk hbN hblk hst0
    ⟨.refl _ _ _, hat₁.le, hat₁.keep, List.prefix_refl _, hat₁.inv, hat₁.facts, hat₁.typed, hat₁.rel⟩ hrun
  cases o with
  | halt out =>
    intro hq
    obtain ⟨e, ⟨m, s', w', h1, h2⟩, h3⟩ := hres hq
    exact ⟨e, .inr ⟨fr₀, s₀, w₀, m, s', w', henter, h1, h2⟩, h3⟩
  | ret vals hs' =>
    obtain ⟨G', s', w', fr', v, hsteps, hatr, hG', hsp, hk', hv, hrel', p, β', hpost, hβ, hf₂, hvals⟩ := hres
    have hGall : G.forCall G.frozen hs.heapReq ≤ G' := W.le_trans hG₀ hG'
    refine ⟨G.afterCall G', v, s', w',
      ⟨hGall.1, hGall.2.1, hGall.2.2.1, rfl, rfl, Nat.le_add_right _ _, hGall.2.2.2.2.2.2⟩,
      by simpa [W.afterCall] using hsp, hk₀.trans hk' hG₀.2.2.2.1, ⟨fr₀, s₀, w₀, fr', henter, hsteps, hatr⟩, ?_,
      hrel.afterCall hrel' hGall.2.2.2.2.1 hGall.2.2.2.1, p, β', hpost, hβ, hf₂.world rfl rfl, hvals⟩
    rw [show r.ret = x.r.ret from (proFold_ret hfold).symm]
    exact ValRel.worldFields (G := G') (G' := G.afterCall G') rfl rfl hGall.2.2.2.1.symm rfl _ hv

/-- Each variant of a list the checker accepts holds. -/
theorem specsWalkOk_sound : ∀ {specs done : List HSpec},
    (∀ sp ∈ done, SpecHolds P S fns regionLen creations I sp) → specsWalkOk P S.module fns done specs = true →
    ∀ sp ∈ specs, SpecHolds P S fns regionLen creations I sp
  | [], _, _, _, _, hm => nomatch hm
  | sp :: specs, done, hd, hok, sp', hm => by
    simp only [specsWalkOk, Bool.and_eq_true] at hok
    have h := specWalkOk_sound hd hok.1
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h
    · refine specsWalkOk_sound (done := sp :: done) (fun sp₁ h1 => ?_) hok.2 sp' hm
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact h
      · exact hd _ h1

end Variant

/-! ## The function -/

/-- `G` with the frozen cells `s` holds, the only ones a relation asks of. -/
def W.thaw (G : W) (s : InterpState) : W := { G with frozen := G.frozen.filter (· < s.cells.size) }

section Thaw

variable {G : W} {s : InterpState}

theorem thaw_mem {id : Nat} (h : id < s.cells.size) : id ∈ (G.thaw s).frozen ↔ id ∈ G.frozen := by
  simp [W.thaw, h]

theorem ValRel.thaw (c : Class) {x : Value} {h : Option Fe.Sonatina.H.Val} (hr : ValRel G s c x h) :
    ValRel (G.thaw s) s c x h :=
  ValRel.grow (G := G) (G' := G.thaw s) (fun _ h => h) (fun _ h => h) rfl
    (fun _ _ hy hc => hc.imp (thaw_mem (Array.getElem?_eq_some_iff.mp hy).1).mpr fun h => h)
    (fun _ _ hy hc => mt (thaw_mem (Array.getElem?_eq_some_iff.mp hy).1).mp hc) c hr

/-- `StRel` asks nothing of the frozen cells. -/
theorem StRel.frozen {w : World} {st : Fe.Sonatina.H.State} (h : StRel G s w st) (L : List Nat) :
    StRel { G with frozen := L } s w st :=
  { world := h.world
    objs :=
      { inj := h.objs.inj
        cellFree := h.objs.cellFree
        tyMatch := h.objs.tyMatch
        frags := h.objs.frags
        block := h.objs.block
        cell := fun e he => by
          obtain ⟨x, hx, hrest⟩ := h.objs.cell e he
          refine ⟨x, hx, ?_⟩
          cases x with
          | none => exact hrest
          | some v =>
            obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
            exact ⟨n, hv, hn, hall, hld,
              ValRel.free (G := G) (G' := { G with frozen := L }) (fun _ h => h) _ (h.objs.cellFree e he) hvr⟩ }
    heap := ⟨h.heap.block, h.heap.inj, h.heap.disj, h.heap.inMem, h.heap.bytes, h.heap.size, h.heap.memGe, h.heap.memLt⟩
    writtenLt := h.writtenLt
    objWritten := h.objWritten
    req := h.req
    sum := h.sum }

theorem ArgsRelB.thaw {r : FnRec} {args : Array Value} {effects : Array (Nat × Ref)} {vs : List Fe.Sonatina.H.Val}
    (h : ArgsRelB G s r args effects vs) : ArgsRelB (G.thaw s) s r args effects vs := by
  refine ⟨h.1, h.2.1, fun j p x hp hx => ?_, h.2.2.2⟩
  have hi := h.2.2.1 j p x hp hx
  obtain ⟨inp, cls⟩ := p
  cases inp with
  | param i =>
    obtain ⟨a, ha, hv⟩ := hi
    cases cls with
    | snap c =>
      rcases hv with h1 | ⟨hnr, h2⟩
      · exact ⟨a, ha, .inl (h1.thaw _)⟩
      · exact ⟨a, ha, .inr ⟨hnr, h2.thaw _⟩⟩
    | _ => exact ⟨a, ha, hv.thaw _⟩
  | effect q =>
    obtain ⟨ref, href, hv⟩ := hi
    exact ⟨ref, href, hv.thaw _⟩

end Thaw

/-- **The function the heap tier accepts is simulated.** -/
theorem heapFunc_sound {B : Budgets} {P : Program} {S : HSection} {fns : List FnRec} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {r : FnRec} {fid : FuncId}
    {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State} {o : FOut} {G : W}
    {s : InterpState} {w : World} {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (hok : heapFuncOk P S.module B fns r = true) (hfid : r.func? = some fid)
    (hbd : budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < Fe.Sonatina.H.heapBudget)
    (ha : ArgsRelB G s r args effects vs) (hec : !B.isEmpty = true → ErasedCapsRel P r args) (hrel : StRel G s w hs)
    (hrun : ExecFunc S I r.symbol vs hs o) : FuncPost B P regionLen creations I r fid args effects rest G s w o := by
  unfold heapFuncOk at hok
  split at hok
  swap; · cases hok
  next f hf =>
  dsimp only at hok
  split at hok
  swap; · cases hok
  next sp _ hsp =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨hB, -⟩, hle⟩, hargs⟩, hpre⟩, hcf⟩, hspecs⟩ := hok
  have hsym : sp.symbol = r.symbol := by
    have := List.find?_some hsp
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.2
  have hh : r.isHeap = false := FnRec.isHeap_of_func? hfid
  have hrec : recOf (r :: fns.map FnRec.asBody) sp.symbol = some r := by simp [recOf, hsym, hh]
  have htop : ∀ a ∈ sp.args, a = .top := fun a ha => by
    have := List.all_eq_true.mp hargs a ha
    cases a <;> simp [AVal.same] at this ⊢
  obtain ⟨fid', func, owner, proj, dimpl, res, body, h1, h2, h3, hcall⟩ :=
    specsWalkOk_sound (regionLen := regionLen) (creations := creations) (I := I) (done := [])
      (fun _ h => nomatch h) hspecs sp (findSpec_mem hsp) r hrec
  rw [hfid] at h1
  cases h1
  have hvs : AHoldsAll [] sp.args vs := by
    have : ∀ {l : List AVal} {vs : List Fe.Sonatina.H.Val}, (∀ a ∈ l, a = .top) → AHoldsAll [] l vs := by
      intro l
      induction l with
      | nil => intro vs _; simp
      | cons a l ih =>
        intro vs h
        cases vs with
        | nil => simp [AHoldsAll]
        | cons v vs =>
          obtain rfl := h a List.mem_cons_self
          exact ⟨by simp, ih fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
    exact this htop
  have hτ : Typed [] (G.thaw s) (specTau r sp.args) := fun a c hm => by
    simp only [specTau, List.mem_filterMap, Prod.exists] at hm
    obtain ⟨p, v, hz, hm⟩ := hm
    obtain rfl := htop v (List.of_mem_zip hz).2
    split at hm <;> simp_all
  have hbd' : 0 < sp.budget → G.req0 + G.spent + sp.budget < Fe.Sonatina.H.heapBudget := fun h0 => by
    have := hbd (by omega)
    omega
  have hpost := hcall vs hs o (G.thaw s) s w args effects rest [] (hsym ▸ hrun) ha.thaw (hec hB) (hrel.frozen _)
    (fun id hm => by simpa using (List.mem_filter.mp hm).2) hbd'
    ⟨by simp [hpre], by simp [hpre], by simp, by simp, by simp [hpre]⟩ hvs hτ
  refine ⟨fun vals hs' heq => ?_, fun out heq hq => ?_⟩
  · subst heq
    obtain ⟨G', v, s', w', hG, hsp', hk, hret, hv, hrel', -⟩ := hpost
    have hfr : ∀ id, id < s.cells.size → (id ∈ G.frozen ∨ ¬ ∃ e ∈ G.objs, e.cell = id) →
        (id ∈ (G.thaw s).frozen ∨ ¬ ∃ e ∈ (G.thaw s).objs, e.cell = id) := fun id hid h =>
      h.imp (thaw_mem hid).mpr fun h => h
    exact ⟨{ G' with frozen := G.frozen }, v, s', w', ⟨hG.1, hG.2.1, hG.2.2.1, rfl, hG.2.2.2.2⟩,
      Nat.le_trans hsp' (Nat.add_le_add_left hle _),
      ⟨hk.1, fun id hid h => hk.2.1 id hid (hfr id hid h), hk.2.2.1, hk.2.2.2⟩, hret,
      ValRel.free (G := G') (G' := { G' with frozen := G.frozen }) (fun _ h => h) _ hcf hv, hrel'.frozen _⟩
  · subst heq
    exact hpost hq

end Fe.Link2
