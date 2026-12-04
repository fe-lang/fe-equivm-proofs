import Fe.Sonatina.Stage3.Steps.ObjLowerSim
import Fe.Sonatina.Stage3.Steps.ObjLowerCells
import Fe.Sonatina.Cfg.ObjFragFit

/-!
# Running the windows of the object lowering (`s3/enumtier`, step 3)

The simulation of one window of the input's statements by the output's, for `WinSim` and `FoldSim` of `ObjLowerSim`.
`StepSim` is the step relation of one output statement against one input statement (`ResRel`: the values related at the
declared types, the states by `StP`); `win_one` turns it into `WinRes` for the window of one input statement that the
output matches with one statement.  The per-window lemmas below prove `StepSim`; `win_one` is the glue.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (ops_domAt)

/-- The output's result of a step against the input's. -/
def ResRel (c' c : H.Ctx) (em : EnumMap) (les : List LoweredEnum) (ds : List (Nat × Ty)) :
    SRes H.Val H.State H.Outcome → SRes H.Val H.State H.Outcome → Prop
  | .ok vs' st', .ok vs st =>
    (vs'.length = ds.length → (∀ z ∈ (ds.map (lowerDst em)).zip vs', z.2.fitsIn c'.structs z.1.2 = true) →
      VTs c' c em les ds vs' vs) ∧ StP st' st
  | .halt x', .halt x => x' = x
  | _, _ => False

/-- One step of the output from `(env', st')` is matched by the input's from `(env, st)`. -/
def StepSim (c' c : H.Ctx) (em : EnumMap) (les : List LoweredEnum) (I : ExecutionEnv) (env' env : HEnv)
    (st' st : H.State) (s s' : HStmt) : Prop :=
  ∀ r', HStep c' I env' st' s' r' →
    (∃ x, (HLang c I).Excuse x ∧ HStep c I env st s (.halt x)) ∨
      ∃ r, HStep c I env st s r ∧ ResRel c' c em les s.dsts r' r

theorem exec_cons_nocall {c : H.Ctx} {I : ExecutionEnv} {C : CallRel (HLang c I)}
    {env : (HLang c I).Env} {st : (HLang c I).St} {s : HStmt} {rest : List HStmt} {bo : (HLang c I).BO}
    (hnc : ∀ g as, s.inst ≠ .base (.call g as))
    (h : ExecBodyO (HLang c I) C env (s :: rest) st bo) :
    (∃ (vs : List H.Val) (st₁ : H.State) (env₁ : HEnv), HStep c I env st s (.ok vs st₁) ∧
        H.bindVals c.structs env s.dsts vs = some env₁ ∧ ExecBodyO (HLang c I) C env₁ rest st₁ bo) ∨
      ∃ x, HStep c I env st s (.halt x) ∧ bo = .halt x := by
  cases h with
  | step h hb hr => exact .inl ⟨_, _, _, h, hb, hr⟩
  | halt h => exact .inr ⟨_, h, rfl⟩
  | call hs => exact absurd (hSyn_call.mp hs) (hnc _ _)
  | callHalt hs => exact absurd (hSyn_call.mp hs) (hnc _ _)

/-- A step of a statement that is no `objStoreV` keeps the state free of out-of-range fragments. -/
theorem HStep.ff {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st st₁ : H.State} {s : HStmt} {vs : List H.Val}
    (hst : st.FragFit) (he : EnvFit env) (hv : ∀ ty o v, s.inst ≠ .objStoreV ty o v)
    (h : HStep c I env st s (.ok vs st₁)) : st₁.FragFit := by
  cases h with
  | ok hi => exact IRes.FF.of_ok (stepInst_ff c I env st hst he _ hv) hi
  | alloca => exact hst.alloc _ _ _ _
  | objAlloc => exact hst.allocObj _ _ _
  | malloc => exact (hst.alloc _ _ _ _).heapReq _

/-- A window of one input statement that the output matches with one statement, from the step relation. -/
theorem win_one {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {s s' : HStmt} {rest : List HStmt} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) (hnk : ¬ (s.inst.isAlias = true ∨ s.inst.isFresh = true))
    (htier : ∀ d ∈ s.dsts, tierTy c.structs tb.em tb.dead d.2 = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env') (hff : st'.FragFit)
    (hd : s'.dsts = s.dsts.map (lowerDst tb.em)) (hnc : ∀ g as, s'.inst ≠ .base (.call g as))
    (hnv : ∀ ty o v, s'.inst ≠ .objStoreV ty o v)
    (hrun : ExecBodyO (HLang c' I) C' env' (s' :: rest) st' bo)
    (hsim : StepSim c' c tb.em tb.les I env' env st' st s s') :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [s] rest env st bo := by
  have hP := T.G.hP
  have hU := hPre_declUnique hP
  rcases exec_cons_nocall hnc hrun with ⟨vs', st₁', env₁', hst', hbind', hrest⟩ | ⟨x, hst', rfl⟩
  · rcases hsim _ hst' with ⟨x, hx, hxs⟩ | ⟨r, hst, hrel⟩
    · exact .inl ⟨x, hx, fun post => ExecBodyO.halt hxs⟩
    · cases r with
      | halt x => simp [ResRel] at hrel
      | ok vs st₁ =>
        obtain ⟨hv, hS⟩ := hrel
        rw [hd] at hbind'
        have hl := (Cfg.AdceH.bindVals_iff.mp hbind').1
        rw [List.length_map] at hl
        obtain ⟨env₁, hbind, hE₁⟩ := EnvT.bind T.hT hU T.G.renOk hP hb hr hs hnk htier hE
          (hv hl.symm (Cfg.AdceH.bindVals_iff.mp hbind').2.1) hbind'
        exact .inr (.inr ⟨env₁', env₁, st₁, st₁', fun post o hex => ExecBodyO.step hst hbind hex, hE₁,
          bindVals_envFit hbind' hEF, hS, HStep.ff hff hEF hnv hst', hrest⟩)
  · rcases hsim _ hst' with ⟨x₁, hx, hxs⟩ | ⟨r, hst, hrel⟩
    · exact .inl ⟨x₁, hx, fun post => ExecBodyO.halt hxs⟩
    · cases r with
      | ok vs₂ st₂ => simp [ResRel] at hrel
      | halt x₂ =>
        have h2 : x = x₂ := hrel
        subst h2
        exact .inr (.inl ⟨x, rfl, fun post => ExecBodyO.halt hst⟩)

/-- The output's `alloca` against the input's `obj.alloc` of the same size. -/
theorem _root_.Fe.Sonatina.H.StP.allocObj {st' st : H.State} (h : StP st' st) (n a : Nat) (fresh : List UInt8) :
    StP (st'.alloc .alloca n a fresh) (st.allocObj n a fresh) := by
  refine ⟨h.world, h.heapReq, by simp [H.State.alloc, H.State.allocObj, h.size], ?_, h.pf.alloc _ _ _ _⟩
  intro b blk hb
  simp only [H.State.allocObj, Array.getElem?_push] at hb
  simp only [H.State.alloc, Array.getElem?_push]
  split at hb
  · rename_i hbs
    rw [h.size, if_pos hbs]
    cases hb
    refine ⟨_, rfl, rfl, rfl, rfl, by simp, fun i => Or.inr ?_⟩
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
    cases fresh[i]? <;> rfl
  · rename_i hbs
    rw [h.size, if_neg hbs]
    exact h.blocks b blk hb

/-- `obj.alloc` against `alloca` of the lowered type. -/
theorem stepSim_alloc {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {env' env : HEnv} {st' st : H.State}
    {v : Nat} {T : Ty} (hl : Ty.live c.structs em dead sizeFuel T = true)
    (hsz : (H.sizeOf c.structs sizeFuel T).isSome = true) (hS : StP st' st) :
    StepSim c' c em les I env' env st' st ⟨[(v, .objRef T)], .objAlloc T⟩
      ⟨[(v, .ptr (lowerTyE em T))], .base (.alloca (lowerTyE em T))⟩ := by
  intro r' h
  obtain ⟨n0, hn0⟩ := Option.isSome_iff_exists.mp hsz
  cases h with
  | ok hi => simp [H.stepInst] at hi
  | exit hi => simp [H.stepInst] at hi
  | ub hi => simp [H.stepInst] at hi
  | alloca hs hn ha hf =>
    injection hs with hs
    injection hs with hs
    subst hs
    have h1 := sizeOf_lowerTyE hT sizeFuel le_rfl T n0 hl hn0
    rw [h1] at hn
    obtain rfl := Option.some.inj hn
    refine .inr ⟨_, .objAlloc rfl hn0 ha hf, ?_⟩
    simp only [ResRel]
    exact ⟨fun _ _ => .cons (.objRef T (Or.inl (congrArg (H.Val.ptr · 0) hS.size))) .nil, hS.allocObj _ _ _⟩
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

/-! ## Offsets -/

theorem foldlM_sizes_lower {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {g : Nat} (hg : g ≤ sizeFuel) :
    ∀ (ts : List Ty) (ss : List Nat) (acc : Nat), ts.mapM (H.sizeOf c.structs g) = some ss →
      (∀ t ∈ ts, Ty.live c.structs em dead g t = true) →
      (ts.map (lowerTyE em)).foldlM (fun (acc : Nat) t => (acc + ·) <$> H.sizeOf c'.structs sizeFuel t) acc =
        ts.foldlM (fun (acc : Nat) t => (acc + ·) <$> H.sizeOf c.structs sizeFuel t) acc
  | [], ss, acc, _, _ => rfl
  | t :: ts, ss, acc, hss, hl => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hss
    obtain ⟨s, hs, ss', hss', rfl⟩ := hss
    have h1 : H.sizeOf c.structs sizeFuel t = some s := sizeOf_mono c.structs g t s sizeFuel hg hs
    have h2 : H.sizeOf c'.structs sizeFuel (lowerTyE em t) = some s :=
      sizeOf_mono c'.structs g _ s sizeFuel hg (sizeOf_lowerTyE hT g hg t s (hl t (List.mem_cons_self ..)) hs)
    simp only [List.map_cons, List.foldlM_cons, h1, h2, Functor.map, Option.map_some, Option.bind_some]
    exact foldlM_sizes_lower hT hg ts ss' _ hss' (fun t' ht' => hl t' (List.mem_cons_of_mem _ ht'))

/-- The offset a path of indices reaches in a type that holds no reference is the lowered type's. -/
theorem gepOffset_lowerE {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {cx : Cx} (hcx : cx.structs = c.structs) {w : H.Val → Nat}
    (hw : ∀ b k, w (.int b k) = k) {env : HEnv} :
    ∀ (g : Nat), g ≤ sizeFuel → ∀ (T : Ty) (n : Nat) (ops : List Operand) (is : List H.Val),
      Ty.live c.structs em dead g T = true → H.sizeOf c.structs g T = some n → cx.pathOk g T ops = true →
      ops.mapM (H.evalOp env) = some is →
      gepOffset c'.structs w (lowerTyE em T) is = gepOffset c.structs w T is
  | g, hg, T, n, [], is, hl, hs, hp, hev => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hev
    subst hev
    cases T <;> simp [gepOffset, lowerTyE]
  | 0, hg, T, n, o :: os, is, hl, hs, hp, hev => by simp [Cx.pathOk] at hp
  | g + 1, hg, T, n, o :: os, is, hl, hs, hp, hev => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hev
    obtain ⟨x, hx, xs, hxs, rfl⟩ := hev
    cases T with
    | array e k =>
      simp only [Cx.pathOk, Ty.fieldTys] at hp
      simp only [H.sizeOf, Option.map_eq_some_iff] at hs
      obtain ⟨s, hse, -⟩ := hs
      simp only [Ty.live] at hl
      have ih := gepOffset_lowerE hT hcx hw g (by omega) e s os xs hl hse hp hxs
      have hsz1 : H.sizeOf c.structs sizeFuel e = some s := sizeOf_mono c.structs g e s sizeFuel (by omega) hse
      have hsz2 : H.sizeOf c'.structs sizeFuel (lowerTyE em e) = some s :=
        sizeOf_mono c'.structs g _ s sizeFuel (by omega) (sizeOf_lowerTyE hT g (by omega) e s hl hse)
      simp only [lowerTyE, gepOffset, hsz1, hsz2, ih, Option.bind_eq_bind, Option.bind_some]
    | struct nm =>
      cases hlk : c.structs.lookup nm with
      | none => simp [Cx.pathOk, Ty.fieldTys, hcx, hlk] at hp
      | some fs =>
        have hF : (Ty.struct nm).fieldTys c.structs = some fs := hlk
        cases o with
        | var _ => simp [Cx.pathOk, Ty.fieldTys, hcx, hlk] at hp
        | imm b k0 =>
          simp only [Cx.pathOk, Ty.fieldTys, hcx, hlk] at hp
          cases hfk : fs[k0]? with
          | none => simp [hfk] at hp
          | some F =>
            simp only [hfk] at hp
            obtain ⟨ss, hss, -⟩ := sizeOf_agg_inv hF hs
            obtain ⟨sF, hsF, -⟩ := mapM_getElem?_some hss hfk
            have hlive := Ty.live_children hF hl
            have hlow : c'.structs.lookup nm = some (fs.map (lowerTyE em)) := by
              simp only [Ty.live, Bool.and_eq_true, Bool.not_eq_true'] at hl
              obtain ⟨⟨hd, he⟩, -⟩ := hl
              exact hT.lower nm fs hlk (by simpa using he) (by simpa using hd)
            have hxv : x = .int b k0 := by simpa [H.evalOp] using hx.symm
            have hwx : w x = k0 := by rw [hxv, hw]
            have ih := gepOffset_lowerE hT hcx hw g (by omega) F sF os xs (hlive F (List.mem_of_getElem? hfk)) hsF hp hxs
            have hfold := foldlM_sizes_lower hT (g := g) (by omega) (fs.take k0) (ss.take k0) 0 (mapM_take hss k0)
              (fun t ht => hlive t (List.mem_of_mem_take ht))
            simp only [lowerTyE, gepOffset, hlk, hlow, hwx, List.getElem?_map, hfk, Option.map_some,
              Option.bind_some, ← List.map_take, hfold, ih, Option.bind_eq_bind]
    | _ => simp [Cx.pathOk, Ty.fieldTys] at hp

theorem gepOffset_ptr_lower {c' c : H.Ctx} {structs' structs : List (String × List Ty)} {w : H.Val → Nat} {em : EnumMap}
    {T : Ty} {i' i : H.Val} {rest' rest : List H.Val} (hi : w i' = w i)
    (hs : H.sizeOf structs' sizeFuel (lowerTyE em T) = H.sizeOf structs sizeFuel T)
    (ht : gepOffset structs' w (lowerTyE em T) rest' = gepOffset structs w T rest) :
    gepOffset structs' w (.ptr (lowerTyE em T)) (i' :: rest') = gepOffset structs w (.ptr T) (i :: rest) := by
  simp only [gepOffset, hs, ht, hi]

theorem stepInst_gep_cases (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) (ty : Ty)
    (b : Operand) (idxs : List Operand) :
    (∃ vs, H.stepInst c I env st (.gep ty b idxs) = .ok vs st) ∨
      ∃ w, H.stepInst c I env st (.gep ty b idxs) = .stuck w := by
  simp only [H.stepInst]
  (repeat' split) <;> first | (left; exact ⟨_, rfl⟩) | (right; exact ⟨_, rfl⟩)

/-- `obj.proj` against `gep` of the lowered types. -/
theorem stepSim_proj {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {cx : Cx} (hcx : cx.structs = c.structs) {I : ExecutionEnv}
    {env' env : HEnv} {st' st : H.State} {v : Nat} {R baseTy : Ty} {base base' : Operand}
    {idxs idxs' : List Operand} (hl : Ty.live c.structs em dead sizeFuel baseTy = true)
    (hsz : (H.sizeOf c.structs sizeFuel baseTy).isSome = true) (hp : cx.pathOk sizeFuel baseTy idxs = true)
    {vb vb' : H.Val} {is : List H.Val} (hvb : H.evalOp env base = some vb) (hvb' : H.evalOp env' base' = some vb')
    (hrel : RefRel vb' vb) (hvi : idxs.mapM (H.evalOp env) = some is)
    (hvi' : idxs'.mapM (H.evalOp env') = some is) (hS : StP st' st) :
    StepSim c' c em les I env' env st' st ⟨[(v, .objRef R)], .objProj baseTy base idxs⟩
      ⟨[(v, .ptr (lowerTyE em R))], .gep (.ptr (lowerTyE em baseTy)) base' (.imm 64 0 :: idxs')⟩ := by
  intro r' h
  have hmap' : (Operand.imm 64 0 :: idxs').mapM (H.evalOp env') = some (.int 64 0 :: is) := by
    simp only [List.mapM_cons, hvi', H.evalOp]; rfl
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsz
  have hsize : H.sizeOf c'.structs sizeFuel (lowerTyE em baseTy) = H.sizeOf c.structs sizeFuel baseTy := by
    rw [hn]
    exact sizeOf_mono c'.structs sizeFuel _ n sizeFuel le_rfl (sizeOf_lowerTyE hT sizeFuel le_rfl baseTy n hl hn)
  have hwd : ∀ b k, st.word (.int b k) = k := fun b k => rfl
  have htail := gepOffset_lowerE hT hcx hwd sizeFuel le_rfl baseTy n idxs is hl hn hp hvi
  have hoff : gepOffset c'.structs st.word (.ptr (lowerTyE em baseTy)) (.int 64 0 :: is) =
      gepOffset c.structs st.word (.ptr baseTy) (.int 256 0 :: is) :=
    gepOffset_ptr_lower (c' := c') (c := c) rfl hsize htail
  cases h with
  | ok hi =>
    simp only [H.stepInst, hS.word, hvb', hmap'] at hi
    split at hi
    · rename_i hsc
      simp only [Bool.and_eq_true, List.all_cons] at hsc
      have hall : is.all H.Val.isScalar = true := hsc.2.2
      split at hi
      · rename_i off pointee hoff0 hty
        have hoff' : gepOffset c.structs st.word (.ptr baseTy) (.int 256 0 :: is) = some off := by
          rw [← hoff]; exact hoff0
        have hvbs : vb.isScalar = true := by
          rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
          · exact hsc.1
          · rfl
        rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
        · cases vb' with
          | ptr blk o =>
            simp only [IRes.ok.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            refine .inr ⟨.ok [H.Val.ptr blk ((o + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
            · simp only [H.stepInst, hvb, hvi, hvbs, hall, Bool.and_self, if_true, hoff', Bool.and_true]
            · exact ⟨fun _ _ => .cons (.objRef R (Or.inl rfl)) .nil, hS⟩
          | int bits n =>
            simp only [IRes.ok.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            refine .inr ⟨.ok [H.Val.int 256 ((n + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
            · simp only [H.stepInst, hvb, hvi, hvbs, hall, Bool.and_self, if_true, hoff', Bool.and_true]
            · exact ⟨fun _ _ => .cons (.objRef R (Or.inl rfl)) .nil, hS⟩
          | agg fs => simp [H.Val.isScalar] at hvbs
          | cref t g p => simp [H.Val.isScalar] at hvbs
        · simp only [IRes.ok.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          refine .inr ⟨.ok [H.Val.int 256 ((w0 + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
          · simp only [H.stepInst, hvb, hvi, hvbs, hall, Bool.and_self, if_true, hoff', Bool.and_true]
          · exact ⟨fun _ _ => .cons (.objRef R (Or.inr ⟨b0, (o0 + off) % 2 ^ 256, (w0 + off) % 2 ^ 256, rfl, rfl,
              Nat.mod_lt _ (by positivity)⟩)) .nil, hS⟩
      · simp at hi
    · simp at hi
  | exit hi =>
    rcases stepInst_gep_cases c' I env' st' (.ptr (lowerTyE em baseTy)) base' (.imm 64 0 :: idxs') with
      ⟨vs, h2⟩ | ⟨w, h2⟩ <;> simp [h2] at hi
  | ub hi =>
    rcases stepInst_gep_cases c' I env' st' (.ptr (lowerTyE em baseTy)) base' (.imm 64 0 :: idxs') with
      ⟨vs, h2⟩ | ⟨w, h2⟩ <;> simp [h2] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

/-- The offset of a first index and an index in a lowered array is the array's. -/
theorem gepOffset_index_lower {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {w : H.Val → Nat} {e : Ty} {len : Nat}
    (hl : Ty.live c.structs em dead sizeFuel (.array e len) = true)
    (hsz : (H.sizeOf c.structs sizeFuel (.array e len)).isSome = true) {i₀' i₀ i' i : H.Val}
    (h0 : w i₀' = w i₀) (h1 : w i' = w i) :
    gepOffset c'.structs w (.ptr (lowerTyE em (.array e len))) [i₀', i'] =
      gepOffset c.structs w (.ptr (.array e len)) [i₀, i] := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hsz
  obtain ⟨g, hg⟩ : ∃ g, sizeFuel = g + 1 := ⟨sizeFuel - 1, by simp [sizeFuel]⟩
  have hn' := hn
  rw [hg] at hn'
  simp only [H.sizeOf, Option.map_eq_some_iff] at hn'
  obtain ⟨s, hse, -⟩ := hn'
  have hl' := hl
  rw [hg] at hl'
  simp only [Ty.live] at hl'
  have hs1 : H.sizeOf c.structs sizeFuel e = some s := sizeOf_mono c.structs g e s sizeFuel (by omega) hse
  have hs2 : H.sizeOf c'.structs sizeFuel (lowerTyE em e) = some s :=
    sizeOf_mono c'.structs g _ s sizeFuel (by omega) (sizeOf_lowerTyE hT g (by omega) e s hl' hse)
  have hs3 : H.sizeOf c'.structs sizeFuel (lowerTyE em (.array e len)) = some n :=
    sizeOf_lowerTyE hT sizeFuel le_rfl _ n hl hn
  simp only [lowerTyE] at hs3 ⊢
  simp only [gepOffset, hn, hs3, hs1, hs2, h0, h1, Option.bind_eq_bind, Option.bind_some]

/-- `obj.index` against `gep` of the lowered types. -/
theorem stepSim_index {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {env' env : HEnv} {st' st : H.State}
    {v : Nat} {E e : Ty} {len : Nat} {base base' idx idx' : Operand} {vb vb' vi vi' : H.Val}
    (hl : Ty.live c.structs em dead sizeFuel (.array e len) = true)
    (hsz : (H.sizeOf c.structs sizeFuel (.array e len)).isSome = true) (hvb : H.evalOp env base = some vb)
    (hvb' : H.evalOp env' base' = some vb') (hrel : RefRel vb' vb) (hvi : H.evalOp env idx = some vi)
    (hvi' : H.evalOp env' idx' = some vi') (hwi : st.word vi' = st.word vi) (hsi : vi'.isScalar = vi.isScalar)
    (hS : StP st' st) :
    StepSim c' c em les I env' env st' st ⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩
      ⟨[(v, .ptr (lowerTyE em E))], .gep (.ptr (lowerTyE em (.array e len))) base' [.imm 64 0, idx']⟩ := by
  intro r' h
  have hmap' : [Operand.imm 64 0, idx'].mapM (H.evalOp env') = some [.int 64 0, vi'] := by
    have h0 : H.evalOp env' (.imm 64 0) = some (.int 64 0) := rfl
    simp [List.mapM_cons, h0, hvi']
  have hoffeq := gepOffset_index_lower (c' := c') (c := c) (w := st.word) hT hl hsz
    (i₀' := .int 64 0) (i₀ := .int 256 0) (i' := vi') (i := vi) rfl hwi
  cases h with
  | ok hi =>
    simp only [H.stepInst, hS.word, hvb', hmap'] at hi
    split at hi
    · rename_i hsc
      simp only [Bool.and_eq_true, List.all_cons, List.all_nil] at hsc
      split at hi
      · rename_i off pointee hoff0 hty
        have hoff' : gepOffset c.structs st.word (.ptr (.array e len)) [.int 256 0, vi] = some off := by
          rw [← hoffeq]; exact hoff0
        have hvbs : vb.isScalar = true := by
          rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
          · exact hsc.1
          · rfl
        have hvis : vi.isScalar = true := by rw [← hsi]; simpa using hsc.2.2
        rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
        · cases vb' with
          | ptr blk o =>
            simp only [IRes.ok.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            by_cases hin : st.word vi < len
            · refine .inr ⟨.ok [H.Val.ptr blk ((o + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
              · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff', hin]
              · exact ⟨fun _ _ => .cons (.objRef E (Or.inl rfl)) .nil, hS⟩
            · refine .inr ⟨.ok [H.Val.int 256 ((st.word (.ptr blk o) + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
              · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff', hin]
              · exact ⟨fun _ _ => .cons (.objRef E (Or.inr ⟨blk, (o + off) % 2 ^ 256,
                  (st.word (.ptr blk o) + off) % 2 ^ 256, rfl, rfl, Nat.mod_lt _ (by positivity)⟩)) .nil, hS⟩
          | int bits n =>
            simp only [IRes.ok.injEq] at hi
            obtain ⟨rfl, rfl⟩ := hi
            refine .inr ⟨.ok [H.Val.int 256 ((n + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
            · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff']
            · exact ⟨fun _ _ => .cons (.objRef E (Or.inl rfl)) .nil, hS⟩
          | agg fs => simp [H.Val.isScalar] at hvbs
          | cref t g p => simp [H.Val.isScalar] at hvbs
        · simp only [IRes.ok.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          refine .inr ⟨.ok [H.Val.int 256 ((w0 + off) % 2 ^ 256)] st, .ok ?_, ?_⟩
          · simp [H.stepInst, hvb, hvi, hvbs, hvis, hoff']
          · exact ⟨fun _ _ => .cons (.objRef E (Or.inr ⟨b0, (o0 + off) % 2 ^ 256, (w0 + off) % 2 ^ 256, rfl, rfl,
              Nat.mod_lt _ (by positivity)⟩)) .nil, hS⟩
      · simp at hi
    · simp at hi
  | exit hi =>
    rcases stepInst_gep_cases c' I env' st' (.ptr (lowerTyE em (.array e len))) base' [.imm 64 0, idx'] with
      ⟨vs, h2⟩ | ⟨w, h2⟩ <;> simp [h2] at hi
  | ub hi =>
    rcases stepInst_gep_cases c' I env' st' (.ptr (lowerTyE em (.array e len))) base' [.imm 64 0, idx'] with
      ⟨vs, h2⟩ | ⟨w, h2⟩ <;> simp [h2] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

/-! ## The narrow index -/

theorem wrap_of_lt' {n bits : Nat} (h : n < 2 ^ bits) : wrap bits n = n := by
  have : (n : Int) < 2 ^ bits := by exact_mod_cast h
  simp [wrap, Int.emod_eq_of_lt (by positivity) this]

theorem stepInst_cast_zext (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) {idx : Operand}
    {n w : Nat} (hv : H.evalOp env idx = some (.int w n)) (hn : n < 2 ^ 256) :
    H.stepInst c I env st (.base (.cast .zext idx (.int 256))) = .ok [.int 256 n] st := by
  have h256 : Ty.value (.int 256) = true := by simp [Ty.value, widths]
  simp [H.stepInst, hv, H.Val.isScalar, castVal, h256, CastOp.eval, H.Val.bits, Ty.bits, H.State.word,
    H.Val.word, wrap_of_lt' hn]

theorem hstep_cast_zext {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {z : Nat} {idx : Operand}
    {n w : Nat} (hv : H.evalOp env idx = some (.int w n)) (hn : n < 2 ^ 256) {r : SRes H.Val H.State H.Outcome}
    (h : HStep c I env st ⟨[(z, .int 256)], .base (.cast .zext idx (.int 256))⟩ r) :
    r = .ok [.int 256 n] st := by
  have hi := stepInst_cast_zext c I env st hv hn
  cases h with
  | ok h' => simp only [] at h'; rw [hi] at h'; cases h'; rfl
  | exit h' => simp only [] at h'; rw [hi] at h'; cases h'
  | ub h' => simp only [] at h'; rw [hi] at h'; cases h'
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs

theorem VT.objRef_inv {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {U : Ty} {v' v : H.Val}
    (h : VT c' c em les (.objRef U) v' v) : RefRel v' v := by
  cases h with
  | objRef _ hh => exact hh
  | agg _ hF => simp [Ty.fieldTys] at hF

theorem VT.int_inv {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {n : Nat} {v' v : H.Val}
    (h : VT c' c em les (.int n) v' v) : v' = v := by
  cases h with
  | int => rfl
  | agg _ hF => simp [Ty.fieldTys] at hF

/-! ## The windows -/

theorem tier_dsts {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) :
    ∀ d ∈ s.dsts, tierTy c.structs tb.em tb.dead d.2 = true := by
  intro d hd
  have hD := decl_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd
  rw [T.hc]
  exact T.G.tier d.2 (by
    simp only [List.mem_append, List.mem_map]
    exact Or.inr ⟨(d.1, d.2), hD, rfl⟩)

theorem mapM_eval_exists {env : HEnv} :
    ∀ (os : List Operand), (∀ o ∈ os, ∃ v, H.evalOp env o = some v) → ∃ vs, os.mapM (H.evalOp env) = some vs
  | [], _ => ⟨[], rfl⟩
  | o :: os, h => by
    obtain ⟨v, hv⟩ := h o (List.mem_cons_self ..)
    obtain ⟨vs, hvs⟩ := mapM_eval_exists os fun o' ho' => h o' (List.mem_cons_of_mem _ ho')
    exact ⟨v :: vs, by simp [List.mapM_cons, hv, hvs]⟩

theorem win_alloc {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v : Nat} {T0 : Ty} {rest : List HStmt} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(v, .objRef T0)], .objAlloc T0⟩)
    (hsz : (H.sizeOf (mkCx tb f f').structs sizeFuel T0).isSome = true)
    (hl : liveTy (mkCx tb f f').structs (mkCx tb f f').em (mkCx tb f f').dead sizeFuel T0 = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env') (hff : st'.FragFit)
    (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env'
      (⟨[(v, .ptr ((mkCx tb f f').lt T0))], .base (.alloca ((mkCx tb f f').lt T0))⟩ :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(v, .objRef T0)], .objAlloc T0⟩] rest env st bo := by
  refine win_one T hb hr hs (by simp [HInst.isAlias, HInst.isFresh]) (tier_dsts T hb hs) hE hEF hff rfl
    (by intro g as h; cases h) (by intro ty o v h; cases h) hrun ?_
  have hl' : Ty.live c.structs tb.em tb.dead sizeFuel T0 = true := by
    rw [T.hc, ← liveTy_eq]; exact hl
  exact stepSim_alloc T.hT hl' (by rw [T.hc]; exact hsz) hS

theorem win_proj {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v : Nat} {R baseTy : Ty} {base : Operand} {idxs : List Operand} {rest : List HStmt}
    {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(v, .objRef R)], .objProj baseTy base idxs⟩)
    (hbt : (mkCx tb f f').opTy' base = some (.objRef baseTy)) (hi : idxs.any (mkCx tb f f').refOp = false)
    (hp : (mkCx tb f f').pathOk sizeFuel baseTy idxs = true)
    (hsz : (H.sizeOf (mkCx tb f f').structs sizeFuel baseTy).isSome = true)
    (hl : liveTy (mkCx tb f f').structs (mkCx tb f f').em (mkCx tb f f').dead sizeFuel baseTy = true)
    (hnf : (mkCx tb f f').noFold (HInst.objProj baseTy base idxs).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env'
      (⟨[(v, .ptr ((mkCx tb f f').lt R))], .gep (.ptr ((mkCx tb f f').lt baseTy)) ((mkCx tb f f').rn base)
        (.imm 64 0 :: idxs.map (mkCx tb f f').rn)⟩ :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(v, .objRef R)], .objProj baseTy base idxs⟩] rest
      env st bo := by
  have hag := mkCx_agrees T
  have hrel := stmt_ops_rel hag T.G.hP hb hr hs hnf hE hpi
  obtain ⟨vb, vb', hvb, hvb', -, hVb⟩ := hrel base (by simp [HInst.ops])
  have hRef := (hVb _ hbt).objRef_inv
  have hidx : ∀ o ∈ idxs, ∃ v, H.evalOp env o = some v := fun o ho => by
    obtain ⟨x, x', hx, -⟩ := hrel o (by simp [HInst.ops, ho]); exact ⟨x, hx⟩
  obtain ⟨is, hvi⟩ := mapM_eval_exists idxs hidx
  have hagi : ∀ o ∈ idxs, H.evalOp env' ((mkCx tb f f').rn o) = H.evalOp env o := fun o ho => by
    obtain ⟨x, x', hx, hx', h1, -⟩ := hrel o (by simp [HInst.ops, ho])
    have hr0 : (mkCx tb f f').refOp o = false := by simpa using (List.any_eq_false.mp hi) o ho
    rw [Cx.rn, hx', hx, h1 hr0]
  have hvi' : (idxs.map (mkCx tb f f').rn).mapM (H.evalOp env') = some is := by
    rw [mapM_agree _ _ _ idxs hagi]; exact hvi
  refine win_one T hb hr hs (by simp [HInst.isAlias, HInst.isFresh]) (tier_dsts T hb hs) hE hEF hff rfl
    (by intro g as h; cases h) (by intro ty o v h; cases h) hrun ?_
  have hl' : Ty.live c.structs tb.em tb.dead sizeFuel baseTy = true := by
    rw [T.hc, ← liveTy_eq]; exact hl
  exact stepSim_proj T.hT hag.structs hl' (by rw [T.hc]; exact hsz) hp hvb hvb' hRef hvi hvi' hS

theorem win_index {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v : Nat} {E e : Ty} {len : Nat} {base idx : Operand} {rest : List HStmt}
    {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩)
    (hbt : (mkCx tb f f').opTy' base = some (.objRef (.array e len)))
    (hw : (mkCx tb f f').opTy' idx = some (.int 256))
    (hsz : (H.sizeOf (mkCx tb f f').structs sizeFuel (.array e len)).isSome = true)
    (hl : liveTy (mkCx tb f f').structs (mkCx tb f f').em (mkCx tb f f').dead sizeFuel (.array e len) = true)
    (hnf : (mkCx tb f f').noFold (HInst.objIndex (.array e len) base idx).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env'
      (⟨[(v, .ptr ((mkCx tb f f').lt E))], .gep (.ptr ((mkCx tb f f').lt (.array e len)))
        ((mkCx tb f f').rn base) [.imm 64 0, (mkCx tb f f').rn idx]⟩ :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k
      [⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hrel := stmt_ops_rel hag T.G.hP hb hr hs hnf hE hpi
  obtain ⟨vb, vb', hvb, hvb', -, hVb⟩ := hrel base (by simp [HInst.ops])
  obtain ⟨vi, vi', hvi, hvi', -, hVi⟩ := hrel idx (by simp [HInst.ops])
  have hRef := (hVb _ hbt).objRef_inv
  have hvieq : vi' = vi := (hVi _ hw).int_inv
  subst hvieq
  refine win_one T hb hr hs (by simp [HInst.isAlias, HInst.isFresh]) (tier_dsts T hb hs) hE hEF hff rfl
    (by intro g as h; cases h) (by intro ty o v h; cases h) hrun ?_
  have hl' : Ty.live c.structs tb.em tb.dead sizeFuel (.array e len) = true := by
    rw [T.hc, ← liveTy_eq]; exact hl
  exact stepSim_index T.hT hl' (by rw [T.hc]; exact hsz) hvb hvb' hRef hvi hvi' rfl rfl hS

/-- A narrow `obj.index`: the output casts the index to a word and then indexes. -/
theorem win_indexNarrow {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v z w : Nat} {E e : Ty} {len : Nat} {base idx : Operand} {rest : List HStmt}
    {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩)
    (hbt : (mkCx tb f f').opTy' base = some (.objRef (.array e len)))
    (hw : (mkCx tb f f').opTy' idx = some (.int w)) (hw256 : w < 256) (hz : (mkCx tb f f').FreshP z)
    (hsz : (H.sizeOf (mkCx tb f f').structs sizeFuel (.array e len)).isSome = true)
    (hl : liveTy (mkCx tb f f').structs (mkCx tb f f').em (mkCx tb f f').dead sizeFuel (.array e len) = true)
    (hfit : ∀ vi, H.evalOp env idx = some vi → vi.fitsIn c.structs (.int w) = true)
    (hnf : (mkCx tb f f').noFold (HInst.objIndex (.array e len) base idx).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env'
      (⟨[(z, .int 256)], .base (.cast .zext ((mkCx tb f f').rn idx) (.int 256))⟩ ::
        ⟨[(v, .ptr ((mkCx tb f f').lt E))], .gep (.ptr ((mkCx tb f f').lt (.array e len)))
          ((mkCx tb f f').rn base) [.imm 64 0, .var z]⟩ :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k
      [⟨[(v, .objRef E)], .objIndex (.array e len) base idx⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hP := T.G.hP
  have hrel := stmt_ops_rel hag hP hb hr hs hnf hE hpi
  obtain ⟨vi, vi', hvi, hvi', -, hVi⟩ := hrel idx (by simp [HInst.ops])
  have hvieq : vi' = vi := (hVi _ hw).int_inv
  subst hvieq
  have hf := hfit vi' hvi
  obtain ⟨bits, n, rfl, hbits, hn⟩ : ∃ bits n, vi' = .int bits n ∧ bits = w ∧ n < 2 ^ w := by
    cases vi' with
    | int bits n =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
      exact ⟨bits, n, rfl, hf.1, hf.2⟩
    | ptr _ _ =>
      simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
      exact absurd hf.1 (by omega)
    | agg _ => simp [H.Val.fitsIn, Ty.fieldTys] at hf
    | cref _ _ _ => simp [H.Val.fitsIn] at hf
  subst hbits
  have hn256 : n < 2 ^ 256 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega))
  have hnk : ¬ ((HInst.objIndex (.array e len) base idx).isAlias = true ∨
      (HInst.objIndex (.array e len) base idx).isFresh = true) := by simp [HInst.isAlias, HInst.isFresh]
  rcases exec_cons_nocall (by intro g as h; cases h) hrun with ⟨vs₁, st₁', env₁', hst', hbind', hrest⟩ |
    ⟨x, hst', rfl⟩
  · have h1 := hstep_cast_zext hvi' hn256 hst'
    cases h1
    have hEF₁ := bindVals_envFit hbind' hEF
    obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbind'
    simp only [List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil] at hrest hEF₁
    have hE₁ := hE.fresh (by rw [← hag.decls]; exact hz.1) hz.2.2 (.int 256 n)
    obtain ⟨vb, vb', hvb, hvb', -, hVb⟩ := (stmt_ops_rel hag hP hb hr hs hnf hE₁ hpi) base (by simp [HInst.ops])
    have hRef := (hVb _ hbt).objRef_inv
    refine win_one T hb hr hs hnk (tier_dsts T hb hs) hE₁ hEF₁ hff rfl
      (by intro g as h; cases h) (by intro ty o v h; cases h) hrest ?_
    have hl' : Ty.live c.structs tb.em tb.dead sizeFuel (.array e len) = true := by
      rw [T.hc, ← liveTy_eq]; exact hl
    exact stepSim_index (vi' := .int 256 n) T.hT hl' (by rw [T.hc]; exact hsz) hvb hvb' hRef hvi
      (by simp [H.evalOp, insert_get]) rfl rfl hS
  · have h1 := hstep_cast_zext hvi' hn256 hst'
    cases h1

theorem not_folded_of_noFold {cx : Cx} {f : HFunc} {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum}
    (hag : cx.Agrees f c' c em les) {x : Nat} (hnf : cx.noFold [.var x] = true) : ¬ Folded f x := by
  intro hF
  have h1 : cx.foldIds.contains x = false := by simpa [Cx.noFold] using hnf
  have hF' : x ∈ foldIds f := hF
  rw [← hag.fold] at hF'
  have := List.contains_iff_mem.mpr hF'
  rw [h1] at this
  cases this

/-- A deleted `obj.materialize.stack`: the input's reference is the pointer the output has. -/
theorem win_mat {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {vR vO : Nat} {ty : Ty} {rest : List HStmt} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(vR, .ptr ty)], .objMaterializeStack ty (.var vO)⟩)
    (hd : (mkCx tb f f').decls.lookup vO = some (.objRef ty))
    (hren : (mkCx tb f f').ren.lookup vR = some (S11a.renId (mkCx tb f f').ren vO))
    (hnf : (mkCx tb f f').noFold (HInst.objMaterializeStack ty (.var vO)).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' rest st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(vR, .ptr ty)], .objMaterializeStack ty (.var vO)⟩]
      rest env st bo := by
  have hag := mkCx_agrees T
  have hP := T.G.hP
  have hD : f.Decl vO (.objRef ty) := decl_of_lookup (by rw [← hag.decls]; exact hd)
  obtain ⟨val, hval, hfit⟩ := stmt_uses hP hb hr hs hpi (.var vO)
    (by simp [H.HInst.args, H.HInst.skel, Inst.args])
  have hfit' := hfit vO (.objRef ty) rfl hD
  cases val with
  | int bb w => exact .inl ⟨.ub, Or.inl rfl, fun post => ExecBodyO.halt (.ub (by simp [H.stepInst, hval]))⟩
  | agg fs => simp [H.Val.fitsIn, Ty.fieldTys] at hfit'
  | cref t g p => simp [H.Val.fitsIn] at hfit'
  | ptr bb o =>
    have ho : o < 2 ^ 256 := by simpa [H.Val.fitsIn] using hfit'
    have hx : env[vO]? = some (.ptr bb o) := hval
    have hst : H.stepInst c I env st (.objMaterializeStack ty (.var vO)) = .ok [.ptr bb o] st := by
      simp [H.stepInst, hval, H.Val.isScalar]
    have hbind : H.bindVals c.structs env [(vR, .ptr ty)] [.ptr bb o] = some (env.insert vR (.ptr bb o)) := by
      refine Cfg.AdceH.bindVals_iff.mpr ⟨rfl, ?_, by simp⟩
      intro z hz
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hz
      subst hz
      simp only [H.Val.fitsIn, decide_eq_true_eq]
      exact ho
    have hE₁ := EnvT.alias (hPre_declUnique hP) hP T.G.renNodup hb hs (hsd := rfl) hren hD
      (ops_domAt hP hb hr hs (.var vO) (by simp [H.HInst.args, H.HInst.skel, Inst.args]) vO rfl)
      (not_folded_of_noFold hag (Cx.noFold_of_mem hnf (o := .var vO) (by simp [HInst.ops]))) hE hx
      (fun v' h => VT_objRef_ptr h)
    exact .inr (.inr ⟨env', env.insert vR (.ptr bb o), st, st', fun post o' hex => ExecBodyO.step (.ok hst) hbind hex,
      hE₁, hEF, hS, hff, hrun⟩)

/-! ## Loads -/

theorem Ty.value_lowerTyE {em : EnumMap} {ty : Ty} (h : Ty.value ty = true) : Ty.value (lowerTyE em ty) = true := by
  rcases Ty.value_cases h with ⟨n, rfl, hn⟩ | ⟨U, rfl⟩ <;> simpa [lowerTyE, Ty.value] using h

theorem objLoad_cases {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {env' env : HEnv} {st' st : H.State}
    {ty : Ty} {obj obj' : Operand} {x : H.Val} {n : Nat} (hl : Ty.live c.structs em dead sizeFuel ty = true)
    (hvt : Ty.vType c.structs sizeFuel ty = true) (hnr : hasRef c.structs sizeFuel ty = false)
    (hn : H.sizeOf c.structs sizeFuel ty = some n) (hpos : 0 < n)
    (hev : H.evalOp env obj = some x) (hev' : H.evalOp env' obj' = some x) (hsc : x.isScalar = true)
    (hS : StP st' st) (hff : st'.FragFit) {vals : List H.Val} {st₁ : H.State}
    (h : H.stepInst c' I env' st' (.base (.mload obj' (lowerTyE em ty))) = .ok vals st₁) :
    H.stepInst c I env st (.objLoad ty obj) = .ub ∨ ∃ v v', vals = [v'] ∧ st₁ = st' ∧
      H.stepInst c I env st (.objLoad ty obj) = .ok [v] st ∧ VT c' c em les ty v' v := by
  simp only [H.stepInst, hev, hev', hsc, if_true] at h ⊢
  by_cases hv : Ty.value ty = true
  · have hv' := Ty.value_lowerTyE (em := em) hv
    simp only [hv', hv, if_true, Ty.hType_value hv, Ty.sizeOf_value hv] at h ⊢
    rw [hS.range] at h
    rcases hr : st.range x 32 with _ | r
    · left; simp [hr]
    · cases r with
      | empty => exact absurd hr (State.range_ne_empty (by decide))
      | «at» b o =>
        simp only [hr] at h ⊢
        by_cases hw : (st.cellsAt b o 32).all MByte.written = true
        · simp only [hw, if_true, State.loadTy_value c.structs st b sizeFuel o hv]
          rcases hld : st.load b o ty with _ | v
          · left; simp
          · right
            have hld' : st'.load b o (lowerTyE em ty) = some v := by
              rcases Ty.value_cases hv with ⟨k, rfl, hk⟩ | ⟨U, rfl⟩
              · simpa [lowerTyE] using hS.load hld
              · rw [lowerTyE, load_ptr_irrel st' b o (lowerTyE em U) U]; exact hS.load hld
            simp only [hld', IRes.ok.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨v, v, rfl, rfl, by simp, ?_⟩
            rcases Ty.value_cases hv with ⟨k, rfl, hk⟩ | ⟨U, rfl⟩
            · exact .int k v
            · exact .ptr U v
        · left; simp [hw]
  · have hv'f : ¬ Ty.value (lowerTyE em ty) = true := by
      intro hh
      cases ty with
      | int k => exact hv (by simpa [lowerTyE] using hh)
      | ptr U => exact hv (by simp [Ty.value])
      | objRef U => simp [hasRef] at hnr
      | enum e => cases hle : em.lookup e <;> simp [lowerTyE, hle, Ty.value] at hh
      | _ => simp [lowerTyE, Ty.value] at hh
    have hn' : H.sizeOf c'.structs sizeFuel (lowerTyE em ty) = some n :=
      sizeOf_lowerTyE hT sizeFuel le_rfl ty n hl hn
    have hT' : Ty.hType c'.structs sizeFuel (lowerTyE em ty) = true := by
      by_contra hT'
      simp [hv'f, hT'] at h
    simp only [hv'f, hT', hn', hS.range, ↓reduceIte, ite_true, ite_false, Bool.false_eq_true] at h
    rcases hr : st.range x n with _ | r
    · left
      by_cases hH : Ty.hType c.structs sizeFuel ty = true <;> simp [hH, hvt, hn, hr]
    · cases r with
      | empty => exact absurd hr (State.range_ne_empty (by omega))
      | «at» b o =>
        try simp only [hr] at h
        by_cases hH : Ty.hType c.structs sizeFuel ty = true
        · simp only [hH, hn, hr, if_true]
          by_cases hw : (st.cellsAt b o n).all MByte.written = true
          · simp only [hw, if_true]
            rcases hld : State.loadTy c.structs st b sizeFuel o ty with _ | ⟨v, m⟩
            · left; simp
            · right
              have hV := (State.loadV_hType c.structs st b sizeFuel ty o n (v, m) hH hn).mpr ⟨hw, hld⟩
              have hm : m = n := State.loadV_size c.structs st b sizeFuel ty o v m n hV hn
              subst hm
              obtain ⟨v', hv'l, hrel⟩ := loadTy_of_loadV hT hS hff sizeFuel le_rfl ty o v m hl hvt hn hV
              simp only [hv'l, IRes.ok.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨v, v', rfl, rfl, by simp, hrel⟩
          · left; simp [hw]
        · simp only [hH, hvt, hn, hr, if_true, if_false]
          rcases hld : State.loadV c.structs st b sizeFuel o ty with _ | ⟨v, m⟩
          · left; simp
          · right
            have hm : m = n := State.loadV_size c.structs st b sizeFuel ty o v m n hld hn
            subst hm
            obtain ⟨v', hv'l, hrel⟩ := loadTy_of_loadV hT hS hff sizeFuel le_rfl ty o v m hl hvt hn hld
            simp only [hv'l, IRes.ok.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨v, v', rfl, rfl, by simp, hrel⟩

theorem objLoad_ub_back {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {env' env : HEnv} {st' st : H.State}
    {ty : Ty} {obj obj' : Operand} {x : H.Val} {n : Nat} (hl : Ty.live c.structs em dead sizeFuel ty = true)
    (hvt : Ty.vType c.structs sizeFuel ty = true) (hnr : hasRef c.structs sizeFuel ty = false)
    (hn : H.sizeOf c.structs sizeFuel ty = some n) (hpos : 0 < n)
    (hev : H.evalOp env obj = some x) (hev' : H.evalOp env' obj' = some x) (hsc : x.isScalar = true)
    (hS : StP st' st) (hff : st'.FragFit)
    (h : H.stepInst c' I env' st' (.base (.mload obj' (lowerTyE em ty))) = .ub) :
    H.stepInst c I env st (.objLoad ty obj) = .ub := by
  simp only [H.stepInst, hev, hev', hsc, if_true] at h ⊢
  by_cases hv : Ty.value ty = true
  · have hv' := Ty.value_lowerTyE (em := em) hv
    simp only [hv', hv, if_true, Ty.hType_value hv, Ty.sizeOf_value hv, hS.range] at h ⊢
    rcases hr : st.range x 32 with _ | r
    · simp
    · cases r with
      | empty => exact absurd hr (State.range_ne_empty (by decide))
      | «at» b o =>
        try simp only [hr] at h ⊢
        by_cases hw : (st.cellsAt b o 32).all MByte.written = true
        · simp only [hw, if_true, State.loadTy_value c.structs st b sizeFuel o hv]
          rcases hld : st.load b o ty with _ | v
          · simp
          · have hld' : st'.load b o (lowerTyE em ty) = some v := by
              rcases Ty.value_cases hv with ⟨k, rfl, hk⟩ | ⟨U, rfl⟩
              · simpa [lowerTyE] using hS.load hld
              · rw [lowerTyE, load_ptr_irrel st' b o (lowerTyE em U) U]; exact hS.load hld
            simp [hld'] at h
        · simp [hw]
  · have hv'f : ¬ Ty.value (lowerTyE em ty) = true := by
      intro hh
      cases ty with
      | int k => exact hv (by simpa [lowerTyE] using hh)
      | ptr U => exact hv (by simp [Ty.value])
      | objRef U => simp [hasRef] at hnr
      | enum e => cases hle : em.lookup e <;> simp [lowerTyE, hle, Ty.value] at hh
      | _ => simp [lowerTyE, Ty.value] at hh
    have hn' : H.sizeOf c'.structs sizeFuel (lowerTyE em ty) = some n :=
      sizeOf_lowerTyE hT sizeFuel le_rfl ty n hl hn
    have hT' : Ty.hType c'.structs sizeFuel (lowerTyE em ty) = true := by
      by_contra hT'
      simp [hv'f, hT'] at h
    simp only [hv'f, hT', hn', hS.range, ↓reduceIte, ite_true, ite_false, Bool.false_eq_true] at h
    rcases hr : st.range x n with _ | r
    · by_cases hH : Ty.hType c.structs sizeFuel ty = true <;> simp [hH, hvt, hn, hr]
    · cases r with
      | empty => exact absurd hr (State.range_ne_empty (by omega))
      | «at» b o =>
        try simp only [hr] at h
        by_cases hH : Ty.hType c.structs sizeFuel ty = true
        · simp only [hH, hn, hr, if_true]
          by_cases hw : (st.cellsAt b o n).all MByte.written = true
          · simp only [hw, if_true]
            rcases hld : State.loadTy c.structs st b sizeFuel o ty with _ | ⟨v, m⟩
            · simp
            · exfalso
              have hV := (State.loadV_hType c.structs st b sizeFuel ty o n (v, m) hH hn).mpr ⟨hw, hld⟩
              have hm : m = n := State.loadV_size c.structs st b sizeFuel ty o v m n hV hn
              subst hm
              obtain ⟨v', hv'l, -⟩ := loadTy_of_loadV hT hS hff sizeFuel le_rfl ty o v m hl hvt hn hV
              simp [hv'l] at h
          · simp [hw]
        · simp only [hH, hvt, hn, hr, if_true, if_false]
          rcases hld : State.loadV c.structs st b sizeFuel o ty with _ | ⟨v, m⟩
          · simp
          · exfalso
            have hm : m = n := State.loadV_size c.structs st b sizeFuel ty o v m n hld hn
            subst hm
            obtain ⟨v', hv'l, -⟩ := loadTy_of_loadV hT hS hff sizeFuel le_rfl ty o v m hl hvt hn hld
            simp [hv'l] at h

theorem range_int_none (st : H.State) {b w n : Nat} (hn : 0 < n) : st.range (.int b w) n = none := by
  unfold State.range
  rw [if_neg (by omega)]

/-- `obj.load` against `mload` of the lowered type. -/
theorem stepSim_load {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {env' env : HEnv} {st' st : H.State}
    {v : Nat} {ty : Ty} {obj obj' : Operand} {vo vo' : H.Val} {n : Nat}
    (hl : Ty.live c.structs em dead sizeFuel ty = true) (hvt : Ty.vType c.structs sizeFuel ty = true)
    (hnr : hasRef c.structs sizeFuel ty = false) (hn : H.sizeOf c.structs sizeFuel ty = some n) (hpos : 0 < n)
    (hvo : H.evalOp env obj = some vo) (hvo' : H.evalOp env' obj' = some vo') (hsc : vo.isScalar = true)
    (hrel : RefRel vo' vo) (hS : StP st' st) (hff : st'.FragFit) :
    StepSim c' c em les I env' env st' st ⟨[(v, ty)], .objLoad ty obj⟩
      ⟨[(v, lowerTyE em ty)], .base (.mload obj' (lowerTyE em ty))⟩ := by
  intro r' h
  rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
  · cases h with
    | ok hi =>
      rcases objLoad_cases hT hl hvt hnr hn hpos hvo hvo' hsc hS hff hi with hub | ⟨v0, v', rfl, rfl, hok, hVT⟩
      · exact .inl ⟨.ub, Or.inl rfl, .ub hub⟩
      · exact .inr ⟨.ok [v0] st, .ok hok, fun _ _ => .cons hVT .nil, hS⟩
    | exit hi => exact (mload_not_exit hi).elim
    | ub hi => exact .inl ⟨.ub, Or.inl rfl, .ub (objLoad_ub_back hT hl hvt hnr hn hpos hvo hvo' hsc hS hff hi)⟩
    | alloca hs => cases hs
    | objAlloc hs => cases hs
    | malloc hs => cases hs
    | exhausted hs => cases hs
  · refine .inl ⟨.ub, Or.inl rfl, .ub ?_⟩
    have hT' : Ty.hType c.structs sizeFuel ty = true ∨ Ty.vType c.structs sizeFuel ty = true := Or.inr hvt
    by_cases hH : Ty.hType c.structs sizeFuel ty = true
    · simp [H.stepInst, hvo, hH, hn, range_int_none st hpos, H.Val.isScalar]
    · simp [H.stepInst, hvo, hH, hvt, hn, range_int_none st hpos, H.Val.isScalar]

/-- An operand declared as an object reference is bound to a scalar. -/
theorem ref_scalar {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {env : HEnv} (hpi : PointInv f c.structs b k env) {obj : Operand} {ty : Ty}
    (hobj : obj ∈ s.inst.args) (ho : (mkCx tb f f').opTy' obj = some (.objRef ty)) {vo : H.Val}
    (hvo : H.evalOp env obj = some vo) : vo.isScalar = true := by
  obtain ⟨val, hval, hfit⟩ := stmt_uses T.G.hP hb hr hs hpi obj hobj
  rw [hval] at hvo
  obtain rfl := Option.some.inj hvo
  cases obj with
  | imm n x => simp [Cx.opTy', opTy] at ho
  | var x =>
    have hlk : f.decls.lookup x = some (.objRef ty) := by
      have := (mkCx_agrees T).decls
      simpa [Cx.opTy', opTy, this] using ho
    have hf := hfit x (.objRef ty) rfl (decl_of_lookup hlk)
    cases val <;> simp_all [H.Val.fitsIn, H.Val.isScalar, Ty.fieldTys]

theorem win_load {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v : Nat} {ty : Ty} {obj : Operand} {rest : List HStmt} {env' env : HEnv}
    {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some ⟨[(v, ty)], .objLoad ty obj⟩)
    (ho : (mkCx tb f f').opTy' obj = some (.objRef ty)) (hc : hasRef (mkCx tb f f').structs sizeFuel ty = false)
    (hvt : Ty.vType (mkCx tb f f').structs sizeFuel ty = true) (hsp : (mkCx tb f f').sizePos ty = true)
    (hnf : (mkCx tb f f').noFold (HInst.objLoad ty obj).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env'
      (⟨[(v, (mkCx tb f f').lt ty)], .base (.mload ((mkCx tb f f').rn obj) ((mkCx tb f f').lt ty))⟩ :: rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(v, ty)], .objLoad ty obj⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hrel := stmt_ops_rel hag T.G.hP hb hr hs hnf hE hpi
  obtain ⟨vo, vo', hvo, hvo', -, hVo⟩ := hrel obj (by simp [HInst.ops])
  have hRef := (hVo _ ho).objRef_inv
  have hsc := ref_scalar T hb hr hs hpi (by simp [H.HInst.args, H.HInst.skel, Inst.args]) ho hvo
  have hlive : Ty.live c.structs tb.em tb.dead sizeFuel ty = true :=
    live_of_tierTy (tier_dsts T hb hs (v, ty) (by simp))
  obtain ⟨n, hn, hpos⟩ : ∃ n, H.sizeOf (mkCx tb f f').structs sizeFuel ty = some n ∧ 0 < n := by
    unfold Cx.sizePos at hsp
    cases hh : H.sizeOf (mkCx tb f f').structs sizeFuel ty with
    | none => simp [hh] at hsp
    | some n => exact ⟨n, rfl, by simpa [hh] using hsp⟩
  refine win_one T hb hr hs (by simp [HInst.isAlias, HInst.isFresh]) (tier_dsts T hb hs) hE hEF hff rfl
    (by intro g as h; cases h) (by intro ty o v h; cases h) hrun ?_
  exact stepSim_load T.hT hlive (by rw [T.hc]; exact hvt) (by rw [T.hc]; exact hc) (by rw [T.hc]; exact hn) hpos
    hvo hvo' hsc hRef hS hff

/-! ## Stores -/

theorem plain_of_hType (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty), Ty.hType structs fuel T = true → hasRef structs fuel T = false →
      Ty.plain structs fuel T = true
  | _, .int _, _, _ | _, .ptr _, _, _ => by simp [Ty.plain]
  | _, .objRef _, _, h => by simp [hasRef] at h
  | 0, .array _ _, h, _ | 0, .struct _, h, _ | 0, .unit, h, _ | 0, .constRef _, h, _ | 0, .enum _, h, _ => by
    simp [Ty.hType] at h
  | f + 1, .unit, h, _ | f + 1, .constRef _, h, _ | f + 1, .enum _, h, _ => by simp [Ty.hType] at h
  | f + 1, .array e _, h, hr => by
    simp only [Ty.hType] at h
    simp only [hasRef] at hr
    simpa [Ty.plain] using plain_of_hType structs f e h hr
  | f + 1, .struct nm, h, hr => by
    cases hlk : structs.lookup nm with
    | none => simp [Ty.hType, hlk] at h
    | some fs =>
      simp only [Ty.hType, hlk, List.all_eq_true] at h
      simp only [hasRef, hlk, List.any_eq_false] at hr
      simp only [Ty.plain, hlk, Option.getD_some, List.all_eq_true]
      exact fun t ht => plain_of_hType structs f t (h t ht) (by simpa using hr t ht)

theorem mstore_not_exit {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {ty : Ty} {obj val : Operand}
    {e : Exit World} (h : H.stepInst c I env st (.base (.mstore obj val ty)) = .exit e) : False := by
  simp only [H.stepInst] at h
  (repeat' split at h) <;> simp at h

/-- What `obj.store` of a related value at a plain type does. -/
theorem objStore_eq {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {ty : Ty} {obj val : Operand}
    {x y : H.Val} {n : Nat} (hh : Ty.hType c.structs sizeFuel ty = true) (hfy : y.fitsIn c.structs ty = true)
    (hn : H.sizeOf c.structs sizeFuel ty = some n) (hev : H.evalOp env obj = some x)
    (hvy : H.evalOp env val = some y) (hsc : x.isScalar = true) :
    H.stepInst c I env st (.objStore ty obj val) =
      match st.range x n with
      | some r => .ok [] (st.write r y.cells)
      | none => .ub := by
  simp [H.stepInst, hev, hvy, hsc, hh, hfy, hn] <;> rfl

/-- What `mstore` of the lowered type does, if it does not get stuck. -/
theorem mstore_eq {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {env' : HEnv} {st' : H.State} {ty : Ty}
    {obj' val' : Operand} {x y : H.Val} {n : Nat} (hl : Ty.live c.structs em dead sizeFuel ty = true)
    (hh : Ty.hType c.structs sizeFuel ty = true) (hnr : hasRef c.structs sizeFuel ty = false)
    (hfy : y.fitsIn c.structs ty = true) (hn : H.sizeOf c.structs sizeFuel ty = some n)
    (hev' : H.evalOp env' obj' = some x) (hvy' : H.evalOp env' val' = some y) (hsc : x.isScalar = true)
    (hns : ∀ w, H.stepInst c' I env' st' (.base (.mstore obj' val' (lowerTyE em ty))) ≠ .stuck w) :
    H.stepInst c' I env' st' (.base (.mstore obj' val' (lowerTyE em ty))) =
      match st'.range x n with
      | some r => .ok [] (st'.write r y.cells)
      | none => .ub := by
  have hpl := plain_of_hType c.structs sizeFuel ty hh hnr
  have hef := Ty.enumFree_of_plain c.structs sizeFuel ty hpl
  have hfy' : y.fitsIn c'.structs (lowerTyE em ty) = true := by
    rw [fitsIn_lowerTyE hT sizeFuel ty y hl hef]; exact hfy
  have hn' : H.sizeOf c'.structs sizeFuel (lowerTyE em ty) = some n :=
    sizeOf_lowerTyE hT sizeFuel le_rfl ty n hl hn
  by_cases hv : Ty.value ty = true
  · have hv' := Ty.value_lowerTyE (em := em) hv
    have hfit : y.fits (lowerTyE em ty) = true := by
      rw [← Val.fitsIn_eq_fits_of_value hv']; exact hfy'
    have hn32 : n = 32 := by
      have := Ty.sizeOf_value (structs := c.structs) hv
      rw [this] at hn; exact (Option.some.inj hn).symm
    subst hn32
    simp [H.stepInst, hev', hvy', hsc, hv', hfit] <;> rfl
  · have hv'f : ¬ Ty.value (lowerTyE em ty) = true := by
      intro hh'
      cases ty with
      | int k => exact hv (by simpa [lowerTyE] using hh')
      | ptr U => exact hv (by simp [Ty.value])
      | objRef U => simp [hasRef] at hnr
      | enum e => cases hle : em.lookup e <;> simp [lowerTyE, hle, Ty.value] at hh'
      | _ => simp [lowerTyE, Ty.value] at hh'
    have hT' : Ty.hType c'.structs sizeFuel (lowerTyE em ty) = true := by
      by_contra hT'
      apply hns "a store of a type that is not a value, or of a value not of its type"
      simp [H.stepInst, hev', hvy', hsc, hv'f, hT']
    simp [H.stepInst, hev', hvy', hsc, hv'f, hT', hfy', hn'] <;> rfl

/-- `obj.store` against `mstore` of the lowered type, at a type that holds no enum. -/
theorem stepSim_store {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {env' env : HEnv} {st' st : H.State}
    {ty : Ty} {obj obj' val val' : Operand} {vo vo' y y' : H.Val} {n : Nat}
    (hl : Ty.live c.structs em dead sizeFuel ty = true) (hh : Ty.hType c.structs sizeFuel ty = true)
    (hnr : hasRef c.structs sizeFuel ty = false) (hfy : y.fitsIn c.structs ty = true)
    (hn : H.sizeOf c.structs sizeFuel ty = some n) (hpos : 0 < n) (hvo : H.evalOp env obj = some vo)
    (hvo' : H.evalOp env' obj' = some vo') (hsc : vo.isScalar = true) (hrel : RefRel vo' vo)
    (hvy : H.evalOp env val = some y) (hvy' : H.evalOp env' val' = some y') (hVy : VT c' c em les ty y' y)
    (hS : StP st' st) :
    StepSim c' c em les I env' env st' st ⟨[], .objStore ty obj val⟩
      ⟨[], .base (.mstore obj' val' (lowerTyE em ty))⟩ := by
  intro r' h
  have hpl := plain_of_hType c.structs sizeFuel ty hh hnr
  obtain rfl : y' = y := VT_eq_of_plain sizeFuel ty y' y hpl hVy
  rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
  · have hI := objStore_eq (I := I) (env := env) (st := st) (obj := obj) (val := val) hh hfy hn hvo hvy hsc
    cases h with
    | ok hi =>
      have hO := mstore_eq hT hl hh hnr hfy hn hvo' hvy' hsc (I := I) (st' := st') (fun w hw => by rw [hw] at hi; cases hi)
      rw [hO, hS.range] at hi
      rcases hr : st.range vo' n with _ | r
      · simp [hr] at hi
      · simp only [hr, IRes.ok.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact .inr ⟨.ok [] (st.write r y'.cells), .ok (by rw [hI, hr]), fun _ _ => .nil, hS.write_cells r y'⟩
    | exit hi => exact (mstore_not_exit hi).elim
    | ub hi =>
      have hO := mstore_eq hT hl hh hnr hfy hn hvo' hvy' hsc (I := I) (st' := st') (fun w hw => by rw [hw] at hi; cases hi)
      rw [hO, hS.range] at hi
      rcases hr : st.range vo' n with _ | r
      · exact .inl ⟨.ub, Or.inl rfl, .ub (by rw [hI, hr])⟩
      · simp [hr] at hi
    | alloca hs => cases hs
    | objAlloc hs => cases hs
    | malloc hs => cases hs
    | exhausted hs => cases hs
  · exact .inl ⟨.ub, Or.inl rfl, .ub (by
      rw [objStore_eq (I := I) (env := env) (st := st) (obj := obj) (val := val) hh hfy hn hvo hvy hsc,
        range_int_none st hpos])⟩

/-- What `obj.store` at a type that holds an enum does. -/
theorem objStoreV_eq {c : H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : H.State} {ty : Ty} {obj val : Operand}
    {x y : H.Val} {n : Nat} {cs : List H.MByte} (hnh : Ty.hType c.structs sizeFuel ty = false)
    (hvt : Ty.vType c.structs sizeFuel ty = true) (hfy : y.fitsIn c.structs ty = true)
    (hn : H.sizeOf c.structs sizeFuel ty = some n) (hcs : H.Val.cellsOf c.structs sizeFuel ty y = some cs)
    (hev : H.evalOp env obj = some x) (hvy : H.evalOp env val = some y) (hsc : x.isScalar = true) :
    H.stepInst c I env st (.objStoreV ty obj val) =
      match st.range x n with
      | some r => .ok [] (st.write r cs)
      | none => .ub := by
  simp [H.stepInst, hev, hvy, hsc, hnh, hvt, hfy, hn, hcs] <;> rfl

/-- What `mstore` of the lowered type of an enum-holding type does, if it does not get stuck. -/
theorem mstoreV_eq {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {env' : HEnv} {st' : H.State} {ty : Ty}
    {obj' val' : Operand} {x y' : H.Val} {n : Nat} (hl : Ty.live c.structs em dead sizeFuel ty = true)
    (hnh : Ty.hType c.structs sizeFuel ty = false) (hnr : hasRef c.structs sizeFuel ty = false)
    (hn : H.sizeOf c.structs sizeFuel ty = some n) (hev' : H.evalOp env' obj' = some x)
    (hvy' : H.evalOp env' val' = some y') (hsc : x.isScalar = true)
    (hns : ∀ w, H.stepInst c' I env' st' (.base (.mstore obj' val' (lowerTyE em ty))) ≠ .stuck w) :
    y'.fitsIn c'.structs (lowerTyE em ty) = true ∧
      H.stepInst c' I env' st' (.base (.mstore obj' val' (lowerTyE em ty))) =
        match st'.range x n with
        | some r => .ok [] (st'.write r y'.cells)
        | none => .ub := by
  have hv : ¬ Ty.value ty = true := fun hv => by rw [Ty.hType_value hv] at hnh; cases hnh
  have hv'f : ¬ Ty.value (lowerTyE em ty) = true := by
    intro hh'
    cases ty with
    | int k => exact hv (by simpa [lowerTyE] using hh')
    | ptr U => exact hv (by simp [Ty.value])
    | objRef U => simp [hasRef] at hnr
    | enum e => cases hle : em.lookup e <;> simp [lowerTyE, hle, Ty.value] at hh'
    | _ => simp [lowerTyE, Ty.value] at hh'
  have hn' : H.sizeOf c'.structs sizeFuel (lowerTyE em ty) = some n :=
    sizeOf_lowerTyE hT sizeFuel le_rfl ty n hl hn
  have hT' : Ty.hType c'.structs sizeFuel (lowerTyE em ty) = true := by
    by_contra hT'
    apply hns "a store of a type that is not a value, or of a value not of its type"
    simp [H.stepInst, hev', hvy', hsc, hv'f, hT']
  have hfit : y'.fitsIn c'.structs (lowerTyE em ty) = true := by
    by_contra hfit
    apply hns "a store of a type that is not a value, or of a value not of its type"
    simp [H.stepInst, hev', hvy', hsc, hv'f, hT', hfit]
  refine ⟨hfit, ?_⟩
  simp [H.stepInst, hev', hvy', hsc, hv'f, hT', hfit, hn'] <;> rfl

/-- `obj.store` against `mstore` of the lowered type, at a type that holds an enum. -/
theorem stepSim_storeV {c' c : H.Ctx} {em : EnumMap} {dead : List String} {les : List LoweredEnum}
    (hT : TableOk c.structs c'.structs em dead les) {I : ExecutionEnv} {env' env : HEnv} {st' st : H.State}
    {ty : Ty} {obj obj' val val' : Operand} {vo vo' y y' : H.Val} {n : Nat}
    (hl : Ty.live c.structs em dead sizeFuel ty = true) (hvt : Ty.vType c.structs sizeFuel ty = true)
    (hnh : Ty.hType c.structs sizeFuel ty = false) (hnr : hasRef c.structs sizeFuel ty = false)
    (hfy : y.fitsIn c.structs ty = true) (hn : H.sizeOf c.structs sizeFuel ty = some n) (hpos : 0 < n)
    (hvo : H.evalOp env obj = some vo) (hvo' : H.evalOp env' obj' = some vo') (hsc : vo.isScalar = true)
    (hrel : RefRel vo' vo) (hvy : H.evalOp env val = some y) (hvy' : H.evalOp env' val' = some y')
    (hVy : VT c' c em les ty y' y) (hS : StP st' st) :
    StepSim c' c em les I env' env st' st ⟨[], .objStoreV ty obj val⟩
      ⟨[], .base (.mstore obj' val' (lowerTyE em ty))⟩ := by
  intro r' h
  obtain ⟨cs, hcs, -⟩ := H.Val.cellsOf_length c.structs sizeFuel ty y n hvt hn hfy
  rcases hrel with rfl | ⟨b0, o0, w0, rfl, rfl, hw0⟩
  · have hI := objStoreV_eq (I := I) (env := env) (st := st) (obj := obj) (val := val) hnh hvt hfy hn hcs hvo hvy hsc
    cases h with
    | ok hi =>
      obtain ⟨hfit', hO⟩ := mstoreV_eq hT hl hnh hnr hn hvo' hvy' hsc (I := I) (st' := st')
        (fun w hw => by rw [hw] at hi; cases hi)
      rw [hO, hS.range] at hi
      rcases hr : st.range vo' n with _ | r
      · simp [hr] at hi
      · simp only [hr, IRes.ok.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        have hrefine := cellsOf_poison_refines hT sizeFuel le_rfl ty y' y cs hl (by simp [Ty.refFree, hnr]) hvt hVy
          hfy hfit' hcs
        exact .inr ⟨.ok [] (st.write r cs), .ok (by rw [hI, hr]), fun _ _ => .nil,
          hS.write r hrefine (cells_ne_poison y')⟩
    | exit hi => exact (mstore_not_exit hi).elim
    | ub hi =>
      obtain ⟨hfit', hO⟩ := mstoreV_eq hT hl hnh hnr hn hvo' hvy' hsc (I := I) (st' := st')
        (fun w hw => by rw [hw] at hi; cases hi)
      rw [hO, hS.range] at hi
      rcases hr : st.range vo' n with _ | r
      · exact .inl ⟨.ub, Or.inl rfl, .ub (by rw [hI, hr])⟩
      · simp [hr] at hi
    | alloca hs => cases hs
    | objAlloc hs => cases hs
    | malloc hs => cases hs
    | exhausted hs => cases hs
  · exact .inl ⟨.ub, Or.inl rfl, .ub (by
      rw [objStoreV_eq (I := I) (env := env) (st := st) (obj := obj) (val := val) hnh hvt hfy hn hcs hvo hvy hsc,
        range_int_none st hpos])⟩

/-- The declared type of an operand the statement reads is live. -/
theorem live_of_operand {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {o : Operand}
    {ty : Ty} (hv : (mkCx tb f f').opTy' o = some ty) : Ty.live c.structs tb.em tb.dead sizeFuel ty = true := by
  cases o with
  | imm n x =>
    simp only [Cx.opTy', opTy, Option.some.injEq] at hv
    subst hv
    simp [Ty.live]
  | var x =>
    have hlk : f.decls.lookup x = some ty := by
      have := (mkCx_agrees T).decls
      simpa [Cx.opTy', opTy, this] using hv
    have hD := decl_of_lookup hlk
    rw [T.hc]
    exact live_of_tierTy (T.G.tier ty (by
      simp only [List.mem_append, List.mem_map]
      exact Or.inr ⟨(x, ty), hD, rfl⟩))

theorem win_store {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {ty : Ty} {obj val : Operand} {rest : List HStmt} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[], .objStore ty obj val⟩)
    (ho : (mkCx tb f f').opTy' obj = some (.objRef ty)) (hv : (mkCx tb f f').opTy' val = some ty)
    (hc : hasRef (mkCx tb f f').structs sizeFuel ty = false) (hsp : (mkCx tb f f').sizePos ty = true)
    (hh : Ty.hType (mkCx tb f f').structs sizeFuel ty = true)
    (hfy : ∀ y, H.evalOp env val = some y → y.fitsIn c.structs ty = true)
    (hnf : (mkCx tb f f').noFold (HInst.objStore ty obj val).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env'
      (⟨[], .base (.mstore ((mkCx tb f f').rn obj) ((mkCx tb f f').rn val) ((mkCx tb f f').lt ty))⟩ :: rest) st'
      bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[], .objStore ty obj val⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hrel := stmt_ops_rel hag T.G.hP hb hr hs hnf hE hpi
  obtain ⟨vo, vo', hvo, hvo', -, hVo⟩ := hrel obj (by simp [HInst.ops])
  obtain ⟨vy, vy', hvy, hvy', -, hVy⟩ := hrel val (by simp [HInst.ops])
  have hRef := (hVo _ ho).objRef_inv
  have hsc := ref_scalar T hb hr hs hpi (by simp [H.HInst.args, H.HInst.skel, Inst.args]) ho hvo
  have hlive := live_of_operand T hv
  obtain ⟨n, hn, hpos⟩ : ∃ n, H.sizeOf (mkCx tb f f').structs sizeFuel ty = some n ∧ 0 < n := by
    unfold Cx.sizePos at hsp
    cases hh : H.sizeOf (mkCx tb f f').structs sizeFuel ty with
    | none => simp [hh] at hsp
    | some n => exact ⟨n, rfl, by simpa [hh] using hsp⟩
  refine win_one T hb hr hs (by simp [HInst.isAlias, HInst.isFresh]) (tier_dsts T hb hs) hE hEF hff rfl
    (by intro g as h; cases h) (by intro ty o v h; cases h) hrun ?_
  exact stepSim_store T.hT hlive (by rw [T.hc]; exact hh) (by rw [T.hc]; exact hc) (hfy vy hvy)
    (by rw [T.hc]; exact hn) hpos hvo hvo' hsc hRef hvy hvy' (hVy _ hv) hS

theorem win_storeV {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {ty : Ty} {obj val : Operand} {rest : List HStmt} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[], .objStoreV ty obj val⟩)
    (ho : (mkCx tb f f').opTy' obj = some (.objRef ty)) (hv : (mkCx tb f f').opTy' val = some ty)
    (hc : hasRef (mkCx tb f f').structs sizeFuel ty = false)
    (hvt : Ty.vType (mkCx tb f f').structs sizeFuel ty = true) (hsp : (mkCx tb f f').sizePos ty = true)
    (hnh : Ty.hType (mkCx tb f f').structs sizeFuel ty = false)
    (hfy : ∀ y, H.evalOp env val = some y → y.fitsIn c.structs ty = true)
    (hnf : (mkCx tb f f').noFold (HInst.objStoreV ty obj val).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env'
      (⟨[], .base (.mstore ((mkCx tb f f').rn obj) ((mkCx tb f f').rn val) ((mkCx tb f f').lt ty))⟩ :: rest) st'
      bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[], .objStoreV ty obj val⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hrel := stmt_ops_rel hag T.G.hP hb hr hs hnf hE hpi
  obtain ⟨vo, vo', hvo, hvo', -, hVo⟩ := hrel obj (by simp [HInst.ops])
  obtain ⟨vy, vy', hvy, hvy', -, hVy⟩ := hrel val (by simp [HInst.ops])
  have hRef := (hVo _ ho).objRef_inv
  have hsc := ref_scalar T hb hr hs hpi (by simp [H.HInst.args, H.HInst.skel, Inst.args]) ho hvo
  have hlive := live_of_operand T hv
  obtain ⟨n, hn, hpos⟩ : ∃ n, H.sizeOf (mkCx tb f f').structs sizeFuel ty = some n ∧ 0 < n := by
    unfold Cx.sizePos at hsp
    cases hh : H.sizeOf (mkCx tb f f').structs sizeFuel ty with
    | none => simp [hh] at hsp
    | some n => exact ⟨n, rfl, by simpa [hh] using hsp⟩
  refine win_one T hb hr hs (by simp [HInst.isAlias, HInst.isFresh]) (tier_dsts T hb hs) hE hEF hff rfl
    (by intro g as h; cases h) (by intro ty o v h; cases h) hrun ?_
  exact stepSim_storeV T.hT hlive (by rw [T.hc]; exact hvt) (by rw [T.hc]; exact hnh) (by rw [T.hc]; exact hc)
    (hfy vy hvy) (by rw [T.hc]; exact hn) hpos hvo hvo' hsc hRef hvy hvy' (hVy _ hv) hS

/-! ## The windows, by the statement they match -/

theorem imm_of_stmt {f : HFunc} (h : immOk f = true) {blk : HBlock} (hb : blk ∈ f.blocks) {s : HStmt}
    (hs : s ∈ blk.body) {w n : Nat} (ho : Operand.imm w n ∈ s.inst.ops) : n < 2 ^ w := by
  simp only [immOk, List.all_eq_true, Bool.and_eq_true] at h
  have h1 := (h blk hb).1.2 s hs
  have := h1 _ ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.2

/-- An operand a statement reads, of a declared type, is bound to a value that fits it. -/
theorem fits_operand {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {env : HEnv} (hpi : PointInv f c.structs b k env) {o : Operand}
    (ho : o ∈ s.inst.ops) {ty : Ty} (hty : (mkCx tb f f').opTy' o = some ty) {y : H.Val}
    (hy : H.evalOp env o = some y) : y.fitsIn c.structs ty = true := by
  have ho' : o ∈ s.inst.args := by rw [← MemLeg.HInst.ops_eq_args]; exact ho
  cases o with
  | imm w n =>
    simp only [Cx.opTy', opTy, Option.some.injEq] at hty
    subst hty
    simp only [H.evalOp, Option.some.injEq] at hy
    subst hy
    have := imm_of_stmt T.G.imm (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) ho
    simp [H.Val.fitsIn, this]
  | var x =>
    obtain ⟨val, hval, hfit⟩ := stmt_uses T.G.hP hb hr hs hpi (.var x) ho'
    rw [hval] at hy
    obtain rfl := Option.some.inj hy
    have hlk : f.decls.lookup x = some ty := by
      have := (mkCx_agrees T).decls
      simpa [Cx.opTy', opTy, this] using hty
    exact hfit x ty rfl (decl_of_lookup hlk)

/-- The window of an `obj.alloc`. -/
theorem winSim_alloc {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} {out rest : List HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo)
    {dsts : List (Nat × Ty)} {T0 : Ty}
    (hs : blk.body[k]? = some ⟨dsts, .objAlloc T0⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .objAlloc T0⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.objAlloc T0).ops = true) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .objAlloc T0⟩] rest env st bo := by
  cases hw with
  | alloc hsz hl => exact win_alloc T hb hr hs hsz hl hE hEF hff hS hrun
  | plain hn _ => simp [HInst.isObj] at hn

/-- The window of an `obj.proj`. -/
theorem winSim_proj {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} {out rest : List HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo)
    {dsts : List (Nat × Ty)} {baseTy : Ty} {base : Operand} {idxs : List Operand}
    (hs : blk.body[k]? = some ⟨dsts, .objProj baseTy base idxs⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .objProj baseTy base idxs⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.objProj baseTy base idxs).ops = true) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .objProj baseTy base idxs⟩] rest env st bo := by
  cases hw with
  | proj hb' hi hm hp hsz hlv => exact win_proj T hb hr hs hb' hi hp hsz hlv hnf hE hEF hpi hff hS hrun
  | plain hn _ => simp [HInst.isObj] at hn

/-- The windows of an `obj.index`. -/
theorem winSim_index {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} {out rest : List HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo)
    {dsts : List (Nat × Ty)} {e : Ty} {len : Nat} {base idx : Operand}
    (hs : blk.body[k]? = some ⟨dsts, .objIndex (.array e len) base idx⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .objIndex (.array e len) base idx⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.objIndex (.array e len) base idx).ops = true) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .objIndex (.array e len) base idx⟩] rest env st bo := by
  cases hw with
  | index hb' hw' hsz hlv => exact win_index T hb hr hs hb' hw' hsz hlv hnf hE hEF hpi hff hS hrun
  | indexNarrow hb' hw' hw256 hi hz hsz hlv =>
    exact win_indexNarrow T hb hr hs hb' hw' hw256 hz hsz hlv
      (fun vi hvi => fits_operand T hb hr hs hpi (o := idx) (by simp [HInst.ops]) hw' hvi) hnf hE hEF hpi hff hS hrun
  | plain hn _ => simp [HInst.isObj] at hn

/-- The window of an `obj.load`. -/
theorem winSim_load {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} {out rest : List HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo)
    {dsts : List (Nat × Ty)} {ty : Ty} {obj : Operand}
    (hs : blk.body[k]? = some ⟨dsts, .objLoad ty obj⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .objLoad ty obj⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.objLoad ty obj).ops = true) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .objLoad ty obj⟩] rest env st bo := by
  cases hw with
  | load ho hc hvt hs' => exact win_load T hb hr hs ho hc hvt hs' hnf hE hEF hpi hff hS hrun
  | plain hn _ => simp [HInst.isObj] at hn

/-- The window of an `obj.store` at a type with no enum. -/
theorem winSim_store {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} {out rest : List HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo)
    {dsts : List (Nat × Ty)} {ty : Ty} {obj val : Operand}
    (hs : blk.body[k]? = some ⟨dsts, .objStore ty obj val⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .objStore ty obj val⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.objStore ty obj val).ops = true) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .objStore ty obj val⟩] rest env st bo := by
  cases hw with
  | store ho hv hc hs' hh =>
    exact win_store T hb hr hs ho hv hc hs' hh
      (fun y hy => fits_operand T hb hr hs hpi (o := val) (by simp [HInst.ops]) hv hy) hnf hE hEF hpi hff hS hrun
  | plain hn _ => simp [HInst.isObj] at hn

/-- The window of an `obj.store` at a type that holds an enum. -/
theorem winSim_storeV {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} {out rest : List HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo)
    {dsts : List (Nat × Ty)} {ty : Ty} {obj val : Operand}
    (hs : blk.body[k]? = some ⟨dsts, .objStoreV ty obj val⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .objStoreV ty obj val⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.objStoreV ty obj val).ops = true) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .objStoreV ty obj val⟩] rest env st bo := by
  cases hw with
  | storeV ho hv hc hvt hs' hnh =>
    exact win_storeV T hb hr hs ho hv hc hvt hs' hnh
      (fun y hy => fits_operand T hb hr hs hpi (o := val) (by simp [HInst.ops]) hv hy) hnf hE hEF hpi hff hS hrun
  | plain hn _ => simp [HInst.isObj] at hn

/-- The window of a deleted `obj.materialize.stack`. -/
theorem winSim_mat {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock} {env' env : HEnv} {st' st : H.State}
    {bo : (HLang c' I).BO} {out rest : List HStmt} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo)
    {dsts : List (Nat × Ty)} {ty : Ty} {o : Operand}
    (hs : blk.body[k]? = some ⟨dsts, .objMaterializeStack ty o⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .objMaterializeStack ty o⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.objMaterializeStack ty o).ops = true) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .objMaterializeStack ty o⟩] rest env st bo := by
  cases hw with
  | materialize hd hc hr' hch => exact win_mat T hb hr hs hd hr' hnf hE hEF hpi hff hS hrun
  | plain hn _ => simp [HInst.isObj] at hn

end Fe.Sonatina.Stage3.Place.ObjLower
