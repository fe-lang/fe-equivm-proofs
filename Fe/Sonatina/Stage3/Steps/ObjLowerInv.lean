import Fe.Sonatina.Stage3.Steps.ObjLowerTypes
import Fe.Sonatina.Stage3.Steps.ObjLowerFits
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Stage3.Steps.ExpandAbiBind

/-!
# The environments of the object lowering (`s3/s4d`, `s3/enumtier`)

`EnvT c' c em les f ren b k env' env` relates the output's environment `env'` to the input's `env` at the point
`(b, k)` of the input function `f`, by `VT c' c em les` (the value relation at the two contexts):

* `Env1`: a value the input has bound to a declared id that `ren` does not rename, and that is not the value of a
  folded `enum.make` (`Folded`: read only by the store the pass folds it into, so the output never binds it), is bound in
  the output to a value related at the declared type;
* `Env2`: for each entry `x ↦ y` of `ren` (the results of deleted `obj.materialize.stack`s and
  `enum.assert_variant_ref`s, named by their operand, and of the windows that end in a value of the output's, named by
  that value) whose definition is in scope at the point, `y` is bound in the output to a value related, at the type `x`
  is declared at, to the input's value of `x`.  The guard is the dominance of `x`: `y` can be rebound by a loop between
  the definition and a later iteration's, but then `x` is not in scope until it is defined again (`ren_noclobber`).

The ids the output defines and the input does not (the `zext` results, the results of the statements a window emits)
are no declared id, so `Env1` says nothing of them.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc ops_domAt domAt_trans stmtAt_of_hblock)

/-- The value `x` is the result of an `enum.make` directly followed by an `obj.store` of it, and read nowhere else:
    the pass folds the two into the stores of the variant's fields and tag, and the output never binds `x`. -/
def Folded (f : HFunc) (x : Nat) : Prop :=
  f.uses x = 1 ∧ ∃ (b k : Nat) (blk : HBlock) (s s₂ : HStmt) (E : String) (V : Nat) (args : List AggArg) (T : Ty)
      (o : Operand),
    f.block? b = some blk ∧ blk.body[k]? = some s ∧ blk.body[k + 1]? = some s₂ ∧ s.dsts.map (·.1) = [x] ∧
      s.inst = .enumMake E V args ∧ s₂.dsts = [] ∧ s₂.inst = .objStoreV T o (.var x)

section env

variable (c' c : H.Ctx) (em : EnumMap) (les : List LoweredEnum) (f : HFunc) (ren : List (Nat × Nat))

def Env1 (env' env : HEnv) : Prop :=
  ∀ x T v, f.Decl x T → ren.lookup x = none → ¬ Folded f x → env[x]? = some v →
    ∃ v', env'[x]? = some v' ∧ VT c' c em les T v' v

def Env2 (b k : Nat) (env' env : HEnv) : Prop :=
  ∀ p ∈ ren, ∀ T v, f.Decl p.1 T → DomAt f.skel f.dom b k p.1 → env[p.1]? = some v →
    ∃ v', env'[p.2]? = some v' ∧ VT c' c em les T v' v

structure EnvT (b k : Nat) (env' env : HEnv) : Prop where
  e1 : Env1 c' c em les f ren env' env
  e2 : Env2 c' c em les f ren b k env' env

variable {c' c em les f ren}

theorem Env1.empty : Env1 c' c em les f ren {} {} := fun _ _ _ _ _ _ h => by simp at h

theorem Env1.insert (hU : DeclUnique f) {env' env : HEnv} (h : Env1 c' c em les f ren env' env) {x : Nat} {T : Ty}
    {v' v : H.Val} (hd : f.Decl x T) (hr : ren.lookup x = none) (hv : VT c' c em les T v' v) :
    Env1 c' c em les f ren (env'.insert x v') (env.insert x v) := by
  intro y U w hdy hry hfy hw
  rw [insert_get] at hw ⊢
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl] at hw ⊢
    obtain rfl := Option.some.inj hw
    obtain rfl : T = U := hU x T U hd hdy
    exact ⟨v', rfl, hv⟩
  · rw [if_neg hxy] at hw ⊢
    exact h y U w hdy hry hfy hw

/-- A value bound only in the output, to an id the input does not declare. -/
theorem Env1.insert_fresh {env' env : HEnv} (h : Env1 c' c em les f ren env' env) {z : Nat}
    (hz : ∀ T, ¬ f.Decl z T) (v' : H.Val) : Env1 c' c em les f ren (env'.insert z v') env := by
  intro y U w hdy hry hfy hw
  obtain ⟨v'', h1, h2⟩ := h y U w hdy hry hfy hw
  refine ⟨v'', ?_, h2⟩
  rw [insert_get]
  have : z ≠ y := fun hzy => hz U (hzy ▸ hdy)
  rw [if_neg this]
  exact h1

/-- A value bound only in the input, the value of a folded `enum.make`. -/
theorem Env1.insert_folded {env' env : HEnv} (h : Env1 c' c em les f ren env' env) {x : Nat} (hx : Folded f x)
    (v : H.Val) : Env1 c' c em les f ren env' (env.insert x v) := by
  intro y U w hdy hry hfy hw
  rw [insert_get] at hw
  have hxy : x ≠ y := fun h' => hfy (h' ▸ hx)
  rw [if_neg hxy] at hw
  exact h y U w hdy hry hfy hw

theorem Env1.bind (hU : DeclUnique f) {ds : List (Nat × Ty)} {vs' vs : List H.Val}
    (hv : VTs c' c em les ds vs' vs) :
    ∀ {env' env : HEnv}, Env1 c' c em les f ren env' env → (∀ d ∈ ds, f.Decl d.1 d.2 ∧ ren.lookup d.1 = none) →
      Env1 c' c em les f ren (((ds.map (lowerDst em)).zip vs').foldl (fun e x => e.insert x.1.1 x.2) env')
        ((ds.zip vs).foldl (fun e x => e.insert x.1.1 x.2) env) := by
  induction hv with
  | nil => intro _ _ h _; exact h
  | @cons d ds v' v vs' vs hvt _ ih =>
    intro env' env h hd
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    exact ih (h.insert hU (hd d (List.mem_cons_self ..)).1 (hd d (List.mem_cons_self ..)).2 hvt)
      (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd'))

end env

theorem map_lowerDst_ids (em : EnumMap) (ds : List (Nat × Ty)) :
    (ds.map (lowerDst em)).map (·.1) = ds.map (·.1) := by
  simp [List.map_map, Function.comp_def, lowerDst]

/-! ## The entries of `ren` -/

/-- The instruction is deleted by the pass, its result named by its operand's. -/
def _root_.Fe.Sonatina.H.HInst.isAlias : HInst → Bool
  | .objMaterializeStack .. | .enumAssertVariantRef .. => true
  | _ => false

theorem entry_spec {s : HStmt} {out : List HStmt} {n extra : Nat} {q : Nat × Nat}
    (h : Cx.entry s out n extra = some q) :
    s.dsts.map (·.1) = [q.1] ∧ (s.inst.isAlias = true ∨ s.inst.isFresh = true) := by
  unfold Cx.entry at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    simp_all [HInst.isAlias]
  · simp only [Option.some.injEq] at h
    subst h
    simp_all [HInst.isAlias]
  · split at h
    · rename_i hc
      cases hl : Cx.lastDst out n with
      | none => simp [hl] at h
      | some z =>
        simp only [hl, Option.map_some, Option.some.injEq] at h
        subst h
        simp_all
    · simp at h
  · simp at h

theorem scan_keys (cx : Cx) : ∀ (fuel : Nat) (ss out : List HStmt) (acc : List (Nat × Nat)) (p : Nat × Nat),
    p ∈ cx.scan fuel ss out acc → p ∈ acc ∨
      ∃ s ∈ ss, s.dsts.map (·.1) = [p.1] ∧ (s.inst.isAlias = true ∨ s.inst.isFresh = true)
  | 0, _, _, acc, p, h => Or.inl (by simpa [Cx.scan] using h)
  | fuel + 1, [], _, acc, p, h => Or.inl (by simpa [Cx.scan] using h)
  | fuel + 1, s :: ss, out, acc, p, h => by
    simp only [Cx.scan] at h
    split at h
    · exact Or.inl h
    · rename_i e n _
      rcases scan_keys cx fuel (ss.drop e) (out.drop n) _ p h with h' | ⟨s', hs', hd, hk⟩
      · rcases List.mem_append.mp h' with h'' | h''
        · exact Or.inl h''
        · obtain ⟨hd, hk⟩ := entry_spec (Option.mem_toList.mp h'')
          exact Or.inr ⟨s, List.mem_cons_self .., hd, hk⟩
      · exact Or.inr ⟨s', List.mem_cons_of_mem _ (List.mem_of_mem_drop hs'), hd, hk⟩

theorem scanBlocks_keys (cx : Cx) : ∀ (bs : List (HBlock × HBlock)) (p : Nat × Nat), p ∈ cx.scanBlocks bs →
    ∃ q ∈ bs, ∃ s ∈ q.1.body, s.dsts.map (·.1) = [p.1] ∧ (s.inst.isAlias = true ∨ s.inst.isFresh = true)
  | [], p, h => by simp [Cx.scanBlocks] at h
  | (b, b') :: bs, p, h => by
    simp only [Cx.scanBlocks, List.mem_append] at h
    rcases h with h | h
    · rcases scan_keys cx _ b.body b'.body [] p h with h | ⟨s, hs, hd, hk⟩
      · simp at h
      · exact ⟨(b, b'), List.mem_cons_self .., s, hs, hd, hk⟩
    · obtain ⟨q, hq, r⟩ := scanBlocks_keys cx bs p h
      exact ⟨q, List.mem_cons_of_mem _ hq, r⟩

/-- What a window says of the entry of the result it consumes. -/
theorem Win.ren_spec {cx : Cx} {fresh : Nat → Prop} {s : HStmt} {out rest : List HStmt}
    (w : Win cx fresh s out rest) {k t : Nat} (hk : k ∈ s.dsts.map (·.1)) (hl : cx.ren.lookup k = some t)
    (hs : s.inst.isAlias = true ∨ s.inst.isFresh = true) :
    (∃ ty vO, s.inst = .objMaterializeStack ty (.var vO) ∧ cx.decls.lookup vO = some (.objRef ty) ∧
        t = S11a.renId cx.ren vO ∧ (cx.ren.lookup vO = none ∨ vO ∈ cx.fdefs)) ∨
    (∃ E vO V, s.inst = .enumAssertVariantRef E (.var vO) V ∧ cx.decls.lookup vO = some (.objRef (.enum E)) ∧
        t = S11a.renId cx.ren vO ∧ (cx.ren.lookup vO = none ∨ vO ∈ cx.fdefs)) ∨
    (s.inst.isFresh = true ∧ cx.decls.lookup t = none) := by
  cases w with
  | plain hn _ =>
    exfalso
    revert hn hs
    cases s.inst <;> simp [HInst.isObj, HInst.isAlias, HInst.isFresh]
  | @materialize ty vO vR out hd hc hr hch =>
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hr] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inl ⟨ty, vO, rfl, hd, rfl, hch⟩
  | @enumAssertVariantRef E vO vR V vss out hvs hV hl' hd hr hch =>
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hr] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inl ⟨E, vO, V, rfl, hd, rfl, hch⟩)
  | @enumMake E V args v le tys stmts rest hv ha hg =>
    obtain ⟨zs, z, -, -, -, -, hdz, hz⟩ := hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hz] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inr ⟨rfl, hdz⟩)
  | @enumTag a v E W le stmts rest ha hl' hg =>
    obtain ⟨zs, z, -, -, -, -, hdz, hz⟩ := hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hz] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inr ⟨rfl, hdz⟩)
  | @enumIsVariant a V v E vss le stmts rest ha hvs hV hl' hg =>
    obtain ⟨zs, z, -, -, -, -, hdz, hz⟩ := hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hz] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inr ⟨rfl, hdz⟩)
  | @enumExtract a V k' v F E le tys stmts rest ha hv hk' hw hg =>
    obtain ⟨zs, z, -, -, -, -, hdz, hz⟩ := hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hz] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inr ⟨rfl, hdz⟩)
  | @enumGetTag o v E W le stmts rest hl' ho hg =>
    obtain ⟨zs, z, -, -, -, -, hdz, hz⟩ := hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hz] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inr ⟨rfl, hdz⟩)
  | @enumProj E o V k' v F le tys stmts rest ho hv hk' hw hg =>
    obtain ⟨zs, z, -, -, -, -, hdz, hz⟩ := hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hz] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inr ⟨rfl, hdz⟩)
  | _ => simp [HInst.isAlias, HInst.isFresh] at hs

/-- The window of a statement of the body that has an entry of `ren` for a result. -/
theorem BodyOk.win_of_mem {cx : Cx} {fresh : Nat → Prop} {ss out : List HStmt} (h : BodyOk cx fresh ss out) :
    ∀ {s : HStmt}, s ∈ ss → ∀ {k : Nat}, k ∈ s.dsts.map (·.1) → ∀ {t : Nat}, cx.ren.lookup k = some t →
      ∃ out' rest', Win cx fresh s out' rest' := by
  induction h with
  | nil => intro s hs; simp at hs
  | @cons s₀ ss out rest w _ ih =>
    intro s hs k hk t hl
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, _, w⟩
    · exact ih hs hk hl
  | @fold s₀ s₂ ss out rest wf _ ih =>
    intro s hs k hk t hl
    rcases List.mem_cons.mp hs with rfl | hs
    · cases wf with
      | fold hu hn ho hv ha hg =>
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
        subst hk
        rw [hn] at hl
        cases hl
    · rcases List.mem_cons.mp hs with rfl | hs
      · cases wf with
        | fold hu hn ho hv ha hg => simp at hk
      · exact ih hs hk hl

theorem ren_lookup_of_mem {ren : List (Nat × Nat)} (hn : (ren.map (·.1)).Nodup) {p : Nat × Nat} (hp : p ∈ ren) :
    ren.lookup p.1 = some p.2 := by
  induction ren with
  | nil => simp at hp
  | cons q l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hp with rfl | h'
    · simp [List.lookup]
    · have hk : p.1 ≠ q.1 := fun e => hn.1 (by rw [← e]; exact List.mem_map.mpr ⟨p, h', rfl⟩)
      have : (p.1 == q.1) = false := by simpa using hk
      simp only [List.lookup, this]
      exact ih hn.2 h'

theorem inferRen_keys (cx : Cx) (f f' : HFunc) {p : Nat × Nat} (hp : p ∈ inferRen cx f f') :
    ∃ blk ∈ f.blocks, (f.dom.reach.find? blk.id).isSome = true ∧ ∃ s ∈ blk.body,
      s.dsts.map (·.1) = [p.1] ∧ (s.inst.isAlias = true ∨ s.inst.isFresh = true) := by
  unfold inferRen at hp
  simp only [List.mem_map] at hp
  obtain ⟨⟨k, t⟩, hkt, rfl⟩ := hp
  obtain ⟨q, hq, s, hs, hd, hk⟩ := scanBlocks_keys cx _ (k, t) hkt
  simp only [List.mem_filter] at hq
  exact ⟨q.1, (List.of_mem_zip hq.1).1, by simpa using hq.2, s, hs, hd, hk⟩

/-- The target of an alias entry whose operand is `vO`: the operand itself, if it is no key, or else the value of
    the output's that the window of its result ends in. -/
def AliasTarget (f : HFunc) (ren : List (Nat × Nat)) (fdefs : List Nat) (vO t : Nat) : Prop :=
  (ren.lookup vO = none ∧ t = vO) ∨ (vO ∈ fdefs ∧ ren.lookup vO = some t ∧ f.decls.lookup t = none)

/-- What the input says of each entry of `ren`: the result of a deleted alias, or of a window that ends in a value of
    the output's, in a block the entry reaches. -/
structure RenOk (f : HFunc) (ren : List (Nat × Nat)) (fdefs : List Nat) : Prop where
  nodup : (ren.map (·.1)).Nodup
  targets : ∀ p ∈ ren, ren.lookup p.2 = none
  /-- The values the windows of fresh results end in are those of distinct results. -/
  results : ((ren.filter fun p => fdefs.contains p.1).map (·.2)).Nodup
  /-- The results of the statements of a kind whose window ends in a value of the output's are listed. -/
  fdefs_mem : ∀ blk ∈ f.blocks, ∀ s ∈ blk.body, s.inst.isFresh = true → ∀ x ∈ s.dsts.map (·.1), x ∈ fdefs
  spec : ∀ p ∈ ren, ∃ (b k : Nat) (blk : HBlock) (s : HStmt), f.block? b = some blk ∧
    (f.dom.reach.find? b).isSome = true ∧ blk.body[k]? = some s ∧ s.dsts.map (·.1) = [p.1] ∧
    ((∃ ty vO, s.inst = .objMaterializeStack ty (.var vO) ∧ f.Decl vO (.objRef ty) ∧
        AliasTarget f ren fdefs vO p.2) ∨
      (∃ E vO V, s.inst = .enumAssertVariantRef E (.var vO) V ∧ f.Decl vO (.objRef (.enum E)) ∧
        AliasTarget f ren fdefs vO p.2) ∨
      (s.inst.isFresh = true ∧ f.decls.lookup p.2 = none))

theorem Good.renOk {tb : Tab} {f f' : HFunc} (hG : Good tb f f') :
    RenOk f (mkCx tb f f').ren (mkCx tb f f').fdefs := by
  have hstmt : ∀ {blk : HBlock}, blk ∈ f.blocks → ∀ {s : HStmt}, s ∈ blk.body → ∀ {k t : Nat},
      k ∈ s.dsts.map (·.1) → (mkCx tb f f').ren.lookup k = some t →
      (s.inst.isAlias = true ∨ s.inst.isFresh = true) →
      ((∃ ty vO, s.inst = .objMaterializeStack ty (.var vO) ∧ (mkCx tb f f').decls.lookup vO = some (.objRef ty) ∧
          t = S11a.renId (mkCx tb f f').ren vO ∧ ((mkCx tb f f').ren.lookup vO = none ∨ vO ∈ (mkCx tb f f').fdefs)) ∨
        (∃ E vO V, s.inst = .enumAssertVariantRef E (.var vO) V ∧
          (mkCx tb f f').decls.lookup vO = some (.objRef (.enum E)) ∧ t = S11a.renId (mkCx tb f f').ren vO ∧
          ((mkCx tb f f').ren.lookup vO = none ∨ vO ∈ (mkCx tb f f').fdefs)) ∨
        (s.inst.isFresh = true ∧ (mkCx tb f f').decls.lookup t = none)) := by
    intro blk hb s hs k t hk hl hkind
    obtain ⟨blk', -, hBO⟩ := forall₂_mem_left hG.blocks hb
    obtain ⟨out', rest', w⟩ := hBO.body.win_of_mem hs hk hl
    exact w.ren_spec hk hl hkind
  -- the target of an entry whose key is the result of a fresh statement is no declaration
  have hfd : ∀ p ∈ (mkCx tb f f').ren, p.1 ∈ (mkCx tb f f').fdefs → f.decls.lookup p.2 = none := by
    intro p hp hf
    have hl := ren_lookup_of_mem hG.renNodup hp
    simp only [mkCx, List.mem_flatMap] at hf
    obtain ⟨blk, hb, s, hs, hmem⟩ := hf
    by_cases hfr : s.inst.isFresh = true
    · simp only [hfr, if_true] at hmem
      rcases hstmt hb hs hmem hl (Or.inr hfr) with ⟨ty, vO, h, -⟩ | ⟨E, vO, V, h, -⟩ | ⟨-, hd⟩
      · simp [h, HInst.isFresh] at hfr
      · simp [h, HInst.isFresh] at hfr
      · exact hd
    · simp [hfr] at hmem
  refine ⟨hG.renNodup, hG.renTargets, hG.results, ?_, fun p hp => ?_⟩
  · intro blk hb s hs hfr x hx
    simp only [mkCx, List.mem_flatMap]
    exact ⟨blk, hb, s, hs, by simp [hfr, hx]⟩
  obtain ⟨blk, hb, hreach, s, hs, hd, hkind⟩ := inferRen_keys _ f f' hp
  have hl := ren_lookup_of_mem hG.renNodup hp
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
  have hblk := block_of_mem hG.hP hb
  have hkd : p.1 ∈ s.dsts.map (·.1) := by rw [hd]; simp
  refine ⟨blk.id, k, blk, s, hblk, hreach, hk, hd, ?_⟩
  have alias_target : ∀ {vO : Nat}, p.2 = S11a.renId (mkCx tb f f').ren vO →
      ((mkCx tb f f').ren.lookup vO = none ∨ vO ∈ (mkCx tb f f').fdefs) →
      AliasTarget f (mkCx tb f f').ren (mkCx tb f f').fdefs vO p.2 := by
    intro vO ht hch
    cases hlv : (mkCx tb f f').ren.lookup vO with
    | none =>
      exact Or.inl ⟨hlv, by rw [ht, S11a.renId_none hlv]⟩
    | some t' =>
      rw [S11a.renId_some hlv] at ht
      subst ht
      rcases hch with h | h
      · simp [hlv] at h
      · exact Or.inr ⟨h, hlv, hfd (vO, p.2) (mem_of_lookup hlv) h⟩
  rcases hstmt hb hs hkd hl hkind with ⟨ty, vO, h, hdc, ht, hch⟩ | ⟨E, vO, V, h, hdc, ht, hch⟩ | ⟨hfr, hdn⟩
  · exact Or.inl ⟨ty, vO, h, decl_of_lookup hdc, alias_target ht hch⟩
  · exact Or.inr (Or.inl ⟨E, vO, V, h, decl_of_lookup hdc, alias_target ht hch⟩)
  · exact Or.inr (Or.inr ⟨hfr, hdn⟩)

/-! ## Facts about the entries -/

section aliases

variable {f : HFunc} {ren : List (Nat × Nat)} {fdefs : List Nat}

theorem lookup_of_decl (hU : DeclUnique f) {x : Nat} {T : Ty} (h : f.Decl x T) : f.decls.lookup x = some T := by
  have : ∀ (l : List (Nat × Ty)), (∀ T', (x, T') ∈ l → T' = T) → (x, T) ∈ l → l.lookup x = some T := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons q l ih =>
      intro hu hm
      by_cases hq : (x == q.1) = true
      · have hq1 : x = q.1 := by simpa using hq
        have hq2 : q.2 = T := hu q.2 (by rw [hq1]; exact List.mem_cons.mpr (Or.inl rfl))
        simp [List.lookup, hq, hq2]
      · have hq' : (x == q.1) = false := by simpa using hq
        simp only [List.lookup, hq']
        refine ih (fun T' hT' => hu T' (List.mem_cons_of_mem _ hT')) ?_
        rcases List.mem_cons.mp hm with h' | h'
        · subst h'; exact absurd (by simp) hq
        · exact h'
  exact this _ (fun T' hT' => hU x T' T hT' h) h

theorem not_decl_of_lookup_none {z : Nat} (h : f.decls.lookup z = none) : ∀ T, ¬ f.Decl z T := by
  intro T hT
  have : ∀ (l : List (Nat × Ty)), l.lookup z = none → (z, T) ∈ l → False := by
    intro l
    induction l with
    | nil => intro _ h; simp at h
    | cons q l ih =>
      intro hl hm
      simp only [List.lookup] at hl
      rcases List.mem_cons.mp hm with rfl | hm
      · simp at hl
      · split at hl
        · cases hl
        · exact ih hl hm
  exact this _ h hT

/-- An alias's result is defined only by its own statement: a statement that defines the key of an entry is of its kind. -/
theorem RenOk.of_dst (hR : RenOk f ren fdefs) (hP : hPre f = true) {p : Nat × Nat} (hp : p ∈ ren) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s)
    (hx : p.1 ∈ s.dsts.map (·.1)) :
    (∃ ty vO, s.inst = .objMaterializeStack ty (.var vO) ∧ f.Decl vO (.objRef ty) ∧
        AliasTarget f ren fdefs vO p.2) ∨
      (∃ E vO V, s.inst = .enumAssertVariantRef E (.var vO) V ∧ f.Decl vO (.objRef (.enum E)) ∧
        AliasTarget f ren fdefs vO p.2) ∨
      (s.inst.isFresh = true ∧ f.decls.lookup p.2 = none) := by
  obtain ⟨ba, ka, blka, sa, hba, hra, hka, hdsts, hkind⟩ := hR.spec p hp
  have hSa : StmtAt f.skel ba ka p.1 := stmtAt_of_hblock hba hka (by simp [hdsts])
  have hSx : StmtAt f.skel b k p.1 := stmtAt_of_hblock hb hs hx
  obtain ⟨rfl, rfl⟩ := hSx.unique (uniqueDefs_of hP) hSa
  rw [hb] at hba
  cases hba
  rw [hs] at hka
  cases hka
  exact hkind

theorem RenOk.lookup_none_of_dst (hR : RenOk f ren fdefs) (hP : hPre f = true) {x : Nat} {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hx : x ∈ s.dsts.map (·.1))
    (hnk : ¬ (s.inst.isAlias = true ∨ s.inst.isFresh = true)) : ren.lookup x = none := by
  cases hl : ren.lookup x with
  | none => rfl
  | some y =>
    exfalso
    rcases hR.of_dst hP (p := (x, y)) (mem_of_lookup hl) hb hs hx with ⟨ty, vO, h, -⟩ | ⟨E, vO, V, h, -⟩ | ⟨h, -⟩
    · exact hnk (Or.inl (by simp [h, HInst.isAlias]))
    · exact hnk (Or.inl (by simp [h, HInst.isAlias]))
    · exact hnk (Or.inr h)

/-- A phi's result and a parameter are no key. -/
theorem RenOk.lookup_none_of_phi (hR : RenOk f ren fdefs) (hP : hPre f = true) {x : Nat} {blk : HBlock}
    (hb : blk ∈ f.blocks) (hx : x ∈ blk.phis.map (·.dst)) : ren.lookup x = none := by
  cases hl : ren.lookup x with
  | none => rfl
  | some y =>
    obtain ⟨ba, ka, blka, sa, hba, hra, hka, hdsts, -⟩ := hR.spec (x, y) (mem_of_lookup hl)
    have hSa : StmtAt f.skel ba ka x := stmtAt_of_hblock hba hka (by simp [hdsts])
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
    exact (hSa.not_phi (uniqueDefs_of hP) (blk := blk.skel) (List.mem_map_of_mem hb) (φ := φ)
      (by simpa [H.HBlock.skel] using hφ) rfl).elim

theorem RenOk.lookup_none_of_param (hR : RenOk f ren fdefs) (hP : hPre f = true) {x : Nat}
    (hx : x ∈ f.params.map (·.1)) : ren.lookup x = none := by
  cases hl : ren.lookup x with
  | none => rfl
  | some y =>
    obtain ⟨ba, ka, blka, sa, hba, hra, hka, hdsts, -⟩ := hR.spec (x, y) (mem_of_lookup hl)
    have hSa : StmtAt f.skel ba ka x := stmtAt_of_hblock hba hka (by simp [hdsts])
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact (hSa.not_param (uniqueDefs_of hP) (p := q) hq rfl).elim

/-- An entry's target that is declared is the operand of the deleted statement the entry comes from. -/
theorem RenOk.target_operand {p : Nat × Nat} {sa : HStmt} (hdsts : sa.dsts.map (·.1) = [p.1])
    (hkind : (∃ ty vO, sa.inst = .objMaterializeStack ty (.var vO) ∧ f.Decl vO (.objRef ty) ∧
        AliasTarget f ren fdefs vO p.2) ∨
      (∃ E vO V, sa.inst = .enumAssertVariantRef E (.var vO) V ∧ f.Decl vO (.objRef (.enum E)) ∧
        AliasTarget f ren fdefs vO p.2) ∨
      (sa.inst.isFresh = true ∧ f.decls.lookup p.2 = none)) {T : Ty} (hT : f.Decl p.2 T) :
    ∃ vO, .var vO ∈ sa.inst.args ∧ p.2 = vO := by
  rcases hkind with ⟨ty, vO, hi, -, ht⟩ | ⟨E, vO, V, hi, -, ht⟩ | ⟨-, ht⟩
  · rcases ht with ⟨-, h⟩ | ⟨-, -, ht⟩
    · exact ⟨vO, by rw [hi]; simp [H.HInst.args, H.HInst.skel, Inst.args], h⟩
    · exact absurd hT (not_decl_of_lookup_none ht T)
  · rcases ht with ⟨-, h⟩ | ⟨-, -, ht⟩
    · exact ⟨vO, by rw [hi]; simp [H.HInst.args, H.HInst.skel, Inst.args], h⟩
    · exact absurd hT (not_decl_of_lookup_none ht T)
  · exact absurd hT (not_decl_of_lookup_none ht T)

/-- The target of an entry is not redefined while the entry's key is in scope: by an input statement. -/
theorem RenOk.noclobber (hR : RenOk f ren fdefs) (hP : hPre f = true) {p : Nat × Nat} (hp : p ∈ ren) {b k : Nat}
    {blk : HBlock} {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) (hdom : DomAt f.skel f.dom b k p.1) : p.2 ∉ s.dsts.map (·.1) := by
  intro hx
  obtain ⟨ba, ka, blka, sa, hba, hra, hka, hdsts, hkind⟩ := hR.spec p hp
  have hSa : StmtAt f.skel ba ka p.1 := stmtAt_of_hblock hba hka (by simp [hdsts])
  obtain ⟨d, hd, hd1⟩ := List.mem_map.mp hx
  have hD : f.Decl p.2 d.2 := by
    have := decl_dst (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd
    rw [← hd1]; exact this
  obtain ⟨vO, hmem, hvO⟩ := RenOk.target_operand hdsts hkind hD
  have hSx : StmtAt f.skel b k p.2 := stmtAt_of_hblock hb hs hx
  have hxa : DomAt f.skel f.dom ba ka vO := ops_domAt hP hba hra hka (.var vO) hmem vO rfl
  obtain ⟨e, hroot, hre⟩ := root_anc hP hb hr
  rw [hvO] at hSx
  exact no_clobber_stmt (uniqueDefs_of hP) hroot hre hSa hSx hdom hxa

/-- The same for the phis of the block entered. -/
theorem RenOk.noclobber_phi (hR : RenOk f ren fdefs) (hP : hPre f = true) {p : Nat × Nat} (hp : p ∈ ren) {b : Nat}
    {blk : HBlock} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hdom : DomAt f.skel f.dom b 0 p.1) : p.2 ∉ blk.phis.map (·.dst) := by
  intro hx
  obtain ⟨ba, ka, blka, sa, hba, hra, hka, hdsts, hkind⟩ := hR.spec p hp
  have hSa : StmtAt f.skel ba ka p.1 := stmtAt_of_hblock hba hka (by simp [hdsts])
  obtain ⟨φ, hφ, hφ1⟩ := List.mem_map.mp hx
  have hD : f.Decl p.2 φ.ty := by
    rw [← hφ1]; exact decl_phi (List.mem_of_find?_eq_some hb) hφ
  obtain ⟨vO, hmem, hvO⟩ := RenOk.target_operand hdsts hkind hD
  have hxa : DomAt f.skel f.dom ba ka vO := ops_domAt hP hba hra hka (.var vO) hmem vO rfl
  obtain ⟨e, hroot, hre⟩ := root_anc hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  rw [hvO] at hx
  exact no_clobber_phi (uniqueDefs_of hP) hroot hre hbs (by simpa [H.HBlock.skel] using hx) hSa hdom hxa

end aliases

end Fe.Sonatina.Stage3.Place.ObjLower
