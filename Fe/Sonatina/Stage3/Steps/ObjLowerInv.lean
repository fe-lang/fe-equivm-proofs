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

/-- The value `x` is the result of an `enum.make` directly followed by an `obj.store` of it, and read nowhere else (the
    checker refuses any other read): the pass folds the two into the stores of the variant's fields and tag, and the
    output never binds `x`. -/
def Folded (f : HFunc) (x : Nat) : Prop := x ∈ foldIds f

theorem foldIdsOf_mem : ∀ {ss : List HStmt} {k : Nat} {s s₂ : HStmt}, ss[k]? = some s → ss[k + 1]? = some s₂ →
    isFoldPair s s₂ = true → ∀ {x : Nat}, x ∈ s.dsts.map (·.1) → x ∈ foldIdsOf ss
  | [], _, _, _, h, _, _, _, _ => by simp at h
  | [_], k, _, _, _, h2, _, _, _ => by simp at h2
  | t :: t₂ :: ss, 0, s, s₂, h1, h2, hf, x, hx => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
    subst h1 h2
    simp [foldIdsOf, hf, hx]
  | t :: t₂ :: ss, k + 1, s, s₂, h1, h2, hf, x, hx => by
    simp only [foldIdsOf, List.mem_append]
    exact Or.inr (foldIdsOf_mem (ss := t₂ :: ss) (k := k) h1 h2 hf hx)

/-- The result of a folded `enum.make` at a point of a block of the function is folded. -/
theorem folded_of_pair {f : HFunc} {blk : HBlock} (hb : blk ∈ f.blocks) {k : Nat} {s s₂ : HStmt}
    (hs : blk.body[k]? = some s) (hs₂ : blk.body[k + 1]? = some s₂) (hf : isFoldPair s s₂ = true) {x : Nat}
    (hx : x ∈ s.dsts.map (·.1)) : Folded f x := by
  simp only [Folded, foldIds, List.mem_flatMap]
  exact ⟨blk, hb, foldIdsOf_mem hs hs₂ hf hx⟩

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
    obtain ⟨zs, z, -, -, -, -, hdz, hz, -⟩ := hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hz] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inr ⟨rfl, hdz⟩)
  | @enumTag a v E W le stmts rest ha hl' hg =>
    obtain ⟨zs, z, -, -, -, -, hdz, hz, -⟩ := hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hz] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inr ⟨rfl, hdz⟩)
  | @enumIsVariant a V v E vss le stmts rest ha hvs hV hl' hg =>
    obtain ⟨zs, z, -, -, -, -, hdz, hz, -⟩ := hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hz] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inr ⟨rfl, hdz⟩)
  | @enumExtract a V k' v F E le tys stmts rest ha hv hk' hw hg =>
    obtain ⟨zs, z, -, -, -, -, hdz, hz, -⟩ := hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hz] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inr ⟨rfl, hdz⟩)
  | @enumGetTag o v E W le stmts rest hl' ho hg =>
    obtain ⟨zs, z, -, -, -, -, hdz, hz, -⟩ := hg
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
    subst hk
    rw [hz] at hl
    obtain rfl := Option.some.inj hl
    exact Or.inr (Or.inr ⟨rfl, hdz⟩)
  | @enumProj E o V k' v F le tys stmts rest ho hv hk' hw hg =>
    obtain ⟨zs, z, -, -, -, -, hdz, hz, -⟩ := hg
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
  | @cons s₀ ss out rest w _ _ ih =>
    intro s hs k hk t hl
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, _, w⟩
    · exact ih hs hk hl
  | @fold s₀ s₂ ss out rest wf _ _ ih =>
    intro s hs k hk t hl
    rcases List.mem_cons.mp hs with rfl | hs
    · cases wf with
      | fold hn hno ho hv ha hg =>
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk
        subst hk
        rw [hn] at hl
        cases hl
    · rcases List.mem_cons.mp hs with rfl | hs
      · cases wf with
        | fold hn hno ho hv ha hg => simp at hk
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

/-! ## Operands and the points -/

theorem liveTy_eq (structs : List (String × List Ty)) (em : EnumMap) (dead : List String) :
    ∀ (fuel : Nat) (T : Ty), liveTy structs em dead fuel T = Ty.live structs em dead fuel T
  | _, .int _ | _, .ptr _ | _, .objRef _ | _, .unit => by simp [liveTy, Ty.live]
  | _, .constRef _ => by simp [liveTy, Ty.live]
  | 0, .array _ _ | 0, .struct _ | 0, .enum _ => by simp [liveTy, Ty.live]
  | f + 1, .array e _ => by simp only [liveTy, Ty.live]; exact liveTy_eq structs em dead f e
  | f + 1, .struct n => by
    have h : liveTy structs em dead f = Ty.live structs em dead f := funext (liveTy_eq structs em dead f)
    simp only [liveTy, Ty.live]
    rw [h]
    rfl
  | f + 1, .enum E => by
    have h : liveTy structs em dead f = Ty.live structs em dead f := funext (liveTy_eq structs em dead f)
    simp only [liveTy, Ty.live]
    rw [h]
    rfl

theorem live_of_tierTy {structs : List (String × List Ty)} {em : EnumMap} {dead : List String} {T : Ty}
    (h : tierTy structs em dead T = true) : Ty.live structs em dead sizeFuel T = true := by
  simp only [tierTy, Bool.and_eq_true] at h
  rw [← liveTy_eq]
  exact h.1

theorem domAt_decl {f : HFunc} {x b k : Nat} (h : DomAt f.skel f.dom b k x) : ∃ T, f.Decl x T := by
  have hk := ExpandAbi.domAt_key h
  rw [← declTypes_keys f] at hk
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
  exact ⟨q.2, hq⟩

section envt

variable {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {f : HFunc} {ren : List (Nat × Nat)}
  {fdefs : List Nat}

/-- A value in scope at the point: the output's renamed operand has a value related at the declared type. -/
theorem EnvT.eval_var {b k : Nat} {env' env : HEnv} (hE : EnvT c' c em les f ren b k env' env) {x : Nat} {T : Ty}
    (hD : f.Decl x T) (hdom : DomAt f.skel f.dom b k x) (hnf : ¬ Folded f x) {v : H.Val} (hv : env[x]? = some v) :
    ∃ v', env'[S11a.renId ren x]? = some v' ∧ VT c' c em les T v' v := by
  cases hl : ren.lookup x with
  | none =>
    rw [S11a.renId_none hl]
    exact hE.e1 x T v hD hl hnf hv
  | some y =>
    rw [S11a.renId_some hl]
    exact hE.e2 (x, y) (mem_of_lookup hl) T v hD hdom hv

/-- The output's renamed operand has the input's value: related at the type it is declared at. -/
theorem EnvT.eval_op (hU : DeclUnique f) {b k : Nat} {env' env : HEnv} (hE : EnvT c' c em les f ren b k env' env)
    {o : Operand} (hdom : ∀ x, o = .var x → DomAt f.skel f.dom b k x) (hnf : ∀ x, o = .var x → ¬ Folded f x)
    {v : H.Val} (hv : H.evalOp env o = some v) :
    ∃ v', H.evalOp env' (renOp (S11a.renId ren) o) = some v' ∧
      ∀ T, opTy f.decls o = some T → VT c' c em les T v' v := by
  cases o with
  | imm w n =>
    simp only [H.evalOp, renOp] at hv ⊢
    refine ⟨v, hv, fun T hT => ?_⟩
    simp only [opTy, Option.some.injEq] at hT
    subst hT
    exact VT.int w v
  | var x =>
    obtain ⟨T₀, hD⟩ := domAt_decl (hdom x rfl)
    obtain ⟨v', h1, h2⟩ := hE.eval_var hD (hdom x rfl) (hnf x rfl) hv
    refine ⟨v', h1, fun T hT => ?_⟩
    have hl := lookup_of_decl hU hD
    simp only [opTy, hl, Option.some.injEq] at hT
    rw [← hT]
    exact h2

/-- Ids the output defines, and no entry names, are no declaration: they do not change the relation. -/
theorem EnvT.fresh {b k : Nat} {env' env : HEnv} (hE : EnvT c' c em les f ren b k env' env) {z : Nat}
    (hzd : f.decls.lookup z = none) (hzr : ∀ p ∈ ren, p.2 ≠ z) (v' : H.Val) :
    EnvT c' c em les f ren b k (env'.insert z v') env :=
  ⟨hE.e1.insert_fresh (not_decl_of_lookup_none hzd) v', fun p hp T v hD hdom hv => by
    obtain ⟨v'', h1, h2⟩ := hE.e2 p hp T v hD hdom hv
    refine ⟨v'', ?_, h2⟩
    rw [insert_get, if_neg (fun h => hzr p hp h.symm)]
    exact h1⟩

theorem RenOk.results_inj (hR : RenOk f ren fdefs) {p q : Nat × Nat} (hp : p ∈ ren) (hq : q ∈ ren)
    (hpf : p.1 ∈ fdefs) (hqf : q.1 ∈ fdefs) (h : p.2 = q.2) : p = q := by
  have hp' : p ∈ ren.filter (fun p => fdefs.contains p.1) := List.mem_filter.mpr ⟨hp, by simpa using hpf⟩
  have hq' : q ∈ ren.filter (fun p => fdefs.contains p.1) := List.mem_filter.mpr ⟨hq, by simpa using hqf⟩
  exact List.inj_on_of_nodup_map hR.results hp' hq' h

/-- A window that ends in a value of the output's: the input binds the result `v` to `val`, the output binds the ids of
    the window (`zs`: fresh but the last, `z`, which `ren` names for `v`) and `z` to a value related to it. -/
theorem EnvT.winFresh (hU : DeclUnique f) (hR : RenOk f ren fdefs) (hP : hPre f = true) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {v : Nat} {T : Ty} (hsd : s.dsts = [(v, T)]) (hfr : s.inst.isFresh = true)
    {z : Nat} (hz : ren.lookup v = some z) {env' env env₁' : HEnv} (hE : EnvT c' c em les f ren b k env' env)
    {zs : List Nat} (hzs : ∀ y ∈ zs, y ≠ z → f.decls.lookup y = none ∧ ∀ p ∈ ren, p.2 ≠ y)
    (hag : ∀ y, y ∉ zs → env₁'[y]? = env'[y]?) {val v' : H.Val} (hres : env₁'[z]? = some v')
    (hv : VT c' c em les T v' val) : EnvT c' c em les f ren b (k + 1) env₁' (env.insert v val) := by
  have hp : (v, z) ∈ ren := mem_of_lookup hz
  have hvdsts : v ∈ s.dsts.map (·.1) := by rw [hsd]; simp
  have hzdecl : f.decls.lookup z = none := by
    rcases hR.of_dst hP hp hb hs hvdsts with ⟨ty, vO, h, -⟩ | ⟨E, vO, V, h, -⟩ | ⟨-, hd⟩
    · simp [h, HInst.isFresh] at hfr
    · simp [h, HInst.isFresh] at hfr
    · exact hd
  have hnot : ∀ y, y ∈ zs → f.decls.lookup y = none := fun y hy =>
    if hyz : y = z then hyz ▸ hzdecl else (hzs y hy hyz).1
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hsk : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hvf : v ∈ fdefs := hR.fdefs_mem blk hmem s (List.mem_of_getElem? hs) hfr v hvdsts
  have hSv : StmtAt f.skel b k v := stmtAt_of_hblock hb hs hvdsts
  refine ⟨fun x T' w hdx hxr hxf hw => ?_, fun q hq T' w hDq hdom hw => ?_⟩
  · have hxv : v ≠ x := fun h => by subst h; rw [hz] at hxr; cases hxr
    rw [insert_get, if_neg hxv] at hw
    obtain ⟨v'', h1, h2⟩ := hE.e1 x T' w hdx hxr hxf hw
    have hxz : x ∉ zs := fun hx => not_decl_of_lookup_none (hnot x hx) T' hdx
    exact ⟨v'', by rw [hag x hxz]; exact h1, h2⟩
  · rcases domAt_succ hbs hsk hdom with hold | hnew
    · have hq1 : v ≠ q.1 := fun hh => ExpandAbi.scope_ne hP hold hSv (Nat.le_refl _) hh.symm
      rw [insert_get, if_neg hq1] at hw
      obtain ⟨v'', h1, h2⟩ := hE.e2 q hq T' w hDq hold hw
      refine ⟨v'', ?_, h2⟩
      have hq2 : q.2 ∉ zs := by
        intro hmemz
        by_cases hq2z : q.2 = z
        · obtain ⟨ba, ka, blka, sa, hba, hra, hka, hdsts, hkind⟩ := hR.spec q hq
          have hSa : StmtAt f.skel ba ka q.1 := stmtAt_of_hblock hba hka (by simp [hdsts])
          obtain ⟨e, hroot, hre⟩ := root_anc hP hb hr
          rcases hkind with ⟨ty, vO, hi, hDO, ht⟩ | ⟨E, vO, V, hi, hDO, ht⟩ | ⟨hfq, -⟩
          · rcases ht with ⟨-, hd⟩ | ⟨hvO, hlk, -⟩
            · have := lookup_of_decl hU hDO
              rw [← hd, hq2z] at this
              rw [hzdecl] at this
              cases this
            · have hqe := hR.results_inj (mem_of_lookup hlk) hp hvO hvf (by rw [hq2z])
              obtain ⟨hvq, -⟩ := Prod.mk.inj hqe
              have hxa : DomAt f.skel f.dom ba ka v :=
                hvq ▸ ops_domAt hP hba hra hka (.var vO) (by rw [hi]; simp [H.HInst.args, H.HInst.skel, Inst.args]) vO rfl
              exact no_clobber_stmt (uniqueDefs_of hP) hroot hre hSa hSv hold hxa
          · rcases ht with ⟨-, hd⟩ | ⟨hvO, hlk, -⟩
            · have := lookup_of_decl hU hDO
              rw [← hd, hq2z] at this
              rw [hzdecl] at this
              cases this
            · have hqe := hR.results_inj (mem_of_lookup hlk) hp hvO hvf (by rw [hq2z])
              obtain ⟨hvq, -⟩ := Prod.mk.inj hqe
              have hxa : DomAt f.skel f.dom ba ka v :=
                hvq ▸ ops_domAt hP hba hra hka (.var vO) (by rw [hi]; simp [H.HInst.args, H.HInst.skel, Inst.args]) vO rfl
              exact no_clobber_stmt (uniqueDefs_of hP) hroot hre hSa hSv hold hxa
          · have hqf : q.1 ∈ fdefs := hR.fdefs_mem blka (List.mem_of_find?_eq_some hba) sa
              (List.mem_of_getElem? hka) hfq q.1 (by rw [hdsts]; simp)
            have hqe := hR.results_inj hq hp hqf hvf (by rw [hq2z])
            exact hq1 (Prod.mk.inj hqe).1.symm
        · exact (hzs q.2 hmemz hq2z).2 q hq rfl
      rw [hag _ hq2]
      exact h1
    · rw [hsd] at hnew
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hnew
      have hqe : q = (v, z) := by
        have h1 := ren_lookup_of_mem hR.nodup hq
        rw [hnew, hz] at h1
        exact Prod.ext hnew (Option.some.inj h1).symm
      subst hqe
      rw [insert_get, if_pos rfl] at hw
      obtain rfl := Option.some.inj hw
      have hTd : f.Decl (v, T).1 (v, T).2 := decl_dst hmem (List.mem_of_getElem? hs) (by rw [hsd]; simp)
      obtain rfl : T = T' := hU v T T' hTd hDq
      exact ⟨v', hres, hv⟩

/-- The folded `enum.make; obj.store`: the input binds the value read only by the store, the output binds the ids the
    stores' addresses take. -/
theorem EnvT.winFold (hU : DeclUnique f) (hR : RenOk f ren fdefs) (hP : hPre f = true) {b k : Nat} {blk : HBlock}
    {s s₂ : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hs₂ : blk.body[k + 1]? = some s₂)
    {v : Nat} {T : Ty} (hsd : s.dsts = [(v, T)]) (hs₂d : s₂.dsts = []) (hn : ren.lookup v = none)
    (hfold : Folded f v) {env' env env₁' : HEnv} (hE : EnvT c' c em les f ren b k env' env) {zs : List Nat}
    (hzs : ∀ y ∈ zs, f.decls.lookup y = none ∧ ∀ p ∈ ren, p.2 ≠ y)
    (hag : ∀ y, y ∉ zs → env₁'[y]? = env'[y]?) (val : H.Val) :
    EnvT c' c em les f ren b (k + 2) env₁' (env.insert v val) := by
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hsk : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  have hsk₂ : blk.skel.body[k + 1]? = some ⟨s₂.dsts, s₂.inst.skel⟩ := by simp [H.HBlock.skel, hs₂]
  have hvdsts : v ∈ s.dsts.map (·.1) := by rw [hsd]; simp
  have hSv : StmtAt f.skel b k v := stmtAt_of_hblock hb hs hvdsts
  refine ⟨fun x T' w hdx hxr hxf hw => ?_, fun q hq T' w hDq hdom hw => ?_⟩
  · have hxv : v ≠ x := fun h => hxf (h ▸ hfold)
    rw [insert_get, if_neg hxv] at hw
    obtain ⟨v'', h1, h2⟩ := hE.e1 x T' w hdx hxr hxf hw
    have hxz : x ∉ zs := fun hx => not_decl_of_lookup_none (hzs x hx).1 T' hdx
    exact ⟨v'', by rw [hag x hxz]; exact h1, h2⟩
  · rcases domAt_succ hbs hsk₂ hdom with hdom₁ | hnew
    · rcases domAt_succ hbs hsk hdom₁ with hold | hnew'
      · have hq1 : v ≠ q.1 := fun hh => ExpandAbi.scope_ne hP hold hSv (Nat.le_refl _) hh.symm
        rw [insert_get, if_neg hq1] at hw
        obtain ⟨v'', h1, h2⟩ := hE.e2 q hq T' w hDq hold hw
        refine ⟨v'', ?_, h2⟩
        have hq2 : q.2 ∉ zs := fun hmemz => (hzs q.2 hmemz).2 q hq rfl
        rw [hag _ hq2]
        exact h1
      · rw [hsd] at hnew'
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hnew'
        have := ren_lookup_of_mem hR.nodup hq
        rw [hnew', hn] at this
        cases this
    · rw [hs₂d] at hnew
      simp at hnew

/-- A deleted alias: the input binds its result `vR` to the value `x` of the operand `vO`, the output binds nothing. -/
theorem EnvT.alias (hU : DeclUnique f) (hP : hPre f = true) (hnd : (ren.map (·.1)).Nodup) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {vR vO : Nat} {TR TO : Ty}
    (hsd : s.dsts = [(vR, TR)]) (hlk : ren.lookup vR = some (S11a.renId ren vO)) (hD : f.Decl vO TO)
    (hdomO : DomAt f.skel f.dom b k vO) (hnf : ¬ Folded f vO) {env' env : HEnv}
    (hE : EnvT c' c em les f ren b k env' env) {x : H.Val} (hx : env[vO]? = some x)
    (hrel : ∀ v', VT c' c em les TO v' x → VT c' c em les TR v' x) :
    EnvT c' c em les f ren b (k + 1) env' (env.insert vR x) := by
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hsk : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  have hRd : vR ∈ s.dsts.map (·.1) := by rw [hsd]; simp
  have hSR : StmtAt f.skel b k vR := stmtAt_of_hblock hb hs hRd
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  refine ⟨fun y T' w hdy hyr hyf hw => ?_, fun q hq T' w hDq hdom hw => ?_⟩
  · have hne : vR ≠ y := fun h => by subst h; rw [hlk] at hyr; cases hyr
    rw [insert_get, if_neg hne] at hw
    exact hE.e1 y T' w hdy hyr hyf hw
  · rcases domAt_succ hbs hsk hdom with hold | hnew
    · have hq1 : vR ≠ q.1 := fun hh => ExpandAbi.scope_ne hP hold hSR (Nat.le_refl _) hh.symm
      rw [insert_get, if_neg hq1] at hw
      exact hE.e2 q hq T' w hDq hold hw
    · rw [hsd] at hnew
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hnew
      have h1 := ren_lookup_of_mem hnd hq
      rw [hnew, hlk] at h1
      have hq2 : q.2 = S11a.renId ren vO := (Option.some.inj h1).symm
      rw [insert_get, hnew, if_pos rfl] at hw
      obtain rfl := Option.some.inj hw
      have hTd : f.Decl (vR, TR).1 (vR, TR).2 := decl_dst hmem (List.mem_of_getElem? hs) (by rw [hsd]; simp)
      rw [hnew] at hDq
      obtain rfl : TR = T' := hU vR TR T' hTd hDq
      obtain ⟨v', h1', h2'⟩ := hE.eval_var hD hdomO hnf hx
      exact ⟨v', by rw [hq2]; exact h1', hrel v' h2'⟩

/-- A deleted `obj.materialize.stack`: the reference the input has bound is the pointer the output has. -/
theorem VT_objRef_ptr {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {ty : Ty} {v' : H.Val} {bb o : Nat}
    (h : VT c' c em les (.objRef ty) v' (.ptr bb o)) : VT c' c em les (.ptr ty) v' (.ptr bb o) := by
  cases h with
  | objRef _ hr =>
    rcases hr with rfl | ⟨b', o', w, rfl, hh, -⟩
    · exact VT.ptr ty _
    · cases hh

/-- Binding the input's values at the declared types, from the output's at the lowered types. -/
theorem bind_fits {dead : List String} (hT : TableOk c.structs c'.structs em dead les) {ds : List (Nat × Ty)}
    {vs' vs : List H.Val} (hv : VTs c' c em les ds vs' vs) (ht : ∀ d ∈ ds, tierTy c.structs em dead d.2 = true)
    (hf : ∀ z ∈ (ds.map (lowerDst em)).zip vs', z.2.fitsIn c'.structs z.1.2 = true) :
    ∀ z ∈ ds.zip vs, z.2.fitsIn c.structs z.1.2 = true := by
  induction hv with
  | nil => intro z hz; simp at hz
  | @cons d ds v' v vs' vs hvt _ ih =>
    intro z hz
    simp only [List.zip_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact fitsIn_of_VT hT hvt sizeFuel (live_of_tierTy (ht d (List.mem_cons_self ..)))
        (hf (lowerDst em d, v') (by simp))
    · exact ih (fun d' hd' => ht d' (List.mem_cons_of_mem _ hd'))
        (fun z' hz' => hf z' (by simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr hz'))
        z hz

/-- A statement of the block that is no alias and no window that ends in a value of the output's: the output's binding
    is the input's, and the environments are related at the next point. -/
theorem EnvT.bind {dead : List String} (hT : TableOk c.structs c'.structs em dead les) (hU : DeclUnique f)
    (hR : RenOk f ren fdefs) (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    (hnk : ¬ (s.inst.isAlias = true ∨ s.inst.isFresh = true))
    (htier : ∀ d ∈ s.dsts, tierTy c.structs em dead d.2 = true) {env' env : HEnv}
    (hE : EnvT c' c em les f ren b k env' env) {vs' vs : List H.Val} (hv : VTs c' c em les s.dsts vs' vs)
    {env₁' : HEnv} (hbind' : bindVals c'.structs env' (s.dsts.map (lowerDst em)) vs' = some env₁') :
    ∃ env₁, bindVals c.structs env s.dsts vs = some env₁ ∧ EnvT c' c em les f ren b (k + 1) env₁' env₁ := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  obtain ⟨hlen', hfit', rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbind'
  obtain ⟨hl1, hl2⟩ := hv.length_eq
  have hfit := bind_fits hT hv htier hfit'
  have hbind : bindVals c.structs env s.dsts vs = some ((s.dsts.zip vs).foldl (fun e x => e.insert x.1.1 x.2) env) :=
    Cfg.AdceH.bindVals_iff.mpr ⟨hl1, hfit, rfl⟩
  refine ⟨_, hbind, hE.e1.bind hU hv (fun d hd => ⟨decl_dst hmem (List.mem_of_getElem? hs) hd,
    hR.lookup_none_of_dst hP hb hs (List.mem_map_of_mem hd) hnk⟩), ?_⟩
  intro p hp T v hDp hdom hv'
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hsk : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  have hnotkey : p.1 ∉ s.dsts.map (·.1) := by
    intro hx
    rcases hR.of_dst hP hp hb hs hx with ⟨ty, vO, h, -⟩ | ⟨E, vO, V, h, -⟩ | ⟨h, -⟩
    · exact hnk (Or.inl (by simp [h, HInst.isAlias]))
    · exact hnk (Or.inl (by simp [h, HInst.isAlias]))
    · exact hnk (Or.inr h)
  rcases domAt_succ hbs hsk hdom with hold | hnew
  · have hn2 := hR.noclobber hP hp hb hr hs hold
    have f' := (bindVals_get hbind').1 p.2 (by rw [map_lowerDst_ids]; exact hn2)
    have f1 := (bindVals_get hbind).1 p.1 hnotkey
    rw [f1] at hv'
    obtain ⟨v'', h1, h2⟩ := hE.e2 p hp T v hDp hold hv'
    exact ⟨v'', by rw [f']; exact h1, h2⟩
  · exact absurd hnew hnotkey

end envt

/-! ## Entering a block -/

/-- The context reads the function's declarations and folded values, and the tables of the two contexts. -/
structure Cx.Agrees (cx : Cx) (f : HFunc) (c' c : H.Ctx) (em : EnumMap) (les : List LoweredEnum) : Prop where
  structs : cx.structs = c.structs
  structs' : cx.structs' = c'.structs
  em : cx.em = em
  les : cx.les = les
  decls : cx.decls = f.decls
  fold : cx.foldIds = _root_.Fe.Sonatina.Stage3.Place.ObjLower.foldIds f

theorem hasEnum_of_mentionsEnum (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (T : Ty), mentionsEnum structs fuel T = false → hasEnum structs fuel T = false
  | _, .int _, _ | _, .unit, _ | _, .objRef _, _ | _, .constRef _, _ | _, .ptr _, _ => by simp [hasEnum]
  | _, .enum _, h => by simp [mentionsEnum] at h
  | 0, .array _ _, h | 0, .struct _, h => by simp [mentionsEnum] at h
  | fuel + 1, .array e _, h => by
    simp only [mentionsEnum] at h
    simpa [hasEnum] using hasEnum_of_mentionsEnum structs fuel e h
  | fuel + 1, .struct n, h => by
    simp only [mentionsEnum] at h
    cases hl : structs.lookup n with
    | none => simp [hasEnum, hl]
    | some fs =>
      simp only [hl, List.any_eq_false] at h
      simp only [hasEnum, hl, List.any_eq_false]
      exact fun x hx => by simpa using hasEnum_of_mentionsEnum structs fuel x (by simpa using h x hx)

/-- A value defined in an ancestor-or-self of the block `p` is in scope at the end of `p`. -/
theorem domAt_end {f : HFunc} {p d v : Nat} {pblk : HBlock} (hp : f.block? p = some pblk) (ha : f.dom.Anc d p)
    (hdef : Steps.DefinedIn f.skel d v) : DomAt f.skel f.dom p pblk.body.length v := by
  by_cases hdp : d = p
  · subst hdp
    obtain ⟨blk, hblk, hd⟩ := hdef
    have hbs : f.skel.block? d = some pblk.skel := by rw [skel_block?, hp]; rfl
    rw [hbs] at hblk
    cases hblk
    right; left
    refine ⟨pblk.skel, hbs, ?_⟩
    rcases hd with hphi | ⟨s, hs, hv⟩
    · exact .inl hphi
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
      right
      exact ⟨j, by simpa [H.HBlock.skel] using (List.getElem?_eq_some_iff.mp hj).1, s, hj, hv⟩
  · exact Or.inr (Or.inr ⟨d, hdp, ha, hdef⟩)

/-- Each operand of a phi from `p` is in scope at the end of `p`. -/
theorem phi_domAt {f : HFunc} (hP : hPre f = true) {structs : List (String × List Ty)} {env : HEnv} {p b : Nat}
    {pblk blk : HBlock} (hpb : f.block? p = some pblk) (hi : BlockInv f structs env (some p) b)
    (hb : f.block? b = some blk) :
    ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, q.2 = p → ∀ x, q.1 = .var x →
      DomAt f.skel f.dom p pblk.body.length x := by
  obtain ⟨hpar, hr, hpr, _, hdefs⟩ := hi
  have hmem : blk.skel ∈ f.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hr' : (f.dom.reach.find? blk.skel.id).isSome = true := by
    simpa [H.HBlock.skel, hid] using hr
  obtain ⟨hphis, _, _⟩ := Steps.ssa_block (hPre_ssa hP) hmem hr'
  intro φ hφ q hq hp x hx
  subst hp
  have hu := hphis φ hφ q hq hpr
  rw [hx] at hu
  rcases Steps.phiUseOkE_sound_of_check (hPre_ids hP) (Steps.ssa_euler (hPre_ssa hP)) hu with hv | ⟨d, ha, hdef⟩
  · exact Or.inl hv
  · exact domAt_end hpb ha hdef

theorem phiVal_eq_inc (env : HEnv) (p : Nat) (φ : Phi) :
    phiVal env (some p) φ = (Steps.inc φ p).bind (H.evalOp env) := by
  unfold phiVal Steps.inc
  rcases hf : φ.incoming.find? (·.2 == p) with _ | q <;> simp [hf]

theorem inc_lower (em : EnumMap) (ren : List (Nat × Nat)) (φ : Phi) (p : Nat) :
    Steps.inc (lowerPhi em ren φ) p = (Steps.inc φ p).map (renOp (S11a.renId ren)) := by
  unfold Steps.inc lowerPhi mapPhi
  simp only [find_mapPhi]
  cases φ.incoming.find? (·.2 == p) <;> simp

section enter

variable {c' c : H.Ctx} {em : EnumMap} {les : List LoweredEnum} {f : HFunc} {cx : Cx} {fdefs : List Nat}

/-- The output's renamed operand has the input's value: related at its declared type, and equal if the operand is
    declared at a type that holds no reference and names no enum. -/
theorem EnvT.eval_op' (hU : DeclUnique f) (hag : cx.Agrees f c' c em les) {b k : Nat} {env' env : HEnv}
    (hE : EnvT c' c em les f cx.ren b k env' env) {o : Operand}
    (hdom : ∀ x, o = .var x → DomAt f.skel f.dom b k x) (hnf : cx.noFold [o] = true) {v : H.Val}
    (hv : H.evalOp env o = some v) :
    ∃ v', H.evalOp env' (renOp (S11a.renId cx.ren) o) = some v' ∧ (cx.refOp o = false → v' = v) ∧
      ∀ T, cx.opTy' o = some T → VT c' c em les T v' v := by
  have hnf' : ∀ x, o = .var x → ¬ Folded f x := by
    intro x hx hF
    subst hx
    have h1 : cx.foldIds.contains x = false := by simpa [Cx.noFold] using hnf
    have hF' : x ∈ foldIds f := hF
    rw [← hag.fold] at hF'
    have := List.contains_iff_mem.mpr hF'
    rw [h1] at this
    cases this
  obtain ⟨v', h1, h2⟩ := hE.eval_op hU hdom hnf' hv
  refine ⟨v', h1, fun hr => ?_, fun T hT => h2 T (by simpa [Cx.opTy', hag.decls] using hT)⟩
  cases o with
  | imm w n =>
    simp only [H.evalOp, renOp] at h1 hv
    rw [← Option.some.inj h1, ← Option.some.inj hv]
  | var x =>
    obtain ⟨T₀, hD⟩ := domAt_decl (hdom x rfl)
    have hl := lookup_of_decl hU hD
    simp only [Cx.refOp, opTy, hag.decls, hl, Cx.refTy, Bool.or_eq_false_iff] at hr
    rw [hag.structs] at hr
    have hplain : Ty.plain c.structs sizeFuel T₀ = true :=
      Ty.plain_of_hasRef _ _ _ hr.1 (hasEnum_of_mentionsEnum _ _ _ hr.2)
    exact VT_eq_of_plain sizeFuel T₀ v' v hplain (h2 T₀ (by simp [opTy, hl]))

theorem Cx.noFold_of_mem {cx : Cx} {os : List Operand} (h : cx.noFold os = true) {o : Operand} (ho : o ∈ os) :
    cx.noFold [o] = true := by
  simp only [Cx.noFold, List.all_eq_true] at h ⊢
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact h o ho

/-- The values the output's phis take, read in `env'`, are related to the input's, read in `env`. -/
theorem phiVals_rel {dead : List String} (hT : TableOk c.structs c'.structs em dead les) (hU : DeclUnique f)
    (hag : cx.Agrees f c' c em les) {fresh : Nat → Prop} {env' env : HEnv} {p : Nat} {pblk blk ob : HBlock}
    (hpb : f.block? p = some pblk) (hE : EnvT c' c em les f cx.ren p pblk.body.length env' env)
    (hBO : BlockOk cx fresh blk ob)
    (hdom : ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, q.2 = p → ∀ x, q.1 = .var x →
      DomAt f.skel f.dom p pblk.body.length x)
    (hop : ∀ φ ∈ blk.phis, ∃ o, Steps.inc φ p = some o ∧ ∃ v, H.evalOp env o = some v)
    (htier : ∀ φ ∈ blk.phis, tierTy c.structs em dead φ.ty = true) :
    ∀ (phis : List Phi), (∀ φ ∈ phis, φ ∈ blk.phis) → ∀ {vs' : List H.Val},
      phiVals env' (some p) (phis.map (lowerPhi em cx.ren)) = some vs' →
      (∀ z ∈ ((phis.map fun φ => (φ.dst, φ.ty)).map (lowerDst em)).zip vs', z.2.fitsIn c'.structs z.1.2 = true) →
      ∃ vs, phiVals env (some p) phis = some vs ∧ VTs c' c em les (phis.map fun φ => (φ.dst, φ.ty)) vs' vs
  | [], _, vs', h, _ => by
    simp [phiVals] at h
    subst h
    exact ⟨[], rfl, .nil⟩
  | φ :: phis, hsub, vs', h, hfit => by
    simp only [phiVals, List.map_cons, List.mapM_cons] at h
    rw [phiVal_eq_inc, inc_lower] at h
    obtain ⟨o, hinc, v, hv⟩ := hop φ (hsub φ (List.mem_cons_self ..))
    rw [hinc] at h
    simp only [Option.map_some, Option.bind_some] at h
    rcases hv' : H.evalOp env' (renOp (S11a.renId cx.ren) o) with _ | v'
    · rw [hv'] at h; simp at h
    rw [hv'] at h
    rcases hrest : List.mapM (phiVal env' (some p)) (List.map (lowerPhi em cx.ren) phis) with _ | vrest
    · rw [hrest] at h; simp at h
    rw [hrest] at h
    simp at h
    subst h
    obtain ⟨vs, hvs, hrel⟩ := phiVals_rel hT hU hag hpb hE hBO hdom hop htier phis
      (fun φ' hφ' => hsub φ' (List.mem_cons_of_mem _ hφ')) (vs' := vrest) hrest
      (fun z hz => hfit z (by
        simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr hz))
    refine ⟨v :: vs, ?_, .cons ?_ hrel⟩
    · simp only [phiVals, List.mapM_cons] at hvs ⊢
      rw [phiVal_eq_inc, hinc]
      simp only [Option.bind_some, hv, hvs, Option.pure_def]
      rfl
    · have hφ := hsub φ (List.mem_cons_self ..)
      have hq : (o, p) ∈ φ.incoming := Steps.inc_mem hinc
      obtain ⟨v₁, hv₁, h1, h2⟩ := hE.eval_op' hU hag
        (o := o) (fun x hx => hdom φ hφ (o, p) hq rfl x hx)
        (Cx.noFold_of_mem (hBO.phiNoFold φ hφ) (List.mem_map_of_mem (f := (·.1)) hq)) hv
      rw [hv'] at hv₁
      obtain rfl := Option.some.inj hv₁
      by_cases hrt : cx.refTy φ.ty = true
      · exact h2 φ.ty (hBO.phiRef φ hφ hrt (o, p) hq)
      · have hrt' : cx.refTy φ.ty = false := by simpa using hrt
        have := h1 (hBO.phiPlain φ hφ hrt' (o, p) hq)
        subst this
        have hrt2 := hrt'
        simp only [Cx.refTy, Bool.or_eq_false_iff] at hrt2
        rw [hag.structs] at hrt2
        have hef := Ty.enumFree_of_hasEnum c.structs sizeFuel φ.ty (hasEnum_of_mentionsEnum _ _ _ hrt2.2)
        have hlive := live_of_tierTy (htier φ hφ)
        have hfv := hfit ((lowerDst em (φ.dst, φ.ty)), v') (by simp)
        rw [lowerDst] at hfv
        simp only [] at hfv
        rw [fitsIn_lowerTyE hT sizeFuel φ.ty v' hlive hef] at hfv
        exact VT_refl sizeFuel φ.ty v' hef hfv

/-- Entering a block from `p`: the output's phis take the values of the input's, related at the phis' types, and the
    environments are related at the first point of the block. -/
theorem EnvT.enter {dead : List String} (hT : TableOk c.structs c'.structs em dead les) (hU : DeclUnique f)
    (hR : RenOk f cx.ren cx.fdefs) (hag : cx.Agrees f c' c em les) {fresh : Nat → Prop} (hP : hPre f = true) {p b : Nat}
    {pblk blk ob : HBlock} (hpb : f.block? p = some pblk) (hb : f.block? b = some blk) {env' env : HEnv}
    (hi : BlockInv f c.structs env (some p) b) (hE : EnvT c' c em les f cx.ren p pblk.body.length env' env)
    (hBO : BlockOk cx fresh blk ob) (htier : ∀ φ ∈ blk.phis, tierTy c.structs em dead φ.ty = true)
    {env₁' : HEnv} (he : H.enter c'.structs env' (some p) ob = some env₁') :
    ∃ env₁, H.enter c.structs env (some p) blk = some env₁ ∧ EnvT c' c em les f cx.ren b 0 env₁' env₁ := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  obtain rfl := hag.em
  rw [enter_phiVals] at he ⊢
  rcases hv : phiVals env' (some p) ob.phis with _ | vs'
  · rw [hv] at he; simp at he
  rw [hv] at he
  simp only [Option.bind_some] at he
  rw [hBO.phis] at hv
  have hop : ∀ φ ∈ blk.phis, ∃ o, Steps.inc φ p = some o ∧ ∃ v, H.evalOp env o = some v := by
    intro φ hφ
    obtain ⟨o, ho, v, hv, -⟩ := phi_operand hP hi hb φ hφ
    exact ⟨o, ho, v, hv⟩
  have hds : (blk.phis.map fun φ => (φ.dst, φ.ty)).map (lowerDst cx.em) =
      ob.phis.map fun φ => (φ.dst, φ.ty) := by
    rw [hBO.phis]
    simp [List.map_map, Function.comp_def, lowerPhi, mapPhi, lowerDst]
  rw [← hds] at he
  obtain ⟨hlen', hfit', rfl⟩ := Cfg.AdceH.bindVals_iff.mp he
  obtain ⟨vs, hvs, hrel⟩ := phiVals_rel hT hU hag hpb hE hBO (phi_domAt hP hpb hi hb) hop htier blk.phis
    (fun _ h => h) hv hfit'
  rw [hvs]
  simp only [Option.bind_some]
  obtain ⟨hl1, hl2⟩ := hrel.length_eq
  have htier' : ∀ d ∈ blk.phis.map (fun φ => (φ.dst, φ.ty)), tierTy c.structs cx.em dead d.2 = true := by
    intro d hd
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact htier φ hφ
  have hfit := bind_fits hT hrel htier' hfit'
  have hbind : bindVals c.structs env (blk.phis.map fun φ => (φ.dst, φ.ty)) vs = some
      (((blk.phis.map fun φ => (φ.dst, φ.ty)).zip vs).foldl (fun e x => e.insert x.1.1 x.2) env) :=
    Cfg.AdceH.bindVals_iff.mpr ⟨hl1, hfit, rfl⟩
  refine ⟨_, hbind, ?_, ?_⟩
  · refine hE.e1.bind hU hrel ?_
    intro d hd
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact ⟨decl_phi hmem hφ, hR.lookup_none_of_phi hP hmem (List.mem_map_of_mem hφ)⟩
  · intro q hq T v hDq hdom hv'
    obtain ⟨hpar, hr, hpr, hedge, hdefs⟩ := hi
    obtain ⟨ba, ka, blka, sa, hba, hra, hka, hdsts, -⟩ := hR.spec q hq
    have hSa : StmtAt f.skel ba ka q.1 := stmtAt_of_hblock hba hka (by simp [hdsts])
    have hpbs : f.skel.block? p = some pblk.skel := by rw [skel_block?, hpb]; rfl
    have hdomP : DomAt f.skel f.dom p pblk.body.length q.1 := by
      have := domAt_edge (uniqueDefs_of hP) (hPre_valid hP) hpr hedge hpbs hSa hdom
      simpa [H.HBlock.skel] using this
    have f' := (bindVals_get he).1 q.2 (by
      rw [map_lowerDst_ids]
      simpa [List.map_map, Function.comp_def] using hR.noclobber_phi hP hq hb hr hdom)
    have f1 := (bindVals_get hbind).1 q.1 (fun hm => by
      obtain ⟨x, hx, hxq⟩ := List.mem_map.mp hm
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
      exact hSa.not_phi (uniqueDefs_of hP) (blk := blk.skel) (List.mem_map_of_mem hmem)
        (φ := φ) (by simpa [H.HBlock.skel] using hφ) hxq)
    rw [f1] at hv'
    obtain ⟨v'', h1, h2⟩ := hE.e2 q hq T v hDq hdomP hv'
    exact ⟨v'', by rw [f']; exact h1, h2⟩

/-- A function's parameters bound by related arguments. -/
theorem EnvT.entry {dead : List String} (hT : TableOk c.structs c'.structs em dead les) (hU : DeclUnique f)
    (hR : RenOk f cx.ren cx.fdefs) (hP : hPre f = true) {e : HBlock} (he : f.blocks.head? = some e)
    {args' args : List H.Val} (hv : VTs c' c em les f.params args' args)
    (htier : ∀ d ∈ f.params, tierTy c.structs em dead d.2 = true) {env' : HEnv}
    (hb' : bindVals c'.structs {} (f.params.map (lowerDst em)) args' = some env') :
    ∃ env, bindVals c.structs {} f.params args = some env ∧ EnvT c' c em les f cx.ren e.id 0 env' env := by
  obtain ⟨hlen', hfit', rfl⟩ := Cfg.AdceH.bindVals_iff.mp hb'
  obtain ⟨hl1, hl2⟩ := hv.length_eq
  have hfit := bind_fits hT hv htier hfit'
  have hbind : bindVals c.structs {} f.params args = some
      ((f.params.zip args).foldl (fun e x => e.insert x.1.1 x.2) {}) :=
    Cfg.AdceH.bindVals_iff.mpr ⟨hl1, hfit, rfl⟩
  refine ⟨_, hbind, Env1.bind hU hv Env1.empty (fun d hd => ⟨decl_param hd,
    hR.lookup_none_of_param hP (List.mem_map_of_mem hd)⟩), ?_⟩
  intro q hq T v hDq hdom hv'
  obtain ⟨hre, hroot⟩ := Steps.DomTree.valid_entry (hPre_valid hP) (skel_head f he)
  obtain ⟨ba, ka, blka, sa, hba, hra, hka, hdsts, -⟩ := hR.spec q hq
  have hSa : StmtAt f.skel ba ka q.1 := stmtAt_of_hblock hba hka (by simp [hdsts])
  exact absurd hdom (no_domAt_entry (uniqueDefs_of hP) (by simpa [H.HBlock.skel] using hroot) hSa)

end enter

end Fe.Sonatina.Stage3.Place.ObjLower
