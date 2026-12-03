import Fe.Sonatina.Stage3.Steps.ObjLowerTypes
import Fe.Sonatina.Cfg.AdceHSim
import Fe.Sonatina.Stage3.Steps.ExpandAbiBind

/-!
# The environments of the object lowering (`s3/s4d`)

`EnvT f ren b k env' env` relates the output's environment `env'` to the input's `env` at the point
`(b, k)` of the input function `f`:

* `Env1`: a value the input has bound to a declared id that is not an alias is bound in the output to a
  value related at the declared type;
* `Env2`: an alias `vR ↦ vO` (the result and the operand of a deleted `obj.materialize.stack`) whose
  definition is in scope at the point has `vO` bound in the output to the value of `vR`.  The guard is
  the dominance of `vR`: `vO` can be rebound by a loop between the materialize and a later iteration's,
  but then `vR` is not in scope until it is rebound too (`ren_noclobber`).

The ids the output defines and the input does not (the `zext` results) are no declared id, so
`Env1` says nothing of them.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)
open Fe.Sonatina.Stage3.Place.MemLeg (uniqueDefs_of root_anc ops_domAt domAt_trans stmtAt_of_hblock)

section env

variable (f : HFunc) (ren : List (Nat × Nat))

def Env1 (env' env : HEnv) : Prop :=
  ∀ x T v, f.Decl x T → ren.lookup x = none → env[x]? = some v → ∃ v', env'[x]? = some v' ∧ VT T v' v

def Env2 (b k : Nat) (env' env : HEnv) : Prop :=
  ∀ p ∈ ren, DomAt f.skel f.dom b k p.1 → env'[p.2]? = env[p.1]?

structure EnvT (b k : Nat) (env' env : HEnv) : Prop where
  e1 : Env1 f ren env' env
  e2 : Env2 f ren b k env' env

variable {f ren}

theorem Env1.empty : Env1 f ren {} {} := fun _ _ _ _ _ h => by simp at h

theorem Env1.insert (hU : DeclUnique f) {env' env : HEnv} (h : Env1 f ren env' env) {x : Nat} {T : Ty} {v' v : H.Val}
    (hd : f.Decl x T) (hr : ren.lookup x = none) (hv : VT T v' v) :
    Env1 f ren (env'.insert x v') (env.insert x v) := by
  intro y U w hdy hry hw
  rw [insert_get] at hw ⊢
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl] at hw ⊢
    obtain rfl := Option.some.inj hw
    obtain rfl : T = U := hU x T U hd hdy
    exact ⟨v', rfl, hv⟩
  · rw [if_neg hxy] at hw ⊢
    exact h y U w hdy hry hw

/-- A value bound only in the output, to an id the input does not declare. -/
theorem Env1.insert_fresh {env' env : HEnv} (h : Env1 f ren env' env) {z : Nat} (hz : ∀ T, ¬ f.Decl z T)
    (v' : H.Val) : Env1 f ren (env'.insert z v') env := by
  intro y U w hdy hry hw
  obtain ⟨v'', h1, h2⟩ := h y U w hdy hry hw
  refine ⟨v'', ?_, h2⟩
  rw [insert_get]
  have : z ≠ y := fun hzy => hz U (hzy ▸ hdy)
  rw [if_neg this]
  exact h1

theorem Env1.bind (hU : DeclUnique f) {ds : List (Nat × Ty)} {vs' vs : List H.Val} (hv : VTs ds vs' vs) :
    ∀ {env' env : HEnv}, Env1 f ren env' env → (∀ d ∈ ds, f.Decl d.1 d.2 ∧ ren.lookup d.1 = none) →
      Env1 f ren (((ds.map lowerDst).zip vs').foldl (fun e x => e.insert x.1.1 x.2) env')
        ((ds.zip vs).foldl (fun e x => e.insert x.1.1 x.2) env) := by
  induction hv with
  | nil => intro _ _ h _; exact h
  | @cons d ds v' v vs' vs hvt _ ih =>
    intro env' env h hd
    simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    exact ih (h.insert hU (hd d (List.mem_cons_self ..)).1 (hd d (List.mem_cons_self ..)).2 hvt)
      (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd'))

end env

theorem map_lowerDst_ids (ds : List (Nat × Ty)) : (ds.map lowerDst).map (·.1) = ds.map (·.1) := by
  simp [List.map_map, Function.comp_def, lowerDst]

theorem VTs.length_eq {ds : List (Nat × Ty)} {vs' vs : List H.Val} (h : VTs ds vs' vs) :
    ds.length = vs.length ∧ vs'.length = vs.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [ih.1, ih.2]

/-- Binding the input's values at the declared types, from the output's at the lowered types. -/
theorem bind_fits {structs : List (String × List Ty)} {ds : List (Nat × Ty)} {vs' vs : List H.Val}
    (hv : VTs ds vs' vs) (ht : ∀ d ∈ ds, tierTy structs d.2 = true)
    (hf : ∀ z ∈ (ds.map lowerDst).zip vs', z.2.fitsIn structs z.1.2 = true) :
    ∀ z ∈ ds.zip vs, z.2.fitsIn structs z.1.2 = true := by
  induction hv with
  | nil => intro z hz; simp at hz
  | @cons d ds v' v vs' vs hvt _ ih =>
    intro z hz
    simp only [List.zip_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · have := hf (lowerDst d, v') (by simp)
      exact fitsIn_of_VT hvt (ht d (List.mem_cons_self ..)) this
    · exact ih (fun d' hd' => ht d' (List.mem_cons_of_mem _ hd'))
        (fun z' hz' => hf z' (by simp only [List.map_cons, List.zip_cons_cons, List.mem_cons]; exact Or.inr hz'))
        z hz

/-! ## The aliases -/

section aliases

variable {f : HFunc}

/-- An alias's result is defined only by its `obj.materialize.stack`. -/
theorem ren_not_dst (hP : hPre f = true) {p : Nat × Nat} (hp : p ∈ inferRen f) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hx : p.1 ∈ s.dsts.map (·.1)) :
    ∃ ty o, s.inst = .objMaterializeStack ty o := by
  obtain ⟨vR, vO⟩ := p
  obtain ⟨ba, ka, blka, sa, ty, hba, hra, hka, hdsts, hinst⟩ := ren_spec hP hp
  have hSa : StmtAt f.skel ba ka vR := stmtAt_of_hblock hba hka (by simp [hdsts])
  have hSx : StmtAt f.skel b k vR := stmtAt_of_hblock hb hs hx
  obtain ⟨rfl, rfl⟩ := hSx.unique (uniqueDefs_of hP) hSa
  rw [hb] at hba
  cases hba
  rw [hs] at hka
  cases hka
  exact ⟨ty, _, hinst⟩

theorem ren_lookup_none_of_dst (hP : hPre f = true) {x : Nat} {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) (hx : x ∈ s.dsts.map (·.1))
    (hnm : ∀ ty o, s.inst ≠ .objMaterializeStack ty o) : (inferRen f).lookup x = none := by
  cases hl : (inferRen f).lookup x with
  | none => rfl
  | some y =>
    obtain ⟨ty, o, h⟩ := ren_not_dst hP (p := (x, y)) (Steps.mem_of_lookup hl) hb hs hx
    exact absurd h (hnm ty o)

/-- A phi's result and a parameter are no alias. -/
theorem ren_lookup_none_of_phi (hP : hPre f = true) {x : Nat} {blk : HBlock} (hb : blk ∈ f.blocks)
    (hx : x ∈ blk.phis.map (·.dst)) : (inferRen f).lookup x = none := by
  cases hl : (inferRen f).lookup x with
  | none => rfl
  | some y =>
    obtain ⟨ba, ka, blka, sa, ty, hba, hra, hka, hdsts, hinst⟩ := ren_spec hP (vR := x) (vO := y) (Steps.mem_of_lookup hl)
    have hSa : StmtAt f.skel ba ka x := stmtAt_of_hblock hba hka (by simp [hdsts])
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
    exact (hSa.not_phi (uniqueDefs_of hP) (blk := blk.skel) (List.mem_map_of_mem hb) (φ := φ)
      (by simpa [H.HBlock.skel] using hφ) rfl).elim

theorem ren_lookup_none_of_param (hP : hPre f = true) {x : Nat} (hx : x ∈ f.params.map (·.1)) :
    (inferRen f).lookup x = none := by
  cases hl : (inferRen f).lookup x with
  | none => rfl
  | some y =>
    obtain ⟨ba, ka, blka, sa, ty, hba, hra, hka, hdsts, hinst⟩ := ren_spec hP (vR := x) (vO := y) (Steps.mem_of_lookup hl)
    have hSa : StmtAt f.skel ba ka x := stmtAt_of_hblock hba hka (by simp [hdsts])
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact (hSa.not_param (uniqueDefs_of hP) (p := q) hq rfl).elim

/-- A value in scope, defined by a `obj.materialize.stack` whose operand is `vO`: `vO` is not redefined
    while it is in scope. -/
theorem ren_noclobber (hP : hPre f = true) {p : Nat × Nat} (hp : p ∈ inferRen f) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) (hdom : DomAt f.skel f.dom b k p.1) : p.2 ∉ s.dsts.map (·.1) := by
  intro hx
  obtain ⟨vR, vO⟩ := p
  obtain ⟨ba, ka, blka, sa, ty, hba, hra, hka, hdsts, hinst⟩ := ren_spec hP hp
  have hSa : StmtAt f.skel ba ka vR := stmtAt_of_hblock hba hka (by simp [hdsts])
  have hSx : StmtAt f.skel b k vO := stmtAt_of_hblock hb hs hx
  have hxa : DomAt f.skel f.dom ba ka vO :=
    ops_domAt hP hba hra hka (.var vO) (by rw [hinst]; simp [H.HInst.args, H.HInst.skel, Inst.args]) vO rfl
  obtain ⟨e, hroot, hre⟩ := root_anc hP hb hr
  exact no_clobber_stmt (uniqueDefs_of hP) hroot hre hSa hSx hdom hxa

/-- The same for the phis of the block entered. -/
theorem ren_noclobber_phi (hP : hPre f = true) {p : Nat × Nat} (hp : p ∈ inferRen f) {b : Nat} {blk : HBlock}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hdom : DomAt f.skel f.dom b 0 p.1) : p.2 ∉ blk.phis.map (·.dst) := by
  intro hx
  obtain ⟨vR, vO⟩ := p
  obtain ⟨ba, ka, blka, sa, ty, hba, hra, hka, hdsts, hinst⟩ := ren_spec hP hp
  have hSa : StmtAt f.skel ba ka vR := stmtAt_of_hblock hba hka (by simp [hdsts])
  have hxa : DomAt f.skel f.dom ba ka vO :=
    ops_domAt hP hba hra hka (.var vO) (by rw [hinst]; simp [H.HInst.args, H.HInst.skel, Inst.args]) vO rfl
  obtain ⟨e, hroot, hre⟩ := root_anc hP hb hr
  have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  exact no_clobber_phi (uniqueDefs_of hP) hroot hre hbs
    (by simpa [H.HBlock.skel] using hx) hSa hdom hxa

/-- A statement of the block that is no `obj.materialize.stack`: the output's binding is the input's, and the
    environments are related at the next point. -/
theorem EnvT.bind {structs : List (String × List Ty)} (hP : hPre f = true) {b k : Nat} {blk : HBlock}
    {s : HStmt} (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) (hnm : ∀ ty o, s.inst ≠ .objMaterializeStack ty o)
    (htier : ∀ d ∈ s.dsts, tierTy structs d.2 = true) {env' env : HEnv}
    (hE : EnvT f (inferRen f) b k env' env) {vs' vs : List H.Val} (hv : VTs s.dsts vs' vs) {env₁' : HEnv}
    (hbind' : bindVals structs env' (s.dsts.map lowerDst) vs' = some env₁') :
    ∃ env₁, bindVals structs env s.dsts vs = some env₁ ∧ EnvT f (inferRen f) b (k + 1) env₁' env₁ := by
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
  have hU := hPre_declUnique hP
  obtain ⟨hlen', hfit', rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbind'
  obtain ⟨hl1, hl2⟩ := hv.length_eq
  have hfit := bind_fits hv htier hfit'
  have hbind : bindVals structs env s.dsts vs = some ((s.dsts.zip vs).foldl (fun e x => e.insert x.1.1 x.2) env) :=
    Cfg.AdceH.bindVals_iff.mpr ⟨hl1, hfit, rfl⟩
  refine ⟨_, hbind, ?_, ?_⟩
  · exact hE.e1.bind hU hv (fun d hd => ⟨decl_dst hmem (List.mem_of_getElem? hs) hd,
      ren_lookup_none_of_dst hP hb hs (List.mem_map_of_mem hd) hnm⟩)
  · intro p hp hdom
    have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
    have hsk : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
    rcases domAt_succ hbs hsk hdom with hold | hnew
    · have h2 := hE.e2 p hp hold
      have hn2 := ren_noclobber hP hp hb hr hs hold
      have f' := (bindVals_get hbind').1 p.2 (by rw [map_lowerDst_ids]; exact hn2)
      have f := (bindVals_get hbind).1 p.1 (fun hm => by
        obtain ⟨ty, o, h⟩ := ren_not_dst hP hp hb hs hm
        exact hnm ty o h)
      rw [f', f]
      exact h2
    · obtain ⟨ty, o, h⟩ := ren_not_dst hP hp hb hs hnew
      exact absurd h (hnm ty o)

/-! ## Operands and the points -/

theorem domAt_decl {x b k : Nat} (h : DomAt f.skel f.dom b k x) : ∃ T, f.Decl x T := by
  have hk := ExpandAbi.domAt_key h
  rw [← declTypes_keys f] at hk
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
  exact ⟨q.2, hq⟩

/-- A value defined in an ancestor-or-self of the block `p` is in scope at the end of `p`. -/
theorem domAt_end {p d v : Nat} {pblk : HBlock} (hp : f.block? p = some pblk) (ha : f.dom.Anc d p)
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
theorem phi_domAt (hP : hPre f = true) {structs : List (String × List Ty)} {env : HEnv} {p b : Nat}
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
  rcases Steps.phiUseOk_sound (hPre_ids hP) hu with hv | ⟨d, ha, hdef⟩
  · exact Or.inl hv
  · exact domAt_end hpb ha hdef

/-- An operand in scope at the point evaluates in the output's environment, renamed, to a value related at
    the type the variable is declared at. -/
theorem EnvT.eval_var {b k : Nat} {env' env : HEnv} (hE : EnvT f (inferRen f) b k env' env) {x : Nat}
    {T : Ty} (hD : f.Decl x T) (hdom : DomAt f.skel f.dom b k x) {v : H.Val} (hv : env[x]? = some v) :
    ∃ v', env'[S11a.renId (inferRen f) x]? = some v' ∧ VT T v' v := by
  cases hl : (inferRen f).lookup x with
  | none =>
    rw [S11a.renId_none hl]
    exact hE.e1 x T v hD hl hv
  | some y =>
    rw [S11a.renId_some hl]
    have := hE.e2 (x, y) (Steps.mem_of_lookup hl) hdom
    exact ⟨v, by rw [this]; exact hv, VT_refl v⟩

theorem EnvT.eval {b k : Nat} {env' env : HEnv} (hE : EnvT f (inferRen f) b k env' env) {o : Operand} {T : Ty}
    (hT : ∀ x, o = .var x → f.Decl x T) (hdom : ∀ x, o = .var x → DomAt f.skel f.dom b k x) {v : H.Val}
    (hv : H.evalOp env o = some v) :
    ∃ v', H.evalOp env' (renOp (S11a.renId (inferRen f)) o) = some v' ∧ VT T v' v := by
  cases o with
  | var x => exact hE.eval_var (hT x rfl) (hdom x rfl) hv
  | imm w n =>
    simp only [H.evalOp, renOp] at hv ⊢
    exact ⟨v, hv, VT_refl v⟩

theorem lookup_ne_none_of_mem {l : List (Nat × Nat)} {x y : Nat} (h : (x, y) ∈ l) : l.lookup x ≠ none := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    intro hl
    simp only [List.lookup] at hl
    rcases List.mem_cons.mp h with rfl | hm
    · simp at hl
    · split at hl
      · cases hl
      · exact ih hm hl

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

/-- The output defines an id the input does not declare. -/
theorem EnvT.fresh {b k : Nat} {env' env : HEnv} (hE : EnvT f (inferRen f) b k env' env) {z : Nat}
    (hz : Fresh f z) (v' : H.Val) : EnvT f (inferRen f) b k (env'.insert z v') env :=
  ⟨hE.e1.insert_fresh (not_decl_of_lookup_none hz.1) v', fun p hp hdom => by
    rw [insert_get, if_neg (fun h => hz.2.2 p hp h.symm)]
    exact hE.e2 p hp hdom⟩

/-- A deleted `obj.materialize.stack`: the input binds `vR` to the pointer in `vO`, which the output has. -/
theorem EnvT.mat {structs : List (String × List Ty)} (hP : hPre f = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : f.block? b = some blk) (hs : blk.body[k]? = some s) {vR vO : Nat} {ty : Ty}
    (hsd : s.dsts = [(vR, .ptr ty)]) (hmem : (vR, vO) ∈ inferRen f)
    (hnd : ((inferRen f).map (·.1)).Nodup) {env' env : HEnv} (hE : EnvT f (inferRen f) b k env' env)
    (hD : f.Decl vO (.objRef ty)) (hl : (inferRen f).lookup vO = none) {bb o : Nat}
    (hx : env[vO]? = some (.ptr bb o)) :
    EnvT f (inferRen f) b (k + 1) env' (env.insert vR (.ptr bb o)) := by
  have hmem' : ∀ p ∈ inferRen f, p.1 = vR → p = (vR, vO) := by
    intro p hp hp1
    obtain ⟨p1, p2⟩ := p
    simp only at hp1
    subst hp1
    have := List.inj_on_of_nodup_map hnd hp hmem rfl
    exact this
  have hlR : (inferRen f).lookup vR ≠ none := lookup_ne_none_of_mem hmem
  refine ⟨fun y T v hdy hly hv => ?_, fun p hp hdom => ?_⟩
  · have hne : vR ≠ y := fun h => by subst h; exact hlR hly
    rw [insert_get, if_neg hne] at hv
    exact hE.e1 y T v hdy hly hv
  · have hbs : f.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
    have hsk : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
    rcases domAt_succ hbs hsk hdom with hold | hnew
    · have h2 := hE.e2 p hp hold
      rw [insert_get, if_neg]
      · exact h2
      · intro hh
        exact ExpandAbi.scope_ne hP hold (stmtAt_of_hblock hb hs (by rw [hsd]; simp) :
          StmtAt f.skel b k vR) (Nat.le_refl _) hh.symm
    · rw [hsd] at hnew
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hnew
      obtain rfl := hmem' p hp hnew
      rw [insert_get, if_pos rfl]
      obtain ⟨v', h1, h2⟩ := hE.e1 vO (.objRef ty) _ hD hl hx
      rcases h2 with rfl | ⟨b', o', w, rfl, hh, -⟩
      · exact h1
      · cases hh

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

/-- The output's renamed operand has the input's value: related at its declared type, and equal if
    the checker says the operand holds no reference. -/
theorem EnvT.eval_op {structs : List (String × List Ty)} {sigs : List (String × (List Ty × List Ty))}
    (hU : DeclUnique f) {b k : Nat} {env' env : HEnv} (hE : EnvT f (inferRen f) b k env' env) {o : Operand}
    (hdom : ∀ x, o = .var x → DomAt f.skel f.dom b k x) {v : H.Val} (hv : H.evalOp env o = some v) :
    ∃ v', H.evalOp env' (renOp (S11a.renId (inferRen f)) o) = some v' ∧
      ((mkCx structs sigs f).refOp o = false → v' = v) ∧
      ∀ T, (mkCx structs sigs f).opTy' o = some T → VT T v' v := by
  cases o with
  | imm w n =>
    simp only [H.evalOp, renOp] at hv ⊢
    refine ⟨v, hv, fun _ => rfl, fun T _ => VT_refl v⟩
  | var x =>
    obtain ⟨T₀, hD⟩ := domAt_decl (hdom x rfl)
    obtain ⟨v', h1, h2⟩ := hE.eval_var hD (hdom x rfl) hv
    have hl := lookup_of_decl hU hD
    refine ⟨v', h1, fun hr => ?_, fun T hT => ?_⟩
    · simp only [Cx.refOp, Cx.opTy', opTy, mkCx, hl] at hr
      exact (VT_eq_of_refTy hr).mp h2
    · simp only [Cx.opTy', opTy, mkCx, hl, Option.some.injEq] at hT
      rw [← hT]
      exact h2

/-! ## Entering a block -/

theorem phiVal_eq_inc (env : HEnv) (p : Nat) (φ : Phi) :
    phiVal env (some p) φ = (Steps.inc φ p).bind (H.evalOp env) := by
  unfold phiVal Steps.inc
  rcases hf : φ.incoming.find? (·.2 == p) with _ | q <;> simp [hf]

theorem inc_lower (ren : List (Nat × Nat)) (φ : Phi) (p : Nat) :
    Steps.inc (lowerPhi ren φ) p = (Steps.inc φ p).map (renOp (S11a.renId ren)) := by
  unfold Steps.inc lowerPhi mapPhi
  simp only [find_mapPhi]
  cases φ.incoming.find? (·.2 == p) <;> simp

theorem refOp_false_decl {structs : List (String × List Ty)} {sigs : List (String × (List Ty × List Ty))}
    (hU : DeclUnique f) {x : Nat} {T : Ty} (hD : f.Decl x T) (h : (mkCx structs sigs f).refOp (.var x) = false) :
    hasRef structs sizeFuel T = false := by
  have hl := lookup_of_decl hU hD
  simpa [Cx.refOp, Cx.refTy, opTy, mkCx, hl] using h

/-- The values the output's phis take, read in `env'`, are related to the input's, read in `env`. -/
theorem phiVals_rel {structs : List (String × List Ty)} {sigs : List (String × (List Ty × List Ty))}
    (hU : DeclUnique f) {env' env : HEnv} {p : Nat} {pblk blk : HBlock} {fresh : Nat → Prop}
    {ob : HBlock} (hpb : f.block? p = some pblk)
    (hE : EnvT f (inferRen f) p pblk.body.length env' env)
    (hBO : BlockOk (mkCx structs sigs f) fresh blk ob)
    (hdom : ∀ φ ∈ blk.phis, ∀ q ∈ φ.incoming, q.2 = p → ∀ x, q.1 = .var x →
      DomAt f.skel f.dom p pblk.body.length x)
    (hop : ∀ φ ∈ blk.phis, ∃ o, Steps.inc φ p = some o ∧ ∃ v, H.evalOp env o = some v) :
    ∀ (phis : List Phi), (∀ φ ∈ phis, φ ∈ blk.phis) → ∀ {vs' : List H.Val},
      phiVals env' (some p) (phis.map (lowerPhi (inferRen f))) = some vs' →
      ∃ vs, phiVals env (some p) phis = some vs ∧ VTs (phis.map fun φ => (φ.dst, φ.ty)) vs' vs
  | [], _, vs', h => by
    simp [phiVals] at h
    subst h
    exact ⟨[], rfl, .nil⟩
  | φ :: phis, hsub, vs', h => by
    simp only [phiVals, List.map_cons, List.mapM_cons] at h
    rw [phiVal_eq_inc, inc_lower] at h
    obtain ⟨o, hinc, v, hv⟩ := hop φ (hsub φ (List.mem_cons_self ..))
    rw [hinc] at h
    simp only [Option.map_some, Option.bind_some] at h
    rcases hv' : H.evalOp env' (renOp (S11a.renId (inferRen f)) o) with _ | v'
    · rw [hv'] at h; simp at h
    rw [hv'] at h
    rcases hrest : List.mapM (phiVal env' (some p)) (List.map (lowerPhi (inferRen f)) phis) with _ | vrest
    · rw [hrest] at h; simp at h
    rw [hrest] at h
    simp at h
    subst h
    obtain ⟨vs, hvs, hrel⟩ := phiVals_rel hU hpb hE hBO hdom hop phis
      (fun φ' hφ' => hsub φ' (List.mem_cons_of_mem _ hφ')) (vs' := vrest) hrest
    refine ⟨v :: vs, ?_, .cons ?_ hrel⟩
    · simp only [phiVals, List.mapM_cons] at hvs ⊢
      rw [phiVal_eq_inc, hinc]
      simp only [Option.bind_some, hv, hvs, Option.pure_def]
      rfl
    · have hφ := hsub φ (List.mem_cons_self ..)
      have hq : (o, p) ∈ φ.incoming := Steps.inc_mem hinc
      obtain ⟨v₁, hv₁, h1, h2⟩ := hE.eval_op (structs := structs) (sigs := sigs) hU
        (o := o) (fun x hx => hdom φ hφ (o, p) hq rfl x hx) hv
      rw [hv'] at hv₁
      obtain rfl := Option.some.inj hv₁
      by_cases hrt : (mkCx structs sigs f).refTy φ.ty = true
      · exact h2 φ.ty (hBO.phiRef φ hφ hrt (o, p) hq)
      · have hrt' : (mkCx structs sigs f).refTy φ.ty = false := by simpa using hrt
        have := h1 (hBO.phiPlain φ hφ hrt' (o, p) hq)
        subst this
        exact VT_refl _

/-- Entering a block from `p`: the output's phis take the values of the input's, related at the phis'
    types, and the environments are related at the first point of the block. -/
theorem EnvT.enter {structs : List (String × List Ty)} {sigs : List (String × (List Ty × List Ty))}
    {fresh : Nat → Prop} (hP : hPre f = true) {p b : Nat} {pblk blk ob : HBlock}
    (hpb : f.block? p = some pblk) (hb : f.block? b = some blk) {env' env : HEnv}
    (hi : BlockInv f structs env (some p) b) (hE : EnvT f (inferRen f) p pblk.body.length env' env)
    (hBO : BlockOk (mkCx structs sigs f) fresh blk ob) (htier : ∀ φ ∈ blk.phis, tierTy structs φ.ty = true)
    {env₁' : HEnv} (he : H.enter structs env' (some p) ob = some env₁') :
    ∃ env₁, H.enter structs env (some p) blk = some env₁ ∧ EnvT f (inferRen f) b 0 env₁' env₁ := by
  have hU := hPre_declUnique hP
  have hmem : blk ∈ f.blocks := List.mem_of_find?_eq_some hb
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
  obtain ⟨vs, hvs, hrel⟩ := phiVals_rel hU hpb hE hBO (phi_domAt hP hpb hi hb) hop blk.phis
    (fun _ h => h) hv
  rw [hvs]
  simp only [Option.bind_some]
  have hds : (blk.phis.map fun φ => (φ.dst, φ.ty)).map lowerDst =
      ob.phis.map fun φ => (φ.dst, φ.ty) := by
    rw [hBO.phis]
    simp [List.map_map, Function.comp_def, lowerPhi, mapPhi, lowerDst]
  rw [← hds] at he
  obtain ⟨hlen', hfit', rfl⟩ := Cfg.AdceH.bindVals_iff.mp he
  obtain ⟨hl1, hl2⟩ := hrel.length_eq
  have htier' : ∀ d ∈ blk.phis.map (fun φ => (φ.dst, φ.ty)), tierTy structs d.2 = true := by
    intro d hd
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact htier φ hφ
  have hfit := bind_fits hrel htier' hfit'
  have hbind : bindVals structs env (blk.phis.map fun φ => (φ.dst, φ.ty)) vs = some
      (((blk.phis.map fun φ => (φ.dst, φ.ty)).zip vs).foldl (fun e x => e.insert x.1.1 x.2) env) :=
    Cfg.AdceH.bindVals_iff.mpr ⟨hl1, hfit, rfl⟩
  refine ⟨_, hbind, ?_, ?_⟩
  · refine hE.e1.bind hU hrel ?_
    intro d hd
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hd
    exact ⟨decl_phi hmem hφ, ren_lookup_none_of_phi hP hmem (List.mem_map_of_mem hφ)⟩
  · intro q hq hdom
    obtain ⟨hpar, hr, hpr, hedge, hdefs⟩ := hi
    obtain ⟨ba, ka, blka, sa, ty, hba, hra, hka, hdsts, hinst⟩ := ren_spec hP (vR := q.1) (vO := q.2) hq
    have hSa : StmtAt f.skel ba ka q.1 := stmtAt_of_hblock hba hka (by simp [hdsts])
    have hpbs : f.skel.block? p = some pblk.skel := by rw [skel_block?, hpb]; rfl
    have hdomP : DomAt f.skel f.dom p pblk.body.length q.1 := by
      have := domAt_edge (uniqueDefs_of hP) (hPre_valid hP) hpr hedge hpbs hSa hdom
      simpa [H.HBlock.skel] using this
    have h2 := hE.e2 q hq hdomP
    have f' := (bindVals_get he).1 q.2 (by
      rw [map_lowerDst_ids]
      simpa [List.map_map, Function.comp_def] using ren_noclobber_phi hP hq hb hr hdom)
    have f1 := (bindVals_get hbind).1 q.1 (fun hm => by
      obtain ⟨x, hx, hxq⟩ := List.mem_map.mp hm
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
      exact hSa.not_phi (uniqueDefs_of hP) (blk := blk.skel) (List.mem_map_of_mem hmem)
        (φ := φ) (by simpa [H.HBlock.skel] using hφ) hxq)
    rw [f', f1]
    exact h2

/-- A function's parameters bound by related arguments. -/
theorem EnvT.entry {structs : List (String × List Ty)} (hP : hPre f = true) {e : HBlock}
    (he : f.blocks.head? = some e) {args' args : List H.Val} (hv : VTs f.params args' args)
    (htier : ∀ d ∈ f.params, tierTy structs d.2 = true) {env' : HEnv}
    (hb' : bindVals structs {} (f.params.map lowerDst) args' = some env') :
    ∃ env, bindVals structs {} f.params args = some env ∧ EnvT f (inferRen f) e.id 0 env' env := by
  have hU := hPre_declUnique hP
  obtain ⟨hlen', hfit', rfl⟩ := Cfg.AdceH.bindVals_iff.mp hb'
  obtain ⟨hl1, hl2⟩ := hv.length_eq
  have hfit := bind_fits hv htier hfit'
  have hbind : bindVals structs {} f.params args = some
      ((f.params.zip args).foldl (fun e x => e.insert x.1.1 x.2) {}) :=
    Cfg.AdceH.bindVals_iff.mpr ⟨hl1, hfit, rfl⟩
  refine ⟨_, hbind, Env1.bind hU hv Env1.empty (fun d hd => ⟨decl_param hd,
    ren_lookup_none_of_param hP (List.mem_map_of_mem hd)⟩), ?_⟩
  intro q hq hdom
  obtain ⟨hre, hroot⟩ := Steps.DomTree.valid_entry (hPre_valid hP) (skel_head f he)
  obtain ⟨ba, ka, blka, sa, ty, hba, hra, hka, hdsts, hinst⟩ := ren_spec hP (vR := q.1) (vO := q.2) hq
  have hSa : StmtAt f.skel ba ka q.1 := stmtAt_of_hblock hba hka (by simp [hdsts])
  exact absurd hdom (no_domAt_entry (uniqueDefs_of hP) (by simpa [H.HBlock.skel] using hroot) hSa)

end aliases
