import Fe.Sonatina.Stage3.Steps.ObjLowerWinsA
import Fe.Sonatina.Stage3.Steps.ObjLowerPartRT
import Fe.Sonatina.Stage3.Steps.ObjLowerFoldIn
import Fe.Sonatina.Stage3.Steps.ObjLowerFitsOut
import Fe.Sonatina.Stage3.Steps.ObjLowerLoadV
import Fe.Sonatina.Stage3.Steps.ObjLowerWordLoad
import Fe.Sonatina.Stage3.Steps.ObjLowerCtx

/-!
# The unfolded `enum.make` (`s3/enumtier`, step 3)

`enum.make E V args` unfolded (`enumMakeG`): the fields' words are written into a tree of the lowered struct's parts
(`Part.set`, `writeWordF`), and the tree is built into a value by `agg.make` statements (`Part.build`).  The generator's
run is simulated here, in the style of `ObjLowerWinsA`: from the output's execution of the statements, the environment they
leave (`RunsTo`), and the facts about the value built:

* `Part.build_run`: the value a tree builds holds, at the path of each leaf, the leaf's operand's value, and fits the type;
* `writeWordF_run`: after writing a field of type `ty` at word `word`, every value that holds the tree's leaves reads
  (`readWordVal`) the field as the written value; the cast case is `castWordVal_roundtrip`, the fields' paths are not
  prefixes of one another (`EnumSpec.paths`), so a later write keeps what an earlier one wrote;
* `writeFields_run`, `enumMakeG_run`: the fields of a variant, then the build.
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs)

/-! ## What a part tree holds -/

/-- No leaf of the tree is one of the ids `zs`. -/
def Part.NotIn (zs : List Nat) (P : Part) : Prop :=
  ∀ (q : List (Nat × Ty)) (o : Operand), P.at q = some (.value o) → ∀ z ∈ zs, o ≠ .var z

/-- The value `v` holds each leaf of the tree at its path. -/
def Part.Realizes (env : HEnv) (P : Part) (v : H.Val) : Prop :=
  ∀ (q : List (Nat × Ty)) (o : Operand), P.at q = some (.value o) →
    ∃ y, H.evalOp env o = some y ∧ Val.extractPath v q = some y

/-- No argument is the result of one of the ids `zs`. -/
def _root_.Fe.Sonatina.H.AggArg.NotIn (zs : List Nat) (a : AggArg) : Prop := ∀ z ∈ zs, a ≠ .op (.var z)

theorem Part.NotIn.mono {zs zs' : List Nat} {P : Part} (h : P.NotIn zs) (hs : ∀ z ∈ zs', z ∈ zs) : P.NotIn zs' :=
  fun q o ho z hz => h q o ho z (hs z hz)

/-- The run of statements that define ids of `zs` only keeps what a tree without them holds. -/
theorem Part.Realizes.frame {env env₁ : HEnv} {P : Part} {v : H.Val} {zs ids : List Nat}
    (hag : ∀ y, y ∉ ids → env₁[y]? = env[y]?) (hids : ∀ y ∈ ids, y ∈ zs) (hP : P.NotIn zs)
    (h : P.Realizes env v) : P.Realizes env₁ v := by
  intro q o ho
  obtain ⟨y, hy, hx⟩ := h q o ho
  refine ⟨y, ?_, hx⟩
  rw [evalOp_agree (env := env) (ids := ids) (fun z hz => hP q o ho z (hids z hz)) hag]
  exact hy

theorem evalAggArg_frame {c' : H.Ctx} {env env₁ : HEnv} {a : AggArg} {zs ids : List Nat}
    (hag : ∀ y, y ∉ ids → env₁[y]? = env[y]?) (hids : ∀ y ∈ ids, y ∈ zs) (ha : a.NotIn zs) :
    evalAggArg c' env₁ a = evalAggArg c' env a := by
  cases a with
  | zero _ => rfl
  | op o =>
    simp only [evalAggArg]
    exact evalOp_agree (fun z hz hzo => ha z (hids z hz) (by rw [hzo])) hag

/-- The ids a run of statements defines are among the ids it took. -/
theorem Ran.defs_mem {zs zs' : List Nat} {out out' : List HStmt} {used : List Nat} {new : List HStmt}
    (h : Ran zs zs' out out' used new) : ∀ y, y ∈ new.flatMap (fun s => s.dsts.map (·.1)) → y ∈ zs := by
  intro y hy
  rw [h.1]
  exact List.mem_append_left _ (h.ids_mem y hy)

theorem Ran.mono_supply {zs zs' : List Nat} {out out' : List HStmt} {used : List Nat} {new : List HStmt}
    (h : Ran zs zs' out out' used new) : ∀ z ∈ zs', z ∈ zs := by
  intro z hz
  rw [h.1]
  exact List.mem_append_right _ hz

/-- What the run of a pure statement list, from the supply `zs`, leaves unchanged: the leaves of a tree and the
    arguments that name none of the supply. -/
theorem Part.Realizes.run {c' : H.Ctx} {I : ExecutionEnv} {st' : H.State} {env env₁ : HEnv} {P : Part} {v : H.Val}
    {zs zs' : List Nat} {out out' : List HStmt} {used : List Nat} {new : List HStmt}
    (hran : Ran zs zs' out out' used new) (hp : PRun c' I st' env new env₁) (hP : P.NotIn zs)
    (h : P.Realizes env v) : P.Realizes env₁ v :=
  Part.Realizes.frame hp.agree hran.defs_mem hP h

theorem evalAggArg_run {c' : H.Ctx} {I : ExecutionEnv} {st' : H.State} {env env₁ : HEnv} {a : AggArg}
    {zs zs' : List Nat} {out out' : List HStmt} {used : List Nat} {new : List HStmt}
    (hran : Ran zs zs' out out' used new) (hp : PRun c' I st' env new env₁) (ha : a.NotIn zs) :
    evalAggArg c' env₁ a = evalAggArg c' env a :=
  evalAggArg_frame hp.agree hran.defs_mem ha

/-! ## `agg.make`, inverted -/

theorem aggMake_exec' {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State} {env : HEnv}
    {z : Nat} {ty : Ty} {args : List AggArg} {rest : List HStmt} {bo : (HLang c' I).BO}
    (hx : ExecBodyO (HLang c' I) C' env (⟨[(z, ty)], .aggMake ty args⟩ :: rest) st' bo) :
    ∃ ys env₁, args.mapM (evalAggArg c' env) = some ys ∧ (H.Val.agg ys).fitsIn c'.structs ty = true ∧
      PRun c' I st' env [⟨[(z, ty)], .aggMake ty args⟩] env₁ ∧ H.evalOp env₁ (.var z) = some (.agg ys) ∧
      ExecBodyO (HLang c' I) C' env₁ rest st' bo := by
  rcases exec_cons_nocall (by intro g as h; cases h) hx with ⟨vs', st₁', env₁, hst', hbind', hrest⟩ | ⟨x, hst', rfl⟩
  · have hi : ∃ vs₁ st₁, H.stepInst c' I env st' (.aggMake ty args) = .ok vs₁ st₁ := by
      cases hst' with
      | ok hi' => exact ⟨_, _, hi'⟩
      | alloca hs => cases hs
      | objAlloc hs => cases hs
      | malloc hs => cases hs
    obtain ⟨vs₁, st₁, hi⟩ := hi
    obtain ⟨ys, hys, hfit⟩ : ∃ ys, args.mapM (evalAggArg c' env) = some ys ∧
        (H.Val.agg ys).fitsIn c'.structs ty = true := by
      simp only [H.stepInst] at hi
      cases hm : args.mapM (evalAggArg c' env) with
      | none => simp [hm] at hi
      | some ys =>
        simp only [hm] at hi
        refine ⟨ys, rfl, ?_⟩
        by_contra hf
        simp [hf] at hi
    obtain ⟨rfl, rfl⟩ := stepInst_aggMake_ok hys hi
    cases HStep.eq_of_stepInst hi (by simp [HInst.noAlloc]) hst'
    refine ⟨ys, env₁, hys, hfit, .cons (by simp [HInst.noAlloc]) (by intro g as h; cases h) hi hbind' .nil, ?_, hrest⟩
    rw [bindVals_single hbind']
    exact evalOp_insert_var
  · exfalso
    cases hst' with
    | exit hi' =>
      simp only [H.stepInst] at hi'
      cases hm : args.mapM (evalAggArg c' env) with
      | none => simp [hm] at hi'
      | some ys =>
        simp only [hm] at hi'
        split at hi'
        · cases hi'
        · split at hi' <;> cases hi'
    | ub hi' =>
      simp only [H.stepInst] at hi'
      cases hm : args.mapM (evalAggArg c' env) with
      | none => simp [hm] at hi'
      | some ys =>
        simp only [hm] at hi'
        split at hi'
        · cases hi'
        · split at hi' <;> cases hi'
    | exhausted hs => cases hs

/-! ## Runs -/

/-- The statements `new`, run from any environment where `pre` holds, reach one where `post` does, and the rest
    of the body goes on from there. -/
def RunsTo {c' : H.Ctx} {I : ExecutionEnv} (C' : CallRel (HLang c' I)) (st' : H.State) (new : List HStmt)
    (pre post : HEnv → Prop) : Prop :=
  ∀ env, pre env → ∀ (rest : List HStmt) (bo : (HLang c' I).BO),
    ExecBodyO (HLang c' I) C' env (new ++ rest) st' bo →
      ∃ env₁, PRun c' I st' env new env₁ ∧ post env₁ ∧ ExecBodyO (HLang c' I) C' env₁ rest st' bo

theorem RunsTo.refl {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State} {pre : HEnv → Prop} :
    RunsTo C' st' [] pre pre :=
  fun env h rest bo hx => ⟨env, .nil, h, hx⟩

theorem RunsTo.trans {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State} {n₁ n₂ : List HStmt}
    {p q r : HEnv → Prop} (h₁ : RunsTo C' st' n₁ p q) (h₂ : RunsTo C' st' n₂ q r) :
    RunsTo C' st' (n₁ ++ n₂) p r := by
  intro env hp rest bo hx
  rw [List.append_assoc] at hx
  obtain ⟨env₁, hr₁, hq, hx₁⟩ := h₁ env hp (n₂ ++ rest) bo hx
  obtain ⟨env₂, hr₂, hr, hx₂⟩ := h₂ env₁ hq rest bo hx₁
  exact ⟨env₂, hr₁.append hr₂, hr, hx₂⟩

theorem RunsTo.mono {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State} {n : List HStmt}
    {p p' q q' : HEnv → Prop} (h : RunsTo C' st' n p q) (hp : ∀ e, p' e → p e) (hq : ∀ e, q e → q' e) :
    RunsTo C' st' n p' q' := by
  intro env h' rest bo hx
  obtain ⟨env₁, hr, hq', hx'⟩ := h env (hp env h') rest bo hx
  exact ⟨env₁, hr, hq env₁ hq', hx'⟩

/-! ## `Part.build` -/

theorem Part.NotIn.child {zs : List Nat} {fs : List Part} {i : Nat} {P : Part} (h : (Part.fields fs).NotIn zs)
    (hi : fs[i]? = some P) : P.NotIn zs := by
  intro q o ho z hz
  exact h ((i, .unit) :: q) o (by simp [Part.at, hi, ho]) z hz

theorem Part.NotIn.value {zs : List Nat} {o : Operand} (h : (Part.value o).NotIn zs) : ∀ z ∈ zs, o ≠ .var z :=
  h [] o rfl

theorem Part.zeroArg_notIn {ty : Ty} {a : AggArg} (h : Part.zeroArg ty = .ok a) (zs : List Nat) : a.NotIn zs := by
  intro z _ hc
  cases ty <;> simp [Part.zeroArg] at h <;> subst h <;> simp at hc

mutual
theorem Part.build_run {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State} :
    ∀ (P : Part) (ty : Ty) (zs zs' : List Nat) (out out' : List HStmt) (a : AggArg),
      Part.build c'.structs P ty (zs, out) = .ok (a, (zs', out')) → zs.Nodup → P.NotIn zs →
      ∃ used new, Ran zs zs' out out' used new ∧ a.NotIn zs' ∧
        RunsTo C' st' new (fun _ => True) (fun env₁ =>
          (∀ val, evalAggArg c' env₁ a = some val → P.Realizes env₁ val) ∧
          (∀ fs, P = .fields fs → ∃ val, evalAggArg c' env₁ a = some val ∧ val.fitsIn c'.structs ty = true))
  | .unset, ty, zs, zs', out, out', a, h, hnd, hP => by
    rw [Part.build] at h
    have h' : (Part.zeroArg ty).map (fun a => (a, (zs, out))) = .ok (a, (zs', out')) := h
    cases hz : Part.zeroArg ty with
    | error e => simp [hz, Except.map] at h'
    | ok a₀ =>
      simp only [hz, Except.map, Except.ok.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      exact ⟨[], [], Ran.refl _ _, Part.zeroArg_notIn hz _,
        RunsTo.mono (RunsTo.refl (pre := fun _ => True)) (fun _ h => h)
          fun _ _ => ⟨fun _ _ q o ho => (Part.unset_at_value ho).elim, fun fs hf => by cases hf⟩⟩
  | .value o, ty, zs, zs', out, out', a, h, hnd, hP => by
    rw [Part.build] at h
    obtain ⟨rfl, hs⟩ := GM.pure_ok h
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    refine ⟨[], [], Ran.refl _ _, fun z hz hc => hP.value z hz (AggArg.op.inj hc), 
      RunsTo.mono (RunsTo.refl (pre := fun _ => True)) (fun _ h => h) fun env _ => ⟨?_, fun fs hf => by cases hf⟩⟩
    intro val hv q o' ho
    cases q with
    | nil =>
      simp only [Part.at, Option.some.injEq, Part.value.injEq] at ho
      subst ho
      exact ⟨val, by simpa [evalAggArg] using hv, rfl⟩
    | cons _ _ => simp [Part.at] at ho
  | .fields fs, ty, zs, zs', out, out', a, h, hnd, hP => by
    rw [Part.build] at h
    cases hft : ty.fieldTys c'.structs with
    | none => simp [hft, GM.throw_apply] at h
    | some tys =>
      simp only [hft] at h
      obtain ⟨args, s₁, h1, h2⟩ := GM.bind_ok h
      obtain ⟨zs₁, out₁⟩ := s₁
      obtain ⟨o, s₂, h3, h4⟩ := GM.bind_ok h2
      obtain ⟨zs₂, out₂⟩ := s₂
      obtain ⟨rfl, hs⟩ := GM.pure_ok h4
      simp only [Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      obtain ⟨z, rfl, rfl, hout⟩ := single_run h3
      obtain ⟨u₀, n₀, hran₀, hlen, hna₀, hrt₀⟩ := Part.buildList_run fs tys zs (z :: zs') out out₁ args h1 hnd
        (fun P hP' => by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hP'
          exact hP.child hi)
      have hnd' : (u₀ ++ z :: zs').Nodup := by rw [← hran₀.1]; exact hnd
      have hzn : z ∉ zs' := by
        have := (List.nodup_append.mp hnd').2.1
        exact (List.nodup_cons.mp this).1
      have hran : Ran zs zs' out out' (u₀ ++ [z]) (n₀ ++ [⟨[(z, ty)], .aggMake ty args⟩]) := by
        obtain ⟨hz, ho, hi⟩ := hran₀
        refine ⟨by rw [hz]; simp, by rw [hout, ho]; simp, ?_⟩
        intro s hs d hd
        rcases List.mem_append.mp hs with hs | hs
        · exact List.mem_append_left _ (hi s hs d hd)
        · simp only [List.mem_singleton] at hs
          subst hs
          simp only [List.mem_singleton] at hd
          subst hd
          simp
      refine ⟨u₀ ++ [z], n₀ ++ [⟨[(z, ty)], .aggMake ty args⟩], hran, fun w hw hc => hzn (by
        have := AggArg.op.inj hc
        have := Operand.var.inj this
        subst this
        exact hw), ?_⟩
      intro env _ rest bo hx
      rw [List.append_assoc] at hx
      obtain ⟨env₁, hp₀, hq₀, hx₀⟩ := hrt₀ env trivial ([⟨[(z, ty)], .aggMake ty args⟩] ++ rest) bo hx
      obtain ⟨ys, env₂, hys, hfit, hp₁, hvz, hx₁⟩ := aggMake_exec' (rest := rest) hx₀
      have hzs : z ∈ zs := by rw [hran₀.1]; simp
      have hreal : (Part.fields fs).Realizes env₂ (.agg ys) := by
        intro q o' ho
        cases q with
        | nil => simp [Part.at] at ho
        | cons st qr =>
          obtain ⟨i, t'⟩ := st
          simp only [Part.at, Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
          obtain ⟨child, hch, hchat⟩ := ho
          have hi : i < fs.length := (List.getElem?_eq_some_iff.mp hch).1
          have hi' : i < args.length := by omega
          have hai : args[i]? = some args[i] := List.getElem?_eq_getElem hi'
          obtain ⟨hlen', hgm⟩ := getElem_of_mapM_some _ hys
          have hyi := hgm i hi'
          obtain ⟨hr₁, -⟩ := hq₀ i child args[i] hch hai
          have hreal₁ := hr₁ _ hyi
          obtain ⟨y, hy, hxy⟩ := hreal₁ qr o' hchat
          refine ⟨y, ?_, ?_⟩
          · rw [← hy]
            exact evalOp_agree (env := env₁) (ids := [z]) (fun w hw hc => by
              have hwz : w = z := List.mem_singleton.mp hw
              rw [hwz] at hc
              exact (hP.child hch) qr o' hchat z hzs hc) (by
              intro w hw
              exact hp₁.agree w (by simpa using hw))
          · simp only [Val.extractPath, Option.bind_eq_bind, Option.bind_eq_some_iff]
            exact ⟨_, by simpa using (List.getElem?_eq_getElem (by omega : i < ys.length)), hxy⟩
      refine ⟨env₂, hp₀.append hp₁, ⟨fun val hv => ?_, fun fs' hf => ⟨.agg ys, by simpa [evalAggArg] using hvz, hfit⟩⟩, hx₁⟩
      have hv' : val = .agg ys := by
        simp only [evalAggArg] at hv
        rw [hvz] at hv
        exact (Option.some.inj hv).symm
      rw [hv']
      exact hreal

theorem Part.buildList_run {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State} :
    ∀ (fs : List Part) (tys : List Ty) (zs zs' : List Nat) (out out' : List HStmt) (args : List AggArg),
      Part.buildList c'.structs fs tys (zs, out) = .ok (args, (zs', out')) → zs.Nodup → (∀ P ∈ fs, P.NotIn zs) →
      ∃ used new, Ran zs zs' out out' used new ∧ args.length = fs.length ∧ (∀ a ∈ args, a.NotIn zs') ∧
        RunsTo C' st' new (fun _ => True) (fun env₁ => ∀ (i : Nat) (P : Part) (a : AggArg),
          fs[i]? = some P → args[i]? = some a →
          (∀ val, evalAggArg c' env₁ a = some val → P.Realizes env₁ val) ∧
          (∀ fs', P = .fields fs' → ∃ val, evalAggArg c' env₁ a = some val))
  | [], [], zs, zs', out, out', args, h, hnd, hP => by
    rw [Part.buildList] at h
    obtain ⟨rfl, hs⟩ := GM.pure_ok h
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨[], [], Ran.refl _ _, rfl, by simp,
      RunsTo.mono (RunsTo.refl (pre := fun _ => True)) (fun _ h => h) fun _ _ i P a hP' => by simp at hP'⟩
  | [], _ :: _, zs, zs', out, out', args, h, hnd, hP => by
    simp only [Part.buildList] at h
    cases h
  | _ :: _, [], zs, zs', out, out', args, h, hnd, hP => by
    simp only [Part.buildList] at h
    cases h
  | f :: fs, t :: ts, zs, zs', out, out', args, h, hnd, hP => by
    simp only [Part.buildList] at h
    obtain ⟨a₀, s₁, h1, h2⟩ := GM.bind_ok h
    obtain ⟨zs₁, out₁⟩ := s₁
    obtain ⟨as, s₂, h3, h4⟩ := GM.bind_ok h2
    obtain ⟨rfl, hs⟩ := GM.pure_ok h4
    obtain ⟨zs₂, out₂⟩ := s₂
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨u₀, n₀, hran₀, hna₀, hrt₀⟩ := Part.build_run f t zs zs₁ out out₁ a₀ h1 hnd (hP f (List.mem_cons_self ..))
    have hnd₁ : zs₁.Nodup := by rw [hran₀.1] at hnd; exact (List.nodup_append.mp hnd).2.1
    have hP₁ : ∀ P ∈ fs, P.NotIn zs₁ := fun P hP' => (hP P (List.mem_cons_of_mem _ hP')).mono hran₀.mono_supply
    obtain ⟨u₁, n₁, hran₁, hlen, hna₁, hrt₁⟩ := Part.buildList_run fs ts zs₁ zs' out₁ out' as h3 hnd₁ hP₁
    refine ⟨u₀ ++ u₁, n₀ ++ n₁, hran₀.trans hran₁, by simp [hlen], ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact fun z hz => hna₀ z (hran₁.mono_supply z hz)
      · exact hna₁ a ha
    · intro env _ rest bo hx
      rw [List.append_assoc] at hx
      obtain ⟨env₁, hp₀, hq₀, hx₀⟩ := hrt₀ env trivial (n₁ ++ rest) bo hx
      obtain ⟨env₂, hp₁, hq₁, hx₁⟩ := hrt₁ env₁ trivial rest bo hx₀
      refine ⟨env₂, hp₀.append hp₁, ?_, hx₁⟩
      intro i P a hP' ha
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hP' ha
        subst hP'; subst ha
        have hev : evalAggArg c' env₂ a₀ = evalAggArg c' env₁ a₀ := evalAggArg_run hran₁ hp₁ hna₀
        refine ⟨fun val hv => ?_, fun fs' hf => ?_⟩
        · rw [hev] at hv
          exact Part.Realizes.run hran₁ hp₁ ((hP f (List.mem_cons_self ..)).mono hran₀.mono_supply) (hq₀.1 val hv)
        · obtain ⟨val, hv, -⟩ := hq₀.2 fs' hf
          exact ⟨val, by rw [hev]; exact hv⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hP' ha
        exact hq₁ i P a hP' ha
end


/-- The children `cs`, from the word `at_`, are read as `xs`. -/
def ReadsAll (structs' : List (String × List Ty)) (le : LoweredEnum) (fuel : Nat) (v : H.Val) :
    List Ty → Nat → List H.Val → Prop
  | [], _, xs => xs = []
  | _ :: _, _, [] => False
  | c :: cs, at_, x :: xs => readWordVal structs' le fuel at_ c v = some x ∧
      ∃ cw, wordsOf structs' c = some cw ∧ ReadsAll structs' le fuel v cs (at_ + cw) xs

theorem readFold_of {structs' : List (String × List Ty)} {le : LoweredEnum} {fuel : Nat} {v : H.Val} :
    ∀ (cs : List Ty) (at_ : Nat) (xs : List H.Val) (acc : List H.Val), ReadsAll structs' le fuel v cs at_ xs →
      ∃ at', cs.foldlM (fun (acc : Nat × List H.Val) child => do
        let x ← readWordVal structs' le fuel acc.1 child v
        let cw ← wordsOf structs' child
        return (acc.1 + cw, acc.2 ++ [x])) (at_, acc) = some (at', acc ++ xs)
  | [], at_, xs, acc, h => by
    simp only [ReadsAll] at h
    subst h
    exact ⟨at_, by simp⟩
  | _ :: _, _, [], _, h => by simp [ReadsAll] at h
  | c :: cs, at_, x :: xs, acc, h => by
    obtain ⟨hx, cw, hcw, hr⟩ := h
    obtain ⟨at', hat⟩ := readFold_of cs (at_ + cw) xs (acc ++ [x]) hr
    refine ⟨at', ?_⟩
    simp only [List.foldlM_cons, hx, hcw, Option.bind_some, Option.pure_def]
    simpa using hat

theorem readWordVal_leaf {structs' : List (String × List Ty)} {le : LoweredEnum} {n word : Nat} {ty : Ty} {v : H.Val}
    {w : Nat} {path : List (Nat × Ty)} {i : Nat} (hw : wordsOf structs' ty = some w) (hw0 : w ≠ 0)
    (hpath : le.path structs' word ty = some path) (hlast : path.getLast? = some (i, ty)) :
    readWordVal structs' le (n + 1) word ty v = Val.extractPath v path := by
  simp [readWordVal, hw, hw0, hpath, hlast]

theorem readWordVal_cast {structs' : List (String × List Ty)} {le : LoweredEnum} {n word : Nat} {ty nodeTy : Ty}
    {v : H.Val} {w : Nat} {path : List (Nat × Ty)} {i : Nat} (hw : wordsOf structs' ty = some w) (hw0 : w ≠ 0)
    (hpath : le.path structs' word ty = some path) (hlast : path.getLast? = some (i, nodeTy)) (hne : nodeTy ≠ ty)
    (hnc : ty.fieldTys structs' = none) :
    readWordVal structs' le (n + 1) word ty v =
      (Val.extractPath v path).bind fun leaf => (castWordVal leaf nodeTy ty).filter fun y => y.cells == leaf.cells := by
  have hne' : (nodeTy == ty) = false := by simpa using hne
  simp [readWordVal, hw, hw0, hpath, hlast, hne', hne, hnc]

theorem readWordVal_children {structs' : List (String × List Ty)} {le : LoweredEnum} {n word : Nat} {ty nodeTy : Ty}
    {v : H.Val} {w : Nat} {path : List (Nat × Ty)} {i : Nat} {cs : List Ty} {xs : List H.Val}
    (hw : wordsOf structs' ty = some w) (hw0 : w ≠ 0)
    (hpath : le.path structs' word ty = some path) (hlast : path.getLast? = some (i, nodeTy)) (hne : nodeTy ≠ ty)
    (hcs : ty.fieldTys structs' = some cs) (hr : ReadsAll structs' le n v cs word xs) :
    readWordVal structs' le (n + 1) word ty v = some (.agg xs) := by
  have hne' : (nodeTy == ty) = false := by simpa using hne
  obtain ⟨at', hat⟩ := readFold_of (structs' := structs') (le := le) (fuel := n) (v := v) cs word xs [] hr
  simp [readWordVal, hw, hw0, hpath, hlast, hne', hne, hcs]
  simp only [List.nil_append] at hat
  simp at hat
  simp [hat]

/-! ## `write_word_value`, inverted -/

theorem writeWordF_inv {structs' : List (String × List Ty)} {le : LoweredEnum} {n : Nat} {dest dest' : Part}
    {word : Nat} {ty : Ty} {o : Operand} {s s' : List Nat × List HStmt}
    (h : writeWordF structs' le (n + 1) dest word ty (.op o) s = .ok (dest', s')) :
    ∃ w, wordsOf structs' ty = some w ∧
      (w = 0 ∧ dest' = dest ∧ s' = s ∨
       w ≠ 0 ∧ ∃ path nodeTy i, le.path structs' word ty = some path ∧ path.getLast? = some (i, nodeTy) ∧
        ((nodeTy = ty ∧ Part.set structs' dest (.struct le.loweredName) path o = .ok dest' ∧ s' = s) ∨
         (nodeTy ≠ ty ∧ ty.fieldTys structs' = none ∧ ∃ o' s₁, castWordG o ty nodeTy s = .ok (o', s₁) ∧
           Part.set structs' dest (.struct le.loweredName) path o' = .ok dest' ∧ s' = s₁) ∨
         (nodeTy ≠ ty ∧ ∃ cs, ty.fieldTys structs' = some cs ∧ ∃ (F : Part × Nat → Ty × Nat → GM (Part × Nat)) (atE : Nat),
           (∀ d at_ child idx s₀ r, F (d, at_) (child, idx) s₀ = .ok r →
             ∃ cv d' cw s₁ s₂, extractG o idx child s₀ = .ok (cv, s₁) ∧
               writeWordF structs' le n d at_ child (.op cv) s₁ = .ok (d', s₂) ∧ wordsOf structs' child = some cw ∧
               r = ((d', at_ + cw), s₂)) ∧
           (cs.zipIdx.foldlM F (dest, word)) s = .ok ((dest', atE), s')))) := by
  rw [writeWordF] at h
  cases hw : wordsOf structs' ty with
  | none => simp [hw, GM.throw_apply] at h
  | some w =>
    refine ⟨w, rfl, ?_⟩
    simp only [hw] at h
    by_cases hw0 : w = 0
    · subst hw0
      left
      simp only [beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨rfl, hs⟩ := GM.pure_ok h
      exact ⟨rfl, rfl, hs⟩
    · right
      refine ⟨hw0, ?_⟩
      have hw0' : (w == 0) = false := by simpa using hw0
      simp only [hw0', Bool.false_eq_true, ↓reduceIte] at h
      cases hp : le.path structs' word ty with
      | none => simp [AggArg.operand?, hp, GM.throw_apply] at h
      | some path =>
        cases hl : path.getLast? with
        | none => simp [AggArg.operand?, hp, hl, GM.throw_apply] at h
        | some pr =>
          obtain ⟨i, nodeTy⟩ := pr
          simp only [AggArg.operand?, hp, hl] at h
          refine ⟨path, nodeTy, i, rfl, hl, ?_⟩
          by_cases hn : (nodeTy == ty) = true
          · left
            simp only [hn, ↓reduceIte] at h
            have h' : (Part.set structs' dest (.struct le.loweredName) path o).map (fun a => (a, s)) =
                .ok (dest', s') := h
            cases hs : Part.set structs' dest (.struct le.loweredName) path o with
            | error e => simp [hs, Except.map] at h'
            | ok d₀ =>
              simp only [hs, Except.map, Except.ok.injEq, Prod.mk.injEq] at h'
              obtain ⟨rfl, rfl⟩ := h'
              exact ⟨beq_iff_eq.mp hn, rfl, rfl⟩
          · right
            have hn' : nodeTy ≠ ty := by simpa using hn
            simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
            cases hf : ty.fieldTys structs' with
            | none =>
              left
              simp only [hf] at h
              obtain ⟨o', s₁, hc, h2⟩ := GM.bind_ok h
              have h' : (Part.set structs' dest (.struct le.loweredName) path o').map (fun a => (a, s₁)) =
                  .ok (dest', s') := h2
              cases hs : Part.set structs' dest (.struct le.loweredName) path o' with
              | error e => simp [hs, Except.map] at h'
              | ok d₀ =>
                simp only [hs, Except.map, Except.ok.injEq, Prod.mk.injEq] at h'
                obtain ⟨rfl, rfl⟩ := h'
                exact ⟨hn', rfl, o', s₁, hc, hs, rfl⟩
            | some cs =>
              right
              simp only [hf] at h
              obtain ⟨res, s₁, hfold, h2⟩ := GM.bind_ok h
              obtain ⟨res1, res2⟩ := res
              obtain ⟨rfl, hs⟩ := GM.pure_ok h2
              refine ⟨hn', cs, rfl, _, res2, ?_, by rw [hs]; exact hfold⟩
              intro d at_ child idx s₀ r hr
              obtain ⟨r1, r2⟩ := r
              dsimp only at hr
              obtain ⟨cv, s₁', h1, h2'⟩ := GM.bind_ok hr
              obtain ⟨d', s₂, h3, h4⟩ := GM.bind_ok h2'
              cases hwc : wordsOf structs' child with
              | none => simp [hwc, GM.throw_apply] at h4
              | some cw =>
                simp only [hwc] at h4
                obtain ⟨hr', hs'⟩ := GM.pure_ok h4
                refine ⟨cv, d', cw, s₁', s₂, h1, h3, rfl, ?_⟩
                rw [hr', hs']


def Part.Le (P P' : Part) : Prop := ∀ (q : List (Nat × Ty)) (o : Operand), P.at q = some (.value o) → P'.at q = some (.value o)

def IncN (p q : List Nat) : Prop := ¬ p <+: q ∧ ¬ q <+: p

theorem Part.Le.refl (P : Part) : P.Le P := fun _ _ h => h

theorem Part.Le.trans {P Q R : Part} (h₁ : P.Le Q) (h₂ : Q.Le R) : P.Le R := fun q o h => h₂ q o (h₁ q o h)

theorem Part.NotIn.of_le {zs : List Nat} {P Q : Part} (h : Q.NotIn zs) (hle : P.Le Q) : P.NotIn zs :=
  fun q o ho => h q o (hle q o ho)

theorem Part.Realizes.of_le {env : HEnv} {P Q : Part} {v : H.Val} (hle : P.Le Q) (h : Q.Realizes env v) :
    P.Realizes env v := fun q o ho => h q o (hle q o ho)

theorem Part.Realizes.back {env env₁ : HEnv} {P : Part} {v : H.Val} {zs ids : List Nat}
    (hag : ∀ y, y ∉ ids → env₁[y]? = env[y]?) (hids : ∀ y ∈ ids, y ∈ zs) (hP : P.NotIn zs)
    (h : P.Realizes env₁ v) : P.Realizes env v := by
  intro q o ho
  obtain ⟨y, hy, hx⟩ := h q o ho
  refine ⟨y, ?_, hx⟩
  rw [← evalOp_agree (env := env) (ids := ids) (fun z hz => hP q o ho z (hids z hz)) hag]
  exact hy

/-- A write at a path incomparable to the leaves of the tree: it keeps them, its only new leaf is the one written. -/
theorem set_facts {structs' : List (String × List Ty)} {P P' : Part} {ty : Ty} {path : List (Nat × Ty)} {o : Operand}
    {zs : List Nat} (h : P.set structs' ty path o = .ok P') (hinc : ∀ l o', P.at l = some (.value o') → Incomparable path l)
    (hP : P.NotIn zs) (ho : ∀ z ∈ zs, o ≠ .var z) :
    P.Le P' ∧ P'.NotIn zs ∧
      ∀ q o', P'.at q = some (.value o') → P.at q = some (.value o') ∨ q.map (·.1) = path.map (·.1) := by
  refine ⟨fun q o' hq => Part.set_keeps h (hinc q o' hq) hq, ?_, ?_⟩
  · intro q o' hq z hz
    rcases Part.set_leaves h hq with ⟨-, rfl⟩ | hq'
    · exact ho z hz
    · exact hP q o' hq' z hz
  · intro q o' hq
    rcases Part.set_leaves h hq with ⟨hqp, -⟩ | hq'
    · exact Or.inr hqp
    · exact Or.inl hq'

/-- A single-word value that fits a value type casts to a word type. -/
theorem castWordVal_some {structs : List (String × List Ty)} {x : H.Val} {fromTy toTy : Ty}
    (hto : toTy = .int 256 ∨ ∃ U, toTy = .ptr U) (hx : x.fitsIn structs fromTy = true) (hv : Ty.value fromTy = true) :
    ∃ z, castWordVal x fromTy toTy = some z := by
  by_cases hft : (fromTy == toTy) = true
  · exact ⟨x, by simp [castWordVal, hft]⟩
  · have hft' : (fromTy == toTy) = false := by simpa using hft
    rcases hto with rfl | ⟨U, rfl⟩
    · cases fromTy with
      | int a =>
        have ha : a ≠ 256 := by rintro rfl; simp at hft'
        have hw : a ∈ widths := by simpa [Ty.value] using hv
        have ha' : a < 256 := by
          simp [widths] at hw
          omega
        cases x with
        | int b v => simp [castWordVal, castOpVal, hft', ha', Ty.value, widths]
        | ptr b o => simp [Val.fitsIn, ha] at hx
        | agg fs => simp [Val.fitsIn, Ty.fieldTys] at hx
        | cref _ _ _ => simp [Val.fitsIn] at hx
      | ptr U =>
        cases x with
        | int b v => simp [castWordVal, castOpVal, hft', Ty.value, widths]
        | ptr b o => simp [castWordVal, castOpVal, hft', Ty.value, widths]
        | agg fs => simp [Val.fitsIn, Ty.fieldTys] at hx
        | cref _ _ _ => simp [Val.fitsIn] at hx
      | _ => simp [Ty.value] at hv
    · cases fromTy with
      | int a =>
        cases x with
        | int b v => simp [castWordVal, castOpVal, hft', Ty.value]
        | ptr b o => simp [castWordVal, castOpVal, hft', Ty.value]
        | agg fs => simp [Val.fitsIn, Ty.fieldTys] at hx
        | cref _ _ _ => simp [Val.fitsIn] at hx
      | ptr U' =>
        cases x with
        | int b v => simp [castWordVal, castOpVal, hft', Ty.value]
        | ptr b o => simp [castWordVal, castOpVal, hft', Ty.value]
        | agg fs => simp [Val.fitsIn, Ty.fieldTys] at hx
        | cref _ _ _ => simp [Val.fitsIn] at hx
      | _ => simp [Ty.value] at hv


/-! ## Writing a field -/

/-- What the table says of the lowered struct of the layout. -/
structure WCtx (structs' : List (String × List Ty)) (le : LoweredEnum) : Prop where
  hL : structs'.lookup le.loweredName = some (.int le.tagBits :: le.parts.map (·.2))
  hwt : ∀ p ∈ le.parts, wordType structs' sizeFuel p.2 = true

/-- The node a path reaches, if it is not of the type asked for and the type is a leaf, is `i256` or a pointer. -/
theorem path_node_leaf {structs' : List (String × List Ty)} {le : LoweredEnum} (hc : WCtx structs' le) {word : Nat}
    {ty : Ty} {path : List (Nat × Ty)} {i : Nat} {nodeTy : Ty} (hpath : le.path structs' word ty = some path)
    (hlast : path.getLast? = some (i, nodeTy)) (hne : nodeTy ≠ ty) : nodeTy = .int 256 ∨ ∃ U, nodeTy = .ptr U := by
  obtain ⟨U, hU, hne0, hUty, part, hpart, suf, hsuf⟩ := path_ty hc.hL hpath
  obtain ⟨j, hj⟩ := PathTy.last hU hne0
  have hUn : U = nodeTy := by
    rw [hj] at hlast
    exact (Prod.mk.inj (Option.some.inj hlast)).2
  subst hUn
  have hnf : U.fieldTys structs' = none := hUty.resolve_left hne
  exact WordTy.leaf (PathTy.wordTy hsuf (WordTy.of_wordType _ _ (hc.hwt part hpart))) hnf

theorem Leaves.value {structs' : List (String × List Ty)} {T : Ty} (h : Leaves structs' T)
    (hf : T.fieldTys structs' = none) : Ty.value T = true := by
  rcases Leaves.scalar h hf with ⟨k, rfl, hk⟩ | ⟨V, rfl⟩
  · simpa [Ty.value] using hk
  · rfl

theorem writePaths_leaf {structs' : List (String × List Ty)} {le : LoweredEnum} {n word w : Nat} {ty : Ty}
    {path : List (Nat × Ty)} {i : Nat} {nodeTy : Ty} (hw : wordsOf structs' ty = some w) (hw0 : w ≠ 0)
    (hpath : le.path structs' word ty = some path) (hlast : path.getLast? = some (i, nodeTy))
    (hleaf : nodeTy = ty ∨ ty.fieldTys structs' = none) :
    writePaths structs' le (n + 1) word ty = some [path.map (·.1)] := by
  rcases hleaf with rfl | hnc
  · simp [writePaths, hw, hw0, hpath, hlast]
  · by_cases hn : nodeTy = ty
    · subst hn; simp [writePaths, hw, hw0, hpath, hlast]
    · have hn' : (nodeTy == ty) = false := by simpa using hn
      simp [writePaths, hw, hw0, hpath, hlast, hn', hnc]

theorem writePaths_children {structs' : List (String × List Ty)} {le : LoweredEnum} {n word w : Nat} {ty : Ty}
    {path : List (Nat × Ty)} {i : Nat} {nodeTy : Ty} {cs : List Ty} (hw : wordsOf structs' ty = some w) (hw0 : w ≠ 0)
    (hpath : le.path structs' word ty = some path) (hlast : path.getLast? = some (i, nodeTy)) (hne : nodeTy ≠ ty)
    (hcs : ty.fieldTys structs' = some cs) :
    writePaths structs' le (n + 1) word ty = writePathsList structs' le n word cs := by
  have hn' : (nodeTy == ty) = false := by simpa using hne
  simp [writePaths, hw, hw0, hpath, hlast, hn', hne, hcs]

/-- The run of `write_word_value` of a field: from the output's value `o` of the field, a tree that holds, at the paths
    the layout gives, the words of the field. -/
def WRun {c' : H.Ctx} {I : ExecutionEnv} (C' : CallRel (HLang c' I)) (st' : H.State) (le : LoweredEnum) (n : Nat) : Prop :=
  WCtx c'.structs le → ∀ (word : Nat) (ty : Ty) (dest dest' : Part) (o : Operand) (X : H.Val) (zs zs' : List Nat)
    (out out' : List HStmt) (ps : List (List Nat)),
    writeWordF c'.structs le (n + 1) dest word ty (.op o) (zs, out) = .ok (dest', (zs', out')) →
    writePaths c'.structs le (n + 1) word ty = some ps → allWords c'.structs n ty = true →
    Leaves c'.structs ty → X.fitsIn c'.structs ty = true → zs.Nodup → (∀ z ∈ zs, o ≠ .var z) →
    dest.NotIn zs → ps.Pairwise IncN →
    (∀ q ∈ ps, ∀ l o', dest.at l = some (.value o') → IncN q (l.map (·.1))) →
    ∃ used new, Ran zs zs' out out' used new ∧ dest.Le dest' ∧ dest'.NotIn zs' ∧
      (∀ q o', dest'.at q = some (.value o') → dest.at q = some (.value o') ∨ q.map (·.1) ∈ ps) ∧
      RunsTo C' st' new (fun env => H.evalOp env o = some X)
        (fun env => ∀ v, dest'.Realizes env v → readWordVal c'.structs le (n + 1) word ty v = some X)

theorem evalOp_run {c' : H.Ctx} {I : ExecutionEnv} {st' : H.State} {env env₁ : HEnv} {o : Operand}
    {zs zs' : List Nat} {out out' : List HStmt} {used : List Nat} {new : List HStmt}
    (hran : Ran zs zs' out out' used new) (hp : PRun c' I st' env new env₁) (ho : ∀ z ∈ zs, o ≠ .var z) :
    H.evalOp env₁ o = H.evalOp env o :=
  evalOp_agree (fun z hz => ho z (hran.defs_mem z hz)) hp.agree

theorem Part.Realizes.back_run {c' : H.Ctx} {I : ExecutionEnv} {st' : H.State} {env env₁ : HEnv} {P : Part} {v : H.Val}
    {zs zs' : List Nat} {out out' : List HStmt} {used : List Nat} {new : List HStmt}
    (hran : Ran zs zs' out out' used new) (hp : PRun c' I st' env new env₁) (hP : P.NotIn zs)
    (h : P.Realizes env₁ v) : P.Realizes env v :=
  Part.Realizes.back hp.agree hran.defs_mem hP h

theorem Part.NotIn.zs_of {zs : List Nat} {P : Part} (h : P.NotIn zs) {zs' : List Nat} (hs : ∀ z ∈ zs', z ∈ zs) :
    P.NotIn zs' := Part.NotIn.mono h hs

/-- Writing the children of a field, one after the other. -/
theorem writeFold_run {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State}
    {le : LoweredEnum} (hc : WCtx c'.structs le) (m : Nat) (ih : WRun C' st' le m) (o : Operand) (xsAll : List H.Val)
    (F : Part × Nat → Ty × Nat → GM (Part × Nat))
    (hF : ∀ d at_ child idx s₀ r, F (d, at_) (child, idx) s₀ = .ok r →
      ∃ cv d' cw s₁ s₂, extractG o idx child s₀ = .ok (cv, s₁) ∧
        writeWordF c'.structs le (m + 1) d at_ child (.op cv) s₁ = .ok (d', s₂) ∧ wordsOf c'.structs child = some cw ∧
        r = ((d', at_ + cw), s₂)) :
    ∀ (cs : List Ty) (k at_ : Nat) (xs : List H.Val) (dest dest' : Part) (atE : Nat) (zs zs' : List Nat)
      (out out' : List HStmt) (ps : List (List Nat)),
      (cs.zipIdx k).foldlM F (dest, at_) (zs, out) = .ok ((dest', atE), (zs', out')) →
      writePathsList c'.structs le (m + 1) at_ cs = some ps →
      (∀ c ∈ cs, allWords c'.structs m c = true) → (∀ c ∈ cs, Leaves c'.structs c) →
      cs.length = xs.length → (∀ j, xsAll[k + j]? = xs[j]?) →
      (∀ (j : Nat) (c : Ty) (x : H.Val), cs[j]? = some c → xs[j]? = some x → x.fitsIn c'.structs c = true) →
      zs.Nodup → (∀ z ∈ zs, o ≠ .var z) → dest.NotIn zs → ps.Pairwise IncN →
      (∀ q ∈ ps, ∀ l o', dest.at l = some (.value o') → IncN q (l.map (·.1))) →
      ∃ used new, Ran zs zs' out out' used new ∧ dest.Le dest' ∧ dest'.NotIn zs' ∧
        (∀ q o', dest'.at q = some (.value o') → dest.at q = some (.value o') ∨ q.map (·.1) ∈ ps) ∧
        RunsTo C' st' new (fun env => H.evalOp env o = some (.agg xsAll))
          (fun env => ∀ v, dest'.Realizes env v → ReadsAll c'.structs le (m + 1) v cs at_ xs)
  | [], k, at_, xs, dest, dest', atE, zs, zs', out, out', ps, hfold, hps, hall, hlf, hlen, hxk, hfx, hnd, hsrc, hdest,
      hpw, hinc => by
    simp only [List.zipIdx_nil, List.foldlM_nil] at hfold
    obtain ⟨hr, hs⟩ := GM.pure_ok hfold
    simp only [Prod.mk.injEq] at hr hs
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨rfl, rfl⟩ := hs
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    refine ⟨[], [], Ran.refl _ _, Part.Le.refl _, hdest, fun q o' hq => Or.inl hq, ?_⟩
    exact RunsTo.mono (RunsTo.refl (pre := fun env => H.evalOp env o = some (.agg xsAll))) (fun _ h => h)
      fun env _ v _ => by simp [ReadsAll, hxs]
  | _ :: _, k, at_, [], dest, dest', atE, zs, zs', out, out', ps, hfold, hps, hall, hlf, hlen, hxk, hfx, hnd, hsrc, hdest,
      hpw, hinc => by simp at hlen
  | c :: cs', k, at_, x :: xs', dest, dest', atE, zs, zs', out, out', ps, hfold, hps, hall, hlf, hlen, hxk, hfx, hnd,
      hsrc, hdest, hpw, hinc => by
    rw [List.zipIdx_cons, List.foldlM_cons] at hfold
    obtain ⟨⟨d₁, at₁⟩, sB, hF1, htail⟩ := GM.bind_ok hfold
    obtain ⟨cv, d₁, cw, ⟨zsA, outA⟩, ⟨zs₂, out₂⟩, hext, hwr, hcw, hr⟩ := hF _ _ _ _ _ _ hF1
    simp only [Prod.mk.injEq] at hr
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hr
    obtain ⟨zc, rfl, hranE⟩ := single_ran hext
    have hzs : zs = zc :: zsA := by simpa using hranE.1
    have hndA : zsA.Nodup := (List.nodup_cons.mp (hzs ▸ hnd)).2
    have hzcA : zc ∉ zsA := (List.nodup_cons.mp (hzs ▸ hnd)).1
    have hsubA : ∀ z ∈ zsA, z ∈ zs := fun z hz => hzs ▸ List.mem_cons_of_mem _ hz
    obtain ⟨psc, rest, hpsc, hrest, rfl⟩ : ∃ psc rest, writePaths c'.structs le (m + 1) at_ c = some psc ∧
        writePathsList c'.structs le (m + 1) (at_ + cw) cs' = some rest ∧ ps = psc ++ rest := by
      cases h1 : writePaths c'.structs le (m + 1) at_ c with
      | none => simp [writePathsList, h1] at hps
      | some psc =>
        cases h2 : writePathsList c'.structs le (m + 1) (at_ + cw) cs' with
        | none => simp [writePathsList, h1, hcw, h2] at hps
        | some rest =>
          simp [writePathsList, h1, hcw, h2] at hps
          exact ⟨psc, rest, rfl, rfl, hps.symm⟩
    have hpw' := List.pairwise_append.mp hpw
    obtain ⟨used₁, new₁, hran₁, hle₁, hnot₁, hleaf₁, hrt₁⟩ := ih hc at_ c dest d₁ (.var zc) x zsA zs₂ outA out₂ psc hwr
      hpsc (hall c (List.mem_cons_self ..)) (hlf c (List.mem_cons_self ..)) (hfx 0 c x rfl rfl) hndA
      (fun z hz h => hzcA (by obtain rfl := Operand.var.inj h; exact hz)) (hdest.mono hsubA) hpw'.1
      (fun q hq l o' hl => hinc q (List.mem_append_left _ hq) l o' hl)
    have hnd₂ : zs₂.Nodup := by
      have h := hndA
      rw [hran₁.1] at h
      exact (List.nodup_append.mp h).2.1
    have hsub₂ : ∀ z ∈ zs₂, z ∈ zs := fun z hz => hsubA z (hran₁.mono_supply z hz)
    obtain ⟨used₂, new₂, hran₂, hle₂, hnot₂, hleaf₂, hrt₂⟩ := writeFold_run hc m ih o xsAll F hF cs' (k + 1) (at_ + cw)
      xs' d₁ dest' atE zs₂ zs' out₂ out' rest htail hrest
      (fun c₀ hc₀ => hall c₀ (List.mem_cons_of_mem _ hc₀)) (fun c₀ hc₀ => hlf c₀ (List.mem_cons_of_mem _ hc₀))
      (by simpa using hlen)
      (fun j => by
        have h := hxk (j + 1)
        rw [show k + (j + 1) = k + 1 + j by omega] at h
        simpa using h)
      (fun j c₀ x₀ hc₀ hx₀ => hfx (j + 1) c₀ x₀ (by simpa using hc₀) (by simpa using hx₀))
      hnd₂ (fun z hz => hsrc z (hsub₂ z hz)) hnot₁ hpw'.2.1
      (by
        intro q hq l o' hl
        rcases hleaf₁ l o' hl with h | h
        · exact hinc q (List.mem_append_right _ hq) l o' h
        · have := hpw'.2.2 _ h q hq
          exact ⟨this.2, this.1⟩)
    refine ⟨[zc] ++ (used₁ ++ used₂), [⟨[(zc, c)], .extractConst o k⟩] ++ (new₁ ++ new₂),
      hranE.trans (hran₁.trans hran₂), hle₁.trans hle₂, hnot₂, ?_, ?_⟩
    · intro q o' hq
      rcases hleaf₂ q o' hq with h | h
      · rcases hleaf₁ q o' h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (List.mem_append_left _ h')
      · exact Or.inr (List.mem_append_right _ h)
    · intro env hev rest' bo hx
      simp only [List.singleton_append, List.cons_append, List.append_assoc] at hx
      have hi : H.stepInst c' I env st' (.extractConst o k) = .ok [x] st' := by
        have hxk0 : xsAll[k]? = some x := by simpa using hxk 0
        simp [H.stepInst, hev, hxk0]
      obtain ⟨env₁, hpE, hev₁, hx₁⟩ := single_exec (by simp [HInst.noAlloc]) (by intro g as h; cases h) hi hx
      obtain ⟨env₂, hp₁, hq₁, hx₂⟩ := hrt₁ env₁ hev₁ (new₂ ++ rest') bo hx₁
      have hev₂ : H.evalOp env₂ o = some (.agg xsAll) := by
        rw [evalOp_run hran₁ hp₁ (fun z hz => hsrc z (hsubA z hz)), evalOp_run hranE hpE hsrc]
        exact hev
      obtain ⟨env₃, hp₂, hq₂, hx₃⟩ := hrt₂ env₂ hev₂ rest' bo hx₂
      refine ⟨env₃, hpE.append (hp₁.append hp₂), ?_, hx₃⟩
      intro v hv
      have hv₂ : d₁.Realizes env₂ v := Part.Realizes.back_run hran₂ hp₂ hnot₁ (Part.Realizes.of_le hle₂ hv)
      simp only [ReadsAll]
      exact ⟨hq₁ v hv₂, cw, hcw, hq₂ v hv⟩

theorem agg_of_fits {structs : List (String × List Ty)} {T : Ty} {cs : List Ty} {X : H.Val}
    (hT : T.fieldTys structs = some cs) (h : X.fitsIn structs T = true) : ∃ xs, X = .agg xs := by
  cases X with
  | agg xs => exact ⟨xs, rfl⟩
  | int b v =>
    exfalso
    cases T <;> simp [Ty.fieldTys] at hT <;> simp [Val.fitsIn] at h
  | ptr b o =>
    exfalso
    cases T <;> simp [Ty.fieldTys] at hT <;> simp [Val.fitsIn] at h
  | cref t b o =>
    exfalso
    cases T <;> simp [Ty.fieldTys] at hT <;> simp [Val.fitsIn] at h

theorem writeWordF_run_step {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State}
    (le : LoweredEnum) (n : Nat) (ih : ∀ m, n = m + 1 → WRun C' st' le m) : WRun C' st' le n := by
  intro hc word ty dest dest' o X zs zs' out out' ps hrun hps hall hleaf hfit hnd hsrc hdest hpw hinc
  obtain ⟨w, hw, hcase⟩ := writeWordF_inv hrun
  obtain ⟨w', hw', hwpos⟩ := allWords_pos hall
  have hww : w = w' := Option.some.inj (hw.symm.trans hw')
  subst hww
  have hw0 : w ≠ 0 := by omega
  rcases hcase with ⟨h0, -⟩ | ⟨-, path, nodeTy, i, hpath, hlast, hC | hD | hE⟩
  · exact absurd h0 hw0
  · -- the node is of the type of the field
    obtain ⟨rfl, hset, hs⟩ := hC
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hps' : ps = [path.map (·.1)] :=
      Option.some.inj (hps.symm.trans (writePaths_leaf (n := n) hw hw0 hpath hlast (Or.inl rfl)))
    subst hps'
    obtain ⟨hle, hnot, hleaf'⟩ := set_facts hset (fun l o' hl => hinc _ (List.mem_singleton_self _) l o' hl) hdest hsrc
    refine ⟨[], [], Ran.refl _ _, hle, hnot, fun q o' hq => ?_, ?_⟩
    · rcases hleaf' q o' hq with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · intro env hev rest bo hx
      refine ⟨env, .nil, ?_, hx⟩
      intro v hv
      rw [readWordVal_leaf hw hw0 hpath hlast]
      obtain ⟨y, hy, hxp⟩ := hv path o (Part.set_at hset)
      rw [hev] at hy
      cases hy
      exact hxp
  · -- a leaf cast to the node
    obtain ⟨hne, hnc, o', ⟨zs₁, out₁⟩, hcast, hset, hs⟩ := hD
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    have hto := path_node_leaf hc hpath hlast hne
    have hv := Leaves.value hleaf hnc
    obtain ⟨z, hz⟩ := castWordVal_some hto hfit hv
    obtain ⟨used, new, hran, hfrom, hexec⟩ := castWordG_run (c' := c') (I := I) (C' := C') (st' := st') o ty nodeTy X z zs
      zs' out out' o' hcast hz
    have hps' : ps = [path.map (·.1)] :=
      Option.some.inj (hps.symm.trans (writePaths_leaf (n := n) hw hw0 hpath hlast (Or.inr hnc)))
    subst hps'
    have ho' : ∀ z' ∈ zs', o' ≠ .var z' := by
      intro z' hz' h
      rcases hfrom with rfl | ⟨zc, hzc, rfl⟩
      · exact hsrc z' (hran.mono_supply z' hz') h
      · obtain rfl := Operand.var.inj h
        exact (List.nodup_append.mp (hran.1 ▸ hnd)).2.2 zc hzc zc hz' rfl
    obtain ⟨hle, hnot, hleaf'⟩ := set_facts hset (fun l o'' hl => hinc _ (List.mem_singleton_self _) l o'' hl)
      (hdest.mono hran.mono_supply) ho'
    refine ⟨used, new, hran, hle, hnot, fun q o'' hq => ?_, ?_⟩
    · rcases hleaf' q o'' hq with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · intro env hev rest bo hx
      obtain ⟨env₁, hp, hev₁, hx₁⟩ := hexec env hev rest bo hx
      refine ⟨env₁, hp, ?_, hx₁⟩
      intro v hrv
      rw [readWordVal_cast hw hw0 hpath hlast hne hnc]
      obtain ⟨y, hy, hxp⟩ := hrv path o' (Part.set_at hset)
      rw [hev₁] at hy
      cases hy
      rw [hxp, Option.bind_some]
      exact castWordVal_roundtrip hto hnc (by rw [hw]; intro h; exact hw0 (Option.some.inj h)) hv hfit hz
  · -- a field of several words, written child by child
    obtain ⟨hne, cs, hcs, F, atE, hF, hfold⟩ := hE
    cases n with
    | zero =>
      simp only [allWords, hw] at hall
      simp [hcs] at hall
    | succ m =>
      have ihm := ih m rfl
      have hall' : ∀ c ∈ cs, allWords c'.structs m c = true := by
        simp only [allWords, hw, hcs, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hall
        exact hall.2
      have hleaves : ∀ c ∈ cs, Leaves c'.structs c := by
        cases hleaf with
        | int _ _ => simp [Ty.fieldTys] at hcs
        | ptr _ => simp [Ty.fieldTys] at hcs
        | node h1 h2 =>
          rw [hcs] at h1
          obtain rfl := Option.some.inj h1
          exact h2
      obtain ⟨xs, rfl⟩ := agg_of_fits hcs hfit
      rw [Val.fitsIn_agg_of_fieldTys hcs] at hfit
      obtain ⟨hlen, hz⟩ := fitsEach_spec hfit
      have hps' : writePathsList c'.structs le (m + 1) word cs = some ps :=
        (writePaths_children (n := m + 1) hw hw0 hpath hlast hne hcs).symm.trans hps
      obtain ⟨used, new, hran, hle, hnot, hleaf', hrt⟩ := writeFold_run hc m ihm o xs F hF cs 0 word xs dest dest' atE
        zs zs' out out' ps hfold hps' hall' hleaves hlen (fun j => by simp)
        (fun j c₀ x₀ hc₀ hx₀ => hz (c₀, x₀) (by
          rw [List.mem_iff_getElem?]
          exact ⟨j, by simp [List.getElem?_zip_eq_some, hc₀, hx₀]⟩)) hnd hsrc hdest hpw hinc
      refine ⟨used, new, hran, hle, hnot, hleaf', RunsTo.mono hrt (fun _ h => h) ?_⟩
      intro env hq v hv
      exact readWordVal_children hw hw0 hpath hlast hne hcs (hq v hv)

theorem writeWordF_run {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State}
    (le : LoweredEnum) : ∀ n, WRun C' st' le n := by
  intro n
  induction n with
  | zero => exact writeWordF_run_step le 0 (fun m h => by cases h)
  | succ k ih => exact writeWordF_run_step le (k + 1) (fun m h => by obtain rfl := Nat.succ.inj h; exact ih)

/-! ## Writing the fields of a variant -/

theorem path_head {structs' : List (String × List Ty)} {le : LoweredEnum} {word : Nat} {ty : Ty}
    {p : List (Nat × Ty)} (h : le.path structs' word ty = some p) : ∃ k rest, 0 < k ∧ p.map (·.1) = k :: rest := by
  unfold LoweredEnum.path at h
  simp only at h
  split at h
  · cases h
  · cases h
  · rename_i part start node hpart hget
    obtain ⟨suf, U, rfl, hsuf, hU⟩ := go_ty _ _ _ _ _ h
    exact ⟨_, suf.map (·.1), Nat.pos_of_ne_zero hget, by simp⟩

theorem writePaths_heads {structs' : List (String × List Ty)} {le : LoweredEnum} :
    ∀ (n word : Nat) (ty : Ty) (ps : List (List Nat)), writePaths structs' le n word ty = some ps →
      ∀ q ∈ ps, ∃ k r, 0 < k ∧ q = k :: r := by
  intro n
  induction n with
  | zero => intro word ty ps h; simp [writePaths] at h
  | succ n ih =>
    have hlist : ∀ (cs : List Ty) (word : Nat) (ps : List (List Nat)), writePathsList structs' le n word cs = some ps →
        ∀ q ∈ ps, ∃ k r, 0 < k ∧ q = k :: r := by
      intro cs
      induction cs with
      | nil => intro word ps h q hq; simp [writePathsList] at h; subst h; simp at hq
      | cons c cs ihc =>
        intro word ps h q hq
        cases h1 : writePaths structs' le n word c with
        | none => simp [writePathsList, h1] at h
        | some psc =>
          cases h2 : wordsOf structs' c with
          | none => simp [writePathsList, h1, h2] at h
          | some cw =>
            cases h3 : writePathsList structs' le n (word + cw) cs with
            | none => simp [writePathsList, h1, h2, h3] at h
            | some rest =>
              simp [writePathsList, h1, h2, h3] at h
              subst h
              rcases List.mem_append.mp hq with hq | hq
              · exact ih word c psc h1 q hq
              · exact ihc (word + cw) rest h3 q hq
    intro word ty ps h q hq
    cases hw : wordsOf structs' ty with
    | none => simp [writePaths, hw] at h
    | some w =>
      by_cases hw0 : w = 0
      · subst hw0
        simp [writePaths, hw] at h
        subst h
        simp at hq
      · cases hp : le.path structs' word ty with
        | none => simp [writePaths, hw, hw0, hp] at h
        | some path =>
          cases hl : path.getLast? with
          | none => simp [writePaths, hw, hw0, hp, hl] at h
          | some pr =>
            obtain ⟨i, nodeTy⟩ := pr
            by_cases hn : nodeTy = ty
            · subst hn
              simp [writePaths, hw, hw0, hp, hl] at h
              subst h
              simp only [List.mem_singleton] at hq
              subst hq
              exact path_head hp
            · have hn' : (nodeTy == ty) = false := by simpa using hn
              cases hf : ty.fieldTys structs' with
              | none =>
                simp [writePaths, hw, hw0, hp, hl, hn', hf] at h
                subst h
                simp only [List.mem_singleton] at hq
                subst hq
                exact path_head hp
              | some cs =>
                simp [writePaths, hw, hw0, hp, hl, hn', hf, hn] at h
                exact hlist cs word ps h q hq

/-- The tree of a variant's tag: the tag at the first part. -/
theorem root_facts {structs' : List (String × List Ty)} {le : LoweredEnum} {V : Nat} {root : Part}
    (h : Part.unset.set structs' (.struct le.loweredName) [(0, .int le.tagBits)] (.imm le.tagBits V) = .ok root) :
    (∀ l o', root.at l = some (.value o') → l.map (·.1) = [0]) ∧ ∀ zs, root.NotIn zs := by
  constructor
  · intro l o' hl
    rcases Part.set_leaves h hl with ⟨hq, -⟩ | hq
    · simpa using hq
    · exact (Part.unset_at_value hq).elim
  · intro zs q o' hq z hz hc
    rcases Part.set_leaves h hq with ⟨-, rfl⟩ | hq
    · cases hc
    · exact (Part.unset_at_value hq).elim

theorem root_inc {q : List Nat} {l : List (Nat × Ty)} (hq : ∃ k r, 0 < k ∧ q = k :: r) (hl : l.map (·.1) = [0]) :
    IncN q (l.map (·.1)) := by
  obtain ⟨k, r, hk, rfl⟩ := hq
  rw [hl]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (List.prefix_iff_eq_take.mp h)
    simp at this
    omega
  · have := (List.prefix_iff_eq_take.mp h)
    simp at this
    omega

theorem writeWordF_zero {structs' : List (String × List Ty)} {le : LoweredEnum} {n : Nat} {dest dest' : Part}
    {word : Nat} {ty : Ty} {a : AggArg} {s s' : List Nat × List HStmt} (hw : wordsOf structs' ty = some 0)
    (h : writeWordF structs' le (n + 1) dest word ty a s = .ok (dest', s')) : dest' = dest ∧ s' = s := by
  rw [writeWordF] at h
  simp only [hw, beq_self_eq_true, ↓reduceIte] at h
  exact GM.pure_ok h

/-- A field of the variant: no words, or an operand of the output and its value, which fits the type. -/
def WriteOk (structs' : List (String × List Ty)) (wt : Nat × Ty) (a : AggArg) : Option (Operand × H.Val) → Prop
  | none => wordsOf structs' wt.2 = some 0
  | some (o, y) => a = .op o ∧ y.fitsIn structs' wt.2 = true ∧ allWords structs' (sizeFuel - 1) wt.2 = true ∧
      Leaves structs' wt.2

/-- Each field with an operand is read from the value as the operand's value. -/
def ReadsFields (structs' : List (String × List Ty)) (le : LoweredEnum) (v : H.Val) :
    List ((Nat × Ty) × AggArg) → List (Option (Operand × H.Val)) → Prop
  | [], [] => True
  | _ :: fas, none :: ois => ReadsFields structs' le v fas ois
  | ((w, t), _) :: fas, some (_, y) :: ois => readWordVal structs' le sizeFuel w t v = some y ∧
      ReadsFields structs' le v fas ois
  | _, _ => False

theorem writeFields_run {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State}
    {le : LoweredEnum} (hc : WCtx c'.structs le) (hW : WRun C' st' le (sizeFuel - 1))
    (F : Part → (Nat × Ty) × AggArg → GM Part)
    (hF : ∀ d p s r, F d p s = .ok r → writeWordF c'.structs le sizeFuel d p.1.1 p.1.2 p.2 s = .ok r) :
    ∀ (fas : List ((Nat × Ty) × AggArg)) (ois : List (Option (Operand × H.Val))) (pss : List (List (List Nat)))
      (dest dest' : Part) (zs zs' : List Nat) (out out' : List HStmt),
      fas.foldlM F dest (zs, out) = .ok (dest', (zs', out')) → fas.length = ois.length →
      (fas.map Prod.fst).mapM (fun wt => writePaths c'.structs le sizeFuel wt.1 wt.2) = some pss →
      pss.flatten.Pairwise IncN →
      (∀ (j : Nat) (wt : Nat × Ty) (a : AggArg) (oi : Option (Operand × H.Val)), fas[j]? = some (wt, a) →
        ois[j]? = some oi → WriteOk c'.structs wt a oi) →
      zs.Nodup → (∀ oi ∈ ois, ∀ o y, oi = some (o, y) → ∀ z ∈ zs, o ≠ .var z) → dest.NotIn zs →
      (∀ q ∈ pss.flatten, ∀ l o', dest.at l = some (.value o') → IncN q (l.map (·.1))) →
      ∃ used new, Ran zs zs' out out' used new ∧ dest.Le dest' ∧ dest'.NotIn zs' ∧
        (∀ q o', dest'.at q = some (.value o') → dest.at q = some (.value o') ∨ q.map (·.1) ∈ pss.flatten) ∧
        RunsTo C' st' new (fun env => ∀ o y, some (o, y) ∈ ois → H.evalOp env o = some y)
          (fun env => ∀ v, dest'.Realizes env v → ReadsFields c'.structs le v fas ois)
  | [], ois, pss, dest, dest', zs, zs', out, out', hfold, hlen, hpm, hpw, hfo, hnd, hops, hdest, hinc => by
    simp only [List.foldlM_nil] at hfold
    obtain ⟨hr, hs⟩ := GM.pure_ok hfold
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain rfl := hr
    have hois : ois = [] := List.length_eq_zero_iff.mp (by simpa using hlen.symm)
    subst hois
    refine ⟨[], [], Ran.refl _ _, Part.Le.refl _, hdest, fun q o' hq => Or.inl hq, ?_⟩
    exact RunsTo.mono (RunsTo.refl (pre := fun env => ∀ o y, some (o, y) ∈ ([] : List (Option (Operand × H.Val))) →
      H.evalOp env o = some y)) (fun _ h => h) fun env _ v _ => by simp [ReadsFields]
  | _ :: _, [], pss, dest, dest', zs, zs', out, out', hfold, hlen, hpm, hpw, hfo, hnd, hops, hdest, hinc => by
    simp at hlen
  | ((w, t), a) :: fas', oi :: ois', pss, dest, dest', zs, zs', out, out', hfold, hlen, hpm, hpw, hfo, hnd, hops,
      hdest, hinc => by
    rw [List.foldlM_cons] at hfold
    obtain ⟨d₁, ⟨zsB, outB⟩, hF1, htail⟩ := GM.bind_ok hfold
    have hwr := hF _ _ _ _ hF1
    simp only at hwr
    -- the paths
    obtain ⟨ps, pss', hps, hpm', rfl⟩ : ∃ ps pss', writePaths c'.structs le sizeFuel w t = some ps ∧
        (fas'.map Prod.fst).mapM (fun wt => writePaths c'.structs le sizeFuel wt.1 wt.2) = some pss' ∧
        pss = ps :: pss' := by
      simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hpm
      obtain ⟨ps, hps, pss', hpm', rfl⟩ := hpm
      exact ⟨ps, pss', hps, hpm', rfl⟩
    simp only [List.flatten_cons] at hpw hinc
    have hpw' := List.pairwise_append.mp hpw
    have hfo0 := hfo 0 (w, t) a oi rfl rfl
    have hlen' : fas'.length = ois'.length := by simpa using hlen
    have hfo' : ∀ (j : Nat) (wt : Nat × Ty) (a : AggArg) (oi : Option (Operand × H.Val)), fas'[j]? = some (wt, a) →
        ois'[j]? = some oi → WriteOk c'.structs wt a oi :=
      fun j wt a' oi' h1 h2 => hfo (j + 1) wt a' oi' (by simpa using h1) (by simpa using h2)
    cases oi with
    | none =>
      -- no words: nothing is written
      obtain ⟨hd, hs⟩ := writeWordF_zero (n := sizeFuel - 1) (le := le) hfo0 hwr
      rw [hd, hs] at htail
      obtain ⟨used, new, hran, hle, hnot, hleaf, hrt⟩ := writeFields_run hc hW F hF fas' ois' pss' dest dest' zs zs' out out'
        htail hlen' hpm' hpw'.2.1 hfo' hnd (fun oi' hoi' => hops oi' (List.mem_cons_of_mem _ hoi')) hdest
        (fun q hq => hinc q (List.mem_append_right _ hq))
      refine ⟨used, new, hran, hle, hnot, fun q o' hq => ?_, RunsTo.mono hrt ?_ ?_⟩
      · rcases hleaf q o' hq with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_append_right _ h)
      · intro env h o y hy
        exact h o y (List.mem_cons_of_mem _ hy)
      · intro env h v hv
        simpa [ReadsFields] using h v hv
    | some oy =>
      obtain ⟨o, y⟩ := oy
      obtain ⟨rfl, hfit, hall, hleaf⟩ := hfo0
      have hsrc : ∀ z ∈ zs, o ≠ .var z := hops (some (o, y)) (List.mem_cons_self ..) o y rfl
      obtain ⟨used₁, new₁, hran₁, hle₁, hnot₁, hleaf₁, hrt₁⟩ := hW hc w t dest d₁ o y zs zsB out outB ps hwr hps hall hleaf
        hfit hnd hsrc hdest hpw'.1 (fun q hq l o' hl => hinc q (List.mem_append_left _ hq) l o' hl)
      have hndB : zsB.Nodup := by
        have h := hnd
        rw [hran₁.1] at h
        exact (List.nodup_append.mp h).2.1
      have hops' : ∀ oi ∈ ois', ∀ o y, oi = some (o, y) → ∀ z ∈ zsB, o ≠ .var z :=
        fun oi hoi o' y' h z hz => hops oi (List.mem_cons_of_mem _ hoi) o' y' h z (hran₁.mono_supply z hz)
      obtain ⟨used₂, new₂, hran₂, hle₂, hnot₂, hleaf₂, hrt₂⟩ := writeFields_run hc hW F hF fas' ois' pss' d₁ dest' zsB zs'
        outB out' htail hlen' hpm' hpw'.2.1 hfo' hndB hops' hnot₁
        (by
          intro q hq l o' hl
          rcases hleaf₁ l o' hl with h | h
          · exact hinc q (List.mem_append_right _ hq) l o' h
          · have := hpw'.2.2 _ h q hq
            exact ⟨this.2, this.1⟩)
      refine ⟨used₁ ++ used₂, new₁ ++ new₂, hran₁.trans hran₂, hle₁.trans hle₂, hnot₂, ?_, ?_⟩
      · intro q o' hq
        rcases hleaf₂ q o' hq with h | h
        · rcases hleaf₁ q o' h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (List.mem_append_left _ h')
        · exact Or.inr (List.mem_append_right _ h)
      · intro env hev rest bo hx
        rw [List.append_assoc] at hx
        obtain ⟨env₁, hp₁, hq₁, hx₁⟩ := hrt₁ env (hev o y (List.mem_cons_self ..)) (new₂ ++ rest) bo hx
        have hev₁ : ∀ o' y', some (o', y') ∈ ois' → H.evalOp env₁ o' = some y' := by
          intro o' y' hm
          rw [evalOp_run hran₁ hp₁ (fun z hz => hops (some (o', y')) (List.mem_cons_of_mem _ hm) o' y' rfl z hz)]
          exact hev o' y' (List.mem_cons_of_mem _ hm)
        obtain ⟨env₂, hp₂, hq₂, hx₂⟩ := hrt₂ env₁ hev₁ rest bo hx₁
        refine ⟨env₂, hp₁.append hp₂, fun v hv => ?_, hx₂⟩
        have hv₁ : d₁.Realizes env₁ v := Part.Realizes.back_run hran₂ hp₂ hnot₁ (Part.Realizes.of_le hle₂ hv)
        simp only [ReadsFields]
        exact ⟨hq₁ v hv₁, hq₂ v hv⟩

/-! ## `enum.make`, unfolded -/

theorem enumMakeG_inv {structs' : List (String × List Ty)} {le : LoweredEnum} {V : Nat} {args : List AggArg}
    {o : Operand} {s s' : List Nat × List HStmt} (h : enumMakeG structs' le V args s = .ok (o, s')) :
    ∃ wfs root dest s₁, ∃ F : Part → (Nat × Ty) × AggArg → GM Part,
      le.fields[V]? = some wfs ∧ wfs.length = args.length ∧
      Part.unset.set structs' (.struct le.loweredName) [(0, .int le.tagBits)] (.imm le.tagBits V) = .ok root ∧
      (∀ d p s r, F d p s = .ok r → writeWordF structs' le sizeFuel d p.1.1 p.1.2 p.2 s = .ok r) ∧
      (wfs.zip args).foldlM F root s = .ok (dest, s₁) ∧ dest.build structs' (.struct le.loweredName) s₁ = .ok (.op o, s') := by
  unfold enumMakeG at h
  cases hf : le.fields[V]? with
  | none => simp [hf, GM.throw_apply] at h
  | some wfs =>
    simp only [hf] at h
    by_cases hl : (wfs.length == args.length) = true
    · simp only [hl, ↓reduceIte] at h
      obtain ⟨root, s₀, h0, h1⟩ := GM.bind_ok h
      have h0' : (Part.unset.set structs' (.struct le.loweredName) [(0, .int le.tagBits)] (.imm le.tagBits V)).map
          (fun a => (a, (s.1, s.2))) = .ok (root, s₀) := h0
      cases hs : Part.unset.set structs' (.struct le.loweredName) [(0, .int le.tagBits)] (.imm le.tagBits V) with
      | error e => simp [hs, Except.map] at h0'
      | ok r =>
        simp only [hs, Except.map, Except.ok.injEq, Prod.mk.injEq] at h0'
        obtain ⟨rfl, rfl⟩ := h0'
        obtain ⟨dest, s₁, h2, h3⟩ := GM.bind_ok h1
        obtain ⟨a, s₂, h4, h5⟩ := GM.bind_ok h3
        cases a with
        | zero t => simp [GM.throw_apply] at h5
        | op o' =>
          obtain ⟨rfl, hs'⟩ := GM.pure_ok h5
          refine ⟨wfs, r, dest, s₁, _, rfl, by simpa using hl, rfl, ?_, h2, ?_⟩
          · intro d p s r' h; exact h
          · rw [hs']; exact h4
    · simp only [hl, Bool.false_eq_true, ↓reduceIte, GM.bind_apply, GM.throw_apply] at h
      cases h

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ r, ∃ a ∈ l, f a = some x
  | [], r, h, x, hx => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp at hx
  | a :: l, r, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, List.mem_cons_self .., hy⟩
    · obtain ⟨a', ha', h'⟩ := mapM_some_mem hys x hx
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem evalOp_imm (env : HEnv) (w n : Nat) : H.evalOp env (.imm w n) = some (.int w n) := by
  simp [H.evalOp]

theorem enumMakeG_run {c' : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c' I)} {st' : H.State}
    {le : LoweredEnum} (hc : WCtx c'.structs le) {V : Nat} {args : List AggArg} {wfs : List (Nat × Ty)}
    {ois : List (Option (Operand × H.Val))} {pss : List (List (List Nat))} {zs zs' : List Nat} {out' : List HStmt}
    {o : Operand} (hrun : enumMakeG c'.structs le V args (zs, []) = .ok (o, (zs', out')))
    (hwfs : le.fields[V]? = some wfs) (hlen : wfs.length = args.length) (hlen' : wfs.length = ois.length)
    (hfo : ∀ (j : Nat) (wt : Nat × Ty) (a : AggArg) (oi : Option (Operand × H.Val)), (wfs.zip args)[j]? = some (wt, a) →
      ois[j]? = some oi → WriteOk c'.structs wt a oi)
    (hpm : wfs.mapM (fun wt => writePaths c'.structs le sizeFuel wt.1 wt.2) = some pss) (hpw : pss.flatten.Pairwise IncN)
    (hnd : zs.Nodup) (hops : ∀ oi ∈ ois, ∀ o y, oi = some (o, y) → ∀ z ∈ zs, o ≠ .var z) :
    ∃ used new, Ran zs zs' [] out' used new ∧
      RunsTo C' st' new (fun env => ∀ o y, some (o, y) ∈ ois → H.evalOp env o = some y) (fun env =>
        ∃ ys, H.evalOp env o = some (.agg (.int le.tagBits V :: ys)) ∧
          (H.Val.agg (.int le.tagBits V :: ys)).fitsIn c'.structs (.struct le.loweredName) = true ∧
          ReadsFields c'.structs le (.agg (.int le.tagBits V :: ys)) (wfs.zip args) ois) := by
  obtain ⟨wfs₀, root, dest, s₁, F, hf, hl₀, hroot, hF, hfold, hbuild⟩ := enumMakeG_inv hrun
  obtain rfl : wfs = wfs₀ := (Option.some.inj (hf.symm.trans hwfs)).symm
  obtain ⟨zsB, outB⟩ := s₁
  have hzip : ((wfs.zip args).map Prod.fst) = wfs := by
    rw [List.map_fst_zip]; omega
  obtain ⟨hrleaf, hrnot⟩ := root_facts hroot
  have hheads : ∀ q ∈ pss.flatten, ∃ k r, 0 < k ∧ q = k :: r := by
    intro q hq
    obtain ⟨ps, hps, hqps⟩ := List.mem_flatten.mp hq
    obtain ⟨wt, hwt, hw⟩ := mapM_some_mem hpm ps hps
    exact writePaths_heads _ _ _ _ hw q hqps
  obtain ⟨used₁, new₁, hran₁, hle₁, hnot₁, hleaf₁, hrt₁⟩ := writeFields_run hc (writeWordF_run le (sizeFuel - 1)) F hF
    (wfs.zip args) ois pss root dest zs zsB [] outB hfold (by simp only [List.length_zip, hlen]; omega)
    (by rw [hzip]; exact hpm) hpw hfo hnd hops (hrnot zs)
    (fun q hq l o' hl => root_inc (hheads q hq) (hrleaf l o' hl))
  have hndB : zsB.Nodup := by
    have h := hnd
    rw [hran₁.1] at h
    exact (List.nodup_append.mp h).2.1
  obtain ⟨used₂, new₂, hran₂, hna₂, hrt₂⟩ := Part.build_run dest (.struct le.loweredName) zsB zs' outB out' (.op o) hbuild
    hndB hnot₁
  obtain ⟨fsD, hfsD⟩ : ∃ fsD, dest = .fields fsD := by
    have hat := hle₁ _ _ (Part.set_at hroot)
    cases dest with
    | unset => simp [Part.at] at hat
    | value _ => simp [Part.at] at hat
    | fields fsD => exact ⟨fsD, rfl⟩
  refine ⟨used₁ ++ used₂, new₁ ++ new₂, hran₁.trans hran₂, ?_⟩
  intro env hev rest bo hx
  rw [List.append_assoc] at hx
  obtain ⟨env₁, hp₁, hq₁, hx₁⟩ := hrt₁ env hev (new₂ ++ rest) bo hx
  obtain ⟨env₂, hp₂, ⟨hr₂, hex₂⟩, hx₂⟩ := hrt₂ env₁ trivial rest bo hx₁
  refine ⟨env₂, hp₁.append hp₂, ?_, hx₂⟩
  obtain ⟨val, hval, hfit⟩ := hex₂ fsD hfsD
  have hreal := hr₂ val hval
  obtain ⟨y, hy, hxp⟩ := hreal _ _ (hle₁ _ _ (Part.set_at hroot))
  rw [evalOp_imm] at hy
  obtain rfl := Option.some.inj hy
  obtain ⟨ys, rfl⟩ : ∃ ys, val = .agg (.int le.tagBits V :: ys) := by
    cases val with
    | agg fs =>
      cases fs with
      | nil => simp [Val.extractPath] at hxp
      | cons a ys =>
        simp only [Val.extractPath, List.getElem?_cons_zero, Option.bind_some, Option.some.injEq] at hxp
        subst hxp
        exact ⟨ys, rfl⟩
    | int _ _ => simp [Val.extractPath] at hxp
    | ptr _ _ => simp [Val.extractPath] at hxp
    | cref _ _ _ => simp [Val.extractPath] at hxp
  refine ⟨ys, by simpa [evalAggArg] using hval, hfit, ?_⟩
  exact hq₁ _ (Part.Realizes.back_run hran₂ hp₂ hnot₁ hreal)

/-! ## The window -/

theorem hasRef_mono (structs : List (String × List Ty)) :
    ∀ (f : Nat) (T : Ty), hasRef structs f T = false → hasRef structs (f + 1) T = false
  | _, .int _, _ | _, .unit, _ => by simp [hasRef]
  | _, .ptr _, h => by simpa [hasRef] using h
  | _, .objRef _, h | _, .constRef _, h => by simp [hasRef] at h
  | 0, .array _ _, h | 0, .struct _, h | 0, .enum _, h => by simp [hasRef] at h
  | f + 1, .array e _, h => by
    simp only [hasRef] at h ⊢
    exact hasRef_mono structs f e h
  | f + 1, .struct n, h => by
    simp only [hasRef] at h ⊢
    cases hl : structs.lookup n with
    | none => simp
    | some fs =>
      simp only [hl] at h ⊢
      rw [List.any_eq_false] at h ⊢
      intro x hx hxr
      apply h x hx
      by_contra hf
      have := hasRef_mono structs f x (by simpa using hf)
      simp [this] at hxr
  | f + 1, .enum e, h => by
    simp only [hasRef] at h ⊢
    cases hl : enumVariants structs e with
    | none => simp [hl] at h
    | some vs =>
      simp only [hl] at h ⊢
      rw [List.any_eq_false] at h ⊢
      intro x hx hxa
      apply h x hx
      rw [List.any_eq_true] at hxa ⊢
      obtain ⟨y, hy, hyr⟩ := hxa
      refine ⟨y, hy, ?_⟩
      by_contra hf
      have := hasRef_mono structs f y (by simpa using hf)
      simp [this] at hyr

theorem writeWordF_zero_arg {structs' : List (String × List Ty)} {le : LoweredEnum} {n : Nat} {dest : Part}
    {word : Nat} {ty : Ty} {t : Ty} {s : List Nat × List HStmt} {r : Part × (List Nat × List HStmt)}
    (h : writeWordF structs' le (n + 1) dest word ty (.zero t) s = .ok r) : wordsOf structs' ty = some 0 := by
  rw [writeWordF] at h
  cases hw : wordsOf structs' ty with
  | none => simp [hw, GM.throw_apply] at h
  | some w =>
    by_cases hw0 : w = 0
    · subst hw0; rfl
    · have hw0' : (w == 0) = false := by simpa using hw0
      simp [hw, hw0', AggArg.operand?, GM.throw_apply] at h

theorem foldlM_each {α β : Type} (F : β → α → GM β) :
    ∀ (l : List α) (b b' : β) (s s' : List Nat × List HStmt), l.foldlM F b s = .ok (b', s') →
      ∀ (j : Nat) (a : α), l[j]? = some a → ∃ d s₀ r, F d a s₀ = .ok r
  | [], _, _, _, _, _, j, a, h => by simp at h
  | x :: l, b, b', s, s', hf, j, a, h => by
    rw [List.foldlM_cons] at hf
    obtain ⟨b₁, s₁, h1, h2⟩ := GM.bind_ok hf
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨b, s, _, h1⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      exact foldlM_each F l b₁ b' s₁ s' h2 j a h

/-- A `zero.T` argument of an `enum.make` is the argument of a field with no words. -/
theorem enumMakeG_zero_words {structs' : List (String × List Ty)} {le : LoweredEnum} {V : Nat} {args : List AggArg}
    {wfs : List (Nat × Ty)} {zs : List Nat} {o : Operand} {s' : List Nat × List HStmt}
    (hrun : enumMakeG structs' le V args (zs, []) = .ok (o, s')) (hwfs : le.fields[V]? = some wfs) :
    ∀ (j : Nat) (wt : Nat × Ty) (t : Ty), (wfs.zip args)[j]? = some (wt, .zero t) → wordsOf structs' wt.2 = some 0 := by
  obtain ⟨wfs₀, root, dest, s₁, F, hf, hl₀, hroot, hF, hfold, hbuild⟩ := enumMakeG_inv hrun
  obtain rfl : wfs = wfs₀ := (Option.some.inj (hf.symm.trans hwfs)).symm
  intro j wt t hj
  obtain ⟨d, s₀, r, hFr⟩ := foldlM_each F _ _ _ _ _ hfold j _ hj
  exact writeWordF_zero_arg (hF _ _ _ _ hFr)

theorem args_opsF {cx : Cx} {args : List AggArg} {tys : List Ty} (ha : cx.argsOk args tys = true) :
    ∀ o ∈ (args.map cx.rnArg).filterMap AggArg.operand?, ∀ y, cx.FreshP y → o ≠ .var y := by
  intro o ho y hy
  obtain ⟨a, hmem, hao⟩ := List.mem_filterMap.mp ho
  obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp hmem
  simp only [Cx.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha
  obtain ⟨hlen, hok⟩ := ha
  cases a₀ with
  | zero t => simp [Cx.rnArg, AggArg.mapOp, AggArg.operand?] at hao
  | op x =>
    simp only [Cx.rnArg, AggArg.mapOp, AggArg.operand?, Option.some.injEq] at hao
    subst hao
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha₀
    have hiT : i < tys.length := by have := (List.getElem?_eq_some_iff.mp hi).1; omega
    have hok0 := hok (AggArg.op x, tys[i]) (by
      rw [List.mem_iff_getElem?]
      exact ⟨i, by simp [List.getElem?_zip_eq_some, hi]⟩)
    simp only [Cx.argOk, beq_iff_eq] at hok0
    cases x with
    | imm w n => simp [Cx.rn, renOp]
    | var x =>
      refine rn_ne_fresh ?_ hy
      simp only [Cx.opTy', opTy] at hok0
      intro hn
      rw [hn] at hok0
      cases hok0

theorem fieldPathsOk_field {structs' : List (String × List Ty)} {le : LoweredEnum} (h : fieldPathsOk structs' le = true)
    {V : Nat} {wfs : List (Nat × Ty)} (hf : le.fields[V]? = some wfs) :
    ∃ pss, wfs.mapM (fun wt => writePaths structs' le sizeFuel wt.1 wt.2) = some pss ∧ pss.flatten.Pairwise IncN := by
  unfold fieldPathsOk at h
  have h1 := List.all_eq_true.mp h wfs (List.mem_of_getElem? hf)
  cases hm : wfs.mapM (fun wt => writePaths structs' le sizeFuel wt.1 wt.2) with
  | none => simp [hm] at h1
  | some pss =>
    refine ⟨pss, rfl, ?_⟩
    simp only [hm] at h1
    exact of_decide_eq_true (p := List.Pairwise (fun p q => ¬ p <+: q ∧ ¬ q <+: p) pss.flatten) h1

theorem zero_args_words {cx : Cx} {args : List AggArg} {tys : List Ty} {wfs : List (Nat × Ty)} {le : LoweredEnum}
    {V : Nat} {zs : List Nat} {o : Operand} {s' : List Nat × List HStmt} (ha : cx.argsOk args tys = true)
    (hmap : wfs.map (·.2) = tys.map cx.lt) (hfl : le.fields[V]? = some wfs)
    (hrun : enumMakeG cx.structs' le V (args.map cx.rnArg) (zs, []) = .ok (o, s')) :
    ∀ t, AggArg.zero t ∈ args → wordsOf cx.structs' (cx.lt t) = some 0 := by
  intro t ht
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ht
  simp only [Cx.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha
  obtain ⟨hlen, hok⟩ := ha
  have hjA : j < args.length := (List.getElem?_eq_some_iff.mp hj).1
  have hjT : j < tys.length := by omega
  have hwl : wfs.length = tys.length := by simpa using congrArg List.length hmap
  have hjW : j < wfs.length := by omega
  have hok0 := hok (AggArg.zero t, tys[j]) (by
    rw [List.mem_iff_getElem?]
    exact ⟨j, by simp [List.getElem?_zip_eq_some, hj]⟩)
  simp only [Cx.argOk, Bool.and_eq_true, beq_iff_eq] at hok0
  have hzip : (wfs.zip (args.map cx.rnArg))[j]? = some (wfs[j], .zero t) := by
    simp [List.getElem?_zip_eq_some, hj, Cx.rnArg, AggArg.mapOp]
  have h0 := enumMakeG_zero_words hrun hfl j wfs[j] t hzip
  have hlt : wfs[j].2 = cx.lt tys[j] := by
    have := congrArg (fun l => l[j]?) hmap
    simpa [hjW, hjT] using this
  rw [hlt] at h0
  rw [hok0.1.1]
  exact h0

/-- The operand and value of the output for a field of the variant that has words. -/
def fieldOi (structs' : List (String × List Ty)) (env' : HEnv) (p : (Nat × Ty) × AggArg) :
    Option (Operand × H.Val) :=
  if wordsOf structs' p.1.2 = some 0 then none else
    match p.2 with
    | .op o => (H.evalOp env' o).map fun y' => (o, y')
    | .zero _ => none

theorem ReadsFields.get {structs' : List (String × List Ty)} {le : LoweredEnum} {v : H.Val} :
    ∀ {fas : List ((Nat × Ty) × AggArg)} {ois : List (Option (Operand × H.Val))}, ReadsFields structs' le v fas ois →
      ∀ (j w : Nat) (t : Ty) (a : AggArg) (o : Operand) (y : H.Val), fas[j]? = some ((w, t), a) →
        ois[j]? = some (some (o, y)) → readWordVal structs' le sizeFuel w t v = some y
  | [], [], _, j, _, _, _, _, _, h, _ => by simp at h
  | [], _ :: _, h, _, _, _, _, _, _, _, _ => by simp [ReadsFields] at h
  | _ :: _, [], h, _, _, _, _, _, _, _, _ => by simp [ReadsFields] at h
  | ((w₀, t₀), a₀) :: fas, none :: ois, h, j, w, t, a, o, y, hf, hoi => by
    cases j with
    | zero => simp at hoi
    | succ j =>
      simp only [ReadsFields] at h
      exact ReadsFields.get h j w t a o y (by simpa using hf) (by simpa using hoi)
  | ((w₀, t₀), a₀) :: fas, some (o₀, y₀) :: ois, h, j, w, t, a, o, y, hf, hoi => by
    simp only [ReadsFields] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hf hoi
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hf
      obtain ⟨rfl, rfl⟩ := hoi
      exact h.1
    | succ j => exact ReadsFields.get h.2 j w t a o y (by simpa using hf) (by simpa using hoi)

theorem fieldOi_some {structs' : List (String × List Ty)} {env' : HEnv} {p : (Nat × Ty) × AggArg} {o : Operand}
    {y : H.Val} (h : fieldOi structs' env' p = some (o, y)) : p.2 = .op o ∧ H.evalOp env' o = some y := by
  obtain ⟨wt, a⟩ := p
  cases a with
  | zero t => simp [fieldOi] at h
  | op o' =>
    by_cases hw : wordsOf structs' wt.2 = some 0
    · simp [fieldOi, hw] at h
    · simp only [fieldOi, hw, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨y', hy', rfl, rfl⟩ := h
      exact ⟨rfl, hy'⟩

theorem fieldOi_op {structs' : List (String × List Ty)} {env' : HEnv} {wt : Nat × Ty} {o : Operand} {y : H.Val}
    (hw : wordsOf structs' wt.2 ≠ some 0) (hy : H.evalOp env' o = some y) :
    fieldOi structs' env' (wt, .op o) = some (o, y) := by
  simp [fieldOi, hw, hy]

/-- The unfolded `enum.make`. -/
theorem win_enumMake {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)} (T : Setup tb S c' c I f f' C' C) {b k : Nat}
    {blk : HBlock} {v : Nat} {E : String} {V : Nat} {args : List AggArg} {le : LoweredEnum} {tys : List Ty}
    {stmts rest : List HStmt} {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨[(v, .enum E)], .enumMake E V args⟩)
    (hv : (mkCx tb f f').variant E V = some (le, tys)) (ha : (mkCx tb f f').argsOk args tys = true)
    (hg : GenAt (mkCx tb f f') (mkCx tb f f').FreshP v ((args.map (mkCx tb f f').rnArg).filterMap AggArg.operand?)
      (enumMakeG (mkCx tb f f').structs' le V (args.map (mkCx tb f f').rnArg)) stmts)
    (hnf : (mkCx tb f f').noFold (HInst.enumMake E V args).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' (stmts ++ rest) st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨[(v, .enum E)], .enumMake E V args⟩] rest env st bo := by
  have hag := mkCx_agrees T
  have hP := T.G.hP
  obtain ⟨vss, wfs, hleOf, hvss, hVt, hfl, hmap, -, hnr⟩ := variant_spec hv
  obtain ⟨hlemem, hEq⟩ := leOf_mem_spec hleOf
  have hle : le ∈ tb.les := hag.les ▸ hlemem
  have hvss' : enumVariants c.structs E = some vss := hag.structs ▸ hvss
  have spec := T.hT.enums le hle
  rw [hEq] at spec
  obtain ⟨vsE, hent⟩ := spec.entry
  obtain ⟨vss₂, hvss₂, -, hvtAll, hallwAll, -, -, -⟩ := spec.variants
  obtain rfl : vss = vss₂ := (Option.some.inj (hvss₂.symm.trans hvss')).symm
  have hlive := live_of_tierTy (tier_dsts T hb hs (v, .enum E) (by simp))
  have hnr' : hasRef c.structs sizeFuel (.enum E) = false := hag.structs ▸ hnr
  have hmemF : ∀ F ∈ tys, ∃ vs ∈ vss, F ∈ vs := fun F hF => ⟨tys, List.mem_of_getElem? hVt, hF⟩
  have hliveF : ∀ F ∈ tys, Ty.live c.structs tb.em tb.dead sizeFuel F = true := by
    intro F hF
    simp only [sizeFuel, Ty.live, hvss', Bool.and_eq_true, List.all_eq_true] at hlive
    exact live_mono 63 F sizeFuel (by simp [sizeFuel]) (hlive.2 tys (List.mem_of_getElem? hVt) F hF)
  have hnrF : ∀ F ∈ tys, hasRef c.structs sizeFuel F = false := by
    intro F hF
    simp only [sizeFuel, hasRef, hvss', List.any_eq_false] at hnr'
    have h1 := hnr' tys (List.mem_of_getElem? hVt)
    have h2 : hasRef c.structs 63 F = false := by
      by_contra hc
      exact h1 (List.any_eq_true.mpr ⟨F, hF, by simpa using hc⟩)
    exact hasRef_mono _ 63 F h2
  obtain ⟨zs₀, z₀, hGM₀, -⟩ := id hg
  have hz := zero_args_words ha hmap hfl (GM.run_ok.mp hGM₀)
  obtain ⟨vals, hstep, hvlen, hfitV, hall⟩ := enumMake_input T hb hr hs hv ha hz hnf hE hpi
  have hinp : HStep c I env st ⟨[(v, .enum E)], .enumMake E V args⟩ (.ok [.agg [.int le.tagBits V, .agg vals]] st) :=
    .ok hstep
  have hc : WCtx c'.structs le := ⟨spec.table, spec.wordType⟩
  have hlenA : args.length = tys.length := by
    simp only [Cx.argsOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ha
    exact ha.1
  have hwl : wfs.length = tys.length := by simpa using congrArg List.length hmap
  refine winRes_fresh2 T hb hr hs rfl (by simp [HInst.isFresh]) hg (args_opsF ha) hinp hfitV hE hEF hff hS hrun ?_
  intro zs z hGM hnd hops
  have hGM' := GM.run_ok.mp hGM
  rw [hag.structs'] at hGM'
  have hlenA' : (args.map (mkCx tb f f').rnArg).length = wfs.length := by simp [hlenA, hwl]
  have hoisLen : wfs.length = ((wfs.zip (args.map (mkCx tb f f').rnArg)).map (fieldOi c'.structs env')).length := by
    simp [hlenA']
  have hfield : ∀ (k w : Nat) (lty : Ty), wfs[k]? = some (w, lty) → wordsOf c'.structs lty ≠ some 0 →
      ∃ x F x' y', args[k]? = some (AggArg.op x) ∧ tys[k]? = some F ∧ vals[k]? = some x' ∧
        H.evalOp env' ((mkCx tb f f').rn x) = some y' ∧ VT c' c tb.em tb.les F y' x' ∧
        x'.fitsIn c.structs F = true ∧ lty = lowerTyE tb.em F ∧
        (wfs.zip (args.map (mkCx tb f f').rnArg))[k]? = some ((w, lty), AggArg.op ((mkCx tb f f').rn x)) ∧
        ((wfs.zip (args.map (mkCx tb f f').rnArg)).map (fieldOi c'.structs env'))[k]? =
          some (some ((mkCx tb f f').rn x, y')) := by
    intro k w lty hk hnz
    have hkW : k < wfs.length := (List.getElem?_eq_some_iff.mp hk).1
    have hkA : k < args.length := by omega
    have hkT : k < tys.length := by omega
    have hkV : k < vals.length := by omega
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, args[k]? = some a₀ := ⟨args[k], List.getElem?_eq_getElem hkA⟩
    obtain ⟨F, hF⟩ : ∃ F, tys[k]? = some F := ⟨_, List.getElem?_eq_getElem hkT⟩
    obtain ⟨x', hx'⟩ : ∃ x', vals[k]? = some x' := ⟨_, List.getElem?_eq_getElem hkV⟩
    have hlt : lty = lowerTyE tb.em F := by
      have := congrArg (fun l => l[k]?) hmap
      simpa [hk, hF, Cx.lt, mkCx] using this
    obtain ⟨hfit, hcase⟩ := hall k a₀ F x' ha₀ hF hx'
    rcases hcase with ⟨y, y', rfl, -, hy', hVT⟩ | ⟨t, rfl, -, -⟩
    · have hzip : (wfs.zip (args.map (mkCx tb f f').rnArg))[k]? = some ((w, lty), AggArg.op ((mkCx tb f f').rn y)) := by
        simp [List.getElem?_zip_eq_some, hk, ha₀, Cx.rnArg, AggArg.mapOp]
      refine ⟨y, F, x', y', ha₀, hF, hx', hy', hVT, hfit, hlt, hzip, ?_⟩
      rw [List.getElem?_map, hzip]
      simp [fieldOi_op (wt := (w, lty)) hnz hy']
    · exfalso
      have hzip : (wfs.zip (args.map (mkCx tb f f').rnArg))[k]? = some ((w, lty), AggArg.zero t) := by
        simp [List.getElem?_zip_eq_some, hk, ha₀, Cx.rnArg, AggArg.mapOp]
      exact hnz (by simpa using enumMakeG_zero_words hGM' hfl k (w, lty) t hzip)
  have hFmem : ∀ (F : Ty) (k : Nat), tys[k]? = some F → F ∈ tys := fun F k h => List.mem_of_getElem? h
  have hfo : ∀ (j : Nat) (wt : Nat × Ty) (a : AggArg) (oi : Option (Operand × H.Val)),
      (wfs.zip (args.map (mkCx tb f f').rnArg))[j]? = some (wt, a) →
      ((wfs.zip (args.map (mkCx tb f f').rnArg)).map (fieldOi c'.structs env'))[j]? = some oi →
      WriteOk c'.structs wt a oi := by
    intro j wt a oi hja hjo
    have hoi : oi = fieldOi c'.structs env' (wt, a) := by
      simp only [List.getElem?_map, hja, Option.map_some, Option.some.injEq] at hjo
      exact hjo.symm
    obtain ⟨w, lty⟩ := wt
    by_cases hw0 : wordsOf c'.structs lty = some 0
    · simp only [hoi, fieldOi, hw0, ↓reduceIte]
      exact hw0
    · obtain ⟨hwj, -⟩ := List.getElem?_zip_eq_some.mp hja
      obtain ⟨x, F, x', y', hax, hF, hx', hy', hVT, hfit, hlt, hzip, -⟩ := hfield j w lty hwj hw0
      rw [hzip] at hja
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hja)
      have hoi' : oi = some ((mkCx tb f f').rn x, y') := by
        rw [hoi]
        exact fieldOi_op (wt := (w, lty)) hw0 hy'
      subst hoi'
      have hFm := hFmem F j hF
      have hvsmem : tys ∈ vss := List.mem_of_getElem? hVt
      refine ⟨rfl, ?_, ?_, ?_⟩
      · show y'.fitsIn c'.structs lty = true
        rw [hlt]
        exact VT.fitsOut T.hT (hliveF F hFm) (hnrF F hFm) hVT hfit
      · show allWords c'.structs (sizeFuel - 1) lty = true
        rw [hlt] at hw0 ⊢
        exact (hallwAll tys hvsmem F hFm).resolve_left hw0
      · show Leaves c'.structs lty
        rw [hlt]
        exact Leaves_lowerTyE T.hT sizeFuel F (hliveF F hFm) (hvtAll tys hvsmem F hFm)
  have hops' : ∀ oi ∈ (wfs.zip (args.map (mkCx tb f f').rnArg)).map (fieldOi c'.structs env'), ∀ o y,
      oi = some (o, y) → ∀ z' ∈ zs, o ≠ .var z' := by
    intro oi hoi o y hy z' hz'
    subst hy
    obtain ⟨p, hp, hpo⟩ := List.mem_map.mp hoi
    obtain ⟨hp2, -⟩ := fieldOi_some hpo
    have hmemA : p.2 ∈ args.map (mkCx tb f f').rnArg := (List.of_mem_zip hp).2
    rw [hp2] at hmemA
    exact hops o (List.mem_filterMap.mpr ⟨.op o, hmemA, rfl⟩) z' hz'
  have hpre : ∀ o y, some (o, y) ∈ (wfs.zip (args.map (mkCx tb f f').rnArg)).map (fieldOi c'.structs env') →
      H.evalOp env' o = some y := by
    intro o y hm
    obtain ⟨p, hp, hpo⟩ := List.mem_map.mp hm
    exact (fieldOi_some hpo).2
  obtain ⟨pss, hpm, hpw⟩ := fieldPathsOk_field spec.paths hfl
  obtain ⟨used, new, hran, hrt⟩ := enumMakeG_run hc hGM' hfl (by omega) hoisLen hfo hpm hpw hnd hops'
  obtain ⟨hz1, ho1, hi1⟩ := hran
  simp only [List.append_nil, List.nil_append] at hz1 ho1
  subst hz1 ho1
  obtain ⟨env₁, hp₁, ⟨ys, hev, hfitY, hrd⟩, hx₁⟩ := hrt env' hpre rest bo hrun
  refine ⟨env₁, .agg (.int le.tagBits V :: ys), hp₁, hi1, by simpa [H.evalOp] using hev, ?_, hx₁⟩
  refine VT.enum E hle hEq spec.name hent hvss' hVt hvlen hfl hwl ?_ ?_ ?_ hfitY
  · intro k w lty hk hnz
    obtain ⟨x, F, x', y', hax, hF, hx', hy', hVT, hfit, hlt, hzip, hoik⟩ := hfield k w lty hk hnz
    exact ⟨y', hrd.get k w lty _ _ y' hzip hoik⟩
  · intro k w lty ty f fv' hk hnz hty hfk hrv
    obtain ⟨x, F, x', y', hax, hF, hx', hy', hVT, hfit, hlt, hzip, hoik⟩ := hfield k w lty hk hnz
    have h1 := hrd.get k w lty _ _ y' hzip hoik
    rw [h1] at hrv
    obtain rfl := Option.some.inj hrv
    obtain rfl : F = ty := Option.some.inj (hF.symm.trans hty)
    obtain rfl : x' = f := Option.some.inj (hx'.symm.trans hfk)
    exact hVT
  · intro k w lty ty f hk hz0 hty hfk
    have hkW : k < wfs.length := (List.getElem?_eq_some_iff.mp hk).1
    obtain ⟨a₀, ha₀⟩ : ∃ a₀, args[k]? = some a₀ := ⟨args[k]'(by omega), List.getElem?_eq_getElem _⟩
    exact (hall k a₀ ty f ha₀ hty hfk).1

end Fe.Sonatina.Stage3.Place.ObjLower
