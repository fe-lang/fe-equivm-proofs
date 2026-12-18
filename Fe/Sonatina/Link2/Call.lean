import Fe.Sonatina.Link2.Templates

/-!
# C1: calls of bodies (`s4/link2/POC-PLAN.md` §3.4; tip T4c3)

`define v = call f(args) uses effs` of a body, carried by one U instruction `call g ops`, where the record `r'` of
`g` (`recOf fns`, the records the checker reads with the caller's) lowers `f`:
- the call passes as many arguments as `f` takes, each an N value defined before it (`a.cls`);
- each effect argument in `effs` resolves in the caller's state to a plain reference (`plainRef`, no entry lane and
  no partial lane: a provider root in `r.root k`, at `[]` or field `i` at slot offset 0, an erased `rootProvider` root
  at `[]`, or a `.capabilityTarget c` at `[]` of class `.stateRef sp`);
- `r'`'s U parameters are as many as `ops`, and each carries either a body argument of `args` or an effect argument of
  `effs` (`paramOk`), of the parameter's class, which U holds as the parameter's operand; an argument or effect U erases
  has no parameter;
- the result `v` is of `r'`'s return class (and its type's), held as nothing if `call g ops` defines nothing, or else as
  its one U value, bound fresh.

`callOk` checks it.  `call_sound` and `callHalt_sound` give `Sim` of the statement from what the callee's run gives
(`CalleeRet`, `CalleeHalt`): `funcSim_all` (`Link2/FuncSim.lean`) proves those by its induction on H's derivations, the
callee's run a part of the caller's, so recursion among the records needs no other argument.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HEnv HSection BOut stepInst bindVals evalOp IRes)

/-! ## The callee's record -/

/-- The plan table's record of the U function `g`; none if it is read for the heap tier alone (`Origin.heap`). -/
def recOf (fns : List FnRec) (g : String) : Option FnRec := fns.find? fun r => r.symbol == g && !r.isHeap

theorem recOf_symbol {fns : List FnRec} {g : String} {r : FnRec} (h : recOf fns g = some r) : r.symbol = g := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

theorem recOf_isHeap {fns : List FnRec} {g : String} {r : FnRec} (h : recOf fns g = some r) : r.isHeap = false := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this.2

theorem recOf_mem {fns : List FnRec} {g : String} {r : FnRec} (h : recOf fns g = some r) : r ∈ fns :=
  List.mem_of_find?_eq_some h

/-! ## The check -/

/-- Whether field `i` of a storage/transient aggregate of type `ty` in space `sp` lies at slot offset 0, in no
    newtype lane, in no partial lane (`wholeRef` drops a full one), and pinned to `sp`. -/
def fieldZeroRef? (P : Program) (ty : TypeId) (sp : AddressSpace) (i : Nat) : Bool :=
  if sp == .storage || sp == .transient then
    match P.types[ty]? with
    | some info =>
      match (fieldTys info).bind (·[i]?), (info.storage.bind (·.fields)).bind (·[i]?) with
      | some part, some p =>
        (newtype? info).isNone && (placementLane p).all (!·.partial) &&
          pinnedSpace P part sp == sp && p.slot == 0
      | _, _ => false
    | none => false
  else false

theorem fieldZeroRef?_some {P : Program} {ty : TypeId} {sp : AddressSpace} {i : Nat}
    (h : fieldZeroRef? P ty sp i = true) :
    (sp = .storage ∨ sp = .transient) ∧
    ∃ info part pls p, P.types[ty]? = some info ∧ (fieldTys info).bind (·[i]?) = some part ∧
      info.storage.bind (·.fields) = some pls ∧ pls[i]? = some p ∧
      newtype? info = none ∧ (placementLane p).all (!·.partial) = true ∧
      pinnedSpace P part sp = sp ∧ p.slot = 0 := by
  unfold fieldZeroRef? at h
  split at h
  · next hsp =>
    have hsp' : sp = .storage ∨ sp = .transient := by simpa [Bool.or_eq_true, beq_iff_eq] using hsp
    refine ⟨hsp', ?_⟩
    cases hT : P.types[ty]? with
    | none => simp [hT] at h
    | some info =>
      cases hf : (fieldTys info).bind (·[i]?) with
      | none => simp [hT, hf] at h
      | some part =>
        cases hp : (info.storage.bind (·.fields)).bind (·[i]?) with
        | none => simp [hT, hf, hp] at h
        | some p =>
          rw [hT] at h
          dsimp only at h
          rw [hf, hp] at h
          dsimp only at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨hnt, hlane⟩, hpin⟩, hslot⟩ := h
          obtain ⟨pls, hpls, hpi⟩ := Option.bind_eq_some_iff.mp hp
          have hnt' : newtype? info = none := by cases hnt' : newtype? info <;> simp_all
          exact ⟨info, part, pls, p, rfl, hf, hpls, hpi, hnt', hlane, hpin, hslot⟩
  · cases h

/-- What an effect argument `e` of a body `b` resolves to in the checker's state `a` and plan `r`:
    - `some (some (c, o))`: a plain reference of class `c` (`.stateRef sp`) that U holds as `o` (a parameter root
      in `r.root k`, at `[]` or field `i` at slot offset 0, or a `.capabilityTarget c` at `[]` of class `.stateRef sp`);
    - `some none`: an erased `rootProvider` root (`bd.source = .rootProvider`) at `[]`, which `RootsInv.rootProvs`
      guarantees is a plain reference;
    - `none`: not a supported plain effect forwarding. -/
def effectArgSrc (P : Program) (b : Body) (r : FnRec) (a : Abs) (e : EffectArg) :
    Option (Option (Class × Fe.Sonatina.Operand)) :=
  match e.place.base with
  | .root k =>
    match b.roots[k]? with
    | some info =>
      match r.root k with
      | some (.param vp) =>
        match info.kind with
        | .provider _ =>
          let pathOk := match e.place.path.toList with
            | [] => true
            | [.field i] => fieldZeroRef? P info.ty info.space i
            | _ => false
          if pathOk && pinnedSpace P info.ty info.space == info.space then
            some (some (.stateRef info.space, .var vp))
          else none
        | _ => none
      | _ =>
        if e.place.path.isEmpty then
          match info.kind with
          | .provider bd => match bd.source with | .rootProvider => some none | _ => none
          | _ => none
        else none
    | none => none
  | .capabilityTarget c =>
    if e.place.path.isEmpty then
      match a.cls c, r.val c, b.values[c]?.bind (fun vi => P.types[vi.ty]?) with
      | some (.stateRef sp), some o, some tinfo =>
        match tinfo.kind with
        | .capability _ T =>
          if pinnedSpace P T sp == sp then some (some (.stateRef sp, o)) else none
        | _ => none
      | _, _, _ => none
    else none
  | _ => none

/-- C1: the callee's U parameter `p` takes the U operand `o` (no effect argument): a body argument of `args`,
    defined, of the parameter's class in `a`, which U holds as `o`. -/
def paramOk (r : FnRec) (a : Abs) (args : Array Operand) (p : ParamRec) (o : Fe.Sonatina.Operand) : Bool :=
  match p.input with
  | .param i =>
    match args[i]? with
    | some arg => a.cls arg.value == some p.cls && valIs r arg.value (some o)
    | none => false
  | .effect _ => false

/-- C1: the callee's U parameter `p` takes the U operand `o`: either a body argument of `args` (`paramOk`), or an
    effect argument of `effs` matching `p`'s provider index, whose resolved class is `p.cls` and whose U operand is
    `o`. -/
def callParamOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (args : Array Operand) (effs : Array EffectArg)
    (p : ParamRec) (o : Fe.Sonatina.Operand) : Bool :=
  match p.input with
  | .param _ => paramOk r a args p o
  | .effect q =>
    match effs.find? (·.bindingIdx == q) with
    | some e =>
      match effectArgSrc P b r a e with
      | some (some (cls, op)) => cls == p.cls && opEq o op
      | _ => false
    | none => false

/-- C1: the statement `st`, a call of a body, against the U instructions `seg` that carry it, from the checker's state
    `a`: the state after it, if `seg` is one `call g ops` that carries it (see the header). -/
def callOk (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs) (st : Statement) :
    List HStmt → Option Abs
  | [⟨dsts, .base (.call g ops)⟩] =>
    match st.kind, recOf fns g with
    | .define v (.call _ f args effs), some r' =>
      if r'.func? = some f ∧ args.size = r'.arity ∧ ops.length = r'.params.length ∧
          args.all (fun o => (a.cls o.value).isSome) = true ∧
          effs.all (fun e => (effectArgSrc P b r a e).isSome) = true ∧
          (r'.params.zip ops).all (fun (p, o) => callParamOk P b r a args effs p o) = true ∧
          v < b.values.size ∧ valClass P b v = some r'.ret then
        match dsts with
        | [] => if valIs r v none = true then some { a with dN := (v, r'.ret) :: a.dN } else none
        | [(y, _)] =>
          if y ∉ a.dU ∧ valIs r v (some (.var y)) = true then some { a with dN := (v, r'.ret) :: a.dN, dU := y :: a.dU } else none
        | _ => none
      else none
    | _, _ => none
  | _ => none

/-- What `callOk` accepts, as propositions. -/
theorem callOk_cases {P : Program} {fns : List FnRec} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement}
    {seg : List HStmt} (hok : callOk P fns b r a st seg = some a') :
    ∃ i g ops r' v sp f args effs, seg = [i] ∧ i.inst = .base (.call g ops) ∧ recOf fns g = some r' ∧
      st.kind = .define v (.call sp f args effs) ∧ r'.func? = some f ∧ args.size = r'.arity ∧
      ops.length = r'.params.length ∧ (∀ o ∈ args, (a.cls o.value).isSome) ∧
      (∀ e ∈ effs, (effectArgSrc P b r a e).isSome) ∧
      (∀ p o, (p, o) ∈ r'.params.zip ops → callParamOk P b r a args effs p o = true) ∧ v < b.values.size ∧
      valClass P b v = some r'.ret ∧
      ((i.dsts = [] ∧ r.val v = none ∧ a' = { a with dN := (v, r'.ret) :: a.dN }) ∨
        (∃ y t, i.dsts = [(y, t)] ∧ y ∉ a.dU ∧ r.val v = some (.var y) ∧
          a' = { a with dN := (v, r'.ret) :: a.dN, dU := y :: a.dU })) := by
  unfold callOk at hok
  split at hok
  · next dsts g ops =>
    split at hok
    · next v sp f args effs r' hk hr =>
      split at hok
      · next hc =>
        obtain ⟨hf, hsz, hlen, hall, heffs, hps, hv, hcl⟩ := hc
        refine ⟨_, g, ops, r', v, sp, f, args, effs, rfl, rfl, hr, hk, hf, hsz, hlen,
          fun o ho => by simpa using (Array.all_eq_true_iff_forall_mem.mp hall) o ho,
          fun e he => by simpa using (Array.all_eq_true_iff_forall_mem.mp heffs) e he,
          fun p o hm => by simpa using (List.all_eq_true.mp hps) (p, o) hm, hv, hcl, ?_⟩
        split at hok
        · split at hok
          · next hvi => cases hok; exact .inl ⟨rfl, valIs_eq hvi, rfl⟩
          · cases hok
        · next y t =>
          split at hok
          · next hc =>
            cases hok
            exact .inr ⟨y, t, rfl, hc.1, valIs_eq hc.2, rfl⟩
          · cases hok
        · cases hok
      · cases hok
    · cases hok
  · cases hok

/-- `callOk` takes no statement that no U instruction carries. -/
theorem callOk_nil {P : Program} {fns : List FnRec} {b : Body} {r : FnRec} {a : Abs} {st : Statement} :
    callOk P fns b r a st [] = none := rfl

/-- An instruction `InstRun` runs is no call. -/
theorem InstRun.noCall {S : HSection} {I : ExecutionEnv} {env : HEnv} {hs : Fe.Sonatina.H.State} {i : HStmt}
    {o : BOut} (h : InstRun S I env hs i o) (g : String) (ops : List Fe.Sonatina.Operand) :
    i.inst ≠ .base (.call g ops) := by
  intro hc
  cases h with
  | step hi => rw [hc] at hi; simp [stepInst] at hi
  | exit hi => rw [hc] at hi; simp [stepInst] at hi
  | ub hi => rw [hc] at hi; simp [stepInst] at hi
  | alloca hi => rw [hc] at hi; cases hi
  | objAlloc hi => rw [hc] at hi; cases hi
  | malloc hi => rw [hc] at hi; cases hi
  | exhausted hi => rw [hc] at hi; cases hi

/-! ## Lists and arrays of operands -/

theorem list_mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length ∧ ∀ j : Nat, ys[j]? = xs[j]?.bind f
  | [], ys, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    obtain ⟨hl, hj⟩ := list_mapM_getElem? hys'
    refine ⟨by simp [hl], fun j => ?_⟩
    cases j with
    | zero => simp [hy]
    | succ j => simpa using hj j

theorem list_mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).isSome = true) → ∃ ys, xs.mapM f = some ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    obtain ⟨ys, hys⟩ := list_mapM_isSome (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys]⟩

theorem array_mapM_isSome {α β : Type} {f : α → Option β} {xs : Array α} (h : ∀ x ∈ xs, (f x).isSome = true) :
    ∃ ys : Array β, xs.mapM f = some ys ∧ ys.size = xs.size ∧ ∀ j : Nat, ys[j]? = xs[j]?.bind f := by
  obtain ⟨l, hl⟩ := list_mapM_isSome (xs := xs.toList) (fun x hx => h x (Array.mem_toList_iff.mp hx))
  obtain ⟨hlen, hj⟩ := list_mapM_getElem? hl
  refine ⟨l.toArray, ?_, by simp [hlen], fun j => by simpa using hj j⟩
  rw [Array.mapM_eq_mapM_toList, hl]
  rfl

/-! ## Spec steps of a call with effect arguments -/

/-- An effect argument `e` that locates in `fr` without modifying `fr` (whatever `work` it holds), `s`, or `w`,
    to a plain reference `ref` (`plainRef ref = true`): `placeBase` leaves `{ fr with work := w_fr }` unchanged,
    `walkPlain` reaches `(r₁, ty₁, [])` with `r₁` no entry lane and `packedLane? r₁ = false`, and `wholeRef r₁ = ref`. -/
def EffTarget (P : Program) (fr : Frame) (e : EffectArg) (ref : Ref) : Prop :=
  plainRef ref = true ∧
  ∃ r0 ty0 steps0 r1 ty1,
    (∀ w_fr, (placeBase P { fr with work := w_fr } e.place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
      pure (r0, ty0, steps0, { fr with work := w_fr })) ∧
    (∀ w_fr, (walkPlain P { fr with work := w_fr } r0 ty0 steps0 : InterpM Env World (Ref × TypeId × List Step)) =
      pure (r1, ty1, [])) ∧
    (∀ sp slot off get set ty p, r1 ≠ .entryLane sp slot off get set ty p) ∧
    packedLane? r1 = false ∧
    wholeRef r1 = ref

private theorem pure_inj {α : Type} {a b : α} (h : (pure a : InterpM Env World α) = pure b) : a = b := by
  have hrun := congrArg (fun m => (((m.run default).run).exec default { accounts := default, logs := default })) h
  simp only [go_pure, Fe.M.exec_pure] at hrun
  cases hrun
  rfl

theorem EffTarget.unique {P : Program} {fr : Frame} {e : EffectArg} {r₁ r₂ : Ref}
    (h₁ : EffTarget P fr e r₁) (h₂ : EffTarget P fr e r₂) : r₁ = r₂ := by
  obtain ⟨_, r0, ty0, s0, r1, ty1, hb1, hw1, _, _, hwh1⟩ := h₁
  obtain ⟨_, r0', ty0', s0', r1', ty1', hb2, hw2, _, _, hwh2⟩ := h₂
  have hb := pure_inj ((hb1 []).symm.trans (hb2 []))
  cases hb
  have hw := pure_inj ((hw1 []).symm.trans (hw2 []))
  cases hw
  exact hwh1.symm.trans hwh2

private theorem plainRef_whole_pin {P : Program} {ty : TypeId} {r : Ref} (h : plainRef r = true) :
    (∀ sp slot off get set ty' p, pinRef P ty r ≠ .entryLane sp slot off get set ty' p) ∧
    packedLane? (pinRef P ty r) = false ∧
    plainRef (wholeRef (pinRef P ty r)) = true := by
  cases r with
  | cell id path =>
    simp [pinRef, packedLane?, wholeRef, plainRef]
  | host sp addr lane =>
    cases lane with
    | none => simp [pinRef, packedLane?, wholeRef, plainRef]
    | some l =>
      simp only [plainRef, Bool.not_eq_true'] at h
      cases hpin : pinnedSpace P ty sp <;> simp [pinRef, hpin, packedLane?, wholeRef, plainRef, h]
  | entryLane sp slot off get set ty' p =>
    simp [plainRef] at h

private theorem rootProv_effTarget {P : Program} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {a : Abs} {e : EffectArg} {k : RootId} {info : RootInfo}
    {src : Option (Class × Fe.Sonatina.Operand)}
    (hinv : Inv G s base P b r fr env a) (hbase : e.place.base = .root k) (hk : b.roots[k]? = some info)
    (h : (if e.place.path.isEmpty then
        match info.kind with
        | .provider bd => match bd.source with | .rootProvider => some none | _ => none
        | _ => none
      else none) = some src) :
    src = none ∧ ∃ ref, EffTarget P fr e ref := by
  cases hemp : e.place.path.isEmpty
  · simp [hemp] at h
  · simp only [hemp, ↓reduceIte] at h
    cases hkind : info.kind with
    | provider bd =>
      rw [hkind] at h
      dsimp only at h
      cases hsrc' : bd.source with
      | rootProvider =>
        rw [hsrc'] at h
        cases h
        obtain ⟨ref₀, hfr, hplain⟩ := hinv.roots.rootProvs k info bd hk hkind hsrc'
        obtain ⟨hne, hnp, hpl_out⟩ := plainRef_whole_pin (P := P) (ty := info.ty) hplain
        have hfr_info : fr.body.roots[k]? = some info := hinv.body ▸ hk
        have hemp' : e.place.path.toList = [] := by
          simpa [Array.isEmpty_iff] using hemp
        refine ⟨rfl, wholeRef (pinRef P info.ty ref₀), ⟨hpl_out, pinRef P info.ty ref₀, info.ty, [],
          pinRef P info.ty ref₀, info.ty, ?_, fun _ => rfl, hne, hnp, rfl⟩⟩
        intro w_fr; simp [placeBase, hbase, hfr_info, hfr, hemp']
      | _ => rw [hsrc'] at h; cases h
    | _ => rw [hkind] at h; cases h

theorem effectArgSrc_effTarget {P : Program} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {a : Abs} {e : EffectArg} {src : Option (Class × Fe.Sonatina.Operand)}
    (hinv : Inv G s base P b r fr env a) (hs : effectArgSrc P b r a e = some src) :
    ∃ ref, EffTarget P fr e ref ∧
      match src with
      | none => True
      | some (cls, op) => ValRel G s cls (.ref ref) (evalOp env op) := by
  have hs0 := hs
  unfold effectArgSrc at hs0
  cases hbase : e.place.base with
  | root k =>
    rw [hbase] at hs0
    dsimp only at hs0
    cases hk : b.roots[k]? with
    | none => rw [hk] at hs0; cases hs0
    | some info =>
      rw [hk] at hs0
      dsimp only at hs0
      cases hr : r.root k with
      | none =>
        rw [hr] at hs0
        dsimp only at hs0
        obtain ⟨rfl, ref, ht⟩ := rootProv_effTarget hinv hbase hk hs0
        exact ⟨ref, ht, trivial⟩
      | some rs =>
        cases rs with
        | param vp =>
          rw [hr] at hs0
          dsimp only at hs0
          cases hkind : info.kind <;> (rw [hkind] at hs0; dsimp only at hs0)
          case localSlot | paramPlace | temporary | capabilityRepresentation => cases hs0
          case provider bd =>
          cases hc : ((match e.place.path.toList with
            | [] => true
            | [.field i] => fieldZeroRef? P info.ty info.space i
            | _ => false) && pinnedSpace P info.ty info.space == info.space)
          · simp [hc] at hs0
          · simp only [hc, ↓reduceIte] at hs0
            cases hs0
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨hpath, hpin⟩ := hc
            obtain ⟨ref₀, hfr, hv⟩ := hinv.roots.param hk hr ⟨bd, hkind⟩
            cases ref₀ with
            | cell _ _ => simp [ValRel] at hv
            | entryLane _ _ _ _ _ _ _ => simp [ValRel] at hv
            | host sp' ad lane =>
              cases hvp : env[vp]? with
              | none => simp [ValRel, hvp] at hv
              | some hv' =>
                cases hv' with
                | int bits ad' =>
                  rw [hvp] at hv
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
                  have had : ad' < wordMod := hinv.roots.paramsLt k vp ad' hr hvp
                  have hfr_info : fr.body.roots[k]? = some info := hinv.body ▸ hk
                  have hval : ValRel G s (.stateRef info.space) (.ref (.host info.space ad' none))
                      (evalOp env (.var vp)) := by
                    simp [evalOp, hvp, ValRel]
                  have hpin_ref : pinRef P info.ty (.host info.space ad' none) = .host info.space ad' none := by
                    simp [pinRef, hpin]
                  cases hpl : e.place.path.toList with
                  | nil =>
                    refine ⟨.host info.space ad' none, ⟨rfl, .host info.space ad' none, info.ty, [],
                      .host info.space ad' none, info.ty, ?_, fun _ => rfl, ?_, by cases info.space <;> rfl, rfl⟩, hval⟩
                    · intro w_fr; simp [placeBase, hbase, hfr_info, hfr, hpl, hpin_ref]
                    · intro _ _ _ _ _ _ _ hc'; cases hc'
                  | cons step rest_p =>
                    cases step with
                    | field i =>
                      cases rest_p with
                      | nil =>
                        rw [hpl] at hpath
                        obtain ⟨hsp, tinfo, part, pls, pl, hT, hf, hpls, hpi, hnt, hlane, hpp, hslot⟩ :=
                          fieldZeroRef?_some hpath
                        refine ⟨.host info.space ad' none, ⟨rfl, .host info.space ad' none, info.ty, [.field i],
                          .host info.space ad' (placementLane pl), part, ?_, ?_, ?_, ?_, ?_⟩, hval⟩
                        · intro w_fr; simp [placeBase, hbase, hfr_info, hfr, hpl, hpin_ref]
                        · intro w_fr
                          have hmod : (ad' + pl.slot) % wordMod = ad' := by
                            rw [hslot, Nat.add_zero]
                            exact Nat.mod_eq_of_lt had
                          have hpin_part : pinRef P part (.host info.space ad' (placementLane pl)) =
                              .host info.space ad' (placementLane pl) := by
                            simp [pinRef, hpp]
                          have hrefStep : (refStep P { fr with work := w_fr } (.host info.space ad' none) info.ty
                              (.field i) : InterpM Env World (Ref × TypeId)) =
                              pure (.host info.space ad' (placementLane pl), part) := by
                            rcases hsp with hsp' | hsp'
                            · simp only [refStep, stepTy_field hT hf, Fold.typeInfo_eq hT, hnt, hpls, hpi,
                                hsp', hmod, expectSome_some, pure_bind]; rw [← hsp', hpin_part]
                            · simp only [refStep, stepTy_field hT hf, Fold.typeInfo_eq hT, hnt, hpls, hpi,
                                hsp', hmod, expectSome_some, pure_bind]; rw [← hsp', hpin_part]
                          simp only [walkPlain, hrefStep, pure_bind]
                        · intro _ _ _ _ _ _ _ hc'; cases hc'
                        · cases hpl_lane : placementLane pl with
                          | none => simp [packedLane?]
                          | some l =>
                            rw [hpl_lane] at hlane
                            simp only [Option.all_some, Bool.not_eq_true'] at hlane
                            rcases hsp with hsp' | hsp' <;> simp [packedLane?, hsp', hlane]
                        · cases hpl_lane : placementLane pl with
                          | none => simp [wholeRef]
                          | some l =>
                            rw [hpl_lane] at hlane
                            simp only [Option.all_some, Bool.not_eq_true'] at hlane
                            simp [wholeRef, hlane]
                      | cons _ _ => rw [hpl] at hpath; cases hpath
                    | _ => rw [hpl] at hpath; cases hpath
                | _ => simp [ValRel, hvp] at hv
        | ssa | obj _ | erased =>
          rw [hr] at hs0
          dsimp only at hs0
          obtain ⟨rfl, ref, ht⟩ := rootProv_effTarget hinv hbase hk hs0
          exact ⟨ref, ht, trivial⟩
  | capabilityTarget c =>
    rw [hbase] at hs0
    dsimp only at hs0
    cases hemp : e.place.path.isEmpty
    · simp [hemp] at hs0
    · simp only [hemp, ↓reduceIte] at hs0
      cases hc : a.cls c with
      | none => rw [hc] at hs0; cases hs0
      | some cls =>
        cases cls with
        | stateRef sp =>
          cases ho : r.val c with
          | none => rw [hc, ho] at hs0; cases hs0
          | some o =>
            cases hty : b.values[c]?.bind (fun vi => P.types[vi.ty]?) with
            | none => rw [hc, ho, hty] at hs0; cases hs0
            | some tinfo =>
              rw [hc, ho, hty] at hs0
              dsimp only at hs0
              cases htk : tinfo.kind with
              | capability kind T =>
                rw [htk] at hs0
                dsimp only at hs0
                cases hpin : (pinnedSpace P T sp == sp)
                · simp [hpin] at hs0
                · simp only [hpin, ↓reduceIte] at hs0
                  cases hs0
                  have hpin' : pinnedSpace P T sp = sp := by simpa using hpin
                  obtain ⟨vi, hvi, hti⟩ := Option.bind_eq_some_iff.mp hty
                  obtain ⟨v, hv, hrel⟩ := hinv.vals c (.stateRef sp) hc
                  rw [ho, Option.bind_some] at hrel
                  cases v with
                  | ref ref₀ =>
                    cases ref₀ with
                    | cell _ _ => simp [ValRel] at hrel
                    | entryLane _ _ _ _ _ _ _ => simp [ValRel] at hrel
                    | host sp' ad lane =>
                      cases hev : evalOp env o with
                      | none => simp [hev, ValRel] at hrel
                      | some hv' =>
                        cases hv' with
                        | int bits ad' =>
                          rw [hev] at hrel
                          obtain ⟨rfl, rfl, rfl, rfl⟩ := hrel
                          have hval : ValRel G s (.stateRef sp') (.ref (.host sp' ad' none)) (evalOp env o) := by
                            simp [hev, ValRel]
                          have hpin_ref : pinRef P T (.host sp' ad' none) = .host sp' ad' none := by
                            simp [pinRef, hpin']
                          have hemp' : e.place.path.toList = [] := by
                            simpa [Array.isEmpty_iff] using hemp
                          have hvi' : fr.body.values[c]? = some vi := hinv.body ▸ hvi
                          refine ⟨.host sp' ad' none, ⟨rfl, .host sp' ad' none, T, [], .host sp' ad' none, T,
                            ?_, fun _ => rfl, ?_, by cases sp' <;> rfl, rfl⟩, hval⟩
                          · intro w_fr
                            simp [placeBase, hbase, Frame.value, hv, Frame.valueTy, hvi', hemp',
                              selectAccess, Fold.typeInfo_eq hti, htk, hpin_ref]
                          · intro _ _ _ _ _ _ _ hc'; cases hc'
                        | _ => simp [hev, ValRel] at hrel
                  | _ => simp [ValRel] at hrel
              | _ => rw [htk] at hs0; cases hs0
        | _ => rw [hc] at hs0; cases hs0
  | deref _ => rw [hbase] at hs0; cases hs0

private theorem effectArgs_exists {P : Program} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec}
    {fr : Frame} {env : HEnv} {a : Abs} (hinv : Inv G s base P b r fr env a) :
    ∀ {es : List EffectArg}, (∀ e ∈ es, (effectArgSrc P b r a e).isSome = true) →
      ∃ refs : List Ref, List.Forall₂ (EffTarget P fr) es refs
  | [], _ => ⟨[], .nil⟩
  | e :: es, h => by
    obtain ⟨src, hs⟩ := Option.isSome_iff_exists.mp (h e List.mem_cons_self)
    obtain ⟨ref, ht, -⟩ := effectArgSrc_effTarget hinv hs
    obtain ⟨refs, hrest⟩ := effectArgs_exists hinv (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    exact ⟨ref :: refs, .cons ht hrest⟩

private theorem effectLocated_plain {P : Program} {host : Fe.Host.Host Env World} {fr : Frame}
    {call : CallInProgress} {r₁ ref : Ref}
    (hne : ∀ sp slot off get set ty p, r₁ ≠ .entryLane sp slot off get set ty p)
    (hnp : packedLane? r₁ = false) (hwh : wholeRef r₁ = ref) :
    (effectLocated P host fr call r₁ : InterpM Env World (List Item × Frame)) =
      nextEffect P fr call ref none := by
  cases r₁ with
  | cell _ _ => simp [effectLocated, hnp, hwh]
  | host _ _ _ => simp [effectLocated, hnp, hwh]
  | entryLane sp slot off get set ty p => exact absurd rfl (hne sp slot off get set ty p)

section Steps

variable {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}

private theorem steps_walkEffects {fr : Frame} {blk : Block} {v : ValueId} {g : FuncId} {argv : Array Value}
    {e : EffectArg} {rest_eff : List EffectArg} {ref : Ref} {refs : List Ref}
    {r0 r1 : Ref} {ty0 ty1 : TypeId} {steps0 : List Step} {acc : Array (Nat × Ref)}
    {rest : List Frame} {s : InterpState} {w : World}
    (hb : fr.body.blocks[fr.block]? = some blk)
    (hp : ∀ w_fr, (placeBase P { fr with work := w_fr } e.place :
      InterpM Env World (Ref × TypeId × List Step × Frame)) = pure (r0, ty0, steps0, { fr with work := w_fr }))
    (hw : ∀ w_fr, (walkPlain P { fr with work := w_fr } r0 ty0 steps0 :
      InterpM Env World (Ref × TypeId × List Step)) = pure (r1, ty1, []))
    (hne : ∀ sp slot off get set ty p, r1 ≠ .entryLane sp slot off get set ty p)
    (hnp : packedLane? r1 = false) (hwh : wholeRef r1 = ref)
    (hrest : List.Forall₂ (EffTarget P fr) rest_eff refs) :
    Steps P host I
      ⟨{ fr with work := [.walk r0 ty0 steps0 (.effect ⟨v, g, argv, e, rest_eff, acc, #[]⟩)] } :: rest⟩ s w
      ⟨{ fr with work := [.invoke v g argv (acc ++ ((e :: rest_eff).zip (ref :: refs) |>.map
        fun (ea, rf) => (ea.bindingIdx, rf)).toArray) #[]] } :: rest⟩ s w := by
  induction hrest generalizing e ref r0 ty0 steps0 r1 ty1 acc with
  | nil =>
    refine .single ?_
    unfold StepTo
    simp only [Sem.step, hb, expectSome_some, pure_bind, stepWork, hw, afterPlace]
    rw [effectLocated_plain hne hnp hwh]
    simp only [nextEffect, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, pure_bind,
      Array.map_empty, List.append_nil, Array.push_eq_append]
    rfl
  | @cons next ref' more refs' ht_next hrest' ih =>
    obtain ⟨_, r0', ty0', steps0', r1', ty1', hp', hw', hne', hnp', hwh'⟩ := ht_next
    have hstep1 : StepTo P host I
        ⟨{ fr with work := [.walk r0 ty0 steps0 (.effect ⟨v, g, argv, e, next :: more, acc, #[]⟩)] } :: rest⟩ s w
        ⟨{ fr with work := [.walk r0' ty0' steps0' (.effect ⟨v, g, argv, next, more,
          acc.push (e.bindingIdx, ref), #[]⟩)] } :: rest⟩ s w := by
      unfold StepTo
      simp only [Sem.step, hb, expectSome_some, pure_bind, stepWork, hw, afterPlace]
      rw [effectLocated_plain hne hnp hwh]
      simp only [nextEffect, locateEffects, Array.find?_empty, hp', pure_bind]
      rfl
    have hih := ih hp' hw' hne' hnp' hwh' (acc := acc.push (e.bindingIdx, ref))
    have heq : acc.push (e.bindingIdx, ref) ++ (((next :: more).zip (ref' :: refs')).map
        fun (ea, rf) => (ea.bindingIdx, rf)).toArray =
        acc ++ (((e :: next :: more).zip (ref :: ref' :: refs')).map
        fun (ea, rf) => (ea.bindingIdx, rf)).toArray := by
      apply Array.ext'
      simp only [Array.toList_append, Array.toList_push, List.zip_cons_cons, List.map_cons,
        List.append_assoc, List.cons_append, List.nil_append]
    rw [heq] at hih
    exact .step hstep1 hih

/-- `define v = call g(args) uses effs` of a body, with every effect argument resolving to a plain reference:
    the steps to the call's `.invoke` work item. -/
theorem steps_toInvoke {fr : Frame} {blk : Block} {id v : Nat} {sp : String} {g : FuncId}
    {args : Array Operand} {effs : Array EffectArg} {f : Func} {owner : Owner} {proj dimpl : Bool}
    {res : TypeId} {b : Body} {argv : Array Value} {refs : List Ref}
    {rest : List Frame} {s : InterpState} {w : World}
    (h : AtStmt fr blk ⟨id, .define v (.call sp g args effs)⟩) (hg : P.funcs[g]? = some f)
    (hk : f.kind = .body owner proj dimpl res b)
    (ha : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv)
    (heffs : List.Forall₂ (EffTarget P fr) effs.toList refs) :
    Steps P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.invoke v g argv ((effs.toList.zip refs |>.map
        fun (ea, rf) => (ea.bindingIdx, rf)).toArray) #[]] } :: rest⟩ s w := by
  cases hlist : effs.toList with
  | nil =>
    rw [hlist] at heffs
    cases heffs
    refine .single ?_
    unfold StepTo
    rw [step_atStmt P host h]
    simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, ha, hk, hlist]
    rfl
  | cons e more =>
    rw [hlist] at heffs
    cases heffs with
    | cons ht hrest =>
      rename_i ref refs'
      obtain ⟨_, r0, ty0, steps0, r1, ty1, hp, hw, hne, hnp, hwh⟩ := ht
      have hstep1 : StepTo P host I ⟨fr :: rest⟩ s w
          ⟨{ fr with work := [.walk r0 ty0 steps0 (.effect ⟨v, g, argv, e, more, #[], #[]⟩)] } :: rest⟩ s w := by
        unfold StepTo
        rw [step_atStmt P host h]
        have hp0 : (placeBase P fr e.place : InterpM Env World (Ref × TypeId × List Step × Frame)) =
            pure (r0, ty0, steps0, fr) := by
          have h := hp fr.work
          cases fr
          exact h
        simp only [execStatement, statementWork, hg, expectSome_some, pure_bind, ha, hk, hlist,
          locateEffects, Array.find?_empty, hp0]
        rfl
      have hwalk := steps_walkEffects (P := P) (host := host) (I := I) (v := v) (g := g) (argv := argv)
        h.block hp hw hne hnp hwh hrest (acc := #[]) (rest := rest) (s := s) (w := w)
      simp only [Array.empty_append] at hwalk ⊢
      exact .step hstep1 hwalk

/-- The call's work item, when `enter` makes the callee's frame: one step. -/
theorem stepTo_invoke {fr fr₀ : Frame} {blk : Block} {v : Nat} {g : FuncId} {argv : Array Value}
    {effects : Array (Nat × Ref)} {rest : List Frame} {s s₀ : InterpState} {w w₀ : World}
    (hb : fr.body.blocks[fr.block]? = some blk)
    (he : EnterOk P host I g argv effects s w fr₀ s₀ w₀) :
    StepTo P host I ⟨{ fr with work := [.invoke v g argv effects #[]] } :: rest⟩ s w
      ⟨fr₀ :: { fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest⟩ s₀ w₀ := by
  unfold StepTo
  unfold EnterOk at he
  simp only [Sem.step, hb, expectSome_some, pure_bind, stepWork, go_map, go_bind, Fe.M.exec_bind]
  rw [he]
  rfl

/-- `define v = call g(args) uses effs` of a body: the steps to the callee's frame. -/
theorem steps_invoke {fr fr₀ : Frame} {blk : Block} {id v : Nat} {sp : String} {g : FuncId}
    {args : Array Operand} {effs : Array EffectArg} {f : Func} {owner : Owner} {proj dimpl : Bool}
    {res : TypeId} {b : Body} {argv : Array Value} {refs : List Ref}
    {rest : List Frame} {s s₀ : InterpState} {w w₀ : World}
    (h : AtStmt fr blk ⟨id, .define v (.call sp g args effs)⟩) (hg : P.funcs[g]? = some f)
    (hk : f.kind = .body owner proj dimpl res b)
    (ha : (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv)
    (heffs : List.Forall₂ (EffTarget P fr) effs.toList refs)
    (he : EnterOk P host I g argv ((effs.toList.zip refs |>.map fun (ea, rf) => (ea.bindingIdx, rf)).toArray)
      s w fr₀ s₀ w₀) :
    Steps P host I ⟨fr :: rest⟩ s w
      ⟨fr₀ :: { fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest⟩ s₀ w₀ :=
  (steps_toInvoke h hg hk ha heffs).trans (.single (stepTo_invoke h.block he))

/-- The call's work item, when `enter` ends the run with `e`: the step exits so. -/
theorem stepExits_invoke {fr : Frame} {blk : Block} {v : Nat} {g : FuncId} {argv : Array Value}
    {effects : Array (Nat × Ref)} {rest : List Frame} {s : InterpState} {w : World} {e : Exit World}
    (hb : fr.body.blocks[fr.block]? = some blk)
    (he : (((enter P host g argv effects).run s).run).exec I w = some (.error e)) :
    StepExits P host I ⟨{ fr with work := [.invoke v g argv effects #[]] } :: rest⟩ s w e := by
  unfold StepExits
  simp only [Sem.step, hb, expectSome_some, pure_bind, stepWork, go_map, go_bind, Fe.M.exec_bind]
  rw [he]

end Steps

/-! ## Soundness -/

/-- What a run of the callee `g` on the U values `vs`, from `G`, `s`, `w`, gives the spec, for the statement's
    soundness: its record in `fns` lowers a body, and a call of that body on arguments and effect arguments `ArgsRel`
    relates to `vs`, under any caller frames, returns a value related to `vals`' first, in a ghost world as large and
    cells that keep the old ones, with `StRel` relating the world to `hs'`. -/
def CalleeRet (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (fns : List FnRec) (g : String)
    (vs : List Fe.Sonatina.H.Val) (G : W) (s : InterpState) (w : World) (vals : List Fe.Sonatina.H.Val)
    (hs' : Fe.Sonatina.H.State) : Prop :=
  ∀ r', recOf fns g = some r' → ∃ f func owner proj dimpl res body, r'.func? = some f ∧ P.funcs[f]? = some func ∧
    func.kind = .body owner proj dimpl res body ∧
    ∀ argv effects rest, ArgsRel G s r' argv effects vs → ∃ G' x s' w', G ≤ G' ∧ G'.spent = G.spent ∧ CellsKeep s.cells.size s s' G G' ∧
      ReturnsTo P host I f argv effects rest s w x s' w' ∧ ValRel G' s' r'.ret x vals.head? ∧ StRel G' s' w' hs'

/-- The caller frames `rest` under a frame that halts are quiet: each has no work, holds no lane copy
    (`frameCopies`) and is at a block of its body.  The spec's `ReturnWord` unwinds through them (`unwind`, the
    `storeBacks` of `heldCopies`) to its `stop`; so each caller takes the unwind's two steps and stores nothing back.
    A revert does not unwind and needs none of this, but it is not exempted: one condition for every halt is simpler,
    and `Inv` gives it anyway for each caller parked at its call (`quiet_park`). -/
def Quiet (rest : List Frame) : Prop :=
  ∀ c ∈ rest, c.work = [] ∧ frameCopies c = #[] ∧ (c.body.blocks[c.block]?).isSome

theorem quiet_nil : Quiet [] := by
  intro c hc
  cases hc

/-- As `CalleeRet`, for a run of the callee that halts with `o`: a call of its body under quiet caller frames
    (`Quiet`) exits with an exit `o` matches. -/
def CalleeHalt (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (fns : List FnRec) (g : String)
    (vs : List Fe.Sonatina.H.Val) (G : W) (s : InterpState) (w : World) (o : Fe.Sonatina.H.Outcome) : Prop :=
  ∀ r', recOf fns g = some r' → ∃ f func owner proj dimpl res body, r'.func? = some f ∧ P.funcs[f]? = some func ∧
    func.kind = .body owner proj dimpl res body ∧
    ∀ argv effects rest, ArgsRel G s r' argv effects vs → Quiet rest → ∃ e,
      ExitsWith P host I f argv effects rest s w e ∧ OutMatches o e

section Sound

variable {P : Program} {fns : List FnRec} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame}
  {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement} {w : World} {i : HStmt} {g : String}
  {ops : List Fe.Sonatina.Operand} {vs : List Fe.Sonatina.H.Val}

private theorem forall₂_effects_mem {P : Program} {fr : Frame} :
    ∀ {es : List EffectArg} {refs : List Ref}, List.Forall₂ (EffTarget P fr) es refs →
      ∀ q ref, (q, ref) ∈ (es.zip refs |>.map fun (ea, rf) => (ea.bindingIdx, rf)) → plainRef ref = true
  | [], [], .nil, _, _, h => by simp at h
  | e :: es, rf :: refs, .cons ht hrest, q, ref, h => by
    simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at h
    rcases h with h0 | h1
    · cases h0
      exact ht.1
    · exact forall₂_effects_mem hrest q ref h1

private theorem forall₂_effects_find {P : Program} {fr : Frame} {q : Nat}
    {es : List EffectArg} {refs : List Ref} (hfa : List.Forall₂ (EffTarget P fr) es refs) :
    ∀ {e : EffectArg}, es.find? (·.bindingIdx == q) = some e →
      ∃ rf, ((es.zip refs |>.map fun (ea, rf) => (ea.bindingIdx, rf)).find? (·.1 == q)).map (·.2) = some rf ∧
        EffTarget P fr e rf := by
  induction hfa with
  | nil => intro e h; simp at h
  | @cons x rf es refs ht hrest ih =>
    intro e h
    rw [List.find?_cons] at h
    cases hq : (x.bindingIdx == q)
    · rw [hq] at h
      obtain ⟨rf', h1, h2⟩ := ih h
      exact ⟨rf', by simp only [List.zip_cons_cons, List.map_cons, List.find?_cons, hq]; exact h1, h2⟩
    · rw [hq] at h
      cases h
      exact ⟨rf, by simp only [List.zip_cons_cons, List.map_cons, List.find?_cons, hq, Option.map_some], ht⟩

/-- The arguments and effect arguments of an accepted call: the spec's values, the effect targets, and `ArgsRel`
    relating them to the U call's. -/
theorem callOk_args {r' : FnRec} {args : Array Operand} {effs : Array EffectArg}
    (hinv : Inv G s base P b r fr env a) (hsz : args.size = r'.arity) (hlen : ops.length = r'.params.length)
    (hall : ∀ o ∈ args, (a.cls o.value).isSome) (heffs : ∀ e ∈ effs, (effectArgSrc P b r a e).isSome)
    (hps : ∀ p o, (p, o) ∈ r'.params.zip ops → callParamOk P b r a args effs p o = true)
    (ha : ops.mapM (evalOp env) = some vs) :
    ∃ argv refs, (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv ∧
      List.Forall₂ (EffTarget P fr) effs.toList refs ∧
      ArgsRel G s r' argv ((effs.toList.zip refs |>.map fun (ea, rf) => (ea.bindingIdx, rf)).toArray) vs := by
  obtain ⟨argv, hargv, hasz, hget⟩ := array_mapM_isSome (f := fun o : Operand => Fold.valP fr o.value) (xs := args)
    (fun o ho => by
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hall o ho)
      obtain ⟨y, hy, -⟩ := hinv.vals _ _ hc
      simp [Fold.valP, hy])
  obtain ⟨refs, hrefs⟩ := effectArgs_exists hinv (es := effs.toList)
    (fun e he => heffs e (Array.mem_toList_iff.mp he))
  obtain ⟨hvl, hvget⟩ := list_mapM_getElem? ha
  refine ⟨argv, refs, Fold.array_mapM_some (fun o y h => Fold.value_eq (Fold.valP_some h)) hargv, hrefs,
    by rw [hasz, hsz], by rw [hvl, hlen], fun j p x hp hx => ?_, fun q ref hmem => ?_⟩
  · rw [hvget j] at hx
    obtain ⟨o, hoj, hox⟩ := Option.bind_eq_some_iff.mp hx
    have hpo := hps p o (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hp, hoj⟩))
    unfold callParamOk at hpo
    unfold InputRel
    cases hin : p.input with
    | param k =>
      rw [hin] at hpo
      dsimp only at hpo
      unfold paramOk at hpo
      rw [hin] at hpo
      dsimp only at hpo
      cases harg : args[k]? with
      | none => rw [harg] at hpo; cases hpo
      | some arg =>
        rw [harg] at hpo
        dsimp only at hpo
        simp only [Bool.and_eq_true, beq_iff_eq] at hpo
        obtain ⟨hcl, hvi⟩ := hpo
        obtain ⟨y, hy, hrel⟩ := hinv.vals _ _ hcl
        rw [valIs_eq hvi, Option.bind_some, hox] at hrel
        refine ⟨y, ?_, hrel⟩
        rw [hget k, harg]
        simp [Fold.valP, hy]
    | effect q =>
      rw [hin] at hpo
      dsimp only at hpo

      cases hfind : effs.find? (·.bindingIdx == q) with
      | none => rw [hfind] at hpo; cases hpo
      | some e =>
        rw [hfind] at hpo
        dsimp only at hpo
        cases hsrc : effectArgSrc P b r a e with
        | none => rw [hsrc] at hpo; cases hpo
        | some opt =>
          cases opt with
          | none => rw [hsrc] at hpo; cases hpo
          | some cp =>
            rcases cp with ⟨cls, op⟩
            rw [hsrc] at hpo
            dsimp only at hpo
            simp only [Bool.and_eq_true, beq_iff_eq] at hpo
            obtain ⟨hcls, hop⟩ := hpo
            have hfind_list : effs.toList.find? (·.bindingIdx == q) = some e := by
              rw [← Array.find?_toList] at hfind; exact hfind
            obtain ⟨rf, hrf_find, hrf_t⟩ := forall₂_effects_find hrefs hfind_list
            obtain ⟨rf', hrf_t', hval⟩ := effectArgSrc_effTarget hinv hsrc
            have hrf_eq := hrf_t'.unique hrf_t
            subst hrf_eq
            have hop_eq := opEq_eq hop
            subst hop_eq
            dsimp only at hval
            rw [hox] at hval
            refine ⟨rf', ?_, hcls ▸ hval⟩
            rw [← Array.find?_toList]
            exact hrf_find
  · exact forall₂_effects_mem hrefs q ref (List.mem_toArray.mp hmem)

/-- C1, a call that returns: `Sim` of the statement, from the callee's return (`CalleeRet`). -/
theorem call_sound {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection}
    {rest : List Frame} {vals : List Fe.Sonatina.H.Val} {hs' : Fe.Sonatina.H.State} {env' : HEnv}
    (hok : callOk P fns b r a st [i] = some a') (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st)
    (hsi : i.inst = .base (.call g ops)) (ha : ops.mapM (evalOp env) = some vs)
    (hc : CalleeRet P (specHost regionLen creations) I fns g vs G s w vals hs')
    (hb : bindVals S.module.structs env i.dsts vals = some env') :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 (.cont env' hs') := by
  obtain ⟨i', g', ops', r', v, sp, f, args, effs, hseg, hinst, hrec, hkind, hfun, hsz, hlen, hall, heffs, hps,
      hv, -, hres⟩ := callOk_cases hok
  cases hseg
  rw [hsi] at hinst
  cases hinst
  obtain ⟨f', func, owner, proj, dimpl, res, body, hf', hfunc, hfk, hrun⟩ := hc r' hrec
  rw [hfun] at hf'
  cases hf'
  obtain ⟨id, kind⟩ := st
  simp only at hkind
  subst hkind
  obtain ⟨argv, refs, hargv, hrefs, hargs⟩ := callOk_args hinv hsz hlen hall heffs hps ha
  obtain ⟨G', x, s', w', hG, hsp, hk, ⟨fr₀, s₀, w₀, frR, hent, hsteps, hatr⟩, hx, hrel'⟩ :=
    hrun argv _ ({ fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest) hargs
  have hv' : v < fr.env.size := hinv.envSize ▸ hv
  refine ⟨G', s', w', (fr.setVal v x).succ, hG, hk.mono hinv.baseLe,
    (steps_invoke hat hfunc hfk hargv hrefs hent).trans (hsteps.trans
      (Fold.steps_return hatr hinv.frOk hat.block hat.stmt hv')), rfl, rfl, ?_, hrel'⟩
  have hinv' := hinv.mono hG hk (hsp ▸ hinv.spent)
  rcases hres with ⟨hd, hvn, rfl⟩ | ⟨y, t, hd, hy, hvy, rfl⟩
  · rw [hd] at hb
    have hvals : vals = [] := by
      unfold bindVals at hb
      split at hb
      · next hl =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.length_nil] at hl
        exact List.eq_nil_of_length_eq_zero hl.1.symm
      · cases hb
    subst hvals
    have henv := bindVals_nil hb
    subst henv
    refine Inv.setVal hinv' (fun _ _ => rfl) (fun _ h => h) hv ?_ (fun k hk => by rw [hvn] at hk; cases hk)
    rw [hvn]
    exact hx
  · rw [hd] at hb
    obtain ⟨hv1, rfl⟩ : ∃ hv1, vals = [hv1] := by
      unfold bindVals at hb
      split at hb
      · next hl =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.length_cons, List.length_nil] at hl
        exact List.length_eq_one_iff.mp hl.1.symm
      · cases hb
    have henv := bindVals_one hb
    subst henv
    refine Inv.setVal hinv' (fun j hj => insert_ne (fun he => hy (he ▸ hj))) (fun _ h => List.mem_cons_of_mem _ h)
      hv ?_ (fun k hk => by rw [hvy] at hk; cases hk; exact List.mem_cons_self)
    rw [hvy]
    simpa [evalOp] using hx

/-- A frame `Inv` relates holds no lane copy: it has no work, no pending call, no session and no borrow. -/
theorem Inv.noCopies (hinv : Inv G s base P b r fr env a) : frameCopies fr = #[] := by
  have hw := hinv.work
  have hp := hinv.pending
  have hb := hinv.borrows
  have hs := hinv.sessions
  clear hinv
  cases fr
  simp_all [frameCopies, workCopies, sessionsCopies]

/-- A caller parked at its call (`steps_invoke`'s frame) over quiet frames is quiet: it has no work (it has just
    made the call), and no lane copies, as `Inv` gives (the call's pending copies none, `sessions` and `borrows`
    empty); its block is the statement's (`AtStmt`). -/
theorem quiet_park {rest : List Frame} {v : ValueId} (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st)
    (hq : Quiet rest) : Quiet ({ fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest) := by
  have hb := hinv.borrows
  have hs := hinv.sessions
  have hblk := hat.block
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨rfl, ?_, by simp [hblk]⟩
    clear hinv hat hq hblk
    cases fr
    simp_all [frameCopies, workCopies, sessionsCopies]
  · exact hq c hc

/-- C1, a call that halts: `Sim` of the statement under quiet caller frames, from the callee's exit (`CalleeHalt`). -/
theorem callHalt_sound {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {rest : List Frame} {o : Fe.Sonatina.H.Outcome}
    (hok : callOk P fns b r a st [i] = some a') (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st)
    (hsi : i.inst = .base (.call g ops)) (ha : ops.mapM (evalOp env) = some vs)
    (hc : CalleeHalt P (specHost regionLen creations) I fns g vs G s w o) (hq : Quiet rest) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 (.halt o) := by
  obtain ⟨i', g', ops', r', v, sp, f, args, effs, hseg, hinst, hrec, hkind, hfun, hsz, hlen, hall, heffs, hps,
      -, -, -⟩ := callOk_cases hok
  cases hseg
  rw [hsi] at hinst
  cases hinst
  obtain ⟨f', func, owner, proj, dimpl, res, body, hf', hfunc, hfk, hrun⟩ := hc r' hrec
  rw [hfun] at hf'
  cases hf'
  obtain ⟨id, kind⟩ := st
  simp only at hkind
  subst hkind
  obtain ⟨argv, refs, hargv, hrefs, hargs⟩ := callOk_args hinv hsz hlen hall heffs hps ha
  obtain ⟨e, hex, hm⟩ :=
    hrun argv _ ({ fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest) hargs (quiet_park hinv hat hq)
  refine ⟨e, ?_, hm⟩
  rcases hex with he | ⟨fr₀, s₀, w₀, m, s', w', hent, hsteps, hx⟩
  · exact ⟨_, s, w, (steps_toInvoke hat hfunc hfk hargv hrefs), stepExits_invoke hat.block he⟩
  · exact ⟨m, s', w', (steps_invoke hat hfunc hfk hargv hrefs hent).trans hsteps, hx⟩


/-! ## Budgeted calls (`Budgets`, `CalleeRetB`, `CalleeHaltB`, T5d) -/

/-- Whether every erased capability argument of `r'` passed at a call site has a class guaranteeing `PlainErasedArg`. -/
def erasedCapsCallOk (P : Program) (a : Abs) (r' : FnRec) (args : Array Operand) : Bool :=
  (List.range args.size).all fun i =>
    if isErasedCapParamP P r' i then
      match args[i]?.bind (fun o => a.cls o.value) with
      | some c => c.isPlainErased
      | none => false
    else true

/-- Like `callOk`, additionally charging `budgetOf B g` to `a.spent`, verifying `a.spent + budgetOf B g ≤ myBudget`,
    and (when `allowCap = true`) verifying `erasedCapsCallOk`. -/
def callOkB (B : Budgets) (myBudget : Nat) (P : Program) (fns : List FnRec) (b : Body) (r : FnRec) (a : Abs)
    (st : Statement) (seg : List HStmt) (allowCap : Bool := true) : Option Abs :=
  match seg with
  | [⟨_, .base (.call g _)⟩] =>
    let bg := budgetOf B g
    let capOk : Bool :=
      if allowCap then
        match st.kind, recOf fns g with
        | .define _ (.call _ _ args _), some r' => erasedCapsCallOk P a r' args
        | _, _ => false
      else true
    if a.spent + bg ≤ myBudget then
      if capOk then
        (callOk P fns b r a st seg).map fun a' => { a' with spent := a.spent + bg }
      else none
    else none
  | _ => none

/-- Like `CalleeRet`, permitting `ArgsRelB`, `ErasedCapsRel` (when `allowCap = true`), and bounding the callee's heap spend by `budgetOf B g`. -/
def CalleeRetB (B : Budgets) (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (fns : List FnRec)
    (g : String) (vs : List Fe.Sonatina.H.Val) (G : W) (s : InterpState) (w : World)
    (vals : List Fe.Sonatina.H.Val) (hs' : Fe.Sonatina.H.State) (allowCap : Bool := true) : Prop :=
  ∀ r', recOf fns g = some r' → ∃ f func owner proj dimpl res body, r'.func? = some f ∧ P.funcs[f]? = some func ∧
    func.kind = .body owner proj dimpl res body ∧
    ∀ argv effects rest, ArgsRelB G s r' argv effects vs → (allowCap = true → ErasedCapsRel P r' argv) →
      ∃ G' x s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B g ∧ CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P host I f argv effects rest s w x s' w' ∧ ValRel G' s' r'.ret x vals.head? ∧ StRel G' s' w' hs'

/-- `CalleeRetB`, the callee's ghost world being `Q` as well. -/
def CalleeRetQ (Q : W → Prop) (B : Budgets) (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv)
    (fns : List FnRec) (g : String) (vs : List Fe.Sonatina.H.Val) (G : W) (s : InterpState) (w : World)
    (vals : List Fe.Sonatina.H.Val) (hs' : Fe.Sonatina.H.State) (allowCap : Bool := true) : Prop :=
  ∀ r', recOf fns g = some r' → ∃ f func owner proj dimpl res body, r'.func? = some f ∧ P.funcs[f]? = some func ∧
    func.kind = .body owner proj dimpl res body ∧
    ∀ argv effects rest, ArgsRelB G s r' argv effects vs → (allowCap = true → ErasedCapsRel P r' argv) →
      ∃ G' x s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B g ∧ CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P host I f argv effects rest s w x s' w' ∧ ValRel G' s' r'.ret x vals.head? ∧ StRel G' s' w' hs' ∧
        Q G'

/-- Like `Quiet`, allowing caller frames with non-unwinding work items (such as `[.located ...]`
    waiting for `StorageMap::locate` during a compositional `.entry` place walk). -/
def QuietB (rest : List Frame) : Prop :=
  ∀ c ∈ rest, c.work.all (fun i => !(i matches .unwind ..)) = true ∧ frameCopies c = #[] ∧ (c.body.blocks[c.block]?).isSome

theorem Quiet.toB {rest : List Frame} (h : Quiet rest) : QuietB rest :=
  fun c hc => let ⟨hw, hcp, hbl⟩ := h c hc; ⟨by simp [hw], hcp, hbl⟩

theorem quietB_nil : QuietB [] := fun _ h => nomatch h

theorem quietB_park {rest : List Frame} {v : ValueId} (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st)
    (hq : QuietB rest) : QuietB ({ fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest) := by
  have hb := hinv.borrows
  have hs := hinv.sessions
  have hblk := hat.block
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨rfl, ?_, by simp [hblk]⟩
    clear hinv hat hq hblk
    cases fr
    simp_all [frameCopies, workCopies, sessionsCopies]
  · exact hq c hc

/-- Like `CalleeHalt`, permitting `ArgsRelB`, `ErasedCapsRel` (when `allowCap = true`), and `QuietB` caller frames. -/
def CalleeHaltB (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv) (fns : List FnRec) (g : String)
    (vs : List Fe.Sonatina.H.Val) (G : W) (s : InterpState) (w : World) (o : Fe.Sonatina.H.Outcome)
    (allowCap : Bool := true) : Prop :=
  ∀ r', recOf fns g = some r' → ∃ f func owner proj dimpl res body, r'.func? = some f ∧ P.funcs[f]? = some func ∧
    func.kind = .body owner proj dimpl res body ∧
    ∀ argv effects rest, ArgsRelB G s r' argv effects vs → (allowCap = true → ErasedCapsRel P r' argv) →
      QuietB rest → ∃ e, ExitsWith P host I f argv effects rest s w e ∧ OutMatches o e

theorem callOkB_spec {B : Budgets} {myBudget : Nat} {allowCap : Bool} {a a' : Abs} {i : HStmt} {g : String}
    {ops : List Fe.Sonatina.Operand}
    (hok : callOkB B myBudget P fns b r a st [i] allowCap = some a') (hsi : i.inst = .base (.call g ops)) :
    a.spent + budgetOf B g ≤ myBudget ∧
    (allowCap = true → ∀ v sp f args effs r', st.kind = .define v (.call sp f args effs) → recOf fns g = some r' →
      erasedCapsCallOk P a r' args = true) ∧
    ∃ a0, callOk P fns b r a st [i] = some a0 ∧ a' = { a0 with spent := a.spent + budgetOf B g } := by
  obtain ⟨dsts, inst⟩ := i
  simp only at hsi; subst hsi
  unfold callOkB at hok
  dsimp only at hok
  by_cases hle : a.spent + budgetOf B g ≤ myBudget
  · simp only [hle, ↓reduceIte] at hok
    cases hcap : (if allowCap = true then match st.kind, recOf fns g with
        | .define _ (.call _ _ args _), some r' => erasedCapsCallOk P a r' args | _, _ => false else true) with
    | false => simp [hcap] at hok
    | true =>
      simp only [hcap, ↓reduceIte, Option.map_eq_some_iff] at hok
      obtain ⟨a0, h0, rfl⟩ := hok
      refine ⟨hle, ?_, a0, h0, rfl⟩
      intro hall v sp f args effs r' hkind hrec
      simp only [hall, ↓reduceIte, hkind, hrec] at hcap
      exact hcap
  · simp [hle] at hok

theorem callOkB_inst {B : Budgets} {myBudget : Nat} {allowCap : Bool} {a a' : Abs} {i : HStmt}
    (hok : callOkB B myBudget P fns b r a st [i] allowCap = some a') :
    ∃ g ops, i.inst = .base (.call g ops) := by
  obtain ⟨dsts, inst⟩ := i
  unfold callOkB at hok
  cases inst with
  | base bi =>
    cases bi with
    | call g ops => exact ⟨g, ops, rfl⟩
    | _ => simp at hok
  | _ => simp at hok

private theorem callOk_args_erasedCaps {I : ExecutionEnv} {w : World} {r' : FnRec} {args : Array Operand} {effs : Array EffectArg}
    (hinv : Inv G s base P b r fr env a) (hsz : args.size = r'.arity) (hlen : ops.length = r'.params.length)
    (hall : ∀ o ∈ args, (a.cls o.value).isSome) (heffs : ∀ e ∈ effs, (effectArgSrc P b r a e).isSome)
    (hps : ∀ p o, (p, o) ∈ r'.params.zip ops → callParamOk P b r a args effs p o = true)
    (ha : ops.mapM (evalOp env) = some vs) :
    ∃ argv refs, (args.mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure argv ∧
      List.Forall₂ (EffTarget P fr) effs.toList refs ∧
      ArgsRel G s r' argv ((effs.toList.zip refs |>.map fun (ea, rf) => (ea.bindingIdx, rf)).toArray) vs ∧
      (erasedCapsCallOk P a r' args = true → ErasedCapsRel P r' argv) := by
  obtain ⟨argv, hargv, hasz, hget⟩ := array_mapM_isSome (f := fun o : Operand => Fold.valP fr o.value) (xs := args)
    (fun o ho => by
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hall o ho)
      obtain ⟨y, hy, -⟩ := hinv.vals _ _ hc
      simp [Fold.valP, hy])
  obtain ⟨argv', refs, hargv', hrefs, hargs⟩ := callOk_args hinv hsz hlen hall heffs hps ha
  have hpureEq : (pure argv : InterpM Env World (Array Value)) = pure argv' :=
    (Fold.array_mapM_some (fun o y h => Fold.value_eq (Fold.valP_some h)) hargv).symm.trans hargv'
  have hargEq : argv = argv' := by
    have hrun := congrArg (fun m => (m.run s).run I w) hpureEq
    simp only [pure, StateT.pure, ExceptT.pure, ExceptT.mk, ReaderT.pure, StateT.run, ExceptT.run] at hrun
    cases hrun; rfl
  subst hargEq
  refine ⟨argv, refs, hargv', hrefs, hargs, fun hcap k av hk hav => ?_⟩
  have hlt : k < args.size := hasz ▸ (Array.getElem?_eq_some_iff.mp hav).1
  have hmem := List.all_eq_true.mp hcap k (List.mem_range.mpr hlt)
  simp only [hk, ↓reduceIte, Array.getElem?_eq_getElem hlt, Option.bind_some] at hmem
  cases hcls : a.cls args[k].value with
  | none => simp [hcls] at hmem
  | some c =>
    rw [hcls] at hmem
    obtain ⟨y, hy, hrel⟩ := hinv.vals _ _ hcls
    have hyEq : argv[k]? = some y := by
      rw [hget k, Array.getElem?_eq_getElem hlt]
      simp [Fold.valP, hy]
    rw [hav] at hyEq
    cases hyEq
    exact ValRel.plainErasedArg hmem hrel

theorem call_soundQ {Q : W → Prop} {B : Budgets} {myBudget : Nat} {allowCap : Bool} {regionLen : Nat}
    {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {S : HSection} {rest : List Frame} {vals : List Fe.Sonatina.H.Val}
    {hs' : Fe.Sonatina.H.State} {env' : HEnv}
    (hok : callOkB B myBudget P fns b r a st [i] allowCap = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk st) (hsi : i.inst = .base (.call g ops)) (ha : ops.mapM (evalOp env) = some vs)
    (hc : CalleeRetQ Q B P (specHost regionLen creations) I fns g vs G s w vals hs' allowCap)
    (hb : bindVals S.module.structs env i.dsts vals = some env') :
    ∃ G' s' w' fr', G ≤ G' ∧ CellsKeep base s s' G G' ∧
      Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧ fr'.block = fr.block ∧
      fr'.stmt = fr.stmt + 1 ∧ Inv G' s' base P b r fr' env' a' ∧ StRel G' s' w' hs' ∧ Q G' := by
  obtain ⟨_, hcapOk, a0, hok0, rfl⟩ := callOkB_spec hok hsi
  obtain ⟨i', g', ops', r', v, sp, f, args, effs, hseg, hinst, hrec, hkind, hfun, hsz, hlen, hall, heffs, hps,
      hv, -, hres⟩ := callOk_cases hok0
  cases hseg
  rw [hsi] at hinst
  cases hinst
  obtain ⟨f', func, owner, proj, dimpl, res, body, hf', hfunc, hfk, hrun⟩ := hc r' hrec
  rw [hfun] at hf'
  cases hf'
  obtain ⟨id, kind⟩ := st
  simp only at hkind
  subst hkind
  obtain ⟨argv, refs, hargv, hrefs, hargs, hec0⟩ := callOk_args_erasedCaps (I := I) (w := w) hinv hsz hlen hall heffs hps ha
  have hec : allowCap = true → ErasedCapsRel P r' argv := fun hallow =>
    hec0 (hcapOk hallow v sp f args effs r' rfl hrec)
  obtain ⟨G', x, s', w', hG, hsp, hk, ⟨fr₀, s₀, w₀, frR, hent, hsteps, hatr⟩, hx, hrel', hQ⟩ :=
    hrun argv _ ({ fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest) hargs.toB hec
  have hv' : v < fr.env.size := hinv.envSize ▸ hv
  have hsp' : G'.spent ≤ a.spent + budgetOf B g := Nat.le_trans hsp (Nat.add_le_add_right hinv.spent _)
  refine ⟨G', s', w', (fr.setVal v x).succ, hG, hk.mono hinv.baseLe,
    (steps_invoke hat hfunc hfk hargv hrefs hent).trans (hsteps.trans
      (Fold.steps_return hatr hinv.frOk hat.block hat.stmt hv')), rfl, rfl, ?_, hrel', hQ⟩
  have hinv0 : Inv G' s' base P b r fr env { a with spent := a.spent + budgetOf B g } :=
    ⟨hinv.work, hinv.pending, hinv.borrows, hinv.sessions,
      fun u cu hu => (hinv.vals u cu hu).imp fun _ hc => ⟨hc.1, ValRel.mono hG hk _ hc.2⟩,
      hinv.rho, hinv.roots.mono hG hk, hinv.varsIn, hinv.body, hinv.flags, hinv.envSize,
      Nat.le_trans hinv.baseLe hk.1,
      fun k off len hw => let ⟨hk', hwr⟩ := hinv.written k off len hw; ⟨hk', fun blk o he => hG.2.2.1 _ (hwr blk o he)⟩,
      hsp', hinv.extIn, hinv.extSnaps, hinv.tags⟩
  rcases hres with ⟨hd, hvn, rfl⟩ | ⟨y, t, hd, hy, hvy, rfl⟩
  · rw [hd] at hb
    have hvals : vals = [] := by
      unfold bindVals at hb
      split at hb
      · next hl =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.length_nil] at hl
        exact List.eq_nil_of_length_eq_zero hl.1.symm
      · cases hb
    subst hvals
    have henv := bindVals_nil hb
    subst henv
    refine Inv.setVal hinv0 (fun _ _ => rfl) (fun _ h => h) hv ?_ (fun k hk => by rw [hvn] at hk; cases hk)
    rw [hvn]
    exact hx
  · rw [hd] at hb
    obtain ⟨hv1, rfl⟩ : ∃ hv1, vals = [hv1] := by
      unfold bindVals at hb
      split at hb
      · next hl =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.length_cons, List.length_nil] at hl
        exact List.length_eq_one_iff.mp hl.1.symm
      · cases hb
    have henv := bindVals_one hb
    subst henv
    refine Inv.setVal hinv0 (fun j hj => insert_ne (fun he => hy (he ▸ hj))) (fun _ h => List.mem_cons_of_mem _ h)
      hv ?_ (fun k hk => by rw [hvy] at hk; cases hk; exact List.mem_cons_self)
    rw [hvy]
    simpa [evalOp] using hx

theorem call_soundB {B : Budgets} {myBudget : Nat} {allowCap : Bool} {regionLen : Nat}
    {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {S : HSection} {rest : List Frame} {vals : List Fe.Sonatina.H.Val}
    {hs' : Fe.Sonatina.H.State} {env' : HEnv}
    (hok : callOkB B myBudget P fns b r a st [i] allowCap = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk st) (hsi : i.inst = .base (.call g ops)) (ha : ops.mapM (evalOp env) = some vs)
    (hc : CalleeRetB B P (specHost regionLen creations) I fns g vs G s w vals hs' allowCap)
    (hb : bindVals S.module.structs env i.dsts vals = some env') :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 (.cont env' hs') := by
  obtain ⟨G', s', w', fr', h1, h2, h3, h4, h5, h6, h7, -⟩ := call_soundQ (Q := fun _ => True) hok hinv hat hsi ha
    (fun r' hr => by
      obtain ⟨f, func, owner, proj, dimpl, res, body, h1, h2, h3, h4⟩ := hc r' hr
      refine ⟨f, func, owner, proj, dimpl, res, body, h1, h2, h3, fun argv effects rest ha he => ?_⟩
      obtain ⟨G', x, s', w', h1, h2, h3, h4, h5, h6⟩ := h4 argv effects rest ha he
      exact ⟨G', x, s', w', h1, h2, h3, h4, h5, h6, trivial⟩) hb
  exact ⟨G', s', w', fr', h1, h2, h3, h4, h5, h6, h7⟩

theorem callHalt_soundB {B : Budgets} {myBudget : Nat} {allowCap : Bool} {regionLen : Nat}
    {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {rest : List Frame} {o : Fe.Sonatina.H.Outcome}
    (hok : callOkB B myBudget P fns b r a st [i] allowCap = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk st) (hsi : i.inst = .base (.call g ops)) (ha : ops.mapM (evalOp env) = some vs)
    (hc : CalleeHaltB P (specHost regionLen creations) I fns g vs G s w o allowCap) (hq : QuietB rest) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 (.halt o) := by
  obtain ⟨_, hcapOk, a0, hok0, rfl⟩ := callOkB_spec hok hsi
  obtain ⟨i', g', ops', r', v, sp, f, args, effs, hseg, hinst, hrec, hkind, hfun, hsz, hlen, hall, heffs, hps,
      -, -, -⟩ := callOk_cases hok0
  cases hseg
  rw [hsi] at hinst
  cases hinst
  obtain ⟨f', func, owner, proj, dimpl, res, body, hf', hfunc, hfk, hrun⟩ := hc r' hrec
  rw [hfun] at hf'
  cases hf'
  obtain ⟨id, kind⟩ := st
  simp only at hkind
  subst hkind
  obtain ⟨argv, refs, hargv, hrefs, hargs, hec0⟩ := callOk_args_erasedCaps (I := I) (w := w) hinv hsz hlen hall heffs hps ha
  have hec : allowCap = true → ErasedCapsRel P r' argv := fun hallow =>
    hec0 (hcapOk hallow v sp f args effs r' rfl hrec)
  obtain ⟨e, hex, hm⟩ :=
    hrun argv _ ({ fr with work := [], pending := some ⟨.define v, #[]⟩ } :: rest) hargs.toB hec (quietB_park hinv hat hq)
  refine ⟨e, ?_, hm⟩
  rcases hex with he | ⟨fr₀, s₀, w₀, m, s', w', hent, hsteps, hx⟩
  · exact ⟨_, s, w, (steps_toInvoke hat hfunc hfk hargv hrefs), stepExits_invoke hat.block he⟩
  · exact ⟨m, s', w', (steps_invoke hat hfunc hfk hargv hrefs hent).trans hsteps, hx⟩

/-- Like `callOkB`, keeping `a.spent` unchanged when the callee is in `zeroRet` (it spends 0 heap on any returning
    path, while still checking headroom `a.spent + budgetOf B g ≤ myBudget` for halting paths). -/
def callOkBZ (zeroRet : List String) (B : Budgets) (myBudget : Nat) (P : Program) (fns : List FnRec) (b : Body)
    (r : FnRec) (a : Abs) (st : Statement) (seg : List HStmt) (allowCap : Bool := true) : Option Abs :=
  (callOkB B myBudget P fns b r a st seg allowCap).map fun a' =>
    match seg with
    | [⟨_, .base (.call g _)⟩] => if zeroRet.contains g then { a' with spent := a.spent } else a'
    | _ => a'

theorem callOkBZ_nil {zeroRet : List String} {B : Budgets} {myBudget : Nat} {allowCap : Bool} :
    callOkBZ zeroRet B myBudget P fns b r a st [] allowCap = none := rfl

theorem callOkBZ_inst {zeroRet : List String} {B : Budgets} {myBudget : Nat} {allowCap : Bool} {a a' : Abs} {i : HStmt}
    (hok : callOkBZ zeroRet B myBudget P fns b r a st [i] allowCap = some a') :
    ∃ g ops, i.inst = .base (.call g ops) := by
  unfold callOkBZ at hok
  rw [Option.map_eq_some_iff] at hok
  obtain ⟨_, h1, _⟩ := hok
  exact callOkB_inst h1

theorem callOkBZ_spec {zeroRet : List String} {B : Budgets} {myBudget : Nat} {allowCap : Bool} {a a' : Abs} {i : HStmt}
    {g : String} {ops : List Fe.Sonatina.Operand}
    (hok : callOkBZ zeroRet B myBudget P fns b r a st [i] allowCap = some a') (hsi : i.inst = .base (.call g ops)) :
    a.spent + budgetOf B g ≤ myBudget ∧
    ∃ a1, callOkB B myBudget P fns b r a st [i] allowCap = some a1 ∧
      a' = (if zeroRet.contains g then { a1 with spent := a.spent } else a1) := by
  unfold callOkBZ at hok
  rw [Option.map_eq_some_iff] at hok
  obtain ⟨a1, h1, ha'⟩ := hok
  obtain ⟨dsts, inst⟩ := i
  simp only at hsi; subst hsi
  exact ⟨(callOkB_spec h1 rfl).1, a1, h1, ha'.symm⟩

theorem call_soundBZ {zeroRet : List String} {B : Budgets} {myBudget : Nat} {allowCap : Bool} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection} {rest : List Frame}
    {vals : List Fe.Sonatina.H.Val} {hs' : Fe.Sonatina.H.State} {env' : HEnv}
    (hok : callOkBZ zeroRet B myBudget P fns b r a st [i] allowCap = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk st) (hsi : i.inst = .base (.call g ops)) (ha : ops.mapM (evalOp env) = some vs)
    (hc : CalleeRetQ (fun G' => zeroRet.contains g = true → G'.spent ≤ G.spent) B P
      (specHost regionLen creations) I fns g vs G s w vals hs' allowCap)
    (hb : bindVals S.module.structs env i.dsts vals = some env') :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 (.cont env' hs') := by
  obtain ⟨_, a1, h1, ha'⟩ := callOkBZ_spec hok hsi
  obtain ⟨G', s', w', fr', hG, hk, hst, hblk, hst', hinv', hrel', hQ⟩ :=
    call_soundQ (rest := rest) h1 hinv hat hsi ha hc hb
  rw [ha']
  by_cases hz : zeroRet.contains g = true
  · simp only [hz, ↓reduceIte]
    refine ⟨G', s', w', fr', hG, hk, hst, hblk, hst', ?_, hrel'⟩
    exact ⟨hinv'.work, hinv'.pending, hinv'.borrows, hinv'.sessions, hinv'.vals, hinv'.rho, hinv'.roots,
      hinv'.varsIn, hinv'.body, hinv'.flags, hinv'.envSize, hinv'.baseLe, hinv'.written,
      Nat.le_trans (hQ hz) hinv.spent, hinv'.extIn, hinv'.extSnaps, hinv'.tags⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨G', s', w', fr', hG, hk, hst, hblk, hst', hinv', hrel'⟩

theorem callHalt_soundBZ {zeroRet : List String} {B : Budgets} {myBudget : Nat} {allowCap : Bool} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {rest : List Frame} {o : Fe.Sonatina.H.Outcome}
    (hok : callOkBZ zeroRet B myBudget P fns b r a st [i] allowCap = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk st) (hsi : i.inst = .base (.call g ops)) (ha : ops.mapM (evalOp env) = some vs)
    (hc : CalleeHaltB P (specHost regionLen creations) I fns g vs G s w o allowCap) (hq : QuietB rest) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 (.halt o) := by
  obtain ⟨_, a1, h1, _⟩ := callOkBZ_spec hok hsi
  exact callHalt_soundB (a' := a1) h1 hinv hat hsi ha hc hq

end Sound

end Fe.Link2
