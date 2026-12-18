import Fe.Sonatina.CheckBody
import Ethereum.Theory.ProgressLemmas
import Ethereum.Theory.GasLemmas

/-!
# The section

`section_run`, the section theorem: from the start of any block of a checked section's
function (`AtBlock`), the bytes' iterator `X` agrees at profile `P1` (`XAgrees`) with the IR's
run of the function from that block, the prologue `pre` first for the entry block.  It is an
induction on `X`'s fuel and on `zeroRank`, each block by `block_step`, which joins the block
lemma `run_ends` and the IR's run of the statements `body_run` with the IR's `enter` and
terminator.  It also gives `XOk` of the iterator for every condition on calls: the steps of
a checked block go through calm states only (`Steps`).  `XstepN_X_error` and `XstepN_fuel`
take steps to `X` within its fuel;
`checkSection_ok` and `checkBlock_ok` take out of an accepted section what the checker
established.
-/

namespace Fe.Sonatina.Check

open Ethereum Ethereum.EVM Fe Fe.EVM

variable {K : Bool} {M : List Made}

/-- Steps that end in an error end the iterator with it. -/
theorem XstepN_X_error {D : Array UInt256} {s : State} {e : ExecutionException} {n : Nat}
    (h : XstepN D s (.error e) n) (f : Nat) : X (f + n) D s = .error e := by
  generalize hx : (Except.error e : Except ExecutionException _) = x at h
  induction h generalizing f with
  | step s x' hs =>
    subst hx
    exact Xstep_X_X_except f s D e hs
  | trans s s' x' n hs _ ih =>
    rw [show f + (n + 1) = (f + n) + 1 by omega]
    exact Xstep_X_X_continue (f + n) s s' D _ hs (ih f hx)

/-- Steps from a state cost at most its gas, but the last. -/
theorem XstepN_fuel {D : Array UInt256} {s : State} {x : Except ExecutionException
    (State × Option (HaltCause × ByteArray))} {n f : Nat} (h : XstepN D s x n)
    (hg : s.machineState.gasAvailable.toNat < f) : n ≤ f := by
  induction h generalizing f with
  | step => omega
  | trans s s' x' n hs _ ih =>
    have := Xstep_gas_decreases_of_continues hs
    have := ih (f := f - 1) (by omega)
    omega

/-- The entry block's events lead with the free pointer's store. -/
def prologue (low : Lowering) (isEntry : Bool) (events : List Event) : List Event :=
  match low.entryFreePtr, isEntry with
  | some ptr, true => { op := .MSTORE, args := [.const 0x40, .const ptr], result := none } :: events
  | _, _ => events

private theorem foldl_insert_isSome (l : List Nat) (m : Steps.NatMap Unit) (x : Nat) :
    ((l.foldl (fun m k => m.insert k ()) m).find? x).isSome = ((m.find? x).isSome || l.contains x) := by
  induction l generalizing m with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.contains_cons]
    rw [ih, Steps.NatMap.find?_insert]
    by_cases h : x = a
    · subst h; simp
    · have h1 : (x == a) = false := beq_false_of_ne h
      simp [h, h1]

private theorem foldl_dsts_isSome (ds : List (Nat × Ty)) (m : Steps.NatMap Unit) (x : Nat) :
    ((ds.foldl (fun m d => m.insert d.1 ()) m).find? x).isSome = ((m.find? x).isSome || (ds.map (·.1)).contains x) := by
  induction ds generalizing m with
  | nil => simp
  | cons d rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.contains_cons]
    rw [ih, Steps.NatMap.find?_insert]
    by_cases h : x = d.1
    · subst h; simp
    · have h1 : (x == d.1) = false := beq_false_of_ne h
      simp [h, h1]

private theorem readsM_eq {m : Steps.NatMap Unit} {D : List Nat}
    (h : ∀ x, (m.find? x).isSome = D.contains x) (ops : List Operand) :
    readsM m ops = reads D ops := by
  simp only [readsM, reads]
  congr 1; funext o; cases o <;> simp [Operand.var?, h]

private theorem definedAfterM_eq : ∀ (stmts : List Stmt) (m : Steps.NatMap Unit) (D : List Nat),
    (∀ x, (m.find? x).isSome = D.contains x) →
    match definedAfterM m stmts, definedAfter D stmts with
    | none, none => True
    | some m', some D' => ∀ x, (m'.find? x).isSome = D'.contains x
    | _, _ => False
  | [], m, D, h => h
  | s :: rest, m, D, h => by
    simp only [definedAfterM, definedAfter, readsM_eq h]
    have hnd : (s.dsts.all fun d => (m.find? d.1).isNone) = s.dsts.all (!D.contains ·.1) := by
      congr 1; funext d
      rw [← h d.1]
      cases m.find? d.1 <;> rfl
    rw [hnd]
    by_cases hc : (reads D s.inst.operands && s.dsts.all (!D.contains ·.1)) = true
    · simp only [hc, ↓reduceIte]
      exact definedAfterM_eq rest _ _ fun x => by
        rw [foldl_dsts_isSome, h x, List.contains_append]
    · simp only [hc, ↓reduceIte]
      trivial

theorem definedM_eq (f : Func) (hints : List BlockHint) (sp : FuncSpill) (b : Block) (entry : List Nat) :
    definedM f hints sp b entry = defined f hints sp b entry := by
  unfold definedM defined
  dsimp only
  have hinit : ∀ x, (((entry ++ b.phis.map (·.dst) ++ (sp.spillIn b.id).map (·.1)).foldl
      (fun (m : Steps.NatMap Unit) k => m.insert k ()) .empty).find? x).isSome =
      (entry ++ b.phis.map (·.dst) ++ (sp.spillIn b.id).map (·.1)).contains x := fun x => by
    rw [foldl_insert_isSome, Steps.NatMap.find?_empty]; rfl
  have h := definedAfterM_eq b.body _ _ hinit
  cases hm : definedAfterM _ b.body with
  | none =>
    cases hl : definedAfter _ b.body with
    | none => simp [hm, hl]
    | some _ => rw [hm, hl] at h; cases h
  | some defs =>
    cases hl : definedAfter _ b.body with
    | none => rw [hm, hl] at h; cases h
    | some D =>
      rw [hm, hl] at h
      simp only [readsM_eq h]
      congr 1; congr 1; funext succ
      cases f.block? succ with
      | none => rfl
      | some sb =>
        dsimp only
        have h3 : (fun va : Nat × Nat => sb.phis.any (·.dst == va.1) || (defs.find? va.1).isSome) =
            (fun va : Nat × Nat => sb.phis.any (·.dst == va.1) || D.contains va.1) := by
          funext va; simp [h]
        rw [h3]
        congr 2; congr 1; funext hb; congr 1; funext s
        cases s <;> simp [slotDefined, h]

private theorem filterMap_lookup_place (bs : List BlockHint) (g : Nat → Option Nat) (b : Nat) :
    (bs.filterMap fun hb => (g hb.block).map (hb.block, ·)).lookup b =
      if bs.any (·.block == b) then g b else none := by
  induction bs with
  | nil => rfl
  | cons hb rest ih =>
    simp only [List.filterMap_cons, List.any_cons]
    by_cases h : hb.block = b
    · subst h
      cases hg : g hb.block with
      | none => simp [hg, ih]
      | some pc => simp [hg]
    · have h1 : (b == hb.block) = false := beq_false_of_ne (Ne.symm h)
      have h2 : (hb.block == b) = false := beq_false_of_ne h
      cases hg : g hb.block with
      | none => simp [h2, ih]
      | some pc => simp [List.lookup, h1, h2, ih]

theorem placeMapOf_eq (low : Lowering) (func : String) :
    (fun b => (placeMapOf low func).find? b) = placeIn low func := by
  funext b
  unfold placeMapOf
  cases hf : low.funcs.find? (nameEq ·.name func) with
  | none =>
    rw [Steps.NatMap.find?_empty, placeIn, Hints.place]
    simp [hf]
  | some fh =>
    rw [Steps.NatMap.find?_ofList, filterMap_lookup_place]
    by_cases ha : fh.blocks.any (·.block == b) = true
    · simp [ha]
    · have ha' : fh.blocks.any (·.block == b) = false := Bool.eq_false_iff.mpr ha
      have hfn : fh.blocks.find? (·.block == b) = none := by
        cases h : fh.blocks.find? (·.block == b) with
        | none => rfl
        | some x =>
          have hxm := List.mem_of_find?_eq_some h
          have hxb := List.find?_some h
          have : fh.blocks.any (·.block == b) = true := List.any_eq_true.mpr ⟨x, hxm, hxb⟩
          rw [this] at ha'; cases ha'
      simp only [ha', Bool.false_eq_true, ↓reduceIte]
      rw [placeIn, Hints.place]
      simp [hf, hfn]

theorem calleesWith_eq (low : Lowering) (entry : String) :
    calleesWith (retTable low) low entry = callees low entry := by
  funext g
  unfold calleesWith callees
  by_cases hge : (g == entry) = true
  · simp [hge]
  · simp only [hge, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]
    cases low.funcs.find? (nameEq ·.name g) with
    | none => rfl
    | some _ =>
      dsimp only
      cases hf : low.machine.funcN g with
      | none => rfl
      | some f =>
        dsimp only
        have hfind : (retTable low).find? (fun p => nameEq p.1 g) = some (f.name, returns f) := by
          unfold retTable
          rw [Module.funcN] at hf
          generalize low.machine.funcs = fs at hf ⊢
          induction fs with
          | nil => cases hf
          | cons f0 rest ih =>
            simp only [List.map_cons, List.find?_cons] at hf ⊢
            by_cases hn : nameEq f0.name g = true
            · simp only [hn] at hf ⊢
              cases hf; rfl
            · have hnf : nameEq f0.name g = false := Bool.eq_false_iff.mpr hn
              simp only [hnf] at hf ⊢
              exact ih hf
        simp [hfind]

/-- What a block the checker accepts is. -/
theorem checkBlock_ok {code : CodeSection} {low : Lowering} {hint : FuncHint} {f : Func}
    {fr : Frame} {sp : FuncSpill} {isRoot : Bool} {entryBlock : Block} {place : Nat → Option Nat}
    {rank : Nat → Nat} {b : Block}
    (h : checkBlock code (codeTree code.bytecode) low hint f fr sp isRoot entryBlock place rank b = .ok ()) :
    ∃ hb pc stack events calls exit,
      hint.blocks.find? (·.block == b.id) = some hb ∧ place b.id = some pc ∧
      (Ctx.ofBlock f b code.symbols fr sp).entryStack hb = some stack ∧
      (Ctx.ofBlock f b code.symbols fr sp).segments (sp.guard b.id) 0 b.body = some (events, calls) ∧
      (Ctx.ofBlock f b code.symbols fr sp).exitOf b.term = some exit ∧
      ((isRoot && b.id == entryBlock.id) = true → stack = []) ∧
      defined f hint.blocks sp b
        (hb.entryStack.filterMap fun | .value id => some id | _ => none) = true ∧
      (b.term.only.all fun s => place s != some pc || rank s < rank b.id) = true ∧
      run code.bytecode (codeTree code.bytecode)
        (Ctx.ofBlock f b code.symbols fr sp) hint.blocks place b.id
        (2 * low.codeSize + 2)
        ⟨pc, stack, prologue low (isRoot && b.id == entryBlock.id) events, exit, calls,
          (sp.spillIn b.id).map fun (v, a) => ⟨a, .atom v, some v⟩⟩ = true := by
  unfold checkBlock at h
  simp only [definedM_eq] at h
  cases hhb : hint.blocks.find? (·.block == b.id) with
  | none => simp [hhb] at h
  | some hb =>
  simp only [hhb] at h
  cases hpc : place b.id with
  | none => simp [hpc] at h
  | some pc =>
  simp only [hpc] at h
  cases hst : (Ctx.ofBlock f b code.symbols fr sp).entryStack hb with
  | none => simp [hst] at h
  | some stack =>
  simp only [hst] at h
  cases hev : (Ctx.ofBlock f b code.symbols fr sp).segments (sp.guard b.id) 0 b.body with
  | none => simp [hev] at h
  | some ec =>
  obtain ⟨events, calls⟩ := ec
  simp only [hev] at h
  cases hex : (Ctx.ofBlock f b code.symbols fr sp).exitOf b.term with
  | none => simp [hex] at h
  | some exit =>
  simp only [hex] at h
  have hthrow : ∀ {m : String} {k : PUnit → Except String Unit},
      ((throw m : Except String PUnit) >>= k) ≠ .ok () := fun h => nomatch h
  refine ⟨hb, pc, stack, events, calls, exit, rfl, rfl, hst, rfl, rfl, ?_⟩
  by_cases h1 : (isRoot && b.id == entryBlock.id) = true
  · by_cases h2 : stack.isEmpty = true
    · simp only [h1, h2, ite_true, pure_bind] at h
      refine ⟨fun _ => List.isEmpty_iff.mp h2, ?_⟩
      split_ifs at h with h3 h4 h5
      · exact ⟨h3, h4, by simpa [prologue, h1] using! h5⟩
      all_goals cases h
    · simp only [h1, h2, ite_true] at h
      exact absurd h hthrow
  · simp only [h1, Bool.false_eq_true, ite_false, pure_bind] at h
    refine ⟨fun h' => absurd h' h1, ?_⟩
    split_ifs at h with h3 h4 h5
    · exact ⟨h3, h4, by simpa [prologue, h1] using h5⟩
    all_goals cases h

theorem forM_ok {α ε : Type} {g : α → Except ε Unit} :
    ∀ {l : List α}, l.forM g = .ok () → ∀ a ∈ l, g a = .ok ()
  | [], _, a, ha => by cases ha
  | x :: l, h, a, ha => by
    simp only [List.forM] at h
    cases hx : g x with
    | error e => rw [hx] at h; cases h
    | ok u =>
      rw [hx] at h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hx
      · exact forM_ok h a ha

theorem forM_bind_ok {α ε : Type} {g : α → Except ε Unit} {l : List α} {k : Except ε Unit}
    (h : (l.forM g >>= fun _ => k) = .ok ()) : l.forM g = .ok () ∧ k = .ok () := by
  cases hl : l.forM g with
  | error e => rw [hl] at h; cases h
  | ok u => rw [hl] at h; exact ⟨rfl, h⟩

/-- What a function the checker accepts is. -/
theorem checkFunc_ok {code : CodeSection} {low : Lowering} {plan : SpillPlan} {G : Guard}
    {entry : String} {hint : FuncHint} (h : checkFunc code (codeTree code.bytecode) low plan G entry hint = .ok ()) :
    ∃ f entryBlock, low.machine.func? hint.name = some f ∧ f.blocks.head? = some entryBlock ∧
      (∀ x ∈ funcChecks low entry hint f entryBlock ((plan.lookup hint.name).getD [])
        (funcSpill plan G hint.name f entryBlock).live, x.1 = true) ∧
      ∀ b ∈ f.blocks, checkBlock code (codeTree code.bytecode) low hint f (frameOf low entry f)
        (funcSpill plan G hint.name f entryBlock) (hint.name == entry)
        entryBlock (placeIn low hint.name) (zeroRank f (placeIn low hint.name) f.blocks.length)
          b = .ok () := by
  unfold checkFunc at h
  simp only [Module.funcN_eq, placeMapOf_eq, calleesWith_eq] at h
  cases hf : low.machine.func? hint.name with
  | none => simp [hf] at h
  | some f =>
  simp only [hf] at h
  cases he : f.blocks.head? with
  | none => simp [he] at h
  | some eb =>
  simp only [he] at h
  have hfr : frameOfWith (callees low entry) f = frameOf low entry f := rfl
  simp only [hfr] at h
  obtain ⟨h1, h2⟩ := forM_bind_ok h
  refine ⟨f, eb, rfl, he, fun x hx => ?_, forM_ok h2⟩
  have := forM_ok h1 x hx
  obtain ⟨ok, msg⟩ := x
  cases ok
  · cases this
  · rfl

/-- What a section the checker accepts is. -/
theorem checkSection_ok {code : CodeSection} {entry : String} {plan : SpillPlan}
    (h : checkSection code entry plan = .ok ()) :
    ∃ low, code.lowering = some low ∧ code.bytecode.size < UInt256.size ∧
      low.funcs.any (·.name == entry) = true ∧
      ∀ hint ∈ low.funcs, checkFunc code (codeTree code.bytecode) { low with machine := low.machine.instrument plan } plan
        (plan.guard (low.machine.instrument plan)) entry hint = .ok () := by
  unfold checkSection at h
  cases hlow : code.lowering with
  | none => simp [hlow] at h
  | some low =>
  simp only [hlow] at h
  by_cases h1 : code.bytecode.size < UInt256.size
  swap
  · simp [h1] at h; cases h
  simp only [h1, ite_true, pure_bind] at h
  by_cases h2 : low.funcs.any (·.name == entry) = true
  swap
  · simp [h2] at h; cases h
  simp only [h2] at h
  exact ⟨low, rfl, h1, h2, forM_ok h⟩

theorem insert_get {env : Env} {k id : Nat} {v : Val} :
    (env.insert k v)[id]? = if k = id then some v else env[id]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : k = id
  · subst h; simp
  · have : ¬compare k id = .eq := by rw [compare_eq_iff_eq]; exact h
    simp [this, h]

/-- A fold of inserts at distinct keys finds each key's last value, others as they were. -/
theorem foldl_insert_get :
    ∀ (l : List ((Nat × Ty) × Val)) (env : Env), (l.map (·.1.1)).Nodup → ∀ id,
      (l.foldl (fun env ((id, ty), v) => env.insert id (v.as ty)) env)[id]? =
        match l.find? (·.1.1 == id) with
        | some ((_, ty), v) => some (v.as ty)
        | none => env[id]?
  | [], env, _, id => by simp
  | ((k, ty), v) :: l, env, hnd, id => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [List.foldl_cons, foldl_insert_get l _ hnd.2 id]
    by_cases h : k = id
    · subst h
      have : l.find? (·.1.1 == k) = none := by
        rw [List.find?_eq_none]; intro x hx hk
        exact hnd.1 (by simp only [beq_iff_eq] at hk; exact hk ▸ List.mem_map_of_mem hx)
      simp [this]
    · simp [insert_get, h]

theorem mapM_pure {α β : Type} {F : α → FeM β} {g : α → β} :
    ∀ {l : List α}, (∀ a ∈ l, F a = pure (g a)) → l.mapM F = pure (l.map g)
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, h a (by simp), mapM_pure fun x hx => h x (List.mem_cons_of_mem _ hx)]
    simp

theorem evalOperand_some {env : Env} {ρ : Nat → UInt256} {D : List Nat} {o : Operand}
    (hw : WordsOf env ρ D) (hr : reads D [o] = true) : ∃ val, evalOperand env o = pure val := by
  cases o with
  | var id =>
    have hid : id ∈ D := by simpa [reads, Operand.var?] using hr
    exact ⟨_, by simp [evalOperand, hw id hid]; rfl⟩
  | imm bits x => exact ⟨_, rfl⟩

/-- Entering a block from `p`, each phi of which has a defined operand from `p`: each phi takes
    its operand's value, other values stay. -/
theorem enter_run {env : Env} {ρ : Nat → UInt256} {D : List Nat} {p : Nat} {S : Block}
    (hS : ∀ phi ∈ S.phis, ∃ o d, phi.incoming.find? (·.2 == p) = some (o, d) ∧
      reads D [o] = true)
    (hw : WordsOf env ρ D) (hnd : (S.phis.map (·.dst)).Nodup) :
    ∃ envS, enter env (some p) S = pure envS ∧
      (∀ phi ∈ S.phis, ∃ o d val, phi.incoming.find? (·.2 == p) = some (o, d) ∧
        evalOperand env o = pure val ∧ envS[phi.dst]? = some (val.as phi.ty)) ∧
      ∀ id, id ∉ S.phis.map (·.dst) → envS[id]? = env[id]? := by
  choose o d hf hr using hS
  choose val hval using fun phi hp => evalOperand_some hw (hr phi hp)
  classical
  let g : Phi → Val := fun phi => if hp : phi ∈ S.phis then val phi hp else default
  have hzip : ∀ l : List Phi, (l.map fun phi => (phi.dst, phi.ty)).zip (l.map g) =
      l.map fun phi => ((phi.dst, phi.ty), g phi) := fun l => by
    induction l <;> simp_all
  refine ⟨(S.phis.map fun phi => ((phi.dst, phi.ty), g phi)).foldl
    (fun env ((id, ty), v) => env.insert id (v.as ty)) env, ?_, ?_, ?_⟩
  · unfold enter
    rw [mapM_pure (g := g) fun phi hp => by simp only [hf phi hp, g, dite_eq_left hp, hval phi hp]]
    simp only [pure_bind, Fe.Sonatina.bind, List.length_map, beq_self_eq_true, ite_true, hzip]
  · intro phi hp
    refine ⟨o phi hp, d phi hp, val phi hp, hf phi hp, hval phi hp, ?_⟩
    rw [foldl_insert_get _ _ (by simpa [Function.comp_def] using hnd)]
    have : (S.phis.map fun phi => ((phi.dst, phi.ty), g phi)).find? (·.1.1 == phi.dst) =
        some ((phi.dst, phi.ty), g phi) := by
      rw [List.find?_map]
      have hfind : S.phis.find? (fun q => q.dst == phi.dst) = some phi := by
        rw [List.find?_eq_some_iff_getElem]
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        refine ⟨by simp, i, hi, rfl, fun j hj => ?_⟩
        have := (List.nodup_iff_injective_get.mp hnd)
        rw [Bool.not_eq_true', beq_eq_false_iff_ne]
        intro hjq
        have := @this ⟨j, by simpa using (by omega : j < S.phis.length)⟩ ⟨i, by simpa using hi⟩
          (by simpa using hjq)
        simp at this; omega
      simp [hfind, Function.comp_def]
    simp [this, g, dite_eq_left hp]
  · intro id hid
    rw [foldl_insert_get _ _ (by simpa [Function.comp_def] using hnd)]
    have : (S.phis.map fun phi => ((phi.dst, phi.ty), g phi)).find? (·.1.1 == id) = none := by
      rw [List.find?_eq_none]
      intro x hx hxe
      simp only [List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      simp only [beq_iff_eq] at hxe
      exact hid (hxe ▸ List.mem_map_of_mem hq)
    simp [this]

/-- A block's statements define nothing defined before them. -/
theorem definedAfter_fresh : ∀ {stmts : List Stmt} {D D' : List Nat},
    definedAfter D stmts = some D' → ∀ s ∈ stmts, ∀ d ∈ s.dsts, d.1 ∉ D
  | [], _, _, _, s, hs, _, _ => by cases hs
  | t :: rest, D, D', h, s, hs, d, hd => by
    simp only [definedAfter] at h
    split_ifs at h with hok
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at hok
    rcases List.mem_cons.mp hs with rfl | hs
    · intro hm; simpa [List.contains_iff_mem, hm] using hok.2 d hd
    · exact fun hm => definedAfter_fresh h s hs d hd (List.mem_append_left _ hm)

theorem mapM_forall {α β : Type} {f : α → Option β} {P : β → Prop} {l : List α} {l' : List β}
    (h : l.mapM f = some l') (hf : ∀ x y, f x = some y → P y) : ∀ y ∈ l', P y := by
  have h2 := mapM_some_iff.mp h
  clear h
  intro y hy
  induction h2 with
  | nil => cases hy
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hf _ _ hxy
    · exact ih hy

/-- An exit the checker reads of a terminator is valid from the start. -/
theorem exitOf_valid {c : Ctx} {t : Term} {e : Exit} (h : c.exitOf t = some e)
    (ee : ExecutionEnv) (ρ : Nat → UInt256) : e.Valid ee ρ := by
  cases e with
  | table sc d cs ruled bound =>
    cases t with
    | brTable s' def? cases =>
      cases def? with
      | none => simp [Ctx.exitOf] at h
      | some d' =>
      simp only [Ctx.exitOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨cs', hcs, ex, -, h⟩ := h
      cases h
      refine ⟨mapM_forall hcs fun x y hxy => ?_, fun _ _ => ⟨(fun _ hk => by cases hk), (fun _ hb => by cases hb)⟩⟩
      obtain ⟨o, dest⟩ := x
      simp only at hxy
      split at hxy
      · split_ifs at hxy with hv; cases hxy; exact hv
      · cases hxy
    | _ => simp [Ctx.exitOf, Option.bind_eq_some_iff] at h
  | _ => trivial

/-- The EVM result agrees, at profile `P1`, with how the IR's run ends: out of gas or stack, or
    the same exit, the logs and the revert data compared. -/
def XAgrees (x : Except ExecutionException (ExecutionResult State))
    (r : Option (Except (Fe.Exit World) (List Val × World))) : Prop :=
  x = .error .OutOfGass ∨ x = .error .StackOverflow ∨
  match r with
  | some (.error (.stop out w)) => ∃ s', x = .ok (.success s' out) ∧
      s'.accountMap = w.accounts ∧ s'.substate.logSeries = w.logs
  | some (.error (.revert data)) => ∃ g, x = .ok (.revert g data)
  | some (.error .static) => x = .error .StaticModeViolation
  | some (.error .trap) => x = .error .InvalidInstruction
  | some (.error .oob) => x = .error .InvalidMemoryAccess
  | _ => False

/-- The bytes end from `st` as the IR's run `r` ends, in steps. -/
def Final (K : Bool) (M : List Made) (D : Array UInt256) (st : State)
    (r : Option (Except (Fe.Exit World) (List Val × World))) : Prop :=
  (∃ n e, Steps K D st (.error e) n ∧ (e = .OutOfGass ∨ e = .StackOverflow ∨
    (e = .StaticModeViolation ∧ r = some (.error .static)) ∨
    (e = .InvalidInstruction ∧ r = some (.error .trap)) ∨
    (e = .InvalidMemoryAccess ∧ r = some (.error .oob)))) ∨
  (∃ n s' out w', Steps K D st (.ok (s', some (.success, out))) n ∧
    r = some (.error (.stop out w')) ∧ s'.accountMap = w'.accounts ∧
    s'.substate.logSeries = w'.logs ∧ w'.calls = M) ∨
  (∃ n s' data, Steps K D st (.ok (s', some (.revert, data))) n ∧
    r = some (.error (.revert data)))

theorem Final.agrees {D : Array UInt256} {st : State}
    {r : Option (Except (Fe.Exit World) (List Val × World))} (h : Final K M D st r) {fuel : Nat}
    (hg : st.machineState.gasAvailable.toNat < fuel) : XAgrees (X fuel D st) r := by
  rcases h with ⟨n, e, hx, he⟩ | ⟨n, s', out, w', hx, hr, ha, hl, -⟩ | ⟨n, s', data, hx, hr⟩ <;>
    replace hx := hx.xstepN
  · have hn := XstepN_fuel hx hg
    have hX := XstepN_X_error hx (fuel - n)
    rw [Nat.sub_add_cancel hn] at hX
    rw [hX]
    rcases he with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inr (.inr rfl)
    · exact .inr (.inr rfl)
  · have hn := XstepN_fuel hx hg
    have hX := XstepN_X_halt_success (f := fuel - n) D hx
    rw [Nat.sub_add_cancel hn] at hX
    subst hr
    exact .inr (.inr ⟨s', hX, ha, hl⟩)
  · have hn := XstepN_fuel hx hg
    have hX := XstepN_X_halt_revert (f := fuel - n) D hx
    rw [Nat.sub_add_cancel hn] at hX
    subst hr
    exact .inr (.inr ⟨_, hX⟩)

/-- Where the bytes' iterator succeeds, the IR's run stops, having made the calls `M`. -/
theorem Final.success {D : Array UInt256} {st : State}
    {r : Option (Except (Fe.Exit World) (List Val × World))} (h : Final K M D st r) {fuel : Nat}
    (hg : st.machineState.gasAvailable.toNat < fuel) {s' : State} {o : ByteArray}
    (hX : X fuel D st = .ok (.success s' o)) :
    ∃ out w', r = some (.error (.stop out w')) ∧ w'.calls = M := by
  rcases h with ⟨n, e, hx, -⟩ | ⟨n, s₁, out, w', hx, hr, -, -, hc⟩ | ⟨n, s₁, data, hx, -⟩ <;>
    replace hx := hx.xstepN
  · have hX' := XstepN_X_error hx (fuel - n)
    rw [Nat.sub_add_cancel (XstepN_fuel hx hg), hX] at hX'
    cases hX'
  · exact ⟨out, w', hr, hc⟩
  · have hX' := XstepN_X_halt_revert (f := fuel - n) D hx
    rw [Nat.sub_add_cancel (XstepN_fuel hx hg), hX] at hX'
    cases hX'

/-- A calm state's step makes no call nor creation, so any condition on them holds of it. -/
theorem Calm.xstepOk {Q : Invariant.CallPreds} {D : Array UInt256} {s : State} (h : Calm s) :
    Invariant.XstepOk Q D s := by
  intro _ _ _
  unfold Calm at h
  unfold Invariant.stepOk
  generalize (decode s.executionEnv.code s.machineState.pc).getD (.STOP, .none) = instr at h ⊢
  split <;> simp_all [callOps]

/-- A step that keeps the environment ends in the state `XOk` goes on from. -/
theorem keep_depth {s s' : State} (h : s'.executionEnv = s.executionEnv) :
    { s' with executionEnv.depth := s.executionEnv.depth } = s' := by
  rw [← h]

/-- Calm steps that stop the iterator make no call nor creation. -/
theorem Steps.xOk_stop {Q : Invariant.CallPreds} {D : Array UInt256} {s : State}
    {r : Except ExecutionException (State × Option (HaltCause × ByteArray))} {n : Nat}
    (h : Steps false D s r n) (hr : ∀ t, r ≠ .ok (t, none)) : ∀ f, Invariant.XOk Q f D s := by
  induction h with
  | step hc hx _ =>
    intro f
    cases f with
    | zero => trivial
    | succ f => exact ⟨(hc.resolve_right Bool.false_ne_true).xstepOk, fun t ht => absurd (hx ▸ ht) (hr t)⟩
  | trans hc hx henv _ ih =>
    intro f
    cases f with
    | zero => trivial
    | succ f =>
      refine ⟨(hc.resolve_right Bool.false_ne_true).xstepOk, fun t ht => ?_⟩
      rw [hx] at ht
      cases ht
      rw [keep_depth henv]
      exact ih hr f

/-- Calm steps to a state the iterator goes on from add to its `XOk`. -/
theorem Steps.xOk_cont {Q : Invariant.CallPreds} {D : Array UInt256} {s t : State} {n f : Nat}
    (h : Steps false D s (.ok (t, none)) n) (ht : Invariant.XOk Q f D t) :
    Invariant.XOk Q (f + n) D s := by
  generalize hr : (Except.ok (t, none) : Except ExecutionException _) = r at h
  induction h generalizing f with
  | step hc hx henv =>
    refine ⟨(hc.resolve_right Bool.false_ne_true).xstepOk, fun t' ht' => ?_⟩
    subst hr
    rw [hx] at ht'
    cases ht'
    rw [keep_depth (henv _ rfl)]
    exact ht
  | trans hc hx henv _ ih =>
    refine ⟨(hc.resolve_right Bool.false_ne_true).xstepOk, fun t' ht' => ?_⟩
    rw [hx] at ht'
    cases ht'
    rw [keep_depth henv]
    exact ih ht hr

theorem Final.xOk {Q : Invariant.CallPreds} {D : Array UInt256} {st : State}
    {r : Option (Except (Fe.Exit World) (List Val × World))} (h : Final false M D st r) (f : Nat) :
    Invariant.XOk Q f D st := by
  rcases h with ⟨n, e, hx, -⟩ | ⟨n, s', out, w', hx, -⟩ | ⟨n, s', data, hx, -⟩ <;>
    exact hx.xOk_stop (by simp) f

/-- The word of an entry slot in an environment, the function's return address `ret`. -/
def SlotWord (env : Env) (ret : Option UInt256) : Slot → UInt256 → Prop
  | .value id, v => env[id]? = some (.int 256 v.toNat)
  | .imm k, v => v = .ofNat k
  | .funcReturn, v => ret = some v
  | .callReturn, _ => False

/-- The values of an entry stack. -/
def slotValues (slots : List Slot) : List Nat :=
  slots.filterMap fun | .value id => some id | _ => none

theorem slots_sub {fr : Frame} {h : BlockHint} {x : Slot} (hx : x ∈ fr.slots h) :
    x ∈ h.entryStack := by
  unfold Frame.slots at hx
  split at hx
  · exact hx
  · exact (List.mem_filter.mp hx).1

/-- Only a function that returns has a block that returns. -/
theorem exitOf_ret {c : Ctx} {t : Term} {vals : List Expr} (h : c.exitOf t = some (.ret vals)) :
    c.frame.returns = true := by
  cases t with
  | ret vs =>
    unfold Ctx.exitOf at h
    split_ifs at h with hr
    exact hr
  | brTable sc d cases =>
    cases d with
    | none => simp [Ctx.exitOf] at h
    | some d =>
      simp only [Ctx.exitOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨_, _, _, _, h⟩ := h
      cases h
  | _ => simp [Ctx.exitOf, Option.bind_eq_some_iff] at h

theorem slotValues_filter : ∀ l : List Slot,
    slotValues (l.filter (· != .funcReturn)) = slotValues l
  | [] => rfl
  | sl :: rest => by
    have ih := slotValues_filter rest
    cases sl with
    | value id =>
      rw [List.filter_cons_of_pos (by rfl)]
      simp only [slotValues, List.filterMap_cons] at ih ⊢
      rw [ih]
    | imm v =>
      rw [List.filter_cons_of_pos (by rfl)]
      simp only [slotValues, List.filterMap_cons] at ih ⊢
      rw [ih]
    | funcReturn =>
      rw [List.filter_cons_of_neg (by decide)]
      simp only [slotValues, List.filterMap_cons] at ih ⊢
      exact ih
    | callReturn =>
      rw [List.filter_cons_of_pos (by rfl)]
      simp only [slotValues, List.filterMap_cons] at ih ⊢
      exact ih

/-- The planned entry stack has the values the lowering record's does. -/
theorem slotValues_slots (fr : Frame) (h : BlockHint) :
    slotValues (fr.slots h) = slotValues h.entryStack := by
  unfold Frame.slots
  split
  · rfl
  · exact slotValues_filter _

/-- The planned entry stack's expressions have the EVM stack's words, its values not the
    block's own. -/
theorem entryStack_rel {ee : ExecutionEnv} {ρ : Nat → UInt256} {c : Ctx} {envB : Env}
    {ret : Option UInt256} (hR : ∀ v, ret = some v → ρ c.frame.retId = v)
    (hk : c.canon = Canon.ofDefs c.symbols c.defs) :
    ∀ {slots : List Slot} {ws : List UInt256} {es : List Expr},
      (∀ id ∈ slotValues slots, c.defs.lookup id = none) →
      (∀ id ∈ slotValues slots, envB[id]? = some (.int 256 (ρ id).toNat)) →
      List.Forall₂ (SlotWord envB ret) slots ws →
      slots.mapM c.slotExpr = some es →
      es.mapM (·.eval ee ρ) = some ws
  | [], [], es, _, _, .nil, h => by simp at h; subst h; rfl
  | sl :: slots, w :: ws, es, hl, hρ, .cons hw hrest, h => by
    have hl' : ∀ id ∈ slotValues slots, c.defs.lookup id = none := fun id hid =>
      hl id (by cases sl <;> simp_all [slotValues])
    have hρ' : ∀ id ∈ slotValues slots, envB[id]? = some (.int 256 (ρ id).toNat) := fun id hid =>
      hρ id (by cases sl <;> simp_all [slotValues])
    rw [List.mapM_cons] at h
    cases sl with
    | value id =>
      have hid : id ∈ slotValues (.value id :: slots) := by simp [slotValues]
      have he := expand_atom hk (hl id hid)
      simp only [Ctx.slotExpr, he, Option.bind_eq_bind,
        Option.bind_some] at h
      cases hs : slots.mapM c.slotExpr with
      | none => simp [hs] at h
      | some es' =>
        simp only [hs, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        have hw' : w = ρ id := word_inj (Option.some.inj (hw.symm.trans (hρ id hid)))
        simp [List.mapM_cons, Expr.eval, entryStack_rel hR hk hl' hρ' hrest hs, hw']
    | imm k =>
      simp only [Ctx.slotExpr, Option.bind_eq_bind, Option.bind_some] at h
      cases hs : slots.mapM c.slotExpr with
      | none => simp [hs] at h
      | some es' =>
        simp only [hs, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        have hw' : w = .ofNat k := hw
        simp [List.mapM_cons, Expr.eval, entryStack_rel hR hk hl' hρ' hrest hs, hw']
    | funcReturn =>
      by_cases hr : c.frame.returns = true
      swap
      · simp [Ctx.slotExpr, hr] at h
      simp only [Ctx.slotExpr, hr, ite_true, Option.bind_eq_bind, Option.bind_some] at h
      cases hs : slots.mapM c.slotExpr with
      | none => simp [hs] at h
      | some es' =>
        simp only [hs, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [List.mapM_cons, Expr.eval, entryStack_rel hR hk hl' hρ' hrest hs, hR w hw]
    | callReturn => cases hw

/-- The bytes are at the start of block `b`, entered from `prev` with the run's values `env`:
    the code, the pc at `b`'s offset, the world agreeing, and the planned entry stack's words on
    top of the EVM stack, as the values are once `b` is entered. -/
def AtBlock (M : List Made) (low : Lowering) (hint : FuncHint) (f : Func) (fr : Frame)
    (sp : FuncSpill) (I : ExecutionEnv) (b : Block) (prev : Option Nat) (env : Env) (w : World)
    (st : State) (ret : Option UInt256) (B : List UInt256) : Prop :=
  b ∈ f.blocks ∧ f.block? b.id = some b ∧ st.executionEnv = I ∧ Agree M st w ∧
  ∃ hb pc envB ws, hint.blocks.find? (·.block == b.id) = some hb ∧
    placeIn low hint.name b.id = some pc ∧ st.machineState.pc.toNat = pc ∧
    enter env prev b = pure envB ∧ st.machineState.stack = ws ++ B ∧
    List.Forall₂ (SlotWord envB ret) (fr.slots hb) ws ∧
    (∀ phi ∈ b.phis, ∃ n, envB[phi.dst]? = some (.int 256 n) ∧ n < UInt256.size) ∧
    ∀ va ∈ sp.spillIn b.id, ∃ v : UInt256, envB[va.1]? = some (.int 256 v.toNat) ∧
      w.memory.readWithPadding va.2 32 = v.toByteArray

/-- What the section entry's code does before the entry block: it stores the initial free
    pointer. -/
def pre (low : Lowering) (eb b : Block) : FeM Unit :=
  if b.id = eb.id then
    match low.entryFreePtr with
    | some ptr => mstore (.ofNat 0x40) (.ofNat ptr)
    | none => pure ()
  else pure ()

/-- The prologue runs to a world the prologue event traces to. -/
theorem pre_trace (low : Lowering) (eb b : Block) (I : ExecutionEnv) (w : World) :
    ∃ w₀, (pre low eb b).exec I w = some (.ok ((), w₀)) ∧
      ∀ ρ evs r, Trace I ρ evs w₀ r → Trace I ρ (prologue low (b.id == eb.id) evs) w r := by
  unfold pre prologue
  by_cases he : b.id = eb.id
  · cases hp : low.entryFreePtr with
    | none => exact ⟨w, by simp [he], fun ρ evs r h => by simpa using h⟩
    | some ptr =>
      refine ⟨_, by simp [he]; rfl, fun ρ evs r h => ?_⟩
      simp only [he, beq_self_eq_true]
      exact .ok (args := [.ofNat 0x40, .ofNat ptr]) rfl rfl (fun _ h => nomatch h) h
  · refine ⟨w, by simp [he], fun ρ evs r h => ?_⟩
    have : (b.id == eb.id) = false := by simpa using he
    cases low.entryFreePtr <;> simpa [this] using h

theorem slot_word {envB : Env} {ret : Option UInt256} :
    ∀ {slots : List Slot} {ws : List UInt256} {id : Nat},
    List.Forall₂ (SlotWord envB ret) slots ws → id ∈ slotValues slots →
      ∃ v : UInt256, envB[id]? = some (.int 256 v.toNat)
  | [], [], _, .nil, h => by simp [slotValues] at h
  | sl :: slots, w :: ws, id, .cons hw hrest, h => by
    cases sl with
    | value id' =>
      by_cases he : id = id'
      · subst he; exact ⟨w, hw⟩
      · exact slot_word hrest (by simpa [slotValues, he] using h)
    | _ => exact slot_word hrest (by simpa [slotValues] using h)

/-- The words of a run's values. -/
def wordsOf (env : Env) (id : Nat) : UInt256 :=
  match env[id]? with
  | some (.int _ n) => .ofNat n
  | _ => ⟨0⟩

theorem wordsOf_words {env : Env} {D : List Nat}
    (h : ∀ id ∈ D, ∃ n, env[id]? = some (.int 256 n) ∧ n < UInt256.size) :
    WordsOf env (wordsOf env) D := fun id hid => by
  obtain ⟨n, hn, hlt⟩ := h id hid
  simp [wordsOf, hn, toNat_ofNat_lt hlt]

theorem operand_words {ee : ExecutionEnv} {ρ : Nat → UInt256} {c : Ctx} {D : List Nat}
    {env : Env} {o : Operand} {e : Expr} (hc : Cons ee ρ c D) (hw : WordsOf env ρ D)
    (hr : reads D [o] = true) (h : c.operand o = some e) :
    ∃ v, e.eval ee ρ = some v ∧ opWord ρ o = some v ∧
      evalOperand env o = pure (.int 256 v.toNat) := by
  have he := operand_eval (ee := ee) (ρ := ρ) (fun id e' ho he' => expand_eval hc id e'
    (by subst ho; simpa [reads, Operand.var?] using hr) he') h
  obtain ⟨v, hv⟩ := opWord_some (ρ := ρ) h
  exact ⟨v, he.trans hv, hv, evalOperand_word hw hr hv⟩

theorem exitOf_succ {c : Ctx} {t : Term} {e : Exit} {ee : ExecutionEnv} {ρ : Nat → UInt256}
    {d : Nat} (h : c.exitOf t = some e) (hn : e.next ee ρ = some d) : d ∈ t.succs := by
  cases t with
  | jump d' =>
    simp only [Ctx.exitOf, Option.some.injEq] at h; subst h
    simp only [Exit.next, Option.some.injEq] at hn; subst hn
    simp [Term.succs]
  | br cond nz z =>
    simp only [Ctx.exitOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ce, -, rfl⟩ := h
    simp only [Exit.next, Option.map_eq_some_iff] at hn
    obtain ⟨v, -, rfl⟩ := hn
    split <;> simp [Term.succs]
  | brTable sc def? cases =>
    cases def? with
    | none => simp [Ctx.exitOf] at h
    | some d' =>
    simp only [Ctx.exitOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cs, hcs, ce, -, rfl⟩ := h
    simp only [Exit.next, Option.map_eq_some_iff] at hn
    obtain ⟨v, -, hd⟩ := hn
    simp only [Term.succs, Option.toList_some, List.cons_append, List.mem_cons, List.nil_append,
      List.mem_map]
    cases hf : cs.find? (UInt256.ofNat ·.1 == v) with
    | none => rw [hf] at hd; simp at hd; exact .inl hd.symm
    | some kd =>
      rw [hf] at hd
      simp only [Option.map_some, Option.getD_some] at hd
      subst hd
      have hm := List.mem_of_find?_eq_some hf
      have h2 := mapM_some_iff.mp hcs
      right
      clear hf hcs
      induction h2 with
      | nil => cases hm
      | cons hxy _ ih =>
        rcases List.mem_cons.mp hm with rfl | hm
        · rename_i x _ _ _
          obtain ⟨o, dest⟩ := x
          simp only at hxy
          split at hxy
          · split_ifs at hxy; cases hxy; exact ⟨_, List.mem_cons_self .., rfl⟩
          · cases hxy
        · obtain ⟨x', hx', he'⟩ := ih hm
          exact ⟨x', List.mem_cons_of_mem _ hx', he'⟩
  | _ =>
    simp [Ctx.exitOf, Option.bind_eq_some_iff] at h <;>
    (try (obtain ⟨_, _, _, _, rfl⟩ := h)) <;>
    simp [Exit.next] at hn

/-- The halting terminators the checker reads. -/
theorem exitOf_halt {c : Ctx} {t : Term} {op : Operation} {args : List Expr}
    (h : c.exitOf t = some (.halt op args)) :
    (∃ a l ea el, t = .evmReturn a l ∧ op = .RETURN ∧ args = [ea, el] ∧
      c.operand a = some ea ∧ c.operand l = some el) ∨
    (∃ a l ea el, t = .evmRevert a l ∧ op = .REVERT ∧ args = [ea, el] ∧
      c.operand a = some ea ∧ c.operand l = some el) ∨
    (t = .evmStop ∧ op = .STOP ∧ args = []) ∨
    ((t = .evmInvalid ∨ t = .unreachable) ∧ op = .INVALID ∧ args = []) := by
  cases t with
  | evmReturn a l =>
    simp only [Ctx.exitOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Exit.halt.injEq] at h
    obtain ⟨ea, hea, el, hel, rfl, rfl⟩ := h
    exact .inl ⟨a, l, ea, el, rfl, rfl, rfl, hea, hel⟩
  | evmRevert a l =>
    simp only [Ctx.exitOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Exit.halt.injEq] at h
    obtain ⟨ea, hea, el, hel, rfl, rfl⟩ := h
    exact .inr (.inl ⟨a, l, ea, el, rfl, rfl, rfl, hea, hel⟩)
  | evmStop =>
    simp only [Ctx.exitOf, Option.some.injEq, Exit.halt.injEq] at h
    exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
  | evmInvalid =>
    simp only [Ctx.exitOf, Option.some.injEq, Exit.halt.injEq] at h
    exact .inr (.inr (.inr ⟨.inl rfl, h.1.symm, h.2.symm⟩))
  | unreachable =>
    simp only [Ctx.exitOf, Option.some.injEq, Exit.halt.injEq] at h
    exact .inr (.inr (.inr ⟨.inr rfl, h.1.symm, h.2.symm⟩))
  | brTable sc def? cases =>
    cases def? <;> simp [Ctx.exitOf, Option.bind_eq_some_iff] at h
  | _ => simp [Ctx.exitOf, Option.bind_eq_some_iff] at h

theorem exitOf_only {c : Ctx} {t : Term} {e : Exit} {S : Nat} (h : c.exitOf t = some e)
    (hs : e.selected = some S) : t.only = some S := by
  cases t with
  | jump d =>
    simp only [Ctx.exitOf, Option.some.injEq] at h; subst h
    simpa [Exit.selected, Term.only] using hs
  | brTable sc def? cases =>
    cases def? with
    | none => simp [Ctx.exitOf] at h
    | some d =>
    simp only [Ctx.exitOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨cs, hcs, ce, -, rfl⟩ := h
    simp only [Exit.selected] at hs
    split_ifs at hs with hall
    cases hs
    have hl := (mapM_some_iff.mp hcs).length_eq
    cases cases with
    | nil => rfl
    | cons x xs =>
      cases cs with
      | nil => simp at hl
      | cons y ys =>
        simp only [List.all_cons, List.contains_nil, Bool.false_and, reduceCtorEq] at hall
  | br cond nz z =>
    simp only [Ctx.exitOf, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨ce, -, rfl⟩ := h
    simp [Exit.selected] at hs
  | _ =>
    simp [Ctx.exitOf, Option.bind_eq_some_iff] at h <;>
    (try (obtain ⟨_, _, _, _, rfl⟩ := h)) <;>
    simp [Exit.selected] at hs

theorem table_vals {env : Env} : ∀ {cases : List (Operand × Nat)} {cs : List (Nat × Nat)},
    cases.mapM (fun (x : Operand × Nat) => match x.1 with
      | .imm 256 v => if v < UInt256.size then some (v, x.2) else none
      | _ => none) = some cs →
    (cases.mapM fun x => do let r ← evalInt env x.1; pure (r.2, x.2) : FeM _) = pure cs
  | [], cs, h => by simp at h; subst h; rfl
  | (o, dest) :: cases, cs, h => by
    rw [List.mapM_cons] at h
    cases o with
    | imm bits k =>
      by_cases hb : bits = 256
      · subst hb
        by_cases hlt : k < UInt256.size
        · cases hcs : cases.mapM (fun (x : Operand × Nat) => match x.1 with
              | .imm 256 v => if v < UInt256.size then some (v, x.2) else none
              | _ => none) with
          | none => simp [hcs, hlt] at h
          | some cs' =>
            simp only [hcs, hlt, ite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
              Option.some.injEq] at h
            subst h
            rw [List.mapM_cons, table_vals hcs]
            simp [evalInt, evalOperand]
        · simp [hlt] at h
      · simp [hb] at h
    | _ => simp at h

theorem find_table {v : UInt256} : ∀ {cs : List (Nat × Nat)},
    (∀ kd ∈ cs, kd.1 < UInt256.size) →
    cs.find? (·.1 == v.toNat) = cs.find? (UInt256.ofNat ·.1 == v)
  | [], _ => rfl
  | kd :: cs, hcs => by
    have hk := hcs kd (by simp)
    have heq : (kd.1 == v.toNat) = (UInt256.ofNat kd.1 == v) := by
      by_cases h : kd.1 = v.toNat
      · simp [h, Reasoning.Theory.u256_ofNat_toNat]
      · have : UInt256.ofNat kd.1 ≠ v := fun h' => h (by rw [← h', toNat_ofNat_lt hk])
        simp [h, this]
    simp only [List.find?_cons, heq, find_table fun kd' h' => hcs kd' (List.mem_cons_of_mem _ h')]

theorem nodupAux_iff (seen : Steps.NatMap Unit) :
    ∀ (l : List Nat), nodupAux seen l = true ↔ l.Nodup ∧ ∀ x ∈ l, seen.find? x = none
  | [] => by simp [nodupAux]
  | x :: xs => by
    simp only [nodupAux, Bool.and_eq_true, Option.isNone_iff_eq_none, nodupAux_iff, List.nodup_cons,
      List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨hx, hnd, hrest⟩
      refine ⟨⟨fun hmem => ?_, hnd⟩, hx, fun y hy => ?_⟩
      · have := hrest x hmem; simp [Steps.NatMap.find?_insert] at this
      · have := hrest y hy
        rw [Steps.NatMap.find?_insert] at this
        by_cases h : y = x
        · simp [h] at this
        · simp [h] at this; exact this
    · rintro ⟨⟨hnot, hnd⟩, hx, hrest⟩
      refine ⟨hx, hnd, fun y hy => ?_⟩
      rw [Steps.NatMap.find?_insert]
      split_ifs with h
      · exact absurd (h ▸ hy) hnot
      · exact hrest y hy

theorem nodup_iff (l : List Nat) : nodup l = true ↔ l.Nodup := by
  simp [nodup, nodupAux_iff, Steps.NatMap.find?_empty]

/-- The successor's entry slots, as the predecessor's expressions give them, have the words
    its values have once entered. -/
theorem arrival_rel {ee : ExecutionEnv} {ρ : Nat → UInt256} {c : Ctx} {D : List Nat}
    {env envS : Env} {Sb : Block} {pred : Nat} (hc : Cons ee ρ c D) (hw : WordsOf env ρ D)
    (hphi : ∀ phi ∈ Sb.phis, phi.ty.bits = 256 ∧ ∃ o d val,
      phi.incoming.find? (·.2 == pred) = some (o, d) ∧ reads D [o] = true ∧
      evalOperand env o = pure val ∧ envS[phi.dst]? = some (val.as phi.ty))
    (hkeep : ∀ id, id ∉ Sb.phis.map (·.dst) → envS[id]? = env[id]?) {ret : Option UInt256}
    (hR : c.frame.returns = true → ret = some (ρ c.frame.retId)) :
    ∀ {slots : List Slot} {es : List Expr} {ws : List UInt256},
      slots.all (slotDefined D Sb) = true →
      slots.mapM (c.arrivalSlot Sb pred) = some es → es.mapM (·.eval ee ρ) = some ws →
      List.Forall₂ (SlotWord envS ret) slots ws
  | [], es, ws, _, h1, h2 => by
    simp at h1; subst h1; simp at h2; subst h2; exact .nil
  | sl :: slots, es, ws, hall, h1, h2 => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rw [List.mapM_cons] at h1
    cases he : c.arrivalSlot Sb pred sl with
    | none => simp [he] at h1
    | some e =>
    cases hes : slots.mapM (c.arrivalSlot Sb pred) with
    | none => simp [he, hes] at h1
    | some es' =>
    simp only [he, hes, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at h1
    subst h1
    rw [List.mapM_cons] at h2
    cases hv : e.eval ee ρ with
    | none => simp [hv] at h2
    | some v =>
    cases hws : es'.mapM (·.eval ee ρ) with
    | none => simp [hv, hws] at h2
    | some ws' =>
    simp only [hv, hws, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Option.some.injEq] at h2
    subst h2
    refine .cons ?_ (arrival_rel hc hw hphi hkeep hR hall.2 hes hws)
    cases sl with
    | value id =>
      simp only [Ctx.arrivalSlot] at he
      cases hf : Sb.phis.find? (·.dst == id) with
      | some phi =>
        rw [hf] at he
        have hp := List.mem_of_find?_eq_some hf
        have hd : phi.dst = id := by simpa using List.find?_some hf
        obtain ⟨hty, o, d, val, hio, hr, hval, hS⟩ := hphi phi hp
        simp only [hio, Option.bind_eq_bind, Option.bind_some] at he
        obtain ⟨v', hev, -, heo⟩ := operand_words hc hw hr he
        rw [hev] at hv; cases hv
        rw [hval] at heo
        have : val = .int 256 v.toNat := by
          have := congrArg (fun m => Fe.M.exec m ee (World.init ∅ default)) heo
          simpa using this
        subst this
        show envS[id]? = _
        rw [← hd, hS, as_word _ hty, Reasoning.Theory.u256_ofNat_toNat]
      | none =>
        rw [hf] at he
        have hnot : id ∉ Sb.phis.map (·.dst) := by
          intro hm
          obtain ⟨phi, hp, rfl⟩ := List.mem_map.mp hm
          rw [List.find?_eq_none] at hf
          exact hf phi hp (by simp)
        have hid : id ∈ D := by
          have h := hall.1
          simp only [slotDefined, Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true,
            beq_iff_eq] at h
          rcases h with h | ⟨phi, hp, hd⟩
          · exact h
          · exact absurd (List.mem_map.mpr ⟨phi, hp, hd⟩) hnot
        rw [expand_eval hc id e hid he] at hv
        cases hv
        show envS[id]? = _
        rw [hkeep id hnot]
        exact hw id hid
    | imm k =>
      simp only [Ctx.arrivalSlot, Option.some.injEq] at he
      subst he
      simp only [Expr.eval, Option.some.injEq] at hv
      exact hv.symm
    | funcReturn =>
      simp only [Ctx.arrivalSlot] at he
      split_ifs at he with hr
      cases he
      simp only [Expr.eval, Option.some.injEq] at hv
      subst hv
      exact hR hr
    | callReturn => simp [Ctx.arrivalSlot] at he

theorem XstepN_pos {D : Array UInt256} {s : State} {x : Except ExecutionException
    (State × Option (HaltCause × ByteArray))} {n : Nat} (h : XstepN D s x n) : 0 < n := by
  cases h <;> omega

end Fe.Sonatina.Check
