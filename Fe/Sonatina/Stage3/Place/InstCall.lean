import Fe.Sonatina.Stage3.Place.Sim
import Fe.Sonatina.Stage3.Place.InstEvm

/-!
# The call pattern (`lower_structural` of `call`)

A source `call g args` is the machine `call g args'` on the mapped arguments, its results the
machine values of the source results.  The facts the call pattern takes from the translation
(`stmt_call`, `call_args`) and how the values and origins after the call relate to those before
it; the pattern itself is `SpillCall.lean`'s `inst_call_sp`.  What the caller gives the callee is
rule S7's A2 at the call (every argument and every value live after the call points into no range
of the callee's footprint, unless into the heap), the origin flags (an argument with origins goes to
a parameter flagged as receiving one) and footprints (the callee's are the caller's), and S8's
derived parameters.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

theorem stmt_call {c : FCtx} {vm vm' : VM} {s : HStmt} {mb mb' : Nat} {ms ms' : List Stmt}
    {callee? : Option Nat} {ds : List Nat} {g : String} {args : List Operand}
    (hi : s.inst = .base (.call g args))
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ kg callee tas args' ds', callee? = some kg ∧ c.src.funcs[kg]? = some callee ∧
      callee.name = g ∧ args.mapM c.tyOf = some tas ∧
      (tas.length == callee.params.length && (tas.zip callee.params).all (fun (t, p) => sameW t p.2) &&
        s.dsts.length == callee.rets.length &&
        (s.dsts.zip callee.rets).all (fun (d, t) => sameW d.2 t)) = true ∧
      args.mapM (mop vm) = some args' ∧ ms = ⟨ds', .call g args'⟩ :: ms' ∧
      ds'.length = s.dsts.length ∧ (∀ d ∈ ds', d.2 = .int 256) ∧ ds = ds'.map (·.1) ∧
      (∀ p ∈ s.dsts.zip (ds'.map (·.1)), vm.find? p.1.1 = some (.var p.2)) ∧ vm' = vm ∧
      mb' = mb := by
  simp only [stmt, hi, bindV, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.bind_none,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq,
    false_and, exists_false, and_false, ite_true, ite_false, ↓reduceIte] at h
  obtain ⟨kg, hkg, callee, hcal, hname, tas, htas, hc, args', hargs', ⟨rs, rest⟩, htk, vm2, hfold,
    rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨ds', hms, hlen, hty, rfl⟩ := takeN_some htk
  obtain ⟨rfl, hvmx⟩ := foldlM_bindV hfold
  exact ⟨kg, callee, tas, args', ds', hkg, hcal, hname, htas, hc, hargs', hms, hlen, hty, rfl,
    hvmx, rfl, rfl⟩

theorem mval_evalOperand {env : Env} {a : Operand} {m : Nat} (h : mval env a = some m) :
    evalOperand env a = pure (.int 256 m) := by
  cases a with
  | var r =>
    simp only [mval] at h
    split at h
    · next v hv => cases h; simp only [evalOperand, hv]
    · cases h
  | imm bits v =>
    simp only [mval] at h
    split at h
    · next hb => cases h; subst hb; rfl
    · cases h

theorem mapM_evalOperand {env : Env} :
    ∀ {args' : List Operand} {mws : List Nat},
      List.Forall₂ (fun a' m => mval env a' = some m) args' mws →
      args'.mapM (evalOperand env) = pure (mws.map (Val.int 256 ·))
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by
    rw [List.mapM_cons, mval_evalOperand h, pure_bind, mapM_evalOperand hs]
    rfl

/-- The arguments of a call, live, against the machine's: their H values and machine words,
    related place by place. -/
theorem call_args {z : Bool} {F : Frame} {g : Ghost} {hst : H.State} {envH : HEnv} {envM : Env}
    {L : List Nat} {c : FCtx} (hE : EnvRel z F g hst envH envM L) (hdecl : F.decls = c.decls) :
    ∀ {args : List Operand} {tas : List Ty} {args' : List Operand},
    (∀ y, Operand.var y ∈ args → y ∈ L) → args.mapM c.tyOf = some tas →
    args.mapM (mop F.vm) = some args' →
    ∃ (vs : List H.Val) (mws : List Nat), args.mapM (evalOp envH) = some vs ∧
      List.Forall₂ (fun a' m => mval envM a' = some m) args' mws ∧
      vs.length = args.length ∧ mws.length = args.length ∧ tas.length = args.length ∧
      ∀ (j : Nat) (a : Operand) (v : H.Val) (m : Nat) (t : Ty), args[j]? = some a → vs[j]? = some v → mws[j]? = some m → tas[j]? = some t →
        v.fits t = true ∧ VRel g z (F.dOp a) v m ∧ ValOk hst v ∧
          OrigOk g hst F.R F.fpf (origOf F.O a) v
  | [], tas, args', _, ht, hm => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at ht hm
    subst ht hm
    exact ⟨[], [], rfl, .nil, rfl, rfl, rfl, fun j a v m t h => by simp at h⟩
  | a :: as, tas, args', hl, ht, hm => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ht hm
    obtain ⟨ta, hta, tas', htas', rfl⟩ := ht
    obtain ⟨a', ha', as', has', rfl⟩ := hm
    obtain ⟨v, m, hv, hf, hmv, hr, ho, hor⟩ := opnd_rel hE hdecl rfl
      (fun y hy => hl y (by rw [← hy]; exact List.mem_cons_self ..)) hta ha'
    obtain ⟨vs, mws, hvs, hmws, hl1, hl2, hl3, hrel⟩ := call_args hE hdecl
      (fun y hy => hl y (List.mem_cons_of_mem _ hy)) htas' has'
    refine ⟨v :: vs, m :: mws, by simp [List.mapM_cons, hv, hvs], .cons hmv hmws, by simp [hl1],
      by simp [hl2], by simp [hl3], fun j b u n t hb hu hn ht => ?_⟩
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hu hn ht
      subst hb hu hn ht
      exact ⟨hf, hr, ho, hor⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hb hu hn ht
      exact hrel j b u n t hb hu hn ht

/-- An argument's origins, for the callee's parameter: a pointer into a block of the caller's
    frame is one into a block that misses the callee's footprint (A2, footprints), and the
    parameter is flagged as receiving one. -/
theorem origOk_arg {g : Ghost} {hst : H.State} {R R' : NatMap Range} {fpf fpf' : List Range}
    {os os' : List Nat} {v : H.Val} (h : OrigOk g hst R fpf os v) (h0 : os ≠ [] → 0 ∈ os')
    (hfp : ∀ r ∈ fpf', r ∈ fpf)
    (hA2 : ∀ o ∈ os, o = 0 ∨ ∃ rr, R.find? (o - 1) = some rr ∧ ∀ r ∈ fpf', Disj rr r) :
    OrigOk g hst R' fpf' os' v := by
  cases v with
  | agg _ => agg_absurd
  | cref _ _ _ => agg_absurd
  | int => trivial
  | ptr b o =>
    rcases h with h | ⟨hl, ⟨s, hs1, hs2⟩ | ⟨hp0, hd⟩⟩
    · exact Or.inl h
    · obtain ⟨rr0, hrr0, hsub⟩ := hs2
      rcases hA2 (s + 1) hs1 with h | ⟨rr, hrr, hdis⟩
      · cases h
      · simp only [Nat.add_sub_cancel] at hrr
        have hrr' : rr0 = rr := Option.some.inj (hrr0.symm.trans hrr)
        rw [← hrr'] at hdis
        exact Or.inr ⟨hl, Or.inr ⟨h0 (List.ne_nil_of_mem hs1),
          fun r hr => ((hdis r hr).symm).of_sub hsub⟩⟩
    · exact Or.inr ⟨hl, Or.inr ⟨h0 (List.ne_nil_of_mem hp0), fun r hr => hd r (hfp r hr)⟩⟩

/-- A value live across a call keeps its origins' consequence after it: its block stays live
    (A2 for a frame block, footprints for a parameter's), with its range. -/
theorem origOk_after {g g' : Ghost} {hst hst' : H.State} {R : NatMap Range} {fpf fpf' : List Range}
    {os : List Nat} {v : H.Val} (h : OrigOk g hst R fpf os v) (hv : ValOk hst v)
    (hle : GhostLe fpf' g g' hst hst') (hfp : ∀ r ∈ fpf', r ∈ fpf)
    (hA2 : ∀ o ∈ os, o = 0 ∨ ∃ rr, R.find? (o - 1) = some rr ∧ ∀ r ∈ fpf', Disj rr r) :
    OrigOk g' hst' R fpf os v := by
  cases v with
  | agg _ => agg_absurd
  | cref _ _ _ => agg_absurd
  | int => trivial
  | ptr b o =>
    have hrg := hle.rg hv.1
    rcases h with h | ⟨hl, ⟨s, hs1, hs2⟩ | ⟨hp0, hd⟩⟩
    · exact Or.inl (hle.heap b h)
    · obtain ⟨rr0, hrr0, hsub⟩ := hs2
      rcases hA2 (s + 1) hs1 with h | ⟨rr, hrr, hdis⟩
      · cases h
      · simp only [Nat.add_sub_cancel] at hrr
        have hrr' : rr0 = rr := Option.some.inj (hrr0.symm.trans hrr)
        rw [← hrr'] at hdis
        exact Or.inr ⟨hle.live b hl fun r hr => ((hdis r hr).symm).of_sub hsub,
          Or.inl ⟨s, hs1, rr0, hrr0, by rw [hrg]; exact hsub⟩⟩
    · exact Or.inr ⟨hle.live b hl fun r hr => hd r (hfp r hr), Or.inr ⟨hp0, by rw [hrg]; exact hd⟩⟩

theorem GhostLe.mono_fp {fp fp' : List Range} {g g' : Ghost} {hst hst' : H.State}
    (h : GhostLe fp' g g' hst hst') (hfp : ∀ r ∈ fp', r ∈ fp) : GhostLe fp g g' hst hst' :=
  ⟨h.size, h.j, h.bsize, h.addr, h.heap, fun b hb hd => h.live b hb fun r hr => hd r (hfp r hr)⟩

theorem vrel_after {g g' : Ghost} {hst hst' : H.State} {fp : List Range} {z dx : Bool} {v : H.Val}
    {m : Nat} (hle : GhostLe fp g g' hst hst') (hr : VRel g z dx v m) (hv : ValOk hst v) :
    VRel g' z dx v m := by
  cases v with
  | agg _ => agg_absurd
  | cref _ _ _ => agg_absurd
  | int => exact hr
  | ptr b o => exact ⟨by rw [hle.j b hv.1]; exact hr.1, hr.2⟩

theorem valOk_after {g g' : Ghost} {hst hst' : H.State} {fp : List Range} {v : H.Val}
    (hle : GhostLe fp g g' hst hst') (hv : ValOk hst v) : ValOk hst' v := by
  cases v with
  | agg _ => agg_absurd
  | cref _ _ _ => agg_absurd
  | int => trivial
  | ptr b o => exact ⟨lt_of_lt_of_le hv.1 hle.size, hv.2⟩

theorem foldl_insert_away {α β : Type} (key : α → Nat) (val : α → β) :
    ∀ (l : List α) (env : Std.TreeMap Nat β compare) {x : Nat}, (∀ p ∈ l, key p ≠ x) →
      (l.foldl (fun env q => env.insert (key q) (val q)) env)[x]? = env[x]?
  | [], _, _, _ => rfl
  | p :: l, env, x, h => by
    rw [List.foldl_cons, foldl_insert_away key val l _ (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    rw [Std.TreeMap.getElem?_insert]
    have := h p (List.mem_cons_self ..)
    simp [compare_eq_iff_eq, this]

/-- A fold of inserts with distinct keys: each key has its value. -/
theorem foldl_insert_get {α β : Type} (key : α → Nat) (val : α → β) :
    ∀ (l : List α) (env : Std.TreeMap Nat β compare), (l.map key).Nodup → ∀ a ∈ l,
      (l.foldl (fun env q => env.insert (key q) (val q)) env)[key a]? = some (val a)
  | [], _, _, a, ha => by cases ha
  | q :: l, env, hnd, a, ha => by
    rw [List.foldl_cons]
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [foldl_insert_away key val l _ (fun p hp e => hnd.1 (by rw [← e]; exact List.mem_map_of_mem hp))]
      simp
    · exact foldl_insert_get key val l _ hnd.2 a ha

theorem mem_zip_of {α β : Type} {l₁ : List α} {l₂ : List β} {i : Nat} {a : α} {b : β}
    (h1 : l₁[i]? = some a) (h2 : l₂[i]? = some b) : (a, b) ∈ l₁.zip l₂ :=
  List.mem_of_getElem? (by rw [List.getElem?_zip_eq_some]; exact ⟨h1, h2⟩)

theorem map_fst_zip_key {α β γ : Type} (f : α → γ) (l₁ : List α) (l₂ : List β)
    (h : l₁.length = l₂.length) : (l₁.zip l₂).map (fun q => f q.1) = l₁.map f := by
  rw [show (fun q : α × β => f q.1) = f ∘ Prod.fst from rfl, ← List.map_map,
    List.map_fst_zip (by omega)]

theorem get_of_len {α β : Type} {l₁ : List α} {l₂ : List β} {i : Nat} {a : α}
    (h : l₁[i]? = some a) (hl : l₁.length = l₂.length) : ∃ b, l₂[i]? = some b := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  exact ⟨l₂[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩

theorem forall₂_get {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {i : Nat} {a : α} {b : β}, l₁[i]? = some a →
      l₂[i]? = some b → R a b
  | [], [], .nil, _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, .cons hr hs, i, a, b, h1, h2 => by
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2; exact hr
    | succ i => simp only [List.getElem?_cons_succ] at h1 h2; exact forall₂_get hs h1 h2

end Fe.Sonatina.Stage3.Place
