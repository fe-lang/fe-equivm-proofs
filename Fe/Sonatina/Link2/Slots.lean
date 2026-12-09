import Fe.Sonatina.Link2.Templates

/-!
# The slot templates (`s4/link2/POC-PLAN.md` §3.4: C6, C8, C9; tip T4c)

The statements of a body that read or write its roots beyond A1 and A2: a local slot promoted to SSA (C8), a load
through a view passed by value (C6), a view of the `Evm` root (C9).  `slotOk` checks one statement against the U
instructions that carry it (at most one), from the checker's state `Abs` before it to the one after it, like the other
templates (`tmplOk`, `Link2/Templates.lean`); the dispatcher `stmtOk` (`Link2/FuncSim.lean`) tries it after them.

C8, a statement on the whole of a local slot `k` U promotes to SSA values (`ssaSlot`), carried by no U instruction:
- `store (root k) [] ← src`: `src` defined, of a class (the checker state's, `Abs.cls`) that reads no cell, held as
  `o`: the slot state names `o` and that class for `k` (`slotStoreOk`).  The values whose class reads a cell (views,
  one of which may be of the slot) are no longer known: U holds a view of a promoted slot as the slot's value when the
  view is made;
- `define v = load (root k) []`: the slot state names `o` and class `c` for `k`: `v` of class `c`, held as `o`;
- `define v = makeView (root k) []`: likewise, `v` a view of class `snap c`, held as `o` (`slotReadOk`).

The classes are the slot state's, set by the store from the source's, not read from the N types.

What `funcSim` uses of it (the interface; the statements are fixed, the proofs are this file's):

- `slot0_sound`: a statement no U instruction carries, `Sim` of it;
- `slot1_sound`: a statement one U instruction carries, `Sim` of the instruction's run (`InstRun`: every instruction
  but a call);
- `slot1_noCall`: that instruction is no call.

What the block graph (C11, `Link2/Blocks.lean`) uses of the slot state:

- `RootsInv.jump`: `RootsInv` holds at the head of the block a jump enters;
- `SlotAbs.le` with `RootsInv.weaken`: a block's base knows no more of the slots than an exit state, checked on every
  edge into the block;
- `SlotAbs.meet`: a finder for the bases, untrusted: nothing rests on it, as every edge is checked by `SlotAbs.le`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HEnv HSection BOut evalOp)

/-! ## The checks -/

/-- The entries of `dN` of the values whose class, their latest entry's, reads no cell: by value, so that no entry a
    later one shadows comes back. -/
def cellFreeVals (dN : List (ValueId × Class)) : List (ValueId × Class) :=
  dN.filter fun e => (dN.lookup e.1).all Class.cellFree

/-- C8 `store place ← op`, `place` the whole of a promoted slot `k`, no U instruction (see the header). -/
def slotStoreOk (b : Body) (r : FnRec) (a : Abs) (place : IR.Place) (op : Operand) : Option Abs :=
  match place.base, r.val op.value, a.cls op.value with
  | .root k, some o, some c =>
    if place.path.isEmpty ∧ ssaSlot b r k = true ∧ c.cellFree = true then
      some ⟨cellFreeVals a.dN, a.dU, ⟨(k, o, c) :: a.slots.slots.filter (·.1 != k)⟩⟩
    else none
  | _, _, _ => none

/-- The class of what reads a slot's value of class `c`: a view of it (`view`), or a copy of it. -/
def viewClass (view : Bool) (c : Class) : Class := if view then .snap c else c

/-- C8 `define v = load place` (`view` false) or `define v = makeView place` (`view` true), `place` the whole of a
    promoted slot `k`, no U instruction (see the header). -/
def slotReadOk (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (place : IR.Place) (view : Bool) : Option Abs :=
  match place.base with
  | .root k =>
    match a.slots.slots.lookup k with
    | some (o, c) =>
      if place.path.isEmpty ∧ ssaSlot b r k = true ∧ v < b.values.size ∧ valIs r v (some o) = true then
        some ⟨(v, viewClass view c) :: a.dN, a.dU, a.slots⟩
      else none
    | none => none
  | _ => none

/-- The slot templates: the statement `st` against the U instructions that carry it, from the checker's state `a`
    before it: the state after it, if a slot template accepts the pair. -/
def slotOk (_P : Program) (b : Body) (r : FnRec) (a : Abs) (st : Statement) : List HStmt → Option Abs
  | [] =>
    match st.kind with
    | .store place op => slotStoreOk b r a place op
    | .define v (.load place _) => slotReadOk b r a v place false
    | .define v (.makeView place _) => slotReadOk b r a v place true
    | _ => none
  | _ :: _ => none

/-! ## What the checks give -/

theorem slotStoreOk_some {b : Body} {r : FnRec} {a a' : Abs} {place : IR.Place} {op : Operand}
    (h : slotStoreOk b r a place op = some a') :
    ∃ k pty o c, place = ⟨.root k, #[], pty⟩ ∧ ssaSlot b r k = true ∧ a.cls op.value = some c ∧
      r.val op.value = some o ∧ c.cellFree = true ∧
      a' = ⟨cellFreeVals a.dN, a.dU, ⟨(k, o, c) :: a.slots.slots.filter (·.1 != k)⟩⟩ := by
  obtain ⟨base, path, pty⟩ := place
  unfold slotStoreOk at h
  split at h
  · next k o c hb ho hc =>
    split at h
    · next hcond =>
      obtain ⟨hp, hs, hcf⟩ := hcond
      cases h
      simp only [Array.isEmpty_iff] at hp
      simp only at hb
      subst hb hp
      exact ⟨k, pty, o, c, rfl, hs, hc, ho, hcf, rfl⟩
    · cases h
  · cases h

theorem slotReadOk_some {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {place : IR.Place} {view : Bool}
    (h : slotReadOk b r a v place view = some a') :
    ∃ k pty o c, place = ⟨.root k, #[], pty⟩ ∧ ssaSlot b r k = true ∧ a.slots.slots.lookup k = some (o, c) ∧
      v < b.values.size ∧ r.val v = some o ∧ a' = ⟨(v, viewClass view c) :: a.dN, a.dU, a.slots⟩ := by
  obtain ⟨base, path, pty⟩ := place
  unfold slotReadOk at h
  split at h
  · next k hb =>
    split at h
    · next o c hl =>
      split at h
      · next hcond =>
        obtain ⟨hp, hs, hv, hvi⟩ := hcond
        cases h
        simp only [Array.isEmpty_iff] at hp
        simp only at hb
        subst hb hp
        exact ⟨k, pty, o, c, rfl, hs, hl, hv, valIs_eq hvi, rfl⟩
      · cases h
    · cases h
  · cases h

/-- What a slot statement no U instruction carries is (C8). -/
theorem slot0_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement}
    (hok : slotOk P b r a st [] = some a') :
    (∃ k pty op o c, st.kind = .store ⟨.root k, #[], pty⟩ op ∧ ssaSlot b r k = true ∧ a.cls op.value = some c ∧
      r.val op.value = some o ∧ c.cellFree = true ∧
      a' = ⟨cellFreeVals a.dN, a.dU, ⟨(k, o, c) :: a.slots.slots.filter (·.1 != k)⟩⟩) ∨
    (∃ v k pty mode o c, st.kind = .define v (.load ⟨.root k, #[], pty⟩ mode) ∧ ssaSlot b r k = true ∧
      a.slots.slots.lookup k = some (o, c) ∧ v < b.values.size ∧ r.val v = some o ∧
      a' = ⟨(v, c) :: a.dN, a.dU, a.slots⟩) ∨
    (∃ v k pty acc o c, st.kind = .define v (.makeView ⟨.root k, #[], pty⟩ acc) ∧ ssaSlot b r k = true ∧
      a.slots.slots.lookup k = some (o, c) ∧ v < b.values.size ∧ r.val v = some o ∧
      a' = ⟨(v, .snap c) :: a.dN, a.dU, a.slots⟩) := by
  obtain ⟨id, kind⟩ := st
  cases kind with
  | store place op =>
    obtain ⟨k, pty, o, c, rfl, hs, hc, ho, hcf, rfl⟩ := slotStoreOk_some (by simpa [slotOk] using hok)
    exact .inl ⟨k, pty, op, o, c, rfl, hs, hc, ho, hcf, rfl⟩
  | define v e =>
    cases e
    all_goals simp only [slotOk] at hok
    all_goals try contradiction
    case load place mode =>
      obtain ⟨k, pty, o, c, rfl, hs, hl, hv, hvi, rfl⟩ := slotReadOk_some hok
      exact .inr (.inl ⟨v, k, pty, mode, o, c, rfl, hs, hl, hv, hvi, rfl⟩)
    case makeView place acc =>
      obtain ⟨k, pty, o, c, rfl, hs, hl, hv, hvi, rfl⟩ := slotReadOk_some hok
      exact .inr (.inr ⟨v, k, pty, acc, o, c, rfl, hs, hl, hv, hvi, rfl⟩)
  | _ => simp [slotOk] at hok

/-! ## Soundness -/

theorem lookup_filter_ne {β : Type} {k k' : Nat} (h : k' ≠ k) :
    ∀ (l : List (Nat × β)), (l.filter (·.1 != k)).lookup k' = l.lookup k'
  | [] => rfl
  | (j, y) :: l => by
    by_cases hj : j = k
    · subst hj
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ite_false, List.lookup_cons]
      rw [lookup_filter_ne h l]
      have : (k' == j) = false := by simpa using h
      simp [this]
    · have hb : (j != k) = true := by simpa using hj
      simp only [List.filter_cons, hb, ite_true, List.lookup_cons]
      rw [lookup_filter_ne h l]

/-- Filtering a list by a predicate of its keys: a key's lookup, if the key passes. -/
theorem lookup_filter_key {β : Type} (q : Nat → Bool) (u : Nat) :
    ∀ (l : List (Nat × β)), (l.filter fun e => q e.1).lookup u = if q u then l.lookup u else none
  | [] => by simp
  | (j, y) :: l => by
    have ih := lookup_filter_key q u l
    by_cases hj : u = j
    · subst hj
      by_cases hq : q u <;> simp [hq, ih]
    · have hb : (u == j) = false := by simpa using hj
      by_cases hq : q j <;> simp [hq, List.lookup_cons, hb, ih]

/-- A value `cellFreeVals` keeps: of the class it had, one that reads no cell. -/
theorem cellFreeVals_lookup {dN : List (ValueId × Class)} {u : ValueId} {c : Class}
    (h : (cellFreeVals dN).lookup u = some c) : dN.lookup u = some c ∧ c.cellFree = true := by
  unfold cellFreeVals at h
  rw [lookup_filter_key (fun u => (dN.lookup u).all Class.cellFree)] at h
  split at h
  · next hq =>
    rw [h] at hq
    exact ⟨h, by simpa using hq⟩
  · cases h

/-- A U value the roots read after a store to slot `k` of operand `o`: one they read before, or `o`'s. -/
theorem rootVars_store {r : FnRec} {x : SlotAbs} {k j : Nat} {o : Fe.Sonatina.Operand} {c : Class}
    (h : j ∈ rootVars r ⟨(k, o, c) :: x.slots.filter (·.1 != k)⟩) : j ∈ rootVars r x ∨ o = .var j := by
  unfold rootVars at h ⊢
  have rest : ∀ j', j' ∈ (x.slots.filter (·.1 != k)).filterMap (fun (y : RootId × Fe.Sonatina.Operand × Class) =>
      match y.2.1 with
      | .var j => some j
      | .imm .. => none) → j' ∈ r.roots.filterMap (fun (_, src) => match src with
        | .param p => some p
        | _ => none) ++ x.slots.filterMap (fun (y : RootId × Fe.Sonatina.Operand × Class) => match y.2.1 with
          | .var j => some j
          | .imm .. => none) := by
    intro j' hj'
    obtain ⟨y, hy, hj⟩ := List.mem_filterMap.mp hj'
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨y, (List.mem_filter.mp hy).1, hj⟩)
  rcases List.mem_append.mp h with h | h
  · exact .inl (List.mem_append_left _ h)
  · rw [List.filterMap_cons] at h
    cases o with
    | var j' =>
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr rfl
      · exact .inl (rest j h)
    | imm => exact .inl (rest j h)

/-- A slot statement no U instruction carries: `Sim`. -/
theorem slot0_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {G : W} {s : InterpState}
    {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block} {st : Statement}
    {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State}
    (hok : slotOk P b r a st [] = some a') (_hinv : Inv G s base P b r fr env a) (_hat : AtStmt fr blk st)
    (_hrel : StRel G s w hs) : Sim P host I base b r rest G s w fr a' 1 (.cont env hs) := by
  obtain ⟨sid, skind⟩ := st
  rcases slot0_cases hok with ⟨k, pty, op, o, c, hst, hsl, hc, ho, hcf, rfl⟩ |
    ⟨v, k, pty, mode, o, c, hst, hsl, hl, hv, ho, rfl⟩ | ⟨v, k, pty, acc, o, c, hst, hsl, hl, hv, ho, rfl⟩
  · -- store: the slot's cell written
    simp only at hst
    subst hst
    obtain ⟨-, info, name, hk, -⟩ := ssaSlot_kind hsl
    obtain ⟨id, hfr, hbase, hid, -⟩ := _hinv.roots.slots k hsl
    obtain ⟨y, hy, hry⟩ := _hinv.vals op.value c hc
    rw [ho] at hry
    have hst := steps_storeCell P host I _hat (_hinv.body ▸ hk) hfr hy hid (rest := rest) (w := w)
    have hkeep : CellsKeep base s (s.setCell id y) :=
      ⟨by rw [setCell_size], fun j hj => setCell_ne (by omega)⟩
    refine ⟨G, s.setCell id y, w, fr.succ, W.le_refl G, hkeep, hst, rfl, rfl, ⟨rfl, _hinv.pending, _hinv.borrows,
      _hinv.sessions, ?_, ?_, ?_, ?_, _hinv.body, _hinv.flags, _hinv.envSize, by rw [setCell_size]; exact _hinv.baseLe⟩,
      _hrel⟩
    · -- the values that read no cell
      intro u cu hu
      obtain ⟨hu, hcu⟩ := cellFreeVals_lookup hu
      obtain ⟨z, hz, hrz⟩ := _hinv.vals u cu hu
      exact ⟨z, hz, ValRel.cells cu hcu hrz⟩
    · intro u cu hu j hj
      exact _hinv.rho u cu (cellFreeVals_lookup hu).1 j hj
    · -- the roots: the slot's cell holds the value stored
      refine ⟨fun k' info' p hk' hr => ?_, fun k' hsl' => ?_, _hinv.roots.distinct⟩
      · obtain ⟨bd, ref, hkind, hfr', hv'⟩ := _hinv.roots.params k' info' p hk' hr
        exact ⟨bd, ref, hkind, hfr', ValRel.cells _ rfl hv'⟩
      · obtain ⟨id', hfr', hbase', hid', hcont⟩ := _hinv.roots.slots k' hsl'
        refine ⟨id', hfr', hbase', by rw [setCell_size]; exact hid', fun o' c'' hl' => ?_⟩
        by_cases hkk : k' = k
        · subst hkk
          rw [hfr] at hfr'
          simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hfr'
          subst hfr'
          simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hl'
          obtain ⟨rfl, rfl⟩ := hl'
          exact ⟨hcf, y, setCell_self hid, ValRel.cells _ hcf hry⟩
        · have hne : id' ≠ id := fun he => hkk (_hinv.roots.distinct k' k id hsl' hsl (he ▸ hfr') hfr)
          have hb : (k' == k) = false := by simpa using hkk
          simp only [List.lookup_cons, hb, lookup_filter_ne hkk] at hl'
          obtain ⟨hcf', z, hz, hrz⟩ := hcont o' c'' hl'
          exact ⟨hcf', z, by rw [setCell_ne hne]; exact hz, ValRel.cells _ hcf' hrz⟩
    · intro j hj
      rcases rootVars_store hj with hj | hj
      · exact _hinv.varsIn j hj
      · exact _hinv.rho op.value c hc j (ho.trans (congrArg some hj))
  · -- load: the slot's value
    simp only at hst
    subst hst
    obtain ⟨-, info, name, hk, -⟩ := ssaSlot_kind hsl
    obtain ⟨id, hfr, -, -, hcont⟩ := _hinv.roots.slots k hsl
    obtain ⟨-, y, hy, hry⟩ := hcont o c hl
    have hv' : v < fr.env.size := _hinv.envSize ▸ hv
    refine ⟨G, s, w, (fr.setVal v y).succ, W.le_refl G, CellsKeep.refl _ s,
      steps_loadCell P host I _hat (_hinv.body ▸ hk) hfr hy hv' (rest := rest), rfl, rfl,
      Inv.setVal _hinv (fun _ _ => rfl) (fun _ h => h) hv (by rw [ho]; exact hry) ?_, _hrel⟩
    intro j hj
    rw [ho] at hj
    cases hj
    exact _hinv.varsIn j (slot_mem_rootVars hl)
  · -- makeView: a view of the slot's cell
    simp only at hst
    subst hst
    obtain ⟨-, info, name, hk, -⟩ := ssaSlot_kind hsl
    obtain ⟨id, hfr, -, -, hcont⟩ := _hinv.roots.slots k hsl
    obtain ⟨-, y, hy, hry⟩ := hcont o c hl
    have hv' : v < fr.env.size := _hinv.envSize ▸ hv
    refine ⟨G, s, w, (fr.setVal v (.ref (.cell id []))).succ, W.le_refl G, CellsKeep.refl _ s,
      steps_viewCell P host I _hat (_hinv.body ▸ hk) hfr hv' (rest := rest), rfl, rfl,
      Inv.setVal _hinv (fun _ _ => rfl) (fun _ h => h) hv (by rw [ho]; exact ⟨y, y, hy, rfl, hry⟩) ?_, _hrel⟩
    intro j hj
    rw [ho] at hj
    cases hj
    exact _hinv.varsIn j (slot_mem_rootVars hl)

/-- A slot statement one U instruction carries: `Sim` of the instruction's run. -/
theorem slot1_sound {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {S : HSection} {G : W} {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv}
    {a a' : Abs} {blk : Block} {st : Statement} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : slotOk P b r a st [i] = some a') (_hinv : Inv G s base P b r fr env a) (_hat : AtStmt fr blk st)
    (_hrel : StRel G s w hs) (_hrun : InstRun S I env hs i o) :
    Sim P (specHost regionLen creations) I base b r rest G s w fr a' 1 o := by
  simp [slotOk] at hok

/-- A slot statement one U instruction carries: no call. -/
theorem slot1_noCall {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement} {i : HStmt}
    (hok : slotOk P b r a st [i] = some a') (_g : String) (_ops : List Fe.Sonatina.Operand) :
    i.inst ≠ .base (.call _g _ops) := by
  simp [slotOk] at hok

/-! ## Blocks: the slot state at a block's head -/

/-- `x` knows no more of the slots than `x'`: each slot entry of `x` is the entry `x'` has for its root (the first
    one, which is what `RootsInv` reads), with the same U operand and class. -/
def SlotAbs.le (x x' : SlotAbs) : Bool :=
  x.slots.all fun (k, o, c) => match x'.slots.lookup k with
    | some (o', c') => opEq o' o && decide (c' = c)
    | none => false

theorem SlotAbs.le_lookup {x x' : SlotAbs} (h : x.le x' = true) {k : RootId} {e : Fe.Sonatina.Operand × Class}
    (hk : x.slots.lookup k = some e) : x'.slots.lookup k = some e := by
  rcases e with ⟨o, c⟩
  have hall := List.all_eq_true.mp h _ (mem_of_lookup hk)
  cases hl : x'.slots.lookup k with
  | none => simp [hl] at hall
  | some e' =>
    rcases e' with ⟨o', c'⟩
    simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at hall
    obtain ⟨ho, rfl⟩ := hall
    rw [opEq_eq ho]

/-- A finder, untrusted: the slot entries of `x` that `y` has alike, a candidate for the base of a block that `x` and
    `y` both jump to.  Nothing rests on it: every edge is checked by `SlotAbs.le`. -/
def SlotAbs.meet (x y : SlotAbs) : SlotAbs :=
  ⟨x.slots.filter fun (k, o, c) => match y.slots.lookup k with
    | some (o', c') => opEq o' o && decide (c' = c)
    | none => false⟩

/-- `RootsInv` under a slot state that knows less. -/
theorem RootsInv.weaken {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {x x' : SlotAbs} {env : HEnv} (h : RootsInv G s base P b r fr x' env) (hle : SlotAbs.le x x' = true) :
    RootsInv G s base P b r fr x env := by
  refine ⟨h.params, fun k hk => ?_, h.distinct⟩
  obtain ⟨id, hfr, hb, hlt, hc⟩ := h.slots k hk
  exact ⟨id, hfr, hb, hlt, fun o c hl => hc o c (SlotAbs.le_lookup hle hl)⟩

/-- `RootsInv` across a jump, at the head of block `j`: it reads only the frame's roots. -/
theorem RootsInv.jump {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {x : SlotAbs} {env : HEnv} {j : BlockId} (h : RootsInv G s base P b r fr x env) :
    RootsInv G s base P b r { fr with block := j, stmt := 0, work := [] } x env :=
  ⟨h.params, h.slots, h.distinct⟩

end Fe.Link2
