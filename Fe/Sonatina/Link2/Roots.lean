import Fe.Sonatina.Link2.SlotSteps

/-!
# The roots of a frame against U: the slot templates' part of the invariant (tip T4c2; C8, tip T4c)

The invariant `Inv` (`Link2/Inv.lean`) relates a spec frame to the H environment between statements.  Its part for the
frame's roots is this file's, owned by the slot templates (`s4/link2/POC-PLAN.md` §3.4: C6, C8, C9, and the entry's
local slots and root inputs):

- `SlotAbs`: the checker's state for the roots between statements, beside the N values defined and the U values bound;
- `rootVars r x`: the U values the roots' relation reads;
- `RootsInv G s base P b r fr x env`: the roots of the frame `fr` of the body `b` against the H environment `env`,
  under the slot state `x`, in the cells `s`, the frame's own cells those from `base` on.

`Inv`, the templates of `Link2/Templates.lean` and `funcSim` use them only through the lemmas of the section
"The interface" (the interface the slot templates keep whatever they add): `RootsInv.setVal`, `RootsInv.succ`,
`RootsInv.agree`, `RootsInv.mono`, `RootsInv.param`.

The roots `RootsInv` relates:
- a root the plan holds in a U parameter: a provider's, located, the parameter holding it as a whole-slot place in the
  root's space (A7);
- a local slot or a parameter's place U promotes to SSA values (`ssaSlot`, C8): located at a whole cell of the frame's
  own, no other such slot at the same cell; when the slot state names a U operand and a class for it (set by the
  template that stores it, not read from the root's type), the cell holds a value related to the operand under that
  class, one that reads no cell;
- a root of a root provider (the `Evm` object): located at a plain reference (`plainRef`: no entry lane, no partial
  lane), the caller's effect argument (`EffectsOk`) or a fresh cell.

A view of a slot's cell, in `Inv`'s values, is related to what the cell holds when it is made: a store to a slot keeps
only the values whose class reads no cell (`Class.cellFree`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HEnv evalOp)

/-- The checker's state for the roots of a body between its statements: per promoted slot root, the U operand that
    holds its value there and the class it is related in (C8); the first entry of a root is its own. -/
structure SlotAbs where
  slots : List (RootId × Fe.Sonatina.Operand × Class) := []
  deriving Repr, DecidableEq, Inhabited

/-- The U values the roots' relation reads: the U parameters the plan holds roots in, the promoted slots' operands. -/
def rootVars (r : FnRec) (x : SlotAbs) : List Nat :=
  r.roots.filterMap (fun (_, src) => match src with
    | .param p => some p
    | _ => none) ++
  x.slots.filterMap fun (_, o, _) => match o with
    | .var j => some j
    | .imm .. => none

theorem mem_of_lookup {β : Type} {l : List (Nat × β)} {k : Nat} {x : β} (h : l.lookup k = some x) : (k, x) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨k', x'⟩ := p
    simp only [List.lookup_cons] at h
    split at h
    · next he =>
      cases h
      simp only [beq_iff_eq] at he
      subst he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- A U parameter the plan holds a root in is one `rootVars` reads. -/
theorem param_mem_rootVars {r : FnRec} {x : SlotAbs} {k p : Nat} (h : r.root k = some (.param p)) :
    p ∈ rootVars r x :=
  List.mem_append_left _ (List.mem_filterMap.mpr ⟨(k, .param p), mem_of_lookup h, rfl⟩)

/-- A promoted slot's U value is one `rootVars` reads. -/
theorem slot_mem_rootVars {r : FnRec} {x : SlotAbs} {k j : Nat} {c : Class}
    (h : x.slots.lookup k = some (.var j, c)) : j ∈ rootVars r x :=
  List.mem_append_right _ (List.mem_filterMap.mpr ⟨(k, .var j, c), mem_of_lookup h, rfl⟩)

/-! ## Classes that read no cell -/

mutual

/-- A class whose relation reads no cell: no view of a cell anywhere in it. -/
def Class.cellFree : Class → Bool
  | .snap _ => false
  | .agg cs => Fields.cellFree cs
  | _ => true

/-- Fields none of whose classes reads a cell. -/
def Fields.cellFree : Fields → Bool
  | .nil => true
  | .cons c cs => c.cellFree && Fields.cellFree cs

end

/-- A value related under a class that reads no cell stays related in any cells. -/
theorem ValRel.cells {G : W} {s s' : InterpState} (c : Class) :
    c.cellFree = true → ∀ {x : Value} {h : Option Fe.Sonatina.H.Val}, ValRel G s c x h → ValRel G s' c x h := by
  refine Class.rec
    (motive_1 := fun c => c.cellFree = true → ∀ {x : Value} {h : Option Fe.Sonatina.H.Val},
      ValRel G s c x h → ValRel G s' c x h)
    (motive_2 := fun cs => Fields.cellFree cs = true → ∀ (xs : List Value) (hs : List Fe.Sonatina.H.Val),
      FieldsRel G s cs xs hs → FieldsRel G s' cs xs hs)
    ?word ?erased ?stateRef ?agg ?snap ?str ?zeroRef ?nil ?cons c
  case agg =>
    intro cs ih hc x h hr
    simp only [Class.cellFree] at hc
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | agg xs => cases v with
        | agg hs => exact ih hc _ _ hr
        | _ => exact hr
      | _ => cases v <;> exact hr
  case snap =>
    intro c _ hc
    simp [Class.cellFree] at hc
  case nil =>
    intro _ xs hs hr
    cases xs <;> cases hs <;> exact hr
  case cons =>
    intro c cs ih₁ ih₂ hc xs hs hr
    simp only [Fields.cellFree, Bool.and_eq_true] at hc
    cases xs <;> cases hs
    case cons.cons => exact ⟨ih₁ hc.1 hr.1, ih₂ hc.2 _ _ hr.2⟩
    all_goals exact hr
  all_goals
    intros
    rename_i x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr

/-! ## Promoted slots -/

/-- A root `enter` makes a fresh cell for: a local slot, or the place of a parameter. -/
def slotRoot (info : RootInfo) : Bool :=
  match info.kind with
  | .localSlot _ | .paramPlace _ => true
  | _ => false

/-- A root `enter` makes a fresh cell for is no temporary and no capability's representation. -/
theorem slotRoot_kept {info : RootInfo} (h : slotRoot info = true) :
    ∀ src, info.kind ≠ .temporary src ∧ info.kind ≠ .capabilityRepresentation src := by
  intro src
  cases hk : info.kind <;> simp [slotRoot, hk] at h ⊢

/-- The root `k` is a local slot or a parameter's place U promotes to SSA values (C8). -/
def ssaSlot (b : Body) (r : FnRec) (k : RootId) : Bool :=
  (match r.root k with
    | some .ssa | some (.param _) => true
    | _ => false) && (b.roots[k]?).any slotRoot

/-- A root that is no temporary and no capability's representation: a definition keeps its location. -/
theorem setVal_roots_kept {fr : Frame} {v : ValueId} {y : Value} {k : RootId} {ref : Option Ref} {info : RootInfo}
    (hr : fr.roots[k]? = some ref) (hi : fr.body.roots[k]? = some info)
    (hk : ∀ src, info.kind ≠ .temporary src ∧ info.kind ≠ .capabilityRepresentation src) :
    (fr.setVal v y).roots[k]? = some ref := by
  have hz : (fr.roots.zip fr.body.roots)[k]? = some (ref, info) := Array.getElem?_zip_eq_some.mpr ⟨hr, hi⟩
  simp only [Frame.setVal, Array.getElem?_map, hz, Option.map_some]
  split
  · next src he => exact absurd he (hk src).1
  · next src he => exact absurd he (hk src).2
  · rfl

theorem ssaSlot_kind {b : Body} {r : FnRec} {k : RootId} (h : ssaSlot b r k = true) :
    (r.root k = some .ssa ∨ ∃ p, r.root k = some (.param p)) ∧
      ∃ info, b.roots[k]? = some info ∧ slotRoot info = true := by
  simp only [ssaSlot, Bool.and_eq_true, Option.any_eq_true] at h
  refine ⟨?_, h.2⟩
  cases hr : r.root k with
  | none => simp [hr] at h
  | some src => cases src <;> simp_all

/-! ## The relation -/

/-- The roots of the frame `fr` of the body `b` against the H environment `env`, under the slot state `x`, in the cells
    `s`, the frame's own from `base` on (see the header). -/
structure RootsInv (G : W) (s : InterpState) (base : Nat) (P : Program) (b : Body) (r : FnRec) (fr : Frame)
    (x : SlotAbs) (env : HEnv) : Prop where
  /-- A root the plan holds in a U parameter: a provider's, located, the parameter holding it as a whole-slot place in
      the root's space. -/
  params : ∀ k info p, b.roots[k]? = some info → r.root k = some (.param p) →
    ∃ (bd : Option ProviderBinding) (ref : Ref),
      ((∃ bd', bd = some bd' ∧ info.kind = .provider bd') ∨ (bd = none ∧ slotRoot info = true)) ∧
      ((∃ bd', info.kind = .provider bd') → fr.roots[k]? = some (some ref)) ∧
      ((∃ bd', info.kind = .provider bd') → ValRel G s (.stateRef info.space) (.ref ref) env[p]?)
  /-- A promoted slot: at a whole cell of the frame's own, which holds a value related to the slot's U operand under
      the slot's class, one that reads no cell. -/
  slots : ∀ k, ssaSlot b r k = true → ∃ id, fr.roots[k]? = some (some (.cell id [])) ∧ base ≤ id ∧
    id < s.cells.size ∧ ∀ o c, x.slots.lookup k = some (o, c) → c.cellFree = true ∧
      ∃ y, s.cells[id]? = some (some y) ∧ ValRel G s c y (evalOp env o)
  /-- No two promoted slots at the same cell. -/
  distinct : ∀ k₁ k₂ id, ssaSlot b r k₁ = true → ssaSlot b r k₂ = true →
    fr.roots[k₁]? = some (some (.cell id [])) → fr.roots[k₂]? = some (some (.cell id [])) → k₁ = k₂
  /-- A root of a root provider (the contract's `Evm` object): located at a plain reference (`plainRef`), which a
      borrow reaches with no codec call and no lane copy. -/
  rootProvs : ∀ (k : Nat) (info : RootInfo) (bd : ProviderBinding), b.roots[k]? = some info →
    info.kind = .provider bd → bd.source = .rootProvider → ∃ ref, fr.roots[k]? = some (some ref) ∧ plainRef ref = true
  /-- Every U parameter holding a root holds a 256-bit word below `2 ^ 256`. -/
  paramsLt : ∀ k p ad, r.root k = some (.param p) → env[p]? = some (.int 256 ad) → ad < 2 ^ 256

/-! ## The interface -/

section Interface

variable {G G' : W} {s s' : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
  {x : SlotAbs} {env env' : HEnv}

/-- The roots `RootsInv` relates keep their location through a definition. -/
theorem RootsInv.roots_setVal {v : ValueId} {y : Value} (h : RootsInv G s base P b r fr x env) (hb : fr.body = b) :
    (∀ k info p, b.roots[k]? = some info → r.root k = some (.param p) → ∀ ref, fr.roots[k]? = some (some ref) →
      (fr.setVal v y).roots[k]? = some (some ref)) ∧
    (∀ k, ssaSlot b r k = true → ∀ ref, fr.roots[k]? = some ref → (fr.setVal v y).roots[k]? = some ref) := by
  refine ⟨fun k info p hi hr ref href => ?_, fun k hk ref href => ?_⟩
  · obtain ⟨bd, ref, hkind, -, -⟩ := h.params k info p hi hr
    rcases hkind with ⟨bd', -, hk'⟩ | ⟨-, hsr⟩
    · exact setVal_roots_kept href (hb ▸ hi) fun src => by rw [hk']; exact ⟨nofun, nofun⟩
    · exact setVal_roots_kept href (hb ▸ hi) (slotRoot_kept hsr)
  · obtain ⟨-, info, hi, hsr⟩ := ssaSlot_kind hk
    exact setVal_roots_kept href (hb ▸ hi) (slotRoot_kept hsr)

/-- `RootsInv` after a definition. -/
theorem RootsInv.setVal {v : ValueId} {y : Value} (h : RootsInv G s base P b r fr x env) (hb : fr.body = b) :
    RootsInv G s base P b r (fr.setVal v y) x env := by
  obtain ⟨hp, hs⟩ := h.roots_setVal (v := v) (y := y) hb
  refine ⟨fun k info p hi hr => ?_, fun k hk => ?_, fun k₁ k₂ id h₁ h₂ hr₁ hr₂ => ?_,
    fun k info bd hi hk hsrc => ?_, h.paramsLt⟩
  · obtain ⟨bd, ref, hkind, hfr, hv⟩ := h.params k info p hi hr
    exact ⟨bd, ref, hkind, fun hprov => hp k info p hi hr ref (hfr hprov), hv⟩
  · obtain ⟨id, hfr, hrest⟩ := h.slots k hk
    exact ⟨id, hs k hk _ hfr, hrest⟩
  · obtain ⟨id₁, hf₁, -⟩ := h.slots k₁ h₁
    obtain ⟨id₂, hf₂, -⟩ := h.slots k₂ h₂
    rw [hs k₁ h₁ _ hf₁] at hr₁
    rw [hs k₂ h₂ _ hf₂] at hr₂
    cases hr₁
    cases hr₂
    exact h.distinct k₁ k₂ id h₁ h₂ hf₁ hf₂
  · obtain ⟨ref, hfr, hpl⟩ := h.rootProvs k info bd hi hk hsrc
    exact ⟨ref, setVal_roots_kept hfr (hb ▸ hi) fun src => by rw [hk]; exact ⟨nofun, nofun⟩, hpl⟩

/-- `RootsInv` at the next statement. -/
theorem RootsInv.succ (h : RootsInv G s base P b r fr x env) : RootsInv G s base P b r fr.succ x env :=
  ⟨h.params, h.slots, h.distinct, h.rootProvs, h.paramsLt⟩

/-- `RootsInv` reads only the U values `rootVars` names. -/
theorem RootsInv.agree (h : RootsInv G s base P b r fr x env) (hag : ∀ j ∈ rootVars r x, env'[j]? = env[j]?) :
    RootsInv G s base P b r fr x env' := by
  refine ⟨fun k info p hi hr => ?_, fun k hk => ?_, h.distinct, h.rootProvs,
    fun k p ad hr he => h.paramsLt k p ad hr (by rwa [← hag p (param_mem_rootVars hr)])⟩
  · obtain ⟨bd, ref, hkind, hfr, hv⟩ := h.params k info p hi hr
    exact ⟨bd, ref, hkind, hfr, fun hprov => by rw [hag p (param_mem_rootVars hr)]; exact hv hprov⟩
  · obtain ⟨id, hfr, hb, hid, hv⟩ := h.slots k hk
    refine ⟨id, hfr, hb, hid, fun o c ho => ?_⟩
    obtain ⟨hc, y, hy, hr⟩ := hv o c ho
    refine ⟨hc, y, hy, ?_⟩
    cases o with
    | var j => simpa [evalOp, hag j (slot_mem_rootVars ho)] using hr
    | imm => exact hr

/-- `RootsInv` in a larger ghost world and in cells that keep the old ones (after a call). -/
theorem RootsInv.mono (h : RootsInv G s base P b r fr x env) (hW : G ≤ G') (hk : CellsKeep s.cells.size s s') :
    RootsInv G' s' base P b r fr x env := by
  refine ⟨fun k info p hi hr => ?_, fun k hsl => ?_, h.distinct, h.rootProvs, h.paramsLt⟩
  · obtain ⟨bd, ref, hkind, hfr, hv⟩ := h.params k info p hi hr
    exact ⟨bd, ref, hkind, hfr, fun hprov => ValRel.mono hW hk _ (hv hprov)⟩
  · obtain ⟨id, hfr, hb, hid, hv⟩ := h.slots k hsl
    refine ⟨id, hfr, hb, Nat.lt_of_lt_of_le hid hk.1, fun o c ho => ?_⟩
    obtain ⟨hc, y, hy, hr⟩ := hv o c ho
    exact ⟨hc, y, by rw [hk.2 id hid]; exact hy, ValRel.mono hW hk _ hr⟩

/-- A root the plan holds in a U parameter: located, where the parameter holds it as a whole-slot place in the root's
    space. -/
theorem RootsInv.param {k p : Nat} {info : RootInfo} (h : RootsInv G s base P b r fr x env)
    (hk : b.roots[k]? = some info) (hr : r.root k = some (.param p))
    (hp : ∃ bd, info.kind = .provider bd) :
    ∃ ref, fr.roots[k]? = some (some ref) ∧ ValRel G s (.stateRef info.space) (.ref ref) env[p]? := by
  obtain ⟨_, ref, -, hfr, hv⟩ := h.params k info p hk hr
  exact ⟨ref, hfr hp, hv hp⟩

end Interface

end Fe.Link2
