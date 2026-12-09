import Fe.Sonatina.Link2.SpecSteps

/-!
# The roots of a frame against U: the slot templates' part of the invariant (tip T4c2)

The invariant `Inv` (`Link2/Inv.lean`) relates a spec frame to the H environment between statements.  Its part for the
frame's roots is this file's, owned by the slot templates (`s4/link2/POC-PLAN.md` §3.4: C6, C8, C9, and the entry's
local slots and root inputs):

- `SlotAbs`: the checker's state for the roots between statements, beside the N values defined and the U values bound;
- `rootVars r x`: the U values the roots' relation reads;
- `RootsInv G s base P b r fr x env`: the roots of the frame `fr` of the body `b` against the H environment `env`,
  under the slot state `x`, in the cells `s`, the frame's own cells those from `base` on.

`Inv`, the templates of `Link2/Templates.lean` and `funcSim` use them only through the lemmas of the last section (the
interface the slot templates keep whatever they add): `RootsInv.setVal`, `RootsInv.succ`, `RootsInv.agree`,
`RootsInv.mono`, `RootsInv.param`.

Today: every root is a provider's, of a `uses` parameter or a contract field, located, and held by a U parameter as a
whole-slot place (A7); no slot state.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HEnv)

/-- The checker's state for the roots of a body between its statements: per promoted slot root, the U operand that
    holds its value there (C8; none today). -/
structure SlotAbs where
  slots : List (RootId × Fe.Sonatina.Operand) := []
  deriving Repr, DecidableEq, Inhabited

/-- The U values the roots' relation reads: the U parameters the plan holds roots in, the promoted slots' operands. -/
def rootVars (r : FnRec) (x : SlotAbs) : List Nat :=
  r.roots.filterMap (fun (_, src) => match src with
    | .param p => some p
    | _ => none) ++
  x.slots.filterMap fun (_, o) => match o with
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

/-- The roots of the frame `fr` of the body `b` against the H environment `env`, under the slot state `x`, in the cells
    `s`, the frame's own from `base` on: today every root a provider's, located, held by the U parameter the plan names
    as a whole-slot place in its root's space. -/
def RootsInv (G : W) (s : InterpState) (_base : Nat) (_P : Program) (b : Body) (r : FnRec) (fr : Frame)
    (_x : SlotAbs) (env : HEnv) : Prop :=
  ∀ k info, b.roots[k]? = some info →
    ∃ bd p ref, info.kind = .provider bd ∧ r.root k = some (.param p) ∧ fr.roots[k]? = some (some ref) ∧
      ValRel G s (.stateRef info.space) (.ref ref) env[p]?

/-! ## The interface -/

section Interface

variable {G G' : W} {s s' : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
  {x : SlotAbs} {env env' : HEnv}

/-- `RootsInv` after a definition. -/
theorem RootsInv.setVal {v : ValueId} {y : Value} (h : RootsInv G s base P b r fr x env) (hb : fr.body = b) :
    RootsInv G s base P b r (fr.setVal v y) x env := by
  intro k info hk
  obtain ⟨bd, p, ref, hkind, hr, hfr, hv⟩ := h k info hk
  exact ⟨bd, p, ref, hkind, hr, setVal_roots_keep hfr (hb ▸ hk) hkind, hv⟩

/-- `RootsInv` at the next statement. -/
theorem RootsInv.succ (h : RootsInv G s base P b r fr x env) : RootsInv G s base P b r fr.succ x env := h

/-- `RootsInv` reads only the U values `rootVars` names. -/
theorem RootsInv.agree (h : RootsInv G s base P b r fr x env) (hag : ∀ j ∈ rootVars r x, env'[j]? = env[j]?) :
    RootsInv G s base P b r fr x env' := by
  intro k info hk
  obtain ⟨bd, p, ref, hkind, hr, hfr, hv⟩ := h k info hk
  exact ⟨bd, p, ref, hkind, hr, hfr, by rw [hag p (param_mem_rootVars hr)]; exact hv⟩

/-- `RootsInv` in a larger ghost world and in cells that keep the old ones (after a call). -/
theorem RootsInv.mono (h : RootsInv G s base P b r fr x env) (hW : G ≤ G') (hk : CellsKeep s.cells.size s s') :
    RootsInv G' s' base P b r fr x env := by
  intro k info hki
  obtain ⟨bd, p, ref, hkind, hr, hfr, hv⟩ := h k info hki
  exact ⟨bd, p, ref, hkind, hr, hfr, ValRel.mono hW hk _ hv⟩

/-- A root the plan holds in a U parameter: located, where the parameter holds it as a whole-slot place in the root's
    space. -/
theorem RootsInv.param {k p : Nat} {info : RootInfo} (h : RootsInv G s base P b r fr x env)
    (hk : b.roots[k]? = some info) (hr : r.root k = some (.param p)) :
    ∃ ref, fr.roots[k]? = some (some ref) ∧ ValRel G s (.stateRef info.space) (.ref ref) env[p]? := by
  obtain ⟨bd, p', ref, -, hr', hfr, hv⟩ := h k info hk
  rw [hr] at hr'
  cases hr'
  exact ⟨ref, hfr, hv⟩

end Interface

end Fe.Link2
