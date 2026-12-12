import Fe.Sonatina.Cfg.CollapseCheck
import Fe.Sonatina.Cfg.Tunnel
import Fe.Sonatina.Cfg.DefinedH

/-!
# A branch whose targets are one block is a jump (`s3/adce3`)

`CfgCleanup` and `AdceSolver::run_dce` retarget the edges into the blocks they remove, and `rewrite_edges_to_block`
makes a `br` or `br_table` a `jump` when every target has become the same block (`adce.rs` `modify_branch`
to `replace_succ_allow_existing_pred`; review 68 §3B).  `Cfg/Tunnel.lean` does not accept that: its terminator
relation is slot by slot.  `checkFunc g c` is the check of the collapse alone: `c` is `g` with some terminators
replaced by a `jump`, and nothing else (the same name, parameters, block ids, phis and statements).  A terminator
of `c` is `g`'s or `jump x` for the `x` that

* `br cnd nz z`: both targets reach, and
* `br_table s (some d₀) cases`: the default and every case's target reach,

where a target `d` of the block `q` **reaches** `x` if `d = x`, or `d` is a block of `g` with no phi and no
statement that jumps to a block that reaches `x` (a chain of empty blocks, `Collapse.chaseEnd`), and, when the
chain has a block, `x`'s phis take the same operand from `q` as from the last block of the chain
(`phisAgree`: `x` is entered from `q` in `c` and from that block in `g`).

**What the input must do.**  `g` evaluates the condition, or the scrutinee and every case key, and `c` does not,
so none may be stuck there: each is an immediate, or a value the block itself defines once (a phi or a
statement, `Collapse.localOp`) at a value type.  The block's run binds it to a value that fits its declared
type (`bindVals`), which is a scalar, so H's `br` and `br_table` go to a target whatever the value is.  A
condition defined elsewhere (a parameter, a dominating block) is refused: it would need `hPre`'s definedness,
and every collapsed branch of corpus v18 (55 of 55) has an immediate or a local operand.

**The phis.**  A target that is `x` itself needs no check: `x` is entered from `q` in both.  A target that
reaches `x` through empty blocks makes `g` enter `x` from the last of them and `c` from `q`, so `x`'s phis must
take the same operand from both (`phisAgree q last`): `x` has no phi, or `q` is a predecessor of `x` as well,
with the same operand as the empty block gives.  This is what the compiler does too: `modify_branch`
(`adce.rs`, review 68 §3B) retargets an edge into a dead block to its nearest living post-dominator `p` only
if `p` has no phi left (`safe_no_phi`) or the block already branches to `p` (`safe_succ`), and `rewrite_edges_to_block`
then makes the branch a `jump` when every target is `p`; otherwise it falls back to `remove_succ`
(`cfg_edit.rs`, review 67 §3), which deletes the edge, may change the terminator's kind and arity and
simplifies trivial phis.  `remove_succ` is not checked (it occurs 0 times in corpus v18 at `-O0`, review 68);
a collapse that needs a phi of `x` to gain an entry for `q` is refused.

The relation is `Rel.eq` (`Collapse.collapse_funcSim`): equal environments, states and outcomes.
-/

namespace Fe.Sonatina.Cfg.Collapse

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-! ## What an accepted pair is -/

structure Spec (g c : HFunc) : Prop where
  params : c.params = g.params
  blocks : List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
    termOk g b b'.term = true) c.blocks g.blocks

theorem checkFunc_spec {g c : HFunc} (h : checkFunc g c = true) : Spec g c := by
  simp only [checkFunc, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨-, hparams⟩, hlen⟩, hall⟩ := h
  refine ⟨hparams, ?_⟩
  rw [List.forall₂_iff_zip]
  refine ⟨hlen, fun {b' b} hm => ?_⟩
  have hb := hall (b', b) hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, termOkM_eq] at hb
  obtain ⟨⟨⟨hid, hphis⟩, hbody⟩, hterm⟩ := hb
  exact ⟨hid, hphis, hbody, hterm⟩

theorem blocks_find {g : HFunc} {id : Nat} :
    ∀ {l' l : List HBlock}, List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧
        b'.body = b.body ∧ termOk g b b'.term = true) l' l → ∀ {b' : HBlock},
      l'.find? (hSyn.bid · == id) = some b' →
      ∃ b, l.find? (hSyn.bid · == id) = some b ∧ b'.phis = b.phis ∧ b'.body = b.body ∧
        termOk g b b'.term = true
  | _, _, .nil, _, hb => by cases hb
  | a' :: _, a :: _, .cons hr hl, b', hb => by
    simp only [List.find?_cons] at hb ⊢
    have hid : (hSyn.bid a' == id) = (hSyn.bid a == id) := by
      simp only [hSyn]; rw [hr.1]
    rw [hid] at hb
    cases hh : (hSyn.bid a == id) with
    | true => rw [hh] at hb; cases hb; exact ⟨a, rfl, hr.2⟩
    | false => rw [hh] at hb; exact blocks_find hl hb

theorem blocks_head {g : HFunc} :
    ∀ {l' l : List HBlock}, List.Forall₂ (fun b' b => b'.id = b.id ∧ b'.phis = b.phis ∧
        b'.body = b.body ∧ termOk g b b'.term = true) l' l → ∀ {b' : HBlock},
      l'.head? = some b' → ∃ b, l.head? = some b ∧ b'.id = b.id
  | _, _, .nil, _, h => by cases h
  | _ :: _, b :: _, .cons hr _, _, h => by cases h; exact ⟨b, rfl, hr.1⟩

end Fe.Sonatina.Cfg.Collapse
