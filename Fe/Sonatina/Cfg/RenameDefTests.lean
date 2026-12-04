import Fe.Sonatina.Cfg.RenameDef
import Fe.Sonatina.H.Parse

/-!
# Tests of renaming one defined id (`Cfg/RenameDef.lean`, `s3/licm`)

`renameOkB v' v f g` on hand-written functions in the IR text syntax: a function `f₀` of four blocks
with a phi at the join and a call, and the texts `rn a b f₀` that name the value `a` as `b` (whole
tokens only).  A text that does not parse is a failed test (`read` is an `Except`), and the shapes
of the texts are guarded, so no test passes on two empty functions.

Accepted: the renamed pair, for a statement's result (read by statements), a phi (read by a call), a
parameter, a use in a terminator (`return`, `br`), a use in a phi, a call's result; an id the
function does not name.

Refused: the target already an id of the function (a statement's result, a parameter, a phi's
operand); a use left unrenamed (in a statement, a terminator, a phi, a call); a definition left
unrenamed (a statement's result, a phi, a parameter); another id renamed too; the wrong target or
source; a swap; the input unchanged.

Also `renameAll` against the renamings one after the other, and the composition of the hop with a
`Rel.eqSub` hop on each side.
-/

namespace Fe.Sonatina.Cfg.RenameDef.Tests

open Ethereum Fe.Sonatina Fe.Sonatina.H

def hdr : String := "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x0\n"

/-- The first function of a module text; a parse error, or a module with no function, is an error. -/
def read (fn : String) : Except String HFunc :=
  match H.Parse.parseModule (hdr ++ fn) with
  | .ok m => match m.funcs.head? with
    | some f => .ok f
    | none => .error "no function"
  | .error e => .error e

/-- The text with the value `a` named `b`, whole tokens only (`v1` in `v1.i256`, not in `v10`). -/
def rn (a b : Nat) (text : String) : String :=
  let fix (tok : String) : String := if tok == s!"v{a}" then s!"v{b}" else tok
  let (out, tok) := text.foldl (fun (out, tok) ch =>
    if ch.isAlphanum then (out, tok.push ch) else ((out ++ fix tok).push ch, "")) ("", "")
  out ++ fix tok

/-- `renameOkB v' v` of the two texts; a text that does not parse is an error. -/
def check (v' v : Nat) (f g : String) : Except String Bool := do
  return renameOkB v' v (← read f) (← read g)

def accepts (v' v : Nat) (f g : String) : Bool :=
  match check v' v f g with
  | .ok true => true
  | r => dbgTrace s!"expected acceptance, got {repr r}" fun _ => false

def refuses (v' v : Nat) (f g : String) : Bool :=
  match check v' v f g with
  | .ok false => true
  | r => dbgTrace s!"expected a refusal, got {repr r}" fun _ => false

/-- A function of four blocks, a phi at the join, a call, and every kind of place an id is named:
    `v0` a parameter, `v1` a statement's result read by statements, `v2` read by a `br`, `v3` read by
    a phi, `v5` a phi read by a call, `v6` a call's result, `v7` read by the `return`. -/
def f₀ : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i1 = eq v1 0.i256;
        br v2 block1 block2;

    block1:
        v3.i256 = add v1 2.i256;
        jump block3;

    block2:
        v4.i256 = add v1 3.i256;
        jump block3;

    block3:
        v5.i256 = phi (v3 block1) (v4 block2);
        v6.i256 = call %f v5;
        v7.i256 = add v6 v1;
        return v7;
}
"

/-- `f₀` with `v5`, the phi, written out as `v21`: the text `rn` makes, by hand. -/
def f₀Phi : String := "
func private %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i1 = eq v1 0.i256;
        br v2 block1 block2;

    block1:
        v3.i256 = add v1 2.i256;
        jump block3;

    block2:
        v4.i256 = add v1 3.i256;
        jump block3;

    block3:
        v21.i256 = phi (v3 block1) (v4 block2);
        v6.i256 = call %f v21;
        v7.i256 = add v6 v1;
        return v7;
}
"

/-! ## The texts are what they say -/

#guard (read f₀).toOption.map (fun f => f.blocks.length) == some 4
#guard (read f₀).toOption.map (fun f => f.params.length) == some 1
#guard (read f₀).toOption.map (fun f => f.ids.contains 20) == some false
#guard rn 5 21 f₀ == f₀Phi
#guard (read (rn 1 20 f₀)).toOption.map (fun f => f.ids.contains 20 && !f.ids.contains 1) == some true
#guard (read (rn 1 20 f₀)).toOption != (read f₀).toOption
-- the renaming of the definition does what the hand-written text does
#guard (read f₀).toOption.map (renameFunc 5 21) == (read f₀Phi).toOption
-- `renameFunc` renames one id and no other, also where the target is an id of the function (which the check refuses)
#guard (read f₀).toOption.map (renameFunc 3 4) == (read (rn 3 4 f₀)).toOption

/-! ## Accepted -/

-- a statement's result, with its uses in statements, a `br`'s sibling statement and a call's result use
#guard accepts 1 20 f₀ (rn 1 20 f₀)
-- a phi, read by a call
#guard accepts 5 21 f₀ f₀Phi
-- a parameter
#guard accepts 0 22 f₀ (rn 0 22 f₀)
-- a use in a terminator: `return`, then `br`
#guard accepts 7 23 f₀ (rn 7 23 f₀)
#guard accepts 2 24 f₀ (rn 2 24 f₀)
-- a use in a phi
#guard accepts 3 25 f₀ (rn 3 25 f₀)
-- a call's result and the call's argument
#guard accepts 6 26 f₀ (rn 6 26 f₀)
-- an id the function does not name: nothing changes
#guard accepts 50 20 f₀ f₀

/-! ## Refused -/

-- the target already used: a statement's result, a parameter, a phi's operand
#guard refuses 3 4 f₀ (rn 3 4 f₀)
#guard refuses 1 0 f₀ (rn 1 0 f₀)
#guard refuses 4 3 f₀ (rn 4 3 f₀)
-- a use left unrenamed: in a statement, in a terminator, in a phi, in a call
#guard refuses 1 20 f₀ ((rn 1 20 f₀).replace "add v20 2.i256" "add v1 2.i256")
#guard refuses 7 23 f₀ ((rn 7 23 f₀).replace "return v23" "return v7")
#guard refuses 3 25 f₀ ((rn 3 25 f₀).replace "phi (v25 block1)" "phi (v3 block1)")
#guard refuses 5 21 f₀ (f₀Phi.replace "call %f v21" "call %f v5")
-- a def left unrenamed: a statement's result, a phi, a parameter
#guard refuses 1 20 f₀ ((rn 1 20 f₀).replace "v20.i256 = add v0 1.i256" "v1.i256 = add v0 1.i256")
#guard refuses 5 21 f₀ (f₀Phi.replace "v21.i256 = phi" "v5.i256 = phi")
#guard refuses 0 22 f₀ ((rn 0 22 f₀).replace "(v22.i256)" "(v0.i256)")
-- another id renamed too
#guard refuses 1 20 f₀ (rn 2 30 (rn 1 20 f₀))
#guard refuses 1 20 f₀ (rn 6 30 (rn 1 20 f₀))
-- the wrong target, the wrong source
#guard refuses 1 21 f₀ (rn 1 20 f₀)
#guard refuses 2 20 f₀ (rn 1 20 f₀)
-- a swap, either way
#guard refuses 1 2 f₀ (rn 99 2 (rn 2 1 (rn 1 99 f₀)))
#guard refuses 2 1 f₀ (rn 99 2 (rn 2 1 (rn 1 99 f₀)))
-- the input unchanged where a renaming is asked
#guard refuses 1 20 f₀ f₀

/-! ## Renaming a list of pairs -/

#guard (read f₀).toOption.map (renameAll [(1, 20), (5, 21), (0, 22)]) ==
  (read (rn 0 22 (rn 5 21 (rn 1 20 f₀)))).toOption
#guard (read f₀).toOption.map (renameAll []) == (read f₀).toOption

/-! ## Composition

A renaming hop composes with the hops of the other steps, which are `FuncSim`s at `Rel.eqSub`
(`BranchPrune.checkFunc_sound`'s): `FuncSim.trans_eqWith` at `Rel.subEnv`, the renaming's hop between
them.  `FuncSim` does not mention its environment relation, so nothing else is needed. -/

example (c : H.Ctx) (I : ExecutionEnv) {f g h f' : HFunc} {v' v : Nat}
    (s₁ : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) g f) (hok : renameOkB v' v g h = true)
    (s₂ : FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' h) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f :=
  FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I))
    (E₃ := Rel.subEnv (HLang c I)) s₂ (FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I))
      (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I)) (renameOkB_sound hok c I) s₁)

end Fe.Sonatina.Cfg.RenameDef.Tests
