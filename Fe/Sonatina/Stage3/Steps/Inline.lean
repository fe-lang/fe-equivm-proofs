import Fe.Sonatina.Stage3.Steps.InlineCheck
import Fe.Sonatina.Stage3.Steps.Group

/-!
# The inliner's checker: the caller after a site, computed (`s4/inline`)

The module optimizer's `inline` pass inlines call sites one after another, each into the module as the sites before it
left it (the callee is the module's function at that point, which an earlier site may have changed).  The record of the
pass (sidecar version 16) lists, per site, the witness the compiler's rebuild rule needs (`OptFacts.InlineSite`): where
the call is, how the callee's blocks and values are renamed in their copy, the block that takes the rest of the call's
block, the callee's returning blocks and what each result of the call stands for.  The checker does not compare a given
caller after the site with anything: it computes it from the witness (`full`), and replays the sites in order on the
module before the pass (`replay`); the functions the pass lists must then be, by name, those of the replayed module
(`secOk`).

`full f g s` is the rebuild rule (`s4/modsteps/HANDOFF-RUST.md`, "The format") on `HFunc`, for a site of shape `full`:

1. the call's block `b` keeps its phis and the statements before the call, then jumps to the copy of the callee's entry;
2. after `b` come the copies of the callee's blocks, in the order of the witness: each block with its phi results and
   statement results renamed (`VALUES`), its block references renamed (`BLOCKS`), each parameter read as the call's
   argument, and a `return` made a jump to the continuation block `C`;
3. after the copies comes `C`: with two or more returning blocks, a phi per result of the call (last result first) over
   the returned operands; then the statements after the call and `b`'s terminator; the blocks that followed `b` follow
   `C`;
4. in the phis of `C`'s successors, the incoming block `b` becomes `C`;
5. a callee that never returns (no `CONT`): `C` and the blocks only it reaches are deleted, with the phi operands they
   gave to reachable blocks;
6. every reference to a result of the call is replaced by what it stands for (with a `CONT`): a copied value, a phi of
   `C`, or (a stable result) the argument or immediate the callee returns.

What it tests (the side conditions of `s4/inline/DESIGN.md` §3.5, with S11 of `HANDOFF.md`): the statement is a call of
the callee (S1); the caller and the callee are in strict SSA form (`hPre`, S2 and S11: every argument is bound at the
call); the arguments match the parameters in number and type (S3, S4); the new ids are fresh, above every id the caller
mentions, and distinct (S5); each copied `return` returns as many operands as the call has results, of their types (S3,
S6), and a single return's results are the copies of its operands (S7); a result that stands for a value of the caller
(a stable result: the callee returns a parameter, read as the argument) names one in scope at the call (S9); no phi is left
trivial (S10).

A site of a simple shape (`remove`, `splice`, `splice_term`: a callee of one block, whose copy replaces the call) is
computed by its own rule (`simple`) and accepted if it is the full form of the same site (`fullOf`: the callee's block
and the continuation at spare ids) with those two blocks merged into the call's block (`checkMergeH`).
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.Early.Head Fe.Sonatina.Stage3.Place.Group
open OptFacts (IdRun InlineSite InlineShape)

/-- The section after the pass, `S`, from the functions the pass lists (`L`, as they stood before it), the ones the next
    `dead_func_elim` drops (`D`, as they stood before this pass) and the sites: no dropped name is in `S`; every site's
    caller is listed; the sites replayed on the section before the pass give a module whose function of each listed name
    `S` has is `S`'s. -/
def secWhy (S : HSection) (L D : List HFunc) (ss : List InlineSite) : Option String :=
  if !Prune.secCheck S D then some "a dropped function is still in the object after the pass" else
  match ss.find? fun s => !(L ++ D).any (nameEq ·.name s.caller) with
  | some s => some s!"the caller {s.caller} is not listed"
  | none =>
    match replay ((Prune.addFuncs S D).module.updateF L) [] 0 ss with
    | .error r => some r
    | .ok M => (L.find? fun f => !(S.module.funcN f.name).all fun f' => decide (M.funcN f.name = some f')).map
        fun f => s!"{f.name}: the replay does not give the function after the pass"

/-- `secWhy` has nothing to say. -/
def secOk (S : HSection) (L D : List HFunc) (ss : List InlineSite) : Bool := (secWhy S L D ss).isNone

/-- The pass's step: one `inline` step listing the callers (both sections alike), the dropped functions, no added one. -/
def stepWhy (h : H.Object) : Group.Step → Option (String × String)
  | .unread r => some ("", r)
  | .step ⟨[s], D, A⟩ =>
    if !A.isEmpty then some ("", "the pass adds a function")
    else if s.kind != "inline" then some ("", s!"a step of kind {s.kind}")
    else match secWhy h.runtime s.changed.runtime D.runtime s.facts.sites with
      | some r => some ("runtime", r)
      | none =>
        if decide (h.init.module = h.runtime.module) && decide (s.changed.init = s.changed.runtime) &&
            decide (D.init = D.runtime) then none
        else (secWhy h.init s.changed.init D.init s.facts.sites).map ("init", ·)
  | .step _ => some ("", "not one step")

end Fe.Sonatina.Stage3.Place.Inline
