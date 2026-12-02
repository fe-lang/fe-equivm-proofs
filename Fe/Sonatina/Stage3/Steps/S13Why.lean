import Fe.Sonatina.Stage3.Steps.Pre
import Fe.Sonatina.Stage3.Steps.S13

/-!
# Why `S13.check` rejects (a diagnostic)

`S13.secWhy S S'` is `none` exactly when `S13.secCheck S S'` holds (`S13.Tests` tests that it
agrees with it), and otherwise the first reason it fails, as a category and a detail, following
`secCheck` and the generic `Cfg.checkEdgeSplit`.  `Pre.why r h` is `none` exactly when
`Pre.check r h` holds, and otherwise the first of the four early passes whose checker refuses, with
the section and the function it lists first; for `keccak_words` the function is the first pair
`S11a.whyFunc` refuses, with the reason it gives (`Pre.whyKeccakWords`).  Nothing here is proved or
used by a theorem: the tests and the corpus counts (`scripts/S13Count.lean`,
`scripts/PreCount.lean`) print it.
-/

namespace Fe.Sonatina.Stage3.Place.S13

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Why `checkEdgeSplitH f f'` fails at the block `b'` of `f'`, as a category and a detail. -/
def whyBlock (X : ESCtx HBlock) (b' : HBlock) : Option (String × String) :=
  match X.B.find? b'.id with
  | some b =>
    if !decide (b'.body = b.body) then some ("statements differ", s!"block{b'.id}")
    else if !X.phisOk b'.phis b.phis then some ("phis differ", s!"block{b'.id}")
    else if !hSyn.termRel (X.tgt hSyn b.id) b'.term b.term then
      some ("terminator differs", s!"block{b'.id}")
    else none
  | none =>
    if !b'.phis.isEmpty || !b'.body.isEmpty then
      some ("new block has phis or statements", s!"block{b'.id}")
    else if !hSyn.jumpTo b'.term (X.split hSyn b'.id) then
      some ("new block is not a jump to an input block", s!"block{b'.id}")
    else if !(X.predOf b'.id).any X.orig then
      some ("new block has no one input predecessor", s!"block{b'.id}")
    else none

/-- Why `checkEdgeSplitH f f'` fails, as a category and a detail: the new blocks first, then the
    input's. -/
def whyFunc (f f' : HFunc) : Option (String × String) :=
  if f'.name != f.name then some ("function name", f'.name)
  else if !decide (f'.params = f.params) then some ("parameters differ", f'.name)
  else match f.blocks.head?, f'.blocks.head? with
    | some e, some e' =>
      if e.id != e'.id then some ("entry block differs", s!"block{e.id} and block{e'.id}")
      else
        let X := ESCtx.of hSyn f f'
        let (old, new) := f'.blocks.partition (X.orig ·.id)
        (new ++ old).findSome? (whyBlock X)
    | _, _ => some ("no blocks", f'.name)

/-- Why `secCheck S S'` fails, as a category and a detail, with the function's name in the
    detail. -/
def secWhy (S S' : HSection) : Option (String × String) :=
  if S'.entry != S.entry then some ("entry", S'.entry)
  else if S'.symbols != S.symbols then some ("symbols", "")
  else if S'.module.structs != S.module.structs then some ("struct types", "")
  else if S'.module.fixedLimit != S.module.fixedLimit then some ("fixed limit", "")
  else if S'.module.globals != S.module.globals then some ("globals", "")
  else S'.module.funcs.findSome? fun f' => match S.module.func? f'.name with
    | none => some ("function not in the input", f'.name)
    | some f =>
      if decide (f' = f) then none
      else (whyFunc f f').map fun (cat, d) => (cat, s!"{f'.name} {d}")

/-- Why `check h h'` fails: the section and the reason. -/
def why (h h' : H.Object) : Option (String × String × String) :=
  ((secWhy h.init h'.init).map fun (c, d) => ("init", c, d)) <|>
    ((secWhy h.runtime h'.runtime).map fun (c, d) => ("runtime", c, d))

end Fe.Sonatina.Stage3.Place.S13

namespace Fe.Sonatina.Stage3.Place.Pre

open Fe.Sonatina.H

/-- Why `S11a.secCheck S S'` fails, following it: the section field that differs, or the first
    pair of functions `S11a.whyFunc` refuses, as the function's name and its reason. -/
def whyKeccakSec (S S' : HSection) : Option String :=
  if S'.entry != S.entry then some "entry"
  else if S'.symbols != S.symbols then some "symbols"
  else if S'.module.structs != S.module.structs then some "struct types"
  else if S'.module.fixedLimit != S.module.fixedLimit then some "fixed limit"
  else if S'.module.globals != S.module.globals then some "globals"
  else if S'.module.funcs.map (·.name) != S.module.funcs.map (·.name) then
    some "function names or their order"
  else (S.module.funcs.zip S'.module.funcs).findSome? fun (f, f') =>
    if decide (f' = f) then none else (S11a.whyFunc f f').map fun d => s!"{f'.name}: {d}"

/-- Why `checkKeccakWords h c` fails: the section and the reason `S11a` gives (`none` for a step
    that changed nothing). -/
def whyKeccakWords (h : H.Object) (c : Changed) : Option (String × String) :=
  if c.isEmpty then none
  else
    let b := c.before h
    ((whyKeccakSec b.init h.init).map fun d => ("init", d)) <|>
      ((whyKeccakSec b.runtime h.runtime).map fun d => ("runtime", d))

/-- Why `check r h` fails: the first pass whose checker refuses, as its name, then the section and
    the name of the first function it lists (empty if it lists none); for `keccak_words`, the
    function and the reason `S11a` gives. -/
def why (r : Rec) (h : H.Object) : Option (String × String × String) :=
  let h₃ := r.unitErasure.before h
  let h₂ := r.promoteMallocs.before h₃
  let h₁ := r.keccakWords.before h₂
  let refused (pass : String) (ok : Bool) (c : Changed) : Option (String × String × String) :=
    if ok then none
    else some (((c.init.head?.map fun f => (pass, "init", f.name)) <|>
      (c.runtime.head?.map fun f => (pass, "runtime", f.name))).getD (pass, "", ""))
  refused "fold_fresh" (checkFoldFresh h₁ r.foldFresh) r.foldFresh <|>
    ((whyKeccakWords h₂ r.keccakWords).map fun (sec, d) => ("keccak_words", sec, d)) <|>
    refused "promote_mallocs" (checkPromoteMallocs h₃ r.promoteMallocs) r.promoteMallocs <|>
    refused "unit_erasure" (checkUnitErasure h r.unitErasure) r.unitErasure

end Fe.Sonatina.Stage3.Place.Pre
