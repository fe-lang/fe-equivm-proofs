import Fe.Sonatina.Stage3.Steps.Mem
import Fe.Sonatina.Stage3.Steps.Pre
import Fe.Sonatina.Stage3.Steps.S13

/-!
# Why `S13.check` rejects (a diagnostic)

`S13.secWhy S S'` is `none` exactly when `S13.secCheck S S'` holds (`S13.Tests` tests that it
agrees with it), and otherwise the first reason it fails, as a category and a detail, following
`secCheck` and the generic `Cfg.checkEdgeSplit`.  `Pre.why r h` is `none` exactly when
`Pre.check r h` holds, and otherwise the first of the four early passes whose checker refuses, with
the section and the function it lists first; for `keccak_words` the function is the first pair
`S11a.whyFunc` refuses, with the reason it gives (`Pre.whyKeccakWords`), and for `promote_mallocs` the
first pair `S11b.whyFunc` refuses (`Pre.whyPromoteMallocs`).  `Mem.why m h₀` is the same
for the four steps of the memory legalization (`Mem.check m h₀`): the first step whose checker
refuses, `legalize_edge_split`, `mem_legalize` (the composite step: the rewrite and its statement
cleanup), `mem_cfg_cleanup` or `raw_memory_cleanup`, with the section and the first function it lists;
for `legalize_edge_split` the function is the first pair `S13.whyFunc` refuses, with the reason it gives
(`Mem.whyLegalizeEdgeSplit`), for `mem_legalize` the first pair `MemLeg.whyFunc` refuses, with the
reason it gives (`Mem.whyMemLegalize`), for `mem_cfg_cleanup` the first pair `Tunnel.whyFunc` refuses
(`Mem.whyMemCfgCleanup`).  Nothing here is proved or
used by a theorem: the tests and the corpus counts (`scripts/S13Count.lean`,
`scripts/PreCount.lean`, `scripts/MemCount.lean`) print it.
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

/-- Why `S11a.secCheckUpdate S' pre` fails, following it: the first function of `pre` that `S'` does
    not have, or whose pair `S11a.whyFunc` refuses, as the function's name and its reason. -/
def whyKeccakSec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none else (S11a.whyFunc f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkKeccakWords h c` fails: the section and the reason `S11a` gives. -/
def whyKeccakWords (h : H.Object) (c : Changed) : Option (String × String) :=
  ((whyKeccakSec h.init c.init).map fun d => ("init", d)) <|>
    ((whyKeccakSec h.runtime c.runtime).map fun d => ("runtime", d))

/-- Why `S11b.secCheckUpdate S' pre` fails, following it: the first function of `pre` that `S'` does
    not have, or whose pair `S11b.whyFunc` refuses, as the function's name and its reason. -/
def whyPromoteSec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none else (S11b.whyFunc f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkPromoteMallocs h c` fails: the section and the reason `S11b` gives. -/
def whyPromoteMallocs (h : H.Object) (c : Changed) : Option (String × String) :=
  ((whyPromoteSec h.init c.init).map fun d => ("init", d)) <|>
    ((whyPromoteSec h.runtime c.runtime).map fun d => ("runtime", d))

/-- A pass whose checker refused (`ok` is false): its name, then the section and the name of the first
    function it lists (empty if it lists none). -/
def whyChanged (pass : String) (ok : Bool) (c : Changed) : Option (String × String × String) :=
  if ok then none
  else some (((c.init.head?.map fun f => (pass, "init", f.name)) <|>
    (c.runtime.head?.map fun f => (pass, "runtime", f.name))).getD (pass, "", ""))

/-- Why `check r h` fails: the first pass whose checker refuses, as its name, then the section and
    the name of the first function it lists (empty if it lists none); for `keccak_words`, the
    function and the reason `S11a` gives. -/
def why (r : Rec) (h : H.Object) : Option (String × String × String) :=
  let h₃ := r.unitErasure.before h
  let h₂ := r.promoteMallocs.before h₃
  let h₁ := r.keccakWords.before h₂
  whyChanged "fold_fresh" (checkFoldFresh h₁ r.foldFresh) r.foldFresh <|>
    ((whyKeccakWords h₂ r.keccakWords).map fun (sec, d) => ("keccak_words", sec, d)) <|>
    ((whyPromoteMallocs h₃ r.promoteMallocs).map fun (sec, d) => ("promote_mallocs", sec, d)) <|>
    whyChanged "unit_erasure" (checkUnitErasure h r.unitErasure) r.unitErasure

end Fe.Sonatina.Stage3.Place.Pre

namespace Fe.Sonatina.Stage3.Place.Mem

open Fe.Sonatina.H

/-- Why `S13.secCheckUpdate S' pre` fails, following it: the first function of `pre` that `S'` does
    not have, or whose pair `S13.whyFunc` refuses, as the function's name and the category and the
    detail it gives. -/
def whyLegalizeEdgeSplitSec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else (S13.whyFunc f f').map fun (cat, d) => s!"{f.name}: {cat} ({d})"

/-- Why `checkLegalizeEdgeSplit h c` fails: the section and the reason `S13.whyFunc` gives. -/
def whyLegalizeEdgeSplit (h : H.Object) (c : Pre.Changed) : Option (String × String) :=
  ((whyLegalizeEdgeSplitSec h.init c.init).map fun d => ("init", d)) <|>
    ((whyLegalizeEdgeSplitSec h.runtime c.runtime).map fun d => ("runtime", d))

/-- Why `MemLegTunnel.secCheckUpdate S' pre` fails, following it: the first function of `pre` that `S'`
    does not have, or whose pair neither `MemLegTunnel.checkPair` accepts, as the function's name and
    the reason `MemLeg.whyFunc` gives. -/
def whyMemLegalizeSec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) || MemLegTunnel.checkPair S'.module.structs f f' then none
      else (MemLeg.whyFunc S'.module.structs f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkMemLegalize h c` fails: the section and the reason `MemLeg` gives. -/
def whyMemLegalize (h : H.Object) (c : Pre.Changed) : Option (String × String) :=
  ((whyMemLegalizeSec h.init c.init).map fun d => ("init", d)) <|>
    ((whyMemLegalizeSec h.runtime c.runtime).map fun d => ("runtime", d))

/-- Why `checkMemCfgCleanup h c` fails: the section and the reason `Tunnel.whyFunc` gives. -/
def whyMemCfgCleanup (h : H.Object) (c : Pre.Changed) : Option (String × String) :=
  Tunnel.whyUpdate h c.init c.runtime

/-- Why `check m h₀` fails: the first step whose checker refuses, as its name (`mem_legalize` is the
    composite step), then the section and the name of the first function it lists (for
    `legalize_edge_split`, `mem_legalize` and `mem_cfg_cleanup`, the first function whose pair
    `S13.whyFunc`, `MemLeg.whyFunc` or `Tunnel.whyFunc` refuses and its reason); for the raw cleanup the first pass of
    `Group.rawPasses` whose step is refused (`Group.why`). -/
def why (m : Rec) (h₀ : H.Object) : Option (String × String × String) :=
  let h₃ := Group.before m.rawMemoryCleanup h₀
  let h₂ := m.memCfgCleanup.before h₃
  let h₁ := m.memLegalize.before h₂
  ((whyLegalizeEdgeSplit h₁ m.legalizeEdgeSplit).map fun (sec, d) => ("legalize_edge_split", sec, d)) <|>
    ((whyMemLegalize h₂ m.memLegalize).map fun (sec, d) => ("mem_legalize", sec, d)) <|>
    ((whyMemCfgCleanup h₃ m.memCfgCleanup).map fun (sec, d) => ("mem_cfg_cleanup", sec, d)) <|>
    Group.why Group.rawPasses m.rawMemoryCleanup h₀

end Fe.Sonatina.Stage3.Place.Mem
