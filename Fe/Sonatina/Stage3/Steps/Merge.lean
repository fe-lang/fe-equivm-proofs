import Fe.Sonatina.Stage3.Steps.PairStep

/-!
# Merging and removing blocks as a step (`s3/merge`)

`Cfg/MergeCheck.lean` checks one function pair: the output is the input with blocks merged into their
single predecessors and forwarding blocks (empty, perhaps with phis) removed, edges retargeted and phis
composed (`Cfg.checkMergeH`; its `FuncSim` at `Rel.eqSub` is `Cfg.mergeH_funcSim`).  This file is the step
in the shape of `Tunnel.checkUpdate` (through `PairStep`): the functions a pass lists, each as it was
before the pass, against the function of its name in the object after it.  `evm_legalize_cfg_cleanup` is
this at `-O0`.

- `secCheckUpdate S' pre`, `checkUpdate h' init runtime`, `checkUpdate_sound`,
  `checkUpdate_globalsRead`: as `Tunnel`'s.
- `whyFunc f f'`, `whyUpdate h' init runtime`: why a pair, or a step, is refused, as a category and a
  detail, for the tests and the corpus counts (nothing is proved about them; the tests check that they
  agree with the check).
-/

namespace Fe.Sonatina.Stage3.Place.Merge

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its merging and removal of
    blocks. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  PairStep.secCheckUpdateWith (fun _ => checkMergeH) S' pre

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  PairStep.checkUpdateWith (fun _ => checkMergeH) h' init runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' :=
  PairStep.secCheckUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ hc I => mergeH_funcSim hc _ I) h

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' :=
  PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ _ hc I => mergeH_funcSim hc _ I) he

/-- Putting functions back keeps the globals, struct types and symbols that `GlobalsRead` reads. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic :=
  PairStep.checkUpdateWith_globalsRead hr

/-! ## Why a pair is refused (a diagnostic) -/

/-- The forwarding blocks the chase from the block `d` goes through, why it does not end at a block the
    output has. -/
def whyChase (X : MCtx HBlock) : Nat → Nat → String
  | 0, d => s!"the removed blocks from block{d} do not end"
  | n + 1, d =>
    match X.B.find? d with
    | none => s!"block{d} is not a block of the input"
    | some rb =>
      if !rb.body.isEmpty then s!"the removed block{d} has statements"
      else match X.hop hSyn d with
        | some (_, d₂) => whyChase X n d₂
        | none => s!"the removed block{d} does not end in a jump"

/-- Why a slot of the block `q`, targeting `d'` in the output and `d` in the input, where the last block
    of the run `q` stands for is `l`, is refused. -/
def whySlot (X : MCtx HBlock) (q l d' d : Nat) : Option (String × String) :=
  if X.tgt hSyn q l d' d then none
  else match X.chase hSyn X.fuel l d with
    | none => some ("a removed block is not an empty jump", s!"block{q}: {whyChase X X.fuel d}")
    | some (t, last, hops) =>
      if t != d' then
        some ("a slot leads to another block", s!"block{q}: input block{d} reaches block{t}, output block{d'}")
      else match X.B'.find? t, X.B.find? t with
        | some tb', some tb =>
          if !phisAligned tb'.phis tb.phis then some ("phis differ", s!"block{t}")
          else if !phisAgreeR hSyn hops q last tb'.phis tb.phis then
            some ("phi operands differ on an edge", s!"block{t} from block{q} (block{last} in the input)")
          else some ("a phi of a removed block is not used", s!"on the edge into block{t} from block{q}")
        | _, _ => some ("phis differ", s!"block{t}")

/-- Why the output block `b'` is refused. -/
def whyBlock (X : MCtx HBlock) (b' : HBlock) : Option (String × String) :=
  match X.B.find? b'.id with
  | none => some ("block not in the input", s!"block{b'.id}")
  | some b =>
    match X.chain hSyn X.fuel b with
    | (ss, l) =>
      if !decide (b'.body = ss) then some ("statements differ", s!"block{b'.id}")
      else if !phisAligned b'.phis b.phis then some ("phis differ", s!"block{b'.id}")
      else if hSyn.termRel (X.tgt hSyn b'.id l.id) b'.term l.term then none
      else ((hSyn.succs b'.term).zip (hSyn.succs l.term)).findSome?
          (fun (d', d) => whySlot X b'.id l.id d' d) <|>
        some ("terminator differs", s!"block{b'.id}")

/-- Why `checkMergeH f f'` fails, as a category and a detail. -/
def whyFunc (f f' : HFunc) : Option (String × String) :=
  if f'.name != f.name then some ("function name", f'.name)
  else if !decide (f'.params = f.params) then some ("parameters differ", f'.name)
  else match f.blocks.head?, f'.blocks.head? with
    | some e, some e' =>
      if e.id != e'.id then some ("entry block differs", s!"block{e.id} and block{e'.id}")
      else
        let X := MCtx.of hSyn f f'
        ((f.blocks.find? fun rb => !removedFresh hSyn X f' rb).map fun rb =>
            ("a removed block's phis are not distinct or are defined in the output", s!"block{rb.id}")) <|>
          f'.blocks.findSome? (whyBlock X)
    | _, _ => some ("no blocks", f'.name)

/-- Why `secCheckUpdate S' pre` fails: the first function of `pre` that `S'` lacks, or whose pair
    `whyFunc` refuses, as the function's name and the reason. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else (whyFunc f f').map fun (cat, d) => s!"{f.name}: {cat} ({d})"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map fun d => ("init", d)) <|>
    ((whySec h'.runtime runtime).map fun d => ("runtime", d))

end Fe.Sonatina.Stage3.Place.Merge
