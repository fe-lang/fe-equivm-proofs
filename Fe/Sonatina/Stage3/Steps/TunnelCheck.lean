import Fe.Sonatina.Cfg.TunnelCheck
import Fe.Sonatina.Stage3.Steps.PipeData

/-!
# Tunnel step checker definitions

Pure checker definitions split from `Fe/Sonatina/Stage3/Steps/Tunnel.lean` so `MemCheck`
and `MemLegTunnelCheck` run without importing `Cfg.Tunnel` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Tunnel

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is its removal of empty
    blocks. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkTunnelH f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

/-- The empty blocks the chase from the block `q` to `d` goes through, why it does not end at a block
    the output has. -/
def whyChase (X : TCtx HBlock) : Nat → Nat → String
  | 0, d => s!"the empty blocks from block{d} do not end"
  | n + 1, d =>
    match X.B.find? d with
    | none => s!"block{d} is not a block of the input"
    | some rb =>
      if !(rb.phis.isEmpty) then s!"the removed block{d} has phis"
      else if !(rb.body.isEmpty) then s!"the removed block{d} has statements"
      else match X.tunnel hSyn d with
        | some d₂ => whyChase X n d₂
        | none => s!"the removed block{d} does not end in a jump"

/-- Why a slot of the block `q`, targeting `d'` in the output and `d` in the input, is refused. -/
def whySlot (X : TCtx HBlock) (q d' d : Nat) : Option (String × String) :=
  if X.tgt hSyn q d' d then none
  else match X.chase hSyn X.fuel q d with
    | none => some ("a removed block is not an empty jump", s!"block{q}: {whyChase X X.fuel d}")
    | some (t, last) =>
      if t != d' then
        some ("a slot leads to another block", s!"block{q}: input block{d} reaches block{t}, output block{d'}")
      else some ("phi operands differ on an edge", s!"block{t} from block{q} (block{last} in the input)")

/-- Why the output block `b'` is refused. -/
def whyBlock (X : TCtx HBlock) (b' : HBlock) : Option (String × String) :=
  match X.B.find? b'.id with
  | none => some ("block not in the input", s!"block{b'.id}")
  | some b =>
    if !decide (b'.body = b.body) then some ("statements differ", s!"block{b'.id}")
    else if !phisAligned b'.phis b.phis then some ("phis differ", s!"block{b'.id}")
    else if hSyn.termRel (X.tgt hSyn b'.id) b'.term b.term then none
    else ((hSyn.succs b'.term).zip (hSyn.succs b.term)).findSome? (fun (d', d) => whySlot X b'.id d' d) <|>
      some ("terminator differs", s!"block{b'.id}")

/-- Why `checkTunnelH f f'` fails, as a category and a detail. -/
def whyFunc (f f' : HFunc) : Option (String × String) :=
  if f'.name != f.name then some ("function name", f'.name)
  else if !decide (f'.params = f.params) then some ("parameters differ", f'.name)
  else match f.blocks.head?, f'.blocks.head? with
    | some e, some e' =>
      if e.id != e'.id then some ("entry block differs", s!"block{e.id} and block{e'.id}")
      else f'.blocks.findSome? (whyBlock (TCtx.of hSyn f f'))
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
  ((whySec h'.init init).map fun d => ("init", d)) <|> ((whySec h'.runtime runtime).map fun d => ("runtime", d))

end Fe.Sonatina.Stage3.Place.Tunnel
