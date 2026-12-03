import Fe.Sonatina.Cfg.Tunnel
import Fe.Sonatina.Stage3.Place.Globals

/-!
# The removal of empty blocks as a step (`s3/cfgsteps`)

`Cfg/Tunnel.lean` checks one function pair: the output is the input with some blocks that only forward
(`jump t`, no phi, no statement) removed and the edges into them retargeted (`Cfg.checkTunnelH`, its
`FuncSim` at equality `Cfg.tunnelH_funcSim`).  This file is the step, in the shape of `S11a.checkUpdate`
and `MemLeg.checkUpdate`: the functions a pass lists, each as it was before the pass, against the
function of its name in the object after it.

- `secCheckUpdate S' pre`: each function of `pre` is the function of its name in `S'` (an empty pair) or
  `S'`'s is its removal of empty blocks; `checkUpdate h' init runtime` asks it of both sections, and
  `checkUpdate_sound` says that `h'` with those functions put back is refined by `h'`
  (`H.SecRefines` per section: `secRefinesH_of_funcSim` at the relation `Rel.eq`).  An unlisted function
  is `S'`'s own.  The pair `(f, f')` can as well be one another checker builds (the function before a
  pass and an intermediate function it infers): `checkTunnelH f f'` and `tunnelH_funcSim` are the
  function-level interface.
- `checkUpdate_globalsRead`: putting functions back keeps the globals, struct types and symbols that
  `GlobalsRead` reads, so the code reads those of the object before the step.
- `whyFunc f f'`, `whyUpdate h' init runtime`: why a pair, or a step, is refused, as a category and a
  detail, for the tests and the corpus counts (nothing is proved about them; the tests check that they
  agree with the check).
-/

namespace Fe.Sonatina.Stage3.Place.Tunnel

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## The step -/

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

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eq (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl) (fun _ out out₀ hh => ?_) rfl rfl rfl rfl fun g f' hg => ?_
  · obtain rfl : out = out₀ := hh
    exact OutRefines.refl out
  have hname : f'.name = g := by simpa using List.find?_some hg
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (Rel.eq_fund _) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (Rel.eq_fund _) f' _
    · exact tunnelH_funcSim hc (S'.update pre).ctx I _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-- The code reads each global of `h'`'s sections at its symbol, so it does those of `h'` with the
    functions put back: putting functions back keeps the globals, struct types and symbols (the three
    things `GlobalsRead` reads), whatever they are. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := hr

/-! ## Why a pair is refused (a diagnostic) -/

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
