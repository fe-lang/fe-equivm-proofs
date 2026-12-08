import Fe.Sonatina.Cfg.HInst
import Fe.Sonatina.Stage3.Place.Deploy
import Fe.Sonatina.Stage3.Place.Globals

/-!
# Slice 2a: the last edge split (S13), on H (`s3/slice2/PLAN.md` §4)

Slice 1 (`slice1_sound`) says the bytes refine the handover object `h'`, the IR after the
compiler's last critical-edge split.  `S13.check h h'` says `h'` is `h` with some functions
edge-split, so that the bytes refine `h`, the IR before the split (`slice2_sound`).

`S13.secCheck S S'`: the section `S'` has the entry, symbols, struct types and declared fixed
memory limit of `S`, and each of its functions is the function of its name in `S` (unchanged) or an
edge split of it that `checkEdgeSplitH` accepts.  It establishes the hypotheses of
`Cfg.edgeSplitH_stepRefines` (`secCheck_sound`), and `S13.check` asks it of both sections
(`check_sound`: `ObjRefines`, lifted to the conditions of the frame).  A function of `S` that `S'` lacks is not asked about: no run of
`S'` calls it.  The fixed memory limit is not a hypothesis of the proof (H's semantics does not read
it, `HSection.ctx`), but Slice 1 requires `some 0` of `h'` (`placeSec`), and `h` carries the same
header, so that the facts about `h` are those about `h'`.

As in Slice 1 (review 27 M1), `h` is whatever the trusted reader builds from the sidecar
(`S13.before`, `Stage3/Steps/S13Read.lean`): nothing ties it to S12's real output until Slice 3
checks S12.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Ethereum Ethereum.EVM

namespace S13

/-- The functions by the byte size of their names, each bucket in the functions' order.  The
    kernel compares two names by their bytes, which costs the more the longer the names' common
    prefix is (`lookupName`'s list scan compared every name before the one sought); names of
    another size need no comparison. -/
def nameMap (l : List HFunc) : Steps.NatMap (List HFunc) :=
  l.foldr (fun f m => m.insert f.name.utf8ByteSize
    (f :: (m.find? f.name.utf8ByteSize).getD [])) .empty

/-- The first function of the name `g`, as `HModule.func?` finds it. -/
def lookupName (m : Steps.NatMap (List HFunc)) (g : String) : Option HFunc :=
  ((m.find? g.utf8ByteSize).getD []).find? (·.name == g)

theorem nameMap_bucket (l : List HFunc) (k : Nat) :
    ((nameMap l).find? k).getD [] = l.filter (·.name.utf8ByteSize == k) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    simp only [nameMap, List.foldr_cons] at ih ⊢
    rw [Steps.NatMap.find?_insert, List.filter_cons]
    by_cases h : k = f.name.utf8ByteSize
    · subst h
      simp [ih]
    · simp [h, Ne.symm h, ih]

/-- `lookupName` on `nameMap l` is the list's `find?`: what `HModule.func?` does. -/
theorem lookupName_nameMap (l : List HFunc) (g : String) :
    lookupName (nameMap l) g = l.find? (·.name == g) := by
  rw [lookupName, nameMap_bucket, List.find?_filter]
  congr 1
  funext a
  by_cases h : a.name = g <;> simp [h]

/-- Section `S'` is section `S`'s with each function the same or an edge split the check accepts,
    and the same entry, symbols, struct types, fixed memory limit and constant globals (which H
    does not read, but which `Sidecar.embedsGlobals` ties to the code of the section it is applied
    to, and which then hold for `S` too). -/
def secCheck (S S' : HSection) : Bool :=
  S'.entry == S.entry && S'.symbols == S.symbols && S'.module.structs == S.module.structs &&
    S'.module.fixedLimit == S.module.fixedLimit && S'.module.globals == S.module.globals &&
    let M := nameMap S.module.funcs
    S'.module.funcs.all fun f' => match lookupName M f'.name with
      | none => false
      | some f => decide (f' = f) || Cfg.checkEdgeSplitH f f'

/-- Both sections of `h'` are those of `h`, with some functions edge-split. -/
def check (h h' : H.Object) : Bool :=
  secCheck h.init h'.init && secCheck h.runtime h'.runtime

theorem secCheck_sound {S S' : HSection} (h : secCheck S S' = true) : StepRefines S S' := by
  simp only [secCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hentry, hsym⟩, hstr⟩, -⟩, hglob⟩, hf⟩ := h
  refine Cfg.edgeSplitH_stepRefines hentry hsym hstr hglob fun g f' hg => ?_
  have hname : f'.name = g := by simpa using List.find?_some hg
  have hc := hf f' (List.mem_of_find?_eq_some hg)
  subst hname
  rw [show lookupName (nameMap S.module.funcs) f'.name = S.module.func? f'.name from
    lookupName_nameMap _ _] at hc
  cases hS : S.module.func? f'.name with
  | none => simp [hS] at hc
  | some f =>
    refine ⟨f, rfl, ?_⟩
    simp only [hS, Bool.or_eq_true, decide_eq_true_eq] at hc
    exact hc

/-- An accepted pair of objects is a step: the runs of `h'`'s runtime and constructor are
    matched by runs of `h`'s from the same world, feed included. -/
theorem check_sound (rc ic : ByteArray) {h h' : H.Object} (he : check h h' = true) : ObjRefinesQ rc ic h h' := by
  simp only [check, Bool.and_eq_true] at he
  exact (ObjRefines.of_steps (secCheck_sound he.1) (secCheck_sound he.2)).toQ

/-- The code reads each global of the section `S'` at its symbol (`GlobalsRead`), and `secCheck S S'`
    gives `S` the same globals, struct types and symbols (the three things `GlobalsRead` reads: the
    globals, `encodeGlobal`'s struct table, and `HSection.ctx`'s symbol lookup), so the code
    reads those of `S`. -/
theorem secCheck_globalsRead {S S' : HSection} {code : ByteArray} (h : secCheck S S' = true)
    (hr : S'.GlobalsRead code) : S.GlobalsRead code := by
  simp only [secCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨-, hsym⟩, hstr⟩, -⟩, hglob⟩, -⟩ := h
  intro g hg off size hsy
  have hsy' : S'.ctx.symbol g.name = some (off, size) := by
    unfold HSection.ctx at hsy ⊢
    rw [hsym]
    exact hsy
  rw [← hstr]
  exact hr g (hglob ▸ hg) off size hsy'

/-- An accepted pair of objects: the code reads each global of the sections of `h'`, runtime and
    constructor, at its symbol, so it does those of `h` (the same globals, struct types and symbol
    tables).  With `embedsGlobals_read` this carries what the bytes embed from the object
    after the last edge split to the one before it. -/
theorem globalsRead_of_check {h h' : H.Object} {rc ic : ByteArray} (he : check h h' = true)
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    h.runtime.GlobalsRead rc ∧ h.init.GlobalsRead ic := by
  simp only [check, Bool.and_eq_true] at he
  exact ⟨secCheck_globalsRead he.2 hr.1, secCheck_globalsRead he.1 hr.2⟩

/-! ## Checking only the functions a step changed

A pass that edge-splits some functions records them (`Pre.Changed`: each as it stood before the
pass), and the section before the pass is `S'.update pre`: the section `S'` after it with those
functions put back, every other function `S'`'s own.  `secCheck (S'.update pre) S'` compares every
function of the section, the unchanged ones too, and the kernel builds `S'.update pre` to do it.
`secCheckUpdate S' pre` looks at the listed functions only, each against the function of its name
in `S'`; the section's other fields are `S'`'s by `HSection.update`, and an unlisted function is
`S'`'s own.  A step that lists nothing is `true` without reading `S'`.  This is how the memory
legalization's `legalize_edge_split` is checked (`Mem.checkLegalizeEdgeSplit`): its input has
aggregate `phi`s and aggregate values, which `checkEdgeSplitH` and its proof never look into (the
`phi`s are compared by destination, type and operands, the statements by equality). -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is an edge split of it. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || Cfg.checkEdgeSplitH f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : StepRefines (S'.update pre) S' := by
  refine Cfg.edgeSplitH_stepRefines rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by simpa using List.find?_some hg
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none => rw [hf] at hup; exact ⟨f', hup, .inl rfl⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, ?_⟩
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f (List.mem_of_find?_eq_some hf)
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · exact .inl (of_decide_eq_true hd)
    · exact .inr hc

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined
    by `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_steps (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

end S13

/-- Slice 2a: the bytes refine the handover object `h` before the last edge split, when they refine
    the one `h'` after it (`slice1_sound`'s three checks) and `h'` is an edge split of `h`
    (`S13.check`). -/
theorem slice2_sound {s : Sidecar} {h h' : H.Object} {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true) :
    RefinesOnH .P1 (s.code "runtime") h CalldataFits ∧
      RefinesDeployH .P1 (s.code "init") h (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice1_sound hv hc hp
  have hr := S13.check_sound (s.code "runtime") (s.code "init") he
  exact ⟨hR.of_frame hr, (hD.mono fun _ h => h.1).of_frame hr⟩

/-- `slice1_deploy_code` for the handover object before the last edge split: a deployment by the
    init bytes that succeeds returns the runtime bytes followed by `K` bytes as the code, unless, under the call's real
    feed, `h`'s init section has a run that is `ub` or `exhausted`.  `deployTail` is about `h'`,
    the section `deployTail` reads. -/
theorem slice2_deploy_code {s : Sidecar} {h h' : H.Object} {rr ri : Record}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
    (he : S13.check h h' = true)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      (h.Deploy args I (World.init σ A feed) .ub ∨
        h.Deploy args I (World.init σ A feed) .exhausted) := by
  rcases slice1_deploy_code hv hc hp hd hI ho hperm hcf hx with hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · exact .inr ⟨feed, hreal, (S13.check_sound (s.code "runtime") (s.code "init") he).deploy_excuse hI hcf hcs hex ho⟩

end Fe.Sonatina.Stage3.Place
