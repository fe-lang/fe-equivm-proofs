import Fe.Sonatina.H.OfModule
import Fe.Sonatina.Stage3.Steps.EarlyHead
import Fe.Sonatina.Stage3.Steps.SelectCheck
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# Section selection as a step (`s3/select`)

The compiler's input is the module `ir`; for each section it keeps the functions the section's entry reaches
(`clone_for_funcs`, `lowered`).  `Early.Front`'s object `B` has the section's functions right after that selection;
`H.Object.ofModule M ei er symbols` (`H/OfModule.lean`) is the object the module denotes: both sections hold all of
`M`'s functions.  `check M ei er B` accepts when each section of `B` is a selection from `M`, and `check_sound` is
`ObjRefines (ofModule …) B`: the bytes, which refine `B`, refine the module.

**What is checked.**  For each section `S` of `B` (the entry `ent` is the object declaration's):

1. `S.entry = ent`; the declarations of `S` (struct types, fixed memory limit, globals) are `M`'s (`Early.Head.Decls`);
2. each function of `S` is, by name, the function `M` has: `M.func? f.name = some f`;

Conditions go through `func?` and names, never the order or the length of the function lists: the frame does not fix the
order of `B`'s functions.

**What the proof uses.**  Only `S.entry = ent`, the equal struct tables (and the symbols: the denoted object takes `B`'s)
and (2): a run of `S` looks a function up by name (at the entry and at a `call`), and finds it in `M` too, the same
function, so it is a run of the module's section (`secRefines_of_funcs`, the pattern of `Prune.addFuncs_refines`: a call
to a function `S` lacks has no run in `S` and is never one to match).  The globals and the fixed limit are compared for
`globalsRead_of_check`.

**What `lint` asks besides.**  (3) the entry is a function of `S`, and every function `S` calls is one of `S` (the
selection is closed under calls).  Soundness does not need it, and it protects nothing the theorem says: a call to a
function `S` lacks has no halting run in `S`, so the halting runs of a section that fails (3) are still the module's, and bytes
that take such a call have no run of `S` to match, which only makes the premise `bytes refine S` harder to meet.  What (3) says is
what the compiler does (a section keeps what its entry reaches): it tells a record that is not the compiler's selection
(an edited or corrupt sidecar) from a correct one early, with a reason.  `lint` is not a hypothesis of any theorem, so
the kernel does not decide it; the corpus script (`scripts/SelectCount.lean`) and the tests run it.
-/

namespace Fe.Sonatina.Stage3.Place.Select

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Stage3.Place.Early.Head

/-- A section `S'` with the entry, symbols and struct types of `S`, each of whose functions is, by name, the function `S`
    has, refines `S`: every run of `S'` is a run of `S` (`FuncSim.refl` at equality for each function of `S'`; a call to a
    function `S'` lacks has no run in `S'`). -/
theorem secRefines_of_funcs {S S' : HSection} (hentry : S'.entry = S.entry) (hsym : S'.symbols = S.symbols)
    (hstr : S'.module.structs = S.module.structs) (hglob : S'.module.globals = S.module.globals)
    (hf : ∀ f ∈ S'.module.funcs, S.module.func? f.name = some f) : H.SecRefines S S' := by
  refine secRefinesH_of_funcSim (R := fun I => Rel.eq (HLang S.ctx I))
    (fun _ _ => ()) (fun _ _ => rfl) (fun _ out out₀ hh => ?_) hentry hsym hstr hglob fun g f' hg => ?_
  · obtain rfl : out = out₀ := hh
    exact OutRefines.refl out
  · unfold HModule.func? at hg
    have hmem := List.mem_of_find?_eq_some hg
    have hname : f'.name = g := by simpa using List.find?_some hg
    exact ⟨f', hname ▸ hf f' hmem, fun I => FuncSim.refl (Rel.eq_fund _) f' _⟩

theorem secCheck_spec {M : HModule} {ent : String} {S : HSection} (hc : secCheck M ent S = true) :
    S.entry = ent ∧ S.module.structs = M.structs ∧ S.module.globals = M.globals ∧
      ∀ f ∈ S.module.funcs, M.func? f.name = some f := by
  simp only [secCheck, HModule.funcN_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hent, hdecl⟩, hf⟩ := hc
  refine ⟨hent, ?_, ?_, hf⟩
  · simpa [Decls.ofModule] using congrArg Decls.structs hdecl
  · simpa [Decls.ofModule] using congrArg Decls.globals hdecl

/-- A section `secCheck` accepts is refined by the module's, with the entry and symbols of the section. -/
theorem secCheck_refines {M : HModule} {ent : String} {S : HSection} (hc : secCheck M ent S = true) :
    H.SecRefines ⟨M, ent, S.symbols⟩ S := by
  obtain ⟨hent, hstr, hglob, hf⟩ := secCheck_spec hc
  exact secRefines_of_funcs hent rfl hstr hglob hf

/-- The selection from the module is refined by the object the module denotes: the bytes that refine `h` refine
    `Object.ofModule`. -/
theorem check_sound {M : HModule} {ei er : String} {h : H.Object} (hc : check M ei er h = true) :
    ObjRefines (Object.ofModule M ei er h.init.symbols h.runtime.symbols) h := by
  simp only [check, Bool.and_eq_true] at hc
  exact ObjRefines.of_secs (secCheck_refines hc.1) (secCheck_refines hc.2)

/-- The code that reads each global of a section reads those of the module's section: the globals, the struct types and the
    symbols are the same. -/
theorem secCheck_globalsRead {M : HModule} {ent : String} {S : HSection} {code : ByteArray}
    (hc : secCheck M ent S = true) (hr : S.GlobalsRead code) :
    (⟨M, ent, S.symbols⟩ : HSection).GlobalsRead code := by
  obtain ⟨_, hstr, hglob, _⟩ := secCheck_spec hc
  intro g hg off size hsym
  obtain ⟨hlt, bs, hbs, hsz, hread⟩ := hr g (hglob ▸ hg) off size hsym
  exact ⟨hlt, bs, hstr ▸ hbs, hsz, hread⟩

/-- The code reads each global of the sections of `h` at its symbol, so it does those of the object the module denotes. -/
theorem globalsRead_of_check {M : HModule} {ei er : String} {h : H.Object} {rc ic : ByteArray}
    (hc : check M ei er h = true) (hr : GlobalsReadBoth h rc ic) :
    GlobalsReadBoth (Object.ofModule M ei er h.init.symbols h.runtime.symbols) rc ic := by
  simp only [check, Bool.and_eq_true] at hc
  exact ⟨secCheck_globalsRead hc.2 hr.1, secCheck_globalsRead hc.1 hr.2⟩

end Fe.Sonatina.Stage3.Place.Select
