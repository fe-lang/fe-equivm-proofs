import Fe.Sonatina.Stage3.Steps.EvmLegFunc
import Fe.Sonatina.Stage3.Steps.UpdateF
import Fe.Sonatina.Stage3.Steps.FoldConst
import Fe.Sonatina.Stage3.Steps.CodeLoad
import Fe.Sonatina.Stage3.Place.Globals

/-!
# EVM legalization, core tier: sections and objects (`s3/s7a`)

`secCheck_sound`: the section after the pass refines the section before it, from `secWhy` accepted:
the entry, symbols, struct table and globals are the input's, and each function of the output is the
legalization of the function of its name (`func_sim`), by `secRefinesH_of_conv` at the table of
conventions of the input's functions.
-/

namespace Fe.Sonatina.Stage3.Place.EvmLeg

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

theorem legSecWhy_none {S S' : HSection} (h : legSecWhy S S' = none) :
    S'.entry = S.entry ∧ S'.symbols = S.symbols ∧ S'.module.globals = S.module.globals ∧
    (∀ g ∈ S.module.globals, (S.symbols.lookup g.name).isSome →
      (encodeGlobal S'.module.structs g.ty g.init).map (·.data.toList) =
        (encodeGlobal S.module.structs g.ty g.init).map (·.data.toList)) ∧
    (∃ f, S.module.func? S.entry = some f ∧ f.params = []) ∧
    ∀ f' ∈ S'.module.funcs, ∃ f, S.module.func? f'.name = some f ∧
      FnTyIn S'.module.structs S.module.structs f ∧ whyFunc S.module f f' = none := by
  unfold legSecWhy at h
  simp only [HModule.funcN_eq] at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  refine ⟨not_not.mp h1, not_not.mp h2, not_not.mp h3, ?_, ?_, ?_⟩
  · intro g hg hsome
    have : (S.module.globals.all fun g =>
      (S.symbols.lookup g.name).isNone ||
      (encodeGlobal S'.module.structs g.ty g.init).map (·.data.toList) ==
        (encodeGlobal S.module.structs g.ty g.init).map (·.data.toList)) = true := by
      generalize (S.module.globals.all fun g =>
        (S.symbols.lookup g.name).isNone ||
        (encodeGlobal S'.module.structs g.ty g.init).map (·.data.toList) ==
          (encodeGlobal S.module.structs g.ty g.init).map (·.data.toList)) = X at h4 ⊢
      cases X <;> simp at h4 ⊢
    have hgi := List.all_eq_true.mp this g hg
    simp only [Bool.or_eq_true, beq_iff_eq] at hgi
    exact hgi.resolve_left (by cases hlu : S.symbols.lookup g.name <;> simp [hlu] at hsome ⊢)
  · have h6' : (S.module.func? S.entry).any (fun f => f.params.isEmpty) = true := by simpa using h6
    cases hf : S.module.func? S.entry with
    | none => simp [hf] at h6'
    | some f =>
      simp only [hf, Option.any_some] at h6'
      exact ⟨f, rfl, List.isEmpty_iff.mp h6'⟩
  · intro f' hf'
    have := List.findSome?_eq_none_iff.mp h f' hf'
    cases hf : S.module.func? f'.name with
    | none => simp [hf] at this
    | some f =>
      simp only [hf] at this
      split at this
      · simp at this
      · next hc =>
        have hc' : ((fnTypes f).all (tyIn S'.module.structs S.module.structs sizeFuel) &&
            gepsIn S'.module.structs S.module.structs f) = true := by simpa using hc
        simp only [Bool.and_eq_true] at hc'
        exact ⟨f, rfl, fnTyIn_of_check hc'.1 hc'.2, by simpa using this⟩

/-- The section after the pass refines the section before it, by the relation of `EvmLeg` alone. -/
theorem legSecCheck_sound {S S' : HSection} (h : legSecCheck S S' = true) :
    H.SecRefines S S' := by
  have hw : legSecWhy S S' = none := by simpa [legSecCheck] using h
  obtain ⟨hent, hsym, hglob, -, ⟨f₀, hf₀, hp₀⟩, hfs⟩ := legSecWhy_none hw
  have hcc : CtxRel S'.ctx S.ctx := ⟨by simp only [H.HSection.ctx, hsym]⟩
  refine secRefinesH_of_conv (c' := S'.ctx) (c := S.ctx) rfl rfl
    (R := fun I => R S'.ctx S.ctx I) (fun I => K S'.ctx S.ctx I S.module) (fun _ _ => ())
    (fun I w => ?_) (fun I out out₀ hh => ?_) hent fun g f' hg => ?_
  · show (K S'.ctx S.ctx I S.module S.entry).pre () ⟨[], H.State.init w, [], H.State.init w⟩
    simp only [K, hf₀, kConv]
    rw [hp₀]
    exact ⟨.nil, trivial⟩
  · obtain rfl : out = out₀ := hh
    exact H.OutRefines.refl _
  · right
    have hmem : f' ∈ S'.module.funcs := List.mem_of_find?_eq_some hg
    have hname : f'.name = g := by simpa using List.find?_some hg
    obtain ⟨f, hfS, hty, hwhy⟩ := hfs f' hmem
    rw [hname] at hfS
    obtain ⟨T, hspec⟩ := spec_of_whyWith (by simpa [whyFunc] using hwhy)
    exact ⟨f, hfS, fun I => func_sim hcc hspec rfl hty g (by simp [K, hfS])⟩

/-- The code reads each global of the section after the pass, so it does those of the section
    before it: the pass keeps the globals and symbols, and the bytes of each global the symbol table
    has are the same under the widened struct table (`legSecWhy` checks it; a global with no symbol
    is not emitted and nothing reads it). -/
theorem legSecCheck_globalsRead {S S' : HSection} (h : legSecCheck S S' = true) {code : ByteArray}
    (hr : S'.GlobalsRead code) : S.GlobalsRead code := by
  have hw : legSecWhy S S' = none := by simpa [legSecCheck] using h
  obtain ⟨-, hsym, hglob, hbytes, -⟩ := legSecWhy_none hw
  intro g hg off size hs
  have hs' : S'.ctx.symbol g.name = some (off, size) := by
    simpa only [H.HSection.ctx, hsym] using hs
  obtain ⟨hlt, bs, hbs, hsz, hrd⟩ := hr g (hglob ▸ hg) off size hs'
  refine ⟨hlt, bs, ?_, hsz, hrd⟩
  have hsome : (S.symbols.lookup g.name).isSome := by
    have hlu : S.symbols.lookup g.name = some (off, size) := hs
    simp [hlu]
  have := hbytes g hg hsome
  rw [hbs] at this
  cases hE : encodeGlobal S.module.structs g.ty g.init with
  | none => simp [hE] at this
  | some bs₀ =>
    rw [hE] at this
    simp only [Option.map_some, Option.some.injEq] at this
    have : bs = bs₀ := by
      cases bs; cases bs₀
      simp only [ByteArray.mk.injEq]
      exact Array.toList_inj.mp this
    rw [this]

/-! ## The three hops

`evm_legalize` is checked as the relation of `EvmLeg` (`legSecWhy`), from the input to an inferred
section `S₁` that names the folded overflow flags (`foldSec`), then `FoldConst` from `S₁` to a second
inferred section `S₂`, the output with each `evm_code_load` window collapsed (`CodeLoad.unfoldSec`), then
`CodeLoad` from `S₂` to the output.  `S₂` is the output with each window `alloca`, `evm_code_copy`, `mload`
collapsed to the `evm_code_load` it expands; `S₁` is `S₂` with the statements `z = ne 0 0` put back where a
product by a power of two lost its flag and the branch on it restored.  Both are functions of the input and
the output, and nothing is assumed of them: all three hops are checked. -/

/-- The output section `S'` as `EvmLeg` reads it against `S`: with the statements of the folded flags put
    back in each function (`foldFunc`). -/
def foldSec (S S' : HSection) : HSection :=
  ⟨{ S'.module with funcs := S'.module.funcs.map fun g =>
      (S.module.funcN g.name).elim g fun f => foldFunc S.module.structs f g }, S'.entry, S'.symbols⟩

/-- Why `S'` is not `S` legalized: the first hop that refuses, with the function and the reason. -/
def secWhy (S S' : HSection) : Option (String × String) :=
  legSecWhy S (foldSec S (CodeLoad.unfoldSec S S')) <|>
    FoldConst.secWhy (foldSec S (CodeLoad.unfoldSec S S')) (CodeLoad.unfoldSec S S') <|>
    CodeLoad.secWhy (CodeLoad.unfoldSec S S') S'

/-- `S'` is `S` legalized. -/
def secCheck (S S' : HSection) : Bool := (secWhy S S').isNone

/-- Both sections of `h'` are the legalization of those of `h`. -/
def check (h h' : H.Object) : Bool := secCheck h.init h'.init && secCheck h.runtime h'.runtime

theorem secWhy_none {S S' : HSection} (h : secWhy S S' = none) :
    legSecWhy S (foldSec S (CodeLoad.unfoldSec S S')) = none ∧
      FoldConst.secWhy (foldSec S (CodeLoad.unfoldSec S S')) (CodeLoad.unfoldSec S S') = none ∧
      CodeLoad.secWhy (CodeLoad.unfoldSec S S') S' = none := by
  unfold secWhy at h
  cases h1 : legSecWhy S (foldSec S (CodeLoad.unfoldSec S S')) with
  | some r => simp [h1] at h
  | none =>
    rw [h1] at h
    cases h2 : FoldConst.secWhy (foldSec S (CodeLoad.unfoldSec S S')) (CodeLoad.unfoldSec S S') with
    | some r => simp [h2] at h
    | none =>
      rw [h2] at h
      exact ⟨rfl, rfl, by simpa using h⟩

/-- The section after the pass refines the section before it. -/
theorem secCheck_sound {S S' : HSection} (h : secCheck S S' = true) :
    H.SecRefines S S' := by
  obtain ⟨h1, h2, h3⟩ := secWhy_none (by simpa [secCheck] using h)
  exact (legSecCheck_sound (by simpa [legSecCheck] using h1)).trans
    ((FoldConst.secWhy_sound h2 rfl rfl rfl rfl).trans (CodeLoad.secWhy_sound h3 rfl rfl rfl rfl))

/-- The object after the pass refines the object before it. -/
theorem check_sound {h h' : H.Object} (hc : check h h' = true) :
    ObjRefines h h' := by
  simp only [check, Bool.and_eq_true] at hc
  exact ObjRefines.of_secs (secCheck_sound hc.1) (secCheck_sound hc.2)

/-- The code reads each global of the section after the pass, so it does those of the section before it:
    the hops keep the globals, struct types and symbols, and the bytes of each global the symbol table has
    are the same under the widened struct table. -/
theorem secCheck_globalsRead {S S' : HSection} (h : secCheck S S' = true) {code : ByteArray}
    (hr : S'.GlobalsRead code) : S.GlobalsRead code := by
  obtain ⟨h1, -⟩ := secWhy_none (by simpa [secCheck] using h)
  exact legSecCheck_globalsRead (S' := foldSec S (CodeLoad.unfoldSec S S'))
    (by simpa [legSecCheck] using h1) hr

theorem check_globalsRead {h h' : H.Object} (hc : check h h' = true) {rc ic : ByteArray}
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    h.runtime.GlobalsRead rc ∧ h.init.GlobalsRead ic := by
  simp only [check, Bool.and_eq_true] at hc
  exact ⟨secCheck_globalsRead hc.2 hr.1, secCheck_globalsRead hc.1 hr.2⟩

/-- Why the function `f'` is not `f` legalized by the hops, in the module `M` of the input, the output's
    struct types `structs'` read by the second hop's dead code check (for the tests and the corpus counts). -/
def whyFuncFull (M : HModule) (structs' : List (String × List Ty)) (f f' : HFunc) : Option String :=
  let g := CodeLoad.unfoldFunc f f'
  whyFunc M f (foldFunc M.structs f g) <|>
    (if decide (foldFunc M.structs f g = g) || FoldConst.checkFunc structs' M.globals (foldFunc M.structs f g) g
      then none else some "a folded flag differs") <|>
    (if decide (f' = g) then none else CodeLoad.whyFunc g f')

/-- `f'` is `f` legalized by the hops. -/
def checkFuncFull (M : HModule) (structs' : List (String × List Ty)) (f f' : HFunc) : Bool :=
  (whyFuncFull M structs' f f').isNone

/-! ## The chain's wrapper -/

/-- The section `S'`, with the functions `pre` put back (the section before the step), is checked
    against `S'`. -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool := secCheck (S'.updateF pre) S'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked by
    `secCheckUpdate`. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc}
    (h : secCheckUpdate S' pre = true) : H.SecRefines (S'.update pre) S' := by
  rw [secCheckUpdate, HSection.updateF_eq] at h
  exact secCheck_sound h

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by
    `h'`, when `checkUpdate` accepts them. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc}
    (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-- The code reads each global of the sections of `h'`, so it does those of the object with the
    functions put back. -/
theorem checkUpdate_globalsRead {h' : H.Object} {init runtime : List HFunc} {rc ic : ByteArray}
    (he : checkUpdate h' init runtime = true)
    (hr : h'.runtime.GlobalsRead rc ∧ h'.init.GlobalsRead ic) :
    (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).runtime.GlobalsRead rc ∧
      (⟨h'.init.update init, h'.runtime.update runtime⟩ : H.Object).init.GlobalsRead ic := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ⟨secCheck_globalsRead he.2 hr.1, secCheck_globalsRead he.1 hr.2⟩

end Fe.Sonatina.Stage3.Place.EvmLeg
