import Fe.Sonatina.Stage3.Steps.LicmHoist
import Fe.Sonatina.Cfg.RenameDef

/-!
# The statements `licm` hoists (`s3/licm`)

Sonatina's `licm` moves a statement that is pure and never fails out of a loop to the end of the loop's preheader, with its id and
its text unchanged.  `Licm.checkFunc structs globals syms f f'` checks a pair `f`, `f'` of a function before and after the pass, when
each loop the pass hoists out of has an existing preheader (a created preheader is a new block: the block lists differ, and the pair is
refused).  Everything is inferred from the pair; the compiler's record of the hoists is not read.

**The inference** (`movedOf`, `movesOf`).  A statement of `f'` with one result `v`, in a block `p` of `f'`, that `f` defines with the same
destinations and the same instruction in another block, is *moved* to `p`.  The moved statements are listed in the order of the blocks of
`f'` and, in each, of their statements, which is the order in which they were appended (`licm` appends to the end of the preheader).  Each
moved `v` gets a fresh id `w` (`maxId f f' + 1 + i`).  A moved statement that reads another moved statement has the same text in both
functions: in `f` the id it reads is the in-loop definition, in `f'` the hoisted one.

**The hops**, each a refinement with the output first (`checkFunc_sound` composes them by `FuncSimV.trans`, the other two lifted by `FuncSim.ofEqSub`):
1. `g := renameAll [(v, w)…] f` (`RenameDef.renameAll_sim`): the in-loop definition of each moved `v` and all its uses are named `w`, so
   `f` and `g` define no id twice once the copies are added;
2. `g2 := mapFunc L (hoistAdd g ms)` (`LicmHoist.hoistSim`, with the check `LicmHoist.hoistCheck g ms`): `v = inst` is added at the end of `p`
   (`AddFresh`, pure and fresh), and the uses of each `w` read `v`, from the definition fact of the statement at the environment (and, for
   the `is_zero` of an `i256` variable, the state) where it is read (`AliasGen`, `DefFacts`: this is what makes the move independent of
   the loop).  This hop is at `Rel.eqSubV` (`FuncSimV`: the word of a pointer is stable only at valid states), so the hops compose by
   `FuncSimV.trans`;
3. `g3 := dropDefs g2 [w…]` (`AdceH.checkFuncS_sound`): the in-loop statements `w = inst`, which nothing reads now, are removed.  A `gep`
   and an `is_zero` are removable by `AdceH.rmInstS`; a `sym_addr` of a symbol of `syms` is, if the context declares the symbol
   (`AdceH.SymsDeclared`, from the section: `HSection.declared`);
4. `g3 = f'`.

If no statement moved, `g3` is `f` and the pair is accepted only when `f' = f` (`decide (g3 = f')`): a pair that changes anything else, a
dead statement removed for one, is refused here and left to the other checkers.  The check needs no hypothesis on loops, on calldata or on
the code: it is unconditional (`checkUpdate_sound`).
-/

namespace Fe.Sonatina.Stage3.Place.Licm

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Stage3.Place.ImmFold (mapFunc)
open Fe.Sonatina.Stage3.Place.LicmHoist (Move aliasesOf hoistAdd hoistCheck)

/-! ## The inference -/

/-- The statements of `f` with one result, by their result: the block and the statement. -/
def stmtsOf (f : HFunc) : Steps.NatMap (Nat × HStmt) :=
  .ofList (f.blocks.flatMap fun b => b.body.filterMap fun s => match s.dsts with
    | [(v, _)] => some (v, (b.id, s))
    | _ => none)

/-- The moved statements: `(v, p)` for each statement of `f'` with one result `v`, in the block `p` of `f'`, that `f` defines with the
    same destinations and instruction in another block.  In the order of the blocks of `f'` and their statements. -/
def movedOf (f f' : HFunc) : List (Nat × Nat) :=
  let D := stmtsOf f
  f'.blocks.flatMap fun b' => b'.body.filterMap fun s => match s.dsts with
    | [(v, _)] => match D.find? v with
      | some (b, s₀) => if b != b'.id && decide (s₀ = s) then some (v, b'.id) else none
      | none => none
    | _ => none

/-- The largest id `f` or `f'` names (`HFunc.ids`: parameters, and the results and operands of phis, statements and terminators). -/
def maxId (f f' : HFunc) : Nat := (f.ids ++ f'.ids).foldl max 0

/-- The moves of a pair: the moved `v` goes to `p`, and its in-loop definition is named `w = maxId f f' + 1 + i` (the `i`th moved). -/
def movesOf (f f' : HFunc) : List Move :=
  let base := maxId f f' + 1
  (movedOf f f').zipIdx.map fun q => ⟨base + q.2, q.1.1, q.1.2⟩

/-! ## The check -/

/-- `f` with the in-loop definition of each moved `v` (and its uses) named by its fresh id `w`. -/
def renamed (ms : List Move) (f : HFunc) : HFunc := RenameDef.renameAll (ms.map fun m => (m.v, m.w)) f

/-- The copies added and the uses of the fresh ids replaced by them: the in-loop statements are still there, unread. -/
def aliased (ms : List Move) (g : HFunc) : HFunc := mapFunc (aliasesOf ms) (hoistAdd g ms)

/-- The in-loop statements removed. -/
def dropped (ms : List Move) (g2 : HFunc) : HFunc := SccpAlias.dropDefs g2 (ms.map (·.w))

/-- The check of a pair: `f` is in strict SSA form, the fresh ids are distinct and unused, the moves are a hoist (`hoistCheck`), the
    statements that stay in the loop are removable (`AdceH`, with the symbols `syms` the context declares), and what is left is `f'`. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (f f' : HFunc) : Bool :=
  let ms := movesOf f f'
  if ms.isEmpty then decide (f' = f) && hPre f
  else
    let ps := ms.map fun m => (m.v, m.w)
    let M : Steps.NatMap Nat := .ofList ps
    if !ms.all (fun m => (M.find? m.w).isNone) then false
    else
      let g := RenameDef.renameFuncM M f
      let L := aliasesOf ms
      let LM : Steps.NatMap Operand := .ofList L
      let dm := g.defMap
      let g1 := LicmHoist.hoistAddM dm LM g ms
      let g2 := ImmFold.mapFuncM L g1
      let g3 := dropped ms g2
      if !decide (g3 = f') then false
      else
        let ids := f.idSet
        let T := f.dom
        ms.all (fun m => (ids.find? m.w).isNone) && Steps.distinct (ms.map (·.w)) &&
          hPreWith f.skel T && LicmHoist.hoistCheckWithDom T dm L LM g1 g ms &&
          AdceH.checkFuncSWithDom structs globals syms T g2 g3

/-- A pair `checkFunc` accepts is a refinement. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {syms : List String} {f f' : HFunc}
    (h : checkFunc structs globals syms f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) (hsyms : AdceH.SymsDeclared c syms) :
    FuncSimV c I f' f := by
  unfold checkFunc at h
  generalize movesOf f f' = ms at h
  dsimp only at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]
    exact FuncSim.ofEqSub (FuncSim.refl (fundH c I) f)
  · split at h; · cases h
    rename_i hdisjB
    have hdisj : ∀ p ∈ ms.map (fun m => (m.v, m.w)), ∀ q ∈ ms.map (fun m => (m.v, m.w)), p.2 ≠ q.1 := by
      have hall : (ms.all fun m => ((Steps.NatMap.ofList (ms.map fun m => (m.v, m.w))).find? m.w).isNone) = true := by
        simpa using hdisjB
      intro p hp q hq heq
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
      obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hq
      have hnone := List.all_eq_true.mp hall m hm
      rw [Steps.NatMap.find?_ofList, Option.isNone_iff_eq_none] at hnone
      have hmem : (m'.v, m'.w) ∈ ms.map (fun m => (m.v, m.w)) := List.mem_map.mpr ⟨m', hm', rfl⟩
      have hne := List.lookup_eq_none_iff.mp hnone (m'.v, m'.w) hmem
      simp only at heq
      simp [heq] at hne
    have hren : RenameDef.renameFuncM (.ofList (ms.map fun m => (m.v, m.w))) f = renamed ms f :=
      (RenameDef.renameAll_eq_renameFuncM hdisj f).symm
    simp only [hren, LicmHoist.hoistAddM_eq, ImmFold.mapFuncM_eq] at h
    split at h; · cases h
    rename_i hne
    have heq : dropped ms (mapFunc (aliasesOf ms) (hoistAdd (renamed ms f) ms)) = f' := by
      simpa using hne
    have hdom_g : (renamed ms f).dom = f.dom := RenameDef.dom_renameAll _ f
    have hdom_g1 : (hoistAdd (renamed ms f) ms).dom = f.dom :=
      (LicmHoist.dom_hoistAdd _ _).trans hdom_g
    have hdom_g2 : (mapFunc (aliasesOf ms) (hoistAdd (renamed ms f) ms)).dom = f.dom :=
      (ImmFold.dom_mapFunc _ _).trans hdom_g1
    rw [AdceH.checkFuncSWithDom_eq hdom_g2.symm] at h
    simp only [HFunc.not_in_idSet, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hfresh, hndB⟩, -⟩, hhB⟩, hA⟩ := h
    have hh := LicmHoist.hoistCheck_of_hoistCheckWithDom rfl hdom_g1.symm hhB
    have hnd := Steps.distinct_nodup hndB
    subst heq
    refine FuncSimV.trans (FuncSim.ofEqSub (AdceH.checkFuncS_sound hA c I hc hg hsyms))
      (FuncSimV.trans (LicmHoist.hoistSim hh c I)
        (FuncSim.ofEqSub (RenameDef.renameAll_sim c I _ (fun p hp => ?_) ?_)))
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hp
      simpa using hfresh m hm
    · simpa [List.map_map, Function.comp_def] using hnd

/-! ## As a step -/

/-- Each function of `pre` is the function of its name in `S'`, or `S'`'s is the pair `checkFunc` accepts, with the symbols the
    section declares (`HSection.declared`). -/
def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || checkFunc S'.module.structs S'.module.globals S'.declared f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  secCheckUpdate h'.init init && secCheckUpdate h'.runtime runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' := by
  refine H.SecRefines.ofIfTrue (secRefinesIfH_of_funcSimV rfl rfl rfl rfl fun g f' hg => ?_)
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I _ => FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I _ => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.ofEqSub (FuncSim.refl (fundH (S'.update pre).ctx I) f')
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl (AdceH.declared_symbols S')

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them.  Unconditional: no fact about the calldata or the code. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused

For the tests and the corpus counts; nothing is proved about it (the tests check that it agrees with the check). -/

/-- Why `checkFunc structs globals syms f f'` refuses the pair, as a short reason. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (f f' : HFunc) :
    Option String :=
  let ms := movesOf f f'
  let g := renamed ms f
  let g2 := aliased ms g
  if !hPre f then some "the input is not in strict SSA form"
  else if ms.any (fun m => f.ids.contains m.w) || !decide (ms.map (·.w)).Nodup then some "a fresh id is not fresh"
  else match LicmHoist.whyHoist g ms with
    | some r => some s!"the moved statements are not a hoist: {r}"
    | none =>
      if !AdceH.checkFuncS structs globals syms g2 (dropped ms g2) then
        some s!"a statement left in the loop is not removable: {(AdceH.whyFuncS structs globals syms g2 (dropped ms g2)).getD ""}"
      else if !decide (dropped ms g2 = f') then
        some "the output is not the input with the moved statements removed from their blocks and added to the end of the blocks they went to"
      else none

/-- Why `secCheckUpdate S' pre` fails: the first function of `pre` that `S'` lacks, or whose pair `whyFunc` refuses, as the function's
    name and the reason. -/
def whySec (S' : HSection) (pre : List HFunc) : Option String :=
  pre.findSome? fun f => match S'.module.func? f.name with
    | none => some s!"{f.name}: not in the object after the pass"
    | some f' =>
      if decide (f' = f) then none
      else (whyFunc S'.module.structs S'.module.globals S'.declared f f').map fun d => s!"{f.name}: {d}"

/-- Why `checkUpdate h' init runtime` fails: the section and the reason. -/
def whyUpdate (h' : H.Object) (init runtime : List HFunc) : Option (String × String) :=
  ((whySec h'.init init).map fun d => ("init", d)) <|> ((whySec h'.runtime runtime).map fun d => ("runtime", d))

end Fe.Sonatina.Stage3.Place.Licm
