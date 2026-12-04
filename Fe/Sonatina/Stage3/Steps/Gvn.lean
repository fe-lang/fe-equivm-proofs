import Fe.Sonatina.Stage3.Steps.Licm

/-!
# The state-free classes of `gvn_rewrite` (`s3/gvn`, stage G1)

Sonatina's `gvn_rewrite` replaces each value `v` of an equivalence class by the class's representative `r` (a value in scope where `v` is
defined) and removes the definition of `v`.  Most of the 3,157 statements it removes in the corpus are `gep`s of a variable base with
immediate indices, and a few are `sym_addr`s: their value is a function of the environment alone (`LicmHoist.hoistVal`), so replacing
`v` by `r` needs no fact about the state.  `Gvn.checkFunc structs globals syms f f'` checks a pair `f`, `f'` of a function before and
after the step when it removes only statements of those classes and changes nothing else: the same blocks, phis and terminators, the
operands that read a removed value read its representative.  Everything is inferred from the pair; the compiler's record of the classes
(`facts.gvn`) is not read.  Every other step (an arithmetic statement merged, a phi inserted, a terminator or a phi operand changed other
than by the aliases, a block removed) is refused, and `whyFunc` names the cause.

**The inference** (`aliasesOf`).  A value is *lost* when `f` defines it by a statement and `f'` defines it nowhere.  The entries `v ↦ o`:
1. `useEntries`: the blocks of `f` and `f'` are walked in parallel (the same ids in the same order), the phis by destination, the
   statements by destination (a statement of `f` that `f'` lacks is skipped, one without a result is aligned by order), the terminators
   by block.  At an aligned pair of operand lists, where `f` reads a lost `v` and `f'` reads `o`, the entry is `v ↦ o`.
2. `propagate`: a lost `w` that has an entry `w ↦ r` and whose statement reads a lost `x` is the same instruction as the statement of
   `r`, so `x` gets the operand of that statement in the same place (a chain: `v₂ = gep v₁ …` merged into `r₂ = gep r₁ …`, where `v₁` is
   itself merged and has no use left in `f'`).  The statements are visited from the last to the first, so a chain of any length is followed.
The first entry of a value is the one `aliasOp` reads (`firstEntries`).  Nothing depends on this inference being right: every entry is
checked, and a wrong one makes the pair refused.

**The check.**  `lostOk` (the scope: no phi is lost, every lost statement has one result and is of the classes of `LicmHoist.classOk`),
`LicmHoist.aliasesOk f L` (hop A: `f` is in strict SSA form, and for each entry `v ↦ var r` the statements `s_v`, `s_r` that define
`v` and `r` are of the classes, at one type, `s_r` is `s_v` with its operands read through `L`, and `r` is in scope at `s_v`), and
`AdceH.checkFuncS structs globals syms (mapFunc L f) f'` (hop B: `f'` is `mapFunc L f` with its dead statements removed; the removed
`sym_addr`s are of the symbols `syms` the section declares).  Hop B is the whole of the "output is the input with the aliases
substituted and the lost statements removed" check, including the terminators and the operands of the phis: an extra change, an operand
replaced by another value, or two replacements of one value make `f'` differ from `mapFunc L f` and the pair is refused; so no
`dropDefs` is built.

**The proof** (`checkFunc_sound`): `f' ⊑ mapFunc L f` (`AdceH.checkFuncS_sound`) and `mapFunc L f ⊑ f`
(`LicmHoist.aliasSim_of_aliasesOk`), composed by `FuncSim.trans_eqWith`.  No state, no hypothesis on the calldata or the code: the step
is unconditional (`checkUpdate_sound`).
-/

namespace Fe.Sonatina.Stage3.Place.Gvn

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (NatMap)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.LicmHoist (classOk aliasesOk aliasSim_of_aliasesOk locate)
open Fe.Sonatina.Stage3.Place.SccpAlias (orderOf)

/-! ## The inference -/

/-- The values `f` declares: its parameters, and the results of its phis and statements. -/
def defMap (f : HFunc) : NatMap Unit := .ofList ((Cfg.declsOf f).map fun d => (d.1, ()))

/-- The values the statements of `f` define that `f'` does not define at all. -/
def lostOf (f f' : HFunc) : NatMap Unit :=
  let D := defMap f'
  .ofList (f.blocks.flatMap fun b => b.body.flatMap fun s =>
    s.dsts.filterMap fun d => if (D.find? d.1).isNone then some (d.1, ()) else none)

/-- The entries of one aligned pair of operand lists: `v ↦ o'` where the first reads a lost `v` and the second reads another operand
    `o'`. -/
def pairEntries (lost : NatMap Unit) (ops ops' : List Operand) : List (Nat × Operand) :=
  (ops.zip ops').filterMap fun p => match p.1 with
    | .var v => if (lost.find? v).isSome && p.1 != p.2 then some (v, p.2) else none
    | .imm .. => none

/-- The statements of `f` and `f'` that align, in order: a statement of `f` that is not the next of `f'` (same results, none for the
    statements without) is one `f'` lacks. -/
def stmtPairs : List HStmt → List HStmt → List (HStmt × HStmt)
  | s :: ss, s' :: ss' =>
    if s.dsts.map (·.1) = s'.dsts.map (·.1) then (s, s') :: stmtPairs ss ss' else stmtPairs ss (s' :: ss')
  | _, _ => []

/-- The entries from the operands that `f'` replaced: the phis by destination, the statements by `stmtPairs`, the terminators. -/
def useEntries (f f' : HFunc) : List (Nat × Operand) :=
  let lost := lostOf f f'
  (f.blocks.zip f'.blocks).flatMap fun p =>
    p.1.phis.flatMap (fun φ => match p.2.phis.find? (·.dst == φ.dst) with
      | some φ' => pairEntries lost (φ.incoming.map (·.1)) (φ'.incoming.map (·.1))
      | none => []) ++
    (stmtPairs p.1.body p.2.body).flatMap (fun q => pairEntries lost q.1.inst.ops q.2.inst.ops) ++
    pairEntries lost p.1.term.ops p.2.term.ops

/-- The entries for the lost operands of the lost statements: a statement `s_w` of `f` that has an entry `w ↦ r` is the instruction of
    the statement `s_r` that defines `r`, so each lost operand of `s_w` is read in `s_r` as the operand there.  The statements are
    visited from the last to the first, the blocks from the last of the reverse postorder, so an entry added for an operand is used for
    the statement that defines it. -/
def propagate (f : HFunc) (lost : NatMap Unit) (L : List (Nat × Operand)) : List (Nat × Operand) :=
  let S := Licm.stmtsOf f
  (orderOf f).reverse.foldl (fun L b => b.body.reverse.foldl (fun L sw => match sw.dsts with
    | [(w, _)] => match L.lookup w with
      | some (.var r) => match S.find? r with
        | some (_, sv) => L ++ pairEntries lost sw.inst.ops sv.inst.ops
        | none => L
      | _ => L
    | _ => L) L) L

/-- The first entry of each value. -/
def firstEntries (L : List (Nat × Operand)) : List (Nat × Operand) :=
  (L.foldl (fun (acc : NatMap Unit × List (Nat × Operand)) p =>
    if (acc.1.find? p.1).isSome then acc else (acc.1.insert p.1 (), p :: acc.2)) (.empty, [])).2.reverse

/-- The aliases of a pair: each lost value of `f` that `f'` reads in its place (or that a lost statement reads), with the operand. -/
def aliasesOf (f f' : HFunc) : List (Nat × Operand) :=
  firstEntries (propagate f (lostOf f f') (useEntries f f'))

/-! ## The check -/

/-- The scope of the check: no phi of `f` is lost, and each statement of `f` that `f'` lacks has one result and is of the classes
    `LicmHoist.classOk` names (a `gep` of a variable base with immediate indices, a `sym_addr`, an `is_zero` of a variable declared
    narrower than 256 bits).  Nothing else is removed here. -/
def lostOk (f f' : HFunc) : Bool :=
  let D := defMap f'
  let decls := Cfg.declsOf f
  f.blocks.all fun b => b.phis.all (fun φ => (D.find? φ.dst).isSome) &&
    b.body.all fun s => s.dsts.all (fun d => (D.find? d.1).isSome) ||
      match s.dsts with
      | [_] => classOk decls s.inst
      | _ => false

/-- The check of a pair: the lost statements are of the classes, the entries `aliasesOf` infers are well formed in `f` (hop A, with `f`
    in strict SSA form), and `f'` is `f` with the entries substituted and its dead statements removed (hop B, with the symbols `syms`
    the section declares). -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (f f' : HFunc) : Bool :=
  let L := aliasesOf f f'
  lostOk f f' && aliasesOk f L && AdceH.checkFuncS structs globals syms (mapFunc L f) f'

/-- A pair `checkFunc` accepts is a refinement: the output refines the input, in every context that has the section's structs and
    globals and declares the symbols. -/
theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal} {syms : List String} {f f' : HFunc}
    (h : checkFunc structs globals syms f f' = true) (c : H.Ctx) (I : ExecutionEnv) (hc : c.structs = structs)
    (hg : c.globals = globals) (hsyms : AdceH.SymsDeclared c syms) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f' f := by
  unfold checkFunc at h
  simp only [Bool.and_eq_true] at h
  exact FuncSim.trans_eqWith (E₁ := Rel.subEnv (HLang c I)) (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (AdceH.checkFuncS_sound h.2 c I hc hg hsyms) (aliasSim_of_aliasesOk h.1.2 c I)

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
  refine secRefinesH_of_funcSim (R := fun I => Rel.eqSub (HLang (S'.update pre).ctx I))
    (fun _ _ => ()) (fun _ _ => rfl)
    (fun I out out₀ hh => by
      have : out = out₀ := hh
      subst this
      exact H.OutRefines.refl _) rfl rfl rfl rfl fun g f' hg => ?_
  have hname : f'.name = g := by
    have := List.find?_some hg
    simpa using this
  have hup : (S'.update pre).module.func? g = some ((pre.find? (·.name == g)).getD f') := by
    simp only [HSection.update, HModule.update_func?, hg, Option.map_some, hname]
  cases hf : pre.find? (·.name == g) with
  | none =>
    rw [hf] at hup
    exact ⟨f', hup, fun I => FuncSim.refl (fundH (S'.update pre).ctx I) f' _⟩
  | some f =>
    rw [hf] at hup
    refine ⟨f, hup, fun I => ?_⟩
    have hmem := List.mem_of_find?_eq_some hf
    have hfn : f.name = g := by simpa using List.find?_some hf
    have hok := List.all_eq_true.mp h f hmem
    simp only [hfn, hg] at hok
    rcases Bool.or_eq_true_iff.1 hok with hd | hc
    · have := of_decide_eq_true hd
      subst this
      exact FuncSim.refl (fundH (S'.update pre).ctx I) f' _
    · exact checkFunc_sound hc (S'.update pre).ctx I rfl rfl (AdceH.declared_symbols S') _

/-- The object `h'`, with the functions `init` and `runtime` put back in its sections, is refined by `h'`, when `checkUpdate`
    accepts them.  Unconditional: no fact about the calldata or the code. -/
theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' := by
  simp only [checkUpdate, Bool.and_eq_true] at he
  exact ObjRefines.of_secs (secCheckUpdate_sound he.1) (secCheckUpdate_sound he.2)

/-! ## Why a pair is refused

For the tests and the corpus counts; nothing is proved about it (the tests check that it agrees with the check). -/

/-- The kind of an instruction, for a reason. -/
def instKind : HInst → String
  | .gep _ (.var _) idxs => if idxs.all LicmHoist.isImm then "a gep" else "a gep with a variable index"
  | .gep .. => "a gep of an immediate"
  | .base (.symAddr _) => "a sym_addr"
  | .base (.isZero _) => "an is_zero"
  | .base (.bin ..) => "an arithmetic instruction"
  | .base (.cmp ..) => "a comparison"
  | .base (.cast ..) => "a cast"
  | .base (.mload ..) => "an mload"
  | .base (.call ..) => "a call"
  | .base (.select ..) => "a select"
  | .base (.not _) | .base (.neg _) => "a not or neg"
  | .base (.evm ..) => "an evm instruction"
  | _ => "another instruction"

/-- Why the entry `w ↦ o` of `L` is not well formed in `f` (`aliasesOk`), as a short reason. -/
def whyEntry (f : HFunc) (L : List (Nat × Operand)) (p : Nat × Operand) : Option String :=
  match p.2 with
  | .imm .. => some s!"v{p.1} is replaced by an immediate"
  | .var v =>
    match locate f p.1 with
    | none => some s!"v{p.1}, replaced by v{v}, is defined by no statement"
    | some (b, k, sw) =>
      match sw.dsts with
      | [(_, ty)] =>
        if !classOk (Cfg.declsOf f) sw.inst then
          some s!"v{p.1}, replaced by v{v}, is {instKind sw.inst}, not a gep of a variable base with immediate indices, a sym_addr, or an is_zero of a variable declared narrower than 256 bits"
        else if !f.blocks.any (fun b' => b'.body.any fun sv =>
            decide (sv.dsts = [(v, ty)]) && decide (sv.inst = sw.inst.mapOps (aliasOp L)) && classOk (Cfg.declsOf f) sv.inst) then
          some s!"v{v} is not the same instruction as v{p.1} (another operand, index, symbol or type), so it cannot replace it"
        else if !Steps.useOk (Steps.defsOf f.skel) f.dom b k (.var v) then
          some s!"v{v} is not in scope where v{p.1} is defined (it does not dominate it, or comes after it)"
        else none
      | _ => some s!"v{p.1}, replaced by v{v}, has not exactly one result"

/-- Why `checkFunc structs globals syms f f'` refuses the pair, as a short reason. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (f f' : HFunc) : Option String :=
  let L := aliasesOf f f'
  let D := defMap f'
  let D₀ := defMap f
  if !hPre f then some "the input is not in strict SSA form"
  else if f'.blocks.map (·.id) != f.blocks.map (·.id) then some "the blocks differ (a block is added, removed or reordered)"
  else if f.blocks.any (fun b => b.phis.any fun φ => (D.find? φ.dst).isNone) then some "a phi is removed"
  else if f'.blocks.any (fun b => b.phis.any fun φ => (D₀.find? φ.dst).isNone) then some "a phi is inserted"
  else if f'.blocks.any (fun b => b.body.any fun s => s.dsts.any fun d => (D₀.find? d.1).isNone) then
    some "a statement is inserted (it defines a value the input lacks)"
  else
    (f.blocks.findSome? fun b => b.body.findSome? fun s =>
      if s.dsts.all (fun d => (D.find? d.1).isSome) then none else
      match s.dsts with
      | [(w, _)] => if classOk (Cfg.declsOf f) s.inst then none else
        some s!"v{w} is removed and is {instKind s.inst}, not a gep of a variable base with immediate indices, a sym_addr, or an is_zero of a variable declared narrower than 256 bits"
      | _ => some "a removed statement has not exactly one result") <|>
    L.findSome? (whyEntry f L) <|>
    (AdceH.whyFuncS structs globals syms (mapFunc L f) f').map fun r =>
      s!"the output is not the input with the aliases substituted and the lost statements removed (AdceH): {r}"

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

end Fe.Sonatina.Stage3.Place.Gvn
