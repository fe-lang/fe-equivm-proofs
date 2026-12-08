import Fe.Sonatina.Stage3.Steps.InlineSplit
import Fe.Sonatina.Stage3.Steps.ModRead
import Fe.Sonatina.Stage3.Steps.S13Examples
import Fe.Sonatina.Stage3.Steps.SelectExamples

/-!
# Kernel instances of `ModOpt.check` in parts (`s4/inline`)

`inline_instance X "sidecar"` reads a sidecar of version 14 (`ModRead.recordOf`, `Select.moduleOfUnoptimized`,
`Select.moduleOf`) and proves `X.modopt_check : ModOpt.check X.U X.M X.mo [] [] = true` from declarations the kernel checks one
at a time, so that it frees its caches between them (`InlineSplit.lean`).  `X.modopt_check` is the module optimizer's
slice alone (`ModOpt.check`, under the empty symbol tables, which it does not read), not `slice3g_sound`.  The parts:

- constants: the modules `X.U`, `X.M`; each pass `X.p{j}` (an inline pass with its sub `X.s{j}`, its sites `X.site{j}_{k}`,
  its dropped `X.D{j}` and added `X.A{j}`); the record `X.mo`, the list of the passes; the object after each pass `X.h{j}`
  (`X.h{n}` the object `M` denotes, `X.h{j}` the pass `j` put back on `X.h{j+1}`);
- for each pass not inlining anything, `X.ok{j} : ModOpt.passOk X.h{j+1} X.p{j} = true` by `decide +kernel`;
- for an inline pass: the module and the accepted names after every site, `X.M{j}_{k}` (each function a constant
  `X.fn{i}`, shared between consecutive modules) and `X.okl{j}_{k}`; one theorem per site, `replayOk` of the site from
  the module before it to the one after it, by the kernel's definitional equality; their composition `X.chain{j}`; the
  checks around the replay by `decide +kernel`; and `X.ok{j}` from them (`passOk_inline`, `stepWhy_of`,
  `secWhy_of_replay`);
- `X.checkFrom`, from the passes' theorems (`checkFrom_cons_of`), `X.select`, the selection of `U` by `decide +kernel`,
  and `X.modopt_check` (`check_of_checkFrom`).

The parts are ordinary declarations, each checked by the kernel; the elaborator only computes the intermediate values
(and the command fails if a site does not replay).
-/

namespace Fe.Sonatina.Stage3.Place.Inline.Instance

open Lean Elab Command Meta Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

deriving instance Lean.ToExpr for ModOpt.Pass

private def defConst (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl
    { name, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }

private def addThm (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type := ty, value := val }

private def listOf (ty : Expr) (es : List Expr) : Expr :=
  es.foldr (fun e acc => mkApp3 (mkConst ``List.cons [.zero]) ty e acc) (mkApp (mkConst ``List.nil [.zero]) ty)

private def exTy : Expr :=
  mkApp2 (mkConst ``Except [.zero, .zero]) (mkConst ``String)
    (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``HModule)
      (mkApp (mkConst ``List [.zero]) (mkConst ``String)))

private def okExpr (M ok : Expr) : Expr :=
  mkApp3 (mkConst ``Except.ok [.zero, .zero]) (mkConst ``String)
    (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``HModule) (mkApp (mkConst ``List [.zero]) (mkConst ``String)))
    (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``HModule) (mkApp (mkConst ``List [.zero]) (mkConst ``String))
      M ok)

private def replayOkE (M ok : Expr) (i : Nat) (ss : Expr) : Expr :=
  mkApp4 (mkConst ``Inline.replayOk) M ok (toExpr i) ss

private def eqE (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [.succ .zero]) exTy a b

/-- Elaborate a command; time it. -/
private def timed (what : String) (stx : CommandElabM Syntax) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  elabCommand (← stx)
  IO.println s!"{what}: {(← IO.monoMsNow) - t0} ms"

/-- `inline_instance X "sidecar"`. -/
elab "inline_instance " x:ident path:str : command => do
  let text ← IO.FS.readFile path.getString
  let (mo, U, M) ← match ModRead.recordOf text, Select.moduleOfUnoptimized text, Select.moduleOf text with
    | .ok (_, mo), .ok U, .ok M => pure (mo, U, M)
    | .error e, _, _ | _, .error e, _ | _, _, .error e => throwError "{path.getString}: {e}"
  let base := (← getCurrNamespace) ++ x.getId
  let nm (s : String) : Name := base ++ Name.mkSimple s
  -- the theorems are elaborated in the current namespace: their names relative to it
  let id (s : String) : Ident := mkIdent (x.getId ++ Name.mkSimple s)
  defConst (nm "U") (mkConst ``Select.Handover) (toExpr U)
  defConst (nm "M") (mkConst ``Select.Handover) (toExpr M)
  -- the passes: an inline pass with sites as its parts, the others as they are
  let mut passes : Array Expr := #[]
  let mut inl : Array (Nat × Group.Sub × Prune.Dropped) := #[]
  for (p, j) in mo.zipIdx do
    match p.step with
    | .step ⟨[s], D, A⟩ =>
      if p.name == "inline" && !s.facts.sites.isEmpty then
        for (site, k) in s.facts.sites.zipIdx do
          defConst (nm s!"site{j}_{k}") (mkConst ``OptFacts.InlineSite) (toExpr site)
        let sites := listOf (mkConst ``OptFacts.InlineSite)
          ((List.range s.facts.sites.length).map fun k => mkConst (nm s!"site{j}_{k}"))
        let facts := mkApp3 (mkConst ``OptFacts.SubFacts.mk) (toExpr s.facts.init) (toExpr s.facts.runtime) sites
        defConst (nm s!"s{j}") (mkConst ``Group.Sub) (mkApp3 (mkConst ``Group.Sub.mk) (toExpr s.kind) (toExpr s.changed) facts)
        defConst (nm s!"D{j}") (mkConst ``Prune.Dropped) (toExpr D)
        defConst (nm s!"A{j}") (mkConst ``Clone.Added) (toExpr A)
        let ch := mkApp3 (mkConst ``Group.Changed.mk) (listOf (mkConst ``Group.Sub) [mkConst (nm s!"s{j}")])
          (mkConst (nm s!"D{j}")) (mkConst (nm s!"A{j}"))
        defConst (nm s!"p{j}") (mkConst ``ModOpt.Pass)
          (mkApp2 (mkConst ``ModOpt.Pass.mk) (toExpr p.name) (mkApp2 (mkConst ``Early.Head.Slot.step) (mkConst ``Group.Changed) ch))
        inl := inl.push (j, s, D)
      else defConst (nm s!"p{j}") (mkConst ``ModOpt.Pass) (toExpr p)
    | _ => defConst (nm s!"p{j}") (mkConst ``ModOpt.Pass) (toExpr p)
    passes := passes.push (mkConst (nm s!"p{j}"))
  defConst (nm "mo") (mkConst ``ModOpt.Rec) (listOf (mkConst ``ModOpt.Pass) passes.toList)
  -- the objects after each pass, from the end back
  let n := mo.length
  let symNil := toExpr ([] : List (String × Nat × Nat))
  defConst (nm s!"h{n}") (mkConst ``H.Object) (mkApp3 (mkConst ``ModOpt.objOf) (mkConst (nm "M")) symNil symNil)
  for j in (List.range n).reverse do
    defConst (nm s!"h{j}") (mkConst ``H.Object)
      (mkApp4 (mkConst ``Early.Head.Slot.apply) (mkConst ``Group.Changed) (mkConst ``Group.Changed.before)
        (mkApp (mkConst ``ModOpt.Pass.step) (mkConst (nm s!"p{j}"))) (mkConst (nm s!"h{j+1}")))
  -- each pass at the object after it
  let mut fnames : Array (HFunc × Name) := #[]
  for j in (List.range n).reverse do
    let some (_, s, D) := inl.find? (·.1 == j) | do
      timed s!"pass {j}" `(theorem $(id s!"ok{j}") : ModOpt.passOk $(id s!"h{j+1}") $(id s!"p{j}") = true := by
        decide +kernel)
    -- the replay of the inline pass, in the elaborator, from the module the checker starts from
    let hAfter := (mo.drop (j + 1)).foldr (fun p h => p.step.apply Group.Changed.before h) (ModOpt.objOf M [] [])
    let S := hAfter.runtime
    let L := s.changed.runtime
    let M0 := (Prune.addFuncs S D.runtime).module.updateF L
    let ss := s.facts.sites
    defConst (nm s!"M{j}_0") (mkConst ``HModule)
      (mkApp2 (mkConst ``HModule.updateF)
        (mkApp (mkConst ``HSection.module) (mkApp2 (mkConst ``Prune.addFuncs)
          (mkApp (mkConst ``H.Object.runtime) (mkConst (nm s!"h{j+1}")))
          (mkApp (mkConst ``Prune.Dropped.runtime) (mkConst (nm s!"D{j}")))))
        (mkApp (mkConst ``Pre.Changed.runtime) (mkApp (mkConst ``Group.Sub.changed) (mkConst (nm s!"s{j}")))))
    defConst (nm s!"okl{j}_0") (mkApp (mkConst ``List [.zero]) (mkConst ``String)) (toExpr ([] : List String))
    let mut Mc := M0
    let mut ok : List String := []
    let t0 ← IO.monoMsNow
    for (site, k) in ss.zipIdx do
      match Inline.site Mc ok site with
      | .error e => throwError "pass {j}, site {k}: {e}"
      | .ok (M', ok') =>
        Mc := M'
        ok := ok'
        let mut refs : Array Expr := #[]
        for f in M'.funcs do
          match fnames.find? (·.1 == f) with
          | some (_, fn) => refs := refs.push (mkConst fn)
          | none =>
            let fn := nm s!"fn{fnames.size}"
            defConst fn (mkConst ``HFunc) (toExpr f)
            fnames := fnames.push (f, fn)
            refs := refs.push (mkConst fn)
        defConst (nm s!"M{j}_{k+1}") (mkConst ``HModule)
          (mkApp4 (mkConst ``HModule.mk) (toExpr M'.structs) (listOf (mkConst ``HFunc) refs.toList)
            (toExpr M'.fixedLimit) (toExpr M'.globals))
        defConst (nm s!"okl{j}_{k+1}") (mkApp (mkConst ``List [.zero]) (mkConst ``String)) (toExpr ok')
    IO.println s!"pass {j}: {ss.length} sites replayed in the elaborator, {fnames.size} function constants, {(← IO.monoMsNow) - t0} ms"
    -- one theorem per site, and the steps between consecutive sites
    let sitesE := mkApp (mkConst ``OptFacts.SubFacts.sites) (mkApp (mkConst ``Group.Sub.facts) (mkConst (nm s!"s{j}")))
    let dropE (k : Nat) : Expr := mkApp3 (mkConst ``List.drop [.zero]) (mkConst ``OptFacts.InlineSite) (toExpr k) sitesE
    let t1 ← IO.monoMsNow
    let mut chain : Option Expr := none
    for k in (List.range ss.length).reverse do
      let Mk := mkConst (nm s!"M{j}_{k}")
      let okk := mkConst (nm s!"okl{j}_{k}")
      let Mk' := mkConst (nm s!"M{j}_{k+1}")
      let okk' := mkConst (nm s!"okl{j}_{k+1}")
      let one := listOf (mkConst ``OptFacts.InlineSite) [mkConst (nm s!"site{j}_{k}")]
      let rhs := okExpr Mk' okk'
      addThm (nm s!"r{j}_{k}") (eqE (replayOkE Mk okk k one) rhs) (mkApp2 (mkConst ``Eq.refl [.succ .zero]) exTy rhs)
      -- replayOk at k of the sites from k on = replayOk at k+1 of the sites from k+1 on
      let lhsK := replayOkE Mk okk k (dropE k)
      let lhsK1 := replayOkE Mk' okk' (k + 1) (dropE (k + 1))
      addThm (nm s!"st{j}_{k}") (eqE lhsK lhsK1)
        (mkAppN (mkConst ``Inline.replayOk_append) #[Mk, okk, toExpr k, one, Mk', okk', mkConst (nm s!"r{j}_{k}"), dropE (k + 1)])
      let fin := okExpr (mkConst (nm s!"M{j}_{ss.length}")) (mkConst (nm s!"okl{j}_{ss.length}"))
      let tail := chain.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) exTy fin)
      chain := some (mkAppN (mkConst ``Eq.trans [.succ .zero]) #[exTy, lhsK, lhsK1, fin, mkConst (nm s!"st{j}_{k}"), tail])
    let fin := okExpr (mkConst (nm s!"M{j}_{ss.length}")) (mkConst (nm s!"okl{j}_{ss.length}"))
    addThm (nm s!"chain{j}") (eqE (replayOkE (mkConst (nm s!"M{j}_0")) (mkConst (nm s!"okl{j}_0")) 0 sitesE) fin)
      (chain.getD (mkApp2 (mkConst ``Eq.refl [.succ .zero]) exTy fin))
    IO.println s!"pass {j}: {ss.length} site theorems and the chain, {(← IO.monoMsNow) - t1} ms"
    -- the checks around the replay, and the pass
    let h1 := id s!"h{j+1}"
    let sj := id s!"s{j}"
    let Dj := id s!"D{j}"
    let Mf := id s!"M{j}_{ss.length}"
    timed s!"pass {j} secCheck" `(theorem $(id s!"sec{j}") :
      Prune.secCheck (H.Object.runtime $h1) (Prune.Dropped.runtime $Dj) = true := by decide +kernel)
    timed s!"pass {j} callers" `(theorem $(id s!"callers{j}") :
      ($sj).facts.sites.find? (fun s => !(($sj).changed.runtime ++ ($Dj).runtime).any (nameEq ·.name s.caller)) = none := by
        decide +kernel)
    timed s!"pass {j} final" `(theorem $(id s!"final{j}") :
      ($sj).changed.runtime.find? (fun f => !((H.Object.runtime $h1).module.funcN f.name).all
        fun f' => decide (($Mf).funcN f.name = some f')) = none := by decide +kernel)
    timed s!"pass {j} sections" `(theorem $(id s!"sections{j}") :
      (decide ((H.Object.init $h1).module = (H.Object.runtime $h1).module) &&
        decide (($sj).changed.init = ($sj).changed.runtime) && decide (($Dj).init = ($Dj).runtime)) = true := by
          decide +kernel)
    timed s!"pass {j} added" `(theorem $(id s!"added{j}") : ($(id s!"A{j}")).isEmpty = true := by decide +kernel)
    timed s!"pass {j}" `(theorem $(id s!"ok{j}") : ModOpt.passOk $h1 $(id s!"p{j}") = true :=
      Inline.passOk_inline rfl (Inline.stepWhy_of $h1 $(id s!"added{j}") rfl
        (Inline.secWhy_of_replay $(id s!"sec{j}") $(id s!"callers{j}") (Inline.replay_of_replayOk $(id s!"chain{j}"))
          $(id s!"final{j}")) $(id s!"sections{j}")))
  -- the passes from the end back, the selection, the record
  let mut hc ← `(term| (rfl : ModOpt.checkFrom [] $(id s!"h{n}") = some $(id s!"h{n}")))
  for j in (List.range n).reverse do
    hc ← `(term| Inline.checkFrom_cons_of $hc $(id s!"ok{j}"))
  timed "checkFrom" `(theorem $(id "checkFrom") : ModOpt.checkFrom $(id "mo") (ModOpt.objOf $(id "M") [] []) = some $(id "h0") :=
    $hc)
  timed "select" `(theorem $(id "select") :
    Select.check ($(id "U")).module ($(id "U")).initEntry ($(id "U")).runtimeEntry $(id "h0") = true := by decide +kernel)
  timed "modopt_check" `(theorem $(id "modopt_check") : ModOpt.check $(id "U") $(id "M") $(id "mo") [] [] = true :=
    Inline.check_of_checkFrom rfl rfl $(id "checkFrom") $(id "select"))
  addDocStringCore (nm "modopt_check") s!"`ModOpt.check` of the record of `{path.getString}`: the module optimizer takes \
    `ir_unoptimized` to `ir` (the optimizer's slice alone, not the chain below it).  By `inline_instance`."

end Fe.Sonatina.Stage3.Place.Inline.Instance
