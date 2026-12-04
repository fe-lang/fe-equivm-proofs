import Lean
import Lean.Data.Json
import Fe.Sonatina.H.Parse
import Fe.Sonatina.Stage3.Place.Fixture
import Fe.Sonatina.Stage3.Steps.AdceVia
import Fe.Sonatina.Stage3.Steps.AdceNorm

/-!
# The kernel's cost of the checks of `evm_legalize_adce` (`s3/adce3`)

`lake lean scripts/AdceNormKernel.lean`: `adce_pairs name "sidecar"` defines, for each section of a sidecar
(version 11), `name.<section>.structs` and `name.<section>.pairs`: the struct types at the pass and the
function pairs the pass `evm_legalize_adce` lists (the function before the step and its `out`; as
`scripts/AdceNormCount.lean` builds them).  The theorems decide, by the kernel, that the check the frame used
(`AdceH`, or `AdceVia` where the block list changed) and `AdceNorm` accept every pair of FeERC20's two sections
(corpus v18, `-O0`); `set_option profiler true` prints the time of each.
-/

open Lean Elab Command Fe.Sonatina Fe.Sonatina.H

namespace Fe.Sonatina.Stage3.Place.AdceNormKernel

def adcePairs (pre : Json) :
    Except String (String × List (String × String × String)) := do
  let lowered ← pre.getObjValAs? (Array Json) "lowered"
  let mut cur : List (String × String) := []
  for f in lowered do
    cur := cur ++ [(← f.getObjValAs? String "func", ← f.getObjValAs? String "text")]
  let mut decls := (pre.getObjValAs? String "start_decls").toOption.getD ""
  let mut out : List (String × String × String) := []
  for p in ← pre.getObjValAs? (Array Json) "passes" do
    let kind ← p.getObjValAs? String "kind"
    for a in (p.getObjValAs? (Array Json) "added").toOption.getD #[] do
      cur := cur ++ [(← a.getObjValAs? String "func", ← a.getObjValAs? String "text")]
    for r in (p.getObjValAs? (Array String) "removed").toOption.getD #[] do
      cur := cur.filter (·.1 != r)
    if let some d := (p.getObjValAs? String "decls").toOption then decls := d
    for st in ← p.getObjValAs? (Array Json) "steps" do
      for fn in ← st.getObjValAs? (Array Json) "funcs" do
        let o ← fn.getObjVal? "out"
        let name ← o.getObjValAs? String "func"
        let text ← o.getObjValAs? String "text"
        if kind == "evm_legalize_adce" then out := out ++ [(name, (cur.lookup name).getD "", text)]
        cur := cur.map fun (n, t) => if n == name then (n, text) else (n, t)
    if kind == "evm_legalize_adce" then break
  return (decls, out)

def readFunc (text : String) : Except String HFunc := do
  let m ← H.Parse.parseSnapshot text
  match m.funcs with
  | [f] => return f
  | _ => throw "a snapshot of one function"

private def defConst (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl
    { name, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }

elab "adce_pairs " name:ident path:str : command => do
  let text ← IO.FS.readFile path.getString
  let json ← match Json.parse text with | .ok j => pure j | .error e => throwError e
  let sections ← match json.getObjValAs? (Array Json) "sections" with
    | .ok s => pure s | .error e => throwError e
  for s in sections do
    let sname ← match s.getObjValAs? String "name" with | .ok n => pure n | .error e => throwError e
    let r : Except String _ := do
      let low ← s.getObjVal? "lowering"
      let (decls, prs) ← adcePairs (← low.getObjVal? "pre_machine_steps")
      let structs := (← H.Parse.parseModule decls).structs
      let mut pairs : List (HFunc × HFunc) := []
      for (_, before, after) in prs do
        pairs := pairs ++ [(← readFunc before, ← readFunc after)]
      return (structs, pairs)
    match r with
    | .error e => throwError "{path.getString} {sname}: {e}"
    | .ok (structs, pairs) =>
      let n := (← getCurrNamespace) ++ name.getId ++ Name.mkSimple sname
      defConst (n ++ `structs) (toTypeExpr (List (String × List Ty))) (toExpr structs)
      defConst (n ++ `pairs) (toTypeExpr (List (HFunc × HFunc))) (toExpr pairs)

end Fe.Sonatina.Stage3.Place.AdceNormKernel

namespace Fe.Sonatina.Stage3.Place.AdceNormKernel

open Fe.Sonatina.Cfg

set_option maxRecDepth 1000000

adce_pairs FeERC20 "Fe/Sonatina/Stage3/Steps/S13Tests/FeERC20.O0.sidecar.json"

/-- The check the frame used. -/
def oldCheck (structs : List (String × List Ty)) (f f' : HFunc) : Bool :=
  if f'.blocks.length == f.blocks.length then AdceH.checkFunc structs [] f f'
  else AdceVia.checkFunc structs [] f f'

set_option Elab.async false
set_option profiler true
set_option profiler.threshold 50

#eval IO.println "--- old_runtime"

theorem old_runtime : FeERC20.runtime.pairs.all (fun p => decide (p.2 = p.1) ||
    oldCheck FeERC20.runtime.structs p.1 p.2) = true := by decide +kernel

#eval IO.println "--- new_runtime"

theorem new_runtime : FeERC20.runtime.pairs.all (fun p => decide (p.2 = p.1) ||
    AdceNorm.checkFunc FeERC20.runtime.structs [] p.1 p.2) = true := by decide +kernel

#eval IO.println "--- old_init"

theorem old_init : FeERC20.init.pairs.all (fun p => decide (p.2 = p.1) ||
    oldCheck FeERC20.init.structs p.1 p.2) = true := by decide +kernel

#eval IO.println "--- new_init"

theorem new_init : FeERC20.init.pairs.all (fun p => decide (p.2 = p.1) ||
    AdceNorm.checkFunc FeERC20.init.structs [] p.1 p.2) = true := by decide +kernel


end Fe.Sonatina.Stage3.Place.AdceNormKernel
