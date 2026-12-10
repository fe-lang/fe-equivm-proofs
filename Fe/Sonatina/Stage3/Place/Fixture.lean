import Fe.Sonatina.Stage3.Place.Check
import Fe.Sonatina.Stage3.Place.Read
import Fe.Sonatina.H.Parse

/-!
# Fixtures for the S14 check

`place_fixture name "sidecar" "section"` defines, from a sidecar file of version 13 (path from
the project root), `name.src : HSection` (the section's `source_ir`, read by
`H.Parse.objectOfSidecar`), `name.low : Module` (the lowered machine IR, `s.asLowered`),
`name.efp : Option Nat` and `name.rec : Record` (the section's placement record, read by
`placementOf`, its hints filled in, `Record.withHints`), for tests that run `Place.check` in the
kernel.  `slice1_fixture name "sidecar"` defines the arguments of `slice1_sound` from a sidecar
file, and `hex_bytes name "file"` the bytes of a `.bin` file, for the examples (`Examples.lean`).
-/

namespace Fe.Sonatina.Stage3.Place

open Lean Elab Command Fe.Sonatina.H

deriving instance Lean.ToExpr for DivOvfOp
deriving instance Lean.ToExpr for AggArg
deriving instance Lean.ToExpr for HInst
deriving instance Lean.ToExpr for HTerm
deriving instance Lean.ToExpr for HStmt
deriving instance Lean.ToExpr for HBlock
deriving instance Lean.ToExpr for HFunc
deriving instance Lean.ToExpr for GInit
deriving instance Lean.ToExpr for HGlobal
deriving instance Lean.ToExpr for HModule
deriving instance Lean.ToExpr for HSection
deriving instance Lean.ToExpr for H.Object
deriving instance Lean.ToExpr for Loc
deriving instance Lean.ToExpr for FixedRule
deriving instance Lean.ToExpr for Malloc
deriving instance Lean.ToExpr for FuncRec
deriving instance Lean.ToExpr for Record

/-- What a fixture defines: a section, its lowered machine IR and entry free pointer, a record. -/
def fixtureOf (text sec : String) : Except String (HSection × Module × Option Nat × Record) := do
  let h ← H.Parse.objectOfSidecar text
  let s ← Parse.parseSidecar text
  let r := (← placementOf text sec).record
  let src := if sec == "init" then h.init else h.runtime
  let low := s.asLowered.machineOf sec
  return (src, low, ((s.section? sec).bind (·.lowering)).bind (·.entryFreePtr),
    r.withHints src low)

private def defConst (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addAndCompile <| .defnDecl
    { name, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe }

/-- Rewrite long `List.cons` chains into balanced binary trees of `List.append` so the kernel
    typechecks large fixture terms without hitting default recursion depth limits. -/
private partial def balanceLists (e : Expr) : Expr :=
  if e.isAppOfArity ``List.cons 3 then
    let u := e.getAppFn.constLevels!
    let α := e.getAppArgs[0]!
    let (elems, tail) := peel e #[]
    if elems.size ≤ 32 then
      rebuild elems (balanceLists tail) u α
    else
      let balanced := mkBalanced elems 0 elems.size u α
      if tail.isAppOfArity ``List.nil 1 then balanced
      else mkApp3 (mkConst ``List.append u) α balanced (balanceLists tail)
  else
    match e with
    | .app f a => .app (balanceLists f) (balanceLists a)
    | .lam n t b bi => .lam n (balanceLists t) (balanceLists b) bi
    | .forallE n t b bi => .forallE n (balanceLists t) (balanceLists b) bi
    | .letE n t v b nd => .letE n (balanceLists t) (balanceLists v) (balanceLists b) nd
    | .mdata d b => .mdata d (balanceLists b)
    | .proj n i s => .proj n i (balanceLists s)
    | _ => e
where
  peel (cur : Expr) (acc : Array Expr) : Array Expr × Expr :=
    if cur.isAppOfArity ``List.cons 3 then
      let args := cur.getAppArgs
      peel args[2]! (acc.push (balanceLists args[1]!))
    else (acc, cur)
  rebuild (elems : Array Expr) (tail : Expr) (u : List Level) (α : Expr) : Expr :=
    elems.foldr (init := tail) fun hd tl => mkApp3 (mkConst ``List.cons u) α hd tl
  mkBalanced (elems : Array Expr) (lo hi : Nat) (u : List Level) (α : Expr) : Expr :=
    if hi - lo ≤ 32 then
      let nil := mkApp (mkConst ``List.nil u) α
      (elems.extract lo hi).foldr (init := nil) fun hd tl =>
        mkApp3 (mkConst ``List.cons u) α hd tl
    else
      let mid := (lo + hi) / 2
      mkApp3 (mkConst ``List.append u) α
        (mkBalanced elems lo mid u α) (mkBalanced elems mid hi u α)

/-- Add a kernel-only fixture constant without invoking the code generator (`noncomputable`). -/
private def defConstKernel (name : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl
    { name, levelParams := [], type := ty, value := balanceLists val, hints := .abbrev, safety := .safe }

/-- `place_fixture name "sidecar" "section"`. -/
elab "place_fixture " name:ident path:str sec:str : command => do
  let text ← IO.FS.readFile path.getString
  match fixtureOf text sec.getString with
  | .error e => throwError "{path.getString}: {e}"
  | .ok (src, low, efp, r) =>
    let n := (← getCurrNamespace) ++ name.getId
    defConst (n ++ `src) (mkConst ``HSection) (toExpr src)
    defConst (n ++ `low) (mkConst ``Module) (toExpr low)
    defConst (n ++ `efp) (toTypeExpr (Option Nat)) (toExpr efp)
    defConst (n ++ `rec) (mkConst ``Record) (toExpr r)

/-- What `slice1_sound` takes of a sidecar: the sidecar, its handover object, and the placement
    records of its runtime and init sections, each with its hints filled in against its section of
    the object and the section's lowered machine IR. -/
def slice1FixtureOf (text : String) : Except String (Sidecar × H.Object × Record × Record) := do
  let s ← Parse.parseSidecar text
  let h ← H.Parse.objectOfSidecar text
  let recOf (sec : String) (hs : HSection) : Except String Record := do
    return (← placementOf text sec).record.withHints hs (s.asLowered.machineOf sec)
  return (s, h, ← recOf "runtime" h.runtime, ← recOf "init" h.init)

/-- `slice1_fixture name "sidecar"` defines, from a sidecar file of version 13 (path from the
    project root), `name.s : Sidecar` (`Parse.parseSidecar`), `name.h : H.Object`
    (`H.Parse.objectOfSidecar`), and `name.rr`, `name.ri : Record`, the placement records of its
    runtime and init sections (`placementOf`, `Record.withHints`): the arguments of
    `slice1_sound`. -/
elab "slice1_fixture " name:ident path:str : command => do
  let text ← IO.FS.readFile path.getString
  match slice1FixtureOf text with
  | .error e => throwError "{path.getString}: {e}"
  | .ok (s, h, rr, ri) =>
    let n := (← getCurrNamespace) ++ name.getId
    defConstKernel (n ++ `s) (mkConst ``Sidecar) (toExpr s)
    defConstKernel (n ++ `h) (mkConst ``H.Object) (toExpr h)
    defConstKernel (n ++ `rr) (mkConst ``Record) (toExpr rr)
    defConstKernel (n ++ `ri) (mkConst ``Record) (toExpr ri)

/-- `hex_bytes name "file"` defines `name : ByteArray`, the bytes of a file of hex digits such as
    a `.bin` file the compiler writes (path from the project root), surrounding whitespace
    ignored. -/
elab "hex_bytes " name:ident path:str : command => do
  let text ← IO.FS.readFile path.getString
  match Parse.hexBytes text.trimAscii.toString with
  | .error e => throwError "{path.getString}: {e}"
  | .ok b =>
    let nm := (← getCurrNamespace) ++ name.getId
    if b.size ≤ 2048 then defConst nm (mkConst ``ByteArray) (balanceLists (toExpr b))
    else defConstKernel nm (mkConst ``ByteArray) (toExpr b)

end Fe.Sonatina.Stage3.Place
