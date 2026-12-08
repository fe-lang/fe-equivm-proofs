import Fe.Sonatina.Stage3.Steps.LsPlan

/-!
# Dead stores into write-only roots: the check (`s3/loops`, `load_store`, hop 3)

`deadOk structs D f f'`: `f'` is `f` with some `mstore`s and `obj.store`s removed, each at an address of `D` (the values derived from the write-only
roots: `LsPlan.deadVals`), and no store at such an address is left.  `D` is a claim the check verifies: `rootsOk` (every value
of `D` is a root or the result of an address statement of a value of `D`) and `LsPlan.usesOk` (the values of `D` are used
only as the base of such a statement and as the address of an `mstore` or `obj.store`, never read, stored, passed, returned or branched on).
-/

namespace Fe.Sonatina.Stage3.Place.LsDead

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.MemAvail Fe.Sonatina.Cfg.AdceH
open Fe.Sonatina.Stage3.Place.LsPlan

/-- A store the input never gets stuck at: an `mstore` at a value or an aggregate type of H, or an `obj.store` at a type of H,
    a value declared at that type (or an immediate that fits it), no result. -/
def storeOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [], .base (.mstore _ v ty) => (Ty.value ty || Ty.hType structs sizeFuel ty) && argOk structs decls ty (.op v)
  | [], .objStore ty _ v => Ty.hType structs sizeFuel ty && argOk structs decls ty (.op v)
  | _, _ => false

/-- Every value of `D` is a root or the result of an address statement whose base is in `D`. -/
def rootsOk (structs : List (String × List Ty)) (f : HFunc) (D : List Nat) : Bool :=
  D.all fun y => match defStmt f y with
    | some s => isRoot s || (match addrStep structs s with
        | some (.gep a _ _) | some (.cast _ a _) => D.contains a
        | none => false)
    | none => false

/-- `f'` is `f` with dead stores at addresses of `D` removed, and none left. -/
def deadOk (structs : List (String × List Ty)) (D : List Nat) (f f' : HFunc) : Bool :=
  hPre f && rootsOk structs f D && usesOk structs D f && f'.name == f.name && decide (f'.params = f.params) &&
    decide (f'.rets = f.rets) && f'.blocks.length == f.blocks.length &&
    (f'.blocks.zip f.blocks).all fun p =>
      p.1.id == p.2.id && decide (p.1.phis = p.2.phis) && decide (p.1.term = p.2.term) &&
        mergeOk (fun s => isDeadStore D s && storeOk structs f.decls s) p.2.body p.1.body &&
        p.1.body.all (fun s => !isDeadStore D s)

end Fe.Sonatina.Stage3.Place.LsDead
