import Fe.Sonatina.Stage3.Steps.ObjLsCheck
import Fe.Sonatina.Stage3.Steps.LsCover

/-!
# Lightweight `ObjSplit` checker definitions

Pure executable definitions for `ObjSplit.splitOk` (splitting an aggregate `obj.store T ptr (agg.make T ...)`
into per-field `obj.proj` + `obj.store` statements) and the untrusted builder `ObjSplit.splitFunc`,
with zero dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.ObjSplit

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Match the `2 * fts.length` statements for fields `idx, idx + 1, ...` of `T` stored at `ptr`,
    each a fresh `obj.proj T ptr [idx]` followed by `obj.store ft p v`. Returns the remaining statements. -/
def splitFieldsOk (fids : Steps.NatMap Unit) (T : Ty) (ptr : Operand) :
    Nat → List AggArg → List Ty → List HStmt → Option (List HStmt)
  | _, [], [], rest => some rest
  | idx, .op v :: args, ft :: fts, s1 :: s2 :: rest =>
    match s1.dsts, s1.inst, s2.dsts, s2.inst with
    | [(p, tyP)], .objProj T' ptr' [.imm 256 idx'], [], .objStore ft' (.var p') v' =>
      if tyP == .objRef ft && T' == T && ptr' == ptr && idx' == idx &&
          (fids.find? p).isNone && p' == p && ft' == ft && v' == v then
        splitFieldsOk fids T ptr (idx + 1) args fts rest
      else none
    | _, _, _, _ => none
  | _, _, _, _ => none

/-- Match a block's input body `inp` against its split output body `out`: each statement is either kept
    or is an aggregate `obj.store T ptr (.var m)` (with `m` defined by `agg.make T args`) expanded into
    all its per-field `obj.proj` + `obj.store` pairs. -/
def splitBodyOk (structs : List (String × List Ty)) (dm : Steps.NatMap (Nat × Nat × HStmt))
    (fids : Steps.NatMap Unit) : List HStmt → List HStmt → Bool
  | [], out => out.isEmpty
  | s :: ss, out =>
    if out.head? = some s then
      splitBodyOk structs dm fids ss out.tail
    else
      match s.dsts, s.inst with
      | [], .objStore T ptr (.var m) =>
        if Ty.hType structs H.sizeFuel T && !Ty.value T && (H.sizeOf structs H.sizeFuel T).any (· > 0) then
          match T.fieldTys structs, (dm.find? m).map (·.2.2) with
          | some fts, some sm =>
            if !fts.isEmpty then
              match sm.dsts, sm.inst with
              | [(d, _)], .aggMake T' args =>
                if d == m && T' == T && args.length == fts.length then
                  match splitFieldsOk fids T ptr 0 args fts out with
                  | some rest => splitBodyOk structs dm fids ss rest
                  | none => false
                else false
              | _, _ => false
            else false
          | _, _ => false
        else false
      | _, _ => false

/-- `f_s` is `f` with some aggregate `obj.store`s of `agg.make` values expanded into per-field `obj.proj` + `obj.store`s. -/
def splitOk (structs : List (String × List Ty)) (f f_s : HFunc) : Bool :=
  let dm := f.defMap
  let fids := f.idSet
  hPre f && f_s.name == f.name && decide (f_s.params = f.params) && decide (f_s.rets = f.rets) &&
    f_s.blocks.length == f.blocks.length &&
    (f.blocks.zip f_s.blocks).all fun p =>
      p.2.id == p.1.id && decide (p.2.phis = p.1.phis) && decide (p.2.term = p.1.term) &&
        splitBodyOk structs dm fids p.1.body p.2.body

/-! ## Untrusted builder (`splitFunc`) -/

/-- Fresh `(T, ptr, idx, p)` pairs from `body'` where `p = obj.proj T ptr [idx]` is immediately followed by `obj.store ft p _`. -/
def freshProjStores (fids : Steps.NatMap Unit) : List HStmt → List (Ty × Operand × Nat × Nat)
  | s1 :: s2 :: rest =>
    match s1.dsts, s1.inst, s2.dsts, s2.inst with
    | [(p, tyP)], .objProj T ptr [.imm 256 idx], [], .objStore ft (.var p') _ =>
      if tyP == .objRef ft && p' == p && (fids.find? p).isNone then
        (T, ptr, idx, p) :: freshProjStores fids rest
      else freshProjStores fids (s2 :: rest)
    | _, _, _, _ => freshProjStores fids (s2 :: rest)
  | _ => []

/-- Take the first unused fresh `p` matching `(T, ptr, idx)` from `cands`, returning `some (p, remaining)` or `none`. -/
def takeFresh (T : Ty) (ptr : Operand) (idx : Nat) :
    List (Ty × Operand × Nat × Nat) → Option (Nat × List (Ty × Operand × Nat × Nat))
  | [] => none
  | c :: cs =>
    if c.1 == T && c.2.1 == ptr && c.2.2.1 == idx then some (c.2.2.2, cs)
    else (takeFresh T ptr idx cs).map fun (p, r) => (p, c :: r)

/-- Build the `2 * fts.length` field store statements for `obj.store T ptr (agg.make T args)`. -/
def mkSplitStmts (T : Ty) (ptr : Operand) :
    Nat → List AggArg → List Ty → List (Ty × Operand × Nat × Nat) → Nat →
    Option (List HStmt × List (Ty × Operand × Nat × Nat) × Nat)
  | _, [], [], cands, nextId => some ([], cands, nextId)
  | idx, .op v :: args, ft :: fts, cands, nextId =>
    let (p, cands', nextId') := match takeFresh T ptr idx cands with
      | some (p, r) => (p, r, nextId)
      | none => (nextId, cands, nextId + 1)
    let s1 : HStmt := ⟨[(p, .objRef ft)], .objProj T ptr [.imm 256 idx]⟩
    let s2 : HStmt := ⟨[], .objStore ft (.var p) v⟩
    (mkSplitStmts T ptr (idx + 1) args fts cands' nextId').map fun (rest, cands'', nextId'') =>
      (s1 :: s2 :: rest, cands'', nextId'')
  | _, _, _, _, _ => none

/-- Split aggregate `obj.store`s of `f` that `f'` replaced by per-field `obj.proj` + `obj.store`s. -/
def splitFunc (structs : List (String × List Ty)) (f f' : HFunc) : HFunc :=
  let fids := f.idSet
  let dm := f.defMap
  let B' : Steps.NatMap HBlock := Steps.NatMap.ofList (f'.blocks.map fun b => (b.id, b))
  let top := (f.ids ++ f'.ids).foldl max 0 + 1
  let (blocksRev, _) := f.blocks.foldl (fun (acc : List HBlock × Nat) b =>
    let (bs, nextId) := acc
    match B'.find? b.id with
    | none => (b :: bs, nextId)
    | some b' =>
      let cands0 := freshProjStores fids b'.body
      if cands0.isEmpty then (b :: bs, nextId)
      else
        let (bodyRev, _, nextId') := b.body.foldl (fun (st : List HStmt × List (Ty × Operand × Nat × Nat) × Nat) s =>
          let (outRev, cands, nid) := st
          match s.dsts, s.inst with
          | [], .objStore T ptr (.var m) =>
            let hasCand := cands.any fun c => c.1 == T && c.2.1 == ptr
            if hasCand && !b'.body.contains s && Ty.hType structs H.sizeFuel T && !Ty.value T &&
                (H.sizeOf structs H.sizeFuel T).any (· > 0) then
              match T.fieldTys structs, (dm.find? m).map (·.2.2) with
              | some fts, some sm =>
                if !fts.isEmpty then
                  match sm.dsts, sm.inst with
                  | [(d, _)], .aggMake T' args =>
                    if d == m && T' == T && args.length == fts.length then
                      match mkSplitStmts T ptr 0 args fts cands nid with
                      | some (stmts, cands', nid') => (stmts.reverse ++ outRev, cands', nid')
                      | none => (s :: outRev, cands, nid)
                    else (s :: outRev, cands, nid)
                  | _, _ => (s :: outRev, cands, nid)
                else (s :: outRev, cands, nid)
              | _, _ => (s :: outRev, cands, nid)
            else (s :: outRev, cands, nid)
          | _, _ => (s :: outRev, cands, nid)) ([], cands0, nextId)
        ({ b with body := bodyRev.reverse } :: bs, nextId')) ([], top)
  { f with blocks := blocksRev.reverse }

theorem splitFunc_name (structs : List (String × List Ty)) (f f' : HFunc) :
    (splitFunc structs f f').name = f.name := rfl

end Fe.Sonatina.Stage3.Place.ObjSplit
