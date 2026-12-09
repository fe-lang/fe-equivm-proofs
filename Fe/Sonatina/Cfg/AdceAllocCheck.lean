import Fe.Sonatina.Cfg.AdceHCheck

/-!
# Lightweight dead-allocation checker definitions

Pure executable definitions for `AdceAlloc.checkFunc` and `AdceAlloc.whyFunc`, with no
dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg.AdceAlloc

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg.AdceH

def allocaOk (structs : List (String × List Ty)) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, τ)], .base (.alloca ty) =>
    gepDst τ && match H.sizeOf structs H.sizeFuel ty with
      | some n => decide (1 + n < 2 ^ 256)
      | none => false
  | _, _ => false

def mallocOk (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, τ)], .base (.malloc (.imm b v)) => gepDst τ && decide (v < 2 ^ b)
  | _, _ => false

def objAllocOk (structs : List (String × List Ty)) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, τ)], .objAlloc ty =>
    refDst τ && match H.sizeOf structs H.sizeFuel ty with
      | some n => decide (1 + n < 2 ^ 256)
      | none => false
  | _, _ => false

def allocOk (structs : List (String × List Ty)) (s : HStmt) : Bool :=
  allocaOk structs s || mallocOk s || objAllocOk structs s

def blockOk (structs : List (String × List Ty)) (fresh : Nat → Bool) (b b' : HBlock) : Bool :=
  b'.id == b.id && decide (b'.phis = b.phis) && decide (b'.term = b.term) &&
    mergeOk (fun s => allocOk structs s && s.dsts.all fun d => fresh d.1) b.body b'.body

def checkFunc (structs : List (String × List Ty)) (f f' : HFunc) : Bool :=
  let ids' := f'.idSet
  f'.name == f.name && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
    f'.blocks.length == f.blocks.length &&
    (f'.blocks.zip f.blocks).all fun p => blockOk structs (fun x => (ids'.find? x).isNone) p.2 p.1

def whyFunc (structs : List (String × List Ty)) (f f' : HFunc) : Option String :=
  if f'.name != f.name then some "the name differs"
  else if !decide (f'.params = f.params) then some "the parameters differ"
  else if !decide (f'.rets = f.rets) then some "the return types differ"
  else if f'.blocks.length != f.blocks.length then some "the block lists differ in length"
  else (f'.blocks.zip f.blocks).findSome? fun p =>
    if p.1.id != p.2.id then some s!"block {p.2.id}: the ids differ"
    else if !decide (p.1.phis = p.2.phis) then some s!"block {p.2.id}: the phis differ"
    else if !decide (p.1.term = p.2.term) then some s!"block {p.2.id}: the terminator differs"
    else (mergeWhy (fun s => allocOk structs s && s.dsts.all fun d => !f'.ids.contains d.1)
      (fun s => if allocOk structs s then "the result of a removed allocation is named in the output"
        else "a statement that is not an allocation the check can remove") p.2.body p.1.body).map
      (s!"block {p.2.id}: " ++ ·)

end Fe.Sonatina.Cfg.AdceAlloc
