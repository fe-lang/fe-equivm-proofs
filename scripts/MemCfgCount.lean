import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.S13Why

/-!
# What `mem_cfg_cleanup` moves out of the composite step (`s3/cfgsteps`)

`lake lean scripts/MemCfgCount.lean -- --run scripts/MemCfgCount.lean ROOT…`: for each sidecar
(`*.sidecar.json`, version 11) under each `ROOT`, read the record of the memory legalization
(`S13.objectsOf`) and, for each function the composite step lists (`Mem.Rec.memLegalize`, as it was
after `legalize_edge_split`), compare it with the function of its name

- in the object after the composite step, before `mem_cfg_cleanup` (what `Mem.check` gives
  `MemLeg.checkFunc` now): `MemLeg.checkFunc` accepts or not;
- in the object after `mem_cfg_cleanup` (what corpus v16's record gave it: the composite step then
  ended with the empty blocks removed): the same.

Per `ROOT` and in total: the functions the composite step lists, those `MemLeg` accepts against each
object, those it accepts now and did not against the object after `mem_cfg_cleanup` (the functions
whose block removal moved out of the composite step), those listed by `mem_cfg_cleanup` too, and the
first reason `MemLeg.whyFunc` gives for each refusal against the object before `mem_cfg_cleanup`.  Also
the sidecars: those all of whose composite functions `MemLeg` accepts now, and did not before.
-/

open Lean Fe.Sonatina Fe.Sonatina.Stage3.Place Fe.Sonatina.Stage3.Place.S13

structure Tally where
  sidecars : Nat := 0
  funcs : Nat := 0
  accBefore : Nat := 0
  accAfter : Nat := 0
  gained : Nat := 0
  lost : Nat := 0
  withCfg : Nat := 0
  sidecarsAllNow : Nat := 0
  sidecarsAllThen : Nat := 0
  reasons : List (String × Nat) := []

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  if l.any (·.1 == k) then l.map fun (a, n) => if a == k then (a, n + 1) else (a, n) else l ++ [(k, 1)]

def Tally.sum (a b : Tally) : Tally where
  sidecars := a.sidecars + b.sidecars
  funcs := a.funcs + b.funcs
  accBefore := a.accBefore + b.accBefore
  accAfter := a.accAfter + b.accAfter
  gained := a.gained + b.gained
  lost := a.lost + b.lost
  withCfg := a.withCfg + b.withCfg
  sidecarsAllNow := a.sidecarsAllNow + b.sidecarsAllNow
  sidecarsAllThen := a.sidecarsAllThen + b.sidecarsAllThen
  reasons := b.reasons.foldl (fun l (k, n) =>
    if l.any (·.1 == k) then l.map fun (x, m) => if x == k then (x, m + n) else (x, m) else l ++ [(k, n)]) a.reasons

/-- One section: the composite step's functions against the sections after the step and after
    `mem_cfg_cleanup`. -/
def secTally (S₂ S₃ : H.HSection) (fs cfg : List H.HFunc) : Tally :=
  fs.foldl (init := {}) fun t f =>
    let structs := S₂.module.structs
    let now := (S₂.module.func? f.name).map (MemLeg.whyFunc structs f)
    let then_ := (S₃.module.func? f.name).map (MemLeg.checkFunc structs f)
    let okNow := now == some none
    let okThen := then_ == some true
    { t with
      funcs := t.funcs + 1
      accBefore := t.accBefore + if okNow then 1 else 0
      accAfter := t.accAfter + if okThen then 1 else 0
      gained := t.gained + if okNow && !okThen then 1 else 0
      lost := t.lost + if !okNow && okThen then 1 else 0
      withCfg := t.withCfg + if cfg.any (·.name == f.name) then 1 else 0
      reasons := match now with
        | some (some r) => bump t.reasons r
        | _ => t.reasons }

def rowOf (text : String) : Except String Tally := do
  let (_, _, _, m, r, h, _) ← objectsOf text
  let h₃ := Group.before m.rawMemoryCleanup (r.before h)
  let h₂ := m.memCfgCleanup.before h₃
  let ti := secTally h₂.init h₃.init m.memLegalize.init m.memCfgCleanup.init
  let tr := secTally h₂.runtime h₃.runtime m.memLegalize.runtime m.memCfgCleanup.runtime
  let t := ti.sum tr
  return { t with sidecars := 1, sidecarsAllNow := if t.accBefore == t.funcs then 1 else 0,
                  sidecarsAllThen := if t.accAfter == t.funcs then 1 else 0 }

def sidecarsUnder (root : String) : IO (Array System.FilePath) := do
  let fs ← System.FilePath.walkDir root
  return (fs.filter fun p => p.toString.endsWith ".sidecar.json").qsort (·.toString < ·.toString)

def Tally.print (t : Tally) (what : String) : IO Unit := do
  IO.println s!"# {what}: {t.sidecars} sidecars, {t.funcs} functions in the composite step"
  IO.println s!"#   MemLeg accepts {t.accBefore} against the object before mem_cfg_cleanup, {t.accAfter} against the one after it"
  IO.println s!"#   gained {t.gained} (accepted now, not after the removal of blocks), lost {t.lost}; {t.withCfg} are listed by mem_cfg_cleanup too"
  IO.println s!"#   sidecars with every composite function accepted: {t.sidecarsAllNow} now, {t.sidecarsAllThen} after the removal"
  for (r, n) in t.reasons do IO.println s!"#     {n} refused now: {r}"

def main (roots : List String) : IO Unit := do
  let mut all : Tally := {}
  for root in roots do
    let mut t : Tally := {}
    for p in ← sidecarsUnder root do
      match rowOf (← IO.FS.readFile p) with
      | .error e => IO.println s!"{p}\treader error\t{e}"
      | .ok r =>
        t := t.sum r
        if r.gained > 0 || r.lost > 0 then
          IO.println s!"{p}\tgained {r.gained}\tlost {r.lost}\tof {r.funcs}"
    t.print root
    all := all.sum t
  if roots.length > 1 then all.print "total"
