import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.SelectRead
import Fe.Sonatina.Stage3.Steps.Slice3f

/-!
# The module before the optimizer, `ir_unoptimized` (sidecar version 13)

A sidecar of version 13 has two texts of the module: `ir`, the module the section selection starts from (the optimizer's
output: `Select.moduleOf`, `slice3f_sound`), and `ir_unoptimized`, the module as the frontend wrote it, before the
optimizer.  At `-O0` the compiler runs no optimizer, so the two texts are equal (285 of 285 sidecars of corpus v21):
`S13.irIsUnoptimized text` decides it, by comparing the two fields.  When it holds the module read from `ir_unoptimized`
(`Select.moduleOfUnoptimized`) is the module read from `ir` (`moduleOfUnoptimized_eq`: the reading depends on the text
of the field only), so what `slice3f_sound` says of the bytes against the module of `ir` is a statement against the
module before the optimizer (`slice3f_sound_unoptimized`, and the same for the deployment and the globals).  Nothing
is said of `-O1` and `-Os`, where `ir` and `ir_unoptimized` differ.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Ethereum Ethereum.EVM

/-- Two fields of a sidecar that hold the same text give the same module. -/
theorem Select.moduleOfJson_eq {j : Lean.Json} {a : String} (h1 : j.getObjValAs? String "ir" = .ok a)
    (h2 : j.getObjValAs? String "ir_unoptimized" = .ok a) :
    Select.moduleOfJson j "ir_unoptimized" = Select.moduleOfJson j "ir" := by
  unfold Select.moduleOfJson
  rw [h1, h2]

/-- A sidecar whose `ir` and `ir_unoptimized` are the same text has the same module read from either. -/
theorem Select.moduleOfUnoptimized_eq {text : String} (h : S13.irIsUnoptimized text = true) :
    Select.moduleOfUnoptimized text = Select.moduleOf text := by
  unfold S13.irIsUnoptimized at h
  cases hj : Lean.Json.parse text with
  | error e => simp [hj] at h
  | ok j =>
    cases h1 : j.getObjValAs? String "ir" with
    | error e => simp [hj, h1] at h
    | ok a =>
      cases h2 : j.getObjValAs? String "ir_unoptimized" with
      | error e => simp [hj, h1, h2] at h
      | ok b =>
        have hab : a = b := by simpa [hj, h1, h2] using h
        subst hab
        unfold Select.moduleOfUnoptimized Select.moduleOf
        rw [hj]
        exact Select.moduleOfJson_eq h1 h2

/-- The handover module read from `ir_unoptimized` is the one read from `ir`, when the two texts are equal. -/
theorem Select.handover_unoptimized_eq {text : String} {I U : Select.Handover}
    (hu : S13.irIsUnoptimized text = true) (hI : Select.moduleOf text = .ok I)
    (hU : Select.moduleOfUnoptimized text = .ok U) : U = I := by
  rw [Select.moduleOfUnoptimized_eq hu, hI] at hU
  exact (Except.ok.inj hU).symm

/-- `slice3f_sound` against the module `ir_unoptimized` of the sidecar `text`, which is `ir` (`S13.irIsUnoptimized`): the
    bytes refine the object the module before the optimizer denotes, the module `slice3f_sound` takes being the one read
    from `ir`. -/
theorem slice3f_sound_unoptimized {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record} {text : String} {I U : Select.Handover}
    (hu : S13.irIsUnoptimized text = true) (hI : Select.moduleOf text = .ok I)
    (hU : Select.moduleOfUnoptimized text = .ok U)
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check I.module I.initEntry I.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true) :
    RefinesOnH .P1 (s.code "runtime")
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init")
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
        (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain rfl := Select.handover_unoptimized_eq hu hI hU
  exact slice3f_sound hv hc hp he hpre hmem hearly hhead hfront hsel

end Fe.Sonatina.Stage3.Place
