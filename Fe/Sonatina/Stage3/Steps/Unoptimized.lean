import Fe.Sonatina.Stage3.Steps.S13Read
import Fe.Sonatina.Stage3.Steps.SelectRead

/-!
# The module before the optimizer, `ir_unoptimized` (sidecar version 13)

A sidecar of version 13 has two texts of the module: `ir`, the module the section selection starts from (the optimizer's
output: `Select.moduleOf`, `slice3f_sound`), and `ir_unoptimized`, the module as the frontend wrote it, before the
optimizer.  At `-O0` the compiler runs no optimizer, so the two texts are equal (285 of 285 sidecars of corpus v21):
`S13.irIsUnoptimized text` decides it, by comparing the two fields.  When it holds the module read from `ir_unoptimized`
(`Select.moduleOfUnoptimized`) is the module read from `ir` (`moduleOfUnoptimized_eq`: the reading depends on the text
of the field only), so the module optimizer's record in which no pass changed anything takes the one to the other
(`ModOpt.check_of_unoptimized`), and `slice3g_sound` speaks of the module before the optimizer.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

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

end Fe.Sonatina.Stage3.Place
