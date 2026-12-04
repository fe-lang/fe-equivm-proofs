import Fe.Sonatina.Stage3.Steps.ConstDataUnch
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# What `secCheck` establishes of the two sections (`s3/constdata`, stage 3)

`SecFacts zf S S'`: the conditions `secCheck` asks of the section pair before the functions, each as the proposition it decides, and
`checkFuncs` accepting the pairs of functions.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- Each added global is a byte array with a symbol of its size, and its bytes. -/
theorem checkAdded_ok {S' : HSection} : ∀ {l : List HGlobal}, checkAdded S' l = .ok () → ∀ b ∈ l,
    b.name.startsWith "$" = true ∧ ∃ n off bs, b.ty = .array (.int 8) n ∧ S'.symbols.lookup b.name = some (off, n) ∧
      encodeGlobal S'.module.structs b.ty b.init = some bs ∧ bs.size = n ∧ off + n < 2 ^ 256
  | [], _, b, hb => by simp at hb
  | b₀ :: rest, h, b, hb => by
    unfold checkAdded at h
    split at h
    · cases h
    · next hs =>
      split at h
      · next n off size bs hty hsym henc =>
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          rcases List.mem_cons.mp hb with rfl | hb
          · refine ⟨by simpa using hs, n, off, bs, ?_, ?_, ?_, hc.1.2, ?_⟩
            · rw [← hty]
            · rw [← hsym, ← hc.1.1]
            · rw [← henc]
            · rw [← hc.1.1] at *; exact hc.2
          · exact checkAdded_ok h b hb
        · cases h
      · cases h

end Fe.Sonatina.Stage3.Place.ConstData
