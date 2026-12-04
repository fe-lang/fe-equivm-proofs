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
            · rw [hsym, hc.1.1]
            · rw [← henc]
            · exact hc.2
          · exact checkAdded_ok h b hb
        · cases h
      · cases h


/-- The conditions `secCheck` asks of the sections, before the functions. -/
structure SecFacts (zf : Bool) (S S' : HSection) : Prop where
  entry : S'.entry = S.entry
  entryParams : ∀ f, S.module.funcN S.entry = some f → f.params.isEmpty = true
  structs : S'.module.structs = S.module.structs
  names : S'.module.funcs.map (·.name) = S.module.funcs.map (·.name)
  nodupNames : (S.module.funcs.map (·.name)).Nodup
  prefix_ : S'.module.globals.take S.module.globals.length = S.module.globals
  nodupGlobals : (S.module.globals.map (·.name) ++ (addedOf S S').map (·.name)).Nodup
  added : checkAdded S' (addedOf S S') = .ok ()
  syms : S.symbols.filter (fun e => !((addedOf S S').map (·.name)).contains e.1) =
    S'.symbols.filter (fun e => !((addedOf S S').map (·.name)).contains e.1)
  scan : undeclaredSym S = none
  funcs : checkFuncs (secCx zf S S') (S.module.funcs.zip S'.module.funcs) = .ok ()

theorem secCheck_spec {zf : Bool} {S S' : HSection} (h : secCheck zf S S' = .ok ()) : SecFacts zf S S' := by
  unfold secCheck at h
  split at h
  · cases h
  next h1 =>
  split at h
  · cases h
  next h2 =>
  split at h
  · cases h
  next h3 =>
  split at h
  · cases h
  next h4 =>
  split at h
  · cases h
  next h5 =>
  split at h
  · cases h
  next h6 =>
  split at h
  · cases h
  next h7 =>
  split at h
  · cases h
  next h8 =>
  split at h
  · cases h
  next hadd =>
  split at h
  · cases h
  next h9 =>
  split at h
  · cases h
  next hscan =>
  exact
    { entry := by simpa using h1
      entryParams := fun f hf => by
        have := h2
        rw [hf] at this
        simpa using this
      structs := by simpa using h3
      names := by simpa using h5
      nodupNames := (nodupN_iff _).mp (by simpa using h6)
      prefix_ := by simpa using h7
      nodupGlobals := (nodupN_iff _).mp (by simpa using h8)
      added := hadd
      syms := by simpa using h9
      scan := by assumption
      funcs := h }


/-- Each pair of functions is one the pass left alone or one `checkFunc` accepts. -/
theorem checkFuncs_ok {cx : Cx} : ∀ {l : List (HFunc × HFunc)}, checkFuncs cx l = .ok () → ∀ pr ∈ l,
    (pr.2 = pr.1 ∧ hasConst pr.1 = false ∧ callsRefFn cx pr.1 = false) ∨ (pr.2 ≠ pr.1 ∧ checkFunc cx pr.1 pr.2 = .ok ())
  | [], _, pr, hpr => by simp at hpr
  | (f, f') :: rest, h, pr, hpr => by
    unfold checkFuncs at h
    split at h
    · next hd =>
      split at h
      · cases h
      next hc1 =>
      split at h
      · cases h
      next hc2 =>
      rcases List.mem_cons.mp hpr with rfl | hpr
      · exact .inl ⟨by simpa using hd, by simpa using hc1, by simpa using hc2⟩
      · exact checkFuncs_ok h pr hpr
    · next hd =>
      split at h
      · next hcf =>
        rcases List.mem_cons.mp hpr with rfl | hpr
        · exact .inr ⟨by simpa using hd, hcf⟩
        · exact checkFuncs_ok h pr hpr
      · cases h

theorem find_zip {α κ : Type} [BEq κ] [LawfulBEq κ] (kf : α → κ) : ∀ (l l' : List α), l.map kf = l'.map kf → ∀ {k : κ} {x' : α},
    l'.find? (fun a => kf a == k) = some x' → ∃ x, l.find? (fun a => kf a == k) = some x ∧ (x, x') ∈ l.zip l'
  | [], [], _, _, _, h => by simp at h
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: l, a' :: l', h, k, x', hf => by
    simp only [List.map_cons, List.cons.injEq] at h
    by_cases hb : (kf a' == k) = true
    · simp only [List.find?_cons, hb] at hf
      cases hf
      refine ⟨a, ?_, by simp⟩
      simp only [List.find?_cons, h.1, hb]
    · simp only [List.find?_cons, hb] at hf
      obtain ⟨x, hx, hmem⟩ := find_zip kf l l' h.2 hf
      refine ⟨x, ?_, by simp [hmem]⟩
      simp only [List.find?_cons, h.1, hb]
      exact hx

end Fe.Sonatina.Stage3.Place.ConstData
