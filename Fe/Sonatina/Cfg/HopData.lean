import Fe.Sonatina.Cfg.AddFreshCheck

/-!
# Pure image/correspondence data definitions for `HopCheck`

Split from `Fe/Sonatina/Cfg/HopRel.lean` so `Cfg/HopCheck.lean` and kernel leaf modules can run
`Hop.checkPairWith` without importing `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg.Hop

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## Images -/

/-- The images of each input name. -/
abbrev Img := Nat → List Operand

/-- The images of an input operand: an immediate is its own. -/
def Img.op (im : Img) : Operand → List Operand
  | .var k => im k
  | o => [o]

/-- `o` is among `l`, decided by `DecidableEq`. -/
def opIn (o : Operand) (l : List Operand) : Bool := l.any fun y => decide (y = o)

theorem opIn_iff {o : Operand} {l : List Operand} : opIn o l = true ↔ o ∈ l := by
  simp [opIn, List.any_eq_true]

/-! ## Updates of the images -/

/-- Images that survive the output rebinding the names `rb` holds. -/
def keepBy (rb : Nat → Bool) (l : List Operand) : List Operand := l.filter fun y => match y with
  | .var m => !rb m
  | .imm _ _ => true

theorem mem_keepBy {rb : Nat → Bool} {l : List Operand} {y : Operand} :
    y ∈ keepBy rb l ↔ y ∈ l ∧ ∀ m, y = .var m → rb m = false := by
  cases y <;> simp [keepBy]

/-- Both functions bind the names `rb` holds, to the same values: each is its own image, and no other name keeps it as one. -/
def Img.same (im : Img) (rb : Nat → Bool) : Img := fun k => if rb k then [.var k] else keepBy rb (im k)

/-- The output alone binds the names `rb` holds: no name keeps them as images. -/
def Img.drop (im : Img) (rb : Nat → Bool) : Img := fun k => keepBy rb (im k)

/-- `k`'s images are `l`. -/
def Img.set (im : Img) (k : Nat) (l : List Operand) : Img := fun j => if j = k then l else im j

/-- Each name of a list with its images, set in order. -/
def Img.setMany (im : Img) : List (Nat × List Operand) → Img
  | [] => im
  | (k, l) :: rest => (im.set k l).setMany rest

/-! ## Entering a block -/

/-- The images, on entering a block, of a name whose images before were `base`: those the output does not rebind, and the output
    phis (`outs`: each phi's value and its entry) whose entries are among `base`. -/
def enterImgs (outs : List (Nat × Operand)) (base : List Operand) : List Operand :=
  keepBy (fun m => (outs.map (·.1)).contains m) base ++
    (outs.filter fun p => opIn p.2 base).map fun p => .var p.1

/-- The images after entering a block: an input phi's (`ins`: each phi's value and entry) are its entry's, another name's its
    own, each through `enterImgs`. -/
def Img.enter (im : Img) (ins outs : List (Nat × Operand)) : Img := fun k =>
  enterImgs outs (match ins.lookup k with
    | some o => im.op o
    | none => im k)

/-! ## The finite forms: a list, a map -/

/-- The images of the names a list holds; another name is its own image. -/
abbrev Corr := List (Nat × List Operand)

def Corr.img (c : Corr) : Img := fun k => (c.lookup k).getD [.var k]

/-- The images of the names a map holds; another name is its own image. -/
def Img.ofMap (m : Steps.NatMap (List Operand)) : Img := fun k => (m.find? k).getD [.var k]

theorem Img.ofMap_ofList (c : Corr) : Img.ofMap (Steps.NatMap.ofList c) = c.img := by
  funext k
  simp [Img.ofMap, Corr.img, Steps.NatMap.find?_ofList]

/-- The names of a list, each once (the first time), by a map of those seen. -/
def dedupAux : Steps.NatMap Unit → List Nat → List Nat
  | _, [] => []
  | seen, k :: ks => if (seen.find? k).isSome then dedupAux seen ks else k :: dedupAux (seen.insert k ()) ks

def dedup (ks : List Nat) : List Nat := dedupAux .empty ks

theorem mem_dedupAux : ∀ (seen : Steps.NatMap Unit) (ks : List Nat) (k : Nat),
    k ∈ dedupAux seen ks ↔ k ∈ ks ∧ (seen.find? k).isSome = false
  | _, [], _ => by simp [dedupAux]
  | seen, j :: ks, k => by
    unfold dedupAux
    by_cases hj : (seen.find? j).isSome = true
    · simp only [hj, ↓reduceIte, mem_dedupAux seen ks k, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · rw [hj] at h2; cases h2
        · exact ⟨h1, h2⟩
    · simp only [hj, Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedupAux _ ks k,
        Steps.NatMap.find?_insert]
      by_cases hkj : k = j
      · subst hkj; simp_all
      · simp [hkj]

theorem mem_dedup {ks : List Nat} {k : Nat} : k ∈ dedup ks ↔ k ∈ ks := by
  simp [dedup, mem_dedupAux, Steps.NatMap.find?]

/-- The list of the images of the names `ks` (each once). -/
def Corr.ofImg (ks : List Nat) (im : Img) : Corr := (dedup ks).map fun k => (k, im k)

/-- A block's phis, each with its entry from `p`. -/
def phiIns (phis : List Phi) (p : Nat) : List (Nat × Operand) :=
  phis.filterMap fun φ => (Steps.inc φ p).map fun o => (φ.dst, o)

/-! ## The instructions a copy may be -/

/-- The instructions a copy may be: the integer operations (`evm_udiv`, `evm_umod`, `evm_signextend` among the binary ones),
    comparisons, `is_zero`, `not`, `neg`, the overflow-reporting operations, casts, the hash of words, aggregates' `agg.make`
    and constant-index `extract_value`, enums' `enum.tag` and `enum.is_variant`, objects' `obj.proj` and `obj.index`, and
    `const.ref`.  Each gives values in the same state or is stuck (`stepInst_pureCopy`). -/
def pureCopy : HInst → Bool
  | .base (.bin ..) | .base (.cmp ..) | .base (.isZero _) | .base (.not _) | .base (.neg _) | .base (.ovf ..)
  | .base (.cast ..) | .base (.keccakWords _) => true
  | .aggMake .. | .extractConst .. | .enumTag _ | .enumIsVariant .. | .objProj .. | .objIndex .. | .constRef .. => true
  | _ => false

end Fe.Sonatina.Cfg.Hop
