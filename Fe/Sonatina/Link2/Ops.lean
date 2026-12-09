import Fe.Sonatina.Link2.Templates

/-!
# Templates of one pure U instruction (`s4/link2/POC-PLAN.md` §3.4; tip T4c5)

A statement `define v = e` carried by one U instruction that reads U values, changes nothing of H's state and defines
the U value where the plan holds `v`: the spec computes `e` in one step from the frame's values (`Fold.exprP`,
`Fold.stepTo_exprP`), and the instruction a value related to it.  The operands' classes are the checker state's
(`Abs.cls`); the result's is its type's.

- C3, comparisons: `define v = binary (comp c) x y` of two integers of one class, or of two `bool`s for `==` and `!=`,
  carried by `z = cmp cop ρ(x) ρ(y)`, `cop` the U comparison of `c` at the operands' signedness (`cmpIs`), `z` a fresh
  `i1` where the plan holds `v` (`cmpOk`).  An integer is the value of its pattern, as a signed or unsigned number by
  its class (`int_of_pattern`), so the U comparison of the patterns is N's of the integers (`cmpIs_eval`).

`opOk` dispatches; `op1_sound` gives `Sim` of the instruction's run, for any host; `opOk_nil`, `op1_noCall`: no
statement without an instruction, no call.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HEnv HSection BOut stepInst bindVals evalOp IRes)

/-! ## C3: comparisons -/

/-- C3: `cop` is the U comparison of `c` on integers of signedness `sg`, its operands in N's order (`==` and `!=` of
    either). -/
def cmpIs (c : CompOp) (sg : Bool) : Fe.Sonatina.CmpOp → Bool
  | .eq => decide (c = .eq)
  | .ne => decide (c = .notEq)
  | .lt => decide (c = .lt) && !sg
  | .le => decide (c = .ltEq) && !sg
  | .gt => decide (c = .gt) && !sg
  | .ge => decide (c = .gtEq) && !sg
  | .slt => decide (c = .lt) && sg
  | .sle => decide (c = .ltEq) && sg
  | .sgt => decide (c = .gt) && sg
  | .sge => decide (c = .gtEq) && sg

/-- C3: `define v = binary (comp c) x y` carried by `z = cmp cop ρ(x) ρ(y)`: the operands of one word class (two
    integers, or two `bool`s compared by `==` or `!=`), `cop` the comparison of `c` at their signedness, `v` a `bool`
    and `z` a fresh `i1` where the plan holds it. -/
def cmpOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (c : CompOp) (x y : Operand) :
    List HStmt → Option Abs
  | [⟨[(z, .int 1)], .base (.cmp cop ox oy)⟩] =>
    match a.cls x.value, a.cls y.value with
    | some (.word bits sg), some (.word bits' sg') =>
      if bits' = bits ∧ sg' = sg ∧ 0 < bits ∧ (bits = 1 → c = .eq ∨ c = .notEq) ∧ cmpIs c sg cop = true ∧
          valIs r x.value (some ox) = true ∧ valIs r y.value (some oy) = true ∧ v < b.values.size ∧
          valClass P b v = some (.word 1 false) ∧ z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
        some ⟨(v, .word 1 false) :: a.dN, z :: a.dU, a.slots⟩
      else none
    | _, _ => none
  | _ => none

/-- What `cmpOk` accepts, as propositions. -/
theorem cmpOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {c : CompOp} {x y : Operand}
    {seg : List HStmt} (hok : cmpOk P b r a v c x y seg = some a') :
    ∃ z cop ox oy bits sg, seg = [⟨[(z, .int 1)], .base (.cmp cop ox oy)⟩] ∧
      a.cls x.value = some (.word bits sg) ∧ a.cls y.value = some (.word bits sg) ∧ 0 < bits ∧
      (bits = 1 → c = .eq ∨ c = .notEq) ∧ cmpIs c sg cop = true ∧ r.val x.value = some ox ∧
      r.val y.value = some oy ∧ v < b.values.size ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧
      a' = ⟨(v, .word 1 false) :: a.dN, z :: a.dU, a.slots⟩ := by
  unfold cmpOk at hok
  split at hok
  · next z cop ox oy =>
    split at hok
    · next bits sg bits' sg' hx hy =>
      split at hok
      · next hc =>
        obtain ⟨rfl, rfl, hb, hbool, hcop, hvx, hvy, hv, -, hz, hvz⟩ := hc
        cases hok
        exact ⟨z, cop, ox, oy, _, _, rfl, hx, hy, hb, hbool, hcop, valIs_eq hvx, valIs_eq hvy, hv, hz,
          valIs_eq hvz, rfl⟩
      · cases hok
    · cases hok
  · cases hok

/-- An integer of a type of at least one bit is the value of its pattern: signed or unsigned, as the type is. -/
theorem int_of_pattern {bits : Nat} {sg : Bool} {n : Int} (hb : 0 < bits) (hn : (IntTy.mk bits sg).fits n = true) :
    (if sg then Fe.Sonatina.signed bits ((IntTy.mk bits sg).pattern n)
      else ((IntTy.mk bits sg).pattern n : Int)) = n := by
  have h := IntTy.ofPattern_pattern _ hb n hn
  have hlt := IntTy.pattern_lt ⟨bits, sg⟩ n
  generalize (IntTy.mk bits sg).pattern n = p at h hlt ⊢
  simp only [IntTy.ofPattern] at h
  dsimp only at h hlt
  rw [Nat.mod_eq_of_lt hlt] at h
  cases sg
  · simpa using h
  · simp only [Bool.true_and, ge_iff_le, ite_true] at h ⊢
    unfold Fe.Sonatina.signed
    split
    · next hp =>
      have hc : ¬ 2 ^ (bits - 1) ≤ p := by omega
      simpa [hc] using h
    · next hp =>
      have hc : 2 ^ (bits - 1) ≤ p := by omega
      simp only [hc] at h
      rw [← h]
      push_cast
      rfl

/-- C3 on integers: the U comparison of the patterns is N's of the integers. -/
theorem cmpIs_eval {c : CompOp} {sg : Bool} {cop : Fe.Sonatina.CmpOp} {bits : Nat} {n m : Int}
    (hc : cmpIs c sg cop = true) (hb : 0 < bits) (hn : (IntTy.mk bits sg).fits n = true)
    (hm : (IntTy.mk bits sg).fits m = true) :
    cop.eval bits ((IntTy.mk bits sg).pattern n) ((IntTy.mk bits sg).pattern m) = IntTy.compare c n m := by
  have hn' := int_of_pattern hb hn
  have hm' := int_of_pattern hb hm
  generalize hp : (IntTy.mk bits sg).pattern n = p at hn' ⊢
  generalize hq : (IntTy.mk bits sg).pattern m = q at hm' ⊢
  have hiff : p = q ↔ n = m := ⟨fun h => by rw [← hn', ← hm', h], fun h => by rw [← hp, ← hq, h]⟩
  cases cop <;> simp only [cmpIs, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  case eq | ne =>
    subst hc
    simp only [Fe.Sonatina.CmpOp.eval, IntTy.compare]
    by_cases h : n = m
    · simp [h, hiff.mpr h]
    · have hpq : p ≠ q := fun h' => h (hiff.mp h')
      simp only [bne, beq_false_of_ne hpq, beq_false_of_ne h]
  all_goals
    obtain ⟨rfl, rfl⟩ := hc
    simp only [Bool.false_eq_true, ite_false, ite_true] at hn' hm'
    simp only [Fe.Sonatina.CmpOp.eval, IntTy.compare, decide_eq_decide]
    omega

/-- A value of a word class and what U holds for it: an integer's pattern (of more than one bit), or a `bool`'s `0` or
    `1` at `i1`. -/
theorem valRel_word_cases {W : W} {s : InterpState} {bits : Nat} {sg : Bool} {x : Value}
    {h : Option Fe.Sonatina.H.Val} (hr : ValRel W s (.word bits sg) x h) :
    (∃ n, x = .int n ∧ h = some (.int bits ((IntTy.mk bits sg).pattern n)) ∧ bits ≠ 1 ∧
      (IntTy.mk bits sg).fits n = true) ∨
    (∃ c, x = .bool c ∧ h = some (.int 1 (if c then 1 else 0)) ∧ bits = 1) := by
  cases x <;> cases h <;> try simp [ValRel] at hr
  all_goals rename_i hv; cases hv <;> simp [ValRel] at hr
  · obtain ⟨rfl, rfl, h1, hf⟩ := hr
    exact .inl ⟨_, rfl, rfl, h1, hf⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hr
    exact .inr ⟨_, rfl, rfl, rfl⟩

/-- C3's operands, related to what U holds for them: U's comparison of those is N's, a `bool`. -/
theorem cmp_rel {W : W} {s : InterpState} {P : Program} {c : CompOp} {sg : Bool} {cop : Fe.Sonatina.CmpOp}
    {bits : Nat} {x y : Value} {hx hy : Option Fe.Sonatina.H.Val}
    (hrx : ValRel W s (.word bits sg) x hx) (hry : ValRel W s (.word bits sg) y hy) (hb : 0 < bits)
    (hbool : bits = 1 → c = .eq ∨ c = .notEq) (hc : cmpIs c sg cop = true) :
    ∃ p q t, hx = some (.int bits p) ∧ hy = some (.int bits q) ∧
      (∀ ty, Fold.binaryP P ty (.comp c) x y = some (.bool t)) ∧ cop.eval bits p q = t := by
  rcases valRel_word_cases hrx with ⟨n, rfl, rfl, h1, hn⟩ | ⟨bx, rfl, rfl, rfl⟩ <;>
    rcases valRel_word_cases hry with ⟨m, rfl, rfl, h1', hm⟩ | ⟨bY, rfl, rfl, h1'⟩
  · exact ⟨_, _, _, rfl, rfl, fun _ => rfl, cmpIs_eval hc hb hn hm⟩
  · exact absurd h1' h1
  · exact absurd rfl h1'
  · rcases hbool rfl with rfl | rfl <;> cases cop <;>
      simp [cmpIs] at hc <;> cases bx <;> cases bY <;> simp [Fold.binaryP, Fe.Sonatina.CmpOp.eval]

/-- U's comparison of two integers of one width: an `i1`, the state unchanged. -/
theorem stepInst_cmp {ctx : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {cop : Fe.Sonatina.CmpOp} {ox oy : Fe.Sonatina.Operand} {bits p q : Nat}
    (hx : evalOp env ox = some (.int bits p)) (hy : evalOp env oy = some (.int bits q)) :
    stepInst ctx I env st (.base (.cmp cop ox oy)) = .ok [.int 1 (if cop.eval bits p q then 1 else 0)] st := by
  by_cases h : cop.eval bits p q = true <;>
    simp [stepInst, hx, hy, h, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
      Fe.Sonatina.H.Val.word]

/-- C3: `Sim` of the comparison's run, the cells, the ghost world and the world unchanged. -/
theorem cmp_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {c : CompOp} {x y : Operand} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : cmpOk P b r a v c x y [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.binary (.comp c) x y)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨z, cop, ox, oy, bits, sg, hi, hx, hy, hb, hbool, hcop, hvx, hvy, hv, hz, hvz, rfl⟩ := cmpOk_cases hok
  simp only [List.cons.injEq, and_true] at hi
  subst hi
  obtain ⟨vx, hfx, hrx⟩ := hinv.vals _ _ hx
  obtain ⟨vy, hfy, hry⟩ := hinv.vals _ _ hy
  rw [hvx, Option.bind_some] at hrx
  rw [hvy, Option.bind_some] at hry
  obtain ⟨p, q, t, hex, hey, hbin, hev⟩ := cmp_rel (P := P) hrx hry hb hbool hcop
  have hstep : stepInst S.ctx I env hs (.base (.cmp cop ox oy)) = .ok [.int 1 (if t then 1 else 0)] hs := by
    rw [stepInst_cmp hex hey, hev]
  have hxlt : x.value < b.values.size := hinv.envSize ▸ (Array.getElem?_eq_some_iff.mp hfx).1
  have hexpr : Fold.exprP P b (Fold.valP fr) (.binary (.comp c) x y) = some (.bool t) := by
    simp [Fold.exprP, Array.getElem?_eq_getElem hxlt, Fold.valP, hfx, hfy, hbin]
  cases hrun with
  | step hi hbv =>
    rw [hstep] at hi
    simp only [IRes.ok.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    have henv := bindVals_one hbv
    subst henv
    refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s,
      .single (Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) hexpr (hinv.envSize ▸ hv)), rfl, rfl,
      Inv.setVal hinv (fun k hk => insert_ne (fun he => hz (he ▸ hk))) (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_,
      hrel⟩
    · rw [hvz]
      simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      exact ⟨rfl, rfl, rfl⟩
    · intro k hk
      rw [hvz] at hk
      cases hk
      exact List.mem_cons_self
  | exit hi => rw [hstep] at hi; cases hi
  | ub hi => rw [hstep] at hi; cases hi
  | alloca hi => simp at hi
  | objAlloc hi => simp at hi
  | malloc hi => simp at hi
  | exhausted hi => simp at hi

/-! ## The dispatcher -/

/-- The templates of one pure U instruction (C3): the statement `st` against the U instructions `seg` that carry it,
    from the checker's state `a`: the state after it. -/
def opOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (st : Statement) (seg : List HStmt) : Option Abs :=
  match st.kind with
  | .define v (.binary (.comp c) x y) => cmpOk P b r a v c x y seg
  | _ => none

/-- `opOk` takes no statement that no U instruction carries. -/
theorem opOk_nil {P : Program} {b : Body} {r : FnRec} {a : Abs} {st : Statement} : opOk P b r a st [] = none := by
  unfold opOk
  split <;> rfl

/-- A statement `opOk` accepts: `Sim` of its instruction's run, for any host. -/
theorem op1_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {st : Statement} {i : HStmt} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : opOk P b r a st [i] = some a') (hinv : Inv G s base P b r fr env a) (hat : AtStmt fr blk st)
    (hrel : StRel G s w hs) (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨id, kind⟩ := st
  unfold opOk at hok
  split at hok
  · next v c x y hk =>
    simp only at hk
    subst hk
    exact cmp_sound hok hinv hat hrel hrun
  · cases hok

/-- A statement `opOk` accepts is carried by no call. -/
theorem op1_noCall {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement} {i : HStmt}
    (hok : opOk P b r a st [i] = some a') (g : String) (ops : List Fe.Sonatina.Operand) :
    i.inst ≠ .base (.call g ops) := by
  unfold opOk at hok
  split at hok
  · obtain ⟨z, cop, ox, oy, -, -, hi, -⟩ := cmpOk_cases hok
    simp only [List.cons.injEq, and_true] at hi
    subst hi
    simp
  · cases hok

end Fe.Link2
