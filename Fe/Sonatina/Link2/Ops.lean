import Fe.Sonatina.Link2.Templates

/-!
# Templates of one pure U instruction (`s4/link2/POC-PLAN.md` §3.4; tips T4c5, T4c6)

A statement `define v = e` carried by one U instruction that reads U values, changes nothing of H's state and defines
the U value where the plan holds `v`: the spec computes `e` from the frame's values (`Fold.exprP`, `Fold.stepTo_exprP`,
one step; or the evaluator, `Fold.foldP_steps`), and the instruction a value related to it.  The operands' classes are
the checker state's (`Abs.cls`); the result's is its type's.

- C3, comparisons: `define v = binary (comp c) x y` of two integers of one class, or of two `bool`s for `==` and `!=`,
  carried by `z = cmp cop ρ(x) ρ(y)`, `cop` the U comparison of `c` at the operands' signedness (`cmpIs`), `z` a fresh
  `i1` where the plan holds `v` (`cmpOk`).  An integer is the value of its pattern, as a signed or unsigned number by
  its class (`int_of_pattern`), so the U comparison of the patterns is N's of the integers (`cmpIs_eval`).
- C7, aggregates: `define v = aggregateMake ty fields` of `v`'s aggregate class `cs` (its type's), carried by
  `z = agg.make T args`, each argument the operand the plan holds its field in, the field of its class in `cs`
  (`fieldsOk`), `z` fresh where the plan holds `v` (`aggOk`).  H's `agg.make` checks that the fields fit `T`, and
  `bindVals` that the aggregate fits `z`'s type: a run that goes on has them.
- The aggregate fold: `define v = e` whose value the evaluator computes (`Fold.foldP`, as for a fold carried by nothing,
  `foldOk`, a call included) as an aggregate of `v`'s class, carried by `z = agg.make T args` of immediates, each the
  one `heldAs` would hold its field as (`immsIs`): what the compiler emits for a folded call of a body that returns a
  struct (`aggFoldOk`).
- Value projections: `define v = projectValue op #[.field k]` of an aggregate of class `agg Cs`, carried by
  `u = extract_value ρ(op) k`, `u` fresh where the plan holds `v` (`projOk`).
- C10, casts: `define v = scalarCast u dst`, or `define v = call g(u)` of the `bitcast` intrinsic, of an integer or
  `bool` to an integer (`castTys`), carried by `z = zext`, `sext` or `trunc` of `ρ(u)` as the source's signedness and
  the widths allow (`castIs`), `z` fresh where the plan holds `v` (`castOk`).  A cast carried by nothing is
  `Link2/Templates.lean`'s.

`opOk` dispatches; `op1_sound` gives `Sim` of the instruction's run, for any host; `opOk_nil`, `op1_noCall`: no
statement without an instruction, no call.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HEnv HSection BOut stepInst bindVals evalOp evalAggArg IRes AggArg)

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
        some { a with dN := (v, .word 1 false) :: a.dN, dU := z :: a.dU }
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
      a' = { a with dN := (v, .word 1 false) :: a.dN, dU := z :: a.dU } := by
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

/-- C3: `Sim` of the comparison's run against the spec's steps (`hstep`: `binary` or numeric `comp` intrinsic),
    the cells, the ghost world and the world unchanged. -/
theorem cmp_sim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs}
    {v : ValueId} {c : CompOp} {x y : Operand} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : cmpOk P b r a v c x y [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hstepSpec : ∀ vx vy t, fr.env[x.value]? = some (some vx) → fr.env[y.value]? = some (some vy) →
      (∀ ref, vx ≠ .ref ref) → (∀ ref, vy ≠ .ref ref) →
      (∀ ty, Fold.binaryP P ty (.comp c) vx vy = some (.bool t)) →
      StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.bool t)).succ :: rest⟩ s w)
    (hrel : StRel G s w hs) (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨z, cop, ox, oy, bits, sg, hi, hx, hy, hb, hbool, hcop, hvx, hvy, hv, hz, hvz, rfl⟩ := cmpOk_cases hok
  simp only [List.cons.injEq, and_true] at hi
  subst hi
  obtain ⟨vx, hfx, hrx⟩ := hinv.vals _ _ hx
  obtain ⟨vy, hfy, hry⟩ := hinv.vals _ _ hy
  rw [hvx, Option.bind_some] at hrx
  rw [hvy, Option.bind_some] at hry
  obtain ⟨p, q, t, hex, hey, hbin, hev⟩ := cmp_rel (P := P) hrx hry hb hbool hcop
  have hxr : ∀ ref, vx ≠ .ref ref := by
    rcases valRel_word_cases hrx with ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ <;> intro ref h <;> cases h
  have hyr : ∀ ref, vy ≠ .ref ref := by
    rcases valRel_word_cases hry with ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ <;> intro ref h <;> cases h
  have hstep : stepInst S.ctx I env hs (.base (.cmp cop ox oy)) = .ok [.int 1 (if t then 1 else 0)] hs := by
    rw [stepInst_cmp hex hey, hev]
  cases hrun with
  | step hi hbv =>
    rw [hstep] at hi
    simp only [IRes.ok.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    have henv := bindVals_one hbv
    subst henv
    refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G,
      .single (hstepSpec vx vy t hfx hfy hxr hyr hbin), rfl, rfl,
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

/-- C3: `Sim` of the comparison's run, the cells, the ghost world and the world unchanged. -/
theorem cmp_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {c : CompOp} {x y : Operand} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : cmpOk P b r a v c x y [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.binary (.comp c) x y)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨_, _, _, _, _, _, _, hx, _, _, _, _, _, _, hv, _⟩ := cmpOk_cases hok
  obtain ⟨vx, hfx, -⟩ := hinv.vals _ _ hx
  have hxlt : x.value < b.values.size := hinv.envSize ▸ (Array.getElem?_eq_some_iff.mp hfx).1
  refine cmp_sim hok hinv (fun vx' vy t hfx' hfy' _ _ hbin => ?_) hrel hrun
  have hexpr : Fold.exprP P b (Fold.valP fr) (.binary (.comp c) x y) = some (.bool t) := by
    simp [Fold.exprP, Array.getElem?_eq_getElem hxlt, Fold.valP, hfx', hfy', hbin]
  exact Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) hexpr (hinv.envSize ▸ hv)

/-- Negated comparison operator (`notEq` <-> `eq`, `lt` <-> `gtEq`, `gt` <-> `ltEq`). -/
def negCmp : CompOp → CompOp
  | .eq => .notEq
  | .notEq => .eq
  | .lt => .gtEq
  | .ltEq => .gt
  | .gt => .ltEq
  | .gtEq => .lt

/-- C3 (2-instruction negated comparison): `define v = binary (comp c) x y` carried by
    `z1 = cmp cop ρ(x) ρ(y); z2 = is_zero z1`. -/
def cmp2Ok (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (c : CompOp) (x y : Operand) :
    List HStmt → Option Abs
  | [⟨[(z1, .int 1)], .base (.cmp cop ox oy)⟩, ⟨[(z2, .int 1)], .base (.isZero (.var z1'))⟩] =>
    match a.cls x.value, a.cls y.value with
    | some (.word bits sg), some (.word bits' sg') =>
      if bits' = bits ∧ sg' = sg ∧ 0 < bits ∧ (bits = 1 → c = .eq ∨ c = .notEq) ∧
          cmpIs (negCmp c) sg cop = true ∧ z1' = z1 ∧
          valIs r x.value (some ox) = true ∧ valIs r y.value (some oy) = true ∧ v < b.values.size ∧
          valClass P b v = some (.word 1 false) ∧ z1 ∉ a.dU ∧ z2 ∉ z1 :: a.dU ∧
          valIs r v (some (.var z2)) = true then
        some { a with dN := (v, .word 1 false) :: a.dN, dU := z2 :: z1 :: a.dU }
      else none
    | _, _ => none
  | _ => none

theorem cmp2Ok_nil {P : Program} {b : Body} {r : FnRec} {a : Abs} {v : ValueId} {c : CompOp} {x y : Operand} :
    cmp2Ok P b r a v c x y [] = none := rfl

theorem cmp2Ok_one {P : Program} {b : Body} {r : FnRec} {a : Abs} {v : ValueId} {c : CompOp} {x y : Operand}
    {i : HStmt} : cmp2Ok P b r a v c x y [i] = none := by
  simp [cmp2Ok]

theorem cmp2Ok_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {c : CompOp} {x y : Operand}
    {seg : List HStmt} (hok : cmp2Ok P b r a v c x y seg = some a') :
    ∃ z1 z2 cop ox oy bits sg,
      seg = [⟨[(z1, .int 1)], .base (.cmp cop ox oy)⟩, ⟨[(z2, .int 1)], .base (.isZero (.var z1))⟩] ∧
      a.cls x.value = some (.word bits sg) ∧ a.cls y.value = some (.word bits sg) ∧ 0 < bits ∧
      (bits = 1 → c = .eq ∨ c = .notEq) ∧ cmpIs (negCmp c) sg cop = true ∧ r.val x.value = some ox ∧
      r.val y.value = some oy ∧ v < b.values.size ∧ z1 ∉ a.dU ∧ z2 ∉ z1 :: a.dU ∧ r.val v = some (.var z2) ∧
      a' = { a with dN := (v, .word 1 false) :: a.dN, dU := z2 :: z1 :: a.dU } := by
  rcases seg with _ | ⟨⟨dsts1, inst1⟩, _ | ⟨⟨dsts2, inst2⟩, _ | _⟩⟩
  · simp [cmp2Ok] at hok
  · simp [cmp2Ok] at hok
  · unfold cmp2Ok at hok
    rcases dsts1 with _ | ⟨⟨z1, t1⟩, _ | _⟩ <;> try (simp at hok)
    cases t1 <;> try (simp at hok)
    rename_i w1
    by_cases hw1 : w1 = 1
    · subst hw1
      cases inst1 <;> try (simp at hok)
      rename_i binst1
      cases binst1 <;> try (simp at hok)
      rename_i cop ox oy
      rcases dsts2 with _ | ⟨⟨z2, t2⟩, _ | _⟩ <;> try (simp at hok)
      cases t2 <;> try (simp at hok)
      rename_i w2
      by_cases hw2 : w2 = 1
      · subst hw2
        cases inst2 <;> try (simp at hok)
        rename_i binst2
        cases binst2 <;> try (simp at hok)
        rename_i op2
        cases op2 <;> try (simp at hok)
        rename_i z1'
        split at hok
        · next bits sg bits' sg' hx hy =>
          split at hok
          · next hc =>
            obtain ⟨rfl, rfl, hb, hbool, hcop, rfl, hvx, hvy, hv, -, hz1, hz2, hvz⟩ := hc
            cases hok
            exact ⟨_, _, _, _, _, _, _, rfl, hx, hy, hb, hbool, hcop, valIs_eq hvx, valIs_eq hvy, hv, hz1,
              (fun hm => (List.mem_cons.mp hm).elim hz2.1 hz2.2), valIs_eq hvz, rfl⟩
          · cases hok
        · cases hok
      · simp [hw2] at hok
    · simp [hw1] at hok
  · simp [cmp2Ok] at hok

private theorem binaryP_negCmp {P : Program} {c : CompOp} {vx vy : Value} {t : Bool}
    (h : ∀ ty, Fold.binaryP P ty (.comp (negCmp c)) vx vy = some (.bool t)) :
    ∀ ty, Fold.binaryP P ty (.comp c) vx vy = some (.bool !t) := by
  intro ty
  have h0 := h ty
  cases vx <;> cases vy <;> simp only [Fold.binaryP, Option.some.injEq, Value.bool.injEq] at h0 ⊢ <;>
    try contradiction
  · subst h0
    cases c <;> apply Bool.eq_iff_iff.mpr <;> simp [negCmp, IntTy.compare, bne]
  · rename_i b1 b2
    cases c <;> simp only [negCmp] at h0 ⊢ <;> cases h0 <;> cases b1 <;> cases b2 <;> rfl

/-- Spec-side boolean evaluation for a 2-instruction statement (`cmp2Ok`), independent of `Host` and `ExecutionEnv`. -/
def PureBoolEval (P : Program) (b : Body) (fr : Frame) (st : Statement) (v : ValueId) (res : Bool) : Prop :=
  (∃ id c x y, st = ⟨id, .define v (.binary (.comp c) x y)⟩ ∧
    ∃ vx vy, fr.env[x.value]? = some (some vx) ∧ fr.env[y.value]? = some (some vy) ∧
      x.value < b.values.size ∧ (∀ ty, Fold.binaryP P ty (.comp c) vx vy = some (.bool res))) ∨
  (∃ id sp g f c p q resTy tyArgs x y, st = ⟨id, .define v (.call sp g #[x, y] #[])⟩ ∧
    P.funcs[g]? = some f ∧ f.kind = .intrinsic (.numeric (.binary (.comp c))) #[p, q] resTy tyArgs ∧
    ∃ vx vy t t', wordTy? P p = some t ∧ wordTy? P q = some t' ∧
      fr.env[x.value]? = some (some vx) ∧ fr.env[y.value]? = some (some vy) ∧
      (∀ ref, vx ≠ .ref ref) ∧ (∀ ref, vy ≠ .ref ref) ∧
      (∀ ty, Fold.binaryP P ty (.comp c) vx vy = some (.bool res)))

theorem PureBoolEval.stepTo {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {b : Body}
    {fr : Frame} {blk : Block} {st : Statement} {v : ValueId} {res : Bool} {rest : List Frame}
    {s : InterpState} {w : World} (heval : PureBoolEval P b fr st v res) (hat : AtStmt fr blk st)
    (hbody : fr.body = b) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.bool res)).succ :: rest⟩ s w := by
  rcases heval with ⟨id, c, x, y, rfl, vx, vy, hfx, hfy, hxlt, hbin⟩ |
      ⟨id, sp, g, f, c, p, q, resTy, tyArgs, x, y, rfl, hf, hk, vx, vy, t, t', ht, ht', hfx, hfy, hxr, hyr, hbin⟩
  · have hexpr : Fold.exprP P b (Fold.valP fr) (.binary (.comp c) x y) = some (.bool res) := by
      simp [Fold.exprP, Array.getElem?_eq_getElem hxlt, Fold.valP, hfx, hfy, hbin]
    exact Fold.stepTo_exprP hat hbody (fun _ _ h => Fold.valP_some h) hexpr hv
  · have ha : (#[x, y].mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[vx, vy] := by
      rw [Array.mapM_eq_mapM_toList]
      simp only [List.mapM_cons, List.mapM_nil, Frame.value, hfx, hfy, pure_bind]
      rfl
    have hx : Fold.intrinsicP P (.numeric (.binary (.comp c))) #[p, q] resTy #[vx, vy] = some (.bool res) := by
      simp [Fold.intrinsicP, wordTy?_spec2_vals ht ht' hxr hyr, hbin]
    exact Fold.stepTo_intrinsicP hat hf hk ha hx hv

/-- The class of field `k` of an aggregate's fields. -/
def aggField? : Fields → Nat → Option Class
  | .nil, _ => none
  | .cons c _, 0 => some c
  | .cons _ cs, k + 1 => aggField? cs k

/-- Intermediate state after the first instruction of a 2-instruction `opOk` statement:
    - `cmpNeg`: `z1 = cmp ...` done, ready for `z2 = is_zero z1` (`cmp2Ok`);
    - `enumExt`: `enum.assert_variant u k` done, ready for `z = enum.extract u k idx` (`enumProjOk`). -/
inductive HeadOp2 where
  | cmpNeg (st : Statement) (v : ValueId) (z1 z2 : Nat) (bVal : Bool) (preExit postExit : Abs)
  | enumExt (st : Statement) (v : ValueId) (op : Operand) (u z : Nat) (zty : Fe.Sonatina.Ty)
      (k idx : Nat) (vs : Variants) (ck : Class) (preExit postExit : Abs)

def HeadOp2.st : HeadOp2 → Statement
  | .cmpNeg st .. => st
  | .enumExt st .. => st

def HeadOp2.preExit : HeadOp2 → Abs
  | .cmpNeg _ _ _ _ _ pre _ => pre
  | .enumExt _ _ _ _ _ _ _ _ _ _ pre _ => pre

def HeadOp2.postExit : HeadOp2 → Abs
  | .cmpNeg _ _ _ _ _ _ post => post
  | .enumExt _ _ _ _ _ _ _ _ _ _ _ post => post

def HeadOp2.inst : HeadOp2 → HStmt
  | .cmpNeg _ _ z1 z2 _ _ _ => ⟨[(z2, .int 1)], .base (.isZero (.var z1))⟩
  | .enumExt _ _ _ u z zty k idx _ _ _ _ => ⟨[(z, zty)], .enumExtract (.var u) k idx⟩

def HeadOp2.midAbs : HeadOp2 → Abs
  | .cmpNeg _ _ z1 _ _ pre _ => { pre with dU := z1 :: pre.dU }
  | .enumExt _ _ _ _ _ _ _ _ _ _ pre _ => pre

def HeadOp2.Valid (P : Program) (b : Body) (r : FnRec) (fr : Frame) (env : HEnv) : HeadOp2 → Prop
  | .cmpNeg st v z1 z2 bVal preExit postExit =>
    v < b.values.size ∧ z1 ∉ preExit.dU ∧ z2 ∉ z1 :: preExit.dU ∧
      r.val v = some (.var z2) ∧
      postExit = { preExit with dN := (v, .word 1 false) :: preExit.dN, dU := z2 :: z1 :: preExit.dU } ∧
      evalOp env (.var z1) = some (.int 1 (if bVal then 1 else 0)) ∧
      PureBoolEval P b fr st v (!bVal)
  | .enumExt st v op u z _ k idx vs ck preExit postExit =>
    ∃ id cs, st = ⟨id, .define v (.projectValue op #[.variantField k idx])⟩ ∧
      preExit.cls op.value = some (.enum vs) ∧ r.val op.value = some (.var u) ∧
      (u, k) ∈ preExit.tags ∧ vs.get? k = some cs ∧ aggField? cs idx = some ck ∧
      v < b.values.size ∧ z ∉ preExit.dU ∧ r.val v = some (.var z) ∧
      postExit = { preExit with dN := (v, ck) :: preExit.dN, dU := z :: preExit.dU }

/-! ## C7: aggregates -/

/-- C7: the fields of an `aggregateMake` against the classes `cs` of the aggregate's fields and U's arguments: each field
    an N value of its field's class (the checker state's), U's argument the operand the plan holds it in. -/
def fieldsOk (r : FnRec) (a : Abs) : Fields → List Operand → List AggArg → Bool
  | .nil, [], [] => true
  | .cons c cs, f :: fs, .op o :: args => a.cls f.value == some c && valIs r f.value (some o) && fieldsOk r a cs fs args
  | _, _, _ => false

/-- C7: `define v = aggregateMake ty fields` carried by `z = agg.make T args`: `v` of an aggregate class `cs` (its
    type's), each field of its class where its argument reads (`fieldsOk`), `z` fresh where the plan holds `v`. -/
def aggOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (fields : Array Operand) :
    List HStmt → Option Abs
  | [⟨[(z, _)], .aggMake _ args⟩] =>
    match valClass P b v with
    | some (.agg cs) =>
      if fieldsOk r a cs fields.toList args = true ∧ v < b.values.size ∧ z ∉ a.dU ∧
          valIs r v (some (.var z)) = true then
        some { a with dN := (v, .agg cs) :: a.dN, dU := z :: a.dU }
      else none
    | _ => none
  | _ => none

/-- A field U builds from the immediate `arg`, against its value `x` of class `c`: as `heldAs` holds a value of a word
    class. -/
def immIs : Class → Value → AggArg → Bool
  | .word bits sg, .int n, .op (.imm bits' x) =>
    bits' == bits && bits != 1 && (Sem.IntTy.mk bits sg).fits n && x == (Sem.IntTy.mk bits sg).pattern n
  | .word bits _, .bool c, .op (.imm bits' x) => bits == 1 && bits' == 1 && x == if c then 1 else 0
  | _, _, _ => false

/-- `immIs` field by field. -/
def immsIs : Fields → List Value → List AggArg → Bool
  | .nil, [], [] => true
  | .cons c cs, x :: xs, arg :: args => immIs c x arg && immsIs cs xs args
  | _, _, _ => false

/-- `define v = enumMake _ variant fields` carried by `z = enum.make T variant args`: `v` of an enum class `vs`
    (its type's), variant `variant` having field classes `cs`, each field of its class (`fieldsOk`), `z` fresh where
    the plan holds `v`. -/
def enumOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (variant : Nat) (fields : Array Operand) :
    List HStmt → Option Abs
  | [⟨[(z, _)], .enumMake _ variant' args⟩] =>
    match valClass P b v with
    | some (.enum vs) =>
      if variant = variant' then
        match vs.get? variant with
        | some cs =>
          if fieldsOk r a cs fields.toList args = true ∧ v < b.values.size ∧ z ∉ a.dU ∧
              valIs r v (some (.var z)) = true then
            some { a with dN := (v, .enum vs) :: a.dN, dU := z :: a.dU, tags := (z, variant) :: a.tags }
          else none
        | none => none
      else none
    | _ => none
  | _ => none

/-- The aggregate/enum fold: `define v = e`, whose value the evaluator computes (`Fold.foldP`, as for `foldOk`) as an
    aggregate or enum of `v`'s class, carried by `z = agg.make T args` or `z = enum.make T variant args` of
    immediates (`immsIs`), `z` fresh where the plan holds `v`. -/
def aggFoldOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (e : Expr) : List HStmt → Option Abs
  | [⟨[(z, _)], .aggMake _ args⟩] =>
    match valClass P b v, Fold.foldP P b (known r a.dN) e with
    | some (.agg cs), some (.agg xs) =>
      if immsIs cs xs.toList args = true ∧ v < b.values.size ∧ z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
        some { a with dN := (v, .agg cs) :: a.dN, dU := z :: a.dU }
      else none
    | _, _ => none
  | [⟨[(z, _)], .enumMake _ variant args⟩] =>
    match valClass P b v, Fold.foldP P b (known r a.dN) e with
    | some (.enum vs), some (.variant tag xs) =>
      if tag = variant then
        match vs.get? tag with
        | some cs =>
          if immsIs cs xs.toList args = true ∧ v < b.values.size ∧ z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
            some { a with dN := (v, .enum vs) :: a.dN, dU := z :: a.dU, tags := (z, variant) :: a.tags }
          else none
        | none => none
      else none
    | _, _ => none
  | _ => none

/-- `define v = forward src` of a known payload-less enum variant carried by `z = enum.make T variant []`:
    when the compiler folds a forwarded unit variant (such as `Option::None`) to a fresh `enum.make`. -/
def enumUnitFwdOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (src : Operand) :
    List HStmt → Option Abs
  | [⟨[(z, _)], .enumMake _ variant []⟩] =>
    match a.cls src.value, valClass P b v, r.val src.value with
    | some (.enum vs), some (.enum vs'), some (.var u) =>
      if vs == vs' ∧ (u, variant) ∈ a.tags ∧ vs.get? variant == some .nil ∧
          v < b.values.size ∧ z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
        some { a with dN := (v, .enum vs) :: a.dN, dU := z :: a.dU, tags := (z, variant) :: a.tags }
      else none
    | _, _, _ => none
  | _ => none

/-- What `aggOk` accepts, as propositions. -/
theorem aggOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {fields : Array Operand}
    {seg : List HStmt} (hok : aggOk P b r a v fields seg = some a') :
    ∃ z ty T args cs, seg = [⟨[(z, ty)], .aggMake T args⟩] ∧ fieldsOk r a cs fields.toList args = true ∧
      v < b.values.size ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧ a' = { a with dN := (v, .agg cs) :: a.dN, dU := z :: a.dU } := by
  unfold aggOk at hok
  split at hok
  · next z ty T args =>
    split at hok
    · next cs _ =>
      split at hok
      · next hc =>
        obtain ⟨hf, hv, hz, hvz⟩ := hc
        cases hok
        exact ⟨z, ty, T, args, cs, rfl, hf, hv, hz, valIs_eq hvz, rfl⟩
      · cases hok
    · cases hok
  · cases hok

/-- What `enumOk` accepts, as propositions. -/
theorem enumOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {variant : Nat}
    {fields : Array Operand} {seg : List HStmt} (hok : enumOk P b r a v variant fields seg = some a') :
    ∃ z ty name args vs cs, seg = [⟨[(z, ty)], .enumMake name variant args⟩] ∧
      vs.get? variant = some cs ∧ fieldsOk r a cs fields.toList args = true ∧
      v < b.values.size ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧
      a' = { a with dN := (v, .enum vs) :: a.dN, dU := z :: a.dU, tags := (z, variant) :: a.tags } := by
  unfold enumOk at hok
  split at hok
  · next z ty name variant' args =>
    split at hok
    · next vs _ =>
      split at hok
      · next hvEq =>
        subst hvEq
        split at hok
        · next cs hget =>
          split at hok
          · next hc =>
            obtain ⟨hf, hv, hz, hvz⟩ := hc
            cases hok
            exact ⟨z, ty, name, args, vs, cs, rfl, hget, hf, hv, hz, valIs_eq hvz, rfl⟩
          · cases hok
        · cases hok
      · cases hok
    · cases hok
  · cases hok

/-- What `aggFoldOk` accepts, as propositions. -/
theorem aggFoldOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {e : Expr}
    {seg : List HStmt} (hok : aggFoldOk P b r a v e seg = some a') :
    (∃ z ty T args cs xs, seg = [⟨[(z, ty)], .aggMake T args⟩] ∧ Fold.foldP P b (known r a.dN) e = some (.agg xs) ∧
      immsIs cs xs.toList args = true ∧ v < b.values.size ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧
      a' = { a with dN := (v, .agg cs) :: a.dN, dU := z :: a.dU }) ∨
    (∃ z ty name variant args vs cs xs, seg = [⟨[(z, ty)], .enumMake name variant args⟩] ∧
      Fold.foldP P b (known r a.dN) e = some (.variant variant xs) ∧ vs.get? variant = some cs ∧
      immsIs cs xs.toList args = true ∧ v < b.values.size ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧
      a' = { a with dN := (v, .enum vs) :: a.dN, dU := z :: a.dU, tags := (z, variant) :: a.tags }) := by
  unfold aggFoldOk at hok
  split at hok
  · next z ty T args =>
    split at hok
    · next cs xs _ hx =>
      split at hok
      · next hc =>
        obtain ⟨hi, hv, hz, hvz⟩ := hc
        cases hok
        exact .inl ⟨z, ty, T, args, cs, xs, rfl, hx, hi, hv, hz, valIs_eq hvz, rfl⟩
      · cases hok
    · cases hok
  · next z ty name variant args =>
    split at hok
    · next vs tag xs _ hx =>
      split at hok
      · next htv =>
        subst htv
        split at hok
        · next cs hget =>
          split at hok
          · next hc =>
            obtain ⟨hi, hv, hz, hvz⟩ := hc
            cases hok
            exact .inr ⟨z, ty, name, tag, args, vs, cs, xs, rfl, hx, hget, hi, hv, hz, valIs_eq hvz, rfl⟩
          · cases hok
        · cases hok
      · cases hok
    · cases hok
  · cases hok

/-- C7's fields: the frame's values, and, when U's arguments evaluate, related to them field by field. -/
theorem fieldsOk_rel {G : W} {s : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} (hinv : Inv G s base P b r fr env a) (ctx : Fe.Sonatina.H.Ctx) :
    ∀ {cs : Fields} {fs : List Operand} {args : List AggArg}, fieldsOk r a cs fs args = true →
      ∃ xs, fs.mapM (fun f => Fold.valP fr f.value) = some xs ∧
        ∀ hs, args.mapM (evalAggArg ctx env) = some hs → FieldsRel G s cs xs hs
  | .nil, [], [], _ => ⟨[], rfl, fun hs h => by cases h; trivial⟩
  | .cons c cs, f :: fs, .op o :: args, h => by
    simp only [fieldsOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hc, hvi⟩, hrest⟩ := h
    obtain ⟨x, hx, hrel⟩ := hinv.vals _ _ hc
    rw [valIs_eq hvi, Option.bind_some] at hrel
    obtain ⟨xs, hxs, hfs⟩ := fieldsOk_rel hinv ctx hrest
    refine ⟨x :: xs, by rw [List.mapM_cons, hxs]; simp [Fold.valP, hx], fun hs hm => ?_⟩
    simp only [List.mapM_cons, evalAggArg, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hm
    obtain ⟨y, hy, ys, hys, rfl⟩ := hm
    rw [hy] at hrel
    exact ⟨hrel, hfs ys hys⟩
  | .nil, _ :: _, _, h | .nil, [], _ :: _, h => by simp [fieldsOk] at h
  | .cons _ _, [], _, h | .cons _ _, _ :: _, [], h | .cons _ _, _ :: _, .zero _ :: _, h => by simp [fieldsOk] at h

/-- The immediates of the aggregate fold evaluate, related to the fields' values. -/
theorem immsIs_rel {G : W} {s : InterpState} {env : HEnv} (ctx : Fe.Sonatina.H.Ctx) :
    ∀ {cs : Fields} {xs : List Value} {args : List AggArg}, immsIs cs xs args = true →
      ∃ hs, args.mapM (evalAggArg ctx env) = some hs ∧ FieldsRel G s cs xs hs
  | .nil, [], [], _ => ⟨[], rfl, trivial⟩
  | .cons c cs, x :: xs, arg :: args, h => by
    simp only [immsIs, Bool.and_eq_true] at h
    obtain ⟨hi, hrest⟩ := h
    obtain ⟨hs, hm, hrel⟩ := immsIs_rel (G := G) (s := s) (env := env) ctx hrest
    have hx : ∃ y, evalAggArg ctx env arg = some y ∧ ValRel G s c x (some y) := by
      unfold immIs at hi
      split at hi
      · next bits sg n bits' p =>
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hi
        obtain ⟨⟨⟨rfl, h1⟩, hf⟩, rfl⟩ := hi
        exact ⟨_, rfl, rfl, rfl, h1, hf⟩
      · next bits sg c' bits' p =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hi
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hi
        exact ⟨_, rfl, rfl, rfl, rfl⟩
      · cases hi
    obtain ⟨y, hy, hry⟩ := hx
    exact ⟨y :: hs, by rw [List.mapM_cons, hy, hm]; rfl, hry, hrel⟩
  | .nil, _ :: _, _, h | .nil, [], _ :: _, h => by simp [immsIs] at h
  | .cons _ _, [], _, h | .cons _ _, _ :: _, [], h => by simp [immsIs] at h

/-- `agg.make` of arguments that evaluate: the aggregate of them, the state unchanged; no exit, no `ub`. -/
theorem stepInst_aggMake {ctx : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {T : Fe.Sonatina.Ty} {args : List AggArg} :
    (∀ vals st', stepInst ctx I env st (.aggMake T args) = .ok vals st' →
      ∃ hs, args.mapM (evalAggArg ctx env) = some hs ∧ vals = [.agg hs] ∧ st' = st) ∧
    (∀ e, stepInst ctx I env st (.aggMake T args) ≠ .exit e) ∧ stepInst ctx I env st (.aggMake T args) ≠ .ub := by
  cases hm : args.mapM (evalAggArg ctx env) with
  | none => simp [stepInst, hm]
  | some hs =>
    simp only [stepInst, hm]
    refine ⟨fun vals st' h => ?_, fun e h => ?_, fun h => ?_⟩
    all_goals split_ifs at h
    all_goals (cases h; exact ⟨hs, rfl, rfl, rfl⟩)

/-- A one-instruction aggregate (C7, the aggregate fold): the spec's steps to the frame with `v` defined as `x`, U's
    `agg.make` of arguments that evaluate to values related to `x`'s fields: `Sim` of the instruction's run. -/
theorem aggMake_sim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a : Abs} {v z : Nat}
    {ty T : Fe.Sonatina.Ty} {args : List AggArg} {cs : Fields} {xs : Array Value} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut} (hinv : Inv G s base P b r fr env a)
    (hsteps : Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.agg xs)).succ :: rest⟩ s w)
    (hrel_args : ∀ hs', args.mapM (evalAggArg S.ctx env) = some hs' → FieldsRel G s cs xs.toList hs')
    (hv : v < b.values.size) (hz : z ∉ a.dU) (hvz : r.val v = some (.var z)) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs ⟨[(z, ty)], .aggMake T args⟩ o) :
    Sim P host I base b r rest G s w fr { a with dN := (v, .agg cs) :: a.dN, dU := z :: a.dU } 1 o := by
  obtain ⟨hok, hnx, hnu⟩ := stepInst_aggMake (ctx := S.ctx) (I := I) (env := env) (st := hs) (T := T) (args := args)
  cases hrun with
  | step hi hbv =>
    obtain ⟨hs', hm, rfl, rfl⟩ := hok _ _ hi
    have henv := bindVals_one hbv
    subst henv
    refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl,
      Inv.setVal hinv (fun k hk => insert_ne (fun he => hz (he ▸ hk))) (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_,
      hrel⟩
    · rw [hvz]
      simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      exact hrel_args hs' hm
    · intro k hk
      rw [hvz] at hk
      cases hk
      exact List.mem_cons_self
  | exit hi => exact absurd hi (hnx _)
  | ub hi => exact absurd hi hnu
  | alloca hi => simp at hi
  | objAlloc hi => simp at hi
  | malloc hi => simp at hi
  | exhausted hi => simp at hi

/-- C7: `Sim` of the aggregate's run, the cells, the ghost world and the world unchanged. -/
theorem agg_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {ty : TypeId} {fields : Array Operand} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : aggOk P b r a v fields [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.aggregateMake ty fields)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨z, zty, T, args, cs, hi, hf, hv, hz, hvz, rfl⟩ := aggOk_cases hok
  simp only [List.cons.injEq, and_true] at hi
  subst hi
  obtain ⟨xs, hxs, hfs⟩ := fieldsOk_rel hinv S.ctx hf
  have hexpr : Fold.exprP P b (Fold.valP fr) (.aggregateMake ty fields) = some (.agg xs.toArray) := by
    simp [Fold.exprP, Array.mapM_eq_mapM_toList, hxs]
  exact aggMake_sim hinv (.single (Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) hexpr
    (hinv.envSize ▸ hv))) (fun hs' hm => by simpa using hfs hs' hm) hv hz hvz hrel hrun

/-- `enum.make` of arguments that evaluate: the enum aggregate of tag and payload, state unchanged; no exit, no `ub`. -/
theorem stepInst_enumMake {ctx : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {name : String} {variant : Nat} {args : List AggArg} :
    (∀ vals st', stepInst ctx I env st (.enumMake name variant args) = .ok vals st' →
      ∃ tb hs, args.mapM (evalAggArg ctx env) = some hs ∧ vals = [.agg [.int tb variant, .agg hs]] ∧ st' = st) ∧
    (∀ e, stepInst ctx I env st (.enumMake name variant args) ≠ .exit e) ∧
    stepInst ctx I env st (.enumMake name variant args) ≠ .ub := by
  cases hm : args.mapM (evalAggArg ctx env) with
  | none => simp [stepInst, hm]
  | some hs =>
    cases htb : Fe.Sonatina.H.enumTagBits ctx.structs name with
    | none => simp [stepInst, hm, htb]
    | some tb =>
      simp only [stepInst, hm, htb]
      refine ⟨fun vals st' h => ?_, fun e h => ?_, fun h => ?_⟩
      all_goals split_ifs at h
      all_goals (cases h; exact ⟨tb, hs, rfl, rfl, rfl⟩)

/-- A one-instruction enum (`enumOk`, enum fold): the spec's steps to the frame with `v` defined as `.variant tag xs`,
    U's `enum.make`: `Sim` of the instruction's run. -/
theorem enumMake_sim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a : Abs} {v z variant : Nat}
    {ty : Fe.Sonatina.Ty} {name : String} {args : List AggArg} {vs : Variants} {cs : Fields} {xs : Array Value}
    {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut} (hinv : Inv G s base P b r fr env a)
    (hsteps : Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.variant variant xs)).succ :: rest⟩ s w)
    (hget : vs.get? variant = some cs)
    (hrel_args : ∀ hs', args.mapM (evalAggArg S.ctx env) = some hs' → FieldsRel G s cs xs.toList hs')
    (hv : v < b.values.size) (hz : z ∉ a.dU) (hvz : r.val v = some (.var z)) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs ⟨[(z, ty)], .enumMake name variant args⟩ o) :
    Sim P host I base b r rest G s w fr { a with dN := (v, .enum vs) :: a.dN, dU := z :: a.dU, tags := (z, variant) :: a.tags } 1 o := by
  obtain ⟨hok, hnx, hnu⟩ := stepInst_enumMake (ctx := S.ctx) (I := I) (env := env) (st := hs)
    (name := name) (variant := variant) (args := args)
  cases hrun with
  | step hi hbv =>
    obtain ⟨tb, hs', hm, rfl, rfl⟩ := hok _ _ hi
    have henv := bindVals_one hbv
    subst henv
    have hbase : Inv G s base P b r (fr.setVal v (.variant variant xs)).succ
        (env.insert z (.agg [.int tb variant, .agg hs'])) { a with dN := (v, .enum vs) :: a.dN, dU := z :: a.dU } :=
      Inv.setVal hinv (fun k hk => insert_ne (fun he => hz (he ▸ hk))) (fun _ h => List.mem_cons_of_mem _ h) hv
        (by rw [hvz]; simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
            exact ⟨tb, hs', rfl, variantsRel_iff.mpr ⟨cs, hget, hrel_args hs' hm⟩⟩)
        (by intro k hk; rw [hvz] at hk; cases hk; exact List.mem_cons_self)
    refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl,
      { hbase with
        tags := by
          intro u k hk
          rcases List.mem_cons.mp hk with ⟨rfl, rfl⟩ | hk'
          · exact ⟨List.mem_cons_self, tb, hs', Std.TreeMap.getElem?_insert_self⟩
          · exact hbase.tags u k hk' },
      hrel⟩
  | exit hi => exact absurd hi (hnx _)
  | ub hi => exact absurd hi hnu
  | alloca hi => simp at hi
  | objAlloc hi => simp at hi
  | malloc hi => simp at hi
  | exhausted hi => simp at hi

/-- `enumOk`: `Sim` of `enum.make`'s run. -/
theorem enum_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v variant : Nat} {ty : TypeId} {fields : Array Operand} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : enumOk P b r a v variant fields [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.enumMake ty variant fields)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨z, zty, name, args, vs, cs, hi, hget, hf, hv, hz, hvz, rfl⟩ := enumOk_cases hok
  simp only [List.cons.injEq, and_true] at hi
  subst hi
  obtain ⟨xs, hxs, hfs⟩ := fieldsOk_rel hinv S.ctx hf
  have hexpr : Fold.exprP P b (Fold.valP fr) (.enumMake ty variant fields) = some (.variant variant xs.toArray) := by
    simp [Fold.exprP, Array.mapM_eq_mapM_toList, hxs]
  exact enumMake_sim hinv (.single (Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) hexpr
    (hinv.envSize ▸ hv))) hget (fun hs' hm => by simpa using hfs hs' hm) hv hz hvz hrel hrun

/-- `enumUnitFwdOk`: `Sim` of `enum.make` re-materializing a known payload-less variant on `forward`. -/
theorem enumUnitFwd_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {src : Operand} {i : HStmt} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : enumUnitFwdOk P b r a v src [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.forward src)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  unfold enumUnitFwdOk at hok
  split at hok; swap; · cases hok
  next z zty name variant hi =>
  simp only [List.cons.injEq, and_true] at hi
  subst hi
  split at hok; swap; · cases hok
  next vs vs' u hcls _ hrv =>
  split at hok; swap; · cases hok
  next hc =>
  obtain ⟨_, htag, hget, hv, hz, hvz⟩ := hc
  cases hok
  have hget' : vs.get? variant = some .nil := beq_iff_eq.mp hget
  obtain ⟨x, hx, hrx⟩ := hinv.vals src.value (.enum vs) hcls
  obtain ⟨_, tb, hsp, hu⟩ := hinv.tags u variant htag
  rw [hrv, Option.bind_some, evalOp, hu] at hrx
  cases x with
  | variant tag xs =>
    obtain ⟨tb', hsp', heq, hvr⟩ := hrx
    cases heq
    obtain ⟨cs, hget2, hfr⟩ := variantsRel_iff.mp hvr
    rw [hget'] at hget2
    cases hget2
    cases hxs : xs.toList with
    | nil =>
      have hxs' : xs = #[] := Array.toList_inj.mp (by simpa using hxs)
      subst hxs'
      have hexpr : Fold.exprP P b (Fold.valP fr) (.forward src) = some (.variant variant #[]) := by
        simp [Fold.exprP, Fold.valP, hx]
      exact enumMake_sim hinv (.single (Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) hexpr
        (hinv.envSize ▸ hv))) hget' (fun hs' hm => by cases hm; trivial) hv hz (valIs_eq hvz) hrel hrun
    | cons _ _ => rw [hxs] at hfr; cases hfr
  | _ => cases hrx

/-- The aggregate/enum fold: `Sim` of the aggregate or enum's run, cells/world unchanged. -/
theorem aggFold_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {e : Expr} {i : HStmt} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : aggFoldOk P b r a v e [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v e⟩) (hrel : StRel G s w hs) (hrun : InstRun S I env hs i o) :
    Sim P host I base b r rest G s w fr a' 1 o := by
  rcases aggFoldOk_cases hok with
      ⟨z, zty, T, args, cs, xs, hi, hx, him, hv, hz, hvz, rfl⟩ |
      ⟨z, zty, name, variant, args, vs, cs, xs, hi, hx, hget, him, hv, hz, hvz, rfl⟩
  · simp only [List.cons.injEq, and_true] at hi
    subst hi
    obtain ⟨hs₀, hm₀, hrel₀⟩ := immsIs_rel (G := G) (s := s) (env := env) S.ctx him
    exact aggMake_sim hinv
      (Fold.foldP_steps hat hinv.frOk hinv.body (fun u y h => known_sound hinv h) hx (hinv.envSize ▸ hv))
      (fun hs' hm => by rw [hm₀] at hm; cases hm; exact hrel₀) hv hz hvz hrel hrun
  · simp only [List.cons.injEq, and_true] at hi
    subst hi
    obtain ⟨hs₀, hm₀, hrel₀⟩ := immsIs_rel (G := G) (s := s) (env := env) S.ctx him
    exact enumMake_sim hinv
      (Fold.foldP_steps hat hinv.frOk hinv.body (fun u y h => known_sound hinv h) hx (hinv.envSize ▸ hv))
      hget (fun hs' hm => by rw [hm₀] at hm; cases hm; exact hrel₀) hv hz hvz hrel hrun

/-! ## C4: wrapping arithmetic and bitwise operations -/

/-- C4: `bop` is U's binary instruction of `op` at signedness `sg`: wrapping `+`, `-`, `*`; `&`, `|`, `^`;
    shifts `shl`, `shr` (unsigned) and `sar` (signed). -/
def binIs (sg : Bool) : BinOp → Fe.Sonatina.BinOp → Bool
  | .add .wrapping, .add | .sub .wrapping, .sub | .mul .wrapping, .mul
  | .bitAnd, .and | .bitOr, .or | .bitXor, .xor
  | .shl, .shl => true
  | .shr, .shr => !sg
  | .shr, .sar => sg
  | _, _ => false

/-- Shifts in Sonatina take `(shift, value)` while Fe takes `(value, shift)`. -/
def binSwapped : BinOp → Bool
  | .shl | .shr => true
  | _ => false

/-- C4: `define v = op x y` computed at the integer type `ty` (the spec's: for `binary`, the type of `x`; for a numeric
    intrinsic, the word of its first parameter, `wordTy?`), carried by `z = bop ox oy` (`binIs`, operands swapped for
    shifts), the operands and `v` of the class of `ty` (an integer of more than one bit), `z` fresh where the plan holds `v`. -/
def arithOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (op : BinOp) (ty : TypeId)
    (x y : ValueId) : List HStmt → Option Abs
  | [⟨[(z, _)], .base (.bin bop ox oy)⟩] =>
    match intTy? P ty with
    | some ⟨bits, sg⟩ =>
      let uox := if binSwapped op then oy else ox
      let uoy := if binSwapped op then ox else oy
      if 1 < bits ∧ binIs sg op bop = true ∧ a.cls x = some (.word bits sg) ∧ a.cls y = some (.word bits sg) ∧
          valIs r x (some uox) = true ∧ valIs r y (some uoy) = true ∧ v < b.values.size ∧
          valClass P b v = some (.word bits sg) ∧ z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
        some { a with dN := (v, .word bits sg) :: a.dN, dU := z :: a.dU }
      else none
    | none => none
  | _ => none

/-- What `arithOk` accepts, as propositions. -/
theorem arithOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {op : BinOp} {ty : TypeId}
    {x y : ValueId} {seg : List HStmt} (hok : arithOk P b r a v op ty x y seg = some a') :
    ∃ z zt bop ox oy bits sg, seg = [⟨[(z, zt)], .base (.bin bop ox oy)⟩] ∧ intTy? P ty = some ⟨bits, sg⟩ ∧
      1 < bits ∧ binIs sg op bop = true ∧ a.cls x = some (.word bits sg) ∧ a.cls y = some (.word bits sg) ∧
      r.val x = some (if binSwapped op then oy else ox) ∧ r.val y = some (if binSwapped op then ox else oy) ∧
      v < b.values.size ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧
      a' = { a with dN := (v, .word bits sg) :: a.dN, dU := z :: a.dU } := by
  unfold arithOk at hok
  split at hok
  · next z zt bop ox oy =>
    split at hok
    · next bits sg hty =>
      by_cases hsw : binSwapped op = true <;>
      · simp only [hsw, ite_true, ite_false, Bool.false_eq_true] at hok ⊢
        split at hok
        · next hc =>
          obtain ⟨hb, hop, hx, hy, hvx, hvy, hv, -, hz, hvz⟩ := hc
          cases hok
          exact ⟨z, zt, bop, ox, oy, bits, sg, rfl, hty, hb, hop, hx, hy, valIs_eq hvx, valIs_eq hvy, hv, hz,
            valIs_eq hvz, rfl⟩
        · cases hok
    · cases hok
  · cases hok

theorem fits_fdiv_pow2 {bits : Nat} {sg : Bool} {a : Int} (_hb : 0 < bits)
    (ha : (Sem.IntTy.mk bits sg).fits a = true) (q : Nat) :
    (Sem.IntTy.mk bits sg).fits (a.fdiv ((2 : Int) ^ q)) = true := by
  have h2pos : (0 : Int) < (2 : Int) ^ q := by positivity
  rw [Int.fdiv_eq_ediv_of_nonneg a (le_of_lt h2pos)]
  simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, decide_eq_true_eq] at ha ⊢
  by_cases ha0 : 0 ≤ a
  · have hle : a / (2 : Int) ^ q ≤ a := Int.ediv_le_self _ ha0
    have hge : 0 ≤ a / (2 : Int) ^ q := Int.ediv_nonneg ha0 (le_of_lt h2pos)
    cases sg <;> simp_all <;> omega
  · have ha_neg : a < 0 := by omega
    have hlt : a / (2 : Int) ^ q < 0 := Int.ediv_neg_of_neg_of_pos ha_neg h2pos
    have hle : a ≤ a / (2 : Int) ^ q := by
      have hmul := Int.mul_ediv_add_emod a ((2 : Int) ^ q)
      have hmod_ge : 0 ≤ a % (2 : Int) ^ q := Int.emod_nonneg a (ne_of_gt h2pos)
      have hmod_lt : a % (2 : Int) ^ q < (2 : Int) ^ q := Int.emod_lt_of_pos a h2pos
      nlinarith
    cases sg <;> simp_all <;> omega

/-- C4 on integers: the spec's operation at an integer type and U's instruction on the patterns agree. -/
theorem binIs_eval {op : BinOp} {bop : Fe.Sonatina.BinOp} {bits : Nat} {sg : Bool}
    (hop : binIs sg op bop = true) (hb : 0 < bits) {a c : Int} (hfa : (Sem.IntTy.mk bits sg).fits a = true) :
    ∃ z, (Sem.IntTy.mk bits sg).arith op a c = .ok z ∧ (Sem.IntTy.mk bits sg).fits z = true ∧
      (let p := (Sem.IntTy.mk bits sg).pattern a
       let q := (Sem.IntTy.mk bits sg).pattern c
       (if binSwapped op then bop.eval bits q p else bop.eval bits p q) = (Sem.IntTy.mk bits sg).pattern z) := by
  have hpa := Sem.IntTy.pattern_lt ⟨bits, sg⟩ a
  have hpc := Sem.IntTy.pattern_lt ⟨bits, sg⟩ c
  have hca := pattern_cast ⟨bits, sg⟩ a
  have hcc := pattern_cast ⟨bits, sg⟩ c
  have hfit0 : (Sem.IntTy.mk bits sg).fits 0 = true := by
    simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, decide_eq_true_eq]
    have h1 : (1 : Int) ≤ 2 ^ (bits - 1) := by exact_mod_cast Nat.one_le_two_pow
    have h2 : (1 : Int) ≤ 2 ^ bits := by exact_mod_cast Nat.one_le_two_pow
    cases sg <;> simp <;> omega
  cases op <;> cases bop <;> simp only [binIs, Bool.false_eq_true] at hop
  all_goals (try (rename_i ov; cases ov <;> try simp only [Bool.false_eq_true] at hop))
  · refine ⟨_, rfl, fits_wrap _ hb _, ?_⟩
    rw [pattern_wrap, ← wrap_pattern bits sg (a + c)]
    simp only [binSwapped, Bool.false_eq_true, ↓reduceIte, Fe.Sonatina.BinOp.eval]
    apply wrap_congr
    rw [hca, hcc]
    exact (Int.add_emod a c _).symm
  · refine ⟨_, rfl, fits_wrap _ hb _, ?_⟩
    rw [pattern_wrap, ← wrap_pattern bits sg (a - c)]
    simp only [binSwapped, Bool.false_eq_true, ↓reduceIte, Fe.Sonatina.BinOp.eval]
    apply wrap_congr
    rw [hca, hcc]
    exact (Int.sub_emod a c _).symm
  · refine ⟨_, rfl, fits_wrap _ hb _, ?_⟩
    rw [pattern_wrap, ← wrap_pattern bits sg (a * c)]
    simp only [binSwapped, Bool.false_eq_true, ↓reduceIte, Fe.Sonatina.BinOp.eval]
    apply wrap_congr
    rw [hca, hcc]
    exact (Int.mul_emod a c _).symm
  · refine ⟨_, rfl, ?_, ?_⟩
    · dsimp [Sem.IntTy.shl]
      split <;> [exact hfit0; exact fits_wrap _ hb _]
    · dsimp [Sem.IntTy.shl]
      simp only [binSwapped, ↓reduceIte, Fe.Sonatina.BinOp.eval]
      split
      · simp [Sem.IntTy.pattern]
      · rw [pattern_wrap, ← wrap_pattern bits sg (a * 2 ^ (Sem.IntTy.mk bits sg).pattern c)]
        apply wrap_congr
        rw [Nat.shiftLeft_eq]
        push_cast
        rw [hca]
        rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  · cases sg
    · have hfa' : (0 : Int) ≤ a ∧ a ≤ (2 : Int) ^ bits - 1 := by
        simpa [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max] using hfa
      have ha_nonneg : 0 ≤ a := hfa'.1
      have ha_lt : a < (2 : Int) ^ bits := by omega
      have hp_eq : ((Sem.IntTy.mk bits false).pattern a : Int) = a := by
        rw [hca, Int.emod_eq_of_lt ha_nonneg ha_lt]
      refine ⟨_, rfl, ?_, ?_⟩
      · dsimp [Sem.IntTy.shr]
        split
        · have hnot : ¬ a < 0 := by omega
          simp [hnot, hfit0]
        · exact fits_fdiv_pow2 hb hfa _
      · dsimp [Sem.IntTy.shr]
        simp only [binSwapped, ↓reduceIte, Fe.Sonatina.BinOp.eval]
        split
        · have hnot : ¬ a < 0 := by omega
          simp [hnot, Sem.IntTy.pattern]
        · rw [Int.fdiv_eq_ediv_of_nonneg a (by positivity), Nat.shiftRight_eq_div_pow]
          have hdiv_lt : (Sem.IntTy.mk bits false).pattern a / 2 ^ (Sem.IntTy.mk bits false).pattern c < 2 ^ bits :=
            lt_of_le_of_lt (Nat.div_le_self _ _) hpa
          have heq : a / ((2 : Int) ^ (Sem.IntTy.mk bits false).pattern c) =
              (((Sem.IntTy.mk bits false).pattern a / 2 ^ (Sem.IntTy.mk bits false).pattern c : Nat) : Int) := by
            conv_lhs => rw [← hp_eq]
            rw [Int.natCast_ediv, Int.natCast_pow]
            rfl
          rw [heq]
          unfold Sem.IntTy.pattern
          rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hdiv_lt), Int.toNat_natCast]
    · simp at hop
  · cases sg
    · simp at hop
    · have hsgn : Fe.Sonatina.signed bits ((Sem.IntTy.mk bits true).pattern a) = a := int_of_pattern hb hfa
      have hfitm1 : (Sem.IntTy.mk bits true).fits (-1) = true := by
        simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, ↓reduceIte, decide_eq_true_eq]
        have h1 : (1 : Int) ≤ 2 ^ (bits - 1) := by exact_mod_cast Nat.one_le_two_pow
        omega
      refine ⟨_, rfl, ?_, ?_⟩
      · dsimp [Sem.IntTy.shr]
        split
        · split <;> [exact hfitm1; exact hfit0]
        · exact fits_fdiv_pow2 hb hfa _
      · dsimp [Sem.IntTy.shr]
        simp only [binSwapped, ↓reduceIte, Fe.Sonatina.BinOp.eval, hsgn]
        split
        · split
          · have h2pi : (1 : Int) ≤ (2 ^ bits : Nat) := by exact_mod_cast Nat.one_le_two_pow
            simp only [Sem.IntTy.pattern]
            have hmod : (-1 : Int) % (2 ^ bits : Nat) = (2 ^ bits : Nat) - 1 := by
              have hm := Int.mul_ediv_add_emod (-1) (2 ^ bits : Nat)
              have hr0 : 0 ≤ (-1 : Int) % (2 ^ bits : Nat) := Int.emod_nonneg (-1) (by omega)
              have hrm : (-1 : Int) % (2 ^ bits : Nat) < (2 ^ bits : Nat) := Int.emod_lt_of_pos (-1) (by omega)
              set q := (-1 : Int) / (2 ^ bits : Nat)
              have hq1 : q ≤ -1 := by by_contra h; nlinarith
              have hq2 : -1 ≤ q := by by_contra h; nlinarith
              have hq : q = -1 := by omega
              rw [hq] at hm
              linarith
            rw [hmod]
            omega
          · simp [Sem.IntTy.pattern]
        · rw [Int.fdiv_eq_ediv_of_nonneg a (by positivity)]
          simpa using wrap_pattern bits true (a / (2 : Int) ^ (Sem.IntTy.mk bits true).pattern c)
  · have h := Nat.and_lt_two_pow ((Sem.IntTy.mk bits sg).pattern a) hpc
    exact ⟨_, rfl, fits_ofPattern _ hb h, (pattern_ofPattern' _ h).symm⟩
  · have h := Nat.or_lt_two_pow hpa hpc
    exact ⟨_, rfl, fits_ofPattern _ hb h, (pattern_ofPattern' _ h).symm⟩
  · have h := Nat.xor_lt_two_pow hpa hpc
    exact ⟨_, rfl, fits_ofPattern _ hb h, (pattern_ofPattern' _ h).symm⟩

/-- C4's operands, related to what U holds for them: integers, the spec's operation at `ty` defined and related to U's
    instruction on their patterns. -/
theorem arith_rel {W : W} {s : InterpState} {P : Program} {ty : TypeId} {op : BinOp} {bop : Fe.Sonatina.BinOp}
    {bits : Nat} {sg : Bool} {x y : Value} {hx hy : Option Fe.Sonatina.H.Val}
    (hty : intTy? P ty = some ⟨bits, sg⟩) (hb : 1 < bits) (hop : binIs sg op bop = true)
    (hrx : ValRel W s (.word bits sg) x hx) (hry : ValRel W s (.word bits sg) y hy) :
    ∃ n m p q z, x = .int n ∧ y = .int m ∧ hx = some (.int bits p) ∧ hy = some (.int bits q) ∧
      Fold.binaryP P ty op x y = some z ∧
      ValRel W s (.word bits sg) z (some (.int bits (if binSwapped op then bop.eval bits q p else bop.eval bits p q))) := by
  rcases valRel_word_cases hrx with ⟨n, rfl, rfl, -, hfa⟩ | ⟨-, -, -, h1⟩
  · rcases valRel_word_cases hry with ⟨m, rfl, rfl, -, -⟩ | ⟨-, -, -, h1⟩
    · obtain ⟨z, har, hfits, hev⟩ := binIs_eval hop (by omega : 0 < bits) hfa (c := m)
      refine ⟨n, m, _, _, .int z, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · cases op <;> simp only [binIs, Bool.false_eq_true] at hop <;>
          simp [Fold.binaryP, hty, har, Fold.opP]
      · rw [hev]
        exact ⟨rfl, rfl, by omega, hfits⟩
    · omega
  · omega

/-- U's binary instruction on two integers of one width, `bop` no generic division: an integer, the state unchanged. -/
theorem stepInst_bin {ctx : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {bop : Fe.Sonatina.BinOp} {ox oy : Fe.Sonatina.Operand} {bits p q : Nat} (hg : bop.generic = false)
    (hx : evalOp env ox = some (.int bits p)) (hy : evalOp env oy = some (.int bits q)) :
    stepInst ctx I env st (.base (.bin bop ox oy)) = .ok [.int bits (bop.eval bits p q)] st := by
  simp [stepInst, hx, hy, hg, Fe.Sonatina.H.binVal, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits]

theorem binIs_generic {sg : Bool} {op : BinOp} {bop : Fe.Sonatina.BinOp} (h : binIs sg op bop = true) :
    bop.generic = false := by
  cases op <;> cases bop <;> simp_all [binIs, Fe.Sonatina.BinOp.generic]

/-- A pure U instruction `z = inst` that gives `hz`, the state unchanged, against the spec's steps to the frame with `v`
    defined as `x`, related to `hz` at the class `c`: `Sim` of the instruction's run. -/
theorem inst1_sim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a : Abs} {v z : Nat}
    {zt : Fe.Sonatina.Ty} {inst : Fe.Sonatina.Inst} {c : Class} {x : Value} {hz : Fe.Sonatina.H.Val}
    {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut} (hinv : Inv G s base P b r fr env a)
    (hsteps : Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v x).succ :: rest⟩ s w)
    (hi : stepInst S.ctx I env hs (.base inst) = .ok [hz] hs) (hal : ∀ ty, inst ≠ .alloca ty)
    (hma : ∀ o, inst ≠ .malloc o) (hx : ValRel G s c x (some hz)) (hv : v < b.values.size) (hzU : z ∉ a.dU)
    (hvz : r.val v = some (.var z)) (hrel : StRel G s w hs) (hrun : InstRun S I env hs ⟨[(z, zt)], .base inst⟩ o) :
    Sim P host I base b r rest G s w fr { a with dN := (v, c) :: a.dN, dU := z :: a.dU } 1 o := by
  cases hrun with
  | step hi' hbv =>
    rw [hi] at hi'
    simp only [IRes.ok.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    have henv := bindVals_one hbv
    subst henv
    refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s G, hsteps, rfl, rfl,
      Inv.setVal hinv (fun k hk => insert_ne (fun he => hzU (he ▸ hk))) (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_,
      hrel⟩
    · rw [hvz]
      simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      exact hx
    · intro k hk
      rw [hvz] at hk
      cases hk
      exact List.mem_cons_self
  | exit hi' => rw [hi] at hi'; cases hi'
  | ub hi' => rw [hi] at hi'; cases hi'
  | alloca hi' => simp only [HInst.base.injEq] at hi'; exact absurd hi' (hal _)
  | objAlloc hi' => simp at hi'
  | malloc hi' => simp only [HInst.base.injEq] at hi'; exact absurd hi' (hma _)
  | exhausted hi' => simp only [HInst.base.injEq] at hi'; exact absurd hi' (hma _)

/-- C4: `Sim` of the instruction's run against the spec's steps to `v` defined as the operation's value (`hstep`, the
    statement's: `binary` or a numeric intrinsic), the cells, the ghost world and the world unchanged. -/
theorem arith_sim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {v : ValueId}
    {op : BinOp} {ty : TypeId} {x y : ValueId} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : arithOk P b r a v op ty x y [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hstep : ∀ n m z, fr.env[x]? = some (some (.int n)) → fr.env[y]? = some (some (.int m)) →
      Fold.binaryP P ty op (.int n) (.int m) = some z →
      StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v z).succ :: rest⟩ s w)
    (hrel : StRel G s w hs) (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨z, zt, bop, ox, oy, bits, sg, hi, hty, hb, hop, hx, hy, hvx, hvy, hv, hz, hvz, rfl⟩ := arithOk_cases hok
  simp only [List.cons.injEq, and_true] at hi
  subst hi
  obtain ⟨vx, hfx, hrx⟩ := hinv.vals _ _ hx
  obtain ⟨vy, hfy, hry⟩ := hinv.vals _ _ hy
  rw [hvx, Option.bind_some] at hrx
  rw [hvy, Option.bind_some] at hry
  obtain ⟨n, m, p, q, zv, rfl, rfl, hex, hey, hbin, hzr⟩ := arith_rel hty hb hop hrx hry
  have hstepInst : stepInst S.ctx I env hs (.base (.bin bop ox oy)) =
      .ok [.int bits (if binSwapped op then bop.eval bits q p else bop.eval bits p q)] hs := by
    by_cases hsw : binSwapped op = true <;> simp only [hsw, ite_true, ite_false, Bool.false_eq_true] at hex hey ⊢
    · exact stepInst_bin (binIs_generic hop) hey hex
    · exact stepInst_bin (binIs_generic hop) hex hey
  exact inst1_sim hinv (.single (hstep n m zv hfx hfy hbin)) hstepInst
    (fun _ h => by cases h) (fun _ h => by cases h) hzr hv hz hvz hrel hrun

/-! ## C10: casts carried by one instruction -/

/-- U's `zext`, `sext` or `trunc` of an integer: the integer of the target width if that is a value type, else no
    run. -/
theorem stepInst_cast {ctx : Fe.Sonatina.H.Ctx} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {cop : Fe.Sonatina.CastOp} {ou : Fe.Sonatina.Operand} {bits p bits' : Nat} {sg : Bool}
    (hc : castIs cop sg bits bits' = true) (hx : evalOp env ou = some (.int bits p)) :
    stepInst ctx I env st (.base (.cast cop ou (.int bits'))) =
      if Fe.Sonatina.H.Ty.value (.int bits') = true then .ok [.int bits' (cop.eval bits p bits')] st
      else .stuck "ill-typed operands" := by
  cases cop <;> simp only [castIs, Bool.false_eq_true] at hc <;>
    by_cases hv : Fe.Sonatina.H.Ty.value (.int bits') = true <;>
    simp [stepInst, hx, hv, Fe.Sonatina.H.castVal, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
      Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, Fe.Sonatina.Ty.bits]

/-- C10 carried by one instruction: `Sim` of the cast's run against the spec's cast of `u`'s value (`hstep`, the
    statement's: `scalarCast` or the `bitcast` intrinsic). -/
theorem cast1_sim {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {v u : ValueId}
    {src dst : TypeId} {i : HStmt} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : castOk P b r a v u src dst [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hstep : ∀ x y, fr.env[u]? = some (some x) → (∀ ref, x ≠ .ref ref) → Fold.castP P src dst x = some y →
      StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v y).succ :: rest⟩ s w)
    (hrel : StRel G s w hs) (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨z, zt, cop, ou, bits, sg, bits', sg', rfl, ht, hu, hv, hci, hvu, hz, hvz, rfl⟩ := castOk_one hok
  obtain ⟨x, hx, hr⟩ := hinv.vals _ _ hu
  rw [hvu, Option.bind_some] at hr
  obtain ⟨p, y, hev, hy, hry⟩ := cast_rel ht hci hr
  have hxr : ∀ ref, x ≠ .ref ref := by
    rcases valRel_word_cases hr with ⟨n, rfl, -⟩ | ⟨c, rfl, -⟩ <;> intro ref h <;> cases h
  have hi := stepInst_cast (ctx := S.ctx) (I := I) (st := hs) hci hev
  by_cases hval : Fe.Sonatina.H.Ty.value (.int bits') = true
  · simp only [hval] at hi
    exact inst1_sim hinv (.single (hstep x y hx hxr hy)) hi (fun _ h => by cases h) (fun _ h => by cases h) hry hv hz
      hvz hrel hrun
  · simp only [hval] at hi
    cases hrun with
    | step hi' => rw [hi] at hi'; cases hi'
    | exit hi' => rw [hi] at hi'; cases hi'
    | ub hi' => rw [hi] at hi'; cases hi'
    | alloca hi' => simp at hi'
    | objAlloc hi' => simp at hi'
    | malloc hi' => simp at hi'
    | exhausted hi' => simp at hi'

/-- Unary operations: `define v = unary op u` for `not` (`bool`, carried by `is_zero`), `bitNot` (integer of >1 bit,
    carried by `not`), and wrapping `neg` (integer of >1 bit, carried by `neg` or `sub 0`). -/
def unOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (op : UnOp) (u : ValueId) :
    List HStmt → Option Abs
  | [⟨[(z, .int 1)], .base (.isZero ou)⟩] =>
    match op, b.values[u]?, a.cls u with
    | .not, some _, some (.word 1 _) =>
      if valIs r u (some ou) = true ∧ v < b.values.size ∧ valClass P b v = some (.word 1 false) ∧
          z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
        some { a with dN := (v, .word 1 false) :: a.dN, dU := z :: a.dU }
      else none
    | _, _, _ => none
  | [⟨[(z, _)], .base (.not ou)⟩] =>
    match op, (b.values[u]?).bind (fun info => intTy? P info.ty) with
    | .bitNot, some ⟨bits, sg⟩ =>
      if 1 < bits ∧ a.cls u = some (.word bits sg) ∧ valIs r u (some ou) = true ∧ v < b.values.size ∧
          valClass P b v = some (.word bits sg) ∧ z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
        some { a with dN := (v, .word bits sg) :: a.dN, dU := z :: a.dU }
      else none
    | _, _ => none
  | [⟨[(z, _)], .base (.neg ou)⟩] =>
    match op, (b.values[u]?).bind (fun info => intTy? P info.ty) with
    | .neg .wrapping, some ⟨bits, sg⟩ =>
      if 1 < bits ∧ a.cls u = some (.word bits sg) ∧ valIs r u (some ou) = true ∧ v < b.values.size ∧
          valClass P b v = some (.word bits sg) ∧ z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
        some { a with dN := (v, .word bits sg) :: a.dN, dU := z :: a.dU }
      else none
    | _, _ => none
  | [⟨[(z, _)], .base (.bin .sub (.imm bits' 0) ou)⟩] =>
    match op, (b.values[u]?).bind (fun info => intTy? P info.ty) with
    | .neg .wrapping, some ⟨bits, sg⟩ =>
      if bits' = bits ∧ 1 < bits ∧ a.cls u = some (.word bits sg) ∧ valIs r u (some ou) = true ∧
          v < b.values.size ∧ valClass P b v = some (.word bits sg) ∧ z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
        some { a with dN := (v, .word bits sg) :: a.dN, dU := z :: a.dU }
      else none
    | _, _ => none
  | _ => none

theorem unOk_nil {P : Program} {b : Body} {r : FnRec} {a : Abs} {v : ValueId} {op : UnOp} {u : ValueId} :
    unOk P b r a v op u [] = none := rfl

theorem un_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {op : UnOp} {u : Operand} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : unOk P b r a v op u.value [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.unary op u)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  unfold unOk at hok
  split at hok
  · next z ou heq =>
    simp only [List.cons.injEq, and_true] at heq
    subst heq
    split at hok
    · next info sg hi hu hcl =>
      split at hok
      · next hc =>
        obtain ⟨hvu, hv, -, hz, hvz⟩ := hc
        cases hok
        obtain ⟨x, hx, hrx⟩ := hinv.vals _ _ hcl
        rw [valIs_eq hvu, Option.bind_some] at hrx
        rcases valRel_word_cases hrx with ⟨_, _, _, h1, -⟩ | ⟨c, rfl, hev, -⟩
        · simp at h1
        · have hstep : stepInst S.ctx I env hs (.base (.isZero ou)) = .ok [.int 1 (if !c then 1 else 0)] hs := by
            cases c <;> simp [stepInst, hev, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
              Fe.Sonatina.H.Val.word]
          have hexpr : Fold.exprP P b (Fold.valP fr) (.unary .not u) = some (.bool !c) := by
            simp [Fold.exprP, hu, Fold.valP, hx, Fold.unaryP]
          exact inst1_sim hinv (.single (Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) hexpr
            (hinv.envSize ▸ hv))) hstep (fun _ h => by cases h) (fun _ h => by cases h)
            ⟨rfl, rfl, rfl⟩ hv hz (valIs_eq hvz) hrel hrun
      · cases hok
    · cases hok
  · next z zt ou heq =>
    simp only [List.cons.injEq, and_true] at heq
    subst heq
    split at hok
    · next bits sg hty =>
      simp only [Option.bind_eq_some_iff] at hty
      obtain ⟨info, hi, hty⟩ := hty
      split at hok
      · next hc =>
        obtain ⟨hb, hcl, hvu, hv, -, hz, hvz⟩ := hc
        cases hok
        obtain ⟨x, hx, hrx⟩ := hinv.vals _ _ hcl
        rw [valIs_eq hvu, Option.bind_some] at hrx
        rcases valRel_word_cases hrx with ⟨n, rfl, hev, -, hfn⟩ | ⟨_, _, _, h1⟩
        swap; exact absurd h1 (by omega)
        · have hlt := Sem.IntTy.pattern_lt ⟨bits, sg⟩ n
          have hp := pattern_cast ⟨bits, sg⟩ n
          have h2p1 : 1 ≤ 2 ^ bits := Nat.one_le_two_pow
          have hsub_lt : 2 ^ bits - 1 - (Sem.IntTy.mk bits sg).pattern n < 2 ^ bits := by omega
          have hstep : stepInst S.ctx I env hs (.base (.not ou)) =
              .ok [.int bits (2 ^ bits - 1 - (Sem.IntTy.mk bits sg).pattern n)] hs := by
            simp [stepInst, hev, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
              Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
          have hpat : 2 ^ bits - 1 - (Sem.IntTy.mk bits sg).pattern n =
              (Sem.IntTy.mk bits sg).pattern ((Sem.IntTy.mk bits sg).bitNot n) := by
            dsimp [Sem.IntTy.bitNot]
            rw [pattern_wrap]
            have hpow : ((2 ^ bits : Nat) : Int) = (2 : Int) ^ bits := by push_cast; rfl
            have hmod : (((2 ^ bits - 1 - (Sem.IntTy.mk bits sg).pattern n : Nat) : Int)) % ((2 : Int) ^ bits) =
                (-n - 1) % ((2 : Int) ^ bits) := by
              have hm := Int.mul_ediv_add_emod n ((2 : Int) ^ bits)
              have hc1 : (((2 ^ bits - 1 - (Sem.IntTy.mk bits sg).pattern n : Nat) : Int)) =
                  ((2 : Int) ^ bits) * (1 + n / ((2 : Int) ^ bits)) + (-n - 1) := by
                have hpn : ((Sem.IntTy.mk bits sg).pattern n : Int) = n % ((2 : Int) ^ bits) := hp
                have hcast : (((2 ^ bits - 1 - (Sem.IntTy.mk bits sg).pattern n : Nat) : Int)) =
                    ((2 ^ bits : Nat) : Int) - 1 - ((Sem.IntTy.mk bits sg).pattern n : Int) := by omega
                rw [hpow] at hcast
                rw [Int.mul_add, Int.mul_one]
                linarith
              rw [hc1, Int.mul_add_emod_self_left]
            have hsub_lt_i : (((2 ^ bits - 1 - (Sem.IntTy.mk bits sg).pattern n : Nat) : Int)) < (2 : Int) ^ bits := by
              rw [← hpow]; exact_mod_cast hsub_lt
            dsimp [Sem.IntTy.pattern]
            rw [← hmod, Int.emod_eq_of_lt (Int.natCast_nonneg _) hsub_lt_i, Int.toNat_natCast]
            rfl
          have hexpr : Fold.exprP P b (Fold.valP fr) (.unary .bitNot u) =
              some (.int ((Sem.IntTy.mk bits sg).bitNot n)) := by
            simp [Fold.exprP, hi, Fold.valP, hx, Fold.unaryP, hty]
          refine inst1_sim hinv (.single (Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) hexpr
            (hinv.envSize ▸ hv))) hstep (fun _ h => by cases h) (fun _ h => by cases h)
            ?_ hv hz (valIs_eq hvz) hrel hrun
          rw [hpat]
          exact ⟨rfl, rfl, by omega, fits_wrap ⟨bits, sg⟩ (by dsimp; omega) _⟩
      · cases hok
    · cases hok
  · next z zt ou heq =>
    simp only [List.cons.injEq, and_true] at heq
    subst heq
    split at hok
    · next bits sg hty =>
      simp only [Option.bind_eq_some_iff] at hty
      obtain ⟨info, hi, hty⟩ := hty
      split at hok
      · next hc =>
        obtain ⟨hb, hcl, hvu, hv, -, hz, hvz⟩ := hc
        cases hok
        obtain ⟨x, hx, hrx⟩ := hinv.vals _ _ hcl
        rw [valIs_eq hvu, Option.bind_some] at hrx
        rcases valRel_word_cases hrx with ⟨n, rfl, hev, -, hfn⟩ | ⟨_, _, _, h1⟩
        swap; exact absurd h1 (by omega)
        · have hlt := Sem.IntTy.pattern_lt ⟨bits, sg⟩ n
          have hp := pattern_cast ⟨bits, sg⟩ n
          have hstep : stepInst S.ctx I env hs (.base (.neg ou)) =
              .ok [.int bits (Fe.Sonatina.wrap bits (-((Sem.IntTy.mk bits sg).pattern n : Int)))] hs := by
            simp [stepInst, hev, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits,
              Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word]
          have hpat : Fe.Sonatina.wrap bits (-((Sem.IntTy.mk bits sg).pattern n : Int)) =
              (Sem.IntTy.mk bits sg).pattern ((Sem.IntTy.mk bits sg).wrap (-n)) := by
            rw [pattern_wrap, ← wrap_pattern bits sg (-n)]
            apply wrap_congr
            have hm := Int.mul_ediv_add_emod n ((2 : Int) ^ bits)
            have hneg : -((Sem.IntTy.mk bits sg).pattern n : Int) = ((2 : Int) ^ bits) * (n / ((2 : Int) ^ bits)) + (-n) := by
              have hpn : ((Sem.IntTy.mk bits sg).pattern n : Int) = n % ((2 : Int) ^ bits) := hp
              linarith
            rw [hneg, Int.mul_add_emod_self_left]
          have hexpr : Fold.exprP P b (Fold.valP fr) (.unary (.neg .wrapping) u) =
              some (.int ((Sem.IntTy.mk bits sg).wrap (-n))) := by
            simp [Fold.exprP, hi, Fold.valP, hx, Fold.unaryP, hty, Sem.IntTy.neg, Fold.opP]
          refine inst1_sim hinv (.single (Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) hexpr
            (hinv.envSize ▸ hv))) hstep (fun _ h => by cases h) (fun _ h => by cases h)
            ?_ hv hz (valIs_eq hvz) hrel hrun
          rw [hpat]
          exact ⟨rfl, rfl, by omega, fits_wrap ⟨bits, sg⟩ (by dsimp; omega) _⟩
      · cases hok
    · cases hok
  · next z zt bits' ou heq =>
    simp only [List.cons.injEq, and_true] at heq
    subst heq
    split at hok
    · next bits sg hty =>
      simp only [Option.bind_eq_some_iff] at hty
      obtain ⟨info, hi, hty⟩ := hty
      split at hok
      · next hc =>
        obtain ⟨hbb, hb, hcl, hvu, hv, -, hz, hvz⟩ := hc
        subst hbb
        cases hok
        obtain ⟨x, hx, hrx⟩ := hinv.vals _ _ hcl
        rw [valIs_eq hvu, Option.bind_some] at hrx
        rcases valRel_word_cases hrx with ⟨n, rfl, hev, -, hfn⟩ | ⟨_, _, _, h1⟩
        swap; exact absurd h1 (by omega)
        · have hp := pattern_cast ⟨bits', sg⟩ n
          have hstep : stepInst S.ctx I env hs (.base (.bin .sub (.imm bits' 0) ou)) =
              .ok [.int bits' (Fe.Sonatina.wrap bits' ((0 : Nat) - ((Sem.IntTy.mk bits' sg).pattern n : Int)))] hs :=
            stepInst_bin (bop := .sub) rfl (rfl : evalOp env (.imm bits' 0) = some (.int bits' 0)) hev
          have hpat : Fe.Sonatina.wrap bits' ((0 : Nat) - ((Sem.IntTy.mk bits' sg).pattern n : Int)) =
              (Sem.IntTy.mk bits' sg).pattern ((Sem.IntTy.mk bits' sg).wrap (-n)) := by
            rw [pattern_wrap, ← wrap_pattern bits' sg (-n)]
            apply wrap_congr
            simp only [Nat.cast_zero, zero_sub]
            have hm := Int.mul_ediv_add_emod n ((2 : Int) ^ bits')
            have hneg : -((Sem.IntTy.mk bits' sg).pattern n : Int) = ((2 : Int) ^ bits') * (n / ((2 : Int) ^ bits')) + (-n) := by
              have hpn : ((Sem.IntTy.mk bits' sg).pattern n : Int) = n % ((2 : Int) ^ bits') := hp
              linarith
            rw [hneg, Int.mul_add_emod_self_left]
          have hexpr : Fold.exprP P b (Fold.valP fr) (.unary (.neg .wrapping) u) =
              some (.int ((Sem.IntTy.mk bits' sg).wrap (-n))) := by
            simp [Fold.exprP, hi, Fold.valP, hx, Fold.unaryP, hty, Sem.IntTy.neg, Fold.opP]
          refine inst1_sim hinv (.single (Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h) hexpr
            (hinv.envSize ▸ hv))) hstep (fun _ h => by cases h) (fun _ h => by cases h)
            ?_ hv hz (valIs_eq hvz) hrel hrun
          rw [hpat]
          exact ⟨rfl, rfl, by omega, fits_wrap ⟨bits', sg⟩ (by dsimp; omega) _⟩
      · cases hok
    · cases hok
  · cases hok

theorem un_noCall {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {op : UnOp} {u : ValueId}
    {i : HStmt} (hok : unOk P b r a v op u [i] = some a') (g : String) (ops : List Fe.Sonatina.Operand) :
    i.inst ≠ .base (.call g ops) := by
  intro h
  rcases i with ⟨dsts, inst⟩
  dsimp at h; subst h
  rcases dsts with _ | ⟨⟨z, zt⟩, _ | _⟩
  · simp [unOk] at hok
  · cases zt <;> simp [unOk] at hok
  · simp [unOk] at hok

/-- C3/C4 on a numeric intrinsic: `define v = call g(x, y)`, no effect argument, `g` the intrinsic of the binary
    operator `op` of two parameters, each of a word type (`wordTy?`): `cmpOk` for comparisons, `arithOk` at the word
    of the first otherwise.  C10 on the `bitcast` intrinsic carried by one instruction: `bitcastOk`. -/
def intrOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (g : FuncId) (args : Array Operand)
    (effs : Array EffectArg) (seg : List HStmt) : Option Abs :=
  if effs.isEmpty then
    match P.funcs[g]? with
    | some f =>
      match f.kind, args.toList with
      | .intrinsic (.numeric (.binary (.comp c))) ps _ _, [x, y] =>
        match ps.toList with
        | [p, q] =>
          match wordTy? P p, wordTy? P q with
          | some _, some _ =>
            match cmpOk P b r a v c x y seg with
            | some a' => some a'
            | none => cmp2Ok P b r a v c x y seg
          | _, _ => none
        | _ => none
      | .intrinsic (.numeric (.binary op)) ps _ _, [x, y] =>
        match ps.toList with
        | [p, q] =>
          match wordTy? P p, wordTy? P q with
          | some t, some _ => arithOk P b r a v op t x.value y.value seg
          | _, _ => none
        | _ => none
      | .intrinsic .bitcast .., _ => if seg.isEmpty then none else bitcastOk P b r a v g args effs seg
      | _, _ => none
    | none => none
  else none

/-- What `intrOk` accepts, as propositions. -/
theorem intrOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {g : FuncId}
    {args : Array Operand} {effs : Array EffectArg} {seg : List HStmt}
    (hok : intrOk P b r a v g args effs seg = some a') :
    (∃ f c p q res tyArgs t t' x y, P.funcs[g]? = some f ∧
      f.kind = .intrinsic (.numeric (.binary (.comp c))) #[p, q] res tyArgs ∧ args = #[x, y] ∧ effs = #[] ∧
      wordTy? P p = some t ∧ wordTy? P q = some t' ∧
      (cmpOk P b r a v c x y seg = some a' ∨ cmp2Ok P b r a v c x y seg = some a')) ∨
    (∃ f op p q res tyArgs t t' x y, P.funcs[g]? = some f ∧
      f.kind = .intrinsic (.numeric (.binary op)) #[p, q] res tyArgs ∧ args = #[x, y] ∧ effs = #[] ∧
      wordTy? P p = some t ∧ wordTy? P q = some t' ∧ arithOk P b r a v op t x.value y.value seg = some a') ∨
    (seg.isEmpty = false ∧ bitcastOk P b r a v g args effs seg = some a') := by
  unfold intrOk at hok
  by_cases he : effs.isEmpty = true
  · simp only [he, ite_true] at hok
    cases effs with | mk effl =>
    cases effl with
    | cons => simp at he
    | nil =>
      cases hf : P.funcs[g]? with
      | none => simp [hf] at hok
      | some f =>
        simp only [hf] at hok
        cases fk : f.kind with
        | intrinsic ik ps res tyArgs =>
          cases ik with
          | numeric nop =>
            cases nop with
            | binary op =>
              cases op with
              | comp c =>
                cases args with | mk argl =>
                rcases argl with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [fk] at hok <;> try cases hok
                cases ps with | mk psl =>
                rcases psl with _ | ⟨p, _ | ⟨q, _ | _⟩⟩ <;> try cases hok
                cases ht : wordTy? P p with
                | none => simp [ht] at hok
                | some t =>
                  cases ht' : wordTy? P q with
                  | none => simp [ht'] at hok
                  | some t' =>
                    simp only [ht, ht'] at hok
                    split at hok
                    · next a₁ hc => cases hok; exact .inl ⟨f, c, p, q, res, tyArgs, t, t', x, y, rfl, fk, rfl, rfl, ht, ht', .inl hc⟩
                    · exact .inl ⟨f, c, p, q, res, tyArgs, t, t', x, y, rfl, fk, rfl, rfl, ht, ht', .inr hok⟩
              | _ =>
                cases args with | mk argl =>
                rcases argl with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [fk] at hok <;> try cases hok
                cases ps with | mk psl =>
                rcases psl with _ | ⟨p, _ | ⟨q, _ | _⟩⟩ <;> try cases hok
                cases ht : wordTy? P p with
                | none => simp [ht] at hok
                | some t =>
                  cases ht' : wordTy? P q with
                  | none => simp [ht'] at hok
                  | some t' =>
                    simp only [ht, ht'] at hok
                    exact .inr (.inl ⟨f, _, p, q, res, tyArgs, t, t', x, y, rfl, fk, rfl, rfl, ht, ht', hok⟩)
            | _ => simp [fk] at hok
          | bitcast =>
            simp only [fk] at hok
            by_cases hseg : seg.isEmpty = true
            · simp [hseg] at hok
            · simp only [hseg, Bool.false_eq_true, ite_false] at hok
              exact .inr (.inr ⟨by simpa using hseg, hok⟩)
          | _ => simp [fk] at hok
        | _ => simp [fk] at hok
  · simp [he] at hok

theorem arithOk_nil {P : Program} {b : Body} {r : FnRec} {a : Abs} {v : ValueId} {op : BinOp} {ty : TypeId}
    {x y : ValueId} : arithOk P b r a v op ty x y [] = none := rfl

theorem cmpOk_nil {P : Program} {b : Body} {r : FnRec} {a : Abs} {v : ValueId} {c : CompOp} {x y : Operand} :
    cmpOk P b r a v c x y [] = none := rfl

theorem intrOk_nil {P : Program} {b : Body} {r : FnRec} {a : Abs} {v : ValueId} {g : FuncId}
    {args : Array Operand} {effs : Array EffectArg} : intrOk P b r a v g args effs [] = none := by
  cases h : intrOk P b r a v g args effs [] with
  | none => rfl
  | some a' =>
    rcases intrOk_cases h with ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hok⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hok⟩ | ⟨hs, -⟩
    · rcases hok with hok | hok
      · rw [cmpOk_nil] at hok; cases hok
      · rw [cmp2Ok_nil] at hok; cases hok
    · rw [arithOk_nil] at hok; cases hok
    · cases hs

/-- C3/C4 on a numeric intrinsic, C10 on `bitcast`: `Sim` of the instruction's run. -/
theorem intr_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {sp : String} {g : FuncId} {args : Array Operand} {effs : Array EffectArg} {i : HStmt}
    {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : intrOk P b r a v g args effs [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.call sp g args effs)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  rcases intrOk_cases hok with ⟨f, c, p, q, res, tyArgs, t, t', x, y, hf, hk, rfl, rfl, ht, ht', hok⟩ |
      ⟨f, op, p, q, res, tyArgs, t, t', x, y, hf, hk, rfl, rfl, ht, ht', hok⟩ | ⟨-, hbc⟩
  · rcases hok with hok | hok
    swap; exact absurd hok (by rw [cmp2Ok_one]; simp)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hv, -⟩ := cmpOk_cases hok
    refine cmp_sim hok hinv (fun vx vy bval hfx hfy hxr hyr hbin => ?_) hrel hrun
    have ha : (#[x, y].mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[vx, vy] := by
      rw [Array.mapM_eq_mapM_toList]
      simp only [List.mapM_cons, List.mapM_nil, Frame.value, hfx, hfy, pure_bind]
      rfl
    have hx : Fold.intrinsicP P (.numeric (.binary (.comp c))) #[p, q] res #[vx, vy] = some (.bool bval) := by
      simp [Fold.intrinsicP, wordTy?_spec2_vals ht ht' hxr hyr, hbin]
    exact Fold.stepTo_intrinsicP hat hf hk ha hx (hinv.envSize ▸ hv)
  · obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hv, -⟩ := arithOk_cases hok
    refine arith_sim hok hinv (fun n m z hn hm hz => ?_) hrel hrun
    have ha : (#[x, y].mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[.int n, .int m] := by
      rw [Array.mapM_eq_mapM_toList]
      simp only [List.mapM_cons, List.mapM_nil, Frame.value, hn, hm, pure_bind]
      rfl
    have hx : Fold.intrinsicP P (.numeric (.binary op)) #[p, q] res #[.int n, .int m] = some z := by
      simp [Fold.intrinsicP, wordTy?_spec2 (n := n) (m := m) ht ht', hz]
    exact Fold.stepTo_intrinsicP hat hf hk ha hx (hinv.envSize ▸ hv)
  · obtain ⟨f, p, res, tyArgs, t, u, hf, hk, rfl, rfl, ht, hc⟩ := bitcastOk_cases hbc
    obtain ⟨_, _, _, _, _, _, _, _, -, -, -, hv, -⟩ := castOk_one hc
    exact cast1_sim hc hinv (fun x y hx hxr hy => Fold.stepTo_intrinsicP hat hf hk (mapM_value_one hx)
      (by simp [Fold.intrinsicP, wordTy?_arg ht hxr, hy]) (hinv.envSize ▸ hv)) hrel hrun

/-! ## Value projections (`projectValue` against `extract_value`) -/

/-- `define v = projectValue op #[.variantField k idx]` against `[enum.assert_variant u k, z = enum.extract u k idx]`
    when `(u, k) ∈ a.tags`. -/
def enumProjOk (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (op : Operand) (path : Path) :
    List HStmt → Option Abs
  | [⟨[], .enumAssertVariant (.var u1) k1⟩, ⟨[(z, _)], .enumExtract (.var u2) k2 idx'⟩] =>
    match path.toList, a.cls op.value, r.val op.value with
    | [.variantField k idx], some (.enum vs), some (.var u) =>
      if u1 == u && u2 == u && k1 == k && k2 == k && idx' == idx && a.tags.contains (u, k) then
        match vs.get? k with
        | some cs =>
          match aggField? cs idx with
          | some ck =>
            if v < b.values.size ∧ z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
              some { a with dN := (v, ck) :: a.dN, dU := z :: a.dU }
            else none
          | none => none
        | none => none
      else none
    | _, _, _ => none
  | _ => none

theorem enumProjOk_cases {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {op : Operand} {path : Path}
    {seg : List HStmt} (hok : enumProjOk b r a v op path seg = some a') :
    ∃ z zty u k idx vs cs ck,
      seg = [⟨[], .enumAssertVariant (.var u) k⟩, ⟨[(z, zty)], .enumExtract (.var u) k idx⟩] ∧
      path = #[.variantField k idx] ∧ a.cls op.value = some (.enum vs) ∧ r.val op.value = some (.var u) ∧
      (u, k) ∈ a.tags ∧ vs.get? k = some cs ∧ aggField? cs idx = some ck ∧
      v < b.values.size ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧
      a' = { a with dN := (v, ck) :: a.dN, dU := z :: a.dU } := by
  unfold enumProjOk at hok
  split at hok
  · next u1 k1 z zty u2 k2 idx' =>
    split at hok
    · next k idx vs u hp hcls hval =>
      cases path with | mk pl =>
      simp only at hp; subst hp
      split at hok
      · next hcond =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hcond
        obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, htag⟩ := hcond
        split at hok
        · next cs hget =>
          split at hok
          · next ck hck =>
            split at hok
            · next hc =>
              obtain ⟨hv, hz, hvz⟩ := hc
              cases hok
              exact ⟨z, zty, _, _, _, vs, cs, ck, rfl, rfl, hcls, hval, htag, hget, hck, hv, hz, valIs_eq hvz, rfl⟩
            · cases hok
          · cases hok
        · cases hok
      · cases hok
    · cases hok
  · cases hok

theorem enumProjOk_one {b : Body} {r : FnRec} {a : Abs} {v : ValueId} {op : Operand} {path : Path} {i : HStmt} :
    enumProjOk b r a v op path [i] = none := by simp [enumProjOk]

private theorem enum_inv {G : W} {s : InterpState} {vs : Variants} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s (.enum vs) x h) :
    ∃ tag xs tb hfs fs, x = .variant tag xs ∧ h = some (.agg [.int tb tag, .agg hfs]) ∧
      vs.get? tag = some fs ∧ FieldsRel G s fs xs.toList hfs := by
  cases h with
  | none => cases x with
    | ref r => cases r <;> exact False.elim hr
    | _ => exact False.elim hr
  | some v => cases x with
    | ref r => cases r <;> cases v <;> exact False.elim hr
    | variant tag xs => cases v with
      | agg hs =>
        obtain ⟨tb, hfs, rfl, hvr⟩ := hr
        obtain ⟨fs, hget, hfr⟩ := variantsRel_iff.mp hvr
        exact ⟨tag, xs, tb, hfs, fs, rfl, rfl, hget, hfr⟩
      | _ => exact False.elim hr
    | _ => cases v <;> exact False.elim hr

private theorem stepTo_projectVariant {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {fr : Frame}
    {blk : Block} {id v k idx : Nat} {op : Operand} {xs : Array Value} {xk : Value} {rest : List Frame}
    {s : InterpState} {w : World} (hat : AtStmt fr blk ⟨id, .define v (.projectValue op #[.variantField k idx])⟩)
    (hx : fr.env[op.value]? = some (some (.variant k xs))) (hxk : xs[idx]? = some xk) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v xk).succ :: rest⟩ s w := by
  unfold StepTo
  rw [step_atStmt P host hat]
  have hfold : ((#[Step.variantField k idx].foldlM (projectValue fr) (.variant k xs) : InterpM Env World Value)) = pure xk := by
    rw [← Array.foldlM_toList]
    simp only [List.foldlM_cons, List.foldlM_nil, projectValue, beq_self_eq_true, ↓reduceIte, hxk, expectSome_some, pure_bind]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hx, pure_bind, hfold, define_eq hv,
    next_eq (fr := fr.setVal v xk) hat.flags hat.block hat.stmt]
  rfl

/-- `define v = projectValue op #[.field k]` against U `u = extract_value o k`: `op` defined of an aggregate class
    `agg Cs`, held in `r` as `o`, `Cs[k]` some class `Ck`, `v` valid, `u` fresh where the plan holds `v`. -/
def projOk (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (op : Operand) (path : Path) :
    List HStmt → Option Abs
  | [⟨[(u, _)], .extractConst o' k'⟩] =>
    match path.toList, a.cls op.value, r.val op.value with
    | [.field k], some (.agg Cs), some o =>
      match aggField? Cs k with
      | some Ck =>
        if opEq o' o = true ∧ k' = k ∧ v < b.values.size ∧ u ∉ a.dU ∧ valIs r v (some (.var u)) = true then
          some { a with dN := (v, Ck) :: a.dN, dU := u :: a.dU }
        else none
      | none => none
    | _, _, _ => none
  | _ => none

/-- What `projOk` accepts, as propositions. -/
theorem projOk_cases {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {op : Operand} {path : Path}
    {seg : List HStmt} (hok : projOk b r a v op path seg = some a') :
    ∃ u uty o k Cs Ck, seg = [⟨[(u, uty)], .extractConst o k⟩] ∧ path = #[.field k] ∧
      a.cls op.value = some (.agg Cs) ∧ r.val op.value = some o ∧ aggField? Cs k = some Ck ∧
      v < b.values.size ∧ u ∉ a.dU ∧ r.val v = some (.var u) ∧
      a' = { a with dN := (v, Ck) :: a.dN, dU := u :: a.dU } := by
  unfold projOk at hok
  split at hok
  · next u uty o' k' =>
    split at hok
    · next k Cs o hp hcls hval =>
      cases path with | mk pl =>
      simp only at hp
      subst hp
      split at hok
      · next Ck hCk =>
        split at hok
        · next hc =>
          obtain ⟨ho, hk, hv, hu, hvu⟩ := hc
          cases hk
          cases hok
          exact ⟨u, uty, o, k', Cs, Ck, by rw [opEq_eq ho], rfl, hcls, hval, hCk, hv, hu, valIs_eq hvu, rfl⟩
        · cases hok
      · cases hok
    · cases hok
  · cases hok

private theorem agg_inv {G : W} {s : InterpState} {Cs : Fields} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s (.agg Cs) x h) :
    ∃ xs hs, x = .agg xs ∧ h = some (.agg hs) ∧ FieldsRel G s Cs xs.toList hs := by
  cases h with
  | none => cases x with
    | ref r => cases r <;> exact False.elim hr
    | _ => exact False.elim hr
  | some v => cases x with
    | ref r => cases r <;> cases v <;> exact False.elim hr
    | agg xs => cases v with
      | agg hs => exact ⟨xs, hs, rfl, rfl, hr⟩
      | _ => exact False.elim hr
    | _ => cases v <;> exact False.elim hr

private theorem fieldsRel_get {G : W} {s : InterpState} :
    ∀ {cs : Fields} {xs : List Value} {hs : List Fe.Sonatina.H.Val} {i : Nat} {c : Class},
      FieldsRel G s cs xs hs → aggField? cs i = some c →
      ∃ x h, xs[i]? = some x ∧ hs[i]? = some h ∧ ValRel G s c x (some h)
  | .nil, _, _, _, _, _, hc => by simp [aggField?] at hc
  | .cons _ _, [], _, _, _, hr, _ => False.elim hr
  | .cons _ _, _ :: _, [], _, _, hr, _ => False.elim hr
  | .cons c cs, x :: xs, h :: hs, 0, c', hr, hc => by
    simp only [aggField?, Option.some.injEq] at hc
    subst hc
    exact ⟨x, h, rfl, rfl, hr.1⟩
  | .cons _ cs, _ :: xs, _ :: hs, i + 1, c', hr, hc => by
    simp only [aggField?] at hc
    exact fieldsRel_get (cs := cs) (xs := xs) (hs := hs) (i := i) hr.2 hc

private theorem stepTo_projectValue {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {fr : Frame}
    {blk : Block} {id v : Nat} {op : Operand} {idx : Nat} {xs : Array Value} {x : Value} {rest : List Frame}
    {s : InterpState} {w : World} (h : AtStmt fr blk ⟨id, .define v (.projectValue op #[.field idx])⟩)
    (hx : fr.env[op.value]? = some (some (.agg xs))) (hf : xs[idx]? = some x) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v x).succ :: rest⟩ s w := by
  unfold StepTo
  rw [step_atStmt P host h]
  have hfold : ((#[Step.field idx].foldlM (projectValue fr) (.agg xs) : InterpM Env World Value)) = pure x := by
    rw [← Array.foldlM_toList]
    simp only [List.foldlM_cons, List.foldlM_nil, projectValue, hf, expectSome_some, pure_bind]
  simp only [execStatement, statementWork, evalExpr, Frame.value, hx, pure_bind, hfold, define_eq hv,
    next_eq (fr := fr.setVal v x) h.flags h.block h.stmt]
  rfl

/-- `define v = projectValue op #[.field k]` against `u = extract_value o k`: `Sim` of the instruction's run. -/
theorem proj_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {op : Operand} {path : Path} {i : HStmt} {rest : List Frame} {w : World}
    {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : projOk b r a v op path [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.projectValue op path)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨u, uty, oc, k, Cs, Ck, hi, rfl, hcls, hval, hCk, hv, hu, hvu, rfl⟩ := projOk_cases hok
  simp only [List.cons.injEq, and_true] at hi
  subst hi
  obtain ⟨x, hx, hrx⟩ := hinv.vals op.value (.agg Cs) hcls
  rw [hval, Option.bind_some] at hrx
  obtain ⟨xs, hs', rfl, heo, hfr⟩ := agg_inv hrx
  obtain ⟨xk, hvk, hxk, hhk, hrk⟩ := fieldsRel_get hfr hCk
  have hxk' : xs[k]? = some xk := by simpa using hxk
  have hstep : stepInst S.ctx I env hs (.extractConst oc k) = .ok [hvk] hs := by
    simp only [stepInst, heo, hhk]
  cases hrun with
  | step hi' hbv =>
    rw [hstep] at hi'
    simp only [IRes.ok.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    have henv := bindVals_one hbv
    subst henv
    refine ⟨G, s, w, (fr.setVal v xk).succ, W.le_refl G, CellsKeep.refl _ s G,
      .single (stepTo_projectValue hat hx hxk' (hinv.envSize ▸ hv)), rfl, rfl,
      Inv.setVal hinv (fun j hj => insert_ne (fun he => hu (he ▸ hj))) (fun _ h => List.mem_cons_of_mem _ h) hv ?_ ?_,
      hrel⟩
    · rw [hvu]
      simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
      exact hrk
    · intro j hj
      rw [hvu] at hj
      cases hj
      exact List.mem_cons_self
  | exit hi' => rw [hstep] at hi'; cases hi'
  | ub hi' => rw [hstep] at hi'; cases hi'
  | alloca hi' => simp at hi'
  | objAlloc hi' => simp at hi'
  | malloc hi' => simp at hi'
  | exhausted hi' => simp at hi'

/-! ## The dispatcher -/

/-- The templates of one pure U instruction (C3, C4, unary, C7, `projectValue`, C10, the aggregate fold): the
    statement `st` against the U instructions `seg` that carry it, from the checker's state `a`: the state after
    it. -/
def opOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (st : Statement) (seg : List HStmt) : Option Abs :=
  match st.kind with
  | .define v (.binary (.comp c) x y) =>
    match cmpOk P b r a v c x y seg with
    | some a' => some a'
    | none => cmp2Ok P b r a v c x y seg
  | .define v (.binary op x y) =>
    (b.values[x.value]?).bind fun info => arithOk P b r a v op info.ty x.value y.value seg
  | .define v (.unary op u) => unOk P b r a v op u.value seg
  | .define v (.aggregateMake _ fields) => aggOk P b r a v fields seg
  | .define v (.enumMake _ variant fields) => enumOk P b r a v variant fields seg
  | .define v (.projectValue op path) =>
    match projOk b r a v op path seg with
    | some a' => some a'
    | none => match enumProjOk b r a v op path seg with
      | some a' => some a'
      | none => aggFoldOk P b r a v (.projectValue op path) seg
  | .define v (.scalarCast u dst) =>
    if seg.isEmpty then none else (b.values[u.value]?).bind fun info => castOk P b r a v u.value info.ty dst seg
  | .define v (.call sp g args effs) =>
    match intrOk P b r a v g args effs seg with
    | some a' => some a'
    | none => aggFoldOk P b r a v (.call sp g args effs) seg
  | .define v (.forward src) =>
    match enumUnitFwdOk P b r a v src seg with
    | some a' => some a'
    | none => aggFoldOk P b r a v (.forward src) seg
  | .define v e => aggFoldOk P b r a v e seg
  | _ => none

/-- `opOk` takes no statement that no U instruction carries. -/
theorem opOk_nil {P : Program} {b : Body} {r : FnRec} {a : Abs} {st : Statement} : opOk P b r a st [] = none := by
  unfold opOk
  split
  all_goals first
    | rfl
    | (simp only [Option.bind_eq_none_iff, arithOk_nil, implies_true])
    | (rw [intrOk_nil]; rfl)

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
    split at hok
    · next a₁ hc => cases hok; exact cmp_sound hc hinv hat hrel hrun
    · rw [cmp2Ok_one] at hok; cases hok
  · next v op x y _ hk =>
    simp only at hk
    subst hk
    simp only [Option.bind_eq_some_iff] at hok
    obtain ⟨info, hinfo, hok⟩ := hok
    have hxlt : x.value < b.values.size := (Array.getElem?_eq_some_iff.mp hinfo).1
    obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hv, -⟩ := arithOk_cases hok
    refine arith_sim hok hinv (fun n m z hn hm hz => Fold.stepTo_exprP hat hinv.body
      (fun _ _ h => Fold.valP_some h) ?_ (hinv.envSize ▸ hv)) hrel hrun
    have hti : b.values[x.value] = info := (Array.getElem?_eq_some_iff.mp hinfo).2
    simp [Fold.exprP, Array.getElem?_eq_getElem hxlt, Fold.valP, hn, hm, hti, hz]
  · next v op u hk =>
    simp only at hk
    subst hk
    exact un_sound hok hinv hat hrel hrun
  · next v ty fields hk =>
    simp only at hk
    subst hk
    exact agg_sound hok hinv hat hrel hrun
  · next v ty variant fields hk =>
    simp only at hk
    subst hk
    exact enum_sound hok hinv hat hrel hrun
  · next v op path hk =>
    simp only at hk
    subst hk
    split at hok
    · next a₁ hp => cases hok; exact proj_sound hp hinv hat hrel hrun
    · rw [enumProjOk_one] at hok; exact aggFold_sound hok hinv hat hrel hrun
  · next v u dst hk =>
    simp only at hk
    subst hk
    split at hok
    · cases hok
    · simp only [Option.bind_eq_some_iff] at hok
      obtain ⟨info, hinfo, hok⟩ := hok
      obtain ⟨_, _, _, _, _, _, _, _, -, -, -, hv, -⟩ := castOk_one hok
      exact cast1_sim hok hinv (fun x y hx _ hy => Fold.stepTo_exprP hat hinv.body (fun _ _ h => Fold.valP_some h)
        (by simp [Fold.exprP, Fold.valP, hinfo, hx, hy]) (hinv.envSize ▸ hv)) hrel hrun
  · next v sp g args effs hk =>
    simp only at hk
    subst hk
    split at hok
    · next a₁ hi =>
      cases hok
      exact intr_sound hi hinv hat hrel hrun
    · exact aggFold_sound hok hinv hat hrel hrun
  · next v src hk =>
    simp only at hk
    subst hk
    split at hok
    · next a₁ hf => cases hok; exact enumUnitFwd_sound hf hinv hat hrel hrun
    · exact aggFold_sound hok hinv hat hrel hrun
  · rename_i hk
    simp only at hk
    subst hk
    exact aggFold_sound hok hinv hat hrel hrun
  · cases hok

/-- A statement `opOk` accepts is carried by no call. -/
theorem op1_noCall {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement} {i : HStmt}
    (hok : opOk P b r a st [i] = some a') (g : String) (ops : List Fe.Sonatina.Operand) :
    i.inst ≠ .base (.call g ops) := by
  unfold opOk at hok
  split at hok
  · split at hok
    · next a₁ hc =>
      obtain ⟨z, cop, ox, oy, -, -, hi, -⟩ := cmpOk_cases hc
      simp only [List.cons.injEq, and_true] at hi
      subst hi
      simp
    · rw [cmp2Ok_one] at hok; cases hok
  · simp only [Option.bind_eq_some_iff] at hok
    obtain ⟨_, _, hok⟩ := hok
    obtain ⟨z, zt, bop, ox, oy, _, _, hi, -⟩ := arithOk_cases hok
    simp only [List.cons.injEq, and_true] at hi
    subst hi
    simp
  · exact un_noCall hok g ops
  · obtain ⟨z, ty, T, args, -, hi, -⟩ := aggOk_cases hok
    simp only [List.cons.injEq, and_true] at hi
    subst hi
    simp
  · obtain ⟨z, ty, name, args, -, -, hi, -⟩ := enumOk_cases hok
    simp only [List.cons.injEq, and_true] at hi
    subst hi
    simp
  · split at hok
    · next a₁ hp =>
      obtain ⟨u, uty, o, k, Cs, Ck, hi, -⟩ := projOk_cases hp
      simp only [List.cons.injEq, and_true] at hi
      subst hi
      simp
    · rw [enumProjOk_one] at hok
      rcases aggFoldOk_cases hok with ⟨z, ty, T, args, -, -, hi, -⟩ | ⟨z, ty, name, variant, args, -, -, -, hi, -⟩ <;>
        (simp only [List.cons.injEq, and_true] at hi; subst hi; simp)
  · split at hok
    · cases hok
    · simp only [Option.bind_eq_some_iff] at hok
      obtain ⟨_, _, hok⟩ := hok
      obtain ⟨z, zt, cop, ou, _, _, _, _, hi, -⟩ := castOk_one hok
      subst hi
      simp
  · split at hok
    · next a₁ hi =>
      rcases intrOk_cases hi with ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hok'⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hok'⟩ | ⟨-, hbc⟩
      · rcases hok' with hok' | hok'
        · obtain ⟨z, cop, ox, oy, -, -, hi, -⟩ := cmpOk_cases hok'
          simp only [List.cons.injEq, and_true] at hi
          subst hi
          simp
        · rw [cmp2Ok_one] at hok'; cases hok'
      · obtain ⟨z, zt, bop, ox, oy, _, _, hi, -⟩ := arithOk_cases hok'
        simp only [List.cons.injEq, and_true] at hi
        subst hi
        simp
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc⟩ := bitcastOk_cases hbc
        obtain ⟨z, zt, cop, ou, _, _, _, _, hi, -⟩ := castOk_one hc
        subst hi
        simp
    · rcases aggFoldOk_cases hok with ⟨z, ty, T, args, -, -, hi, -⟩ | ⟨z, ty, name, variant, args, -, -, -, hi, -⟩ <;>
        (simp only [List.cons.injEq, and_true] at hi; subst hi; simp)
  · split at hok
    · next a₁ hf =>
      unfold enumUnitFwdOk at hf
      split at hf
      · next _ _ _ _ heq => simp only [List.cons.injEq, and_true] at heq; subst heq; simp
      · cases hf
    · rcases aggFoldOk_cases hok with ⟨z, ty, T, args, -, -, hi, -⟩ | ⟨z, ty, name, variant, args, -, -, -, hi, -⟩ <;>
        (simp only [List.cons.injEq, and_true] at hi; subst hi; simp)
  · rcases aggFoldOk_cases hok with ⟨z, ty, T, args, -, -, hi, -⟩ | ⟨z, ty, name, variant, args, -, -, -, hi, -⟩ <;>
      (simp only [List.cons.injEq, and_true] at hi; subst hi; simp)
  · cases hok


theorem HeadOp2.step {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {blk : Block}
    {h2 : HeadOp2} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hinv : Inv G s base P b r fr env h2.midAbs) (hv : h2.Valid P b r fr env)
    (hat : AtStmt fr blk h2.st) (hrel : StRel G s w hs) (hrun : InstRun S I env hs h2.inst o) :
    Sim P host I base b r rest G s w fr h2.postExit 1 o := by
  cases h2 with
  | cmpNeg st v z1 z2 bVal preExit postExit =>
    obtain ⟨hvlt, -, hz2, hvz, hpost, hev, heval⟩ := hv
    have hstep : stepInst S.ctx I env hs (.base (.isZero (.var z1))) =
        .ok [.int 1 (if !bVal then 1 else 0)] hs := by
      cases hb : bVal <;> simp [stepInst, hev, hb, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word]
    dsimp only [HeadOp2.postExit, HeadOp2.inst, HeadOp2.midAbs, HeadOp2.st] at hinv hat hrun ⊢
    rw [hpost]
    exact inst1_sim hinv (.single (heval.stepTo hat hinv.body (hinv.envSize ▸ hvlt))) hstep
      (fun _ h => by cases h) (fun _ h => by cases h) ⟨rfl, rfl, rfl⟩ hvlt hz2 hvz hrel hrun
  | enumExt st v op u z zty k idx vs ck preExit postExit =>
    dsimp only [HeadOp2.postExit, HeadOp2.inst, HeadOp2.midAbs, HeadOp2.st, HeadOp2.Valid] at hinv hv hat hrun ⊢
    obtain ⟨id, cs, rfl, hcls, hval, htag, hget, hck, hvlt, hz, hvz, rfl⟩ := hv
    obtain ⟨x, hx, hrx⟩ := hinv.vals op.value (.enum vs) hcls
    rw [hval, Option.bind_some] at hrx
    obtain ⟨tag, xs, tb, hfs, fs, rfl, heo, hget', hfr⟩ := enum_inv hrx
    obtain ⟨_, tb', hfs', htagEv⟩ := hinv.tags u k htag
    simp only [evalOp] at heo
    rw [htagEv] at heo
    simp only [Option.some.injEq, Fe.Sonatina.H.Val.agg.injEq, List.cons.injEq, Fe.Sonatina.H.Val.int.injEq,
      and_true] at heo
    obtain ⟨⟨rfl, hkt⟩, rfl⟩ := heo
    subst hkt
    rw [hget] at hget'; cases hget'
    obtain ⟨xk, hvk, hxk, hhk, hrk⟩ := fieldsRel_get hfr hck
    have hxk' : xs[idx]? = some xk := by simpa using hxk
    have hstep : stepInst S.ctx I env hs (.enumExtract (.var u) k idx) = .ok [hvk] hs := by
      simp [stepInst, evalOp, htagEv, Fe.Sonatina.H.Val.enumParts, hhk]
    cases hrun with
    | step hi' hbv =>
      rw [hstep] at hi'
      simp only [IRes.ok.injEq] at hi'
      obtain ⟨rfl, rfl⟩ := hi'
      have henv := bindVals_one hbv
      subst henv
      refine ⟨G, s, w, (fr.setVal v xk).succ, W.le_refl G, CellsKeep.refl _ s G,
        .single (stepTo_projectVariant hat hx hxk' (hinv.envSize ▸ hvlt)), rfl, rfl,
        Inv.setVal hinv (fun j hj => insert_ne (fun he => hz (he ▸ hj))) (fun _ h => List.mem_cons_of_mem _ h) hvlt ?_ ?_,
        hrel⟩
      · rw [hvz]; simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]; exact hrk
      · intro j hj; rw [hvz] at hj; cases hj; exact List.mem_cons_self
    | exit hi' => rw [hstep] at hi'; cases hi'
    | ub hi' => rw [hstep] at hi'; cases hi'
    | alloca hi' => simp at hi'
    | objAlloc hi' => simp at hi'
    | malloc hi' => simp at hi'
    | exhausted hi' => simp at hi'

theorem cmp2_step1 {P : Program} {I : ExecutionEnv} {S : HSection} {G : W} {s : InterpState} {base : Nat}
    {b : Body} {r : FnRec} {fr : Frame} {env env' : HEnv} {a a' : Abs} {st : Statement} {v : ValueId}
    {c : CompOp} {x y : Operand} {i1 i2 : HStmt} {hs hs' : Fe.Sonatina.H.State}
    {vals : List Fe.Sonatina.H.Val}
    (hok : cmp2Ok P b r a v c x y [i1, i2] = some a') (hinv : Inv G s base P b r fr env a)
    (heval : ∀ vx vy bval, fr.env[x.value]? = some (some vx) → fr.env[y.value]? = some (some vy) →
      (∀ ref, vx ≠ .ref ref) → (∀ ref, vy ≠ .ref ref) →
      (∀ ty, Fold.binaryP P ty (.comp c) vx vy = some (.bool bval)) → PureBoolEval P b fr st v bval)
    (hstep : stepInst S.ctx I env hs i1.inst = .ok vals hs')
    (hbv : bindVals S.module.structs env i1.dsts vals = some env') :
    hs' = hs ∧ ∃ h2 : HeadOp2, h2.inst = i2 ∧ h2.st = st ∧ h2.preExit = a ∧ h2.postExit = a' ∧
      h2.Valid P b r fr env' ∧ Inv G s base P b r fr env' h2.midAbs := by
  obtain ⟨z1, z2, cop, ox, oy, bits, sg, hi, hx, hy, hb, hbool, hcop, hvx, hvy, hv, hz1, hz2, hvz, rfl⟩ :=
    cmp2Ok_cases hok
  simp only [List.cons.injEq, and_true] at hi
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨vx, hfx, hrx⟩ := hinv.vals _ _ hx
  obtain ⟨vy, hfy, hry⟩ := hinv.vals _ _ hy
  rw [hvx, Option.bind_some] at hrx
  rw [hvy, Option.bind_some] at hry
  have hbool' : bits = 1 → negCmp c = .eq ∨ negCmp c = .notEq := fun h1 => by
    rcases hbool h1 with rfl | rfl <;> simp [negCmp]
  obtain ⟨p, q, t, hex, hey, hbin, hev⟩ := cmp_rel (P := P) hrx hry hb hbool' hcop
  have hxr : ∀ ref, vx ≠ .ref ref := by
    rcases valRel_word_cases hrx with ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ <;> intro ref h <;> cases h
  have hyr : ∀ ref, vy ≠ .ref ref := by
    rcases valRel_word_cases hry with ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩ <;> intro ref h <;> cases h
  have hsc : stepInst S.ctx I env hs (.base (.cmp cop ox oy)) = .ok [.int 1 (if t then 1 else 0)] hs := by
    rw [stepInst_cmp hex hey, hev]
  rw [hsc] at hstep
  simp only [IRes.ok.injEq] at hstep
  obtain ⟨rfl, rfl⟩ := hstep
  have henv := bindVals_one hbv
  subst henv
  have hag : ∀ k ∈ a.dU, (env.insert z1 (Sonatina.H.Val.int 1 (if t = true then 1 else 0)))[k]? = env[k]? :=
    fun k hk => insert_ne (fun he => hz1 (he ▸ hk))
  refine ⟨rfl, .cmpNeg st v z1 z2 t a _, rfl, rfl, rfl, rfl,
    ⟨hv, hz1, hz2, hvz, rfl, by simp [evalOp],
      heval vx vy (!t) hfx hfy hxr hyr (binaryP_negCmp hbin)⟩,
    ⟨hinv.work, hinv.pending, hinv.borrows, hinv.sessions,
      fun u cu hu => (hinv.vals u cu hu).imp fun _ hx =>
        ⟨hx.1, by rw [bind_evalOp_agree (hinv.rho u cu hu) hag]; exact hx.2⟩,
      fun u cu hu k hk => List.mem_cons_of_mem _ (hinv.rho u cu hu k hk),
      hinv.roots.agree fun j hj => hag j (hinv.varsIn j hj),
      fun j hj => List.mem_cons_of_mem _ (hinv.varsIn j hj),
      hinv.body, hinv.flags, hinv.envSize, hinv.baseLe,
      fun k off len hw => let ⟨hk', hwr⟩ := hinv.written k off len hw; ⟨List.mem_cons_of_mem _ hk', fun blk o he => hwr blk o (by rwa [← hag k hk'])⟩,
      hinv.spent, hinv.extIn, hinv.extSnaps,
      fun u k ht => let ⟨hu, tb, hs', he⟩ := hinv.tags u k ht; ⟨List.mem_cons_of_mem _ hu, tb, hs', by rwa [hag u hu]⟩⟩⟩

theorem cmp2_noHalt {P : Program} {I : ExecutionEnv} {S : HSection} {G : W} {s : InterpState} {base : Nat}
    {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {v : ValueId} {c : CompOp} {x y : Operand}
    {i1 i2 : HStmt} {hs : Fe.Sonatina.H.State} {out : Fe.Sonatina.H.Outcome}
    (hok : cmp2Ok P b r a v c x y [i1, i2] = some a') (hinv : Inv G s base P b r fr env a)
    (hrun : InstRun S I env hs i1 (.halt out)) : False := by
  obtain ⟨z1, z2, cop, ox, oy, bits, sg, hi, hx, hy, hb, hbool, hcop, hvx, hvy, -⟩ := cmp2Ok_cases hok
  simp only [List.cons.injEq, and_true] at hi
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨vx, hfx, hrx⟩ := hinv.vals _ _ hx
  obtain ⟨vy, hfy, hry⟩ := hinv.vals _ _ hy
  rw [hvx, Option.bind_some] at hrx
  rw [hvy, Option.bind_some] at hry
  have hbool' : bits = 1 → negCmp c = .eq ∨ negCmp c = .notEq := fun h1 => by
    rcases hbool h1 with rfl | rfl <;> simp [negCmp]
  obtain ⟨p, q, t, hex, hey, -, hev⟩ := cmp_rel (P := P) hrx hry hb hbool' hcop
  have hsc : stepInst S.ctx I env hs (.base (.cmp cop ox oy)) = .ok [.int 1 (if t then 1 else 0)] hs := by
    rw [stepInst_cmp hex hey, hev]
  cases hrun with
  | exit hi => rw [hsc] at hi; cases hi
  | ub hi => rw [hsc] at hi; cases hi
  | exhausted hi => simp at hi

private theorem castOk_two_false {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v u : ValueId}
    {src dst : TypeId} {i1 i2 : HStmt} (h : castOk P b r a v u src dst [i1, i2] = some a') : False := by
  unfold castOk at h
  split at h
  · split at h <;> simp at h
  · cases h

theorem enumProj_step1 {P : Program} {I : ExecutionEnv} {S : HSection} {G : W} {s : InterpState} {base : Nat}
    {b : Body} {r : FnRec} {fr : Frame} {env env' : HEnv} {a a' : Abs} {id : Nat} {v : ValueId}
    {op : Operand} {path : Path} {i1 i2 : HStmt} {hs hs' : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val}
    (hok : enumProjOk b r a v op path [i1, i2] = some a') (hinv : Inv G s base P b r fr env a)
    (hstep : stepInst S.ctx I env hs i1.inst = .ok vals hs')
    (hbv : bindVals S.module.structs env i1.dsts vals = some env') :
    hs' = hs ∧ ∃ h2 : HeadOp2, h2.inst = i2 ∧ h2.st = ⟨id, .define v (.projectValue op path)⟩ ∧
      h2.preExit = a ∧ h2.postExit = a' ∧ h2.Valid P b r fr env' ∧ Inv G s base P b r fr env' h2.midAbs := by
  obtain ⟨z, zty, u, k, idx, vs, cs, ck, hseg, rfl, hcls, hval, htag, hget, hck, hv, hz, hvz, rfl⟩ :=
    enumProjOk_cases hok
  simp only [List.cons.injEq, and_true] at hseg
  obtain ⟨rfl, rfl⟩ := hseg
  obtain ⟨_, tb, hfs, htagEv⟩ := hinv.tags u k htag
  have hst : stepInst S.ctx I env hs (.enumAssertVariant (.var u) k) = .ok [] hs := by
    simp [stepInst, evalOp, htagEv, Fe.Sonatina.H.Val.enumParts]
  rw [hst] at hstep; cases hstep
  simp [bindVals] at hbv; subst hbv
  exact ⟨rfl, .enumExt ⟨id, .define v (.projectValue op #[.variantField k idx])⟩ v op u z zty k idx vs ck a
    { a with dN := (v, ck) :: a.dN, dU := z :: a.dU }, rfl, rfl, rfl, rfl,
    ⟨id, cs, rfl, hcls, hval, htag, hget, hck, hv, hz, hvz, rfl⟩, hinv⟩

theorem enumProj_noHalt {P : Program} {I : ExecutionEnv} {S : HSection} {G : W} {s : InterpState} {base : Nat}
    {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {v : ValueId} {op : Operand} {path : Path}
    {i1 i2 : HStmt} {hs : Fe.Sonatina.H.State} {out : Fe.Sonatina.H.Outcome}
    (hok : enumProjOk b r a v op path [i1, i2] = some a') (hinv : Inv G s base P b r fr env a)
    (hrun : InstRun S I env hs i1 (.halt out)) : False := by
  obtain ⟨z, zty, u, k, idx, vs, cs, ck, hseg, rfl, hcls, hval, htag, hget, hck, hv, hz, hvz, rfl⟩ :=
    enumProjOk_cases hok
  simp only [List.cons.injEq, and_true] at hseg
  obtain ⟨rfl, rfl⟩ := hseg
  obtain ⟨_, tb, hfs, htagEv⟩ := hinv.tags u k htag
  have hst : stepInst S.ctx I env hs (.enumAssertVariant (.var u) k) = .ok [] hs := by
    simp [stepInst, evalOp, htagEv, Fe.Sonatina.H.Val.enumParts]
  cases hrun with
  | exit hi => rw [hst] at hi; cases hi
  | ub hi => rw [hst] at hi; cases hi
  | exhausted hi => simp at hi

private theorem opOk_two_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement}
    {i1 i2 : HStmt} (hok : opOk P b r a st [i1, i2] = some a') :
    (∃ id v c x y, st = ⟨id, .define v (.binary (.comp c) x y)⟩ ∧
      cmp2Ok P b r a v c x y [i1, i2] = some a') ∨
    (∃ id v sp g f c p q resTy tyArgs t t' x y, st = ⟨id, .define v (.call sp g #[x, y] #[])⟩ ∧
      P.funcs[g]? = some f ∧ f.kind = .intrinsic (.numeric (.binary (.comp c))) #[p, q] resTy tyArgs ∧
      wordTy? P p = some t ∧ wordTy? P q = some t' ∧ cmp2Ok P b r a v c x y [i1, i2] = some a') ∨
    (∃ id v op path, st = ⟨id, .define v (.projectValue op path)⟩ ∧
      enumProjOk b r a v op path [i1, i2] = some a') := by
  obtain ⟨id, kind⟩ := st
  unfold opOk at hok
  split at hok
  · next v c x y hk =>
    simp only at hk
    subst hk
    split at hok
    · next a₁ hc => obtain ⟨_, _, _, _, _, _, hseg, _⟩ := cmpOk_cases hc; cases hseg
    · exact .inl ⟨id, v, c, x, y, rfl, hok⟩
  · next v op x y _ hk =>
    simp only [Option.bind_eq_some_iff] at hok
    obtain ⟨_, _, hok⟩ := hok
    obtain ⟨_, _, _, _, _, _, _, hseg, _⟩ := arithOk_cases hok
    cases hseg
  · next v op u hk =>
    simp [unOk] at hok
  · next v ty fields hk =>
    simp [aggOk] at hok
  · next v ty variant fields hk =>
    simp [enumOk] at hok
  · next v op path hk =>
    simp only at hk
    subst hk
    split at hok
    · next a₁ hp => obtain ⟨_, _, _, _, _, _, hseg, _⟩ := projOk_cases hp; cases hseg
    · split at hok
      · next a₁ he => cases hok; exact .inr (.inr ⟨id, v, op, path, rfl, he⟩)
      · rcases aggFoldOk_cases hok with ⟨_, _, _, _, _, _, hseg, _⟩ | ⟨_, _, _, _, _, _, _, _, hseg, _⟩ <;> cases hseg
  · next v u dst hk =>
    split at hok
    · cases hok
    · simp only [Option.bind_eq_some_iff] at hok
      obtain ⟨_, _, hok⟩ := hok
      exact (castOk_two_false hok).elim
  · next v sp g args effs hk =>
    simp only at hk
    subst hk
    split at hok
    · next a₁ hi =>
      cases hok
      rcases intrOk_cases hi with ⟨f, c, p, q, resTy, tyArgs, t, t', x, y, hf, hfk, rfl, rfl, ht, ht', hcmp⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, ha⟩ | ⟨-, hbc⟩
      · rcases hcmp with hcmp | hcmp
        · obtain ⟨_, _, _, _, _, _, hseg, _⟩ := cmpOk_cases hcmp; cases hseg
        · exact .inr (.inl ⟨id, v, sp, g, f, c, p, q, resTy, tyArgs, t, t', x, y, rfl, hf, hfk, ht, ht', hcmp⟩)
      · obtain ⟨_, _, _, _, _, _, _, hseg, _⟩ := arithOk_cases ha; cases hseg
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc⟩ := bitcastOk_cases hbc
        exact (castOk_two_false hc).elim
    · rcases aggFoldOk_cases hok with ⟨_, _, _, _, _, _, hseg, _⟩ | ⟨_, _, _, _, _, _, _, _, hseg, _⟩ <;> cases hseg
  · split at hok
    · next a₁ hf => simp [enumUnitFwdOk] at hf
    · rcases aggFoldOk_cases hok with ⟨_, _, _, _, _, _, hseg, _⟩ | ⟨_, _, _, _, _, _, _, _, hseg, _⟩ <;> cases hseg
  · rcases aggFoldOk_cases hok with ⟨_, _, _, _, _, _, hseg, _⟩ | ⟨_, _, _, _, _, _, _, _, hseg, _⟩ <;> cases hseg
  · cases hok

/-- The first instruction of a 2-instruction statement accepted by `opOk` is a `cmp` or `enum.assert_variant` (never a
    call or allocation). -/
theorem op2_isCmp {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {st : Statement} {i1 i2 : HStmt}
    (hok : opOk P b r a st [i1, i2] = some a') :
    (∃ z1 cop ox oy, i1 = ⟨[(z1, .int 1)], .base (.cmp cop ox oy)⟩) ∨
      (∃ u k, i1 = ⟨[], .enumAssertVariant (.var u) k⟩) := by
  rcases opOk_two_cases hok with ⟨_, _, _, _, _, -, hcmp⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hcmp⟩ | ⟨_, _, _, _, -, hep⟩
  · obtain ⟨z1, _, cop, ox, oy, _, _, hseg, _⟩ := cmp2Ok_cases hcmp
    simp only [List.cons.injEq, and_true] at hseg
    exact .inl ⟨z1, cop, ox, oy, hseg.1⟩
  · obtain ⟨z1, _, cop, ox, oy, _, _, hseg, _⟩ := cmp2Ok_cases hcmp
    simp only [List.cons.injEq, and_true] at hseg
    exact .inl ⟨z1, cop, ox, oy, hseg.1⟩
  · obtain ⟨_, _, u, k, _, _, _, _, hseg, _⟩ := enumProjOk_cases hep
    simp only [List.cons.injEq, and_true] at hseg
    exact .inr ⟨u, k, hseg.1⟩

/-- First instruction of a 2-instruction `opOk` statement: `hs` unchanged, `HeadOp2` ready for the second
    instruction. -/
theorem op2_step1 {P : Program} {I : ExecutionEnv} {S : HSection} {G : W} {s : InterpState} {base : Nat}
    {b : Body} {r : FnRec} {fr : Frame} {env env' : HEnv} {a a' : Abs} {st : Statement} {i1 i2 : HStmt}
    {hs hs' : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val}
    (hok : opOk P b r a st [i1, i2] = some a') (hinv : Inv G s base P b r fr env a)
    (hstep : stepInst S.ctx I env hs i1.inst = .ok vals hs')
    (hbv : bindVals S.module.structs env i1.dsts vals = some env') :
    hs' = hs ∧ ∃ h2 : HeadOp2, h2.inst = i2 ∧ h2.st = st ∧ h2.preExit = a ∧ h2.postExit = a' ∧
      h2.Valid P b r fr env' ∧ Inv G s base P b r fr env' h2.midAbs := by
  rcases opOk_two_cases hok with ⟨id, v, c, x, y, rfl, hcmp⟩ |
      ⟨id, v, sp, g, f, c, p, q, resTy, tyArgs, t, t', x, y, rfl, hf, hfk, ht, ht', hcmp⟩ |
      ⟨id, v, op, path, rfl, hep⟩
  · refine cmp2_step1 hcmp hinv (fun vx vy bval hfx hfy _ _ hbin => ?_) hstep hbv
    obtain ⟨_, _, _, _, _, _, _, _, hx, _⟩ := cmp2Ok_cases hcmp
    obtain ⟨_, hfx0, -⟩ := hinv.vals _ _ hx
    have hxlt : x.value < b.values.size := hinv.envSize ▸ (Array.getElem?_eq_some_iff.mp hfx0).1
    exact .inl ⟨id, c, x, y, rfl, vx, vy, hfx, hfy, hxlt, hbin⟩
  · exact cmp2_step1 hcmp hinv (fun vx vy bval hfx hfy hxr hyr hbin =>
      .inr ⟨id, sp, g, f, c, p, q, resTy, tyArgs, x, y, rfl, hf, hfk, vx, vy, t, t', ht, ht', hfx, hfy,
        hxr, hyr, hbin⟩) hstep hbv
  · exact enumProj_step1 hep hinv hstep hbv

/-- The first instruction of a 2-instruction `opOk` statement never halts under `Inv`. -/
theorem op2_noHalt {P : Program} {I : ExecutionEnv} {S : HSection} {G : W} {s : InterpState} {base : Nat}
    {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {st : Statement} {i1 i2 : HStmt}
    {hs : Fe.Sonatina.H.State} {out : Fe.Sonatina.H.Outcome}
    (hok : opOk P b r a st [i1, i2] = some a') (hinv : Inv G s base P b r fr env a)
    (hrun : InstRun S I env hs i1 (.halt out)) : False := by
  rcases opOk_two_cases hok with ⟨_, _, _, _, _, -, hcmp⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, hcmp⟩ | ⟨_, _, _, _, -, hep⟩
  · exact cmp2_noHalt hcmp hinv hrun
  · exact cmp2_noHalt hcmp hinv hrun
  · exact enumProj_noHalt hep hinv hrun

end Fe.Link2
