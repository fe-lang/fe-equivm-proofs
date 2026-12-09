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
        some ⟨(v, .agg cs) :: a.dN, z :: a.dU, a.slots⟩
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

/-- The aggregate fold: `define v = e`, whose value the evaluator computes (`Fold.foldP`, as for `foldOk`) as an
    aggregate of `v`'s class `cs` (its type's), carried by `z = agg.make T args` of immediates, each its field's
    (`immsIs`), `z` fresh where the plan holds `v`. -/
def aggFoldOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (e : Expr) : List HStmt → Option Abs
  | [⟨[(z, _)], .aggMake _ args⟩] =>
    match valClass P b v, Fold.foldP P b (known r a.dN) e with
    | some (.agg cs), some (.agg xs) =>
      if immsIs cs xs.toList args = true ∧ v < b.values.size ∧ z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
        some ⟨(v, .agg cs) :: a.dN, z :: a.dU, a.slots⟩
      else none
    | _, _ => none
  | _ => none

/-- What `aggOk` accepts, as propositions. -/
theorem aggOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {fields : Array Operand}
    {seg : List HStmt} (hok : aggOk P b r a v fields seg = some a') :
    ∃ z ty T args cs, seg = [⟨[(z, ty)], .aggMake T args⟩] ∧ fieldsOk r a cs fields.toList args = true ∧
      v < b.values.size ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧ a' = ⟨(v, .agg cs) :: a.dN, z :: a.dU, a.slots⟩ := by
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

/-- What `aggFoldOk` accepts, as propositions. -/
theorem aggFoldOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {e : Expr}
    {seg : List HStmt} (hok : aggFoldOk P b r a v e seg = some a') :
    ∃ z ty T args cs xs, seg = [⟨[(z, ty)], .aggMake T args⟩] ∧ Fold.foldP P b (known r a.dN) e = some (.agg xs) ∧
      immsIs cs xs.toList args = true ∧ v < b.values.size ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧
      a' = ⟨(v, .agg cs) :: a.dN, z :: a.dU, a.slots⟩ := by
  unfold aggFoldOk at hok
  split at hok
  · next z ty T args =>
    split at hok
    · next cs xs _ hx =>
      split at hok
      · next hc =>
        obtain ⟨hi, hv, hz, hvz⟩ := hc
        cases hok
        exact ⟨z, ty, T, args, cs, xs, rfl, hx, hi, hv, hz, valIs_eq hvz, rfl⟩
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
    Sim P host I base b r rest G s w fr ⟨(v, .agg cs) :: a.dN, z :: a.dU, a.slots⟩ 1 o := by
  obtain ⟨hok, hnx, hnu⟩ := stepInst_aggMake (ctx := S.ctx) (I := I) (env := env) (st := hs) (T := T) (args := args)
  cases hrun with
  | step hi hbv =>
    obtain ⟨hs', hm, rfl, rfl⟩ := hok _ _ hi
    have henv := bindVals_one hbv
    subst henv
    refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s, hsteps, rfl, rfl,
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

/-- The aggregate fold: `Sim` of the aggregate's run, the cells, the ghost world and the world unchanged. -/
theorem aggFold_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {e : Expr} {i : HStmt} {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : aggFoldOk P b r a v e [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v e⟩) (hrel : StRel G s w hs) (hrun : InstRun S I env hs i o) :
    Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨z, zty, T, args, cs, xs, hi, hx, him, hv, hz, hvz, rfl⟩ := aggFoldOk_cases hok
  simp only [List.cons.injEq, and_true] at hi
  subst hi
  obtain ⟨hs₀, hm₀, hrel₀⟩ := immsIs_rel (G := G) (s := s) (env := env) S.ctx him
  exact aggMake_sim hinv
    (Fold.foldP_steps hat hinv.frOk hinv.body (fun u y h => known_sound hinv h) hx (hinv.envSize ▸ hv))
    (fun hs' hm => by rw [hm₀] at hm; cases hm; exact hrel₀) hv hz hvz hrel hrun

/-! ## Words of intrinsic parameters -/

/-- The type a builtin reads the word of, for a parameter of type `ty` passed an integer (`scalarArgs`): the target of
    the capability `ty`, or `ty`; a scalar type. -/
def wordTy? (P : Program) (ty : TypeId) : Option TypeId :=
  ((P.types[ty]?).map fun info => match info.kind with
    | .capability _ target => target
    | _ => ty).filter (scalarTy? P)

theorem wordTy?_spec {P : Program} {ty t : TypeId} {n : Int} (h : wordTy? P ty = some t) :
    scalarTy? P t = true ∧ Fold.scalarArgsP P #[ty] #[.int n] = some (#[t], #[.int n]) := by
  simp only [wordTy?, Option.filter_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨info, hi, rfl⟩, hs⟩ := h
  refine ⟨hs, ?_⟩
  have hz : (#[ty].zip #[Value.int n]) = #[(ty, .int n)] := by simp
  simp only [Fold.scalarArgsP, hz]
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, hi]
  split <;> rename_i heq <;> simp_all

theorem wordTy?_spec2 {P : Program} {p q t t' : TypeId} {n m : Int} (h : wordTy? P p = some t)
    (h' : wordTy? P q = some t') :
    Fold.scalarArgsP P #[p, q] #[.int n, .int m] = some (#[t, t'], #[.int n, .int m]) := by
  simp only [wordTy?, Option.filter_eq_some_iff, Option.map_eq_some_iff] at h h'
  obtain ⟨⟨info, hi, rfl⟩, -⟩ := h
  obtain ⟨⟨info', hi', rfl⟩, -⟩ := h'
  have hz : (#[p, q].zip #[Value.int n, .int m]) = #[(p, .int n), (q, .int m)] := by simp
  simp only [Fold.scalarArgsP, hz]
  rw [Array.mapM_eq_mapM_toList]
  simp only [List.mapM_cons, List.mapM_nil, hi, hi']
  split <;> rename_i heq <;> split <;> rename_i heq' <;> simp_all

/-! ## Integer patterns -/

theorem wrap_pattern (bits : Nat) (sg : Bool) (n : Int) :
    Fe.Sonatina.wrap bits n = (Sem.IntTy.mk bits sg).pattern n := by
  simp [Fe.Sonatina.wrap, Sem.IntTy.pattern]

/-- The pattern of the value of a pattern is the pattern. -/
theorem pattern_ofPattern' (t : Sem.IntTy) {p : Nat} (hp : p < 2 ^ t.bits) : t.pattern (t.ofPattern p) = p := by
  obtain ⟨bits, sg⟩ := t
  simp only [Sem.IntTy.pattern, Sem.IntTy.ofPattern, Nat.mod_eq_of_lt hp] at hp ⊢
  have hM : (0 : Int) < ((2 ^ bits : Nat) : Int) := by exact_mod_cast Nat.two_pow_pos _
  split
  · rw [Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hp)]
    simp
  · rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hp)]
    simp

/-- The value of a pattern fits the type. -/
theorem fits_ofPattern (t : Sem.IntTy) (hb : 0 < t.bits) {p : Nat} (hp : p < 2 ^ t.bits) :
    t.fits (t.ofPattern p) = true := by
  obtain ⟨bits, sg⟩ := t
  have h2 : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
    rw [← Nat.pow_succ']; congr 1; simp at hb; omega
  have hpI : (p : Int) < 2 ^ bits := by exact_mod_cast hp
  have h2I : (2 : Int) ^ bits = 2 * 2 ^ (bits - 1) := by exact_mod_cast h2
  have hc : ((2 ^ (bits - 1) : Nat) : Int) = (2 : Int) ^ (bits - 1) := by push_cast; rfl
  simp only [Sem.IntTy.fits, Sem.IntTy.ofPattern, Sem.IntTy.min, Sem.IntTy.max, Nat.mod_eq_of_lt hp, decide_eq_true_eq]
  cases sg
  · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    omega
  · simp only [Bool.true_and, ite_true, ge_iff_le]
    split
    · next h =>
      have := (Nat.cast_le (α := Int)).mpr (of_decide_eq_true h); omega
    · next h =>
      have := (Nat.cast_lt (α := Int)).mpr (Nat.lt_of_not_le fun h' => h (decide_eq_true h')); omega

theorem pattern_wrap (t : Sem.IntTy) (n : Int) : t.pattern (t.wrap n) = t.pattern n :=
  pattern_ofPattern' t (Sem.IntTy.pattern_lt t n)

theorem fits_wrap (t : Sem.IntTy) (hb : 0 < t.bits) (n : Int) : t.fits (t.wrap n) = true :=
  fits_ofPattern t hb (Sem.IntTy.pattern_lt t n)

theorem pattern_cast (t : Sem.IntTy) (a : Int) : ((t.pattern a : Nat) : Int) = a % 2 ^ t.bits := by
  have h : (0 : Int) ≤ a % ((2 ^ t.bits : Nat) : Int) :=
    Int.emod_nonneg _ (by have := Nat.two_pow_pos t.bits; omega)
  unfold Sem.IntTy.pattern
  rw [Int.toNat_of_nonneg h]
  push_cast
  rfl

theorem wrap_congr {bits : Nat} {x y : Int} (h : x % 2 ^ bits = y % 2 ^ bits) :
    Fe.Sonatina.wrap bits x = Fe.Sonatina.wrap bits y := by
  unfold Fe.Sonatina.wrap
  rw [h]

/-! ## C4: wrapping arithmetic and bitwise operations -/

/-- C4: `bop` is U's binary instruction of `op`: wrapping `+`, `-`, `*`; `&`, `|`, `^`. -/
def binIs : BinOp → Fe.Sonatina.BinOp → Bool
  | .add .wrapping, .add | .sub .wrapping, .sub | .mul .wrapping, .mul
  | .bitAnd, .and | .bitOr, .or | .bitXor, .xor => true
  | _, _ => false

/-- C4: `define v = op x y` computed at the integer type `ty` (the spec's: for `binary`, the type of `x`; for a numeric
    intrinsic, the word of its first parameter, `wordTy?`), carried by `z = bop ρ(x) ρ(y)` (`binIs`): the operands
    and `v` of the class of `ty` (an integer of more than one bit), `z` fresh where the plan holds `v`. -/
def arithOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (op : BinOp) (ty : TypeId)
    (x y : ValueId) : List HStmt → Option Abs
  | [⟨[(z, _)], .base (.bin bop ox oy)⟩] =>
    match intTy? P ty with
    | some ⟨bits, sg⟩ =>
      if 1 < bits ∧ binIs op bop = true ∧ a.cls x = some (.word bits sg) ∧ a.cls y = some (.word bits sg) ∧
          valIs r x (some ox) = true ∧ valIs r y (some oy) = true ∧ v < b.values.size ∧
          valClass P b v = some (.word bits sg) ∧ z ∉ a.dU ∧ valIs r v (some (.var z)) = true then
        some ⟨(v, .word bits sg) :: a.dN, z :: a.dU, a.slots⟩
      else none
    | none => none
  | _ => none

/-- What `arithOk` accepts, as propositions. -/
theorem arithOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {op : BinOp} {ty : TypeId}
    {x y : ValueId} {seg : List HStmt} (hok : arithOk P b r a v op ty x y seg = some a') :
    ∃ z zt bop ox oy bits sg, seg = [⟨[(z, zt)], .base (.bin bop ox oy)⟩] ∧ intTy? P ty = some ⟨bits, sg⟩ ∧
      1 < bits ∧ binIs op bop = true ∧ a.cls x = some (.word bits sg) ∧ a.cls y = some (.word bits sg) ∧
      r.val x = some ox ∧ r.val y = some oy ∧ v < b.values.size ∧ z ∉ a.dU ∧ r.val v = some (.var z) ∧
      a' = ⟨(v, .word bits sg) :: a.dN, z :: a.dU, a.slots⟩ := by
  unfold arithOk at hok
  split at hok
  · next z zt bop ox oy =>
    split at hok
    · next bits sg hty =>
      split at hok
      · next hc =>
        obtain ⟨hb, hop, hx, hy, hvx, hvy, hv, -, hz, hvz⟩ := hc
        cases hok
        exact ⟨z, zt, bop, ox, oy, bits, sg, rfl, hty, hb, hop, hx, hy, valIs_eq hvx, valIs_eq hvy, hv, hz,
          valIs_eq hvz, rfl⟩
      · cases hok
    · cases hok
  · cases hok

/-- C4 on integers: the spec's operation at an integer type and U's instruction on the patterns agree. -/
theorem binIs_eval {op : BinOp} {bop : Fe.Sonatina.BinOp} (hop : binIs op bop = true) {bits : Nat} {sg : Bool}
    (hb : 0 < bits) (a c : Int) :
    ∃ z, (Sem.IntTy.mk bits sg).arith op a c = .ok z ∧ (Sem.IntTy.mk bits sg).fits z = true ∧
      bop.eval bits ((Sem.IntTy.mk bits sg).pattern a) ((Sem.IntTy.mk bits sg).pattern c) = (Sem.IntTy.mk bits sg).pattern z := by
  have hpa := Sem.IntTy.pattern_lt ⟨bits, sg⟩ a
  have hpc := Sem.IntTy.pattern_lt ⟨bits, sg⟩ c
  have hca := pattern_cast ⟨bits, sg⟩ a
  have hcc := pattern_cast ⟨bits, sg⟩ c
  cases op <;> cases bop <;> simp only [binIs, Bool.false_eq_true] at hop
  all_goals (try (rename_i ov; cases ov <;> simp only [binIs, Bool.false_eq_true] at hop))
  · refine ⟨_, rfl, fits_wrap _ hb _, ?_⟩
    rw [pattern_wrap, ← wrap_pattern bits sg (a + c)]
    simp only [Fe.Sonatina.BinOp.eval]
    apply wrap_congr
    push_cast
    rw [hca, hcc]
    exact (Int.add_emod a c _).symm
  · refine ⟨_, rfl, fits_wrap _ hb _, ?_⟩
    rw [pattern_wrap, ← wrap_pattern bits sg (a - c)]
    simp only [Fe.Sonatina.BinOp.eval]
    apply wrap_congr
    rw [hca, hcc]
    exact (Int.sub_emod a c _).symm
  · refine ⟨_, rfl, fits_wrap _ hb _, ?_⟩
    rw [pattern_wrap, ← wrap_pattern bits sg (a * c)]
    simp only [Fe.Sonatina.BinOp.eval]
    apply wrap_congr
    push_cast
    rw [hca, hcc]
    exact (Int.mul_emod a c _).symm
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
    (hty : intTy? P ty = some ⟨bits, sg⟩) (hb : 1 < bits) (hop : binIs op bop = true)
    (hrx : ValRel W s (.word bits sg) x hx) (hry : ValRel W s (.word bits sg) y hy) :
    ∃ n m p q z, x = .int n ∧ y = .int m ∧ hx = some (.int bits p) ∧ hy = some (.int bits q) ∧
      Fold.binaryP P ty op x y = some z ∧ ValRel W s (.word bits sg) z (some (.int bits (bop.eval bits p q))) := by
  rcases valRel_word_cases hrx with ⟨n, rfl, rfl, -, -⟩ | ⟨-, -, -, h1⟩
  · rcases valRel_word_cases hry with ⟨m, rfl, rfl, -, -⟩ | ⟨-, -, -, h1⟩
    · obtain ⟨z, har, hfits, hev⟩ := binIs_eval hop (by omega : 0 < bits) (sg := sg) n m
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

theorem binIs_generic {op : BinOp} {bop : Fe.Sonatina.BinOp} (h : binIs op bop = true) : bop.generic = false := by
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
    Sim P host I base b r rest G s w fr ⟨(v, c) :: a.dN, z :: a.dU, a.slots⟩ 1 o := by
  cases hrun with
  | step hi' hbv =>
    rw [hi] at hi'
    simp only [IRes.ok.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    have henv := bindVals_one hbv
    subst henv
    refine ⟨G, s, w, _, W.le_refl G, CellsKeep.refl base s, hsteps, rfl, rfl,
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
  exact inst1_sim hinv (.single (hstep n m zv hfx hfy hbin)) (stepInst_bin (binIs_generic hop) hex hey)
    (fun _ h => by cases h) (fun _ h => by cases h) hzr hv hz hvz hrel hrun

/-- C4 on a numeric intrinsic: `define v = call g(x, y)`, no effect argument, `g` the intrinsic of the binary operator
    `op` of two parameters, each of a word type (`wordTy?`): `arithOk` at the word of the first. -/
def intrOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (v : ValueId) (g : FuncId) (args : Array Operand)
    (effs : Array EffectArg) (seg : List HStmt) : Option Abs :=
  if effs.isEmpty then
    match P.funcs[g]? with
    | some f =>
      match f.kind, args.toList with
      | .intrinsic (.numeric (.binary op)) ps _ _, [x, y] =>
        match ps.toList with
        | [p, q] =>
          match wordTy? P p, wordTy? P q with
          | some t, some _ => arithOk P b r a v op t x.value y.value seg
          | _, _ => none
        | _ => none
      | _, _ => none
    | none => none
  else none

/-- What `intrOk` accepts, as propositions. -/
theorem intrOk_cases {P : Program} {b : Body} {r : FnRec} {a a' : Abs} {v : ValueId} {g : FuncId}
    {args : Array Operand} {effs : Array EffectArg} {seg : List HStmt}
    (hok : intrOk P b r a v g args effs seg = some a') :
    ∃ f op p q res tyArgs t t' x y, P.funcs[g]? = some f ∧
      f.kind = .intrinsic (.numeric (.binary op)) #[p, q] res tyArgs ∧ args = #[x, y] ∧ effs = #[] ∧
      wordTy? P p = some t ∧ wordTy? P q = some t' ∧ arithOk P b r a v op t x.value y.value seg = some a' := by
  unfold intrOk at hok
  split at hok
  · next he =>
    split at hok
    · next f hf =>
      split at hok
      · next op ps res tyArgs x y hk ha =>
        split at hok
        · next p q hp =>
          split at hok
          · next t t' ht ht' =>
            obtain ⟨ps⟩ := ps
            obtain ⟨args⟩ := args
            obtain ⟨effs⟩ := effs
            simp only [List.toList_toArray] at hp ha
            subst hp ha
            cases effs with
            | nil => exact ⟨f, op, p, q, res, tyArgs, t, t', x, y, hf, hk, rfl, rfl, ht, ht', hok⟩
            | cons => simp at he
          · cases hok
        · cases hok
      · cases hok
    · cases hok
  · cases hok

theorem arithOk_nil {P : Program} {b : Body} {r : FnRec} {a : Abs} {v : ValueId} {op : BinOp} {ty : TypeId}
    {x y : ValueId} : arithOk P b r a v op ty x y [] = none := rfl

theorem intrOk_nil {P : Program} {b : Body} {r : FnRec} {a : Abs} {v : ValueId} {g : FuncId}
    {args : Array Operand} {effs : Array EffectArg} : intrOk P b r a v g args effs [] = none := by
  cases h : intrOk P b r a v g args effs [] with
  | none => rfl
  | some a' =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hok⟩ := intrOk_cases h
    rw [arithOk_nil] at hok
    cases hok

/-- C4 on a numeric intrinsic: `Sim` of the instruction's run. -/
theorem intr_sound {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv} {S : HSection} {G : W}
    {s : InterpState} {base : Nat} {b : Body} {r : FnRec} {fr : Frame} {env : HEnv} {a a' : Abs} {blk : Block}
    {id v : Nat} {sp : String} {g : FuncId} {args : Array Operand} {effs : Array EffectArg} {i : HStmt}
    {rest : List Frame} {w : World} {hs : Fe.Sonatina.H.State} {o : BOut}
    (hok : intrOk P b r a v g args effs [i] = some a') (hinv : Inv G s base P b r fr env a)
    (hat : AtStmt fr blk ⟨id, .define v (.call sp g args effs)⟩) (hrel : StRel G s w hs)
    (hrun : InstRun S I env hs i o) : Sim P host I base b r rest G s w fr a' 1 o := by
  obtain ⟨f, op, p, q, res, tyArgs, t, t', x, y, hf, hk, rfl, rfl, ht, ht', hok⟩ := intrOk_cases hok
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, hv, -⟩ := arithOk_cases hok
  refine arith_sim hok hinv (fun n m z hn hm hz => ?_) hrel hrun
  have ha : (#[x, y].mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) = pure #[.int n, .int m] := by
    rw [Array.mapM_eq_mapM_toList]
    simp only [List.mapM_cons, List.mapM_nil, Frame.value, hn, hm, pure_bind]
    rfl
  have hx : Fold.intrinsicP P (.numeric (.binary op)) #[p, q] res #[.int n, .int m] = some z := by
    simp [Fold.intrinsicP, wordTy?_spec2 (n := n) (m := m) ht ht', hz]
  exact Fold.stepTo_intrinsicP hat hf hk ha hx (hinv.envSize ▸ hv)

/-! ## The dispatcher -/

/-- The templates of one pure U instruction (C3, C4, C7, the aggregate fold): the statement `st` against the U
    instructions `seg` that carry it, from the checker's state `a`: the state after it. -/
def opOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (st : Statement) (seg : List HStmt) : Option Abs :=
  match st.kind with
  | .define v (.binary (.comp c) x y) => cmpOk P b r a v c x y seg
  | .define v (.binary op x y) =>
    (b.values[x.value]?).bind fun info => arithOk P b r a v op info.ty x.value y.value seg
  | .define v (.aggregateMake _ fields) => aggOk P b r a v fields seg
  | .define v (.call sp g args effs) =>
    match intrOk P b r a v g args effs seg with
    | some a' => some a'
    | none => aggFoldOk P b r a v (.call sp g args effs) seg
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
    exact cmp_sound hok hinv hat hrel hrun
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
  · next v ty fields hk =>
    simp only at hk
    subst hk
    exact agg_sound hok hinv hat hrel hrun
  · next v sp g args effs hk =>
    simp only at hk
    subst hk
    split at hok
    · next a₁ hi =>
      cases hok
      exact intr_sound hi hinv hat hrel hrun
    · exact aggFold_sound hok hinv hat hrel hrun
  · next v e _ _ _ hk =>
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
  · obtain ⟨z, cop, ox, oy, -, -, hi, -⟩ := cmpOk_cases hok
    simp only [List.cons.injEq, and_true] at hi
    subst hi
    simp
  · simp only [Option.bind_eq_some_iff] at hok
    obtain ⟨_, _, hok⟩ := hok
    obtain ⟨z, zt, bop, ox, oy, _, _, hi, -⟩ := arithOk_cases hok
    simp only [List.cons.injEq, and_true] at hi
    subst hi
    simp
  · obtain ⟨z, ty, T, args, -, hi, -⟩ := aggOk_cases hok
    simp only [List.cons.injEq, and_true] at hi
    subst hi
    simp
  · split at hok
    · next a₁ hi =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, hok'⟩ := intrOk_cases hi
      obtain ⟨z, zt, bop, ox, oy, _, _, hi, -⟩ := arithOk_cases hok'
      simp only [List.cons.injEq, and_true] at hi
      subst hi
      simp
    · obtain ⟨z, ty, T, args, -, -, hi, -⟩ := aggFoldOk_cases hok
      simp only [List.cons.injEq, and_true] at hi
      subst hi
      simp
  · obtain ⟨z, ty, T, args, -, -, hi, -⟩ := aggFoldOk_cases hok
    simp only [List.cons.injEq, and_true] at hi
    subst hi
    simp
  · cases hok

end Fe.Link2
