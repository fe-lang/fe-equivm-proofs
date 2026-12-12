import Fe.Sonatina.Stage3.Steps.InlineCopy

/-!
# The caller after a full site, as pieces (`s4/inline`)

`Raw` holds the pieces `full` computes (the call's block split at the call, the witness's maps, the copies, the
continuation's phis); `Raw.blocks f` is the caller's block list after the site, before a never-returning callee's region
is deleted.  `Raw.Ok` is what the checks of `full` give about them, which is all the simulation uses.  A result stands
for a fresh value (a copy, or a phi of the continuation) or is stable (`Raw.stable`: it stands for a value of the caller in
scope at the call, or an immediate).  The lookups:
a block of the caller is found as itself, fixed (`block_out`); a copy by its id (`block_copy`); the continuation
(`block_cont`); the entry is the caller's (`head_blocks`).
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open OptFacts (IdRun InlineSite InlineShape)

/-- The pieces of the caller after a full site. -/
structure Raw where
  b : HBlock
  pre : List HStmt
  rs : List (Nat × Ty)
  n : String
  args : List Operand
  post : List HStmt
  vals : List IdRun
  blks : List IdRun
  returns : List Nat
  res : List Operand
  cont : Option Nat
  E : Nat
  copies : List HBlock
  cphis : List Phi

namespace Raw

variable (R : Raw)

/-- The continuation's id. -/
def c : Nat := R.cont.getD 4294967295
/-- What the call's results stand for. -/
def sub : Operand → Operand := subst R.rs R.res
/-- The call's block, cut at the call, jumping to the copy of the entry. -/
def b' : HBlock := ⟨R.b.id, R.b.phis, R.pre, .base (.jump R.E)⟩
/-- The continuation block. -/
def C : HBlock := ⟨R.c, R.cphis, R.post.map (HStmt.mapOps R.sub), R.b.term.mapOps R.sub⟩
/-- A block of the caller, fixed. -/
def fix : HBlock → HBlock := fixBlock R.sub R.b.id R.c R.b.term.succs
/-- The blocks of the caller after the site. -/
def blocks (f : HFunc) : List HBlock :=
  f.blocks.flatMap fun B => if B.id == R.b.id then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]
/-- The call's result ids. -/
def rsIds : List Nat := R.rs.map (·.1)

end Raw

/-- A stand-in the copy or the continuation defines: a value at or above `nv`. -/
def freshOp (nv : Nat) : Operand → Bool
  | .var p => nv ≤ p
  | _ => false

/-- The results that stand for a value of the caller or an immediate (the stable results), with what they stand for. -/
def Raw.stable (R : Raw) (nv : Nat) : List (Nat × Operand) :=
  ((R.rs.zip R.res).filter fun q => !freshOp nv q.2).map fun q => (q.1.1, q.2)

/-- The results with a continuation: one per result of the call; every returning block copied; one return's results
    are the copies of its operands (each fitting the result's type: a value of the callee declared at it, an immediate
    whose value fits it), several returns' are phis of the continuation over the returned operands, last result first,
    fresh (at or above `nv`). -/
structure Raw.ContOk (structs : List (String × List Ty)) (nv : Nat) (g : HFunc) (R : Raw) : Prop where
  len : R.res.length = R.rs.length
  mapped : ∀ Rt ∈ R.returns, (runMap R.blks Rt).isSome = true
  shape : (∃ Rt blk os, R.returns = [Rt] ∧ R.cphis = [] ∧ g.block? Rt = some blk ∧ blk.term = .base (.ret os) ∧
      List.Forall₂ (fun o d => argOk structs g.decls o d.2 = true) os R.rs ∧
      R.res = os.map (sigma g.params R.args R.vals)) ∨
    (∃ ps rets, R.res = ps.map .var ∧ ps.Nodup ∧ (∀ p ∈ ps, nv ≤ p) ∧
      List.Forall₂ (fun Rt (q : Nat × List Operand) => q.1 = Rt ∧ ∃ blk, g.block? Rt = some blk ∧
        blk.term = .base (.ret q.2) ∧ q.2.length = R.rs.length) R.returns rets ∧
      R.cphis = ((R.rs.zip ps).zipIdx.map fun ((d, p), i) =>
        (⟨p, d.2, rets.map fun (Rt, os) => (sigma g.params R.args R.vals (os.getD i (.imm 0 0)), nu R.blks Rt)⟩ : Phi)).reverse)

/-- What `full`'s checks give about the pieces, for arbitrary valid dominator trees `Tf`, `Tg`. -/
structure Raw.OkW (structs : List (String × List Ty)) (f g : HFunc) (Tf Tg : Steps.DomTree) (R : Raw) : Prop where
  mem : R.b ∈ f.blocks
  body : R.b.body = R.pre ++ ⟨R.rs, .base (.call R.n R.args)⟩ :: R.post
  hpf : hPreWith f.skel Tf = true
  hpg : hPreWith g.skel Tg = true
  arity : g.params.length = R.args.length
  argOk : ∀ p ∈ R.args.zip g.params, argOk structs f.decls p.1 p.2.2 = true
  vfresh : runsFresh (nextVal f) R.vals = true
  bfresh : runsFresh (nextBlock f) R.blks = true
  cfresh : nextBlock f ≤ R.c ∧ inDst R.blks R.c = false
  entry : ∃ e, g.blocks.head? = some e ∧ runMap R.blks e.id = some R.E
  copies : List.Forall₂ (fun (p : Nat × Nat) (cp : HBlock) => ∃ blk, g.block? p.1 = some blk ∧
      copyOk g.params R.vals R.blks R.cont R.returns blk = true ∧
      cp = copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c p.2 blk) (runPairs R.blks) R.copies
  inScope : (Tf.reach.find? R.b.id).isSome = true →
    ∀ q ∈ R.rs.zip R.res, freshOp (nextVal f) q.2 = false →
    ∀ x, q.2 = .var x → Steps.DomAt f.skel Tf R.b.id R.pre.length x
  inIds : ∀ q ∈ R.rs.zip R.res, freshOp (nextVal f) q.2 = false →
    ∀ x, q.2 = .var x → x ∈ f.ids ∧ x ∉ R.rsIds
  cont : (R.cont = none ∧ R.returns = [] ∧ R.res = [] ∧ R.cphis = []) ∨ (R.cont = some R.c ∧ R.ContOk structs (nextVal f) g)

/-- What `full`'s checks give about the pieces, for the caller `f` and the callee `g` (`structs`: the module's). -/
structure Raw.Ok (structs : List (String × List Ty)) (f g : HFunc) (R : Raw) : Prop where
  mem : R.b ∈ f.blocks
  body : R.b.body = R.pre ++ ⟨R.rs, .base (.call R.n R.args)⟩ :: R.post
  hpf : hPre f = true
  hpg : hPre g = true
  arity : g.params.length = R.args.length
  argOk : ∀ p ∈ R.args.zip g.params, argOk structs f.decls p.1 p.2.2 = true
  vfresh : runsFresh (nextVal f) R.vals = true
  bfresh : runsFresh (nextBlock f) R.blks = true
  cfresh : nextBlock f ≤ R.c ∧ inDst R.blks R.c = false
  entry : ∃ e, g.blocks.head? = some e ∧ runMap R.blks e.id = some R.E
  copies : List.Forall₂ (fun (p : Nat × Nat) (cp : HBlock) => ∃ blk, g.block? p.1 = some blk ∧
      copyOk g.params R.vals R.blks R.cont R.returns blk = true ∧
      cp = copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c p.2 blk) (runPairs R.blks) R.copies
  inScope : (f.dom.reach.find? R.b.id).isSome = true →
    ∀ q ∈ R.rs.zip R.res, freshOp (nextVal f) q.2 = false →
    ∀ x, q.2 = .var x → Steps.DomAt f.skel f.dom R.b.id R.pre.length x
  inIds : ∀ q ∈ R.rs.zip R.res, freshOp (nextVal f) q.2 = false →
    ∀ x, q.2 = .var x → x ∈ f.ids ∧ x ∉ R.rsIds
  cont : (R.cont = none ∧ R.returns = [] ∧ R.res = [] ∧ R.cphis = []) ∨ (R.cont = some R.c ∧ R.ContOk structs (nextVal f) g)

/-! ## Lookups in the caller after the site -/

section lookup

variable {structs : List (String × List Ty)} {f g : HFunc} {Tf Tg : Steps.DomTree} {R : Raw}

theorem Raw.fix_id (B : HBlock) : (R.fix B).id = B.id := rfl

theorem copy_ids_aux {R : Raw} {g : HFunc} : ∀ {ps : List (Nat × Nat)} {cs : List HBlock},
    List.Forall₂ (fun (p : Nat × Nat) (cp : HBlock) => ∃ blk, g.block? p.1 = some blk ∧
      copyOk g.params R.vals R.blks R.cont R.returns blk = true ∧
      cp = copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c p.2 blk) ps cs →
    cs.map (·.id) = ps.map (·.2)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hp hr => by
    obtain ⟨blk, -, -, rfl⟩ := hp
    simp only [List.map_cons, copy_ids_aux hr]
    rfl

theorem Raw.OkW.copy_ids (h : R.OkW structs f g Tf Tg) : R.copies.map (·.id) = (runPairs R.blks).map (·.2) :=
  copy_ids_aux h.copies

theorem Raw.OkW.copy_lo (h : R.OkW structs f g Tf Tg) {cp : HBlock} (hc : cp ∈ R.copies) : nextBlock f ≤ cp.id := by
  have hm : cp.id ∈ (runPairs R.blks).map (·.2) := h.copy_ids ▸ List.mem_map_of_mem hc
  obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hm
  exact runPairs_lo h.bfresh hxy

theorem Raw.OkW.copy_ne_c (h : R.OkW structs f g Tf Tg) {cp : HBlock} (hc : cp ∈ R.copies) : cp.id ≠ R.c := by
  have hm : cp.id ∈ (runPairs R.blks).map (·.2) := h.copy_ids ▸ List.mem_map_of_mem hc
  obtain ⟨⟨x, y⟩, hxy, hy⟩ := List.mem_map.mp hm
  simp only at hy
  subst hy
  obtain ⟨r, hr, hry⟩ := runPairs_dst hxy
  intro he
  have := inDst_of_dst hr hry
  rw [he, h.cfresh.2] at this
  cases this

theorem Raw.OkW.b_lt (h : R.OkW structs f g Tf Tg) : R.b.id < nextBlock f := lt_nextBlock (id_mem_blockLabels h.mem)

theorem find_flatMap_eq {l : List HBlock} {F : HBlock → List HBlock} {G : HBlock → HBlock} {x : Nat}
    (hF : ∀ B ∈ l, (F B).find? (·.id == x) = if B.id == x then some (G B) else none) :
    (l.flatMap F).find? (·.id == x) = (l.find? (·.id == x)).map G := by
  induction l with
  | nil => rfl
  | cons B bs ih =>
    rw [List.flatMap_cons, List.find?_append, ih (fun B' h => hF B' (List.mem_cons_of_mem _ h)),
      hF B (List.mem_cons_self ..), List.find?_cons]
    cases hB : B.id == x <;> simp

/-- A label of the caller: the caller's block of that id, fixed (the call's block becomes `b'`). -/
theorem Raw.OkW.block_out (h : R.OkW structs f g Tf Tg) {x : Nat} (hx : x < nextBlock f) :
    (R.blocks f).find? (·.id == x) =
      (f.blocks.find? (·.id == x)).map fun B => if B.id == R.b.id then R.fix R.b' else R.fix B := by
  unfold Raw.blocks
  refine find_flatMap_eq fun B _ => ?_
  by_cases hb : B.id = R.b.id
  · have hF : (if (B.id == R.b.id) = true then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]) =
        R.fix R.b' :: (R.copies ++ [R.C]) := by simp [hb]
    rw [hF]
    have hid : (R.fix R.b').id = B.id := by simp [Raw.fix_id, Raw.b', hb]
    by_cases hBx : B.id = x
    · rw [List.find?_cons_of_pos (by simp [hid, hBx])]
      simp only [hBx, beq_self_eq_true, ite_true, Option.some.injEq, Option.map_some]
      rw [if_pos (by rw [← hBx, hb]; exact beq_self_eq_true _)]
    · rw [List.find?_cons_of_neg (by simp [hid, hBx]), List.find?_eq_none.mpr]
      · simp [hBx]
      · intro cp hc
        rcases List.mem_append.mp hc with hc | hc
        · have := h.copy_lo hc; simp only [beq_iff_eq]; omega
        · simp only [List.mem_singleton] at hc
          subst hc
          have := h.cfresh.1; simp only [Raw.C, beq_iff_eq]; omega
  · have hF : (if (B.id == R.b.id) = true then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]) = [R.fix B] := by
      simp [hb]
    rw [hF]
    by_cases hBx : B.id = x
    · rw [List.find?_cons_of_pos (by simp [Raw.fix_id, hBx])]
      simp only [hBx, beq_self_eq_true, ite_true, Option.some.injEq]
      rw [if_neg (by rw [← hBx]; simpa using hb)]
    · rw [List.find?_cons_of_neg (by simp [Raw.fix_id, hBx])]; simp [hBx]

/-- The caller after the site starts with the caller's entry, fixed. -/
theorem Raw.head_blocks (f : HFunc) :
    (R.blocks f).head? = (f.blocks.head?).map fun B => if B.id == R.b.id then R.fix R.b' else R.fix B := by
  unfold Raw.blocks
  cases f.blocks with
  | nil => rfl
  | cons B bs =>
    rw [List.flatMap_cons]
    by_cases hb : B.id = R.b.id
    · simp [hb]
    · simp [hb]

/-- An id at or above `nextBlock f`: found only in the copies of the call's block's expansion. -/
theorem Raw.OkW.find_fresh (h : R.OkW structs f g Tf Tg) {y : Nat} (hy : nextBlock f ≤ y) (hc : y ≠ R.c) :
    ∀ l : List HBlock, (∀ B ∈ l, B.id < nextBlock f) →
      (l.flatMap fun B => if B.id == R.b.id then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]).find? (·.id == y) =
        if l.any (·.id == R.b.id) then R.copies.find? (·.id == y) else none
  | [], _ => rfl
  | B :: bs, hl => by
    have ih := h.find_fresh hy hc bs (fun B' h' => hl B' (List.mem_cons_of_mem _ h'))
    have hB := hl B (List.mem_cons_self ..)
    rw [List.flatMap_cons, List.find?_append, ih, List.any_cons]
    by_cases hb : B.id = R.b.id
    · have hF : (if (B.id == R.b.id) = true then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]) =
          R.fix R.b' :: (R.copies ++ [R.C]) := by simp [hb]
      rw [hF, List.find?_cons_of_neg (by simp [Raw.fix_id, Raw.b']; omega), List.find?_append,
        List.find?_cons_of_neg (by simp [Raw.C]; exact hc.symm)]
      simp only [List.find?_nil, Option.or_none, hb, beq_self_eq_true, Bool.true_or, ite_true]
      cases R.copies.find? (·.id == y) <;> simp
    · have hF : (if (B.id == R.b.id) = true then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]) = [R.fix B] := by
        simp [hb]
      rw [hF, List.find?_cons_of_neg (by simp [Raw.fix_id]; omega)]
      simp [hb]

theorem Raw.OkW.lt_of_mem (h : R.OkW structs f g Tf Tg) {B : HBlock} (hB : B ∈ f.blocks) : B.id < nextBlock f :=
  lt_nextBlock (id_mem_blockLabels hB)

theorem Raw.OkW.any_b (h : R.OkW structs f g Tf Tg) : f.blocks.any (·.id == R.b.id) = true :=
  List.any_eq_true.mpr ⟨R.b, h.mem, by simp⟩

/-- A copy, by its id: the copy of the callee's block it maps. -/
theorem copy_find {R : Raw} {g : HFunc} : ∀ {ps : List (Nat × Nat)} {cs : List HBlock},
    List.Forall₂ (fun (p : Nat × Nat) (cp : HBlock) => ∃ blk, g.block? p.1 = some blk ∧
      copyOk g.params R.vals R.blks R.cont R.returns blk = true ∧
      cp = copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c p.2 blk) ps cs →
    (ps.map (·.2)).Nodup → ∀ {x y : Nat}, (x, y) ∈ ps →
      ∃ blk, g.block? x = some blk ∧ copyOk g.params R.vals R.blks R.cont R.returns blk = true ∧
        cs.find? (·.id == y) =
          some (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c y blk)
  | [], [], .nil, _, _, _, hm => nomatch hm
  | (x₀, y₀) :: ps, cp :: cs, .cons hp hr, hn, x, y, hm => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨blk₀, hb₀, hok₀, rfl⟩ := hp
    rcases List.mem_cons.mp hm with he | hm
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨blk₀, hb₀, hok₀, by rw [List.find?_cons_of_pos (by simp [copyBlock])]⟩
    · have hy : y ≠ y₀ := fun he => hn.1 (he ▸ List.mem_map_of_mem (f := (·.2)) hm)
      obtain ⟨blk, hb, hok, hf⟩ := copy_find hr hn.2 hm
      exact ⟨blk, hb, hok, by rw [List.find?_cons_of_neg (by simp [copyBlock]; exact Ne.symm hy)]; exact hf⟩

/-- A copy in the caller after the site, by its id. -/
theorem Raw.OkW.block_copy (h : R.OkW structs f g Tf Tg) {x y : Nat} (hxy : (x, y) ∈ runPairs R.blks) :
    ∃ blk, g.block? x = some blk ∧ copyOk g.params R.vals R.blks R.cont R.returns blk = true ∧
      (R.blocks f).find? (·.id == y) =
        some (copyBlock (sigma g.params R.args R.vals) (nu R.vals) (nu R.blks) R.c y blk) := by
  obtain ⟨blk, hb, hok, hf⟩ := copy_find h.copies (runPairs_nodup h.bfresh) hxy
  refine ⟨blk, hb, hok, ?_⟩
  have hy : nextBlock f ≤ y := runPairs_lo h.bfresh hxy
  have hyc : y ≠ R.c := by
    intro he
    obtain ⟨r, hr, hry⟩ := runPairs_dst hxy
    have := inDst_of_dst hr hry
    rw [he, h.cfresh.2] at this
    cases this
  unfold Raw.blocks
  rw [h.find_fresh hy hyc f.blocks (fun B hB => h.lt_of_mem hB), if_pos h.any_b, hf]

/-- The continuation in the caller after the site. -/
theorem Raw.OkW.block_cont (h : R.OkW structs f g Tf Tg) : (R.blocks f).find? (·.id == R.c) = some R.C := by
  have key : ∀ l : List HBlock, (∀ B ∈ l, B.id < nextBlock f) →
      (l.flatMap fun B => if B.id == R.b.id then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]).find? (·.id == R.c) =
        if l.any (·.id == R.b.id) then some R.C else none := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons B bs ih =>
      intro hl
      have hB := hl B (List.mem_cons_self ..)
      have hc := h.cfresh.1
      rw [List.flatMap_cons, List.find?_append, ih (fun B' h' => hl B' (List.mem_cons_of_mem _ h')), List.any_cons]
      by_cases hb : B.id = R.b.id
      · have hF : (if (B.id == R.b.id) = true then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]) =
            R.fix R.b' :: (R.copies ++ [R.C]) := by simp [hb]
        rw [hF, List.find?_cons_of_neg (by simp [Raw.fix_id, Raw.b']; omega), List.find?_append,
          List.find?_eq_none.mpr (fun cp hcp => by simpa using h.copy_ne_c hcp),
          List.find?_cons_of_pos (by simp [Raw.C])]
        simp [hb]
      · have hF : (if (B.id == R.b.id) = true then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]) = [R.fix B] := by
          simp [hb]
        rw [hF, List.find?_cons_of_neg (by simp [Raw.fix_id]; omega)]
        simp [hb]
  unfold Raw.blocks
  rw [key f.blocks (fun B hB => h.lt_of_mem hB), if_pos h.any_b]

end lookup

end Fe.Sonatina.Stage3.Place.Inline
