import Fe.Sonatina.Stage3.Steps.InlineDel

/-!
# What `full` computes (`s4/inline`)

`full_raw`: an accepted full site is the pieces of `Raw` with `Raw.Ok`, the caller after it being `fraw f R`, or, for a
callee that never returns, `fraw f R` with the continuation's region deleted.  `full_funcSimAt`: the caller after a full
site refines the caller, the input's calls answered by the module the caller and the callee are found in.
-/

namespace Fe.Sonatina.Stage3.Place.Inline

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open OptFacts (IdRun InlineSite InlineShape)

theorem bind_ok {α β : Type} {x : Except String α} {k : α → Except String β} {b : β} (h : (x >>= k) = .ok b) :
    ∃ a, x = .ok a ∧ k a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem callAt_ok {f : HFunc} {s : InlineSite} {c : Call} (h : callAt f s = .ok c) :
    ∃ n, nameEq n s.callee = true ∧ f.block? s.block = some c.blk ∧
      c.blk.body = c.pre ++ ⟨c.rs, .base (.call n c.args)⟩ :: c.post := by
  unfold callAt at h
  split at h
  · next b hb =>
    split at h
    · next hle =>
      simp only at h
      split at h
      · next c₀ hc₀ =>
        split at h
        · next n args hi =>
          split at h
          · next hn =>
            cases h
            refine ⟨n, hn, hb, ?_⟩
            obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hc₀
            simp only
            conv => lhs; rw [← List.take_append_drop (s.index - b.phis.length) b.body]
            rw [List.drop_eq_getElem_cons hlt]
            rcases hst : b.body[s.index - b.phis.length] with ⟨ds, i⟩
            rw [hst] at hi
            simp only at hi
            rw [hi]
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- What `dropRegion` deletes: a set of blocks without the entry. -/
theorem dropRegion_ok {bs bs' : List HBlock} {c : Nat} (h : dropRegion bs c = .ok bs') :
    ∃ D, (∀ e, bs.head? = some e → D.contains e.id = false) ∧ bs' = deleteBlocks bs D := by
  unfold dropRegion at h
  cases he : bs.head? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    simp only at h
    generalize regionOf bs c e.id = D at h
    by_cases hD : D.contains e.id = true
    · simp only [hD, ↓reduceIte] at h; cases h
    simp only [hD, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · cases h
      refine ⟨D, fun e' he' => ?_, rfl⟩
      cases he'
      simpa using hD

/-- The copies `full` makes: each a copy of the callee's block the witness pairs it with. -/
theorem copies_ok {g : HFunc} {args : List Operand} {vals blks : List IdRun} {cont : Option Nat} {returns : List Nat}
    {c : Nat} {ps : List (Nat × Nat)} {copies : List HBlock}
    (h : (mapE ps fun x => match g.block? x.1 with
      | some blk =>
        if copyOk g.params vals blks cont returns blk = true then
          pure (copyBlock (sigma g.params args vals) (fun x => (runMap vals x).getD x) (fun x => (runMap blks x).getD x)
            c x.2 blk)
        else do
          throw (toString "block" ++ toString x.1 ++ toString " of " ++ toString g.name ++
            toString " names an id the witness does not map, or returns where it may not")
          pure (copyBlock (sigma g.params args vals) (fun x => (runMap vals x).getD x)
            (fun x => (runMap blks x).getD x) c x.2 blk)
      | _ => throw (toString g.name ++ toString " has no block" ++ toString x.1)) = .ok copies) :
    List.Forall₂ (fun (p : Nat × Nat) (cp : HBlock) => ∃ blk, g.block? p.1 = some blk ∧
      copyOk g.params vals blks cont returns blk = true ∧
      cp = copyBlock (sigma g.params args vals) (nu vals) (nu blks) c p.2 blk) ps copies := by
  refine (mapE_ok h).imp fun p cp hp => ?_
  cases hb : g.block? p.1 with
  | none => rw [hb] at hp; cases hp
  | some blk =>
    rw [hb] at hp
    simp only at hp
    by_cases hok : copyOk g.params vals blks cont returns blk = true
    · rw [if_pos hok] at hp
      cases hp
      exact ⟨blk, rfl, hok, rfl⟩
    · rw [if_neg hok] at hp
      cases hp

/-- A returning block the witness lists: the callee's block of that id returns as many operands as the call has
    results, and is copied. -/
theorem ret_ok {g : HFunc} {rs : List (Nat × Ty)} {blks : List IdRun} {R : Nat} {q : Nat × List Operand}
    (h : (match g.block? R with
      | some blk =>
        match blk.term with
        | HTerm.base (Term.ret os) =>
          if (os.length == rs.length && (runMap blks R).isSome) = true then pure (R, os)
          else do
            throw (toString "block" ++ toString R ++ toString " of " ++ toString g.name ++ toString " returns " ++
              toString os.length ++ toString " values, or is not copied")
            pure (R, os)
        | _ => throw (toString "block" ++ toString R ++ toString " of " ++ toString g.name ++ toString " does not return")
      | _ => throw (toString g.name ++ toString " has no block" ++ toString R) : Except String (Nat × List Operand)) =
      .ok q) :
    q.1 = R ∧ (∃ blk, g.block? R = some blk ∧ blk.term = .base (.ret q.2) ∧ q.2.length = rs.length) ∧
      (runMap blks R).isSome = true := by
  cases hb : g.block? R with
  | none => rw [hb] at h; cases h
  | some blk =>
    rw [hb] at h
    simp only at h
    split at h
    · next os hos =>
      by_cases hc : (os.length == rs.length && (runMap blks R).isSome) = true
      · rw [if_pos hc] at h
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact ⟨rfl, ⟨blk, rfl, hos, hc.1⟩, hc.2⟩
      · rw [if_neg hc] at h; cases h
    · cases h

theorem forall₂_left_mem {α β : Type} {P : α → β → Prop} : ∀ {l : List α} {r : List β}, List.Forall₂ P l r →
    ∀ {a : α}, a ∈ l → ∃ b ∈ r, P a b
  | _ :: _, b :: _, .cons hp hr, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self .., hp⟩
    · obtain ⟨b', hb', hp'⟩ := forall₂_left_mem hr ha
      exact ⟨b', List.mem_cons_of_mem _ hb', hp'⟩

theorem forall₂_var {P : Nat → Prop} : ∀ {l : List Operand} {ps : List Nat},
    List.Forall₂ (fun r p => r = .var p ∧ P p) l ps → l = ps.map .var
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hp hr => by rw [hp.1, forall₂_var hr]; rfl

theorem forall₂_of_zip {α β : Type} {P : α → β → Prop} : ∀ {l : List α} {r : List β}, l.length = r.length →
    (∀ x ∈ l.zip r, P x.1 x.2) → List.Forall₂ P l r
  | [], [], _, _ => .nil
  | a :: l, b :: r, hl, h => .cons (h (a, b) (List.mem_cons_self ..))
      (forall₂_of_zip (by simpa using hl) fun x hx => h x (List.mem_cons_of_mem _ hx))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem sigma_lt_mem_args {ps : List (Nat × Ty)} {args : List Operand} {vals : List IdRun} {nv x : Nat} {o : Operand}
    (hl : ps.length = args.length) (hvf : runsFresh nv vals = true) (hkn : known ps vals o = true)
    (heq : sigma ps args vals o = .var x) (hlt : x < nv) : .var x ∈ args := by
  cases o with
  | imm => simp [sigma] at heq
  | var y =>
    simp only [sigma] at heq
    cases hf : (ps.zip args).find? (·.1.1 == y) with
    | some p =>
      rw [hf] at heq
      rw [← heq]
      exact (List.of_mem_zip (List.mem_of_find?_eq_some hf)).2
    | none =>
      rw [hf] at heq
      simp only [known, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hkn
      rcases hkn with ⟨p, hp, rfl⟩ | hrm
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        have hmem : (ps[i], args[i]'(by omega)) ∈ ps.zip args := by
          have : (ps.zip args)[i]'(by simp; omega) = (ps[i], args[i]'(by omega)) := List.getElem_zip
          rw [← this]; exact List.getElem_mem _
        have hbad := List.find?_eq_none.mp hf _ hmem
        simp at hbad
      · have hlo := nu_lo hvf hrm
        simp only [Operand.var.injEq] at heq
        unfold nu at hlo
        omega

/-- `foldl` over `maxOpId` matches folding `max · (· + 1)` over `Operand.ids`. -/
private theorem foldl_maxOpId_eq (os : List Operand) :
    ∀ m, os.foldl maxOpId m = (os.flatMap Operand.ids).foldl (fun a x => max a (x + 1)) m := by
  induction os with
  | nil => intro m; rfl
  | cons o os ih =>
    intro m
    cases o with
    | var x => simp [maxOpId, Operand.ids, ih]
    | imm _ _ => simp [maxOpId, Operand.ids, ih]

/-- `nextValFast` equals `nextVal`. -/
theorem nextValFast_eq (f : HFunc) : nextValFast f = nextVal f := by
  unfold nextValFast nextVal HFunc.ids
  rw [List.foldl_append, List.foldl_map]
  have hblk : ∀ (bs : List HBlock) (m : Nat),
      bs.foldl (fun m b =>
        let m := b.phis.foldl (fun m φ =>
          φ.incoming.foldl (fun m q => maxOpId m q.1) (max m (φ.dst + 1))) m
        let m := b.body.foldl (fun m s =>
          let m := s.dsts.foldl (fun m d => max m (d.1 + 1)) m
          s.inst.ops.foldl maxOpId m) m
        b.term.ops.foldl maxOpId m) m =
      (bs.flatMap fun b =>
        b.phis.flatMap (fun φ => φ.dst :: φ.incoming.flatMap (·.1.ids)) ++
          b.body.flatMap (fun s => s.dsts.map (·.1) ++ s.inst.ops.flatMap Operand.ids) ++
          b.term.ops.flatMap Operand.ids).foldl (fun a x => max a (x + 1)) m := by
    intro bs
    induction bs with
    | nil => intro m; rfl
    | cons b bs ih =>
      intro m
      simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append]
      rw [ih]
      congr 1
      rw [foldl_maxOpId_eq]
      congr 1
      have hbody : ∀ (ss : List HStmt) (m : Nat),
          ss.foldl (fun m s => s.inst.ops.foldl maxOpId (s.dsts.foldl (fun m d => max m (d.1 + 1)) m)) m =
          (ss.flatMap fun s => s.dsts.map (·.1) ++ s.inst.ops.flatMap Operand.ids).foldl (fun a x => max a (x + 1)) m := by
        intro ss; induction ss with
        | nil => intro m; rfl
        | cons s ss ihs =>
          intro m
          simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, List.foldl_map]
          rw [ihs, foldl_maxOpId_eq]
      rw [hbody]
      congr 1
      have hphis : ∀ (ps : List Phi) (m : Nat),
          ps.foldl (fun m φ => φ.incoming.foldl (fun m q => maxOpId m q.1) (max m (φ.dst + 1))) m =
          (ps.flatMap fun φ => φ.dst :: φ.incoming.flatMap (·.1.ids)).foldl (fun a x => max a (x + 1)) m := by
        intro ps; induction ps with
        | nil => intro m; rfl
        | cons φ ps ihp =>
          intro m
          simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append]
          rw [ihp]
          congr 1
          have hinc : ∀ (qs : List (Operand × Nat)) (m : Nat),
              qs.foldl (fun m q => maxOpId m q.1) m =
              (qs.flatMap fun q => q.1.ids).foldl (fun a x => max a (x + 1)) m := by
            intro qs; induction qs with
            | nil => intro m; rfl
            | cons q qs ihq =>
              intro m; rcases q with ⟨o, l⟩; cases o with
              | var x => simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, maxOpId, Operand.ids, List.foldl_nil]; exact ihq _
              | imm _ _ => simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, maxOpId, Operand.ids, List.foldl_nil]; exact ihq _
          exact hinc φ.incoming (max m (φ.dst + 1))
      exact hphis b.phis m
  exact hblk f.blocks _

/-- `nextBlockFast` equals `nextBlock`. -/
theorem nextBlockFast_eq (f : HFunc) : nextBlockFast f = nextBlock f := by
  unfold nextBlockFast nextBlock blockLabels
  have hblk : ∀ (bs : List HBlock) (m : Nat),
      bs.foldl (fun m b =>
        let m := max m (b.id + 1)
        let m := b.term.succs.foldl (fun m t => max m (t + 1)) m
        b.phis.foldl (fun m φ => φ.incoming.foldl (fun m q => max m (q.2 + 1)) m) m) m =
      (bs.flatMap fun b => b.id :: b.term.succs ++ b.phis.flatMap fun φ => φ.incoming.map (·.2)).foldl
        (fun a x => max a (x + 1)) m := by
    intro bs
    induction bs with
    | nil => intro m; rfl
    | cons b bs ih =>
      intro m
      simp only [List.foldl_cons, List.flatMap_cons, List.cons_append, List.foldl_append]
      rw [ih]
      congr 1
      have hphis : ∀ (ps : List Phi) (m : Nat),
          ps.foldl (fun m φ => φ.incoming.foldl (fun m q => max m (q.2 + 1)) m) m =
          (ps.flatMap fun φ => φ.incoming.map (·.2)).foldl (fun a x => max a (x + 1)) m := by
        intro ps; induction ps with
        | nil => intro m; rfl
        | cons φ ps ihp =>
          intro m
          simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, List.foldl_map, ihp]
      exact hphis b.phis _
  exact hblk f.blocks 0

private theorem lookup_append_eq {α : Type} (l₁ l₂ : List (Nat × α)) (x : Nat) :
    (l₁ ++ l₂).lookup x = match l₁.lookup x with | some v => some v | none => l₂.lookup x := by
  induction l₁ with
  | nil => rfl
  | cons p l₁ ih =>
    rcases p with ⟨k, v⟩
    simp only [List.cons_append, List.lookup]
    cases (x == k) with
    | true => rfl
    | false => exact ih

private theorem lookup_flatMap_eq {α β : Type} (l : List α) (g : α → List (Nat × β)) (x : Nat) :
    (l.flatMap g).lookup x = l.findSome? (fun a => (g a).lookup x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, lookup_append_eq, List.findSome?_cons]
    cases (g a).lookup x with
    | some v => rfl
    | none => exact ih

/-- `findDecl` equals `f.decls.lookup`. -/
theorem findDecl_eq (f : HFunc) (x : Nat) : findDecl f x = f.decls.lookup x := by
  unfold findDecl HFunc.decls Parse.declTypes
  rw [lookup_append_eq]
  cases f.params.lookup x with
  | some t => rfl
  | none =>
    rw [lookup_flatMap_eq]
    refine congrArg (fun fn => f.blocks.findSome? fn) (funext fun b => ?_)
    rw [lookup_append_eq, lookup_flatMap_eq]
    have hphi : (b.phis.map fun p => (p.dst, p.ty)).lookup x =
        b.phis.findSome? fun φ => if φ.dst == x then some φ.ty else none := by
      induction b.phis with
      | nil => rfl
      | cons φ ps ih =>
        simp only [List.map_cons, List.lookup_cons, List.findSome?_cons]
        by_cases h : x = φ.dst
        · subst h; simp
        · have h1 : (x == φ.dst) = false := beq_false_of_ne h
          have h2 : (φ.dst == x) = false := beq_false_of_ne (Ne.symm h)
          simp [h1, h2, ih]
    rw [hphi]
    cases b.phis.findSome? (fun φ => if φ.dst == x then some φ.ty else none) <;> rfl

/-- `argOkF` equals `argOk structs f.decls`. -/
theorem argOkF_eq (structs : List (String × List Ty)) (f : HFunc) (a : Operand) (ty : Ty) :
    argOkF structs f a ty = argOk structs f.decls a ty := by
  cases a with
  | var x => simp [argOkF, argOk, findDecl_eq]
  | imm _ _ => rfl

theorem subst_nil_eq (res : List Operand) : subst [] res = fun o => o := by
  funext o; cases o <;> rfl

theorem mapPhi_id' (φ : Phi) : mapPhi (fun o => o) φ = φ := by
  cases φ; simp [mapPhi]

theorem hstmt_mapOps_id' (s : HStmt) : s.mapOps (fun o => o) = s := by
  cases s with | mk ds i =>
    simp only [HStmt.mapOps]
    congr 1
    cases i with
    | base bi =>
      simp only [HInst.mapOps]; congr 1
      cases bi <;> simp [Inst.mapOps]
    | aggMake ty as =>
      simp only [HInst.mapOps]; congr 1
      induction as with
      | nil => rfl
      | cons a rest ih => cases a <;> simp [AggArg.mapOp, ih]
    | enumMake n v as =>
      simp only [HInst.mapOps]; congr 1
      induction as with
      | nil => rfl
      | cons a rest ih => cases a <;> simp [AggArg.mapOp, ih]
    | _ => simp [HInst.mapOps]

theorem hterm_mapOps_id' (t : HTerm) : t.mapOps (fun o => o) = t := by
  cases t with
  | base bt =>
    simp only [HTerm.mapOps]; congr 1
    cases bt with
    | brTable s d cs =>
      simp only [Term.mapOps]; congr 1
      induction cs with
      | nil => rfl
      | cons p rest ih => cases p; simp [ih]
    | _ => simp [Term.mapOps]
  | _ => simp [HTerm.mapOps]

theorem mapPhi_id_fn : mapPhi (fun o => o) = id := funext mapPhi_id'

theorem hstmt_mapOps_id_fn : HStmt.mapOps (fun o => o) = id := funext hstmt_mapOps_id'

/-- `fixBlockF` equals `fixBlock (subst rs res)`. -/
theorem fixBlockF_eq (rs : List (Nat × Ty)) (res : List Operand) (b c : Nat) (succs : List Nat) (B : HBlock) :
    fixBlockF rs res b c succs B = fixBlock (subst rs res) b c succs B := by
  unfold fixBlockF fixBlock
  cases rs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, subst_nil_eq, mapPhi_id_fn, hstmt_mapOps_id_fn, hterm_mapOps_id', List.map_id]
    cases B with | mk id phis body term =>
    by_cases h : id ∈ succs <;> simp [h]
  | cons _ _ => rfl

/-- `fullOf` uses `nextBlockFast` which equals `nextBlock`. -/
theorem fullOf_eq_nextBlock (f g : HFunc) (s : InlineSite) :
    fullOf f g s =
      let nb := nextBlock f
      match g.blocks with
      | [B] => match B.term with
        | .base (.ret _) => { s with shape := .full, blocks := [⟨B.id, nb, 1⟩], cont := some (nb + 1), returns := [B.id] }
        | _ => { s with shape := .full, blocks := [⟨B.id, nb, 1⟩], cont := none, returns := [] }
      | _ => s := by
  dsimp only [fullOf]; rw [nextBlockFast_eq]; rfl

/-- `simple` with empty-`rs` fast path equals the uniform `mapOps` form. -/
theorem simple_blocks_eq (rs : List (Nat × Ty)) (res : List Operand) (bId : Nat) (b' : HBlock) (bs : List HBlock) :
    (if rs.isEmpty then bs.map fun X => if X.id == bId then b' else X
     else bs.map fun X =>
       let X := if X.id == bId then b' else X
       ⟨X.id, X.phis.map (mapPhi (subst rs res)), X.body.map (HStmt.mapOps (subst rs res)),
         X.term.mapOps (subst rs res)⟩) =
    bs.map fun X =>
      let X := if X.id == bId then b' else X
      ⟨X.id, X.phis.map (mapPhi (subst rs res)), X.body.map (HStmt.mapOps (subst rs res)),
        X.term.mapOps (subst rs res)⟩ := by
  cases rs with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, subst_nil_eq, mapPhi_id_fn, hstmt_mapOps_id_fn, hterm_mapOps_id', List.map_id]
  | cons _ _ => rfl

private theorem hterm_succs_mapOps (σ : Operand → Operand) (t : HTerm) :
    (t.mapOps σ).succs = t.succs := by
  cases t with
  | base bt => cases bt <;> simp [HTerm.mapOps, Term.mapOps, HTerm.succs, Term.succs]
  | _ => rfl

/-- When `b.term.succs = []`, omitting `C` directly equals `deleteBlocks (R.blocks f) [R.c]`. -/
private theorem deleteBlocks_omit_C {f : HFunc} {R : Raw}
    (hfb : ∀ B ∈ f.blocks, B.id < nextBlock f)
    (hcp : ∀ cp ∈ R.copies, cp.id ≠ R.c)
    (hcf : nextBlock f ≤ R.c)
    (hno : R.b.term.succs = []) :
    (f.blocks.flatMap fun B => if B.id == R.b.id then R.fix R.b' :: R.copies else [R.fix B]) =
    deleteBlocks (R.blocks f) [R.c] := by
  have hCsucc : R.C.term.succs = [] := by
    simp [Raw.C, hterm_succs_mapOps, hno]
  have hgone : ∀ (B : HBlock) (q : Operand × Nat),
      ([R.c].contains q.2 &&
        ((((R.blocks f).find? (·.id == q.2)).map (·.term.succs)).getD []).contains B.id) = false := by
    intro B q
    by_cases hqc : q.2 = R.c
    · rw [hqc]
      have hfind : ∀ l : List HBlock, (∀ X ∈ l, X.id < nextBlock f) →
          (l.flatMap fun B => if B.id == R.b.id then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]).find? (·.id == R.c) =
            if l.any (·.id == R.b.id) then some R.C else none := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons X xs ih =>
          intro hl
          have hX := hl X (List.mem_cons_self ..)
          rw [List.flatMap_cons, List.find?_append, ih (fun Y hY => hl Y (List.mem_cons_of_mem _ hY)), List.any_cons]
          by_cases hXb : X.id = R.b.id
          · have h1 : (if (X.id == R.b.id) = true then R.fix R.b' :: R.copies ++ [R.C] else [R.fix X]) =
                R.fix R.b' :: (R.copies ++ [R.C]) := by simp [hXb]
            rw [h1, List.find?_cons_of_neg (by simp [Raw.fix_id, Raw.b']; omega), List.find?_append,
              List.find?_eq_none.mpr (fun cp hcp' => by simpa using hcp cp hcp'),
              List.find?_cons_of_pos (by simp [Raw.C])]
            simp [hXb]
          · have h1 : (if (X.id == R.b.id) = true then R.fix R.b' :: R.copies ++ [R.C] else [R.fix X]) = [R.fix X] := by
              simp [hXb]
            rw [h1, List.find?_cons_of_neg (by simp [Raw.fix_id]; omega)]
            simp [hXb]
      unfold Raw.blocks
      rw [hfind f.blocks hfb]
      split <;> simp [hCsucc]
    · simp [hqc]
  unfold deleteBlocks
  have hprune : ∀ B : HBlock,
      { B with phis := B.phis.map fun φ => { φ with incoming := φ.incoming.filter fun q =>
          !([R.c].contains q.2 && ((((R.blocks f).find? (·.id == q.2)).map (·.term.succs)).getD []).contains B.id) } } = B := by
    intro B; cases B with | mk id phis body term =>
    have hf : ∀ l : List (Operand × Nat),
        (l.filter fun q => !([R.c].contains q.2 && ((((R.blocks f).find? (·.id == q.2)).map (·.term.succs)).getD []).contains id)) = l :=
      fun l => List.filter_eq_self.mpr fun q _ => by rw [hgone ⟨id, phis, body, term⟩ q]; rfl
    simp only [HBlock.mk.injEq, true_and, and_true]
    induction phis with
    | nil => rfl
    | cons φ ps ih =>
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨by cases φ; simp only [Phi.mk.injEq, true_and]; exact hf _, ih⟩
  simp only [hprune, List.map_id']
  unfold Raw.blocks
  rw [List.filter_flatMap]
  have hfilt : ∀ l : List HBlock, (∀ X ∈ l, X.id < nextBlock f) →
      l.flatMap (fun B => (if B.id == R.b.id then R.fix R.b' :: R.copies ++ [R.C] else [R.fix B]).filter (fun X => !([R.c].contains X.id))) =
      l.flatMap (fun B => if B.id == R.b.id then R.fix R.b' :: R.copies else [R.fix B]) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons X xs ih =>
      intro hl
      have hX := hl X (List.mem_cons_self ..)
      rw [List.flatMap_cons, List.flatMap_cons, ih (fun Y hY => hl Y (List.mem_cons_of_mem _ hY))]
      congr 1
      by_cases hXb : X.id = R.b.id
      · simp only [hXb, beq_self_eq_true, ↓reduceIte, List.filter_append, List.filter_cons]
        have hnb' : (!([R.c].contains (R.fix R.b').id)) = true := by
          simp only [Raw.fix_id, Raw.b', List.contains_cons, List.contains_nil, Bool.or_false,
            Bool.not_eq_true', beq_eq_false_iff_ne]
          omega
        have hncp : R.copies.filter (fun Y => !([R.c].contains Y.id)) = R.copies :=
          List.filter_eq_self.mpr fun cp hcp' => by
            simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true',
              beq_eq_false_iff_ne]
            exact hcp cp hcp'
        have hC_drop : (!([R.c].contains R.C.id)) = false := by simp [Raw.C]
        rw [hnb', hncp, hC_drop]
        simp
      · have h1 : (X.id == R.b.id) = false := beq_false_of_ne hXb
        have hnx : (!([R.c].contains (R.fix X).id)) = true := by
          simp only [Raw.fix_id, List.contains_cons, List.contains_nil, Bool.or_false,
            Bool.not_eq_true', beq_eq_false_iff_ne]
          omega
        simp only [h1, Bool.false_eq_true, ↓reduceIte, List.filter_cons, hnx, List.filter_nil]
  exact (hfilt f.blocks hfb).symm

theorem full_rawW {structs : List (String × List Ty)} {f g f' : HFunc} {Tf Tg : Steps.DomTree} {s : InlineSite}
    (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true) (h : full structs f g s = .ok f') :
    ∃ R : Raw, R.OkW structs f g Tf Tg ∧ nameEq R.n s.callee = true ∧
      runsSrcDisjoint R.blks = true ∧ R.returns.Nodup ∧ (∀ φ ∈ R.cphis, inDst R.vals φ.dst = false) ∧
      ((s.cont.isSome = true ∧ R.cont = s.cont ∧ f' = fraw f R) ∨
        (s.cont = none ∧ ∃ D, (∀ e, (R.blocks f).head? = some e → D.contains e.id = false) ∧
          f' = { fraw f R with blocks := deleteBlocks (R.blocks f) D })) := by
  rcases s with ⟨caller, callee, block, index, shape, sblocks, svalues, cont, returns, results⟩
  unfold full at h
  simp only [nextValFast_eq, nextBlockFast_eq, argOkF_eq, fixBlockF_eq] at h
  obtain ⟨⟨b, pre, rs, args, post⟩, hcall, h⟩ := bind_ok h
  obtain ⟨n, hn, hbl, hbody⟩ := callAt_ok hcall
  have hbm : b ∈ f.blocks := List.mem_of_find?_eq_some hbl
  simp only at h
  cases he : g.blocks.head? with
  | none => rw [he] at h; cases h
  | some e =>
  rw [he] at h
  simp only at h
  by_cases hlen : (args.length == g.params.length) = true
  swap; · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h; cases h
  simp only [hlen, ↓reduceIte] at h
  cases hfind : (args.zip g.params).find? (fun x => !argOk structs f.decls x.1 x.2.2) with
  | some ap => rw [hfind] at h; cases h
  | none =>
  rw [hfind] at h
  simp only at h
  by_cases hvf : runsFresh (nextVal f) svalues = true
  swap; · simp only [hvf, Bool.false_eq_true, ↓reduceIte] at h; cases h
  simp only [hvf, ↓reduceIte] at h
  by_cases hbf : runsFresh (nextBlock f) sblocks = true
  swap; · simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h; cases h
  simp only [hbf, ↓reduceIte] at h
  by_cases hbd : runsSrcDisjoint sblocks = true
  swap; · simp only [hbd, Bool.false_eq_true, ↓reduceIte] at h; cases h
  simp only [hbd, ↓reduceIte] at h
  by_cases hcf : (decide (nextBlock f ≤ cont.getD 4294967295) && !inDst sblocks (cont.getD 4294967295)) = true
  swap; · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at h; cases h
  simp only [hcf, ↓reduceIte] at h
  cases hE : runMap sblocks e.id with
  | none => rw [hE] at h; cases h
  | some E =>
  rw [hE] at h
  simp only at h
  obtain ⟨copies, hcopies, h⟩ := bind_ok h
  have hcps := copies_ok hcopies
  have harity : g.params.length = args.length := by simpa using (beq_iff_eq.mp hlen).symm
  have hargOk : ∀ p ∈ args.zip g.params, argOk structs f.decls p.1 p.2.2 = true := by
    intro p hp
    have := List.find?_eq_none.mp hfind p hp
    simpa using this
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcf
  -- the pieces common to both cases
  let mk (cphis : List Phi) : Raw := ⟨b, pre, rs, n, args, post, svalues, sblocks, returns, results, cont, E,
    copies, cphis⟩
  have hC_eq : ∀ cphis,
      (⟨(mk cphis).c, cphis, if rs.isEmpty then post else post.map (HStmt.mapOps (subst rs results)),
        if rs.isEmpty then b.term else b.term.mapOps (subst rs results)⟩ : HBlock) = (mk cphis).C := by
    intro cphis
    cases rs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, mk, Raw.C, Raw.c, Raw.sub, subst_nil_eq,
        hstmt_mapOps_id_fn, hterm_mapOps_id', List.map_id]
    | cons _ _ => rfl
  have hbase : ∀ cphis,
      ((Tf.reach.find? b.id).isSome = true →
        ∀ q ∈ rs.zip results, freshOp (nextVal f) q.2 = false → ∀ x, q.2 = .var x →
          Steps.DomAt f.skel Tf b.id pre.length x) →
      (∀ q ∈ rs.zip results, freshOp (nextVal f) q.2 = false → ∀ x, q.2 = .var x →
        x ∈ f.ids ∧ x ∉ rs.map (·.1)) →
      ((cont = none ∧ returns = [] ∧ results = [] ∧ cphis = []) ∨
        (cont = some (mk cphis).c ∧ (mk cphis).ContOk structs (nextVal f) g)) →
      (mk cphis).OkW structs f g Tf Tg :=
    fun cphis hin hids hco => ⟨hbm, hbody, hpf, hpg, harity, hargOk, hvf, hbf, hcf, ⟨e, he, hE⟩, hcps, hin, hids, hco⟩
  cases cont with
  | none =>
    simp only at h
    by_cases hrr : (returns.isEmpty && results.isEmpty) = true
    swap; · simp only [hrr, Bool.false_eq_true, ↓reduceIte] at h; cases h
    simp only [hrr, ↓reduceIte, pure_bind] at h
    cases htr : b.term.succs.find? (fun x => (Option.map (fun S => S.phis.any trivialPhi) (f.block? x)).getD false) with
    | some x => rw [htr] at h; cases h
    | none =>
    rw [htr] at h
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hrr
    have hok0 : (mk []).OkW structs f g Tf Tg :=
      hbase [] (by simp [hrr.2]) (by simp [hrr.2]) (.inl ⟨rfl, hrr.1, hrr.2, rfl⟩)
    by_cases hsu : b.term.succs.isEmpty = true
    · simp only [hsu, ↓reduceIte, Option.getD_none] at h
      by_cases hhd : (f.blocks.head?.any (·.id == 4294967295)) = true
      · simp only [hhd, ↓reduceIte] at h; cases h
      · simp only [hhd, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
        cases h
        refine ⟨mk [], hok0, hn, hbd, by simp [mk, hrr.1], by simp [mk], .inr ⟨rfl, [(mk []).c], ?_, ?_⟩⟩
        · intro e₀ he₀
          have hlt : e₀.id < nextBlock f := by
            cases hfb : f.blocks with
            | nil => simp [Raw.blocks, hfb] at he₀
            | cons x xs =>
              have hxm : x ∈ f.blocks := by rw [hfb]; exact List.mem_cons_self ..
              have hxlt := hok0.lt_of_mem hxm
              unfold Raw.blocks at he₀
              rw [hfb, List.flatMap_cons] at he₀
              by_cases hxb : x.id = b.id
              · simp only [mk, hxb, beq_self_eq_true, ↓reduceIte, List.cons_append, List.head?_cons] at he₀
                cases he₀; rw [Raw.fix_id, Raw.b']; exact hxb ▸ hxlt
              · have h1 : (x.id == b.id) = false := beq_false_of_ne hxb
                simp only [mk, h1, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.head?_cons] at he₀
                cases he₀; rw [Raw.fix_id]; exact hxlt
          have : e₀.id ≠ (mk []).c := by have := hcf.1; simp [mk, Raw.c] at this ⊢; omega
          simp [this]
        · have hno : (mk []).b.term.succs = [] := List.isEmpty_iff.mp hsu
          have hdel := deleteBlocks_omit_C (f := f) (R := mk []) (fun B hB => hok0.lt_of_mem hB)
            (fun cp hcp => hok0.copy_ne_c hcp) hcf.1 hno
          change { f with blocks := _ } = { fraw f (mk []) with blocks := deleteBlocks ((mk []).blocks f) [(mk []).c] }
          rw [← hdel]; rfl
    · simp only [hsu, Bool.false_eq_true, ↓reduceIte] at h
      have hC0 : (⟨(none : Option Nat).getD 4294967295, [],
          if rs.isEmpty then post else post.map (HStmt.mapOps (subst rs results)),
          if rs.isEmpty then b.term else b.term.mapOps (subst rs results)⟩ : HBlock) = (mk []).C := hC_eq []
      rw [hC0] at h
      obtain ⟨bs, hdrop, h⟩ := bind_ok h
      cases h
      refine ⟨mk [], hok0, hn, hbd, by simp [mk, hrr.1], by simp [mk], .inr ⟨rfl, ?_⟩⟩
      obtain ⟨D, hD, rfl⟩ := dropRegion_ok hdrop
      exact ⟨D, hD, rfl⟩
  | some cv =>
    simp only at h
    by_cases hrl : (results.length == rs.length) = true
    swap; · simp only [hrl, Bool.false_eq_true, ↓reduceIte] at h; cases h
    simp only [hrl, ↓reduceIte] at h
    obtain ⟨rets, hrets, h⟩ := bind_ok h
    have hrs := (mapE_ok hrets).imp fun R q hq => ret_ok hq
    have hlr : results.length = rs.length := by simpa using hrl
    have hmapped : ∀ Rt ∈ returns, (runMap sblocks Rt).isSome = true := by
      intro Rt hRt
      obtain ⟨q, -, hq⟩ := forall₂_left_mem hrs hRt
      exact hq.2.2
    have hspec : List.Forall₂ (fun Rt (q : Nat × List Operand) => q.1 = Rt ∧ ∃ blk, g.block? Rt = some blk ∧
        blk.term = .base (.ret q.2) ∧ q.2.length = rs.length) returns rets := hrs.imp fun _ _ hq => ⟨hq.1, hq.2.1⟩
    have htail : ∀ (cphis : List Phi),
        (match b.term.succs.find? (fun x => (Option.map (fun S => S.phis.any trivialPhi) (f.block? x)).getD false) with
          | some x => do
            throw (toString "block" ++ toString x ++ toString " has a trivial phi")
            if (some cv).isSome = true then do
              let blocks ← pure (f.blocks.flatMap fun B =>
                if B.id == b.id then
                  fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs ⟨b.id, b.phis, pre, .base (.jump E)⟩ ::
                    copies ++ [⟨(some cv).getD 4294967295, cphis,
                      if rs.isEmpty then post else post.map (HStmt.mapOps (subst rs results)),
                      if rs.isEmpty then b.term else b.term.mapOps (subst rs results)⟩]
                else [fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs B])
              pure { f with blocks := blocks }
            else if b.term.succs.isEmpty = true then
              if (f.blocks.head?.any fun x => x.id == (some cv).getD 4294967295) = true then do
                throw "the region of the continuation holds the entry"
              else do
                let blocks ← pure (f.blocks.flatMap fun B =>
                  if B.id == b.id then
                    fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs ⟨b.id, b.phis, pre, .base (.jump E)⟩ ::
                      copies
                  else [fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs B])
                pure { f with blocks := blocks }
            else do
              let blocks ← dropRegion (f.blocks.flatMap fun B =>
                if B.id == b.id then
                  fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs ⟨b.id, b.phis, pre, .base (.jump E)⟩ ::
                    copies ++ [⟨(some cv).getD 4294967295, cphis,
                      if rs.isEmpty then post else post.map (HStmt.mapOps (subst rs results)),
                      if rs.isEmpty then b.term else b.term.mapOps (subst rs results)⟩]
                else [fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs B]) ((some cv).getD 4294967295)
              pure { f with blocks := blocks }
          | _ =>
            if (some cv).isSome = true then do
              let blocks ← pure (f.blocks.flatMap fun B =>
                if B.id == b.id then
                  fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs ⟨b.id, b.phis, pre, .base (.jump E)⟩ ::
                    copies ++ [⟨(some cv).getD 4294967295, cphis,
                      if rs.isEmpty then post else post.map (HStmt.mapOps (subst rs results)),
                      if rs.isEmpty then b.term else b.term.mapOps (subst rs results)⟩]
                else [fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs B])
              pure { f with blocks := blocks }
            else if b.term.succs.isEmpty = true then
              if (f.blocks.head?.any fun x => x.id == (some cv).getD 4294967295) = true then do
                throw "the region of the continuation holds the entry"
              else do
                let blocks ← pure (f.blocks.flatMap fun B =>
                  if B.id == b.id then
                    fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs ⟨b.id, b.phis, pre, .base (.jump E)⟩ ::
                      copies
                  else [fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs B])
                pure { f with blocks := blocks }
            else do
              let blocks ← dropRegion (f.blocks.flatMap fun B =>
                if B.id == b.id then
                  fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs ⟨b.id, b.phis, pre, .base (.jump E)⟩ ::
                    copies ++ [⟨(some cv).getD 4294967295, cphis,
                      if rs.isEmpty then post else post.map (HStmt.mapOps (subst rs results)),
                      if rs.isEmpty then b.term else b.term.mapOps (subst rs results)⟩]
                else [fixBlock (subst rs results) b.id ((some cv).getD 4294967295) b.term.succs B]) ((some cv).getD 4294967295)
              pure { f with blocks := blocks } : Except String HFunc) = .ok f' → f' = fraw f (mk cphis) := by
      intro cphis h
      cases htr : b.term.succs.find? (fun x => (Option.map (fun S => S.phis.any trivialPhi) (f.block? x)).getD false) with
      | some x => rw [htr] at h; cases h
      | none =>
        rw [htr] at h
        simp only [Option.isSome_some, ↓reduceIte, pure_bind] at h
        have hC1 : (⟨(some cv).getD 4294967295, cphis,
            if rs.isEmpty then post else post.map (HStmt.mapOps (subst rs results)),
            if rs.isEmpty then b.term else b.term.mapOps (subst rs results)⟩ : HBlock) = (mk cphis).C := hC_eq cphis
        rw [hC1] at h
        cases h
        rfl
    rcases rets with _ | ⟨⟨R1, os⟩, _ | ⟨q2, rest⟩⟩
    · simp only at h; cases h
    · -- one return
      simp only at h
      split at h
      · cases h
      next hbad =>
      simp only [pure_bind] at h
      have hf' := htail [] h
      subst hf'
      have hr1 : returns = [R1] := by
        rcases hspec with _ | ⟨⟨hq1, -⟩, hnil⟩
        cases hnil
        simp only at hq1
        rw [hq1]
      obtain ⟨blkR, hgR, hterm, hosl⟩ := (List.forall₂_cons.mp (hr1 ▸ hspec)).1.2
      simp only at hosl hterm
      have hnone := List.findSome?_eq_none_iff.mp (by
        cases hfs : ((os.zip rs).zip results).findSome? _ with
        | none => rfl
        | some r => exact absurd hfs (hbad r))
      have hidx : ∀ i (hi : i < rs.length), argOk structs g.decls (os[i]'(by omega)) (rs[i]).2 = true ∧
          results[i]'(by omega) = sigma g.params args svalues (os[i]'(by omega)) ∧
          ∀ x, results[i]'(by omega) = .var x → nextVal f ≤ x ∨ x ∉ rs.map (·.1) := by
        intro i hi
        have hmem : ((os[i]'(by omega), rs[i]), results[i]'(by omega)) ∈ (os.zip rs).zip results := by
          have h1 : ((os.zip rs).zip results)[i]'(by simp; omega) =
              ((os.zip rs)[i]'(by simp; omega), results[i]'(by omega)) := List.getElem_zip
          have h2 : (os.zip rs)[i]'(by simp; omega) = (os[i]'(by omega), rs[i]) := List.getElem_zip
          rw [h2] at h1
          rw [← h1]; exact List.getElem_mem _
        have hx := hnone _ hmem
        simp only at hx
        by_cases h1 : (!argOk structs g.decls (os[i]'(by omega)) (rs[i]).2) = true
        · rw [if_pos h1] at hx; cases hx
        rw [if_neg h1] at hx
        by_cases h2 : (results[i]'(by omega) != sigma g.params args svalues (os[i]'(by omega))) = true
        · rw [if_pos h2] at hx; cases hx
        rw [if_neg h2] at hx
        refine ⟨by simpa using h1, by simpa using h2, fun x hrx => ?_⟩
        rw [hrx] at hx
        simp only at hx
        by_cases h3 : (decide (nextVal f ≤ x) || (!rs.any (·.1 == x) && blockReachable f b.id)) = true
        · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at h3
          rcases h3 with hlo | ⟨hnr, _⟩
          · exact .inl hlo
          · right
            intro hm
            obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
            exact absurd (beq_self_eq_true d.1) (by simpa using hnr d hd)
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hx; cases hx
      have hres : results = os.map (sigma g.params args svalues) := by
        apply List.ext_getElem (by simp; omega)
        intro i h1 h2
        rw [(hidx i (by omega)).2.1, List.getElem_map]
      have hf2 : List.Forall₂ (fun o d => argOk structs g.decls o d.2 = true) os rs :=
        List.forall₂_iff_get.mpr ⟨hosl, fun i _ h2 => (hidx i h2).1⟩
      have hR1m : (runMap sblocks R1).isSome = true := hmapped R1 (by rw [hr1]; simp)
      obtain ⟨z1, hz1⟩ := Option.isSome_iff_exists.mp hR1m
      obtain ⟨_, -, blkR', hgR', hcokR, -⟩ := forall₂_left_mem hcps (runPairs_of_runMap hz1)
      rw [hgR] at hgR'; cases hgR'
      have hknR : ∀ o ∈ os, known g.params svalues o = true := fun o ho =>
        (copyOk_spec hcokR).2.2.1 o (by rw [hterm]; simpa [HTerm.ops, Term.args] using ho)
      have hin : (Tf.reach.find? b.id).isSome = true →
          ∀ q ∈ rs.zip results, freshOp (nextVal f) q.2 = false → ∀ x, q.2 = .var x →
            Steps.DomAt f.skel Tf b.id pre.length x := by
        intro hrb q hq hfr x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
        have hil : i < rs.length := by simp at hi; omega
        rw [List.getElem_zip] at hx hfr
        simp only at hx hfr
        have hlt : x < nextVal f := by rw [hx] at hfr; simp [freshOp] at hfr; exact hfr
        have hsig : sigma g.params args svalues (os[i]'(by omega)) = .var x :=
          (hidx i hil).2.1.symm.trans hx
        have hmem_arg : .var x ∈ args :=
          sigma_lt_mem_args harity hvf (hknR _ (List.getElem_mem _)) hsig hlt
        have hs : b.body[pre.length]? = some ⟨rs, .base (.call n args)⟩ := by rw [hbody]; simp
        exact MemLeg.ops_domAtW hpf (block_of_mem hpf hbm) hrb hs (.var x)
          (by simp [HInst.args, HInst.skel, Inst.args, hmem_arg]) x rfl
      have hids : ∀ q ∈ rs.zip results, freshOp (nextVal f) q.2 = false → ∀ x, q.2 = .var x →
          x ∈ f.ids ∧ x ∉ rs.map (·.1) := by
        intro q hq hfr x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
        have hil : i < rs.length := by simp at hi; omega
        rw [List.getElem_zip] at hx hfr
        simp only at hx hfr
        have hlt : x < nextVal f := by rw [hx] at hfr; simp [freshOp] at hfr; exact hfr
        have hsig : sigma g.params args svalues (os[i]'(by omega)) = .var x :=
          (hidx i hil).2.1.symm.trans hx
        have hmem_arg : .var x ∈ args :=
          sigma_lt_mem_args harity hvf (hknR _ (List.getElem_mem _)) hsig hlt
        have hxids : x ∈ f.ids := by
          unfold HFunc.ids
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨b, hbm, ?_⟩
          apply List.mem_append_left
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨⟨rs, .base (.call n args)⟩, by rw [hbody]; simp, ?_⟩
          apply List.mem_append_right
          exact List.mem_flatMap.mpr ⟨.var x, by simp [HInst.ops, Inst.args, hmem_arg], by simp [Operand.ids]⟩
        refine ⟨hxids, ?_⟩
        rcases (hidx i hil).2.2 x hx with hlo | hnr
        · omega
        · exact hnr
      exact ⟨mk [], hbase [] hin hids (.inr ⟨rfl, ⟨hlr, hmapped, .inl ⟨R1, blkR, os, hr1, rfl, hgR, hterm, hf2, hres⟩⟩⟩),
        hn, hbd, by simpa [mk, hr1], by simp [mk], .inl ⟨rfl, rfl, rfl⟩⟩
    · -- several returns
      simp only at h
      by_cases hrnd : decide returns.Nodup = true
      swap; · simp only [hrnd, Bool.false_eq_true, ↓reduceIte] at h; cases h
      simp only [hrnd, ↓reduceIte] at h
      obtain ⟨ps, hps, h⟩ := bind_ok h
      by_cases hnd : decide ps.Nodup = true
      swap; · simp only [hnd, Bool.false_eq_true, ↓reduceIte] at h; cases h
      simp only [hnd, ↓reduceIte, pure_bind] at h
      have hf' := htail _ h
      subst hf'
      have hpsf := mapE_ok hps
      have hpv : List.Forall₂ (fun r p => r = .var p ∧ nextVal f ≤ p ∧ inDst svalues p = false) results ps := by
        refine hpsf.imp fun r p hp => ?_
        cases r with
        | imm => cases hp
        | var x =>
          simp only at hp
          by_cases hc : (decide (nextVal f ≤ x) && !inDst svalues x) = true
          · rw [if_pos hc] at hp
            cases hp
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
            exact ⟨rfl, hc.1, hc.2⟩
          · rw [if_neg hc] at hp; cases hp
      have hres : results = ps.map .var := forall₂_var (hpv.imp fun _ _ h => ⟨h.1, h.2.1⟩)
      have hpsF : ∀ p ∈ ps, nextVal f ≤ p := by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        have hfa := (List.forall₂_iff_get.mp hpv).2 i (by have := hpv.length_eq; omega) hi
        exact hfa.2.1
      have hpsND : ∀ p ∈ ps, inDst svalues p = false := by
        intro p hp
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
        have hfa := (List.forall₂_iff_get.mp hpv).2 i (by have := hpv.length_eq; omega) hi
        exact hfa.2.2
      have hin : (Tf.reach.find? b.id).isSome = true →
          ∀ q ∈ rs.zip results, freshOp (nextVal f) q.2 = false → ∀ x, q.2 = .var x →
            Steps.DomAt f.skel Tf b.id pre.length x := by
        intro _ q hq hfr x hx
        obtain ⟨p, -, hp⟩ := forall₂_left_mem hpv (List.of_mem_zip hq).2
        rw [hp.1] at hfr
        simp [freshOp, hp.2.1] at hfr
      have hids : ∀ q ∈ rs.zip results, freshOp (nextVal f) q.2 = false → ∀ x, q.2 = .var x →
          x ∈ f.ids ∧ x ∉ rs.map (·.1) := by
        intro q hq hfr x hx
        obtain ⟨p, -, hp⟩ := forall₂_left_mem hpv (List.of_mem_zip hq).2
        rw [hp.1] at hfr
        simp [freshOp, hp.2.1] at hfr
      have hdom0 : ∀ q ∈ rs.zip results, freshOp (nextVal f) q.2 = false → ∀ x, q.2 = .var x →
          Steps.DomAt f.skel f.dom b.id pre.length x := by
        intro q hq hfr x hx
        obtain ⟨p, -, hp⟩ := forall₂_left_mem hpv (List.of_mem_zip hq).2
        rw [hp.1] at hfr
        simp [freshOp, hp.2.1] at hfr
      let cphis : List Phi := ((rs.zip ps).zipIdx.map fun ((d, p), i) =>
        (⟨p, d.2, ((R1, os) :: q2 :: rest).map fun (Rt, os') =>
          (sigma g.params args svalues (os'.getD i (.imm 0 0)), nu sblocks Rt)⟩ : Phi)).reverse
      have hcnd : ∀ φ ∈ (mk cphis).cphis, inDst svalues φ.dst = false := by
        intro φ hφ
        simp only [mk, cphis, List.mem_reverse, List.mem_map] at hφ
        obtain ⟨⟨⟨d, p⟩, i⟩, hm, rfl⟩ := hφ
        have hp' : (d, p) ∈ rs.zip ps := by
          have := List.mem_zipIdx_iff_getElem?.mp hm
          exact List.mem_of_getElem? this
        exact hpsND p (List.of_mem_zip hp').2
      exact ⟨mk cphis, hbase cphis hin hids (.inr ⟨rfl, ⟨hlr, hmapped, .inr ⟨ps, _, hres, by simpa using hnd, hpsF, hspec, rfl⟩⟩⟩),
        hn, hbd, by simpa using hrnd, hcnd, .inl ⟨rfl, rfl, rfl⟩⟩

theorem full_raw {structs : List (String × List Ty)} {f g f' : HFunc} {s : InlineSite} (hpf : hPre f = true)
    (hpg : hPre g = true) (h : full structs f g s = .ok f') :
    ∃ R : Raw, R.Ok structs f g ∧ nameEq R.n s.callee = true ∧
      ((s.cont.isSome = true ∧ f' = fraw f R) ∨
        (s.cont = none ∧ ∃ D, (∀ e, (R.blocks f).head? = some e → D.contains e.id = false) ∧
          f' = { fraw f R with blocks := deleteBlocks (R.blocks f) D })) := by
  obtain ⟨R, hok, hn, -, -, -, hcases⟩ := full_rawW (Tf := f.dom) (Tg := g.dom) hpf hpg h
  refine ⟨R, ⟨hok.mem, hok.body, hok.hpf, hok.hpg, hok.arity, hok.argOk, hok.vfresh, hok.bfresh, hok.cfresh,
    hok.entry, hok.copies, hok.inScope, hok.inIds, hok.cont⟩, hn, ?_⟩
  rcases hcases with ⟨h1, -, h2⟩ | h2
  · exact .inl ⟨h1, h2⟩
  · exact .inr h2

/-- A `FuncSim` after a `FuncSimAt`: the output refines the intermediate function at any calls, which refines the input
    at the calls `C`. -/
theorem FuncSim.trans_at {cx : H.Ctx} {I : Ethereum.ExecutionEnv} {C : CallRel (HLang cx I)} {f'' f' f : HFunc}
    {E : (HLang cx I).Env → (HLang cx I).Env → Prop}
    (h₁ : FuncSim (HLang cx I) (Rel.eqWith _ E) f'' f') (h₂ : FuncSimAt (HLang cx I) (Rel.eq _) C f' f) :
    FuncSimAt (HLang cx I) (Rel.eq _) C f'' f := by
  intro C' hC ρ args' args st' st o' ha hs h
  obtain rfl := Rel.eqWith_vals ha
  obtain rfl : st' = st := hs
  obtain ⟨o₁, h₁', hr₁⟩ := h₁ C' C' (CallLe.refl_eqWith C') ρ args' args' st' st' o' (Rel.forall₂_eq _) rfl h
  obtain ⟨o, ho, hr⟩ := h₂ C' hC ρ args' args' st' st' o₁ (Rel.forall₂_eq _) rfl h₁'
  refine ⟨o, ho, Rel.eqWith_ref.2 ?_⟩
  rcases Rel.eqWith_ref.1 hr with hx | rfl
  · exact .inl hx
  · rcases Rel.eqWith_ref.1 hr₁ with ⟨x, rfl, hx⟩ | rfl
    · exact .inl ⟨x, rfl, hx⟩
    · exact .inr rfl

/-- A full site: the caller after it refines the caller before it, for arbitrary valid dominator trees `Tf`, `Tg`. -/
theorem full_funcSimAtW {S : HSection} {f g f' : HFunc} {Tf Tg : Steps.DomTree} {s : InlineSite}
    (hg : S.module.func? s.callee = some g) (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true)
    (hc : full S.module.structs f g s = .ok f') (I : Ethereum.ExecutionEnv) :
    FuncSimAt (HLang S.ctx I) (Rel.eq _) (ExecFunc (HLang S.ctx I) S.module.func?) f' f := by
  obtain ⟨R, hok, hn, -, -, -, hcases⟩ := full_rawW hpf hpg hc
  have hgP : S.module.func? R.n = some g := by
    rw [show R.n = s.callee from beq_iff_eq.mp ((nameEq_eq _ _) ▸ hn)]
    exact hg
  have hraw : FuncSimAt (HLang S.ctx I) (Rel.eq _) (ExecFunc (HLang S.ctx I) S.module.func?) (fraw f R) f :=
    raw_funcSimAtW (cx := S.ctx) hok hgP
  rcases hcases with ⟨-, -, rfl⟩ | ⟨-, D, hD, rfl⟩
  · exact hraw
  · obtain ⟨keep, heq, hdrop⟩ := deleteBlocks_eq (R.blocks f) D
    have hdel := delete_funcSim (cx := S.ctx) (I := I) hdrop (f := fraw f R) hD
    rw [heq]
    exact FuncSim.trans_at hdel hraw

/-- A full site: the caller after it refines the caller before it, the input's calls answered by the module the
    callee is found in (so the call of the callee is answered by the callee's body). -/
theorem full_funcSimAt {S : HSection} {f g f' : HFunc} {s : InlineSite}
    (hg : S.module.func? s.callee = some g) (hpf : hPre f = true) (hpg : hPre g = true)
    (hc : full S.module.structs f g s = .ok f') (I : Ethereum.ExecutionEnv) :
    FuncSimAt (HLang S.ctx I) (Rel.eq _) (ExecFunc (HLang S.ctx I) S.module.func?) f' f :=
  full_funcSimAtW hg hpf hpg hc I

/-- The caller after a full site keeps its name and parameters (for any valid dominator trees). -/
theorem full_nameW {structs : List (String × List Ty)} {f g f' : HFunc} {Tf Tg : Steps.DomTree} {s : InlineSite}
    (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true) (hc : full structs f g s = .ok f') :
    f'.name = f.name := by
  obtain ⟨R, -, -, -, -, -, hcases⟩ := full_rawW hpf hpg hc
  rcases hcases with ⟨-, -, rfl⟩ | ⟨-, D, -, rfl⟩ <;> rfl

/-- The caller after a full site keeps its name and parameters. -/
theorem full_name {structs : List (String × List Ty)} {f g f' : HFunc} {s : InlineSite} (hpf : hPre f = true)
    (hpg : hPre g = true) (hc : full structs f g s = .ok f') : f'.name = f.name :=
  full_nameW hpf hpg hc

/-! ## The simple shapes -/

theorem fullOf_callee (f g : HFunc) (s : InlineSite) : (fullOf f g s).callee = s.callee := by
  unfold fullOf
  split
  · split <;> rfl
  · rfl

/-- An accepted merge keeps the function's name. -/
theorem checkMergeH_name {f f' : HFunc} (h : checkMergeH f f' = true) : f'.name = f.name := by
  unfold checkMergeH checkMerge at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1

/-- `simpleSideOk` implies `full` succeeds on `fullOf f g s`. -/
theorem simpleSideOk_full {structs : List (String × List Ty)} {f g : HFunc} {s : InlineSite}
    (hs : simpleSideOk structs f g s = .ok ()) :
    ∃ fF, full structs f g (fullOf f g s) = .ok fF := by
  unfold simpleSideOk at hs
  obtain ⟨⟨b, pre, rs, args, post⟩, hcall, hs⟩ := bind_ok hs
  cases hgb : g.blocks with
  | nil => rw [hgb] at hs; cases hs
  | cons B rest =>
    cases rest with
    | cons _ _ => rw [hgb] at hs; cases hs
    | nil =>
      rw [hgb] at hs
      simp only at hs
      by_cases hlen : (args.length == g.params.length) = true
      swap; · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
      simp only [hlen, ↓reduceIte] at hs
      cases hargs : (args.zip g.params).find? (fun x => !argOkF structs f x.1 x.2.2) with
      | some _ => rw [hargs] at hs; cases hs
      | none =>
      rw [hargs] at hs; simp only at hs
      set nv := nextValFast f
      by_cases hvf : runsFresh nv s.values = true
      swap; · simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
      simp only [hvf, ↓reduceIte] at hs
      set nb := nextBlockFast f
      have hcallF : callAt f (fullOf f g s) = .ok ⟨b, pre, rs, args, post⟩ := by
        have hfeq : (fullOf f g s).block = s.block ∧ (fullOf f g s).index = s.index ∧
            (fullOf f g s).callee = s.callee := by
          simp only [fullOf, hgb]; cases B.term with
          | base t => cases t <;> exact ⟨rfl, rfl, rfl⟩
          | _ => exact ⟨rfl, rfl, rfl⟩
        unfold callAt at hcall ⊢
        rw [hfeq.1, hfeq.2.1, hfeq.2.2]
        exact hcall
      have hrf_b : runsFresh nb [⟨B.id, nb, 1⟩] = true := by simp [runsFresh]
      have hrd_b : runsSrcDisjoint [⟨B.id, nb, 1⟩] = true := by simp [runsSrcDisjoint]
      have hrm_b : runMap [⟨B.id, nb, 1⟩] B.id = some nb := by simp [runMap]
      have hrp_b : runPairs [⟨B.id, nb, 1⟩] = [(B.id, nb)] := by simp [runPairs]
      have hgb_B : g.block? B.id = some B := by simp [HFunc.block?, hgb]
      by_cases hret : ∃ os, B.term = .base (.ret os)
      · obtain ⟨os, htm⟩ := hret
        rw [htm] at hs; simp only at hs
        by_cases hcok : copyOk g.params s.values [⟨B.id, nb, 1⟩] (some (nb + 1)) [B.id] B = true
        swap; · simp only [hcok, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
        simp only [hcok, ↓reduceIte] at hs
        by_cases hrl : (s.results.length == rs.length) = true
        swap; · simp only [hrl, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
        simp only [hrl, ↓reduceIte] at hs
        by_cases hol : (os.length == rs.length) = true
        swap; · simp only [hol, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
        simp only [hol, ↓reduceIte] at hs
        split at hs
        · cases hs
        next hbad_ne =>
        have hbad : ((os.zip rs).zip s.results).findSome? _ = none :=
          Option.eq_none_iff_forall_ne_some.mpr hbad_ne
        cases hs10 : b.term.succs.find? (fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false) with
        | some _ => rw [hs10] at hs; cases hs
        | none =>
        have hfof : fullOf f g s = { s with shape := .full, blocks := [⟨B.id, nb, 1⟩], cont := some (nb + 1), returns := [B.id] } := by
          unfold fullOf; rw [hgb]; simp only [htm, nb]
        have hcf : (decide (nb ≤ nb + 1) && !inDst [⟨B.id, nb, 1⟩] (nb + 1)) = true := by simp [inDst]
        have hbind_ok : ∀ {α β : Type} {a : α} {k : α → Except String β}, (Except.ok a >>= k) = k a := fun {_ _ _ _} => rfl
        have hmapE_sb : ∀ {α β γ : Type} {a : α} {b : β} {fn : α → Except String β} {k : List β → Except String γ},
            fn a = .ok b → (mapE [a] fn >>= k) = k [b] := by
          intro α β γ a b fn k h; simp [mapE, h, Pure.pure, Except.pure, Bind.bind, Except.bind]
        cases hF : full structs f g (fullOf f g s) with
        | ok fF => exact ⟨fF, rfl⟩
        | error err =>
          exfalso
          unfold full at hF
          rw [hcallF, hbind_ok] at hF
          rw [hgb] at hF; simp only [List.head?_cons] at hF
          rw [if_pos hlen, hargs] at hF; simp only [hfof, Option.getD_some] at hF
          rw [if_pos hvf, if_pos hrf_b, if_pos hrd_b, if_pos hcf, hrm_b] at hF
          simp only [hrp_b] at hF
          rw [hmapE_sb (b := copyBlock (sigma g.params args s.values) (fun x => (runMap s.values x).getD x)
              (fun x => (runMap [⟨B.id, nb, 1⟩] x).getD x) (nb + 1) nb B) (by simp [hgb_B, hcok]; rfl)] at hF
          simp only [hrl, ↓reduceIte] at hF
          rw [hmapE_sb (b := (B.id, os)) (by simp [hgb_B, htm, hol, hrm_b]; rfl)] at hF
          rw [show nv = nextValFast f from rfl] at hbad
          simp only [hbad] at hF
          rw [pure_bind] at hF
          rw [hs10] at hF
          simp only [Option.isSome_some, ↓reduceIte] at hF
          rw [pure_bind] at hF
          cases hF
      · have hbind_ok : ∀ {α β : Type} {a : α} {k : α → Except String β}, (Except.ok a >>= k) = k a := fun {_ _ _ _} => rfl
        have hmapE_sb : ∀ {α β γ : Type} {a : α} {b : β} {fn : α → Except String β} {k : List β → Except String γ},
            fn a = .ok b → (mapE [a] fn >>= k) = k [b] := by
          intro α β γ a b fn k h; simp [mapE, h, Pure.pure, Except.pure, Bind.bind, Except.bind]
        have hnr : ∀ os, B.term ≠ .base (.ret os) := fun os h => hret ⟨os, h⟩
        have hmatch_cont : (match B.term with | .base (.ret _) => (some (nb + 1), [B.id]) | _ => (none, [])) = (none, []) := by
          cases htm : B.term with
          | base t => cases t with | ret os => exact absurd htm (hnr os) | _ => rfl
          | _ => rfl
        have hmatch_full : fullOf f g s = { s with shape := .full, blocks := [⟨B.id, nb, 1⟩], cont := none, returns := [] } := by
          unfold fullOf; rw [hgb]; dsimp only [nb]
          cases htm : B.term with
          | base t => cases t with | ret os => exact absurd htm (hnr os) | _ => rfl
          | _ => rfl
        have hmatch_hs : copyOk g.params s.values [⟨B.id, nb, 1⟩] none [] B = true ∧
            s.results.isEmpty = true ∧ b.term.succs.isEmpty = true ∧ nb < 4294967295 ∧
            b.term.succs.find? (fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false) = none := by
          simp only [hmatch_cont] at hs
          by_cases hcok : copyOk g.params s.values [⟨B.id, nb, 1⟩] none [] B = true
          swap; · simp only [hcok, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
          simp only [hcok, ↓reduceIte] at hs
          have hstep : (do
              unless s.results.isEmpty do throw "a callee that never returns has returns or results"
              unless b.term.succs.isEmpty do throw s!"block{b.id} has a successor"
              unless nb < 4294967295 do throw "block id overflow"
              if let some x := b.term.succs.find? fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false then
                throw s!"block{x} has a trivial phi"
              pure () : Except String Unit) = .ok () := by
            cases htm : B.term with
            | base t => cases t with | ret os => exact absurd htm (hnr os) | _ => exact hs
            | _ => exact hs
          by_cases hre : s.results.isEmpty = true
          swap; · simp only [hre, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          simp only [hre, ↓reduceIte] at hstep
          by_cases hbs : b.term.succs.isEmpty = true
          swap; · simp only [hbs, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          simp only [hbs, ↓reduceIte] at hstep
          by_cases hnb : nb < 4294967295
          swap; · simp only [hnb, ↓reduceIte] at hstep; cases hstep
          simp only [hnb, ↓reduceIte] at hstep
          cases hs10 : b.term.succs.find? (fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false) with
          | some _ => rw [hs10] at hstep; cases hstep
          | none => exact ⟨hcok, hre, hbs, hnb, rfl⟩
        obtain ⟨hcok, hre, hbs, hnb, hs10⟩ := hmatch_hs
        have hhead : f.blocks.head?.any (·.id == 4294967295) = false := by
          cases hh : f.blocks.head? with
          | none => rfl
          | some e =>
            have hlt : e.id < nextBlock f := lt_nextBlock (id_mem_blockLabels (List.mem_of_head? hh))
            rw [← nextBlockFast_eq] at hlt
            simp only [Option.any_some, beq_eq_false_iff_ne]
            omega
        have hcf : (decide (nb ≤ 4294967295) && !inDst [⟨B.id, nb, 1⟩] 4294967295) = true := by
          simp only [inDst, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨by omega, .inr (by omega)⟩
        cases hF : full structs f g (fullOf f g s) with
        | ok fF => exact ⟨fF, rfl⟩
        | error err =>
          exfalso
          unfold full at hF
          rw [hcallF, hbind_ok] at hF
          rw [hgb] at hF; simp only [List.head?_cons] at hF
          rw [if_pos hlen, hargs] at hF; simp only [hmatch_full, Option.getD_none] at hF
          rw [if_pos hvf, if_pos hrf_b, if_pos hrd_b, if_pos hcf, hrm_b] at hF
          simp only [hrp_b] at hF
          rw [hmapE_sb (b := copyBlock (sigma g.params args s.values) (fun x => (runMap s.values x).getD x)
              (fun x => (runMap [⟨B.id, nb, 1⟩] x).getD x) 4294967295 nb B) (by simp [hgb_B, hcok]; rfl)] at hF
          simp only [List.isEmpty_nil, hre, Bool.and_self, ↓reduceIte] at hF
          rw [pure_bind] at hF
          rw [hs10] at hF
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hF
          rw [if_pos hbs] at hF
          rw [if_neg (by simp [hhead])] at hF
          rw [pure_bind] at hF
          cases hF

private theorem list_map_id_on {α : Type} {f : α → α} : ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h x (List.mem_cons_self ..), list_map_id_on fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

private theorem inst_mapOps_id_on {f : Operand → Operand} (i : Inst)
    (h : ∀ o ∈ i.args, f o = o) : i.mapOps f = i := by
  cases i <;> simp only [Inst.mapOps, Inst.args, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  all_goals first
    | rfl
    | (congr 1; exact h _ rfl)
    | (congr 1; exact h _ (Or.inl rfl); exact h _ (Or.inr rfl))
    | (congr 1; exact h _ (Or.inl rfl); exact h _ (Or.inr (Or.inl rfl)); exact h _ (Or.inr (Or.inr rfl)))
    | (congr 1; exact list_map_id_on fun x hx => h x hx)

private theorem hinst_mapOps_id_on {f : Operand → Operand} (i : HInst)
    (h : ∀ o ∈ i.ops, f o = o) : i.mapOps f = i := by
  cases i with
  | base bi => exact congrArg HInst.base (inst_mapOps_id_on bi h)
  | gep ty b idxs =>
    simp only [HInst.mapOps]
    congr 1
    · exact h b (List.mem_cons_self ..)
    · exact list_map_id_on fun x hx => h x (List.mem_cons_of_mem _ hx)
  | objProj ty b idxs =>
    simp only [HInst.mapOps]
    congr 1
    · exact h b (List.mem_cons_self ..)
    · exact list_map_id_on fun x hx => h x (List.mem_cons_of_mem _ hx)
  | constProj ty b idxs =>
    simp only [HInst.mapOps]
    congr 1
    · exact h b (List.mem_cons_self ..)
    · exact list_map_id_on fun x hx => h x (List.mem_cons_of_mem _ hx)
  | aggMake ty as =>
    simp only [HInst.mapOps]; congr 1
    refine list_map_id_on fun a ha => ?_
    cases a with
    | zero _ => rfl
    | op o =>
      simp only [AggArg.mapOp]
      exact congrArg AggArg.op (h o (List.mem_filterMap.mpr ⟨.op o, ha, rfl⟩))
  | enumMake n v as =>
    simp only [HInst.mapOps]; congr 1
    refine list_map_id_on fun a ha => ?_
    cases a with
    | zero _ => rfl
    | op o =>
      simp only [AggArg.mapOp]
      exact congrArg AggArg.op (h o (List.mem_filterMap.mpr ⟨.op o, ha, rfl⟩))
  | _ =>
    simp only [HInst.mapOps, HInst.ops, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    all_goals first
      | rfl
      | (congr 1; exact h _ rfl)
      | (congr 1; exact h _ (Or.inl rfl); exact h _ (Or.inr rfl))

private theorem hterm_mapOps_id_on {f : Operand → Operand} (t : HTerm)
    (h : ∀ o ∈ t.ops, f o = o) : t.mapOps f = t := by
  cases t with
  | base bt =>
    simp only [HTerm.mapOps]; congr 1
    cases bt with
    | brTable s d cs =>
      simp only [Term.mapOps]; congr 1
      · exact h s (List.mem_cons_self ..)
      · refine list_map_id_on fun p hp => ?_
        rcases p with ⟨v, tg⟩
        simp only [Prod.mk.injEq, and_true]
        exact h v (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(v, tg), hp, rfl⟩))
    | ret os =>
      simp only [Term.mapOps]; congr 1
      exact list_map_id_on fun x hx => h x hx
    | _ =>
      simp only [Term.mapOps, HTerm.ops, Term.args, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      all_goals first
        | rfl
        | (congr 1; exact h _ rfl)
        | (congr 1; exact h _ (Or.inl rfl); exact h _ (Or.inr rfl))
  | _ =>
    simp only [HTerm.mapOps, HTerm.ops, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    all_goals first
      | rfl
      | (congr 1; exact h _ rfl)
      | (congr 1; exact h _ (Or.inl rfl); exact h _ (Or.inr rfl))

private theorem inst_ops_mapOps (σ : Operand → Operand) (i : Inst) :
    (i.mapOps σ).args = i.args.map σ := by
  cases i <;> simp [Inst.mapOps, Inst.args]

private theorem hinst_ops_mapOps (σ : Operand → Operand) (i : HInst) :
    (i.mapOps σ).ops = i.ops.map σ := by
  cases i with
  | base bi => exact inst_ops_mapOps σ bi
  | aggMake _ as =>
    simp only [HInst.mapOps, HInst.ops]
    induction as with
    | nil => rfl
    | cons a rest ih => cases a <;> simp [AggArg.mapOp, AggArg.operand?, List.filterMap_cons, ih]
  | enumMake _ _ as =>
    simp only [HInst.mapOps, HInst.ops]
    induction as with
    | nil => rfl
    | cons a rest ih => cases a <;> simp [AggArg.mapOp, AggArg.operand?, List.filterMap_cons, ih]
  | _ => simp [HInst.mapOps, HInst.ops]

private theorem hterm_ops_mapOps (σ : Operand → Operand) (t : HTerm) :
    (t.mapOps σ).ops = t.ops.map σ := by
  cases t with
  | base bt =>
    cases bt with
    | brTable s d cs =>
      simp only [HTerm.mapOps, HTerm.ops, Term.mapOps, Term.args, List.map_cons, List.map_map, Function.comp_def]
    | _ => simp [HTerm.mapOps, HTerm.ops, Term.mapOps, Term.args]
  | _ => simp [HTerm.mapOps, HTerm.ops]

private theorem hterm_relabel_empty_succs (β : Nat → Nat) (t : HTerm) (h : t.succs = []) :
    t.relabel β = t := by
  cases t with
  | base bt =>
    cases bt with
    | jump _ => simp [HTerm.succs, Term.succs] at h
    | br _ _ _ => simp [HTerm.succs, Term.succs] at h
    | brTable s d cs =>
      cases d with
      | some _ => simp [HTerm.succs, Term.succs] at h
      | none =>
        cases cs with
        | nil => rfl
        | cons _ _ => simp [HTerm.succs, Term.succs] at h
    | _ => rfl
  | _ => rfl

private theorem subst_not_mem {rs : List (Nat × Ty)} {res : List Operand} {o : Operand}
    (h : ∀ x ∈ o.ids, x ∉ rs.map (·.1)) : subst rs res o = o := by
  cases o with
  | imm _ _ => rfl
  | var x =>
    have hx : x ∉ rs.map (·.1) := h x (List.mem_singleton_self x)
    have hnone : (rs.zip res).find? (·.1.1 == x) = none := by
      refine List.find?_eq_none.mpr fun p hp => ?_
      simp only [beq_iff_eq]
      intro heq
      exact hx (heq ▸ List.mem_map_of_mem (List.of_mem_zip hp).1)
    simp only [subst, hnone]

private theorem enter_empty_phis {cx : H.Ctx} {I : Ethereum.ExecutionEnv} {env : (HLang cx I).Env}
    {prev : Option Nat} {B : HBlock} (h : B.phis = []) :
    (HLang cx I).enter env prev B = some env := by
  change ((B.phis.mapM _ >>= fun vals => H.bindVals cx.structs env (B.phis.map _) vals)) = some env
  rw [h]
  simp [H.bindVals]

private theorem inc_retarget_mapPhi {sub : Operand → Operand} {bId c p₀ : Nat} {φ : Phi}
    (hinc : ∀ q ∈ φ.incoming, q.2 ≠ c) (hp₀ : p₀ ≠ c) :
    Steps.inc (mapPhi sub (retarget bId c φ)) (if p₀ == bId then c else p₀) =
      Steps.inc (mapPhi sub φ) p₀ := by
  unfold Steps.inc mapPhi retarget
  simp only [List.map_map, Function.comp_def]
  have go : ∀ l : List (Operand × Nat), (∀ q ∈ l, q.2 ≠ c) →
      ((l.map fun q => (sub q.1, if q.2 == bId then c else q.2)).find?
          (·.2 == if p₀ == bId then c else p₀)).map (·.1) =
        ((l.map fun q => (sub q.1, q.2)).find? (·.2 == p₀)).map (·.1) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons q rest ih =>
      intro hl
      have hqc := hl q (List.mem_cons_self ..)
      simp only [List.map_cons]
      have hcond : ((if q.2 == bId then c else q.2) == (if p₀ == bId then c else p₀)) = (q.2 == p₀) := by
        by_cases h1 : q.2 = bId <;> by_cases h2 : p₀ = bId
        · simp [h1, h2]
        · simp [h1, h2, Ne.symm h2, Ne.symm hp₀]
        · simp [h1, h2, hqc]
        · simp [h1, h2]
      by_cases hqp : (q.2 == p₀) = true
      · rw [List.find?_cons_of_pos (a := (sub q.1, if q.2 == bId then c else q.2)) (by rw [hcond]; exact hqp),
            List.find?_cons_of_pos (a := (sub q.1, q.2)) hqp]
        rfl
      · rw [List.find?_cons_of_neg (a := (sub q.1, if q.2 == bId then c else q.2)) (by rw [hcond]; exact hqp),
            List.find?_cons_of_neg (a := (sub q.1, q.2)) hqp]
        exact ih fun q' hq' => hl q' (List.mem_cons_of_mem _ hq')
  exact go φ.incoming hinc

private theorem cfgOk_parts {F : Func} (h : F.cfgOk = true) :
    ∃ e, F.blocks.head? = some e ∧ e.phis = [] ∧ (F.blocks.map (·.id)).Nodup := by
  unfold Func.cfgOk at h
  cases he : F.blocks.head? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    exact ⟨e, rfl, h.1.1, Steps.distinct_nodup h.1.2⟩

/-- When a terminator has no successors and is not a `ret`, `copyTerm` reduces to `HTerm.mapOps`. -/
private theorem copyTerm_of_empty_succs {σ : Operand → Operand} {β : Nat → Nat} {c : Nat} {t : HTerm}
    (hBs : t.succs = []) (hBnr : ∀ os, t ≠ .base (.ret os)) :
    copyTerm σ β c t = t.mapOps σ := by
  have hrelabel : ∀ t' : HTerm, t'.succs = [] → t'.relabel β = t' := by
    intro t' hs
    cases t' with
    | base t' =>
      cases t' with
      | jump d => simp [HTerm.succs, Term.succs] at hs
      | br _ _ _ => simp [HTerm.succs, Term.succs] at hs
      | brTable _ d cs =>
        cases d with
        | some _ => simp [HTerm.succs, Term.succs] at hs
        | none =>
          cases cs with
          | nil => rfl
          | cons _ _ => simp [HTerm.succs, Term.succs] at hs
      | _ => rfl
    | _ => rfl
  have hsuccs_map : ∀ t' : HTerm, (t'.mapOps σ).succs = t'.succs := by
    intro t'; cases t' with
    | base t' => cases t' <;> simp [HTerm.mapOps, Term.mapOps, HTerm.succs, Term.succs]
    | _ => rfl
  cases htm : t with
  | base t' =>
    cases t' with
    | ret os => exact absurd htm (hBnr os)
    | _ =>
      simp only [copyTerm]
      exact hrelabel _ (by rw [hsuccs_map, ← htm]; exact hBs)
  | _ =>
    simp only [copyTerm]
    exact hrelabel _ (by rw [hsuccs_map, ← htm]; exact hBs)

/-- Unpack `simple f g s = .ok fT` into the call site, single callee block, and either the return
    shape (`remove`/`splice`) or the exit shape (`spliceTerm`). -/
private theorem simple_cases {f g fT : HFunc} {s : InlineSite} (hs : simple f g s = .ok fT) :
    ∃ (b B : HBlock) (pre post : List HStmt) (rs : List (Nat × Ty)) (n : String) (args : List Operand),
      callAt f s = .ok ⟨b, pre, rs, args, post⟩ ∧
      f.block? s.block = some b ∧ b.body = pre ++ ⟨rs, .base (.call n args)⟩ :: post ∧ g.blocks = [B] ∧
      let σ := sigma g.params args s.values
      let sub := subst rs s.results
      let body := B.body.map (copyStmt σ (nu s.values))
      ((∃ os, B.term = .base (.ret os) ∧
          fT = { f with blocks := f.blocks.map fun X =>
            let X := if X.id == b.id then ⟨b.id, b.phis, pre ++ body ++ post, b.term⟩ else X
            ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ }) ∨
        (B.term.succs = [] ∧ (∀ os, B.term ≠ .base (.ret os)) ∧ b.term.succs = [] ∧
          fT = { f with blocks := f.blocks.map fun X =>
            let X := if X.id == b.id then ⟨b.id, b.phis, pre ++ body, B.term.mapOps σ⟩ else X
            ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ })) := by
  unfold simple at hs
  obtain ⟨⟨b, pre, rs, args, post⟩, hcall, hs⟩ := bind_ok hs
  obtain ⟨n, -, hbl, hbody⟩ := callAt_ok hcall
  cases hgb : g.blocks with
  | nil => rw [hgb] at hs; cases hs
  | cons B rest =>
    cases rest with
    | cons _ _ => rw [hgb] at hs; cases hs
    | nil =>
      rw [hgb] at hs; simp only at hs
      refine ⟨b, B, pre, post, rs, n, args, hcall, hbl, hbody, rfl, ?_⟩
      cases hsh : s.shape with
      | full => rw [hsh] at hs; cases hs
      | remove =>
        rw [hsh] at hs
        cases htm : B.term with
        | base t =>
          cases t with
          | ret os =>
            rw [htm] at hs; simp only at hs
            by_cases hempty : B.body.isEmpty = true
            swap; · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
            simp only [hempty, ↓reduceIte] at hs
            obtain ⟨_, hb', hfT⟩ := bind_ok hs; cases hb'
            have hbody_nil : B.body.map (copyStmt (sigma g.params args s.values) (nu s.values)) = [] := by
              simp [List.isEmpty_iff.mp hempty]
            refine .inl ⟨os, rfl, ?_⟩
            rw [← simple_blocks_eq]
            by_cases hrs : rs.isEmpty = true <;> simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hfT ⊢ <;> cases hfT <;> simp [hbody_nil]
          | _ => rw [htm] at hs; cases hs
        | _ => rw [htm] at hs; cases hs
      | splice =>
        rw [hsh] at hs
        cases htm : B.term with
        | base t =>
          cases t with
          | ret os =>
            rw [htm] at hs; simp only at hs
            obtain ⟨_, hb', hfT⟩ := bind_ok hs; cases hb'
            refine .inl ⟨os, rfl, ?_⟩
            rw [← simple_blocks_eq]
            by_cases hrs : rs.isEmpty = true <;> simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hfT ⊢ <;> cases hfT <;> rfl
          | _ => rw [htm] at hs; cases hs
        | _ => rw [htm] at hs; cases hs
      | spliceTerm =>
        rw [hsh] at hs; simp only at hs
        split at hs
        · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
        · rename_i hBnr
          simp only [Bool.not_false, Bool.and_true] at hs
          by_cases h1 : B.term.succs.isEmpty = true
          swap; · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
          simp only [h1, ↓reduceIte] at hs
          by_cases h2 : b.term.succs.isEmpty = true
          swap; · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
          simp only [h2, ↓reduceIte] at hs
          obtain ⟨_, hb', hfT⟩ := bind_ok hs; cases hb'
          refine .inr ⟨List.isEmpty_iff.mp h1, fun os hos => hBnr os hos, List.isEmpty_iff.mp h2, ?_⟩
          rw [← simple_blocks_eq]
          by_cases hrs : rs.isEmpty = true <;> simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hfT ⊢ <;> cases hfT <;> rfl

/-- Unpack `full structs f g (fullOf f g s) = .ok fF` for a single-block returning callee. -/
private theorem full_simple_ret {structs : List (String × List Ty)} {f g fF : HFunc} {s : InlineSite}
    {b B : HBlock} {pre post : List HStmt} {rs : List (Nat × Ty)} {args : List Operand} {os : List Operand}
    (hcall : callAt f s = .ok ⟨b, pre, rs, args, post⟩) (hgb : g.blocks = [B]) (htm : B.term = .base (.ret os))
    (hF : full structs f g (fullOf f g s) = .ok fF) :
    let σ := sigma g.params args s.values
    let ν := nu s.values
    let sub := subst rs s.results
    let nb := nextBlock f
    let c := (fullOf f g s).cont.getD 4294967295
    let β : Nat → Nat := fun x => (runMap [⟨B.id, nb, 1⟩] x).getD x
    let cp := copyBlock σ ν β c nb B
    let bF : HBlock := ⟨b.id, b.phis, pre, .base (.jump nb)⟩
    let fix := fixBlock sub b.id c b.term.succs
    args.length = g.params.length ∧ runsFresh (nextVal f) s.values = true ∧
    nb ≤ c ∧ c ≠ nb ∧
    copyOk g.params s.values [⟨B.id, nb, 1⟩] (fullOf f g s).cont (fullOf f g s).returns B = true ∧
    fF = { f with blocks := f.blocks.flatMap fun X =>
      if X.id == b.id then fix bF :: [cp, ⟨c, [], post.map (HStmt.mapOps sub), b.term.mapOps sub⟩] else [fix X] } := by
  have hfull : fullOf f g s =
      { s with shape := .full, blocks := [⟨B.id, nextBlock f, 1⟩], cont := some (nextBlock f + 1), returns := [B.id] } := by
    simp only [fullOf_eq_nextBlock, hgb, htm]
  have hcallF : callAt f (fullOf f g s) = .ok ⟨b, pre, rs, args, post⟩ := by
    unfold callAt at hcall ⊢; rw [hfull]; exact hcall
  unfold full at hF
  simp only [nextValFast_eq, nextBlockFast_eq, argOkF_eq, fixBlockF_eq] at hF
  obtain ⟨cF, hcallF', hF⟩ := bind_ok hF
  rw [hcallF] at hcallF'; cases hcallF'
  simp only [hgb, List.head?_cons] at hF
  rw [hfull] at hF ⊢
  simp only [Option.getD_some, Option.isSome_some, ↓reduceIte] at hF ⊢
  set nb := nextBlock f
  by_cases hlen : (args.length == g.params.length) = true
  swap; · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
  simp only [hlen, ↓reduceIte] at hF
  cases hargs : (args.zip g.params).find? (fun x => !argOk structs f.decls x.1 x.2.2) with
  | some _ => rw [hargs] at hF; cases hF
  | none =>
  rw [hargs] at hF; simp only at hF
  by_cases hvf : runsFresh (nextVal f) s.values = true
  swap; · simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
  simp only [hvf, ↓reduceIte] at hF
  have hrf_b : runsFresh nb [⟨B.id, nb, 1⟩] = true := by simp [runsFresh]
  have hrd_b : runsSrcDisjoint [⟨B.id, nb, 1⟩] = true := by simp [runsSrcDisjoint]
  have hrm_b : runMap [⟨B.id, nb, 1⟩] B.id = some nb := by simp [runMap]
  have hrp_b : runPairs [⟨B.id, nb, 1⟩] = [(B.id, nb)] := by simp [runPairs]
  have hgb_B : g.block? B.id = some B := by simp [HFunc.block?, hgb]
  have hcf : (decide (nb ≤ nb + 1) && !inDst [⟨B.id, nb, 1⟩] (nb + 1)) = true := by
    simp [inDst]
  simp only [hrf_b, hrd_b, hcf, ↓reduceIte, hrm_b] at hF
  obtain ⟨copies, hcopies, hF⟩ := bind_ok hF
  have hcps := copies_ok hcopies
  rw [hrp_b] at hcps
  rcases hcps with _ | ⟨⟨blk', hgb', hcok, hcp_eq⟩, hnil⟩
  cases hnil
  rw [hgb_B] at hgb'; cases hgb'
  rw [hcp_eq] at hF
  by_cases hrl : (s.results.length == rs.length) = true
  swap; · simp only [hrl, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
  simp only [hrl, ↓reduceIte] at hF
  obtain ⟨rets, hrets, hF⟩ := bind_ok hF
  have hrs := (mapE_ok hrets).imp fun R q hq => ret_ok hq
  rcases hrs with _ | ⟨⟨_, -, -⟩, hnil⟩
  cases hnil
  simp only at hF
  split at hF
  · cases hF
  · rw [pure_bind] at hF
    cases hs10 : b.term.succs.find? (fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false) with
    | some _ => rw [hs10] at hF; cases hF
    | none =>
    rw [hs10] at hF; simp only at hF
    rw [pure_bind] at hF
    have hfF_eq := (Except.ok.inj hF).symm
    have hC_eq : (⟨nb + 1, [], if rs.isEmpty then post else post.map (HStmt.mapOps (subst rs s.results)),
        if rs.isEmpty then b.term else b.term.mapOps (subst rs s.results)⟩ : HBlock) =
        ⟨nb + 1, [], post.map (HStmt.mapOps (subst rs s.results)), b.term.mapOps (subst rs s.results)⟩ := by
      cases rs with
      | nil => simp [subst_nil_eq, hstmt_mapOps_id_fn, hterm_mapOps_id']
      | cons _ _ => rfl
    refine ⟨beq_iff_eq.mp hlen, hvf, by omega, by omega, hcok, ?_⟩
    rw [hfF_eq]
    simp only [HFunc.mk.injEq, true_and, List.cons_append, List.nil_append]
    rw [hC_eq]

/-- Unpack `full structs f g (fullOf f g s) = .ok fF` for a single-block exiting callee. -/
private theorem full_simple_exit {structs : List (String × List Ty)} {f g fF : HFunc} {s : InlineSite}
    {b B : HBlock} {pre post : List HStmt} {rs : List (Nat × Ty)} {args : List Operand}
    (hcall : callAt f s = .ok ⟨b, pre, rs, args, post⟩) (hgb : g.blocks = [B])
    (hBnr : ∀ os, B.term ≠ .base (.ret os)) (hbs : b.term.succs = [])
    (hF : full structs f g (fullOf f g s) = .ok fF) :
    let σ := sigma g.params args s.values
    let ν := nu s.values
    let sub := subst rs s.results
    let nb := nextBlock f
    let c := (fullOf f g s).cont.getD 4294967295
    let β : Nat → Nat := fun x => (runMap [⟨B.id, nb, 1⟩] x).getD x
    let cp := copyBlock σ ν β c nb B
    let bF : HBlock := ⟨b.id, b.phis, pre, .base (.jump nb)⟩
    let fix := fixBlock sub b.id c b.term.succs
    args.length = g.params.length ∧ runsFresh (nextVal f) s.values = true ∧
    nb ≤ c ∧ c ≠ nb ∧
    copyOk g.params s.values [⟨B.id, nb, 1⟩] (fullOf f g s).cont (fullOf f g s).returns B = true ∧
    fF = { f with blocks := f.blocks.flatMap fun X =>
      if X.id == b.id then fix bF :: [cp] else [fix X] } := by
  have hfull : fullOf f g s =
      { s with shape := .full, blocks := [⟨B.id, nextBlock f, 1⟩], cont := none, returns := [] } := by
    simp only [fullOf_eq_nextBlock, hgb]
  have hcallF : callAt f (fullOf f g s) = .ok ⟨b, pre, rs, args, post⟩ := by
    unfold callAt at hcall ⊢; rw [hfull]; exact hcall
  unfold full at hF
  simp only [nextValFast_eq, nextBlockFast_eq, argOkF_eq, fixBlockF_eq] at hF
  obtain ⟨cF, hcallF', hF⟩ := bind_ok hF
  rw [hcallF] at hcallF'; cases hcallF'
  simp only [hgb, List.head?_cons] at hF
  rw [hfull] at hF ⊢
  simp only [Option.getD_none] at hF ⊢
  set nb := nextBlock f
  by_cases hlen : (args.length == g.params.length) = true
  swap; · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
  simp only [hlen, ↓reduceIte] at hF
  cases hargs : (args.zip g.params).find? (fun x => !argOk structs f.decls x.1 x.2.2) with
  | some _ => rw [hargs] at hF; cases hF
  | none =>
  rw [hargs] at hF; simp only at hF
  by_cases hvf : runsFresh (nextVal f) s.values = true
  swap; · simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
  simp only [hvf, ↓reduceIte] at hF
  have hrf_b : runsFresh nb [⟨B.id, nb, 1⟩] = true := by simp [runsFresh]
  have hrd_b : runsSrcDisjoint [⟨B.id, nb, 1⟩] = true := by simp [runsSrcDisjoint]
  have hrm_b : runMap [⟨B.id, nb, 1⟩] B.id = some nb := by simp [runMap]
  have hrp_b : runPairs [⟨B.id, nb, 1⟩] = [(B.id, nb)] := by simp [runPairs]
  have hgb_B : g.block? B.id = some B := by simp [HFunc.block?, hgb]
  simp only [hrf_b, hrd_b, ↓reduceIte] at hF
  by_cases hcf : (decide (nb ≤ 4294967295) && !inDst [⟨B.id, nb, 1⟩] 4294967295) = true
  swap; · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
  simp only [hcf, ↓reduceIte, hrm_b] at hF
  have hc_ge : nb ≤ 4294967295 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcf; exact hcf.1
  have hc_ne_nb : (4294967295 : Nat) ≠ nb := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', inDst, List.any_cons, List.any_nil,
      Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hcf
    omega
  obtain ⟨copies, hcopies, hF⟩ := bind_ok hF
  have hcps := copies_ok hcopies
  rw [hrp_b] at hcps
  rcases hcps with _ | ⟨⟨blk', hgb', hcok, hcp_eq⟩, hnil⟩
  cases hnil
  rw [hgb_B] at hgb'; cases hgb'
  rw [hcp_eq] at hF
  simp only [List.isEmpty_nil, Bool.true_and] at hF
  by_cases hre : s.results.isEmpty = true
  swap; · simp only [hre, Bool.false_eq_true, ↓reduceIte] at hF; cases hF
  simp only [hre, ↓reduceIte] at hF
  rw [pure_bind] at hF
  cases hs10 : b.term.succs.find? (fun x => ((f.block? x).map fun S => S.phis.any trivialPhi).getD false) with
  | some _ => rw [hs10] at hF; cases hF
  | none =>
  rw [hs10] at hF
  have hbs_t : b.term.succs.isEmpty = true := List.isEmpty_iff.mpr hbs
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hbs_t] at hF
  split at hF
  · cases hF
  rw [pure_bind] at hF
  have hfF_eq := (Except.ok.inj hF).symm
  exact ⟨beq_iff_eq.mp hlen, hvf, hc_ge, hc_ne_nb, hcok, hfF_eq⟩

/-- Unpack the structure of `simple f g s = .ok fT` and `full structs f g (fullOf f g s) = .ok fF`. -/
private theorem simple_full_shape {structs : List (String × List Ty)} {f g fT fF : HFunc} {s : InlineSite}
    (hs : simple f g s = .ok fT) (hF : full structs f g (fullOf f g s) = .ok fF) :
    ∃ (b B : HBlock) (pre post : List HStmt) (rs : List (Nat × Ty)) (n : String) (args : List Operand) (c : Nat),
      f.block? s.block = some b ∧ b.body = pre ++ ⟨rs, .base (.call n args)⟩ :: post ∧ g.blocks = [B] ∧
      args.length = g.params.length ∧ runsFresh (nextVal f) s.values = true ∧
      nextBlock f ≤ c ∧ c ≠ nextBlock f ∧
      copyOk g.params s.values [⟨B.id, nextBlock f, 1⟩] (fullOf f g s).cont (fullOf f g s).returns B = true ∧
      let σ := sigma g.params args s.values
      let ν := nu s.values
      let sub := subst rs s.results
      let body := B.body.map (copyStmt σ ν)
      let nb := nextBlock f
      let β : Nat → Nat := fun x => (runMap [⟨B.id, nb, 1⟩] x).getD x
      let cp := copyBlock σ ν β c nb B
      let bF : HBlock := ⟨b.id, b.phis, pre, .base (.jump nb)⟩
      let fix := fixBlock sub b.id c b.term.succs
      ((∃ (bT C : HBlock),
          bT = ⟨b.id, b.phis, pre ++ body ++ post, b.term⟩ ∧
          C = ⟨c, [], post.map (HStmt.mapOps sub), b.term.mapOps sub⟩ ∧
          cp.term = .base (.jump c) ∧
          fT = { f with blocks := f.blocks.map fun X =>
            let X := if X.id == b.id then bT else X
            ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ } ∧
          fF = { f with blocks := f.blocks.flatMap fun X =>
            if X.id == b.id then fix bF :: [cp, C] else [fix X] }) ∨
        (∃ (bT : HBlock),
          bT = ⟨b.id, b.phis, pre ++ body, B.term.mapOps σ⟩ ∧
          B.term.succs = [] ∧ b.term.succs = [] ∧
          cp.term = B.term.mapOps σ ∧
          fT = { f with blocks := f.blocks.map fun X =>
            let X := if X.id == b.id then bT else X
            ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩ } ∧
          fF = { f with blocks := f.blocks.flatMap fun X =>
            if X.id == b.id then fix bF :: [cp] else [fix X] })) := by
  obtain ⟨b, B, pre, post, rs, n, args, hcall, hbl, hbody, hgb, hs_cases⟩ := simple_cases hs
  rcases hs_cases with ⟨os, htm, hfT_eq⟩ | ⟨hBs, hBnr, hbs, hfT⟩
  · obtain ⟨harity, hvf, hc_ge, hc_ne_nb, hcok, hfF_eq⟩ := full_simple_ret hcall hgb htm hF
    exact ⟨b, B, pre, post, rs, n, args, (fullOf f g s).cont.getD 4294967295,
      hbl, hbody, hgb, harity, hvf, hc_ge, hc_ne_nb, hcok,
      .inl ⟨_, _, rfl, rfl, by simp [copyBlock, copyTerm, htm], hfT_eq, hfF_eq⟩⟩
  · obtain ⟨harity, hvf, hc_ge, hc_ne_nb, hcok, hfF_eq⟩ := full_simple_exit hcall hgb hBnr hbs hF
    exact ⟨b, B, pre, post, rs, n, args, (fullOf f g s).cont.getD 4294967295,
      hbl, hbody, hgb, harity, hvf, hc_ge, hc_ne_nb, hcok,
      .inr ⟨_, rfl, hBs, hbs, copyTerm_of_empty_succs hBs hBnr, hfT, hfF_eq⟩⟩

/-- For a simple site, `simple f g s` refines `full structs f g (fullOf f g s)` directly
    (replacing the runtime `checkMergeH` check). -/
theorem simple_funcSim_full {cx : H.Ctx} {I : Ethereum.ExecutionEnv} {structs : List (String × List Ty)}
    {f g fT fF : HFunc} {Tf Tg : Steps.DomTree} {s : InlineSite}
    (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true)
    (hs : simple f g s = .ok fT) (hF : full structs f g (fullOf f g s) = .ok fF) :
    FuncSim (HLang cx I) (Rel.eq _) fT fF := by
  obtain ⟨ef, hef, hef_phi, hnd_f⟩ := cfgOk_parts (hPreWith_cfgOk hpf)
  obtain ⟨eg, heg, heg_phi, -⟩ := cfgOk_parts (hPreWith_cfgOk hpg)
  have hvf_dom := hPreWith_valid hpf
  obtain ⟨b, B, pre, post, rs, n, args, c, hbl, hbody, hgb, harity, hvf, hc_ge, hc_ne_nb, hcok, hcases⟩ :=
    simple_full_shape hs hF
  have hbm : b ∈ f.blocks := List.mem_of_find?_eq_some hbl
  have hB_phis : B.phis = [] := by
    rw [skel_blocks, hgb] at heg
    simp only [List.map_cons, List.map_nil, List.head?_cons, Option.some.injEq] at heg
    subst heg
    simpa [H.HBlock.skel] using heg_phi
  let σ := sigma g.params args s.values
  let ν := nu s.values
  let sub := subst rs s.results
  let body := B.body.map (copyStmt σ ν)
  let nb := nextBlock f
  let β : Nat → Nat := fun x => (runMap [⟨B.id, nb, 1⟩] x).getD x
  let cp := copyBlock σ ν β c nb B
  let bF : HBlock := ⟨b.id, b.phis, pre, .base (.jump nb)⟩
  let fix := fixBlock sub b.id c b.term.succs
  -- Helper: when `b.id` is reachable in `Tf`, `sub` fixes every `σ o` for `known g.params s.values o`
  have hsub_sigma : (Tf.reach.find? b.id).isSome = true →
      ∀ o, known g.params s.values o = true → sub (σ o) = σ o := by
    intro hrb o hko
    have hanr := args_not_results hpf hbm hbody hrb
    refine subst_not_mem fun x hx => ?_
    cases hso : σ o with
    | imm _ _ => rw [hso] at hx; simp [Operand.ids] at hx
    | var y =>
      rw [hso] at hx; simp only [Operand.ids, List.mem_singleton] at hx; subst hx
      by_cases hlt : x < nextVal f
      · have hmem := sigma_lt_mem_args harity.symm hvf hko hso hlt
        exact hanr (.var x) hmem x (List.mem_singleton_self x)
      · intro hmem
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmem
        have hrid : r.1 ∈ f.ids := by
          unfold HFunc.ids
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hbm, ?_⟩)
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨rs, .base (.call n args)⟩, ?_, ?_⟩))
          · rw [hbody]; simp
          · exact List.mem_append_left _ (List.mem_map_of_mem hr)
        have := lt_nextVal hrid
        omega
  have hbody_sub : (Tf.reach.find? b.id).isSome = true → body.map (HStmt.mapOps sub) = body := by
    intro hrb
    have hcB := (copyOk_spec hcok).2.1
    simp only [body, List.map_map, Function.comp_def]
    refine List.map_congr_left fun st hst => ?_
    simp only [copyStmt, HStmt.mapOps, HStmt.mk.injEq, true_and]
    refine hinst_mapOps_id_on (st.inst.mapOps σ) fun o ho => ?_
    rw [hinst_ops_mapOps] at ho
    obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.mp ho
    exact hsub_sigma hrb o₀ ((hcB st hst).2 o₀ ho₀)
  have hterm_sub : (Tf.reach.find? b.id).isSome = true → (B.term.mapOps σ).mapOps sub = B.term.mapOps σ := by
    intro hrb
    have hcT := (copyOk_spec hcok).2.2.1
    refine hterm_mapOps_id_on (B.term.mapOps σ) fun o ho => ?_
    rw [hterm_ops_mapOps] at ho
    obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.mp ho
    exact hsub_sigma hrb o₀ (hcT o₀ ho₀)
  -- Now prove `FuncSim (HLang cx I) (Rel.eq _) fT fF` uniformly via `Sim`
  have hnd_ids : (f.blocks.map (·.id)).Nodup := by
    simpa [HFunc.skel, H.HBlock.skel, List.map_map, Function.comp_def] using hnd_f
  have nodup_mem_eq : ∀ {l : List HBlock}, (l.map (·.id)).Nodup → ∀ {X Y : HBlock}, X ∈ l → Y ∈ l → X.id = Y.id → X = Y := by
    intro l
    induction l with
    | nil => intro _ _ _ h; cases h
    | cons Z zs ih =>
      intro hnd X Y hX hY hid
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hX with rfl | hX' <;> rcases List.mem_cons.mp hY with rfl | hY'
      · rfl
      · exact absurd (hid ▸ List.mem_map_of_mem hY') hnd.1
      · exact absurd (hid.symm ▸ List.mem_map_of_mem hX') hnd.1
      · exact ih hnd.2 hX' hY' hid
  have hphi_lt : ∀ X ∈ f.blocks, ∀ φ ∈ X.phis, ∀ q ∈ φ.incoming, q.2 ≠ c := by
    intro X hX φ hφ q hq
    have hmem : q.2 ∈ blockLabels f := by
      unfold blockLabels
      refine List.mem_flatMap.mpr ⟨X, hX, List.mem_cons_of_mem _ (List.mem_append_right _ ?_)⟩
      exact List.mem_flatMap.mpr ⟨φ, hφ, List.mem_map_of_mem hq⟩
    have hlt : q.2 < nb := lt_nextBlock hmem
    omega
  -- Block lookup helpers for `fT` and `fF`
  have hfind_T : ∀ {bT : HBlock} (hbT_id : bT.id = b.id) {id : Nat} {BT : HBlock},
      (f.blocks.map fun X =>
        let X := if X.id == b.id then bT else X
        ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩).find? (·.id == id) = some BT →
      ∃ X ∈ f.blocks, X.id = id ∧
        BT = (let X := if X.id == b.id then bT else X
              ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩) := by
    intro bT hbT_id id BT hfind
    have hid : BT.id = id := by simpa using List.find?_some hfind
    obtain ⟨X, hX, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hfind)
    by_cases hXb : X.id = b.id
    · simp only [hXb, beq_self_eq_true, ↓reduceIte] at hid
      exact ⟨X, hX, by omega, rfl⟩
    · simp only [beq_eq_false_iff_ne.mpr hXb, Bool.false_eq_true, ↓reduceIte] at hid
      exact ⟨X, hX, hid, rfl⟩
  have hfind_F : ∀ (extra : List HBlock) (hextra : ∀ E ∈ extra, E.id ≥ nb),
      ∀ {X : HBlock}, X ∈ f.blocks →
        (f.blocks.flatMap fun Y => if Y.id == b.id then fix bF :: cp :: extra else [fix Y]).find? (·.id == X.id) =
          some (if X.id == b.id then fix bF else fix X) := by
    intro extra hextra X hX
    have go : ∀ l : List HBlock, (∀ Y ∈ l, Y.id < nb) → (l.map (·.id)).Nodup → X ∈ l →
        (l.flatMap fun Y => if Y.id == b.id then fix bF :: cp :: extra else [fix Y]).find? (·.id == X.id) =
          some (if X.id == b.id then fix bF else fix X) := by
      intro l
      induction l with
      | nil => intro _ _ h; cases h
      | cons Y ys ih =>
        intro hlt hnd hmem
        rw [List.map_cons, List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.find?_append]
        have hYlt := hlt Y (List.mem_cons_self ..)
        rcases List.mem_cons.mp hmem with rfl | hmem
        · by_cases hXb : X.id = b.id
          · simp only [hXb, beq_self_eq_true, ↓reduceIte]
            rw [List.find?_cons_of_pos (by simp [fix, fixBlock, bF, hXb])]
            rfl
          · simp only [beq_eq_false_iff_ne.mpr hXb, Bool.false_eq_true, ↓reduceIte]
            rw [List.find?_cons_of_pos (by simp [fix, fixBlock])]
            rfl
        · have hne : Y.id ≠ X.id := fun h => hnd.1 (h ▸ List.mem_map_of_mem hmem)
          have hXlt := hlt X (List.mem_cons_of_mem _ hmem)
          have hnone : (if Y.id == b.id then fix bF :: cp :: extra else [fix Y]).find? (·.id == X.id) = none := by
            refine List.find?_eq_none.mpr fun Z hZ => ?_
            simp only [beq_iff_eq]
            by_cases hYb : Y.id = b.id
            · simp only [hYb, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hZ
              rcases hZ with rfl | rfl | hZ
              · simp [fix, fixBlock, bF]; omega
              · simp [cp, copyBlock]; omega
              · have := hextra Z hZ; omega
            · simp only [beq_eq_false_iff_ne.mpr hYb, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hZ
              subst hZ; simp [fix, fixBlock]; exact hne
          rw [hnone, Option.none_or]
          exact ih (fun Z hZ => hlt Z (List.mem_cons_of_mem _ hZ)) hnd.2 hmem
    exact go f.blocks (fun Y hY => lt_nextBlock (id_mem_blockLabels hY)) hnd_ids hX
  have hfind_cp : ∀ (extra : List HBlock),
      (f.blocks.flatMap fun Y => if Y.id == b.id then fix bF :: cp :: extra else [fix Y]).find? (·.id == nb) = some cp := by
    intro extra
    have go : ∀ l : List HBlock, (∀ Y ∈ l, Y.id < nb) → b ∈ l →
        (l.flatMap fun Y => if Y.id == b.id then fix bF :: cp :: extra else [fix Y]).find? (·.id == nb) = some cp := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons Y ys ih =>
        intro hlt hmem
        rw [List.flatMap_cons, List.find?_append]
        have hYlt := hlt Y (List.mem_cons_self ..)
        by_cases hYb : Y.id = b.id
        · simp only [hYb, beq_self_eq_true, ↓reduceIte]
          rw [List.find?_cons_of_neg (by simp [fix, fixBlock, bF]; omega),
              List.find?_cons_of_pos (by simp [cp, copyBlock])]
          rfl
        · have hne : Y ≠ b := fun h => hYb (congrArg HBlock.id h)
          have hbm' : b ∈ ys := (List.mem_cons.mp hmem).resolve_left hne.symm
          simp only [beq_eq_false_iff_ne.mpr hYb, Bool.false_eq_true, ↓reduceIte]
          rw [List.find?_cons_of_neg (by simp [fix, fixBlock]; omega), List.find?_nil, Option.none_or]
          exact ih (fun Z hZ => hlt Z (List.mem_cons_of_mem _ hZ)) hbm'
    exact go f.blocks (fun Y hY => lt_nextBlock (id_mem_blockLabels hY)) hbm
  have hfind_C : ∀ (C : HBlock), C.id = c →
      (f.blocks.flatMap fun Y => if Y.id == b.id then fix bF :: [cp, C] else [fix Y]).find? (·.id == c) = some C := by
    intro C hCid
    have go : ∀ l : List HBlock, (∀ Y ∈ l, Y.id < nb) → b ∈ l →
        (l.flatMap fun Y => if Y.id == b.id then fix bF :: [cp, C] else [fix Y]).find? (·.id == c) = some C := by
      intro l
      induction l with
      | nil => intro _ h; cases h
      | cons Y ys ih =>
        intro hlt hmem
        rw [List.flatMap_cons, List.find?_append]
        have hYlt := hlt Y (List.mem_cons_self ..)
        by_cases hYb : Y.id = b.id
        · simp only [hYb, beq_self_eq_true, ↓reduceIte]
          rw [List.find?_cons_of_neg (by simp [fix, fixBlock, bF]; omega),
              List.find?_cons_of_neg (by simp [cp, copyBlock]; omega),
              List.find?_cons_of_pos (by simp [hCid])]
          rfl
        · have hne : Y ≠ b := fun h => hYb (congrArg HBlock.id h)
          have hbm' : b ∈ ys := (List.mem_cons.mp hmem).resolve_left hne.symm
          simp only [beq_eq_false_iff_ne.mpr hYb, Bool.false_eq_true, ↓reduceIte]
          rw [List.find?_cons_of_neg (by simp [fix, fixBlock]; omega), List.find?_nil, Option.none_or]
          exact ih (fun Z hZ => hlt Z (List.mem_cons_of_mem _ hZ)) hbm'
    exact go f.blocks (fun Y hY => lt_nextBlock (id_mem_blockLabels hY)) hbm
  -- Helper: `enter` agrees on `BT` vs `BF`
  have henter_eq : ∀ {e e₁ : (HLang cx I).Env} {prev' prev : Option Nat} {X BT BF : HBlock},
      X ∈ f.blocks →
      (match prev' with
       | none => prev = none
       | some p₀ => (∃ bp ∈ f.blocks, bp.id = p₀) ∧
         prev = some (if p₀ == b.id then c else p₀) ∧
         (p₀ = b.id → X.id ∈ b.term.succs)) →
      BT.phis = X.phis.map (mapPhi sub) →
      BF.phis = (if b.term.succs.contains X.id then X.phis.map (retarget b.id c) else X.phis).map (mapPhi sub) →
      (HLang cx I).enter e prev' BT = some e₁ →
      (HLang cx I).enter e prev BF = some e₁ := by
    intro e e₁ prev' prev X BT BF hXm hprev hBTp hBFp heT
    change ((BT.phis.mapM fun φ => prev' >>= Steps.inc φ >>= H.evalOp e) >>= fun vals =>
      H.bindVals cx.structs e (BT.phis.map fun φ => (φ.dst, φ.ty)) vals) = some e₁ at heT
    change ((BF.phis.mapM fun φ => prev >>= Steps.inc φ >>= H.evalOp e) >>= fun vals =>
      H.bindVals cx.structs e (BF.phis.map fun φ => (φ.dst, φ.ty)) vals) = some e₁
    rw [hBTp] at heT
    rw [hBFp]
    have hdsts_eq : ((if b.term.succs.contains X.id then X.phis.map (retarget b.id c) else X.phis).map (mapPhi sub)).map
        (fun φ => (φ.dst, φ.ty)) = (X.phis.map (mapPhi sub)).map (fun φ => (φ.dst, φ.ty)) := by
      split <;> simp [List.map_map, Function.comp_def, mapPhi, retarget]
    rw [hdsts_eq]
    suffices hm : ((if b.term.succs.contains X.id then X.phis.map (retarget b.id c) else X.phis).map (mapPhi sub)).mapM
          (fun φ => prev >>= Steps.inc φ >>= H.evalOp e) =
        (X.phis.map (mapPhi sub)).mapM (fun φ => prev' >>= Steps.inc φ >>= H.evalOp e) by
      rw [hm]; exact heT
    cases prev' with
    | none =>
      subst hprev
      cases hXp : X.phis with
      | nil => simp
      | cons φ _ => simp [hXp] at heT
    | some p₀ =>
      obtain ⟨⟨bp, hbp, rfl⟩, rfl, hpb⟩ := hprev
      have hbp_lt : bp.id < nb := lt_nextBlock (id_mem_blockLabels hbp)
      by_cases hsucc : b.term.succs.contains X.id = true
      · simp only [hsucc, ↓reduceIte, List.map_map, Function.comp_def]
        have go : ∀ l : List Phi, (∀ φ ∈ l, ∀ q ∈ φ.incoming, q.2 ≠ c) →
            (l.map (fun x => mapPhi sub (retarget b.id c x))).mapM
              (fun φ => some (if bp.id == b.id then c else bp.id) >>= Steps.inc φ >>= H.evalOp e) =
            (l.map (mapPhi sub)).mapM (fun φ => some bp.id >>= Steps.inc φ >>= H.evalOp e) := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons φ rest ih =>
            intro hl
            simp only [List.map_cons, List.mapM_cons, Bind.bind, Option.bind_some] at ih ⊢
            rw [inc_retarget_mapPhi (hl φ (List.mem_cons_self ..)) (by omega),
                ih fun φ' hφ' => hl φ' (List.mem_cons_of_mem _ hφ')]
        exact go X.phis (hphi_lt X hXm)
      · have hne : bp.id ≠ b.id := fun h => hsucc (List.elem_eq_true_of_mem (hpb h))
        simp only [hsucc, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hne]
  -- Helper: `OneBlock` step transition updates `Tf.reach`
  have hreach_step : ∀ {X : HBlock} {d : Nat}, X ∈ f.blocks → (Tf.reach.find? X.id).isSome = true →
      d ∈ X.term.succs → (Tf.reach.find? d).isSome = true := by
    intro X d hXm hXr hd
    have hedge : Steps.Edge f.skel X.id d := edge_skel.mpr ⟨X, block_of_mem hpf hXm, hd⟩
    exact (Steps.DomTree.valid_edge_core hvf_dom hXr hedge).1
  -- Main `FuncSim` proof
  intro C C' hC ρ args' args st' st o' hargs_eq hst_eq hrun
  obtain rfl := Rel.eqWith_vals hargs_eq
  obtain rfl : st' = st := hst_eq
  obtain ⟨eT, env₀, heT, hbind, hblocks⟩ := hrun
  -- Simulation relation `Q`
  let Q : (HLang cx I).BState → (HLang cx I).BState → Prop := fun s' s =>
    s'.1 = s.1 ∧ s'.2.2.2 = s.2.2.2 ∧ s'.2.2.1 = s.2.2.1 ∧
    (Tf.reach.find? s'.2.2.1).isSome = true ∧
    match s'.2.1 with
    | none => s.2.1 = none
    | some p₀ => (∃ bp ∈ f.blocks, bp.id = p₀) ∧
      s.2.1 = some (if p₀ == b.id then c else p₀) ∧
      (p₀ = b.id → s'.2.2.1 ∈ b.term.succs)
  -- Helper to lift `term` from `H.stepTerm` to `d ∈ t.succs`
  have hterm_goto : ∀ {e : (HLang cx I).Env} {st₂ st₃ : (HLang cx I).St} {t : HTerm} {d : Nat},
      (HLang cx I).term e st₂ t (.goto d st₃) → d ∈ t.succs := by
    intro e st₂ st₃ t d ht
    change hTRes st₂ (H.stepTerm I e st₂ t) = some (.goto d st₃) at ht
    cases hst : H.stepTerm I e st₂ t <;> rw [hst] at ht <;> simp [hTRes] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact stepTerm_goto hst
  -- Build `Sim` for `Q`
  have hsim : Sim (HLang cx I) C' C fT fF Q (fun o' o => o' = o) := by
    intro s' s n' hQ h1
    rcases s' with ⟨e, prev', id, st₁⟩
    rcases s with ⟨e₀, prev, id₀, st₀⟩
    obtain ⟨rfl, rfl, rfl, hreach, hprev⟩ := hQ
    -- Unpack `fT` / `fF` cases
    rcases hcases with ⟨bT, C_blk, rfl, hC_eq, hcp_term, hfT_eq, hfF_eq⟩ |
        ⟨bT, rfl, hBs, hbs, hcp_term, hfT_eq, hfF_eq⟩
    · -- Case Ret (`remove` / `splice`)
      have hStep : ∀ {BT : HBlock} {e₁ : (HLang cx I).Env}
          (hbT : hSyn.block? fT id = some BT) (heT : (HLang cx I).enter e prev' BT = some e₁),
          ∃ X ∈ f.blocks, X.id = id ∧
            BT = (let X := if X.id == b.id then ⟨b.id, b.phis, pre ++ body ++ post, b.term⟩ else X
                  ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩) ∧
            hSyn.block? fF id = some (if id == b.id then fix bF else fix X) ∧
            (HLang cx I).enter e prev (if id == b.id then fix bF else fix X) = some e₁ := by
        intro BT e₁ hbT heT
        change fT.block? id = some BT at hbT
        rw [hfT_eq] at hbT
        change (f.blocks.map _).find? (·.id == id) = some BT at hbT
        obtain ⟨X, hXm, rfl, rfl⟩ := hfind_T (bT := ⟨b.id, b.phis, pre ++ body ++ post, b.term⟩) rfl hbT
        have hBF := hfind_F [C_blk] (fun E hE => by
          simp only [List.mem_singleton] at hE; subst hE; rw [hC_eq]; exact hc_ge) hXm
        refine ⟨X, hXm, rfl, rfl, by change fF.block? X.id = _; rw [hfF_eq]; exact hBF, ?_⟩
        refine henter_eq hXm hprev ?_ ?_ heT
        · by_cases hXb : X.id = b.id
          · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
            subst hXb'; simp
          · simp [hXb]
        · by_cases hXb : X.id = b.id
          · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
            subst hXb'; simp [fix, fixBlock, bF]
          · simp [hXb, fix, fixBlock]
      have hcp_blk : hSyn.block? fF nb = some cp := by change fF.block? nb = _; rw [hfF_eq]; exact hfind_cp [C_blk]
      have hC_blk : hSyn.block? fF c = some C_blk := by change fF.block? c = _; rw [hfF_eq]; exact hfind_C C_blk (by rw [hC_eq])
      have hcp_phis : cp.phis = [] := by simp [cp, copyBlock, hB_phis]
      have hC_phis : C_blk.phis = [] := by rw [hC_eq]
      have hcp_jump : ∀ (em : (HLang cx I).Env) (stm : (HLang cx I).St),
          (HLang cx I).term em stm (hSyn.term cp) (.goto c stm) := by
        intro em stm
        change hTRes stm (H.stepTerm I em stm cp.term) = some (.goto c stm)
        rw [hcp_term]; rfl
      -- Helper for 1/2/3-step halt in `b`
      have hsplit_halt : ∀ {e₁ : (HLang cx I).Env} {x : (HLang cx I).H}
          (hbF : hSyn.block? fF b.id = some (fix bF))
          (heF : (HLang cx I).enter e prev (fix bF) = some e₁)
          (hh : ExecBodyO (HLang cx I) C e₁ (pre.map (HStmt.mapOps sub) ++ (body ++ post.map (HStmt.mapOps sub))) st₁ (.halt x)),
          ExecBlocksO (HLang cx I) C fF (e, prev, b.id, st₁) (.halt x) := by
        intro e₁ x hbF heF hh
        rcases ExecBodyO.split hh with ⟨x', hx', hpre⟩ | ⟨ep, stp, hpre, hrest⟩
        · cases hx'
          exact .done (.bodyHalt hbF heF hpre)
        · have hstep1 : OneBlock (HLang cx I) C fF (e, prev, b.id, st₁) (.next (ep, some b.id, nb, stp)) :=
            .goto hbF heF hpre rfl
          rcases ExecBodyO.split hrest with ⟨x', hx', hmid⟩ | ⟨em, stm, hmid, hpost⟩
          · cases hx'
            exact .next hstep1 (.done (.bodyHalt hcp_blk (enter_empty_phis hcp_phis) hmid))
          · have hstep2 : OneBlock (HLang cx I) C fF (ep, some b.id, nb, stp) (.next (em, some nb, c, stm)) :=
              .goto hcp_blk (enter_empty_phis hcp_phis) hmid (hcp_jump em stm)
            exact .next hstep1 (.next hstep2 (.done (.bodyHalt hC_blk (enter_empty_phis hC_phis) (by rw [hC_eq]; exact hpost))))
      cases h1 with
      | bodyHalt hbT heT hbodyT =>
        obtain ⟨X, hXm, rfl, rfl, hbF, heF⟩ := hStep hbT heT
        by_cases hXb : X.id = b.id
        · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
          subst hXb'
          simp only [beq_self_eq_true, ↓reduceIte] at hbF heF
          have hbodyT' := hbodyT
          simp only [beq_self_eq_true, ↓reduceIte, List.map_append, List.append_assoc,
            hbody_sub hreach] at hbodyT'
          obtain ⟨bo, hbo, hbr⟩ := ExecBodyO.fund (Rel.eq_fund _) hC hbodyT' () _ st₁ rfl rfl
          rcases hbr with ⟨x', rfl, hx'⟩ | hbr
          · exact .inl ⟨x', hx', hsplit_halt hbF heF hbo⟩
          · cases bo with
            | cont _ _ => exact hbr.elim
            | halt x' =>
              have rfl_x : _ = x' := hbr
              subst rfl_x
              exact .inr ⟨_, hsplit_halt hbF heF hbo, rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr hXb, Bool.false_eq_true, ↓reduceIte] at hbF heF hbodyT
          have h1F : OneBlock (HLang cx I) C' fF (e, prev, X.id, st₁) (.done (.halt _)) :=
            .bodyHalt hbF heF hbodyT
          rcases OneBlock.fund (Rel.eq_fund _) hC h1F () (e, prev, X.id, st₁) ⟨rfl, rfl, rfl, rfl⟩ with
            ⟨x', hx', h2⟩ | ⟨n, h2, hn⟩
          · exact .inl ⟨x', hx', .done h2⟩
          · cases n with
            | next _ => exact hn.elim
            | done o => exact .inr ⟨o, .done h2, Rel.eqWith_fres hn⟩
      | goto hbT heT hbodyT htT =>
        obtain ⟨X, hXm, rfl, rfl, hbF, heF⟩ := hStep hbT heT
        by_cases hXb : X.id = b.id
        · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
          subst X
          simp only [beq_self_eq_true, ↓reduceIte] at hbF heF htT
          have hbodyT' := hbodyT
          simp only [beq_self_eq_true, ↓reduceIte, List.map_append, List.append_assoc,
            hbody_sub hreach] at hbodyT'
          obtain ⟨bo, hbo, hbr⟩ := ExecBodyO.fund (Rel.eq_fund _) hC hbodyT' () _ st₁ rfl rfl
          rcases hbr with ⟨x', rfl, hx'⟩ | hbr
          · exact .inl ⟨x', hx', hsplit_halt hbF heF hbo⟩
          · cases bo with
            | halt _ => exact hbr.elim
            | cont e₂ st₂ =>
              obtain ⟨_, -, h1e, h2s⟩ := hbr
              subst h1e; subst h2s
              rcases ExecBodyO.split hbo with ⟨_, hx', _⟩ | ⟨ep, stp, hpre, hrest⟩
              · cases hx'
              rcases ExecBodyO.split hrest with ⟨_, hx', _⟩ | ⟨em, stm, hmid, hpost⟩
              · cases hx'
              have hstep1 : OneBlock (HLang cx I) C fF (e, prev, b.id, st₁) (.next (ep, some b.id, nb, stp)) :=
                .goto hbF heF hpre rfl
              have hstep2 : OneBlock (HLang cx I) C fF (ep, some b.id, nb, stp) (.next (em, some nb, c, stm)) :=
                .goto hcp_blk (enter_empty_phis hcp_phis) hmid (hcp_jump em stm)
              have hstep3 : OneBlock (HLang cx I) C fF (em, some nb, c, stm) (.next (_, some c, _, _)) :=
                .goto hC_blk (enter_empty_phis hC_phis) (by rw [hC_eq]; exact hpost) (by rw [hC_eq]; exact htT)
              have hd_succ := hterm_goto htT
              change _ ∈ (HTerm.mapOps sub b.term).succs at hd_succ
              rw [hterm_succs_mapOps] at hd_succ
              refine .inr ⟨(_, some c, _, _), ⟨rfl, rfl, rfl, hreach_step hbm hreach hd_succ,
                ⟨⟨b, hbm, rfl⟩, by simp, fun _ => hd_succ⟩⟩, fun o ho => .next hstep1 (.next hstep2 (.next hstep3 ho))⟩
        · simp only [beq_eq_false_iff_ne.mpr hXb, Bool.false_eq_true, ↓reduceIte] at hbF heF hbodyT htT
          have h1F : OneBlock (HLang cx I) C' fF (e, prev, X.id, st₁) (.next (_, some X.id, _, _)) :=
            .goto hbF heF hbodyT htT
          rcases OneBlock.fund (Rel.eq_fund _) hC h1F () (e, prev, X.id, st₁) ⟨rfl, rfl, rfl, rfl⟩ with
            ⟨x', hx', h2⟩ | ⟨n, h2, hn⟩
          · exact .inl ⟨x', hx', .done h2⟩
          · cases n with
            | done _ => exact hn.elim
            | next t =>
              obtain ⟨_, -, h1', h2', h3', h4'⟩ := hn
              have ht : t = (_, some X.id, _, _) := Prod.ext h3'.symm (Prod.ext h1'.symm (Prod.ext h2'.symm h4'.symm))
              subst ht
              have hd_succ := hterm_goto htT
              change _ ∈ (HTerm.mapOps sub X.term).succs at hd_succ
              rw [hterm_succs_mapOps] at hd_succ
              exact .inr ⟨_, ⟨rfl, rfl, rfl, hreach_step hXm hreach hd_succ,
                ⟨⟨X, hXm, rfl⟩, by simp [hXb], fun h => absurd h hXb⟩⟩, fun o ho => .next h2 ho⟩
      | ret hbT heT hbodyT htT =>
        obtain ⟨X, hXm, rfl, rfl, hbF, heF⟩ := hStep hbT heT
        by_cases hXb : X.id = b.id
        · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
          subst hXb'
          simp only [beq_self_eq_true, ↓reduceIte] at hbF heF htT
          have hbodyT' := hbodyT
          simp only [beq_self_eq_true, ↓reduceIte, List.map_append, List.append_assoc,
            hbody_sub hreach] at hbodyT'
          obtain ⟨bo, hbo, hbr⟩ := ExecBodyO.fund (Rel.eq_fund _) hC hbodyT' () _ st₁ rfl rfl
          rcases hbr with ⟨x', rfl, hx'⟩ | hbr
          · exact .inl ⟨x', hx', hsplit_halt hbF heF hbo⟩
          · cases bo with
            | halt _ => exact hbr.elim
            | cont e₂ st₂ =>
              obtain ⟨_, -, rfl, rfl⟩ := hbr
              rcases ExecBodyO.split hbo with ⟨_, hx', _⟩ | ⟨ep, stp, hpre, hrest⟩
              · cases hx'
              rcases ExecBodyO.split hrest with ⟨_, hx', _⟩ | ⟨em, stm, hmid, hpost⟩
              · cases hx'
              exact .inr ⟨_, .next (.goto hbF heF hpre rfl)
                (.next (.goto hcp_blk (enter_empty_phis hcp_phis) hmid (hcp_jump em stm))
                  (.done (.ret hC_blk (enter_empty_phis hC_phis) (by rw [hC_eq]; exact hpost) (by rw [hC_eq]; exact htT)))), rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr hXb, Bool.false_eq_true, ↓reduceIte] at hbF heF hbodyT htT
          have h1F : OneBlock (HLang cx I) C' fF (e, prev, X.id, st₁) (.done (.ret _ _)) :=
            .ret hbF heF hbodyT htT
          rcases OneBlock.fund (Rel.eq_fund _) hC h1F () (e, prev, X.id, st₁) ⟨rfl, rfl, rfl, rfl⟩ with
            ⟨x', hx', h2⟩ | ⟨n, h2, hn⟩
          · exact .inl ⟨x', hx', .done h2⟩
          · cases n with
            | next _ => exact hn.elim
            | done o => exact .inr ⟨o, .done h2, Rel.eqWith_fres hn⟩
      | halt hbT heT hbodyT htT =>
        obtain ⟨X, hXm, rfl, rfl, hbF, heF⟩ := hStep hbT heT
        by_cases hXb : X.id = b.id
        · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
          subst hXb'
          simp only [beq_self_eq_true, ↓reduceIte] at hbF heF htT
          have hbodyT' := hbodyT
          simp only [beq_self_eq_true, ↓reduceIte, List.map_append, List.append_assoc,
            hbody_sub hreach] at hbodyT'
          obtain ⟨bo, hbo, hbr⟩ := ExecBodyO.fund (Rel.eq_fund _) hC hbodyT' () _ st₁ rfl rfl
          rcases hbr with ⟨x', rfl, hx'⟩ | hbr
          · exact .inl ⟨x', hx', hsplit_halt hbF heF hbo⟩
          · cases bo with
            | halt _ => exact hbr.elim
            | cont e₂ st₂ =>
              obtain ⟨_, -, rfl, rfl⟩ := hbr
              rcases ExecBodyO.split hbo with ⟨_, hx', _⟩ | ⟨ep, stp, hpre, hrest⟩
              · cases hx'
              rcases ExecBodyO.split hrest with ⟨_, hx', _⟩ | ⟨em, stm, hmid, hpost⟩
              · cases hx'
              exact .inr ⟨_, .next (.goto hbF heF hpre rfl)
                (.next (.goto hcp_blk (enter_empty_phis hcp_phis) hmid (hcp_jump em stm))
                  (.done (.halt hC_blk (enter_empty_phis hC_phis) (by rw [hC_eq]; exact hpost) (by rw [hC_eq]; exact htT)))), rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr hXb, Bool.false_eq_true, ↓reduceIte] at hbF heF hbodyT htT
          have h1F : OneBlock (HLang cx I) C' fF (e, prev, X.id, st₁) (.done (.halt _)) :=
            .halt hbF heF hbodyT htT
          rcases OneBlock.fund (Rel.eq_fund _) hC h1F () (e, prev, X.id, st₁) ⟨rfl, rfl, rfl, rfl⟩ with
            ⟨x', hx', h2⟩ | ⟨n, h2, hn⟩
          · exact .inl ⟨x', hx', .done h2⟩
          · cases n with
            | next _ => exact hn.elim
            | done o => exact .inr ⟨o, .done h2, Rel.eqWith_fres hn⟩
    · -- Case Exit (`spliceTerm`)
      have hStep : ∀ {BT : HBlock} {e₁ : (HLang cx I).Env}
          (hbT : hSyn.block? fT id = some BT) (heT : (HLang cx I).enter e prev' BT = some e₁),
          ∃ X ∈ f.blocks, X.id = id ∧
            BT = (let X := if X.id == b.id then ⟨b.id, b.phis, pre ++ body, B.term.mapOps σ⟩ else X
                  ⟨X.id, X.phis.map (mapPhi sub), X.body.map (HStmt.mapOps sub), X.term.mapOps sub⟩) ∧
            hSyn.block? fF id = some (if id == b.id then fix bF else fix X) ∧
            (HLang cx I).enter e prev (if id == b.id then fix bF else fix X) = some e₁ := by
        intro BT e₁ hbT heT
        change fT.block? id = some BT at hbT
        rw [hfT_eq] at hbT
        change (f.blocks.map _).find? (·.id == id) = some BT at hbT
        obtain ⟨X, hXm, rfl, rfl⟩ := hfind_T (bT := ⟨b.id, b.phis, pre ++ body, B.term.mapOps σ⟩) rfl hbT
        have hBF := hfind_F [] (fun _ h => nomatch h) hXm
        refine ⟨X, hXm, rfl, rfl, by change fF.block? X.id = _; rw [hfF_eq]; exact hBF, ?_⟩
        refine henter_eq hXm hprev ?_ ?_ heT
        · by_cases hXb : X.id = b.id
          · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
            subst hXb'; simp
          · simp [hXb]
        · by_cases hXb : X.id = b.id
          · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
            subst hXb'; simp [fix, fixBlock, bF]
          · simp [hXb, fix, fixBlock]
      have hcp_blk : hSyn.block? fF nb = some cp := by change fF.block? nb = _; rw [hfF_eq]; exact hfind_cp []
      have hcp_phis : cp.phis = [] := by simp [cp, copyBlock, hB_phis]
      have hsplit_halt : ∀ {e₁ : (HLang cx I).Env} {x : (HLang cx I).H}
          (hbF : hSyn.block? fF b.id = some (fix bF))
          (heF : (HLang cx I).enter e prev (fix bF) = some e₁)
          (hh : ExecBodyO (HLang cx I) C e₁ (pre.map (HStmt.mapOps sub) ++ body) st₁ (.halt x)),
          ExecBlocksO (HLang cx I) C fF (e, prev, b.id, st₁) (.halt x) := by
        intro e₁ x hbF heF hh
        rcases ExecBodyO.split hh with ⟨x', hx', hpre⟩ | ⟨ep, stp, hpre, hmid⟩
        · cases hx'; exact .done (.bodyHalt hbF heF hpre)
        · exact .next (.goto hbF heF hpre rfl) (.done (.bodyHalt hcp_blk (enter_empty_phis hcp_phis) hmid))
      cases h1 with
      | bodyHalt hbT heT hbodyT =>
        obtain ⟨X, hXm, rfl, rfl, hbF, heF⟩ := hStep hbT heT
        by_cases hXb : X.id = b.id
        · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
          subst hXb'
          simp only [beq_self_eq_true, ↓reduceIte] at hbF heF
          have hbodyT' := hbodyT
          simp only [beq_self_eq_true, ↓reduceIte, List.map_append, hbody_sub hreach] at hbodyT'
          obtain ⟨bo, hbo, hbr⟩ := ExecBodyO.fund (Rel.eq_fund _) hC hbodyT' () _ st₁ rfl rfl
          rcases hbr with ⟨x', rfl, hx'⟩ | hbr
          · exact .inl ⟨x', hx', hsplit_halt hbF heF hbo⟩
          · cases bo with
            | cont _ _ => exact hbr.elim
            | halt x' =>
              have rfl_x : _ = x' := hbr; subst rfl_x
              exact .inr ⟨_, hsplit_halt hbF heF hbo, rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr hXb, Bool.false_eq_true, ↓reduceIte] at hbF heF hbodyT
          have h1F : OneBlock (HLang cx I) C' fF (e, prev, X.id, st₁) (.done (.halt _)) := .bodyHalt hbF heF hbodyT
          rcases OneBlock.fund (Rel.eq_fund _) hC h1F () (e, prev, X.id, st₁) ⟨rfl, rfl, rfl, rfl⟩ with
            ⟨x', hx', h2⟩ | ⟨n, h2, hn⟩
          · exact .inl ⟨x', hx', .done h2⟩
          · cases n with | next _ => exact hn.elim | done o => exact .inr ⟨o, .done h2, Rel.eqWith_fres hn⟩
      | goto hbT heT hbodyT htT =>
        obtain ⟨X, hXm, rfl, rfl, hbF, heF⟩ := hStep hbT heT
        by_cases hXb : X.id = b.id
        · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
          subst hXb'
          simp only [beq_self_eq_true, ↓reduceIte] at htT
          have hd_succ : _ ∈ (HTerm.mapOps sub (HTerm.mapOps σ B.term)).succs := hterm_goto htT
          rw [hterm_succs_mapOps, hterm_succs_mapOps, hBs] at hd_succ
          cases hd_succ
        · simp only [beq_eq_false_iff_ne.mpr hXb, Bool.false_eq_true, ↓reduceIte] at hbF heF hbodyT htT
          have h1F : OneBlock (HLang cx I) C' fF (e, prev, X.id, st₁) (.next (_, some X.id, _, _)) :=
            .goto hbF heF hbodyT htT
          rcases OneBlock.fund (Rel.eq_fund _) hC h1F () (e, prev, X.id, st₁) ⟨rfl, rfl, rfl, rfl⟩ with
            ⟨x', hx', h2⟩ | ⟨n, h2, hn⟩
          · exact .inl ⟨x', hx', .done h2⟩
          · cases n with
            | done _ => exact hn.elim
            | next t =>
              obtain ⟨_, -, h1', h2', h3', h4'⟩ := hn
              have ht : t = (_, some X.id, _, _) := Prod.ext h3'.symm (Prod.ext h1'.symm (Prod.ext h2'.symm h4'.symm))
              subst ht
              have hd_succ := hterm_goto htT
              change _ ∈ (HTerm.mapOps sub X.term).succs at hd_succ
              rw [hterm_succs_mapOps] at hd_succ
              exact .inr ⟨_, ⟨rfl, rfl, rfl, hreach_step hXm hreach hd_succ,
                ⟨⟨X, hXm, rfl⟩, by simp [hXb], fun h => absurd h hXb⟩⟩, fun o ho => .next h2 ho⟩
      | ret hbT heT hbodyT htT =>
        obtain ⟨X, hXm, rfl, rfl, hbF, heF⟩ := hStep hbT heT
        by_cases hXb : X.id = b.id
        · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
          subst hXb'
          simp only [beq_self_eq_true, ↓reduceIte] at hbF heF htT
          have hbodyT' := hbodyT
          simp only [beq_self_eq_true, ↓reduceIte, List.map_append, hbody_sub hreach] at hbodyT'
          have htT' := htT
          rw [hterm_sub hreach, ← hcp_term] at htT'
          obtain ⟨bo, hbo, hbr⟩ := ExecBodyO.fund (Rel.eq_fund _) hC hbodyT' () _ st₁ rfl rfl
          rcases hbr with ⟨x', rfl, hx'⟩ | hbr
          · exact .inl ⟨x', hx', hsplit_halt hbF heF hbo⟩
          · cases bo with
            | halt _ => exact hbr.elim
            | cont e₂ st₂ =>
              obtain ⟨_, -, rfl, rfl⟩ := hbr
              rcases ExecBodyO.split hbo with ⟨_, hx', _⟩ | ⟨ep, stp, hpre, hmid⟩
              · cases hx'
              exact .inr ⟨_, .next (.goto hbF heF hpre rfl)
                (.done (.ret hcp_blk (enter_empty_phis hcp_phis) hmid htT')), rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr hXb, Bool.false_eq_true, ↓reduceIte] at hbF heF hbodyT htT
          have h1F : OneBlock (HLang cx I) C' fF (e, prev, X.id, st₁) (.done (.ret _ _)) := .ret hbF heF hbodyT htT
          rcases OneBlock.fund (Rel.eq_fund _) hC h1F () (e, prev, X.id, st₁) ⟨rfl, rfl, rfl, rfl⟩ with
            ⟨x', hx', h2⟩ | ⟨n, h2, hn⟩
          · exact .inl ⟨x', hx', .done h2⟩
          · cases n with | next _ => exact hn.elim | done o => exact .inr ⟨o, .done h2, Rel.eqWith_fres hn⟩
      | halt hbT heT hbodyT htT =>
        obtain ⟨X, hXm, rfl, rfl, hbF, heF⟩ := hStep hbT heT
        by_cases hXb : X.id = b.id
        · have hXb' : X = b := nodup_mem_eq hnd_ids hXm hbm hXb
          subst hXb'
          simp only [beq_self_eq_true, ↓reduceIte] at hbF heF htT
          have hbodyT' := hbodyT
          simp only [beq_self_eq_true, ↓reduceIte, List.map_append, hbody_sub hreach] at hbodyT'
          have htT' := htT
          rw [hterm_sub hreach, ← hcp_term] at htT'
          obtain ⟨bo, hbo, hbr⟩ := ExecBodyO.fund (Rel.eq_fund _) hC hbodyT' () _ st₁ rfl rfl
          rcases hbr with ⟨x', rfl, hx'⟩ | hbr
          · exact .inl ⟨x', hx', hsplit_halt hbF heF hbo⟩
          · cases bo with
            | halt _ => exact hbr.elim
            | cont e₂ st₂ =>
              obtain ⟨_, -, rfl, rfl⟩ := hbr
              rcases ExecBodyO.split hbo with ⟨_, hx', _⟩ | ⟨ep, stp, hpre, hmid⟩
              · cases hx'
              exact .inr ⟨_, .next (.goto hbF heF hpre rfl)
                (.done (.halt hcp_blk (enter_empty_phis hcp_phis) hmid htT')), rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr hXb, Bool.false_eq_true, ↓reduceIte] at hbF heF hbodyT htT
          have h1F : OneBlock (HLang cx I) C' fF (e, prev, X.id, st₁) (.done (.halt _)) := .halt hbF heF hbodyT htT
          rcases OneBlock.fund (Rel.eq_fund _) hC h1F () (e, prev, X.id, st₁) ⟨rfl, rfl, rfl, rfl⟩ with
            ⟨x', hx', h2⟩ | ⟨n, h2, hn⟩
          · exact .inl ⟨x', hx', .done h2⟩
          · cases n with | next _ => exact hn.elim | done o => exact .inr ⟨o, .done h2, Rel.eqWith_fres hn⟩
  -- Connect entry block of `fT` and `fF`
  have hentry : ∃ eF, fF.blocks.head? = some eF ∧ eF.id = eT.id ∧
      (Tf.reach.find? eT.id).isSome = true ∧ fF.params = fT.params := by
    change fT.blocks.head? = some eT at heT
    cases hfb : f.blocks with
    | nil => rw [skel_blocks, hfb] at hef; cases hef
    | cons e₀ rest =>
      have hef_eq : ef = e₀.skel := by
        rw [skel_blocks, hfb] at hef; simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hef; exact hef.symm
      have he₀_reach : (Tf.reach.find? e₀.id).isSome = true := by
        have := (Steps.DomTree.valid_entry_core hvf_dom hef).1
        simpa [hef_eq, H.HBlock.skel] using this
      rcases hcases with ⟨bT, C_blk, rfl, -, -, hfT_eq, hfF_eq⟩ | ⟨bT, rfl, -, -, -, hfT_eq, hfF_eq⟩
      · rw [hfT_eq, hfb] at heT
        simp only [List.map_cons, List.head?_cons, Option.some.injEq] at heT
        rw [hfF_eq, hfT_eq, hfb]
        by_cases h0 : e₀.id = b.id
        · simp only [h0, beq_self_eq_true, ↓reduceIte] at heT
          rw [← heT]
          exact ⟨fix bF, by simp [List.flatMap_cons, h0, fix, bF, sub, nb], by simp [fix, fixBlock, bF], by simpa [h0] using he₀_reach, rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte] at heT
          rw [← heT]
          exact ⟨fix e₀, by simp [List.flatMap_cons, h0, fix, sub], by simp [fix, fixBlock], he₀_reach, rfl⟩
      · rw [hfT_eq, hfb] at heT
        simp only [List.map_cons, List.head?_cons, Option.some.injEq] at heT
        rw [hfF_eq, hfT_eq, hfb]
        by_cases h0 : e₀.id = b.id
        · simp only [h0, beq_self_eq_true, ↓reduceIte] at heT
          rw [← heT]
          exact ⟨fix bF, by simp [List.flatMap_cons, h0, fix, bF, sub, nb], by simp [fix, fixBlock, bF], by simpa [h0] using he₀_reach, rfl⟩
        · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte] at heT
          rw [← heT]
          exact ⟨fix e₀, by simp [List.flatMap_cons, h0, fix, sub], by simp [fix, fixBlock], he₀_reach, rfl⟩
  obtain ⟨eF, heF, heF_id, heT_reach, hparams⟩ := hentry
  obtain ⟨o, ho, hr⟩ := hsim.run hblocks (s := (env₀, none, eF.id, st'))
    ⟨rfl, rfl, heF_id.symm, heT_reach, rfl⟩
  refine ⟨o, ⟨eF, env₀, heF, by change (HLang cx I).bindV {} fF.params args' = some env₀; rw [hparams]; exact hbind, ho⟩, Rel.eqWith_ref.2 ?_⟩
  rcases hr with ⟨x, rfl, hx⟩ | rfl
  · exact .inl ⟨x, rfl, hx⟩
  · exact .inr rfl

/-- `simple` keeps the function's name. -/
theorem simple_name {f g f' : HFunc} {s : InlineSite} (h : simple f g s = .ok f') : f'.name = f.name := by
  unfold simple at h
  obtain ⟨⟨b, pre, rs, args, post⟩, _, h⟩ := bind_ok h
  cases hgb : g.blocks with
  | nil => rw [hgb] at h; cases h
  | cons B rest =>
    cases rest with
    | cons _ _ => rw [hgb] at h; cases h
    | nil =>
      rw [hgb] at h; simp only at h
      have hfin : ∀ b' : HBlock,
          (if rs.isEmpty = true then
             pure { f with blocks := f.blocks.map fun X => if X.id == b.id then b' else X }
           else
             pure { f with blocks := f.blocks.map fun X =>
               let X := if X.id == b.id then b' else X
               ⟨X.id, X.phis.map (mapPhi (subst rs s.results)), X.body.map (HStmt.mapOps (subst rs s.results)),
                 X.term.mapOps (subst rs s.results)⟩ } : Except String HFunc) = .ok f' → f'.name = f.name := by
        intro b' hf; by_cases hrs : rs.isEmpty = true <;> simp only [hrs, Bool.false_eq_true, ↓reduceIte] at hf <;> cases hf <;> rfl
      cases hsh : s.shape with
      | full => rw [hsh] at h; cases h
      | remove =>
        rw [hsh] at h
        cases htm : B.term with
        | base t =>
          cases t with
          | ret os =>
            rw [htm] at h; simp only at h
            by_cases he : B.body.isEmpty = true
            · simp only [he, ↓reduceIte] at h; obtain ⟨b', _, hf⟩ := bind_ok h; exact hfin b' hf
            · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | _ => rw [htm] at h; cases h
        | _ => rw [htm] at h; cases h
      | splice =>
        rw [hsh] at h
        cases htm : B.term with
        | base t =>
          cases t with
          | ret os => rw [htm] at h; simp only at h; obtain ⟨b', _, hf⟩ := bind_ok h; exact hfin b' hf
          | _ => rw [htm] at h; cases h
        | _ => rw [htm] at h; cases h
      | spliceTerm =>
        rw [hsh] at h; simp only at h
        split at h
        · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h; cases h
        · simp only [Bool.not_false, Bool.and_true] at h
          split at h
          · split at h
            · obtain ⟨b', _, hf⟩ := bind_ok h; exact hfin b' hf
            · cases h
          · cases h

/-- The caller after a site, full or simple, refines the caller (for any valid dominator trees). -/
theorem rebuild_funcSimAtW {S : HSection} {f g f' : HFunc} {Tf Tg : Steps.DomTree} {s : InlineSite}
    (hg : S.module.func? s.callee = some g) (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true)
    (hc : rebuild S.module.structs f g s = .ok f') (I : Ethereum.ExecutionEnv) :
    FuncSimAt (HLang S.ctx I) (Rel.eq _) (ExecFunc (HLang S.ctx I) S.module.func?) f' f := by
  unfold rebuild at hc
  split at hc
  · exact full_funcSimAtW hg hpf hpg hc I
  · obtain ⟨fT, hsT, hc⟩ := bind_ok hc
    obtain ⟨_, hside, hc⟩ := bind_ok hc
    cases hc
    obtain ⟨fF, hF⟩ := simpleSideOk_full hside
    exact FuncSim.trans_at (simple_funcSim_full hpf hpg hsT hF)
      (full_funcSimAtW (s := fullOf f g s) (by rw [fullOf_callee]; exact hg) hpf hpg hF I)

/-- The caller after a site, full or simple, refines the caller, the input's calls answered by the module the callee is
    found in: a simple site's is a merge of the full form (`mergeH_funcSim`), which refines the caller
    (`full_funcSimAt`). -/
theorem rebuild_funcSimAt {S : HSection} {f g f' : HFunc} {s : InlineSite}
    (hg : S.module.func? s.callee = some g) (hpf : hPre f = true) (hpg : hPre g = true)
    (hc : rebuild S.module.structs f g s = .ok f') (I : Ethereum.ExecutionEnv) :
    FuncSimAt (HLang S.ctx I) (Rel.eq _) (ExecFunc (HLang S.ctx I) S.module.func?) f' f :=
  rebuild_funcSimAtW hg hpf hpg hc I

/-- The caller after a site keeps its name (for any valid dominator trees). -/
theorem rebuild_nameW {structs : List (String × List Ty)} {f g f' : HFunc} {Tf Tg : Steps.DomTree} {s : InlineSite}
    (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true) (hc : rebuild structs f g s = .ok f') :
    f'.name = f.name := by
  unfold rebuild at hc
  split at hc
  · exact full_nameW hpf hpg hc
  · obtain ⟨fT, hsT, hc⟩ := bind_ok hc
    obtain ⟨_, -, hc⟩ := bind_ok hc
    cases hc
    exact simple_name hsT

/-- The caller after a site keeps its name. -/
theorem rebuild_name {structs : List (String × List Ty)} {f g f' : HFunc} {s : InlineSite} (hpf : hPre f = true)
    (hpg : hPre g = true) (hc : rebuild structs f g s = .ok f') : f'.name = f.name :=
  rebuild_nameW hpf hpg hc

end Fe.Sonatina.Stage3.Place.Inline
