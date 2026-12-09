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

theorem full_rawW {structs : List (String × List Ty)} {f g f' : HFunc} {Tf Tg : Steps.DomTree} {s : InlineSite}
    (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true) (h : full structs f g s = .ok f') :
    ∃ R : Raw, R.OkW structs f g Tf Tg ∧ nameEq R.n s.callee = true ∧
      runsSrcDisjoint R.blks = true ∧ R.returns.Nodup ∧ (∀ φ ∈ R.cphis, inDst R.vals φ.dst = false) ∧
      (∀ q ∈ R.rs.zip R.res, freshOp (nextVal f) q.2 = false → ∀ x, q.2 = .var x →
        Steps.DomAt f.skel f.dom R.b.id R.pre.length x) ∧
      ((s.cont.isSome = true ∧ R.cont = s.cont ∧ f' = fraw f R) ∨
        (s.cont = none ∧ ∃ D, (∀ e, (R.blocks f).head? = some e → D.contains e.id = false) ∧
          f' = { fraw f R with blocks := deleteBlocks (R.blocks f) D })) := by
  rcases s with ⟨caller, callee, block, index, shape, sblocks, svalues, cont, returns, results⟩
  unfold full at h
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
    obtain ⟨bs, hdrop, h⟩ := bind_ok h
    cases h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hrr
    refine ⟨mk [], hbase [] (by simp [hrr.2]) (by simp [hrr.2]) (.inl ⟨rfl, hrr.1, hrr.2, rfl⟩), hn,
      hbd, by simp [mk, hrr.1], by simp [mk], by simp [mk, hrr.2], .inr ⟨rfl, ?_⟩⟩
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
              let blocks ← pure ((mk cphis).blocks f)
              pure { f with blocks := blocks }
            else do
              let blocks ← dropRegion ((mk cphis).blocks f) ((some cv).getD 4294967295)
              pure { f with blocks := blocks }
          | _ =>
            if (some cv).isSome = true then do
              let blocks ← pure ((mk cphis).blocks f)
              pure { f with blocks := blocks }
            else do
              let blocks ← dropRegion ((mk cphis).blocks f) ((some cv).getD 4294967295)
              pure { f with blocks := blocks } : Except String HFunc) = .ok f' → f' = fraw f (mk cphis) := by
      intro cphis h
      cases htr : b.term.succs.find? (fun x => (Option.map (fun S => S.phis.any trivialPhi) (f.block? x)).getD false) with
      | some x => rw [htr] at h; cases h
      | none =>
        rw [htr] at h
        simp only [Option.isSome_some, ↓reduceIte, pure_bind] at h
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
          ∀ x, results[i]'(by omega) = .var x → nextVal f ≤ x ∨
            Steps.useOk (Steps.defsOf f.skel) (Steps.domTree f.skel) b.id pre.length (.var x) = true := by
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
        by_cases h3 : nextVal f ≤ x
        · exact .inl h3
        · simp only [h3, ↓reduceIte] at hx
          by_cases h4 : Steps.useOk (Steps.defsOf f.skel) (Steps.domTree f.skel) b.id pre.length (.var x) = true
          · exact .inr h4
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hx; cases hx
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
      have hdom0 : ∀ q ∈ rs.zip results, freshOp (nextVal f) q.2 = false → ∀ x, q.2 = .var x →
          Steps.DomAt f.skel f.dom b.id pre.length x := by
        intro q hq hfr x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
        have hil : i < rs.length := by simp at hi; omega
        rw [List.getElem_zip] at hx hfr
        simp only at hx hfr
        rcases (hidx i hil).2.2 x hx with hlo | hok
        · rw [hx] at hfr; simp [freshOp, hlo] at hfr
        · exact Steps.useOk_sound (hPreWith_ids hpf) hok
      have hids : ∀ q ∈ rs.zip results, freshOp (nextVal f) q.2 = false → ∀ x, q.2 = .var x →
          x ∈ f.ids ∧ x ∉ rs.map (·.1) := fun q hq hfr x hx =>
        ⟨domAt_ids (hdom0 q hq hfr x hx), domAt_not_result hpf hbm hbody (hdom0 q hq hfr x hx)⟩
      exact ⟨mk [], hbase [] hin hids (.inr ⟨rfl, ⟨hlr, hmapped, .inl ⟨R1, blkR, os, hr1, rfl, hgR, hterm, hf2, hres⟩⟩⟩),
        hn, hbd, by simpa [mk, hr1], by simp [mk], hdom0, .inl ⟨rfl, rfl, rfl⟩⟩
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
        hn, hbd, by simpa using hrnd, hcnd, hdom0, .inl ⟨rfl, rfl, rfl⟩⟩

theorem full_raw {structs : List (String × List Ty)} {f g f' : HFunc} {s : InlineSite} (hpf : hPre f = true)
    (hpg : hPre g = true) (h : full structs f g s = .ok f') :
    ∃ R : Raw, R.Ok structs f g ∧ nameEq R.n s.callee = true ∧
      ((s.cont.isSome = true ∧ f' = fraw f R) ∨
        (s.cont = none ∧ ∃ D, (∀ e, (R.blocks f).head? = some e → D.contains e.id = false) ∧
          f' = { fraw f R with blocks := deleteBlocks (R.blocks f) D })) := by
  obtain ⟨R, hok, hn, -, -, -, hdom0, hcases⟩ := full_rawW (Tf := f.dom) (Tg := g.dom) hpf hpg h
  refine ⟨R, ⟨hok.mem, hok.body, hok.hpf, hok.hpg, hok.arity, hok.argOk, hok.vfresh, hok.bfresh, hok.cfresh,
    hok.entry, hok.copies, hdom0, hok.cont⟩, hn, ?_⟩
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
  obtain ⟨R, hok, hn, -, -, -, -, hcases⟩ := full_rawW hpf hpg hc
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
  obtain ⟨R, -, -, -, -, -, -, hcases⟩ := full_rawW hpf hpg hc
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

/-- The caller after a site, full or simple, refines the caller (for any valid dominator trees). -/
theorem rebuild_funcSimAtW {S : HSection} {f g f' : HFunc} {Tf Tg : Steps.DomTree} {s : InlineSite}
    (hg : S.module.func? s.callee = some g) (hpf : hPreWith f.skel Tf = true) (hpg : hPreWith g.skel Tg = true)
    (hc : rebuild S.module.structs f g s = .ok f') (I : Ethereum.ExecutionEnv) :
    FuncSimAt (HLang S.ctx I) (Rel.eq _) (ExecFunc (HLang S.ctx I) S.module.func?) f' f := by
  unfold rebuild at hc
  split at hc
  · exact full_funcSimAtW hg hpf hpg hc I
  · obtain ⟨fT, -, hc⟩ := bind_ok hc
    obtain ⟨fF, hF, hc⟩ := bind_ok hc
    by_cases hm : checkMergeH fF fT = true
    · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      cases hc
      exact FuncSim.trans_at (mergeH_funcSim hm S.ctx I)
        (full_funcSimAtW (s := fullOf f g s) (by rw [fullOf_callee]; exact hg) hpf hpg hF I)
    · simp only [hm, Bool.not_false, ↓reduceIte] at hc
      cases hc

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
  · obtain ⟨fT, -, hc⟩ := bind_ok hc
    obtain ⟨fF, hF, hc⟩ := bind_ok hc
    by_cases hm : checkMergeH fF fT = true
    · simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
      cases hc
      exact (checkMergeH_name hm).trans (full_nameW hpf hpg hF)
    · simp only [hm, Bool.not_false, ↓reduceIte] at hc
      cases hc

/-- The caller after a site keeps its name. -/
theorem rebuild_name {structs : List (String × List Ty)} {f g f' : HFunc} {s : InlineSite} (hpf : hPre f = true)
    (hpg : hPre g = true) (hc : rebuild structs f g s = .ok f') : f'.name = f.name :=
  rebuild_nameW hpf hpg hc

end Fe.Sonatina.Stage3.Place.Inline
