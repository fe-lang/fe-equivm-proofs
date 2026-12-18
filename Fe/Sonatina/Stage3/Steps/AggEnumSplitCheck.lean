import Fe.Sonatina.Stage3.Steps.AggEnumCheck

/-!
# Lightweight `AggEnumSplit` checker definitions

Pure executable definitions for enum-phi scalarization (`aggregate_scalarize`): an enum phi whose
incoming values are `enum.make`s is split into scalar tag and payload phis, `enum.assert_variant`
statements are dropped (`AggEnum.dropFunc`), reads of the enum phi (`enum.tag`, `enum.is_variant`,
`enum.extract`) are aliased to those scalar phis (or direct `enum.make` / `agg.make` reads), and
the dead enum makes, enum phis, and reads are removed (`AdceH`).

Zero dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.AggEnumSplit

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp aliasOpM mapFunc mapFuncM)
open Fe.Sonatina.Stage3.Place.AggAlias (srcOf srcOfM makesOf extractOf lost)
open Fe.Sonatina.Stage3.Place.AggSplit (mergePhis phiFrom phiIn)
open Fe.Sonatina.Stage3.Place.AggEnum (readOf keepOfM dropFunc dropsOkM)

/-- `f₁` with the new phis of `f₂` merged into each matching block (no new statements). -/
def addNew (f₁ f₂ : HFunc) : HFunc :=
  let bm₂ := f₂.blockMap
  { f₁ with blocks := f₁.blocks.map fun b =>
    match bm₂.find? b.id with
    | some b₂ => { b with phis := mergePhis b.phis b₂.phis }
    | none => b }

/-- Map from phi result id to `(block id, phi)`. -/
def phiBlkMap (g : HFunc) : Steps.NatMap (Nat × Phi) :=
  g.blocks.foldl (fun m b => b.phis.foldl (fun m φ => m.insert φ.dst (b.id, φ)) m) .empty

/-- Whether incoming edge `(a, pb)` of enum phi `φp` matches `φq` for enum read `s` (under `L`),
    using precomputed `NatMap`s `BM`, `EM`, `LM`. -/
def edgeMatchM (BM : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (EM : Steps.NatMap (Nat × List AggArg)) (LM : Steps.NatMap Operand)
    (s : HStmt) (φq : Phi) (a : Operand) (pb : Nat) : Bool :=
  match BM.find? pb, a with
  | some blkP, .var av =>
    (srcOfM LM av).any fun m =>
      (EM.find? m).any fun (V, args) =>
        useOk D Tr pb blkP.body.length (.var m) &&
        useOk D Tr pb blkP.body.length (.var av) &&
        match s.inst, s.dsts with
        | .enumTag _, [(_, .int W)] =>
          (phiFrom φq pb).any fun oIn =>
            aliasOpM LM oIn == .imm W V && useOk D Tr pb blkP.body.length oIn
        | .enumIsVariant _ V', [_] =>
          (phiFrom φq pb).any fun oIn =>
            aliasOpM LM oIn == .imm 1 (if V == V' then 1 else 0) && useOk D Tr pb blkP.body.length oIn
        | .enumExtract _ V' idx, [_] =>
          if V != V' then true
          else match args[idx]? with
            | some (.op om) =>
              (phiFrom φq pb).any fun oIn =>
                aliasOpM LM om == oIn &&
                useOk D Tr pb blkP.body.length om &&
                useOk D Tr pb blkP.body.length oIn
            | _ => false
        | _, _ => false
  | _, _ => false

/-- `edgeMatchM` with list lookups (for proof clarity). -/
def edgeMatch (g : HFunc) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (EM : List (Nat × Nat × List AggArg)) (L : List (Nat × Operand))
    (s : HStmt) (φq : Phi) (a : Operand) (pb : Nat) : Bool :=
  match g.block? pb, a with
  | some blkP, .var av =>
    (srcOf L av).any fun m =>
      (EM.lookup m).any fun (V, args) =>
        useOk D Tr pb blkP.body.length (.var m) &&
        useOk D Tr pb blkP.body.length (.var av) &&
        match s.inst, s.dsts with
        | .enumTag _, [(_, .int W)] =>
          (phiFrom φq pb).any fun oIn =>
            aliasOp L oIn == .imm W V && useOk D Tr pb blkP.body.length oIn
        | .enumIsVariant _ V', [_] =>
          (phiFrom φq pb).any fun oIn =>
            aliasOp L oIn == .imm 1 (if V == V' then 1 else 0) && useOk D Tr pb blkP.body.length oIn
        | .enumExtract _ V' idx, [_] =>
          if V != V' then true
          else match args[idx]? with
            | some (.op om) =>
              (phiFrom φq pb).any fun oIn =>
                aliasOp L om == oIn &&
                useOk D Tr pb blkP.body.length om &&
                useOk D Tr pb blkP.body.length oIn
            | _ => false
        | _, _ => false
  | _, _ => false

theorem edgeMatchM_eq (g : HFunc) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (L : List (Nat × Operand)) (s : HStmt) (φq : Phi) (a : Operand) (pb : Nat) :
    edgeMatchM g.blockMap D Tr (Steps.NatMap.ofList (AggEnum.makesOf g)) (Steps.NatMap.ofList L) s φq a pb =
      edgeMatch g D Tr (AggEnum.makesOf g) L s φq a pb := by
  unfold edgeMatchM edgeMatch
  rw [HFunc.blockMap_find?]
  cases g.block? pb with
  | none => rfl
  | some blkP =>
    cases a with
    | imm _ _ => rfl
    | var av =>
      simp only [AggAlias.srcOfM_eq, Steps.NatMap.find?_ofList, ImmFold.aliasOpM_eq]

/-- `v ↦ .var q` is a valid enum-phi read entry using precomputed `NatMap`s: `s` defines `v` as
    an enum read of `u` (which resolves to enum phi `p` in block `blk`), `q ≠ p` is a phi of `blk`,
    both `p` and `q` are in scope at `s`, and every incoming edge of `φp` matches `φq`. -/
def enumPhiOkM (dm : Steps.NatMap (Nat × Nat × HStmt)) (BM : Steps.NatMap HBlock)
    (PM : Steps.NatMap (Nat × Phi)) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (EM : Steps.NatMap (Nat × List AggArg)) (LM : Steps.NatMap Operand)
    (v : Nat) (o : Operand) : Bool :=
  match dm.find? v, o with
  | some (bid, k, s), .var q =>
    match readOf s with
    | some (v', u) =>
      v' == v &&
      (srcOfM LM u).any fun p =>
        match PM.find? p, PM.find? q with
        | some (blk, φp), some (blkQ, φq) =>
          blk == blkQ && q != p &&
          useOk D Tr bid k (.var p) &&
          useOk D Tr bid k (.var q) &&
          φp.incoming.all fun (a, pb) => edgeMatchM BM D Tr EM LM s φq a pb
        | _, _ => false
    | none => false
  | _, _ => false

/-- `enumPhiOk` with list lookups (for proof clarity). -/
def enumPhiOk (g : HFunc) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (EM : List (Nat × Nat × List AggArg)) (L : List (Nat × Operand))
    (v : Nat) (o : Operand) : Bool :=
  match o with
  | .imm _ _ => false
  | .var q =>
    g.blocks.any fun b => b.body.zipIdx.any fun (s, k) =>
      match readOf s with
      | some (v', u) =>
        v' == v &&
        (srcOf L u).any fun p =>
          g.blocks.any fun blk =>
            match blk.phis.find? (·.dst == p), blk.phis.find? (·.dst == q) with
            | some φp, some φq =>
              q != p &&
              useOk D Tr b.id k (.var p) &&
              useOk D Tr b.id k (.var q) &&
              φp.incoming.all fun (a, pb) => edgeMatch g D Tr EM L s φq a pb
            | _, _ => false
      | none => false

theorem phiBlkMap_mem {g : HFunc} {p blk : Nat} {φ : Phi}
    (h : (phiBlkMap g).find? p = some (blk, φ)) :
    ∃ b ∈ g.blocks, b.id = blk ∧ φ ∈ b.phis ∧ φ.dst = p := by
  have hfold : ∀ (bs : List HBlock) (acc : Steps.NatMap (Nat × Phi)),
      (bs.foldl (fun m b => b.phis.foldl (fun m φ => m.insert φ.dst (b.id, φ)) m) acc).find? p = some (blk, φ) →
      acc.find? p = some (blk, φ) ∨ ∃ b ∈ bs, b.id = blk ∧ φ ∈ b.phis ∧ φ.dst = p := by
    intro bs
    induction bs with
    | nil => intro acc h; exact .inl h
    | cons b bs ih =>
      intro acc h
      rcases ih _ h with h1 | ⟨b', hb', hrest⟩
      · have hphis : ∀ (ps : List Phi) (m : Steps.NatMap (Nat × Phi)),
            (ps.foldl (fun m φ => m.insert φ.dst (b.id, φ)) m).find? p = some (blk, φ) →
            m.find? p = some (blk, φ) ∨ (b.id = blk ∧ φ ∈ ps ∧ φ.dst = p) := by
          intro ps
          induction ps with
          | nil => intro m hm; exact .inl hm
          | cons ψ ps ihp =>
            intro m hm
            rcases ihp _ hm with h2 | ⟨hid, hmem, hdst⟩
            · rw [Steps.NatMap.find?_insert] at h2
              by_cases hp : p = ψ.dst
              · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
                obtain ⟨rfl, rfl⟩ := h2
                exact .inr ⟨rfl, List.mem_cons_self .., hp.symm⟩
              · simp only [hp, ↓reduceIte] at h2
                exact .inl h2
            · exact .inr ⟨hid, List.mem_cons_of_mem _ hmem, hdst⟩
        rcases hphis b.phis acc h1 with hacc | ⟨hid, hmem, hdst⟩
        · exact .inl hacc
        · exact .inr ⟨b, List.mem_cons_self .., hid, hmem, hdst⟩
      · exact .inr ⟨b', List.mem_cons_of_mem _ hb', hrest⟩
  rcases hfold g.blocks .empty h with hemp | hmem
  · simp [Steps.NatMap.find?_empty] at hemp
  · exact hmem

theorem find?_phi_of_mem {ps : List Phi} {φ : Phi} {q : Nat}
    (hnd : (ps.map (·.dst)).Nodup) (hm : φ ∈ ps) (hd : φ.dst = q) :
    ps.find? (·.dst == q) = some φ := by
  induction ps with
  | nil => cases hm
  | cons ψ ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp [hd]
    · have hne : (ψ.dst == q) = false := beq_eq_false_iff_ne.mpr fun h =>
        hnd.1 (h ▸ hd ▸ List.mem_map_of_mem hm')
      simp only [hne]
      exact ih hnd.2 hm'

theorem enumPhiOk_of_M {g : HFunc} {D : Steps.NatMap Steps.Def} {Tr : Steps.DomTree}
    {L : List (Nat × Operand)} {v : Nat} {o : Operand}
    (hnd : ∀ b ∈ g.blocks, (b.phis.map (·.dst)).Nodup)
    (hbn : (g.blocks.map (·.id)).Nodup)
    (h : enumPhiOkM g.defMap g.blockMap (phiBlkMap g) D Tr
      (Steps.NatMap.ofList (AggEnum.makesOf g)) (Steps.NatMap.ofList L) v o = true) :
    enumPhiOk g D Tr (AggEnum.makesOf g) L v o = true := by
  unfold enumPhiOkM at h
  cases ho : o with
  | imm _ _ => rw [ho] at h; cases hdm : g.defMap.find? v <;> simp [hdm] at h
  | var q =>
    rw [ho] at h
    cases hdm : g.defMap.find? v with
    | none => rw [hdm] at h; cases h
    | some qd =>
      obtain ⟨bid, k, s⟩ := qd
      rw [hdm] at h
      dsimp only at h
      obtain ⟨b, hbm, hbid, hget, _⟩ := HFunc.defMap_mem hdm
      subst hbid
      cases hr : readOf s with
      | none => rw [hr] at h; cases h
      | some t =>
        obtain ⟨v', u⟩ := t
        rw [hr] at h
        simp only [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true, AggAlias.srcOfM_eq] at h
        obtain ⟨rfl, p, hsrc, hrest⟩ := h
        cases hp1 : (phiBlkMap g).find? p with
        | none => simp [hp1] at hrest
        | some bp =>
          obtain ⟨blkId, φp⟩ := bp
          cases hp2 : (phiBlkMap g).find? q with
          | none => simp [hp1, hp2] at hrest
          | some bq =>
            obtain ⟨blkQId, φq⟩ := bq
            simp only [hp1, hp2, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hrest
            obtain ⟨⟨⟨⟨rfl, hqp⟩, hup⟩, huq⟩, hall⟩ := hrest
            obtain ⟨blk, hblkm, hblkid, hφpm, hφpd⟩ := phiBlkMap_mem hp1
            obtain ⟨blk₂, hblk₂m, hblk₂id, hφqm, hφqd⟩ := phiBlkMap_mem hp2
            have hblkeq : blk₂ = blk := by
              have hid : blk₂.id = blk.id := hblk₂id.trans hblkid.symm
              have hbi : ∀ (bs : List HBlock), (bs.map (·.id)).Nodup →
                  ∀ x ∈ bs, ∀ y ∈ bs, x.id = y.id → x = y := by
                intro bs
                induction bs with
                | nil => intro _ _ hx; cases hx
                | cons a as ihas =>
                  intro hnd' x hx y hy hxy
                  simp only [List.map_cons, List.nodup_cons] at hnd'
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · rcases List.mem_cons.mp hy with rfl | hy'
                    · rfl
                    · exact absurd (hxy ▸ List.mem_map_of_mem hy') hnd'.1
                  · rcases List.mem_cons.mp hy with rfl | hy'
                    · exact absurd (hxy.symm ▸ List.mem_map_of_mem hx') hnd'.1
                    · exact ihas hnd'.2 x hx' y hy' hxy
              exact hbi g.blocks hbn blk₂ hblk₂m blk hblkm hid
            subst blk₂
            have hfindP : blk.phis.find? (·.dst == p) = some φp :=
              find?_phi_of_mem (hnd blk hblkm) hφpm hφpd
            have hfindQ : blk.phis.find? (·.dst == q) = some φq :=
              find?_phi_of_mem (hnd blk hblkm) hφqm hφqd
            unfold enumPhiOk
            refine List.any_eq_true.mpr ⟨b, hbm, List.any_eq_true.mpr ⟨(s, k), List.mem_zipIdx_iff_getElem?.mpr hget, ?_⟩⟩
            dsimp only
            rw [hr]
            simp only [beq_self_eq_true, Bool.true_and, Option.any_eq_true]
            refine ⟨p, hsrc, List.any_eq_true.mpr ⟨blk, hblkm, ?_⟩⟩
            rw [hfindP, hfindQ]
            simp only [Bool.and_eq_true, bne_iff_ne]
            refine ⟨⟨⟨hqp, hup⟩, huq⟩, ?_⟩
            rw [List.all_eq_true] at hall ⊢
            intro x hx
            have hx' := hall x hx
            rwa [edgeMatchM_eq] at hx'

/-- Every entry of `L` is accepted by `AggAlias.entryOkM`, `AggEnum.enumOkM`, or `enumPhiOkM`. -/
def entriesOkM (dm : Steps.NatMap (Nat × Nat × HStmt)) (BM : Steps.NatMap HBlock)
    (PM : Steps.NatMap (Nat × Phi)) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (MM : Steps.NatMap (List AggArg)) (EM : Steps.NatMap (Nat × List AggArg))
    (LM : Steps.NatMap Operand) (L : List (Nat × Operand)) : Bool :=
  L.all fun (v, o) =>
    AggAlias.entryOkM dm D Tr MM LM v o ||
    AggEnum.enumOkM dm D Tr EM LM v o ||
    enumPhiOkM dm BM PM D Tr EM LM v o

/-! ## Untrusted inference of `L` from `g₁` and `f₂` -/

/-- Record operand replacements `(v ↦ q)` observed by comparing `g₁` and `f₂` at matching
    terminators, statements, and phis (hint for breaking ties among matching phis). -/
def useHints (g₁ f₂ : HFunc) : Steps.NatMap (List Nat) :=
  let addPair (m : Steps.NatMap (List Nat)) : Operand × Operand → Steps.NatMap (List Nat)
    | (.var v, .var q) =>
      if v == q then m else
      let cur := (m.find? v).getD []
      if cur.contains q then m else m.insert v (q :: cur)
    | _ => m
  let bm₂ := f₂.blockMap
  g₁.blocks.foldl (fun m b =>
    match bm₂.find? b.id with
    | none => m
    | some b₂ =>
      let m := (b.term.ops.zip b₂.term.ops).foldl addPair m
      let sm₂ := b₂.body.foldl (fun sm s => match s.dsts with
        | [(d, _)] => sm.insert d s
        | _ => sm) (Steps.NatMap.empty : Steps.NatMap HStmt)
      let m := b.body.foldl (fun m s => match s.dsts with
        | [(d, _)] => match sm₂.find? d with
          | some s₂ => (s.inst.ops.zip s₂.inst.ops).foldl addPair m
          | none => m
        | _ => m) m
      let pm₂ := b₂.phis.foldl (fun pm φ => pm.insert φ.dst φ) (Steps.NatMap.empty : Steps.NatMap Phi)
      b.phis.foldl (fun m φ => match pm₂.find? φ.dst with
        | some φ₂ => ((φ.incoming.map (·.1)).zip (φ₂.incoming.map (·.1))).foldl addPair m
        | none => m) m) .empty

/-- Infer the alias of a lost enum read `s` (either direct `enum.make` or an enum phi). -/
def resolveReadM (BM : Steps.NatMap HBlock) (PM : Steps.NatMap (Nat × Phi))
    (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (EM : Steps.NatMap (Nat × List AggArg)) (LM : Steps.NatMap Operand)
    (H : Steps.NatMap (List Nat)) (s : HStmt) : Option (Nat × Operand) :=
  match AggEnum.resolveM EM LM s with
  | some r => some r
  | none =>
    (readOf s).bind fun (v, u) =>
      (srcOfM LM u).bind fun p =>
        (PM.find? p).bind fun (blkId, φp) =>
          (BM.find? blkId).bind fun blk =>
            let matchesPhi (φq : Phi) : Bool :=
              φq.dst != p && φp.incoming.all fun (a, pb) => edgeMatchM BM D Tr EM LM s φq a pb
            let cands := blk.phis.filter matchesPhi
            let hinted := ((H.find? v).getD []).findSome? fun q =>
              cands.find? (·.dst == q)
            match hinted.orElse (fun _ => cands.head?) with
            | some φq => some (v, .var φq.dst)
            | none => none

/-- Iteratively infer aliases for lost struct extracts and lost enum reads. -/
def inferAuxM (BM : Steps.NatMap HBlock) (PM : Steps.NatMap (Nat × Phi))
    (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree)
    (MM : Steps.NatMap (List AggArg)) (EM : Steps.NatMap (Nat × List AggArg))
    (H : Steps.NatMap (List Nat))
    (lostExt : List (Nat × Nat × Nat)) (lostRd : List HStmt) :
    Nat → List (Nat × Operand) → List (Nat × Operand)
  | 0, L => L
  | n + 1, L =>
    let LM := Steps.NatMap.ofList L
    let L' := lostExt.filterMap (AggAlias.resolveM MM LM) ++
              lostRd.filterMap (resolveReadM BM PM D Tr EM LM H)
    if L' == L then L else inferAuxM BM PM D Tr MM EM H lostExt lostRd n L'

/-- Infer the alias list `L` for `g₁` and `f₂`. -/
def inferL (g₁ f₂ : HFunc) (D : Steps.NatMap Steps.Def) (Tr : Steps.DomTree) : List (Nat × Operand) :=
  let lostExt := lost g₁ f₂
  let lostRd := AggEnum.lostReads g₁ f₂
  let BM := g₁.blockMap
  let PM := phiBlkMap g₁
  let MM := Steps.NatMap.ofList (makesOf g₁)
  let EM := Steps.NatMap.ofList (AggEnum.makesOf g₁)
  let H := useHints g₁ f₂
  inferAuxM BM PM D Tr MM EM H lostExt lostRd (lostExt.length + lostRd.length + 1) []

/-! ## The checkers -/

/-- Witness-passing checker (reusing precomputed `L` and `DomTree` `Tr` for `g₁`), for kernel leaves. -/
def checkWitnessWithDom (structs : List (String × List Ty)) (globals : List HGlobal)
    (Tr : Steps.DomTree) (f₁ f₂ : HFunc) (L : List (Nat × Operand)) : Bool :=
  let g := addNew f₁ f₂
  if !AddFresh.addOkB f₁ g then false
  else
    let K := keepOfM f₂.blockMap
    let g₁ := dropFunc K g
    let sk := g₁.skel
    if !hPreWith sk Tr then false
    else
      let D := Steps.defsOf sk
      let DcM := Steps.NatMap.ofList g₁.decls
      if !dropsOkM DcM D Tr K g then false
      else
        let BM := g₁.blockMap
        let PM := phiBlkMap g₁
        let dm := g₁.defMap
        let MM := Steps.NatMap.ofList (makesOf g₁)
        let EM := Steps.NatMap.ofList (AggEnum.makesOf g₁)
        let LM := Steps.NatMap.ofList L
        entriesOkM dm BM PM D Tr MM EM LM L &&
        AdceH.checkFuncNoPre structs globals (mapFuncM L g₁) f₂

/-- Witness-passing checker computing `g₁.dom`. -/
def checkWitness (structs : List (String × List Ty)) (globals : List HGlobal)
    (f₁ f₂ : HFunc) (L : List (Nat × Operand)) : Bool :=
  let g := addNew f₁ f₂
  let K := keepOfM f₂.blockMap
  let g₁ := dropFunc K g
  checkWitnessWithDom structs globals g₁.dom f₁ f₂ L

/-- Full checker for one function pair `f₁ → f₂`. -/
def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Bool :=
  let g := addNew f₁ f₂
  if !AddFresh.addOkB f₁ g then false
  else
    let K := keepOfM f₂.blockMap
    let g₁ := dropFunc K g
    let Sc := DomScope.of g₁
    if !hPreWith Sc.skel Sc.dom then false
    else
      let D := Sc.defs
      let Tr := Sc.dom
      let DcM := Steps.NatMap.ofList g₁.decls
      if !dropsOkM DcM D Tr K g then false
      else
        let L := inferL g₁ f₂ D Tr
        let BM := g₁.blockMap
        let PM := phiBlkMap g₁
        let dm := g₁.defMap
        let MM := Steps.NatMap.ofList (makesOf g₁)
        let EM := Steps.NatMap.ofList (AggEnum.makesOf g₁)
        let LM := Steps.NatMap.ofList L
        entriesOkM dm BM PM D Tr MM EM LM L &&
        AdceH.checkFuncNoPre structs globals (mapFuncM L g₁) f₂

/-- Diagnostic reason why `checkFunc` refuses `f₁ → f₂`. -/
def whyFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f₁ f₂ : HFunc) : Option String :=
  let g := addNew f₁ f₂
  if !AddFresh.addOkB f₁ g then some "enum split: addNew failed AddFresh.addOkB"
  else
    let K := keepOfM f₂.blockMap
    let g₁ := dropFunc K g
    let Sc := DomScope.of g₁
    if !hPreWith Sc.skel Sc.dom then some "enum split: g₁ fails hPre"
    else
      let D := Sc.defs
      let Tr := Sc.dom
      let DcM := Steps.NatMap.ofList g₁.decls
      if !dropsOkM DcM D Tr K g then some "enum split: dropped enum.assert_variant check failed"
      else
        let L := inferL g₁ f₂ D Tr
        let BM := g₁.blockMap
        let PM := phiBlkMap g₁
        let dm := g₁.defMap
        let MM := Steps.NatMap.ofList (makesOf g₁)
        let EM := Steps.NatMap.ofList (AggEnum.makesOf g₁)
        let LM := Steps.NatMap.ofList L
        if !entriesOkM dm BM PM D Tr MM EM LM L then some "enum split: an inferred alias entry failed verification"
        else match AdceH.whyFunc structs globals (mapFuncM L g₁) f₂ with
          | some r => some s!"enum split: adce: {r}"
          | none => none

end Fe.Sonatina.Stage3.Place.AggEnumSplit
