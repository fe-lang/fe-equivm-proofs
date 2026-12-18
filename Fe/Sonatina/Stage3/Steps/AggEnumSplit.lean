import Fe.Sonatina.Stage3.Steps.AggEnum
import Fe.Sonatina.Stage3.Steps.AggEnumSplitCheck
import Fe.Sonatina.Stage3.Steps.MapFuncPre
import Fe.Sonatina.Stage3.Steps.PairStep

/-!
# Soundness of `AggEnumSplit`: enum-phi scalarization (`aggregate_scalarize`)

Proves `AggEnumSplit.checkWitnessWithDom_sound`, `checkWitness_sound`, `checkFunc_sound`, and
`checkUpdate_sound` via four hops:

1. `AddFresh.addFresh_sim`: add the new scalar tag and payload phis from `f₂` (`addNew`);
2. `AggEnum.dropSimW`: drop removed `enum.assert_variant` statements (`AggEnum.dropFunc`);
3. `AliasGen.aliasSim_genW`: alias direct struct/enum reads and enum-phi reads (`enum.tag`,
   `enum.is_variant`, `enum.extract`) to the new scalar phis;
4. `AdceH.checkFuncNoPre_sound`: remove the now-dead enum makes, enum phis, and reads.
-/

namespace Fe.Sonatina.Stage3.Place.AggEnumSplit

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Steps (DomAt UniqueDefs DefinedIn useOk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AggAlias (srcOf makesOf)
open Fe.Sonatina.Stage3.Place.AggSplit (phiFrom phiIn enter_phi phiFrom_eval)
open Fe.Sonatina.Stage3.Place.AggEnum (readOf readOf_inst enumSpec)
open Fe.Sonatina.Stage3.Place.DefFacts (DefPointW DefBlkW)
open Fe.Sonatina.Stage3.Place.AliasGen (AliasPointW DefLocatedW LocatedDefW same_stmt mem_of_idx
  completes_of_idx stmt_dsts_nodup phiAt_of_hblock)
open Fe.Sonatina.Stage3.Place.MemLeg (hblock?_of_memW ops_domAtW uniqueDefs_ofW stmtAt_of_hblock)

/-! ## Helper lemmas for `DomTree`-parameterized enum makes -/

theorem mem_makesOfW {f : HFunc} {Tr : Steps.DomTree} (hP : hPreWith f.skel Tr = true)
    {u V : Nat} {args : List AggArg} (h : (u, V, args) ∈ AggEnum.makesOf f) :
    ∃ (ba ka : Nat) (blk : HBlock) (E : String) (ty : Ty), f.block? ba = some blk ∧
      blk.body[ka]? = some (⟨[(u, ty)], .enumMake E V args⟩ : HStmt) := by
  obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp h
  obtain ⟨s, hs, hm⟩ := List.mem_filterMap.mp h
  rcases s with ⟨ds, i⟩
  rcases ds with _ | ⟨⟨u', ty⟩, _ | ⟨d₂, ds⟩⟩
  · simp at hm
  · cases i with
    | enumMake E V' args' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl⟩ := hm
      obtain ⟨ka, hka⟩ := List.mem_iff_getElem?.mp hs
      exact ⟨b.id, ka, b, E, ty, hblock?_of_memW hP hb, hka⟩
    | _ => simp at hm
  · simp at hm

theorem make_valW {c : H.Ctx} {g : HFunc} {Tr : Steps.DomTree} (hP : hPreWith g.skel Tr = true)
    {b k : Nat} {e : HEnv} {st : H.State} (hd : DefPointW (enumSpec c) g Tr b k e st)
    {u V : Nat} {args : List AggArg} (hm : (AggEnum.makesOf g).lookup u = some (V, args))
    (hdu : DomAt g.skel Tr b k u) :
    ∃ vs tb, args.mapM (H.evalAggArg c e) = some vs ∧ e[u]? = some (.agg [.int tb V, .agg vs]) := by
  obtain ⟨ba, ka, blkm, E, ty, hbm, hsm⟩ := mem_makesOfW hP (Steps.mem_of_lookup hm)
  obtain ⟨-, w₀, hw₀, hv₀⟩ := hd ba ka blkm _ hbm hsm rfl u (by simp) hdu
  simp only [enumSpec] at hv₀
  cases hvs : args.mapM (H.evalAggArg c e) with
  | none => simp [hvs] at hv₀
  | some vs =>
    cases htb : enumTagBits c.structs E with
    | none => simp [hvs, htb] at hv₀
    | some tb =>
      simp only [hvs, htb, Option.bind_some, Option.map_some, Option.some.injEq] at hv₀
      exact ⟨vs, tb, rfl, by rw [hw₀, hv₀]⟩

theorem phis_nodupW {g : HFunc} {Tr : Steps.DomTree} (hP : hPreWith g.skel Tr = true)
    {blk : Nat} {b : HBlock} (hb : g.block? blk = some b) : (b.phis.map (·.dst)).Nodup := by
  have hmem : b.skel ∈ g.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
  simpa [H.HBlock.skel] using (uniqueDefs_ofW hP).phis hmem

theorem blocks_nodupW {g : HFunc} {Tr : Steps.DomTree} (hP : hPreWith g.skel Tr = true) :
    (g.blocks.map (·.id)).Nodup := by
  simpa [HFunc.skel, HBlock.skel, List.map_map, Function.comp_def] using hPreWith_ids hP

/-! ## Direct enum-make read entries (`EnumEntryW`) -/

def EnumEntryW (g : HFunc) (Tr : Steps.DomTree) (L : List (Nat × Operand)) (v : Nat) (o : Operand) : Prop :=
  ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (u a V : Nat) (args : List AggArg), g.block? b = some blk ∧
    blk.body[k]? = some s ∧ readOf s = some (v, u) ∧ srcOf L u = some a ∧
    (AggEnum.makesOf g).lookup a = some (V, args) ∧ AggEnum.aliasOf L s V args = some o ∧
    DomAt g.skel Tr b k a ∧ (∀ x, o = .var x → DomAt g.skel Tr b k x) ∧
    ∀ om, AggEnum.fieldOf s args = some om → ∀ x, om = .var x → DomAt g.skel Tr b k x

theorem enumEntryW_of_enumOk {g : HFunc} {Tr : Steps.DomTree} (hP : hPreWith g.skel Tr = true)
    {L : List (Nat × Operand)} {v : Nat} {o : Operand}
    (h : AggEnum.enumOk g (Steps.defsOf g.skel) Tr (AggEnum.makesOf g) L v o = true) :
    EnumEntryW g Tr L v o := by
  obtain ⟨blk, hblk, hk⟩ := List.any_eq_true.mp h
  obtain ⟨⟨s, k⟩, hsk, hm⟩ := List.any_eq_true.mp hk
  have hs : blk.body[k]? = some s := List.mem_zipIdx_iff_getElem?.mp hsk
  cases hrd : readOf s with
  | none => simp [hrd] at hm
  | some t =>
    obtain ⟨v', u⟩ := t
    simp only [hrd, Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨rfl, hm⟩ := hm
    cases hsrc : srcOf L u with
    | none => simp [hsrc] at hm
    | some a =>
      simp only [hsrc, Option.any_some] at hm
      cases hlk : (AggEnum.makesOf g).lookup a with
      | none => simp [hlk] at hm
      | some m =>
        obtain ⟨V, args⟩ := m
        simp only [hlk, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hm
        obtain ⟨⟨⟨hao, hua⟩, huo⟩, hf⟩ := hm
        refine ⟨blk.id, k, blk, s, u, a, V, args, hblock?_of_memW hP hblk, hs, hrd, hsrc, hlk, hao,
          AggAlias.useOk_domW hP hua a rfl, AggAlias.useOk_domW hP huo, fun om hom => ?_⟩
        rw [hom, Option.all_some] at hf
        exact AggAlias.useOk_domW hP hf

theorem enumEntryW_defLocatedW {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)} {v : Nat} {o : Operand}
    (hE : EnumEntryW g Tr L v o) : DefLocatedW g Tr v o := by
  obtain ⟨b, k, blk, s, u, a, V, args, hb, hs, hrd, -, -, -, -, hdo, -⟩ := hE
  obtain ⟨ty, hd, -⟩ := readOf_inst hrd
  exact ⟨b, k, blk, s, hb, hs, by simp [hd], fun _ => hdo⟩

theorem hid_enumW {c : H.Ctx} {I : ExecutionEnv} {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith g.skel Tr = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hr : (Tr.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {st st₁ : H.State} {vals : List H.Val}
    (hα : AliasPointW g Tr L b k e) (hd : DefPointW (enumSpec c) g Tr b k e st)
    (hst : HStep c I e st s (.ok vals st₁)) (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    {v : Nat} {o : Operand} (hE : EnumEntryW g Tr L v o) :
    ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v → ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w := by
  intro j hj
  obtain ⟨b₀, k₀, blk₀, s₀, u, a, V, args, hb₀, hs₀, hrd, hsrc, hlk, hao, hda, hdo, hdf⟩ := hE
  obtain ⟨tyv, hdv, hinst⟩ := readOf_inst hrd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hb₀ hs₀ (by simp [hdv]) hb hs (mem_of_idx hj)
  obtain rfl : j = 0 := by
    rw [hdv] at hj
    cases j with
    | zero => rfl
    | succ j => simp at hj
  have hdomU : DomAt g.skel Tr b k u :=
    ops_domAtW hP hb hr hs (.var u) (by
      rw [← MemLeg.HInst.ops_eq_args]; rcases hinst with h | ⟨V', h⟩ | ⟨V', k', h⟩ <;> simp [h, HInst.ops]) u rfl
  obtain ⟨vs, tb, hvs, hea⟩ := make_valW hP hd hlk hda
  have heu : e[u]? = some (.agg [.int tb V, .agg vs]) := by
    rcases AggAlias.srcOf_cases hsrc with ⟨-, rfl⟩ | hl
    · exact hea
    · obtain ⟨val, h1, h2⟩ := hα u (.var a) hl hdomU fun x hx => by cases hx; exact hda
      rw [h1]
      simpa [H.evalOp, hea] using h2.symm
  cases hst with
  | ok hi =>
    rcases hinst with h | ⟨V', h⟩ | ⟨V', k', h⟩ <;> rw [h] at hi
    · simp only [H.stepInst, H.evalOp, heu, H.Val.enumParts, IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      rw [hdv] at hbv
      cases tyv with
      | int W =>
        simp only [AggEnum.aliasOf, hdv, h, Option.some.injEq] at hao
        subst hao
        have hfit : (H.Val.int tb V).fitsIn c.structs (.int W) = true := by
          simp only [H.bindVals] at hbv
          split at hbv
          · next hc => simpa using hc
          · cases hbv
        simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at hfit
        obtain ⟨rfl, -⟩ := hfit
        exact ⟨_, rfl, rfl⟩
      | _ => simp [AggEnum.aliasOf, hdv, h] at hao
    · simp only [H.stepInst, H.evalOp, heu, H.Val.enumParts, IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      simp only [AggEnum.aliasOf, hdv, h, Option.some.injEq] at hao
      subst hao
      exact ⟨_, rfl, rfl⟩
    · simp only [H.stepInst, H.evalOp, heu, H.Val.enumParts] at hi
      split at hi
      · split at hi
        · next x hx =>
          simp only [IRes.ok.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          have hfo : AggEnum.fieldOf s args = (match args[k']? with | some (.op o) => some o | _ => none) := by
            simp only [AggEnum.fieldOf, h]; rfl
          simp only [AggEnum.aliasOf, hdv, h, Option.map_eq_some_iff] at hao
          obtain ⟨om, hom, rfl⟩ := hao
          rw [hfo] at hom
          have hag : args[k']? = some (.op om) := by
            split at hom
            · next o' h' => cases hom; exact h'
            · cases hom
          obtain ⟨w', hw', hev⟩ := AggAlias.mapM_getElem? _ hvs hag
          rw [hx] at hw'
          cases hw'
          refine ⟨_, rfl, ?_⟩
          have hfo' : AggEnum.fieldOf s args = some om := by rw [hfo, hag]
          have hdomOm := hdf om hfo'
          have hev' : H.evalOp e om = some x := by simpa [H.evalAggArg] using hev
          cases hom' : om with
          | imm bits n =>
            rw [hom'] at hev'
            simpa [aliasOp, H.evalOp] using hev'
          | var z =>
            rw [hom'] at hev' hdomOm hdo
            simp only [aliasOp]
            cases hzl : L.lookup z with
            | none => simpa [H.evalOp] using hev'
            | some o' =>
              obtain ⟨val, h1, h2⟩ := hα z o' hzl (hdomOm z rfl) (by
                simpa [aliasOp, hzl] using hdo)
              have hzx : e[z]? = some x := hev'
              rw [hzx] at h1
              cases h1
              simpa [hzl] using h2
        · cases hi
      · cases hi
  | alloca hs' => rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hs' <;> cases hs'
  | objAlloc hs' => rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hs' <;> cases hs'
  | malloc hs' => rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hs' <;> cases hs'

theorem enumEntryW_not_call {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith g.skel Tr = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hs : blk.body[k]? = some s) {callee : String} {as : List Operand}
    (hsi : s.inst = .base (.call callee as)) {v : Nat} {o : Operand} (hE : EnumEntryW g Tr L v o)
    (hv : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨b₀, k₀, blk₀, s₀, u, -, -, -, hb₀, hs₀, hrd, -⟩ := hE
  obtain ⟨ty, hdv, hinst⟩ := readOf_inst hrd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hb₀ hs₀ (by simp [hdv]) hb hs hv
  rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hsi <;> cases hsi

/-! ## Enum-phi read entries (`EnumPhiEntryW`) -/

/-- Semantics of `edgeMatch` for an incoming edge `(a, pb)` of enum phi `φp` and scalar phi `φq`. -/
def EdgeMatchSem (g : HFunc) (Tr : Steps.DomTree) (L : List (Nat × Operand))
    (s : HStmt) (φq : Phi) (a : Operand) (pb : Nat) : Prop :=
  ∃ (blkP : HBlock) (av m V : Nat) (args : List AggArg),
    g.block? pb = some blkP ∧ a = .var av ∧ srcOf L av = some m ∧
    (AggEnum.makesOf g).lookup m = some (V, args) ∧
    DomAt g.skel Tr pb blkP.body.length m ∧ DomAt g.skel Tr pb blkP.body.length av ∧
    (match s.inst, s.dsts with
     | .enumTag _, [(_, .int W)] =>
       ∃ oIn, phiFrom φq pb = some oIn ∧ aliasOp L oIn = .imm W V ∧
         ∀ x, oIn = .var x → DomAt g.skel Tr pb blkP.body.length x
     | .enumIsVariant _ V', [_] =>
       ∃ oIn, phiFrom φq pb = some oIn ∧ aliasOp L oIn = .imm 1 (if V == V' then 1 else 0) ∧
         ∀ x, oIn = .var x → DomAt g.skel Tr pb blkP.body.length x
     | .enumExtract _ V' idx, [_] =>
       V = V' →
         ∃ om oIn, args[idx]? = some (.op om) ∧ phiFrom φq pb = some oIn ∧
           aliasOp L om = oIn ∧
           (∀ x, om = .var x → DomAt g.skel Tr pb blkP.body.length x) ∧
           (∀ x, oIn = .var x → DomAt g.skel Tr pb blkP.body.length x)
     | _, _ => False)

theorem edgeMatch_sem {g : HFunc} {Tr : Steps.DomTree} (hP : hPreWith g.skel Tr = true)
    {L : List (Nat × Operand)} {s : HStmt} {φq : Phi} {a : Operand} {pb : Nat}
    (h : edgeMatch g (Steps.defsOf g.skel) Tr (AggEnum.makesOf g) L s φq a pb = true) :
    EdgeMatchSem g Tr L s φq a pb := by
  unfold edgeMatch at h
  cases hbp : g.block? pb with
  | none => rw [hbp] at h; cases h
  | some blkP =>
    cases a with
    | imm _ _ => rw [hbp] at h; cases h
    | var av =>
      rw [hbp] at h
      simp only [Option.any_eq_true, Bool.and_eq_true] at h
      obtain ⟨m, hsrc, ⟨V, args⟩, hlk, ⟨hm, hav⟩, hrest⟩ := h
      refine ⟨blkP, av, m, V, args, hbp, rfl, hsrc, hlk,
        AggAlias.useOk_domW hP hm m rfl, AggAlias.useOk_domW hP hav av rfl, ?_⟩
      rcases s with ⟨ds, i⟩
      cases i with
      | enumTag _ =>
        rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩ <;> try simp at hrest
        cases ty with
        | int W =>
          simp only [Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrest
          obtain ⟨oIn, hpf, hal, hu⟩ := hrest
          exact ⟨oIn, hpf, hal, AggAlias.useOk_domW hP hu⟩
        | _ => simp at hrest
      | enumIsVariant _ V' =>
        rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩ <;> try simp at hrest
        simp only [Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrest
        obtain ⟨oIn, hpf, hal, hu⟩ := hrest
        exact ⟨oIn, hpf, by simpa using hal, AggAlias.useOk_domW hP hu⟩
      | enumExtract _ V' idx =>
        rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
        · simp at hrest
        · intro hvv
          subst hvv
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hrest
          cases harg : args[idx]? with
          | none => rw [harg] at hrest; cases hrest
          | some ar =>
            cases ar with
            | zero _ => rw [harg] at hrest; cases hrest
            | op om =>
              rw [harg] at hrest
              simp only [Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hrest
              obtain ⟨oIn, hpf, ⟨hal, hom⟩, hoin⟩ := hrest
              exact ⟨om, oIn, rfl, hpf, hal, AggAlias.useOk_domW hP hom, AggAlias.useOk_domW hP hoin⟩
        · simp at hrest
      | _ => rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩ <;> simp at hrest

/-- An enum-phi read entry: `v` is the result of `s` at `(b, k)` reading `u` (which resolves to
    enum phi `p` in block `blk`), `o = .var q` where `q ≠ p` is a phi of `blk`, both `p` and `q`
    dominate `(b, k)`, and every incoming edge of `φp` matches `φq`. -/
def EnumPhiEntryW (g : HFunc) (Tr : Steps.DomTree) (L : List (Nat × Operand)) (v : Nat) (o : Operand) : Prop :=
  ∃ (b k : Nat) (blkB : HBlock) (s : HStmt) (u p q blkId : Nat) (blkP : HBlock) (φp φq : Phi),
    o = .var q ∧ g.block? b = some blkB ∧ blkB.body[k]? = some s ∧ readOf s = some (v, u) ∧
    srcOf L u = some p ∧ g.block? blkId = some blkP ∧
    blkP.phis.find? (·.dst == p) = some φp ∧ blkP.phis.find? (·.dst == q) = some φq ∧
    q ≠ p ∧ DomAt g.skel Tr b k p ∧ DomAt g.skel Tr b k q ∧
    ∀ e ∈ φp.incoming, EdgeMatchSem g Tr L s φq e.1 e.2

theorem enumPhiEntryW_of_enumPhiOk {g : HFunc} {Tr : Steps.DomTree} (hP : hPreWith g.skel Tr = true)
    {L : List (Nat × Operand)} {v : Nat} {o : Operand}
    (h : enumPhiOk g (Steps.defsOf g.skel) Tr (AggEnum.makesOf g) L v o = true) :
    EnumPhiEntryW g Tr L v o := by
  cases o with
  | imm _ _ => simp [enumPhiOk] at h
  | var q =>
    unfold enumPhiOk at h
    obtain ⟨blkB, hbm, hk⟩ := List.any_eq_true.mp h
    obtain ⟨⟨s, k⟩, hsk, hm⟩ := List.any_eq_true.mp hk
    have hs : blkB.body[k]? = some s := List.mem_zipIdx_iff_getElem?.mp hsk
    cases hrd : readOf s with
    | none => simp [hrd] at hm
    | some t =>
      obtain ⟨v', u⟩ := t
      simp only [hrd, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at hm
      obtain ⟨rfl, p, hsrc, hblk⟩ := hm
      obtain ⟨blkP, hblkm, hmatch⟩ := List.any_eq_true.mp hblk
      cases hfp : blkP.phis.find? (·.dst == p) with
      | none => rw [hfp] at hmatch; simp at hmatch
      | some φp =>
        cases hfq : blkP.phis.find? (·.dst == q) with
        | none => rw [hfp, hfq] at hmatch; simp at hmatch
        | some φq =>
          rw [hfp, hfq] at hmatch
          simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at hmatch
          obtain ⟨⟨⟨hqp, hup⟩, huq⟩, hall⟩ := hmatch
          exact ⟨blkB.id, k, blkB, s, u, p, q, blkP.id, blkP, φp, φq, rfl,
            hblock?_of_memW hP hbm, hs, hrd, hsrc, hblock?_of_memW hP hblkm, hfp, hfq, hqp,
            AggAlias.useOk_domW hP hup p rfl, AggAlias.useOk_domW hP huq q rfl,
            fun e he => edgeMatch_sem hP (hall e he)⟩

theorem enumPhiEntryW_defLocatedW {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    {v : Nat} {o : Operand} (hE : EnumPhiEntryW g Tr L v o) : DefLocatedW g Tr v o := by
  obtain ⟨b, k, blkB, s, u, p, q, -, -, -, -, rfl, hb, hs, hrd, -, -, -, -, -, -, hdq, -⟩ := hE
  obtain ⟨ty, hd, -⟩ := readOf_inst hrd
  exact ⟨b, k, blkB, s, hb, hs, by simp [hd], fun _ x hx => by cases hx; exact hdq⟩

theorem enumPhiEntryW_not_call {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith g.skel Tr = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hs : blk.body[k]? = some s) {callee : String} {as : List Operand}
    (hsi : s.inst = .base (.call callee as)) {v : Nat} {o : Operand} (hE : EnumPhiEntryW g Tr L v o)
    (hv : v ∈ s.dsts.map (·.1)) : False := by
  obtain ⟨b₀, k₀, blk₀, s₀, u, -, -, -, -, -, -, -, hb₀, hs₀, hrd, -⟩ := hE
  obtain ⟨ty, hdv, hinst⟩ := readOf_inst hrd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hb₀ hs₀ (by simp [hdv]) hb hs hv
  rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hsi <;> cases hsi

/-! ## Well-formedness of `L` and the enum-phi invariant along a run -/

/-- Well-formedness of `L`: every entry is an `AggAlias.EntryW`, `EnumEntryW`, or `EnumPhiEntryW`. -/
def WfW (g : HFunc) (Tr : Steps.DomTree) (L : List (Nat × Operand)) : Prop :=
  ∀ v o, L.lookup v = some o →
    AggAlias.EntryW g Tr L v o ∨ EnumEntryW g Tr L v o ∨ EnumPhiEntryW g Tr L v o

theorem WfW.locatedDefW {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hW : WfW g Tr L) : LocatedDefW g Tr L := fun v o hl => by
  rcases hW v o hl with hA | hE | hP
  · obtain ⟨b, k, blk, s, u, j, a, om, ba, ka, blkm, T, ty, args, hb, hs, hx, -, -, -, -, -, -, -, hdo⟩ := hA
    exact ⟨b, k, blk, s, hb, hs, by simp [AggAlias.extractOf_dsts hx], fun _ => hdo⟩
  · exact enumEntryW_defLocatedW hE
  · exact enumPhiEntryW_defLocatedW hP

/-- What holds of an enum-phi entry's `(p, q)` in environment `e`: `p` holds an enum value
    `.agg [.int tb V, .agg vs]`, and `q` holds the tag / is-variant bit / extracted field (when `V = V'`). -/
def EnumPhiFact (s : HStmt) (p q : Nat) (e : HEnv) : Prop :=
  ∃ (V tb : Nat) (vs : List H.Val),
    e[p]? = some (.agg [.int tb V, .agg vs]) ∧
    match s.inst, s.dsts with
    | .enumTag _, [(_, .int W)] => e[q]? = some (.int W V)
    | .enumIsVariant _ V', [_] => e[q]? = some (.int 1 (if V == V' then 1 else 0))
    | .enumExtract _ V' idx, [_] => V = V' → ∃ w, vs[idx]? = some w ∧ e[q]? = some w
    | _, _ => False

/-- What holds at the end of predecessor `pb` for an enum-phi entry `(s, φp, φq)`: if `φp` has
    an incoming operand `a` from `pb`, it evaluates to `.agg [.int tb V, .agg vs]`, and `φq`'s
    incoming from `pb` evaluates to the matching scalar value. -/
def EnumEdgeFact (s : HStmt) (φp φq : Phi) (pb : Nat) (e : HEnv) : Prop :=
  ∀ a, phiFrom φp pb = some a →
    ∃ (V tb : Nat) (vs : List H.Val),
      H.evalOp e a = some (.agg [.int tb V, .agg vs]) ∧
      match s.inst, s.dsts with
      | .enumTag _, [(_, .int W)] =>
        (phiFrom φq pb).bind (H.evalOp e) = some (.int W V)
      | .enumIsVariant _ V', [_] =>
        (phiFrom φq pb).bind (H.evalOp e) = some (.int 1 (if V == V' then 1 else 0))
      | .enumExtract _ V' idx, [_] =>
        V = V' → ∃ w, vs[idx]? = some w ∧ (phiFrom φq pb).bind (H.evalOp e) = some w
      | _, _ => False

/-- At point `(b, k)`, every enum-phi entry whose phi `p` dominates `(b, k)` satisfies `EnumPhiFact`. -/
def EnumPhiPt (g : HFunc) (Tr : Steps.DomTree) (L : List (Nat × Operand)) (b k : Nat) (e : HEnv) : Prop :=
  ∀ (s : HStmt) (p q blkId : Nat) (blkP : HBlock) (φp φq : Phi),
    g.block? blkId = some blkP →
    blkP.phis.find? (·.dst == p) = some φp →
    blkP.phis.find? (·.dst == q) = some φq →
    q ≠ p →
    (∀ ed ∈ φp.incoming, EdgeMatchSem g Tr L s φq ed.1 ed.2) →
    DomAt g.skel Tr b k p →
    EnumPhiFact s p q e

/-- At entry from `prev`, every enum-phi entry whose phi block `blkId` is an ancestor of `prev` satisfies `EnumPhiFact`. -/
def EnumPhiBlk (g : HFunc) (Tr : Steps.DomTree) (L : List (Nat × Operand)) (e : HEnv) (prev : Option Nat) : Prop :=
  ∀ p0, prev = some p0 →
    ∀ (s : HStmt) (p q blkId : Nat) (blkP : HBlock) (φp φq : Phi),
      g.block? blkId = some blkP →
      blkP.phis.find? (·.dst == p) = some φp →
      blkP.phis.find? (·.dst == q) = some φq →
      q ≠ p →
      (∀ ed ∈ φp.incoming, EdgeMatchSem g Tr L s φq ed.1 ed.2) →
      Tr.Anc blkId p0 →
      EnumPhiFact s p q e

/-- At entry to `b` from `prev = some p0`, every enum-phi entry located in `b` satisfies `EnumEdgeFact` at `p0`. -/
def EnumEdgeBlk (g : HFunc) (Tr : Steps.DomTree) (L : List (Nat × Operand)) (e : HEnv) (prev : Option Nat) (b : Nat) : Prop :=
  ∀ p0, prev = some p0 →
    ∀ (s : HStmt) (p q : Nat) (blkP : HBlock) (φp φq : Phi),
      g.block? b = some blkP →
      blkP.phis.find? (·.dst == p) = some φp →
      blkP.phis.find? (·.dst == q) = some φq →
      q ≠ p →
      (∀ ed ∈ φp.incoming, EdgeMatchSem g Tr L s φq ed.1 ed.2) →
      EnumEdgeFact s φp φq p0 e

theorem evalOp_of_alias_immW {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    {b k : Nat} {e : HEnv} (hα : AliasPointW g Tr L b k e) {o : Operand} {W n : Nat}
    (hal : aliasOp L o = .imm W n) (hdom : ∀ x, o = .var x → DomAt g.skel Tr b k x) :
    H.evalOp e o = some (.int W n) := by
  cases o with
  | imm bits m =>
    simp only [aliasOp, Operand.imm.injEq] at hal
    obtain ⟨rfl, rfl⟩ := hal
    rfl
  | var x =>
    simp only [aliasOp] at hal
    cases hl : L.lookup x with
    | none => rw [hl] at hal; cases hal
    | some o' =>
      rw [hl] at hal
      subst hal
      obtain ⟨val, h1, h2⟩ := hα x (.imm W n) hl (hdom x rfl) (fun _ h => by cases h)
      simp only [H.evalOp, Option.some.injEq] at h2
      subst h2
      exact h1

theorem evalOp_alias_eqW {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    {b k : Nat} {e : HEnv} (hα : AliasPointW g Tr L b k e) {om oIn : Operand}
    (hal : aliasOp L om = oIn)
    (hdomM : ∀ x, om = .var x → DomAt g.skel Tr b k x)
    (hdomI : ∀ x, oIn = .var x → DomAt g.skel Tr b k x)
    {w : H.Val} (hw : H.evalOp e om = some w) :
    H.evalOp e oIn = some w := by
  subst hal
  cases om with
  | imm _ _ => simpa [aliasOp] using hw
  | var z =>
    simp only [aliasOp] at hdomI ⊢
    cases hl : L.lookup z with
    | none => simpa using hw
    | some o' =>
      obtain ⟨val, h1, h2⟩ := hα z o' hl (hdomM z rfl) (by simpa [hl] using hdomI)
      have hzw : e[z]? = some w := hw
      rw [hzw] at h1
      cases h1
      simpa [hl] using h2

/-- At the end of block `p0`, `EnumEdgeFact` holds for any enum-phi entry whose edges satisfy `EdgeMatchSem`. -/
theorem enumEdgeFact_of {c : H.Ctx} {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith g.skel Tr = true) {s : HStmt} {φp φq : Phi}
    (hedges : ∀ ed ∈ φp.incoming, EdgeMatchSem g Tr L s φq ed.1 ed.2)
    {p0 : Nat} {blk0 : HBlock} (hb0 : g.block? p0 = some blk0) {e : HEnv} {st : H.State}
    (hα : AliasPointW g Tr L p0 blk0.body.length e)
    (hd : DefPointW (enumSpec c) g Tr p0 blk0.body.length e st) :
    EnumEdgeFact s φp φq p0 e := by
  intro a hfa
  unfold phiFrom at hfa
  obtain ⟨⟨a', pb'⟩, hfind, rfl⟩ := Option.map_eq_some_iff.mp hfa
  have hmem := List.mem_of_find?_eq_some hfind
  have hpb : pb' = p0 := by simpa using List.find?_some hfind
  subst hpb
  obtain ⟨blkP, av, m, V, args, hbp, rfl, hsrc, hlk, hdm, hdav, hrest⟩ := hedges (a', pb') hmem
  rw [hb0] at hbp
  cases hbp
  obtain ⟨vs, tb, hvs, hem⟩ := make_valW hP hd hlk hdm
  have heav : e[av]? = some (.agg [.int tb V, .agg vs]) := by
    rcases AggAlias.srcOf_cases hsrc with ⟨-, rfl⟩ | hl
    · exact hem
    · obtain ⟨val, h1, h2⟩ := hα av (.var m) hl hdav fun x hx => by cases hx; exact hdm
      rw [h1]
      simpa [H.evalOp, hem] using h2.symm
  refine ⟨V, tb, vs, heav, ?_⟩
  rcases s with ⟨ds, i⟩
  cases i with
  | enumTag _ =>
    rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
    · exact hrest
    · cases ty with
      | int W =>
        obtain ⟨oIn, hpf, hal, hu⟩ := hrest
        rw [hpf, Option.bind_some]
        exact evalOp_of_alias_immW hα hal hu
      | _ => exact hrest
    · simp at hrest
  | enumIsVariant _ V' =>
    rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
    · exact hrest
    · obtain ⟨oIn, hpf, hal, hu⟩ := hrest
      rw [hpf, Option.bind_some]
      exact evalOp_of_alias_immW hα hal hu
    · exact hrest
  | enumExtract _ V' idx =>
    rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
    · exact hrest
    · intro hvv
      obtain ⟨om, oIn, harg, hpf, hal, hdomM, hdomI⟩ := hrest hvv
      obtain ⟨w, hw, hev⟩ := AggAlias.mapM_getElem? _ hvs harg
      refine ⟨w, hw, ?_⟩
      rw [hpf, Option.bind_some]
      exact evalOp_alias_eqW hα hal hdomM hdomI (by simpa [H.evalAggArg] using hev)
    · exact hrest
  | _ => exact hrest

/-- Entering block `blkId` from `p0`: `EnumEdgeFact` establishes `EnumPhiFact` in `env₁`. -/
theorem enumPhiFact_enter {structs : List (String × List Ty)} {g : HFunc} {Tr : Steps.DomTree}
    (hP : hPreWith g.skel Tr = true) {s : HStmt} {p q blkId : Nat} {blkP : HBlock} {φp φq : Phi}
    (hb : g.block? blkId = some blkP)
    (hfp : blkP.phis.find? (·.dst == p) = some φp)
    (hfq : blkP.phis.find? (·.dst == q) = some φq)
    {p0 : Nat} {e env₁ : HEnv} (he : H.enter structs e (some p0) blkP = some env₁)
    (hef : EnumEdgeFact s φp φq p0 e) : EnumPhiFact s p q env₁ := by
  have hnd := phis_nodupW hP hb
  have hφpm : φp ∈ blkP.phis := List.mem_of_find?_eq_some hfp
  have hφpd : φp.dst = p := by simpa using List.find?_some hfp
  have hφqm : φq ∈ blkP.phis := List.mem_of_find?_eq_some hfq
  have hφqd : φq.dst = q := by simpa using List.find?_some hfq
  obtain ⟨wp, hwp, hwpv⟩ := enter_phi hnd he hφpm
  obtain ⟨wq, hwq, hwqv⟩ := enter_phi hnd he hφqm
  rw [hφpd] at hwp
  rw [hφqd] at hwq
  obtain ⟨⟨a, pp⟩, hfa⟩ : ∃ r, φp.incoming.find? (·.2 == p0) = some r := by
    cases hf : φp.incoming.find? (·.2 == p0) with
    | none => rw [hf] at hwpv; simp at hwpv
    | some r => exact ⟨r, rfl⟩
  have hpf : phiFrom φp p0 = some a := by simp [phiFrom, hfa]
  obtain ⟨V, tb, vs, hea, hrest⟩ := hef a hpf
  rw [hfa] at hwpv
  simp only [Option.bind_some, hea, Option.some.injEq] at hwpv
  subst hwpv
  refine ⟨V, tb, vs, hwp, ?_⟩
  have hqev : (phiFrom φq p0).bind (H.evalOp e) = some wq := by
    unfold phiFrom
    cases hfq' : φq.incoming.find? (·.2 == p0) with
    | none => rw [hfq'] at hwqv; simp at hwqv
    | some pr => rw [hfq'] at hwqv; simpa using hwqv
  rcases s with ⟨ds, i⟩
  cases i with
  | enumTag _ =>
    rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
    · exact hrest
    · cases ty with
      | int W =>
        dsimp only at hrest ⊢
        rw [hqev, Option.some.injEq] at hrest
        rw [hwq, hrest]
      | _ => exact hrest
    · simp at hrest
  | enumIsVariant _ V' =>
    rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
    · exact hrest
    · dsimp only at hrest ⊢
      rw [hqev, Option.some.injEq] at hrest
      rw [hwq, hrest]
    · exact hrest
  | enumExtract _ V' idx =>
    rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
    · exact hrest
    · dsimp only at hrest ⊢
      intro hvv
      obtain ⟨w, hw, heqw⟩ := hrest hvv
      rw [hqev, Option.some.injEq] at heqw
      exact ⟨w, hw, by rw [hwq, heqw]⟩
    · exact hrest
  | _ => exact hrest

/-- Binding statement results preserves `EnumPhiFact` (a statement never defines a phi result). -/
theorem enumPhiFact_eq_env {s : HStmt} {p q : Nat} {e e₁ : HEnv}
    (hep : e₁[p]? = e[p]?) (heq : e₁[q]? = e[q]?) (hf : EnumPhiFact s p q e) :
    EnumPhiFact s p q e₁ := by
  obtain ⟨V, tb, vs, h1, h2⟩ := hf
  refine ⟨V, tb, vs, hep ▸ h1, ?_⟩
  rcases s with ⟨ds, i⟩
  cases i with
  | enumTag _ =>
    rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
    · exact h2
    · cases ty with
      | int W => dsimp only at h2 ⊢; rw [heq]; exact h2
      | _ => exact h2
    · simp at h2
  | enumIsVariant _ _ =>
    rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
    · exact h2
    · dsimp only at h2 ⊢; rw [heq]; exact h2
    · exact h2
  | enumExtract _ _ _ =>
    rcases ds with _ | ⟨⟨v', ty⟩, _ | ⟨d₂, ds⟩⟩
    · exact h2
    · dsimp only at h2 ⊢
      intro hvv; obtain ⟨w, hw, hq⟩ := h2 hvv; exact ⟨w, hw, heq ▸ hq⟩
    · exact h2
  | _ => exact h2

theorem enumPhiFact_bind_stmt {structs : List (String × List Ty)} {g : HFunc} {Tr : Steps.DomTree}
    (hP : hPreWith g.skel Tr = true) {b k : Nat} {blk : HBlock} {stS : HStmt}
    (hb : g.block? b = some blk) (hs : blk.body[k]? = some stS)
    {s : HStmt} {p q blkId : Nat} {blkP : HBlock} {φp φq : Phi}
    (hbP : g.block? blkId = some blkP)
    (hfp : blkP.phis.find? (·.dst == p) = some φp)
    (hfq : blkP.phis.find? (·.dst == q) = some φq)
    {e e₁ : HEnv} {vals : List H.Val} (hbv : H.bindVals structs e stS.dsts vals = some e₁)
    (hf : EnumPhiFact s p q e) : EnumPhiFact s p q e₁ := by
  have hnot : ∀ x, PhiAt g.skel blkId x → x ∉ stS.dsts.map (·.1) := fun x hpa hm =>
    hpa.not_stmt (uniqueDefs_ofW hP) (stmtAt_of_hblock hb hs hm)
  have hφpd : φp.dst = p := by simpa using List.find?_some hfp
  have hφqd : φq.dst = q := by simpa using List.find?_some hfq
  have hpAt : PhiAt g.skel blkId p := hφpd ▸ phiAt_of_hblock hbP (List.mem_of_find?_eq_some hfp)
  have hqAt : PhiAt g.skel blkId q := hφqd ▸ phiAt_of_hblock hbP (List.mem_of_find?_eq_some hfq)
  have hfr := (DefinedH.bindVals_get hbv).1
  exact enumPhiFact_eq_env (hfr p (hnot p hpAt)) (hfr q (hnot q hqAt)) hf

theorem enumPhiPt_succ {structs : List (String × List Ty)} {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith g.skel Tr = true) {b k : Nat} {blk : HBlock} {stS : HStmt}
    (hb : g.block? b = some blk) (hs : blk.body[k]? = some stS)
    {e e₁ : HEnv} {vals : List H.Val} (hbv : H.bindVals structs e stS.dsts vals = some e₁)
    (hpt : EnumPhiPt g Tr L b k e) : EnumPhiPt g Tr L b (k + 1) e₁ := by
  intro s p q blkId blkP φp φq hbP hfp hfq hqp hedges hdom
  have hφpd : φp.dst = p := by simpa using List.find?_some hfp
  have hpAt : PhiAt g.skel blkId p := hφpd ▸ phiAt_of_hblock hbP (List.mem_of_find?_eq_some hfp)
  have hanc : Tr.Anc blkId b := (domAt_phi (uniqueDefs_ofW hP) hpAt).mp hdom
  have hdom' : DomAt g.skel Tr b k p := (domAt_phi (uniqueDefs_ofW hP) hpAt).mpr hanc
  exact enumPhiFact_bind_stmt hP hb hs hbP hfp hfq hbv (hpt s p q blkId blkP φp φq hbP hfp hfq hqp hedges hdom')

theorem enumPhiPt_zero {structs : List (String × List Ty)} {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith g.skel Tr = true) {b : Nat} {blk : HBlock} (hb : g.block? b = some blk)
    {prev : Option Nat} {e e₁ : HEnv} (hi : BlockInvW g Tr structs e prev b)
    (hblk : EnumPhiBlk g Tr L e prev) (hedge : EnumEdgeBlk g Tr L e prev b)
    (he : H.enter structs e prev blk = some e₁) : EnumPhiPt g Tr L b 0 e₁ := by
  intro s p q blkId blkP φp φq hbP hfp hfq hqp hedges hdom
  have hφpd : φp.dst = p := by simpa using List.find?_some hfp
  have hpAt : PhiAt g.skel blkId p := hφpd ▸ phiAt_of_hblock hbP (List.mem_of_find?_eq_some hfp)
  have hφqd : φq.dst = q := by simpa using List.find?_some hfq
  have hqAt : PhiAt g.skel blkId q := hφqd ▸ phiAt_of_hblock hbP (List.mem_of_find?_eq_some hfq)
  have hanc : Tr.Anc blkId b := (domAt_phi (uniqueDefs_ofW hP) hpAt).mp hdom
  by_cases hbb : blkId = b
  · subst hbb
    rw [hb] at hbP; cases hbP
    cases prev with
    | none =>
      -- Entry block cannot execute non-empty phis: `enter none` fails if `phis ≠ []`!
      have hmem : φp ∈ blk.phis := List.mem_of_find?_eq_some hfp
      cases hphis : blk.phis with
      | nil => rw [hphis] at hmem; cases hmem
      | cons ψ ps => simp [H.enter, hphis] at he
    | some p0 =>
      exact enumPhiFact_enter hP hb hfp hfq he (hedge p0 rfl s p q blk φp φq hb hfp hfq hqp hedges)
  · cases prev with
    | none =>
      rcases hanc.inv with h | ⟨i, hid, _⟩
      · exact absurd h hbb
      · have hroot := hi.2.2; simp only at hroot; rw [hroot] at hid; cases hid
    | some p0 =>
      obtain ⟨hpr, hed, -⟩ := hi.2.2
      rcases Steps.DomTree.anc_of_edge (hPreWith_valid hP) hpr hed hanc with h | hanc'
      · exact absurd h hbb
      · have hfact := hblk p0 rfl s p q blkId blkP φp φq hbP hfp hfq hqp hedges hanc'
        obtain ⟨vals, _, hbv⟩ := Fe.Sonatina.Cfg.RangeH.enter_vals he
        have hnot : ∀ x, PhiAt g.skel blkId x → x ∉ (blk.phis.map fun φ => (φ.dst, φ.ty)).map (·.1) := by
          intro x hxa hm
          simp only [List.map_map, Function.comp_def] at hm
          obtain ⟨φ, hφm, rfl⟩ := List.mem_map.mp hm
          exact hbb (hxa.unique (uniqueDefs_ofW hP) (phiAt_of_hblock hb hφm))
        have hfr := (DefinedH.bindVals_get hbv).1
        exact enumPhiFact_eq_env (hfr p (hnot p hpAt)) (hfr q (hnot q hqAt)) hfact

/-- Executing an enum-phi read statement produces the value held in its scalar phi `q`. -/
theorem hid_enumPhiW {c : H.Ctx} {I : ExecutionEnv} {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith g.skel Tr = true) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hr : (Tr.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some s) {e e₁ : HEnv} {st st₁ : H.State} {vals : List H.Val}
    (hα : AliasPointW g Tr L b k e) (hpt : EnumPhiPt g Tr L b k e)
    (hst : HStep c I e st s (.ok vals st₁)) (hbv : H.bindVals c.structs e s.dsts vals = some e₁)
    {v : Nat} {o : Operand} (hE : EnumPhiEntryW g Tr L v o) :
    ∀ j : Nat, (s.dsts[j]?).map (·.1) = some v → ∃ w, vals[j]? = some w ∧ H.evalOp e o = some w := by
  intro j hj
  obtain ⟨b₀, k₀, blk₀, s₀, u, p, q, blkId, blkP, φp, φq, rfl, hb₀, hs₀, hrd, hsrc, hbP, hfp, hfq,
    hqp, hdp, hdq, hedges⟩ := hE
  obtain ⟨tyv, hdv, hinst⟩ := readOf_inst hrd
  obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hb₀ hs₀ (by simp [hdv]) hb hs (mem_of_idx hj)
  obtain rfl : j = 0 := by
    rw [hdv] at hj
    cases j with
    | zero => rfl
    | succ j => simp at hj
  have hdomU : DomAt g.skel Tr b k u :=
    ops_domAtW hP hb hr hs (.var u) (by
      rw [← MemLeg.HInst.ops_eq_args]; rcases hinst with h | ⟨V', h⟩ | ⟨V', k', h⟩ <;> simp [h, HInst.ops]) u rfl
  obtain ⟨V, tb, vs, hep, hqfact⟩ := hpt s p q blkId blkP φp φq hbP hfp hfq hqp hedges hdp
  have heu : e[u]? = some (.agg [.int tb V, .agg vs]) := by
    rcases AggAlias.srcOf_cases hsrc with ⟨-, rfl⟩ | hl
    · exact hep
    · obtain ⟨val, h1, h2⟩ := hα u (.var p) hl hdomU fun x hx => by cases hx; exact hdp
      rw [h1]
      simpa [H.evalOp, hep] using h2.symm
  cases hst with
  | ok hi =>
    rcases hinst with h | ⟨V', h⟩ | ⟨V', idx, h⟩
    · rw [h] at hi
      simp only [H.stepInst, H.evalOp, heu, H.Val.enumParts, IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      cases tyv with
      | int W =>
        simp only [hdv, h] at hqfact
        rw [hdv] at hbv
        have hfit : (H.Val.int tb V).fitsIn c.structs (.int W) = true := by
          simp only [H.bindVals] at hbv
          split at hbv
          · next hc => simpa using hc
          · cases hbv
        simp only [H.Val.fitsIn, Bool.and_eq_true, beq_iff_eq] at hfit
        obtain ⟨rfl, -⟩ := hfit
        exact ⟨.int tb V, rfl, hqfact⟩
      | _ => simp [hdv, h] at hqfact
    · rw [h] at hi
      simp only [H.stepInst, H.evalOp, heu, H.Val.enumParts, IRes.ok.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      simp only [hdv, h] at hqfact
      exact ⟨_, rfl, hqfact⟩
    · rw [h] at hi
      simp only [H.stepInst, H.evalOp, heu, H.Val.enumParts] at hi
      split at hi
      · next heqV =>
        have hvv : V = V' := by simpa using heqV
        split at hi
        · next x hx =>
          simp only [IRes.ok.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          simp only [hdv, h] at hqfact
          obtain ⟨w, hw, hqw⟩ := hqfact hvv
          rw [hx, Option.some.injEq] at hw
          subst hw
          exact ⟨x, rfl, hqw⟩
        · cases hi
      · cases hi
  | alloca hs' => rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hs' <;> cases hs'
  | objAlloc hs' => rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hs' <;> cases hs'
  | malloc hs' => rcases hinst with h | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at hs' <;> cases hs'

/-! ## The `AliasGen` client and simulation -/

theorem makeSpec_not_call' {c : H.Ctx} {s : HStmt} {g : String} {as : List Operand}
    (hsi : s.inst = .base (.call g as)) (h : (AggAlias.makeSpec c).supp s = true) : False := by
  obtain ⟨_, _, _, _, hmk⟩ := AggAlias.makeSupp_inv h
  rw [hmk] at hsi; cases hsi

def clientW {c : H.Ctx} {I : ExecutionEnv} {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith g.skel Tr = true) (hW : WfW g Tr L) : AliasGen.ClientW g Tr L c I where
  P b k e := (∀ st, DefPointW (AggAlias.makeSpec c) g Tr b k e st) ∧
    (∀ st, DefPointW (enumSpec c) g Tr b k e st) ∧ EnumPhiPt g Tr L b k e
  stepOk hb hr hs _ hd hst hbv :=
    ⟨fun _ => DefFacts.defPointW_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (AggAlias.makeSpec c).run hsupp trivial hst; ⟨w, hw, hv⟩,
     fun _ => DefFacts.defPointW_succ hP hb hr hs (hd.2.1 _) hbv fun hsupp =>
      let ⟨w, hw, hv⟩ := (enumSpec c).run hsupp trivial hst; ⟨w, hw, hv⟩,
     enumPhiPt_succ hP hb hs hbv hd.2.2⟩
  stepCall hb hr hs _ hd hsi hbv :=
    ⟨fun _ => DefFacts.defPointW_succ hP hb hr hs (hd.1 _) hbv fun hsupp =>
      (makeSpec_not_call' hsi hsupp).elim,
     fun _ => DefFacts.defPointW_succ hP hb hr hs (hd.2.1 _) hbv fun hsupp =>
      (AggEnum.enumSpec_not_call hsi hsupp).elim,
     enumPhiPt_succ hP hb hs hbv hd.2.2⟩
  hidStep hb hr hs hα hd hst hbv :=
    AliasGen.completes_of_idxW hP hW.locatedDefW.mix hb hr hs hbv fun v o hl j hj => by
      rcases hW v o hl with hA | hE | hEp
      · obtain ⟨b₀, k₀, blk₀, s₀, u, jj, a, om, ba, ka, blkm, T, ty, args, hb₀, hs₀, hx, hrestA⟩ := hA
        obtain ⟨_, _, _, hsEq⟩ := AliasGen.same_stmtW hP hb₀ hs₀
          (by simp [AggAlias.extractOf_dsts hx]) hb hs (mem_of_idx hj)
        exact AggAlias.hid_extractW hP (fun v' o' hl' hm' => by
          rw [hsEq] at hm'
          have hds := AggAlias.extractOf_dsts hx
          rw [hds] at hm'; simp only [List.mem_singleton] at hm'
          subst hm'; rw [hl] at hl'; cases hl'
          exact ⟨b₀, k₀, blk₀, s₀, u, jj, a, om, ba, ka, blkm, T, ty, args, hb₀, hs₀, hx, hrestA⟩)
          hb hr hs hα (hd.1 _) hst v o hl j hj
      · exact hid_enumW hP hb hr hs hα (hd.2.1 _) hst hbv hE j hj
      · exact hid_enumPhiW hP hb hr hs hα hd.2.2 hst hbv hEp j hj
  hidCall hb hr hs _ _ hsi hbv :=
    AliasGen.completes_of_idxW hP hW.locatedDefW.mix hb hr hs hbv fun v o hl j hj => by
      have hv := mem_of_idx hj
      rcases hW v o hl with hA | hE | hEp
      · obtain ⟨b₀, k₀, blk₀, s₀, _, _, _, _, _, _, _, _, _, _, hb₀, hs₀, hx, _⟩ := hA
        obtain ⟨rfl, rfl, rfl, rfl⟩ := AliasGen.same_stmtW hP hb₀ hs₀
          (by simp [AggAlias.extractOf_dsts hx]) hb hs hv
        obtain ⟨_, _, hi⟩ := AggAlias.extractOf_inst hx
        rw [hi] at hsi; cases hsi
      · exact (enumEntryW_not_call hP hb hs hsi hE hv).elim
      · exact (enumPhiEntryW_not_call hP hb hs hsi hEp hv).elim
  Pb e prev b := (∀ st, DefBlkW (AggAlias.makeSpec c) g Tr e st prev) ∧
    (∀ st, DefBlkW (enumSpec c) g Tr e st prev) ∧
    EnumPhiBlk g Tr L e prev ∧ EnumEdgeBlk g Tr L e prev b
  zero hb hi _ hpb he :=
    ⟨fun _ => DefFacts.defPointW_zero hP hb hi (hpb.1 _) he,
     fun _ => DefFacts.defPointW_zero hP hb hi (hpb.2.1 _) he,
     enumPhiPt_zero hP hb hi hpb.2.2.1 hpb.2.2.2 he⟩
  edge {_ _ _ st _} hb _ hα hd _ :=
    ⟨fun _ => DefFacts.defPointW_edge hb (hd.1 _),
     fun _ => DefFacts.defPointW_edge hb (hd.2.1 _),
     fun p0 hp0 s p q blkId blkP φp φq hbP hfp hfq hqp hedges hanc => by
       cases hp0
       have hφpd : φp.dst = p := by simpa using List.find?_some hfp
       have hpAt : PhiAt g.skel blkId p := hφpd ▸ phiAt_of_hblock hbP (List.mem_of_find?_eq_some hfp)
       exact hd.2.2 s p q blkId blkP φp φq hbP hfp hfq hqp hedges ((domAt_phi (uniqueDefs_ofW hP) hpAt).mpr hanc),
     fun p0 hp0 s p q blkP φp φq _ _ _ _ hedges => by
       cases hp0
       exact enumEdgeFact_of hP hedges hb hα (hd.2.1 st)⟩
  init _ _ := ⟨(fun _ _ hp => by cases hp), (fun _ _ hp => by cases hp),
    (fun _ hp => by cases hp), (fun _ hp => by cases hp)⟩

theorem aliasSimW {c : H.Ctx} {I : ExecutionEnv} {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith g.skel Tr = true) (hW : WfW g Tr L) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L g) g :=
  AliasGen.aliasSim_genW hP hW.locatedDefW.located (hW.locatedDefW.covered hP) (clientW hP hW)

/-! ## Checker soundness -/

theorem wfW_of_entriesOkM {g : HFunc} {Tr : Steps.DomTree} {L : List (Nat × Operand)}
    (hP : hPreWith g.skel Tr = true)
    (h : entriesOkM g.defMap g.blockMap (phiBlkMap g) (Steps.defsOf g.skel) Tr
      (Steps.NatMap.ofList (makesOf g)) (Steps.NatMap.ofList (AggEnum.makesOf g))
      (Steps.NatMap.ofList L) L = true) : WfW g Tr L := by
  intro v o hl
  have hmem := Steps.mem_of_lookup hl
  have h1 := List.all_eq_true.mp h (v, o) hmem
  simp only [Bool.or_eq_true] at h1
  rcases h1 with (hA | hE) | hEp
  · exact .inl (AggAlias.entryW_of_entryOk hP (AggAlias.entryOk_of_entryOkM hA))
  · exact .inr (.inl (enumEntryW_of_enumOk hP (AggEnum.enumOk_of_M hE)))
  · have hnd : ∀ b ∈ g.blocks, (b.phis.map (·.dst)).Nodup := fun b hb =>
      phis_nodupW hP (hblock?_of_memW hP hb)
    exact .inr (.inr (enumPhiEntryW_of_enumPhiOk hP (enumPhiOk_of_M hnd (blocks_nodupW hP) hEp)))

theorem checkWitnessWithDom_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {Tr : Steps.DomTree} {f₁ f₂ : HFunc} {L : List (Nat × Operand)}
    (h : checkWitnessWithDom structs globals Tr f₁ f₂ L = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ := by
  unfold checkWitnessWithDom at h
  dsimp only at h
  split at h; · cases h
  rename_i hadd0
  have hadd : AddFresh.addOkB f₁ (addNew f₁ f₂) = true := by simpa using hadd0
  set g := addNew f₁ f₂
  set K := AggEnum.keepOfM f₂.blockMap
  set g₁ := AggEnum.dropFunc K g
  split at h; · cases h
  rename_i hP0
  have hP : hPreWith g₁.skel Tr = true := by simpa using hP0
  split at h; · cases h
  rename_i hD0
  have hD : AggEnum.dropsOkM (Steps.NatMap.ofList g₁.decls) (Steps.defsOf g₁.skel) Tr K g = true := by
    simpa using hD0
  simp only [Bool.and_eq_true, ImmFold.mapFuncM_eq] at h
  obtain ⟨hE, hA⟩ := h
  have hW := wfW_of_entriesOkM hP hE
  have hP' := MapFuncPre.hPreWith_mapFunc hP (hW.locatedDefW.covered hP)
  exact FuncSim.trans_eqWith (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (AdceH.checkFuncNoPre_sound hP' hA c I hc hg)
    (FuncSim.trans_eqWith (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (aliasSimW hP hW)
      (FuncSim.trans_eqWith (E₃ := Rel.subEnv (HLang c I))
        (AggEnum.dropSimW hP hD c I)
        (AddFresh.addFresh_sim (AddFresh.addOkB_sound hadd))))

theorem checkWitness_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {f₁ f₂ : HFunc} {L : List (Nat × Operand)}
    (h : checkWitness structs globals f₁ f₂ L = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ :=
  checkWitnessWithDom_sound h c I hc hg

theorem checkFunc_sound {structs : List (String × List Ty)} {globals : List HGlobal}
    {f₁ f₂ : HFunc} (h : checkFunc structs globals f₁ f₂ = true) (c : H.Ctx) (I : ExecutionEnv)
    (hc : c.structs = structs) (hg : c.globals = globals) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) f₂ f₁ := by
  unfold checkFunc at h
  dsimp only [DomScope.of] at h
  split at h; · cases h
  rename_i hadd0
  have hadd : AddFresh.addOkB f₁ (addNew f₁ f₂) = true := by simpa using hadd0
  set g := addNew f₁ f₂
  set K := AggEnum.keepOfM f₂.blockMap
  set g₁ := AggEnum.dropFunc K g
  split at h; · cases h
  rename_i hP0
  have hP : hPreWith g₁.skel g₁.dom = true := by simpa [HFunc.dom] using hP0
  split at h; · cases h
  rename_i hD0
  have hD : AggEnum.dropsOkM (Steps.NatMap.ofList g₁.decls) (Steps.defsOf g₁.skel) g₁.dom K g = true := by
    simpa [HFunc.dom] using hD0
  simp only [Bool.and_eq_true, ImmFold.mapFuncM_eq] at h
  obtain ⟨hE, hA⟩ := h
  have hW := wfW_of_entriesOkM hP (by simpa [HFunc.dom] using hE)
  have hP' := MapFuncPre.hPreWith_mapFunc hP (hW.locatedDefW.covered hP)
  exact FuncSim.trans_eqWith (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
    (AdceH.checkFuncNoPre_sound hP' hA c I hc hg)
    (FuncSim.trans_eqWith (E₂ := Rel.subEnv (HLang c I)) (E₃ := Rel.subEnv (HLang c I))
      (aliasSimW hP hW)
      (FuncSim.trans_eqWith (E₃ := Rel.subEnv (HLang c I))
        (AggEnum.dropSimW hP hD c I)
        (AddFresh.addFresh_sim (AddFresh.addOkB_sound hadd))))

/-! ## As a step -/

def secCheckUpdate (S' : HSection) (pre : List HFunc) : Bool :=
  PairStep.secCheckUpdateWith (fun S => checkFunc S.module.structs S.module.globals) S' pre

def checkUpdate (h' : H.Object) (init runtime : List HFunc) : Bool :=
  PairStep.checkUpdateWith (fun S => checkFunc S.module.structs S.module.globals) h' init runtime

theorem secCheckUpdate_sound {S' : HSection} {pre : List HFunc} (h : secCheckUpdate S' pre = true) :
    H.SecRefines (S'.update pre) S' :=
  PairStep.secCheckUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun _ _ hc I => checkFunc_sound hc S'.ctx I rfl rfl) h

theorem checkUpdate_sound {h' : H.Object} {init runtime : List HFunc} (he : checkUpdate h' init runtime = true) :
    ObjRefines ⟨h'.init.update init, h'.runtime.update runtime⟩ h' :=
  PairStep.checkUpdateWith_sound (E := fun c I => Rel.subEnv (HLang c I)) (fun c I => fundH c I)
    (fun S _ _ hc I => checkFunc_sound hc S.ctx I rfl rfl) he

end Fe.Sonatina.Stage3.Place.AggEnumSplit
