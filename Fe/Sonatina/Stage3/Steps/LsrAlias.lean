import Fe.Sonatina.Stage3.Steps.LsrSpec
import Fe.Sonatina.Stage3.Steps.AliasGen
import Fe.Sonatina.Stage3.Steps.DefFacts
import Fe.Sonatina.Stage3.Steps.AggSplit

/-!
# The address recurrences as an `AliasGen` client (`s3/loops`, `loop_strength_reduce`)

`f₁` is the input with the output's new phis and statements added (`LsrPlan.mid`).  The output `f'` is `f₁` with the uses of each old
address `v` replaced by its new one (`mapFunc L f₁`): the phi `p` of a family, or the offset add `t = p ± off` before the use.  This is
`AliasGen`'s simulation for a client whose fact is, at each point:

* `DefPoint (addrSpec c X)`: each address statement in scope holds the value it gives at the current environment (`LsrSpec`);
* `IntVars X`: the variables of `X` hold integers;
* `LoopInv F`, for each family `F`: wherever the family's phi `p` is in scope, `base` holds an address `vb`, `iv` an integer `n`, and `p`
  holds `addrF vb (c + coeff * n)`.

`LoopInv` is the induction: it holds on entering the header from the preheader (`p` is the init chain, whose reading is `c + coeff * init`; `init` is an immediate, or
an integer variable `ψ`, the phi of a preheader the pass created, which the chain's reading takes as the induction variable) and from
the latch (`p + step_bytes` is `c + coeff * (n + step)`, `step_bytes = coeff * step`), is kept by each statement (a variable in scope is
not redefined) and by each block entered below the header.  `Wf` is what the Bool checks give.
-/

namespace Fe.Sonatina.Stage3.Place.LsrAlias

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH
open Fe.Sonatina.Cfg.IntVars (IntVars opOk intVarsOk)
open Fe.Sonatina.Steps (DomAt useOk)
open Fe.Sonatina.Stage3.Place.LsrVal
open Fe.Sonatina.Stage3.Place.LsrSpec
open Fe.Sonatina.Stage3.Place.DefFacts (DefSpec DefPoint DefBlk)
open Fe.Sonatina.Stage3.Place.ImmFold (aliasOp mapFunc)
open Fe.Sonatina.Stage3.Place.AliasGen
open Fe.Sonatina.Stage3.Place.MemLeg
open Fe.Sonatina.Stage3.Place.LicmHoist (locate)

/-- The fuel of the address readers. -/
def readFuel : Nat := 12

/-! ## The families -/

/-- An address recurrence of a loop: the address of iteration `iv` is `base + c + coeff * iv`.  `iv` is a phi of `hdr` that takes the
    operand `init` (an immediate, or a variable of the integer variables `X`: the phi of a preheader the pass created) from `pre` and
    `ivN = iv + step` from `latch`; `p` is the new phi of `hdr`, taking `initAddr` (computed in `pre`) from `pre` and
    `stepValue = p + stepBytes` (computed in `latch`) from `latch`.  The checker reads these off the compiler's record and the
    function, and checks every one. -/
structure Fam where
  hdr : Nat
  pre : Nat
  latch : Nat
  iv : Nat
  ivN : Nat
  step : Nat
  init : Operand
  base : Nat
  p : Nat
  initAddr : Nat
  stepValue : Nat
  stepBytes : Nat
  coeff : Nat
  c : Nat
  deriving Repr, DecidableEq

/-- The variable of an init operand, if it is one: the init chain's reading takes it as the induction variable. -/
def initIvOf : Operand → Option Nat
  | .var x => some x
  | .imm .. => none

/-- The reading `(cI, aI)` of the init chain is the family's `c₀ + co * init`: from an immediate init `k` the chain is the address
    `c₀ + co * k`; from a variable init `ψ` it is `c₀ + co * ψ`, whatever the integer `ψ` holds. -/
def InitRd (cI aI c₀ co : Nat) : Operand → Prop
  | .imm _ k => (cI : Z) = c₀ + co * k
  | .var _ => (cI : Z) = c₀ ∧ (aI : Z) = co

/-- The init operand of a family read as the induction variable of the init chain (`affP`'s `iv`). -/
def Fam.initIv (F : Fam) : Option Nat := initIvOf F.init

/-- The reading `(cI, aI)` of the init chain (`affP` with `initIv` as the induction variable) is the family's. -/
def InitRead (F : Fam) (cI aI : Nat) : Prop := InitRd cI aI F.c F.coeff F.init

def initReadB (F : Fam) (cI aI : Nat) : Bool :=
  match F.init with
  | .imm _ k => cI % 2 ^ 256 == (F.c + F.coeff * k) % 2 ^ 256
  | .var _ => cI % 2 ^ 256 == F.c % 2 ^ 256 && aI % 2 ^ 256 == F.coeff % 2 ^ 256

theorem initRead_of_b {F : Fam} {cI aI : Nat} (h : initReadB F cI aI = true) : InitRead F cI aI := by
  unfold initReadB at h
  unfold InitRead InitRd
  split at h
  · have := cg_iff.mp (beq_iff_eq.mp h)
    push_cast at this
    exact this
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨cg_iff.mp h.1, cg_iff.mp h.2⟩

/-- The phi takes `o₁` from `p₁` and `o₂` from `p₂`, and from no other block. -/
def TwoIn (φ : Phi) (p₁ : Nat) (o₁ : Operand) (p₂ : Nat) (o₂ : Operand) : Prop :=
  φ.incoming = [(o₁, p₁), (o₂, p₂)] ∨ φ.incoming = [(o₂, p₂), (o₁, p₁)]

def twoInB (φ : Phi) (p₁ : Nat) (o₁ : Operand) (p₂ : Nat) (o₂ : Operand) : Bool :=
  decide (φ.incoming = [(o₁, p₁), (o₂, p₂)]) || decide (φ.incoming = [(o₂, p₂), (o₁, p₁)])

theorem twoIn_of_b {φ : Phi} {p₁ p₂ : Nat} {o₁ o₂ : Operand} (h : twoInB φ p₁ o₁ p₂ o₂ = true) : TwoIn φ p₁ o₁ p₂ o₂ := by
  simpa [twoInB, TwoIn] using h

/-- The base is declared a pointer or an `i256`. -/
def baseDeclB (g : HFunc) (x : Nat) : Bool :=
  match g.decls.lookup x with
  | some (.ptr _) => true
  | some (.int 256) => true
  | _ => false

/-- The invariant of a family: wherever its phi is in scope, `base` holds an address, `iv` an integer `n`, and `p` the address
    `c + coeff * n` from the base. -/
def LoopInv (g : HFunc) (F : Fam) (b k : Nat) (e : HEnv) : Prop :=
  DomAt g.skel g.dom b k F.p → ∃ vb n, e[F.base]? = some vb ∧ LsrVal.AddrOk vb ∧ e[F.iv]? = some (.int 256 n) ∧
    e[F.p]? = some (addrF vb (F.c + F.coeff * n))

/-- What the Bool check of a family gives. -/
def FamWf (structs : List (String × List Ty)) (g : HFunc) (X : List Nat) (F : Fam) : Prop :=
  ∃ bh bp bl φi φp ty, g.block? F.hdr = some bh ∧ g.block? F.pre = some bp ∧ g.block? F.latch = some bl ∧ F.pre ≠ F.latch ∧
    φi ∈ bh.phis ∧ φi.dst = F.iv ∧ TwoIn φi F.pre F.init F.latch (.var F.ivN) ∧
    φp ∈ bh.phis ∧ φp.dst = F.p ∧ TwoIn φp F.pre (.var F.initAddr) F.latch (.var F.stepValue) ∧
    F.base ∉ bh.phis.map (·.dst) ∧ DomAt g.skel g.dom F.hdr 0 F.base ∧
    g.decls.lookup F.base = some ty ∧ ((∃ t, ty = .ptr t) ∨ ty = .int 256) ∧
    defInst g F.ivN = some (.base (.bin .add (.var F.iv) (.imm 256 F.step))) ∧
    DomAt g.skel g.dom F.latch bl.body.length F.ivN ∧
    defInst g F.stepValue = some (.base (.bin .add (.var F.p) (.imm 256 F.stepBytes))) ∧
    DomAt g.skel g.dom F.latch bl.body.length F.stepValue ∧ DomAt g.skel g.dom F.latch bl.body.length F.p ∧
    (F.stepBytes : Z) = F.coeff * F.step ∧
    DomAt g.skel g.dom F.pre bp.body.length F.initAddr ∧ DomAt g.skel g.dom F.pre bp.body.length F.base ∧ opOk X F.init = true ∧
    ∃ cI aI, affP structs g X F.base F.initIv readFuel (.var F.initAddr) = some (cI, aI) ∧ InitRead F cI aI

/-- The Bool check of a family on `g`, whose dominator facts are read through `D = defsOf g.skel` and `T = g.dom`. -/
def famOk (structs : List (String × List Ty)) (g : HFunc) (X : List Nat) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (F : Fam) : Bool :=
  match g.block? F.hdr, g.block? F.pre, g.block? F.latch with
  | some bh, some bp, some bl =>
    decide (F.pre ≠ F.latch) &&
    bh.phis.any (fun φ => φ.dst == F.iv && twoInB φ F.pre F.init F.latch (.var F.ivN)) &&
    bh.phis.any (fun φ => φ.dst == F.p && twoInB φ F.pre (.var F.initAddr) F.latch (.var F.stepValue)) &&
    !(bh.phis.map (·.dst)).contains F.base && useOk D T F.hdr 0 (.var F.base) && baseDeclB g F.base &&
    decide (defInst g F.ivN = some (.base (.bin .add (.var F.iv) (.imm 256 F.step)))) &&
    useOk D T F.latch bl.body.length (.var F.ivN) &&
    decide (defInst g F.stepValue = some (.base (.bin .add (.var F.p) (.imm 256 F.stepBytes)))) &&
    useOk D T F.latch bl.body.length (.var F.stepValue) && useOk D T F.latch bl.body.length (.var F.p) &&
    (F.stepBytes % 2 ^ 256 == (F.coeff * F.step) % 2 ^ 256) &&
    useOk D T F.pre bp.body.length (.var F.initAddr) && useOk D T F.pre bp.body.length (.var F.base) && opOk X F.init &&
    match affP structs g X F.base F.initIv readFuel (.var F.initAddr) with
    | some (cI, aI) => initReadB F cI aI
    | none => false
  | _, _, _ => false


/-! ## The entries -/

/-- An offset add or sub of a variable by an immediate: the variable, the immediate, and whether it adds. -/
def offOf : HInst → Option (Nat × Nat × Bool)
  | .base (.bin .add (.var p) (.imm 256 off)) => some (p, off, true)
  | .base (.bin .sub (.var p) (.imm 256 off)) => some (p, off, false)
  | _ => none

/-- The bytes an offset add moves its variable by, as a number to add modulo `2 ^ 256`. -/
def offBytes (off : Nat) (isAdd : Bool) : Nat := if isAdd then off else 2 ^ 256 - off % 2 ^ 256

/-- The Bool check of one entry `v ↦ o` of the aliases: `v` is a statement's result whose reading from a family's base and
    induction variable is `c_T + coeff * iv`, and `o` is the family's phi (`c_T = c`; the phi is in scope where `v` is defined), or an
    offset add of the phi by `off` (`c_T = c + off`) that is defined after `v`, with `v` and the phi in scope there. -/
def entryOk (structs : List (String × List Ty)) (g : HFunc) (X : List Nat) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (fams : List Fam)
    (v : Nat) (o : Operand) : Bool :=
  fams.any fun F =>
    v != F.base &&
    match defLoc g v, affP structs g X F.base (some F.iv) readFuel (.var v) with
    | some (b, k, _), some (cT, aT) =>
      aT % 2 ^ 256 == F.coeff % 2 ^ 256 &&
      match o with
      | .var x =>
        (x == F.p && cT % 2 ^ 256 == F.c % 2 ^ 256 && useOk D T b k (.var F.p)) ||
        match defLoc g x with
        | some (bt, kt, i) =>
          match offOf i with
          | some (p', off, isAdd) =>
            p' == F.p && cT % 2 ^ 256 == (F.c + offBytes off isAdd) % 2 ^ 256 &&
              useOk D T bt kt (.var v) && useOk D T bt kt (.var F.p)
          | none => false
        | none => false
      | .imm .. => false
    | _, _ => false

/-- What `entryOk` gives. -/
def EntryWf (structs : List (String × List Ty)) (g : HFunc) (X : List Nat) (fams : List Fam) (v : Nat) (o : Operand) : Prop :=
  ∃ F ∈ fams, ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (ty : Ty) (cT aT : Nat), g.block? b = some blk ∧ blk.body[k]? = some s ∧
    s.dsts = [(v, ty)] ∧ v ≠ F.base ∧ affP structs g X F.base (some F.iv) readFuel (.var v) = some (cT, aT) ∧
    (aT : Z) = F.coeff ∧
    ((o = .var F.p ∧ (cT : Z) = F.c ∧ DomAt g.skel g.dom b k F.p) ∨
      ∃ (t bt kt : Nat) (blkt : HBlock) (st : HStmt) (tty : Ty) (off : Nat) (isAdd : Bool), o = .var t ∧
        g.block? bt = some blkt ∧ blkt.body[kt]? = some st ∧ st.dsts = [(t, tty)] ∧ offOf st.inst = some (F.p, off, isAdd) ∧
        (cT : Z) = F.c + offBytes off isAdd ∧ DomAt g.skel g.dom bt kt v ∧ DomAt g.skel g.dom bt kt F.p)

/-- Every read of an aliased value `v ↦ x` has the alias `x` in scope: a statement, the terminator, a phi's operand on its edge. -/
def coveredB (g : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (L : List (Nat × Operand)) : Bool :=
  L.all fun q => match q.2 with
    | .var x => g.blocks.all fun b =>
        (b.body.zipIdx.all fun (s, k) => !((s.inst.ops.flatMap Operand.ids).contains q.1) || useOk D T b.id k (.var x)) &&
        (!((b.term.ops.flatMap Operand.ids).contains q.1) || useOk D T b.id b.body.length (.var x)) &&
        (b.phis.all fun φ => φ.incoming.all fun r => !(r.1.ids.contains q.1) ||
          match g.block? r.2 with
          | some pb => useOk D T pb.id pb.body.length (.var x)
          | none => false)
    | .imm .. => true


/-! ## The invariant of a family -/

section inv

variable {structs : List (String × List Ty)} {g : HFunc} {X : List Nat}

/-- A statement does not define a variable in scope before it. -/
theorem not_dst_of_domAt (hP : hPre g = true) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : g.block? b = some blk)
    (hs : blk.body[k]? = some s) {x : Nat} (hx : DomAt g.skel g.dom b k x) : x ∉ s.dsts.map (·.1) :=
  fun hxd => Before.irrefl ((domAt_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hb hs hxd)).mp hx)

theorem FamWf.phiP {F : Fam} (hF : FamWf structs g X F) : PhiAt g.skel F.hdr F.p := by
  obtain ⟨bh, -, -, -, φp, -, hbh, -, -, -, -, -, -, hφp, hdp, -⟩ := hF
  exact hdp ▸ phiAt_of_hblock hbh hφp

theorem FamWf.phiIv {F : Fam} (hF : FamWf structs g X F) : PhiAt g.skel F.hdr F.iv := by
  obtain ⟨bh, -, -, φi, -, -, hbh, -, -, -, hφi, hdi, -⟩ := hF
  exact hdi ▸ phiAt_of_hblock hbh hφi

/-- Where the phi is in scope, so are the induction variable and the base. -/
theorem FamWf.scope (hP : hPre g = true) {F : Fam} (hF : FamWf structs g X F) {b k : Nat} {blk : HBlock}
    (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true) (hp : DomAt g.skel g.dom b k F.p) :
    DomAt g.skel g.dom b k F.iv ∧ DomAt g.skel g.dom b k F.base := by
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
  have hU := uniqueDefs_of hP
  have hPp := hF.phiP
  have hPi := hF.phiIv
  refine ⟨(domAt_phi hU hPi).mpr ((domAt_phi hU hPp).mp hp), ?_⟩
  obtain ⟨bh, bp, bl, φi, φp, ty, hbh, hbp, hbl, hne, hφi, hdi, hTi, hφp, hdp, hTp, hbaseφ, hb0, -⟩ := hF
  exact domAt_after_entry hU hroot hre hPp hp hb0

/-- A statement keeps the invariant of a family. -/
theorem loopInv_succ (hP : hPre g = true) {F : Fam} (hF : FamWf structs g X F) {b k : Nat} {blk : HBlock} {s : HStmt}
    (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s)
    {st : List (String × List Ty)} {e e₁ : HEnv} {vals : List H.Val} (hbv : H.bindVals st e s.dsts vals = some e₁)
    (hI : LoopInv g F b k e) : LoopInv g F b (k + 1) e₁ := by
  intro hp1
  have hbs : g.skel.block? b = some blk.skel := by rw [skel_block?, hb]; rfl
  have hss : blk.skel.body[k]? = some ⟨s.dsts, s.inst.skel⟩ := by simp [H.HBlock.skel, hs]
  have hpn : F.p ∉ s.dsts.map (·.1) := fun hx => hF.phiP.not_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hb hs hx)
  have hp0 : DomAt g.skel g.dom b k F.p := (domAt_succ hbs hss hp1).resolve_right hpn
  obtain ⟨hiv, hba⟩ := hF.scope hP hb hr hp0
  obtain ⟨vb, n, h1, h2, h3, h4⟩ := hI hp0
  obtain ⟨hframe, -⟩ := DefinedH.bindVals_get hbv
  exact ⟨vb, n, by rw [hframe _ (not_dst_of_domAt hP hb hs hba)]; exact h1, h2,
    by rw [hframe _ (not_dst_of_domAt hP hb hs hiv)]; exact h3, by rw [hframe _ hpn]; exact h4⟩

theorem find_two {α : Type} (o₁ o₂ : α) (p₁ p₂ q : Nat) :
    [(o₁, p₁), (o₂, p₂)].find? (·.2 == q) = if p₁ = q then some (o₁, p₁) else if p₂ = q then some (o₂, p₂) else none := by
  simp only [List.find?_cons, List.find?_nil]
  by_cases h1 : p₁ = q
  · simp [h1]
  · have e1 : (p₁ == q) = false := by simpa using h1
    by_cases h2 : p₂ = q
    · have e2 : (p₂ == q) = true := by simpa using h2
      simp [h1, h2, e1, e2]
    · have e2 : (p₂ == q) = false := by simpa using h2
      simp [h1, h2, e1, e2]

/-- What entering the header from `q` gives a phi with two incoming blocks. -/
theorem phiVal_two {env : HEnv} {q : Nat} {φ : Phi} {p₁ p₂ : Nat} {o₁ o₂ : Operand} (hne : p₁ ≠ p₂)
    (hT : TwoIn φ p₁ o₁ p₂ o₂) {v : H.Val} (h : phiVal env (some q) φ = some v) :
    (q = p₁ ∧ H.evalOp env o₁ = some v) ∨ (q = p₂ ∧ H.evalOp env o₂ = some v) := by
  rcases hT with h1 | h1
  · simp only [phiVal, h1, find_two] at h
    by_cases hq1 : p₁ = q
    · simp [hq1] at h; exact .inl ⟨hq1.symm, h⟩
    · by_cases hq2 : p₂ = q
      · simp [hq1, hq2] at h; exact .inr ⟨hq2.symm, h⟩
      · simp [hq1, hq2] at h
  · simp only [phiVal, h1, find_two] at h
    by_cases hq1 : p₂ = q
    · simp [hq1] at h; exact .inr ⟨hq1.symm, h⟩
    · by_cases hq2 : p₁ = q
      · simp [hq1, hq2] at h; exact .inl ⟨hq2.symm, h⟩
      · simp [hq1, hq2] at h

/-- A value in scope at the end of a block that entered `b` is bound, and fits its declared types. -/
theorem bound_of_domAt {env : HEnv} {b q : Nat} {qb : HBlock} (hi : BlockInv g structs env (some q) b)
    {x : Nat} (hx : DomAt g.skel g.dom q qb.body.length x) : Bound g structs env x := by
  obtain ⟨hpar, -, -, -, hbound⟩ := hi
  rcases hx with hp | ⟨blk', hbl', hphi | ⟨j, hj, s, hs, hv⟩⟩ | ⟨d, hne, hanc, hdef⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hp
    exact hpar p hp'
  · exact hbound q x .refl ⟨blk', hbl', Or.inl hphi⟩
  · exact hbound q x .refl ⟨blk', hbl', Or.inr ⟨s, List.mem_of_getElem? hs, hv⟩⟩
  · exact hbound d x hanc hdef

/-- A value that fits a pointer or `i256` type is an address. -/
theorem addrOk_of_fits {v : H.Val} {ty : Ty} (hty : (∃ t, ty = .ptr t) ∨ ty = .int 256)
    (hfit : v.fitsIn structs ty = true) : LsrVal.AddrOk v := by
  rcases hty with ⟨t, rfl⟩ | rfl <;> cases v <;> simp_all [H.Val.fitsIn, LsrVal.AddrOk, Ty.fieldTys]

/-- At the end of a block the definition fact is the entry fact of its successors. -/
theorem defPoint_of_blk {c : H.Ctx} {env : HEnv} {st : H.State} {q : Nat} {qb : HBlock} (hP : hPre g = true)
    (hd : DefBlk (addrSpec c X) g env st (some q)) (hqb : g.block? q = some qb) :
    DefPoint (addrSpec c X) g q qb.body.length env st := by
  intro ba ka blk s hbl hs hsupp t ht hdom
  refine hd q rfl ba ka blk s hbl hs hsupp ?_ t ht
  rcases (domAt_stmt (uniqueDefs_of hP) (stmtAt_of_hblock hbl hs ht)).mp hdom with ⟨rfl, -⟩ | ⟨-, hanc⟩
  · exact .refl
  · exact hanc

/-- The value of the init operand, an integer `m`, and the reading of the init chain at the induction variable `n` it names: an
    immediate gives itself (the chain does not read it), a variable of `X` the value `m` it holds, which is also its reading's `n`. -/
theorem init_val {X : List Nat} {env : HEnv} (hX : IntVars X env) {o : Operand} {cI aI c₀ co : Nat} {vi : H.Val}
    (hok : opOk X o = true) (hv : H.evalOp env o = some vi)
    (hc : InitRd cI aI c₀ co o) :
    ∃ m n : Nat, vi = .int 256 m ∧ (∀ i, initIvOf o = some i → env[i]? = some (.int 256 n)) ∧
      (cI : Z) + aI * n = c₀ + co * m := by
  unfold InitRd at hc
  unfold initIvOf
  cases o with
  | var x =>
    simp only [H.evalOp] at hv
    obtain ⟨m, rfl⟩ := hX x (by simpa [opOk] using hok) vi hv
    refine ⟨m, m, rfl, fun i hi => ?_, ?_⟩
    · cases hi
      exact hv
    · rw [hc.1, hc.2]
  | imm bits k =>
    simp only [opOk, beq_iff_eq] at hok
    subst hok
    simp only [H.evalOp, Option.some.injEq] at hv
    subst hv
    refine ⟨k, 0, rfl, (fun i hi => by cases hi), ?_⟩
    simpa using hc

/-- Entering the header of a family from a block gives the invariant at its first point.  The header's phis take the values of `iv` and
    `p` of the family: from the preheader the first address (the init chain's reading), from the latch the next one (`p + stepBytes`);
    from no other block. -/
theorem loopInv_hdr {c : H.Ctx} (hP : hPre g = true) {F : Fam} (hF : FamWf c.structs g X F) {env env₁ : HEnv} {q : Nat}
    {blk : HBlock} (hb : g.block? F.hdr = some blk) (hi : BlockInv g c.structs env (some q) F.hdr) {st : H.State}
    (hd : DefBlk (addrSpec c X) g env st (some q)) (hX : IntVars X env)
    (hLI : ∀ qb, g.block? q = some qb → LoopInv g F q qb.body.length env)
    (he : H.enter c.structs env (some q) blk = some env₁) : LoopInv g F F.hdr 0 env₁ := by
  intro _
  obtain ⟨bh, bp, bl, φi, φp, ty, hbh, hbp, hbl, hne, hφi, hdi, hTi, hφp, hdp, hTp, hbaseφ, hbase0, hty, hcast, hivN, hdivN,
    hsv, hdsv, hdp', hsb, hinit, hbasepre, hinitX, cI, aI, hread, hcI⟩ := hF
  have hU := uniqueDefs_of hP
  obtain rfl : blk = bh := Option.some.inj (hb.symm.trans hbh)
  have he0 := he
  rw [enter_phiVals] at he
  cases hpv : phiVals env (some q) blk.phis with
  | none => rw [hpv] at he; cases he
  | some vals =>
    rw [hpv] at he
    simp only [Option.bind_some] at he
    have hmem : blk.skel ∈ g.skel.blocks := List.mem_map_of_mem (List.mem_of_find?_eq_some hb)
    have hnd : (blk.phis.map (·.dst)).Nodup := by simpa [H.HBlock.skel] using hU.phis hmem
    obtain ⟨vp, hvp, -, hgp⟩ := enter_phis_get blk.phis vals env env₁ hpv he hnd φp hφp
    obtain ⟨vi, hvi, -, hgi⟩ := enter_phis_get blk.phis vals env env₁ hpv he hnd φi hφi
    have hbase_e : env₁[F.base]? = env[F.base]? := enter_get he0 F.base hbaseφ
    rw [hdp] at hgp
    rw [hdi] at hgi
    rcases phiVal_two hne hTp hvp with ⟨rfl, hv1⟩ | ⟨rfl, hv1⟩
    · -- from the preheader
      rcases phiVal_two hne hTi hvi with ⟨-, hv2⟩ | ⟨h, -⟩
      swap
      · exact absurd h hne
      obtain ⟨vb, hvb, hfit⟩ := bound_of_domAt hi hbasepre
      have hao : LsrVal.AddrOk vb := addrOk_of_fits hcast (hfit ty (decl_of_lookup hty))
      obtain ⟨m, n, hvim, hivn, hmn⟩ := init_val hX hinitX hv2 hcI
      obtain ⟨e₀, hroot, hre⟩ := root_anc hP hbp hi.2.2.1
      have pt : Pt c g X F.pre bp.body.length env F.initIv n :=
        ⟨hP, ⟨e₀, hroot, hre⟩, ⟨st, defPoint_of_blk hP hd hbp⟩, hX, hivn⟩
      have hr := affP_sound pt hao hvb readFuel (.var F.initAddr) cI aI hread (fun x hx => by cases hx; exact hinit)
      simp only [PtrAff] at hr
      rw [hv1] at hr
      cases hr
      subst hvim
      refine ⟨vb, m, by rw [hbase_e]; exact hvb, hao, hgi, ?_⟩
      rw [hgp]
      congr 1
      refine addrF_congr vb ?_
      push_cast
      exact hmn
    · -- from the latch
      rcases phiVal_two hne hTi hvi with ⟨h, -⟩ | ⟨-, hv2⟩
      · exact absurd h hne.symm
      obtain ⟨vb, n, h1, h2, h3, h4⟩ := hLI bl hbl hdp'
      obtain ⟨e₀, hroot, hre⟩ := root_anc hP hbl hi.2.2.1
      have pt : Pt c g X F.latch bl.body.length env (some F.iv) n :=
        ⟨hP, ⟨e₀, hroot, hre⟩, ⟨st, defPoint_of_blk hP hd hbl⟩, hX, fun i hi => by cases hi; exact h3⟩
      have hs1 : suppInst c.structs X (.base (.bin .add (.var F.iv) (.imm 256 F.step))) = true := by
        simp [suppInst, opOk]
      have hs2 : suppInst c.structs X (.base (.bin .add (.var F.p) (.imm 256 F.stepBytes))) = true := by
        simp [suppInst, opOk]
      obtain ⟨-, w1, hw1, hval1⟩ := pt.def_at hdivN hivN hs1
      obtain ⟨-, w2, hw2, hval2⟩ := pt.def_at hdsv hsv hs2
      simp only [valInst, H.evalOp, h3, arithV, if_true, Option.some.injEq] at hval1
      simp only [valInst, H.evalOp, h4, arithV_add_addrF h2 (d := F.c + F.coeff * n) (m := F.stepBytes) (d' := F.c + F.coeff * n + F.stepBytes) (by push_cast; rfl)] at hval2
      cases hval1
      cases hval2
      simp only [H.evalOp] at hv1 hv2
      rw [hw1] at hv2
      rw [hw2] at hv1
      cases hv1
      cases hv2
      refine ⟨vb, BinOp.add.eval 256 n F.step, by rw [hbase_e]; exact h1, h2, hgi, ?_⟩
      rw [hgp]
      congr 1
      refine addrF_congr vb ?_
      have := eval_add_z n F.step
      push_cast
      rw [this]
      linear_combination hsb

/-- Entering a block other than a family's header: the invariant, from the end of the block it was entered from. -/
theorem loopInv_other {c : H.Ctx} (hP : hPre g = true) {F : Fam} (hF : FamWf c.structs g X F) {env env₁ : HEnv}
    {prev : Option Nat} {b : Nat} {blk : HBlock} (hb : g.block? b = some blk) (hi : BlockInv g c.structs env prev b)
    (hne : F.hdr ≠ b) (hLI : ∀ q, prev = some q → ∀ qb, g.block? q = some qb → LoopInv g F q qb.body.length env)
    (he : H.enter c.structs env prev blk = some env₁) : LoopInv g F b 0 env₁ := by
  intro hdom
  have hU := uniqueDefs_of hP
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hi.reach
  have hanc : g.dom.Anc F.hdr b := (domAt_phi hU hF.phiP).mp hdom
  have hnp : ∀ x, PhiAt g.skel F.hdr x → x ∉ blk.phis.map (·.dst) := fun x hx hmem => by
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hmem
    exact hne (hx.unique hU (phiAt_of_hblock hb hφ))
  have hbase : F.base ∉ blk.phis.map (·.dst) := fun hmem => by
    obtain ⟨bh, bp, bl, φi, φp, ty, hbh, hbp, hbl, hne', hφi, hdi, hTi, hφp, hdp, hTp, hbaseφ, hb0, -⟩ := hF
    have hPA : PhiAt g.skel b F.base := by
      obtain ⟨φ, hφ, hφd⟩ := List.mem_map.mp hmem
      exact hφd ▸ phiAt_of_hblock hb hφ
    exact hne (Steps.DomTree.anc_antisymm hroot hre hanc ((domAt_phi hU hPA).mp hb0))
  obtain ⟨-, -, hprev⟩ := hi
  cases prev with
  | none =>
    simp only at hprev
    rcases hanc.inv with h | ⟨i, hi', _⟩
    · exact absurd h hne
    · rw [hprev] at hi'; cases hi'
  | some q =>
    obtain ⟨hqr, hedge, -⟩ := hprev
    have hanc' := (Steps.DomTree.anc_of_edge (hPre_valid hP) hqr hedge hanc).resolve_left hne
    obtain ⟨qb, hqb, -⟩ := edge_skel.mp hedge
    obtain ⟨vb, n, h1, h2, h3, h4⟩ := hLI q rfl qb hqb ((domAt_phi hU hF.phiP).mpr hanc')
    exact ⟨vb, n, by rw [enter_get he _ hbase]; exact h1, h2, by rw [enter_get he _ (hnp _ hF.phiIv)]; exact h3,
      by rw [enter_get he _ (hnp _ hF.phiP)]; exact h4⟩

end inv

/-! ## What the Bool checks give -/

section checks

variable {structs : List (String × List Ty)} {g : HFunc} {X : List Nat}

theorem baseDeclB_spec {x : Nat} (h : baseDeclB g x = true) :
    ∃ ty, g.decls.lookup x = some ty ∧ ((∃ t, ty = .ptr t) ∨ ty = .int 256) := by
  unfold baseDeclB at h
  split at h
  · next t hl => exact ⟨_, hl, .inl ⟨t, rfl⟩⟩
  · next hl => exact ⟨_, hl, .inr rfl⟩
  · cases h

theorem famWf_of_ok (hP : hPre g = true) {F : Fam} (h : famOk structs g X (Steps.defsOf g.skel) g.dom F = true) :
    FamWf structs g X F := by
  unfold famOk at h
  split at h
  · next bh bp bl h1 h2 h3 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    split at h
    · next cI aI hread =>
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, ⟨φi, hφi, hdi, hTi⟩⟩, ⟨φp, hφp, hdp, hTp⟩⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩, c11⟩, c12⟩,
        c13⟩, c14⟩, c14'⟩, c15⟩ := h
      obtain ⟨ty, hty, hcast⟩ := baseDeclB_spec c6
      have hids := hPre_ids hP
      refine ⟨bh, bp, bl, φi, φp, ty, h1, h2, h3, c1, hφi, hdi, twoIn_of_b hTi, hφp, hdp, twoIn_of_b hTp, ?_,
        Steps.useOk_sound hids c5, hty, hcast, c7, Steps.useOk_sound hids c8, c9, Steps.useOk_sound hids c10,
        Steps.useOk_sound hids c11, ?_, Steps.useOk_sound hids c13, Steps.useOk_sound hids c14, c14', cI, aI, hread,
        initRead_of_b c15⟩
      · simpa using c4
      · have := cg_iff.mp c12
        push_cast at this
        exact this
    · exact absurd h.2 (by simp)
  · cases h

theorem entryWf_of_ok (hP : hPre g = true) {fams : List Fam} {v : Nat} {o : Operand}
    (h : entryOk structs g X (Steps.defsOf g.skel) g.dom fams v o = true) : EntryWf structs g X fams v o := by
  unfold entryOk at h
  obtain ⟨F, hF, hF'⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hF'
  obtain ⟨hvb, hm⟩ := hF'
  have hids := hPre_ids hP
  split at hm
  · next b k i' cT aT hl hread =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨haT, hm⟩ := hm
    obtain ⟨blk, s, ty, hb, hs, hd, -⟩ := defLoc_spec hP hl
    refine ⟨F, hF, b, k, blk, s, ty, cT, aT, hb, hs, hd, hvb, hread, ?_, ?_⟩
    · have := cg_iff.mp haT
      push_cast at this
      exact this
    · split at hm
      · next x =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hm
        rcases hm with ⟨⟨hx, hc⟩, hu⟩ | hm
        · refine .inl ⟨by rw [hx], ?_, Steps.useOk_sound hids hu⟩
          have := cg_iff.mp hc
          push_cast at this
          exact this
        · split at hm
          · next bt kt i hlt =>
            split at hm
            · next p' off isAdd hoff =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hm
              obtain ⟨⟨⟨hp', hc⟩, hu1⟩, hu2⟩ := hm
              obtain ⟨blkt, st, tty, hbt, hst, hdt, hi⟩ := defLoc_spec hP hlt
              subst hp'
              refine .inr ⟨x, bt, kt, blkt, st, tty, off, isAdd, rfl, hbt, hst, hdt, by rw [hi]; exact hoff, ?_,
                Steps.useOk_sound hids hu1, Steps.useOk_sound hids hu2⟩
              have := cg_iff.mp hc
              push_cast at this
              exact this
            · cases hm
          · cases hm
      · cases hm
  · cases hm

/-- Every read of an aliased value has its alias in scope. -/
theorem coveredB_sound (hP : hPre g = true) {L : List (Nat × Operand)} (hC : coveredB g (Steps.defsOf g.skel) g.dom L = true) :
    AliasGen.Covered g L := by
  intro v x hl b blk hb hr
  have hq := List.all_eq_true.mp hC (v, .var x) (Steps.mem_of_lookup hl)
  have hbm : blk ∈ g.blocks := List.mem_of_find?_eq_some hb
  have hid : blk.id = b := by simpa using List.find?_some hb
  have hids := hPre_ids hP
  have h1 := List.all_eq_true.mp hq blk hbm
  simp only [Bool.and_eq_true] at h1
  obtain ⟨⟨hA, hB⟩, hCc⟩ := h1
  refine ⟨fun k s hs ho => ?_, fun ho => ?_, fun φ hφ q hq' hqv pblk hpb hpr => ?_⟩
  · have h2 := List.all_eq_true.mp hA (s, k) (List.mem_zipIdx_iff_getElem?.mpr hs)
    have hc : (s.inst.ops.flatMap Operand.ids).contains v = true :=
      List.elem_eq_true_of_mem (List.mem_flatMap.mpr ⟨.var v, ho, by simp [Operand.ids]⟩)
    simp only [hc, Bool.not_true, Bool.false_or] at h2
    rw [← hid]
    exact Steps.useOk_sound hids h2
  · have hc : (blk.term.ops.flatMap Operand.ids).contains v = true :=
      List.elem_eq_true_of_mem (List.mem_flatMap.mpr ⟨.var v, ho, by simp [Operand.ids]⟩)
    simp only [hc, Bool.not_true, Bool.false_or] at hB
    rw [← hid]
    exact Steps.useOk_sound hids hB
  · have h2 := List.all_eq_true.mp (List.all_eq_true.mp hCc φ hφ) q hq'
    have hc : q.1.ids.contains v = true := by
      rw [hqv]
      simp [Operand.ids]
    simp only [hc, Bool.not_true, Bool.false_or, hpb] at h2
    have hpid : pblk.id = q.2 := by simpa using List.find?_some hpb
    rw [← hpid]
    exact Steps.useOk_sound hids h2

end checks

/-! ## The client -/

/-- What the checks give. -/
structure Wf (c : H.Ctx) (g : HFunc) (X : List Nat) (fams : List Fam) (L : List (Nat × Operand)) : Prop where
  hP : hPre g = true
  hX : intVarsOk g X = true
  fam : ∀ F ∈ fams, FamWf c.structs g X F
  ent : ∀ q ∈ L, EntryWf c.structs g X fams q.1 q.2
  cov : AliasGen.Covered g L

section sim

variable {c : H.Ctx} {I : ExecutionEnv} {g : HFunc} {X : List Nat} {fams : List Fam} {L : List (Nat × Operand)}

/-- Each entry is located at the definition of its value, or of its alias when that comes after. -/
theorem Wf.located (hW : Wf c g X fams L) : AliasGen.Located g L := by
  intro v o hl
  obtain ⟨F, hF, b, k, blk, s, ty, cT, aT, hb, hs, hd, hvb, hread, haT, hcase⟩ := hW.ent (v, o) (Steps.mem_of_lookup hl)
  dsimp only at hd hvb hread hcase
  left
  rcases hcase with ⟨rfl, hc, hdp⟩ | ⟨t, bt, kt, blkt, st, tty, off, isAdd, rfl, hbt, hst, hdt, hoff, hc, hdv, hdp⟩
  · have hvm : v ∈ s.dsts.map (·.1) := by simp [hd]
    exact ⟨b, k, blk, s, hb, hs, .inl hvm, .inl hvm, fun x hx => by cases hx; exact .inr hdp⟩
  · have htm : t ∈ st.dsts.map (·.1) := by simp [hdt]
    exact ⟨bt, kt, blkt, st, hbt, hst, .inr ⟨t, rfl, htm⟩, .inr hdv, fun x hx => by cases hx; exact .inl htm⟩

/-- The statement that defines the value of an entry is of the spec, whatever it is: its instruction and its place. -/
theorem entry_def (hW : Wf c g X fams L) {v : Nat} {o : Operand} (hl : L.lookup v = some o) :
    ∃ F ∈ fams, ∃ (b k : Nat) (blk : HBlock) (s : HStmt) (ty : Ty) (cT aT : Nat), g.block? b = some blk ∧
      blk.body[k]? = some s ∧ s.dsts = [(v, ty)] ∧ v ≠ F.base ∧ defInst g v = some s.inst ∧ suppInst c.structs X s.inst = true ∧
      affP c.structs g X F.base (some F.iv) readFuel (.var v) = some (cT, aT) ∧ (aT : Z) = F.coeff ∧
      ((o = .var F.p ∧ (cT : Z) = F.c ∧ DomAt g.skel g.dom b k F.p) ∨
        ∃ (t bt kt : Nat) (blkt : HBlock) (st : HStmt) (tty : Ty) (off : Nat) (isAdd : Bool), o = .var t ∧
          g.block? bt = some blkt ∧ blkt.body[kt]? = some st ∧ st.dsts = [(t, tty)] ∧ offOf st.inst = some (F.p, off, isAdd) ∧
          (cT : Z) = F.c + offBytes off isAdd ∧ DomAt g.skel g.dom bt kt v ∧ DomAt g.skel g.dom bt kt F.p) := by
  obtain ⟨F, hF, b, k, blk, s, ty, cT, aT, hb, hs, hd, hvb, hread, haT, hcase⟩ := hW.ent (v, o) (Steps.mem_of_lookup hl)
  dsimp only at hd hvb hread hcase
  obtain ⟨i, hdi, hsup⟩ := affP_supp (fuel := 11) hread hvb
  obtain ⟨ba, ka, blkd, sd, tyd, hbd, hsd, hdd, hid⟩ := defInst_spec hW.hP hdi
  obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt (v := v) hW.hP hbd hsd (by simp [hdd]) hb hs (by simp [hd])
  exact ⟨F, hF, b, k, blk, s, ty, cT, aT, hb, hs, hd, hvb, by rw [hid]; exact hdi, by rw [hid]; exact hsup, hread, haT, hcase⟩

theorem offOf_cases {i : HInst} {p off : Nat} {isAdd : Bool} (h : offOf i = some (p, off, isAdd)) :
    (isAdd = true ∧ i = .base (.bin .add (.var p) (.imm 256 off))) ∨ (isAdd = false ∧ i = .base (.bin .sub (.var p) (.imm 256 off))) := by
  unfold offOf at h
  split at h
  · next p' off' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inl ⟨rfl, rfl⟩
  · next p' off' =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .inr ⟨rfl, rfl⟩
  · cases h

/-- At a point where the family's phi is in scope, the value of the statement that defines `v` is the reading of `v` at the base and
    the induction variable the invariant gives. -/
theorem entry_val (hW : Wf c g X fams L) {F : Fam} (hF : F ∈ fams) {b k : Nat} {blk : HBlock}
    (hb : g.block? b = some blk) (hr : (g.dom.reach.find? b).isSome = true) {e : HEnv} {st : H.State}
    (hd : DefPoint (addrSpec c X) g b k e st) (hX : IntVars X e) (hI : LoopInv g F b k e) (hdp : DomAt g.skel g.dom b k F.p)
    {v cT aT : Nat} (hvb : v ≠ F.base) (hread : affP c.structs g X F.base (some F.iv) readFuel (.var v) = some (cT, aT))
    {i : HInst} (hdi : defInst g v = some i) (hops : ∀ y, Operand.var y ∈ i.ops → DomAt g.skel g.dom b k y) :
    ∃ (vb : H.Val) (n : Nat), e[F.p]? = some (addrF vb (F.c + F.coeff * n)) ∧
      valInst c.structs e i = some (addrF vb (cT + aT * n)) := by
  obtain ⟨vb, n, h1, h2, h3, h4⟩ := hI hdp
  obtain ⟨e₀, hroot, hre⟩ := root_anc hW.hP hb hr
  have pt : Pt c g X b k e (some F.iv) n := ⟨hW.hP, ⟨e₀, hroot, hre⟩, ⟨st, hd⟩, hX, fun i hi => by cases hi; exact h3⟩
  exact ⟨vb, n, h4, affP_val (fuel := 11) pt h2 h1 hread hvb hdi hops⟩

/-- A statement that gives values completes the entries it is the location of. -/
theorem completes_lsr (hW : Wf c g X fams L) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : g.block? b = some blk)
    (hr : (g.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some s) {e e₁ : HEnv} {st st' : H.State}
    {vals : List H.Val} (hd : DefPoint (addrSpec c X) g b k e st) (hX : IntVars X e) (hI : ∀ F ∈ fams, LoopInv g F b k e)
    (hst : HStep c I e st s (.ok vals st')) (hbv : H.bindVals c.structs e s.dsts vals = some e₁) :
    AliasGen.Completes g L b k s e₁ := by
  have hP := hW.hP
  have hU := uniqueDefs_of hP
  intro v o hl hdv hv hx
  obtain ⟨F, hF, b0, k0, blk0, s0, ty, cT, aT, hb0, hs0, hd0, hvb, hdi, hsupp0, hread, haT, hcase⟩ := entry_def hW hl
  obtain ⟨e₀, hroot, hre⟩ := root_anc hP hb hr
  rcases hcase with ⟨rfl, hcT, hdp⟩ | ⟨t, bt, kt, blkt, st₀, tty, off, isAdd, rfl, hbt, hst₀, hdt, hoff, hcT, hdv', hdp'⟩
  · -- the phi
    have hvd : v ∈ s.dsts.map (·.1) := by
      rcases hdv with h | ⟨x, hx', hxs⟩
      · exact h
      · cases hx'
        exact absurd hxs (fun hh => (hW.fam F hF).phiP.not_stmt hU (stmtAt_of_hblock hb hs hh))
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt (v := v) hP hb0 hs0 (by simp [hd0]) hb hs hvd
    have hsupp : (addrSpec c X).supp s = true := by simp [addrSpec, suppStmt, hd0, hsupp0]
    obtain ⟨w, hw, hvals⟩ := (addrSpec c X).run hsupp hX hst
    have hops : ∀ y, Operand.var y ∈ s.inst.ops → DomAt g.skel g.dom b k y := fun y hy =>
      ops_domAt hP hb hr hs _ (by rw [← HInst.ops_eq_args]; exact hy) y rfl
    obtain ⟨vb, n, hp, hval⟩ := entry_val hW hF hb hr hd hX (hI F hF) hdp hvb hread hdi hops
    have hw' : w = addrF vb (cT + aT * n) := Option.some.inj (hw.symm.trans hval)
    refine AliasGen.completes_entry (L := L) hP (.inl ⟨b, k, blk, s, hb, hs, hvd, fun x hx => by cases hx; exact hdp⟩) hb hr hs hbv ?_ hdv hv
    intro j hj
    obtain rfl : j = 0 := by
      cases j with
      | zero => rfl
      | succ j => simp [hd0] at hj
    refine ⟨w, by simp [hvals], ?_⟩
    simp only [H.evalOp, hp]
    congr 1
    rw [hw']
    refine addrF_congr vb ?_
    push_cast
    rw [hcT, haT]
  · -- an offset add
    have hxt : DomAt g.skel g.dom b (k + 1) t := hx t rfl
    have htm : t ∈ st₀.dsts.map (·.1) := by simp [hdt]
    by_cases hvd : v ∈ s.dsts.map (·.1)
    · -- `t` is defined after `v`: it is not in scope after the statement that defines `v`
      exfalso
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt (v := v) hP hb0 hs0 (by simp [hd0]) hb hs hvd
      have hSt := stmtAt_of_hblock hbt hst₀ htm
      have hSv := stmtAt_of_hblock hb hs hvd
      rcases (domAt_stmt hU hSt).mp hxt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases (domAt_stmt hU hSv).mp hdv' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · subst h1; omega
      · exact h3 h1.symm
      · exact h1 h3.symm
      · exact h1 (Steps.DomTree.anc_antisymm hroot hre h2 h4)
    · have hts : t ∈ s.dsts.map (·.1) := by
        rcases hdv with h | ⟨x, hx', hxs⟩
        · exact absurd h hvd
        · cases hx'; exact hxs
      obtain ⟨rfl, rfl, rfl, rfl⟩ := same_stmt (v := t) hP hbt hst₀ htm hb hs hts
      have hI0 := hI F hF
      obtain ⟨vb, n, h1, h2, h3, h4⟩ := hI0 hdp'
      have pt : Pt c g X b k e (some F.iv) n := ⟨hP, ⟨e₀, hroot, hre⟩, ⟨st, hd⟩, hX, fun i hi => by cases hi; exact h3⟩
      -- the value of `v`
      obtain ⟨hopsv, w', hw', hvalv⟩ := pt.def_at hdv' hdi hsupp0
      have hvalv' := affP_val (fuel := 11) pt h2 h1 hread hvb hdi hopsv
      rw [hvalv'] at hvalv
      have hw'' : w' = addrF vb (cT + aT * n) := (Option.some.inj hvalv).symm
      -- the value of the offset add
      have hsupp : suppInst c.structs X s.inst = true := by
        rcases offOf_cases hoff with ⟨-, hi⟩ | ⟨-, hi⟩ <;> simp [hi, suppInst, opOk]
      have hsuppS : (addrSpec c X).supp s = true := by simp [addrSpec, suppStmt, hdt, hsupp]
      obtain ⟨w, hw, hvals⟩ := (addrSpec c X).run hsuppS hX hst
      have hw2 : w = addrF vb (F.c + F.coeff * n + offBytes off isAdd) := by
        have hw : valInst c.structs e s.inst = some w := hw
        rcases offOf_cases hoff with ⟨hA, hi⟩ | ⟨hA, hi⟩
        · rw [hi] at hw
          simp only [valInst, H.evalOp, h4] at hw
          rw [arithV_add_addrF h2 (d := F.c + F.coeff * n) (m := off) (d' := F.c + F.coeff * n + offBytes off isAdd)
            (by subst hA; simp [offBytes])] at hw
          exact (Option.some.inj hw).symm
        · rw [hi] at hw
          simp only [valInst, H.evalOp, h4] at hw
          rw [arithV_sub_addrF h2 (d := F.c + F.coeff * n) (m := off) (d' := F.c + F.coeff * n + offBytes off isAdd)
            (by subst hA; simp only [offBytes, Bool.false_eq_true, if_false, Nat.cast_add, natCast_negMod]; ring)] at hw
          exact (Option.some.inj hw).symm
      refine AliasGen.completes_tgt hP hb hs hbv hts hvd ?_
      intro j hj
      obtain rfl : j = 0 := by
        cases j with
        | zero => rfl
        | succ j => simp [hdt] at hj
      refine ⟨w, by simp [hvals], ?_⟩
      rw [hw', hw'', hw2]
      congr 1
      refine addrF_congr vb ?_
      push_cast
      rw [hcT, haT]
      ring

/-- A call completes no entry: it defines neither a value nor an alias of an entry. -/
theorem completes_call (hW : Wf c g X fams L) {b k : Nat} {blk : HBlock} {s : HStmt} (hb : g.block? b = some blk)
    (hs : blk.body[k]? = some s) {f : String} {as : List Operand} (hsi : s.inst = .base (.call f as)) {e₁ : HEnv} :
    AliasGen.Completes g L b k s e₁ := by
  have hP := hW.hP
  have hU := uniqueDefs_of hP
  intro v o hl hdv hv hx
  exfalso
  obtain ⟨F, hF, b0, k0, blk0, s0, ty, cT, aT, hb0, hs0, hd0, hvb, hdi, hsupp0, hread, haT, hcase⟩ := entry_def hW hl
  have hvcall : v ∈ s.dsts.map (·.1) → False := fun hvd => by
    obtain ⟨-, -, -, rfl⟩ := same_stmt (v := v) hP hb0 hs0 (by simp [hd0]) hb hs hvd
    rw [hsi] at hsupp0
    simp [suppInst] at hsupp0
  rcases hdv with hvd | ⟨x, hxo, hxs⟩
  · exact hvcall hvd
  · rcases hcase with ⟨rfl, -, -⟩ | ⟨t, bt, kt, blkt, st₀, tty, off, isAdd, rfl, hbt, hst₀, hdt, hoff, -, -, -⟩
    · cases hxo
      exact (hW.fam F hF).phiP.not_stmt hU (stmtAt_of_hblock hb hs hxs)
    · have hxt : t = x := Operand.var.inj hxo
      subst hxt
      obtain ⟨-, -, -, rfl⟩ := same_stmt (v := t) hP hbt hst₀ (by simp [hdt]) hb hs hxs
      rw [hsi] at hoff
      simp [offOf] at hoff

/-- Entering a block: the invariant of each family. -/
theorem loopInv_zero (hW : Wf c g X fams L) {env env₁ : HEnv} {prev : Option Nat} {b : Nat} {blk : HBlock}
    (hb : g.block? b = some blk) (hi : BlockInv g c.structs env prev b) {st : H.State}
    (hd : DefBlk (addrSpec c X) g env st prev) (hX : IntVars X env)
    (hLI : ∀ F ∈ fams, ∀ q, prev = some q → ∀ qb, g.block? q = some qb → LoopInv g F q qb.body.length env)
    (he : H.enter c.structs env prev blk = some env₁) : ∀ F ∈ fams, LoopInv g F b 0 env₁ := by
  intro F hF
  by_cases hbe : F.hdr = b
  · subst hbe
    cases prev with
    | none =>
      obtain ⟨bh, -, -, -, φp, -, hbh, -, -, -, -, -, -, hφp, -⟩ := hW.fam F hF
      obtain rfl : blk = bh := Option.some.inj (hb.symm.trans hbh)
      exact (AggSplit.enter_none_mem hφp he).elim
    | some q => exact loopInv_hdr hW.hP (hW.fam F hF) hb hi hd hX (hLI F hF q rfl) he
  · exact loopInv_other hW.hP (hW.fam F hF) hb hi hbe (hLI F hF) he

/-- A state, at which the client reads its entry fact for `loopInv_zero` (`addrSpec` reads no state). -/
def anySt : H.State := { world := { accounts := default, logs := default } }

/-- The facts along a run: the definitions of the address statements (at every state: `valInst` reads none), the integer variables,
    the invariants of the families. -/
def client (hW : Wf c g X fams L) : AliasGen.Client g L c I where
  P b k e := (∀ st, DefPoint (addrSpec c X) g b k e st) ∧ IntVars X e ∧ ∀ F ∈ fams, LoopInv g F b k e
  stepOk hb hr hs _ hd hst hbv :=
    ⟨fun _ => DefFacts.defPoint_succ hW.hP hb hr hs (hd.1 _) hbv fun hsupp =>
        let ⟨w, hw, hv⟩ := (addrSpec c X).run hsupp hd.2.1 hst; ⟨w, hw, hv⟩,
      IntVars.intVars_step hW.hX (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hd.2.1 hst hbv,
      fun F hF => loopInv_succ hW.hP (hW.fam F hF) hb hr hs hbv (hd.2.2 F hF)⟩
  stepCall hb hr hs _ hd hsi hbv :=
    ⟨fun _ => DefFacts.defPoint_succ hW.hP hb hr hs (hd.1 _) hbv fun hsupp => by
        have := (suppStmt_spec hsupp).2
        rw [hsi] at this
        simp [suppInst] at this,
      IntVars.intVars_call hW.hX (List.mem_of_find?_eq_some hb) (List.mem_of_getElem? hs) hsi hd.2.1 hbv,
      fun F hF => loopInv_succ hW.hP (hW.fam F hF) hb hr hs hbv (hd.2.2 F hF)⟩
  hidStep hb hr hs _ hd hst hbv := completes_lsr hW hb hr hs (hd.1 _) hd.2.1 hd.2.2 hst hbv
  hidCall hb _ hs _ _ hsi _ := completes_call hW hb hs hsi
  Pb e prev _ := (∀ st, DefBlk (addrSpec c X) g e st prev) ∧ IntVars X e ∧
    ∀ F ∈ fams, ∀ q, prev = some q → ∀ qb, g.block? q = some qb → LoopInv g F q qb.body.length e
  zero hb hi _ hpb he :=
    ⟨fun _ => DefFacts.defPoint_zero hW.hP hb hi (hpb.1 _) he,
      IntVars.intVars_enter hW.hX (List.mem_of_find?_eq_some hb) hpb.2.1 he,
      loopInv_zero hW hb hi (hpb.1 anySt) hpb.2.1 hpb.2.2 he⟩
  edge hb _ _ hd _ :=
    ⟨fun _ => DefFacts.defPoint_edge hb (hd.1 _), hd.2.1, fun F hF q hq qb hqb => by
      cases hq
      exact (Option.some.inj (hb.symm.trans hqb)) ▸ hd.2.2 F hF⟩
  init _ hbv := ⟨(fun _ _ hp => by cases hp), IntVars.intVars_init hW.hX hbv, (fun _ _ _ hp => by cases hp)⟩

/-- The uses of the old addresses replaced by the new ones: the same behaviour, for any calls. -/
theorem lsr_sim (hW : Wf c g X fams L) :
    FuncSim (HLang c I) (Rel.eqSub (HLang c I)) (mapFunc L g) g :=
  AliasGen.aliasSim_gen hW.hP hW.located hW.cov (client hW)

end sim

end Fe.Sonatina.Stage3.Place.LsrAlias
