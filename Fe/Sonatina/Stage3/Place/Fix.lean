import Fe.Sonatina.Stage3.Place.FixTerm
import Fe.Sonatina.Stage3.Place.SpillShape

/-!
# The terminal fixed buffer obligation

`FnUnp.fixOblSp`: `FixKSp` at every terminal fixed buffer site (rule S6).  From the site, H
allocates the buffer and `SR` holds (`fixSiteStep`); the rest of the site's block and every block
after it (the reach set, by induction on the number of blocks the run goes through: `sfxBlocksSp`)
run statement by statement (`sfxWalkSp`: pure statements, stores through the buffer) and end in a
halt H excuses or a jump to a block after the site.  The machine side is a run `ExecSp` allows.  The
buffer's bytes miss the function's reserve (rule S9) and the words its callers protect (the buffer's
range is in the function's footprint), so a havoc keeps `SR` (`SR.havoc`), and a statement, which
writes the buffer and below `0x60` only (`WriteBuf`), keeps the reserve and the protected words.
`evm_return_code`'s `codecopy` to `0` does not: it is only in a section with no reserve (rule S9),
where nothing is protected.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

theorem fixStmtOk_cases {O : Orig} {M : List Nat} {t : Nat} {s : HStmt}
    (h : fixStmtOk O M t s = true) :
    sfxPure s.inst = true ∨ ∃ a v, ((∃ t', s.inst = .base (.mstore a v t')) ∨
      s.inst = .base (.evm .mstore [a, v]) ∨ s.inst = .base (.evm .mstore8 [a, v])) ∧
      fixInM M a = true := by
  unfold fixStmtOk at h
  split at h
  all_goals first
    | (left; rename_i hi; rw [hi]; rfl)
    | (right; rename_i a v t' hi; exact ⟨a, v, Or.inl ⟨t', hi⟩, h⟩)
    | (right; rename_i a v hi; exact ⟨a, v, Or.inr (Or.inl hi), h⟩)
    | (right; rename_i a v hi; exact ⟨a, v, Or.inr (Or.inr hi), h⟩)
    | cases h

/-- The template of a statement allowed after a terminal fixed buffer has the shape `sandwich`
    takes. -/
theorem sfx_shape {hh : Bool} {c : FCtx} {cM : Ctx} {I : Ethereum.ExecutionEnv} {vm vm' : VM}
    {s : HStmt}
    {mb mb' : Nat} {ms ms' : List Stmt} {callee? : Option Nat} {ds : List Nat} {O : Orig}
    {M : List Nat} {t : Nat} (hok : fixStmtOk O M t s = true)
    (h : stmt c true vm s mb ms callee? = some (vm', mb', ms', ds)) :
    ∃ pre, ms = pre ++ ms' ∧ TemplShape hh cM I pre := by
  have h0 := h
  unfold stmt at h0
  split at h0
  next op a b' x tx hi hd => exact shape_bin hi hd h
  next op a b' x tx hi hd => exact shape_cmp hi hd h
  next a x tx hi hd => exact shape_isZero hi hd h
  next a x tx hi hd => exact shape_not hi hd h
  next a x tx hi hd => exact shape_neg hi hd h
  next a x tx hi hd => exact shape_clz hi hd h
  next => simp at h0
  next op a b' x tx y ty hi hd => exact shape_ovf hi hd h
  next op a b' t x tx hi hd => exact shape_sat hi hd h
  next op a t x tx hi hd => exact shape_cast hi hd h
  next a x tx hi hd => exact shape_blackBox hi hd h
  next sym x tx hi hd => exact shape_symAddr hi hd h
  next sym x tx hi hd => exact shape_symSize hi hd h
  next dsts op args hi => exact shape_evm hi h
  next a t x tx hi hd => simp [fixStmtOk, hi] at hok
  next a v t hi hd => exact shape_mstore hi hd h
  next d l hi hd => simp [fixStmtOk, hi] at hok
  next a l x tx hi hd => simp [fixStmtOk, hi] at hok
  next a t x tx hi hd => exact shape_truncNuw hi hd h
  next bt base idxs x tx hi hd => exact shape_gep hi hd h
  next t x tx hi hd => simp [fixStmtOk, hi] at hok
  next a x tx hi hd => simp [fixStmtOk, hi] at hok
  next gn args dsts hi => simp [fixStmtOk, hi] at hok
  next => simp at h0

/-- `evm_return_code`'s machine statements: the `codecopy` to `0`, and the return. -/
theorem termOk_returnCode {c : FCtx} {vm : VM} {rets : List Ty} {o l : Operand} {ms : List Stmt}
    {mt : Term} (h : termOk c vm rets (.returnCode o l) ms mt = true) :
    ∃ o' l', ms = [⟨[], .evm .codeCopy [imm 0, o', l']⟩] ∧ mt = .evmReturn (imm 0) l' := by
  simp only [termOk, Option.isSome_iff_exists, Option.bind_eq_bind] at h
  obtain ⟨_, h⟩ := h
  split at h
  · obtain ⟨o', -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l', -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hrest, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · next hc2 =>
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hc2
      obtain ⟨rfl, rfl⟩ := hc2
      exact ⟨o', l', take0_some hrest, rfl⟩
    · cases h
  · cases h

/-- The machine statements of a word terminator are stores below `0x60`, and its terminator reads
    below `0x60`. -/
theorem termOk_low {hh : Bool} {c : FCtx} {vm : VM} {rets : List Ty} {t : HTerm} {ms : List Stmt}
    {mt : Term} (h : termOk c vm rets t ms mt = true) (hb : ∀ tm, t ≠ .base tm)
    (hc : ∀ o l, t ≠ .returnCode o l) : (∀ s ∈ ms, LowStmt hh s) ∧ LowTerm mt := by
  cases t with
  | base tm => exact absurd rfl (hb tm)
  | returnCode o l => exact absurd rfl (hc o l)
  | revertWord s wd =>
    have h' : revertWordOk c vm s wd ms mt = true := h
    obtain ⟨w', hw', hmt, -, -, hsel⟩ := revertWordOk_some h'
    refine ⟨?_, Or.inl hmt⟩
    rcases hsel with ⟨b', v, rfl, rfl⟩ | ⟨x, s', t, rfl, hs', hne, rfl⟩
    · intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl
      · exact LowStmt.store (a := 0) (by norm_num)
      · exact LowStmt.store (a := 4) (by norm_num)
    · intro st hst
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl
      · exact LowStmt.ro (LowRO.pure rfl)
      · exact LowStmt.store (a := 0) (by norm_num)
      · exact LowStmt.store (a := 4) (by norm_num)
  | returnWord wd =>
    have h' : wordTermOk c vm wd ms mt returnWordTerm = true := h
    obtain ⟨w', hw', hmt, -, hms⟩ := wordTermOk_some h'
    subst hms
    refine ⟨?_, Or.inr (Or.inl hmt)⟩
    intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    exact LowStmt.store (a := 0) (by norm_num)
  | revertBareWord wd =>
    have h' : wordTermOk c vm wd ms mt revertBareWordTerm = true := h
    obtain ⟨w', hw', hmt, -, hms⟩ := wordTermOk_some h'
    subst hms
    refine ⟨?_, Or.inr (Or.inr hmt)⟩
    intro st hst
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    subst hst
    exact LowStmt.store (a := 0) (by norm_num)

/-- The stores before a word terminator lie in `[0, 36)` for `evm_revert_word`, in `[0, 32)` for
    the word return and the bare revert. -/
theorem termOk_stores {c : FCtx} {vm : VM} {rets : List Ty} {t : HTerm} {ms : List Stmt}
    {mt : Term} (h : termOk c vm rets t ms mt = true) :
    ∀ s ∈ ms, ∀ ds a v, s = ⟨ds, .evm .mstore [imm a, v]⟩ →
      ((∃ s' wd, t = .revertWord s' wd) ∧ a + 32 ≤ 36) ∨
      ((∃ wd, t = .returnWord wd ∨ t = .revertBareWord wd) ∧ a + 32 ≤ 32) := by
  intro st hst ds a v he
  subst he
  cases t with
  | base tm =>
    simp only [termOk, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
    rw [h.1] at hst; cases hst
  | returnCode o l =>
    obtain ⟨o', l', rfl, -⟩ := termOk_returnCode h
    simp at hst
  | revertWord s wd =>
    have h' : revertWordOk c vm s wd ms mt = true := h
    obtain ⟨w', hw', hmt, -, -, hsel⟩ := revertWordOk_some h'
    refine Or.inl ⟨⟨s, wd, rfl⟩, ?_⟩
    rcases hsel with ⟨b', v', -, rfl⟩ | ⟨x, s', t', -, -, -, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with h1 | h1 <;> (simp [imm] at h1; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with h1 | h1 | h1 <;> (simp [imm] at h1; try omega)
  | returnWord wd =>
    have h' : wordTermOk c vm wd ms mt returnWordTerm = true := h
    obtain ⟨w', -, -, -, rfl⟩ := wordTermOk_some h'
    refine Or.inr ⟨⟨wd, Or.inl rfl⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    simp [imm] at hst; omega
  | revertBareWord wd =>
    have h' : wordTermOk c vm wd ms mt revertBareWordTerm = true := h
    obtain ⟨w', -, -, -, rfl⟩ := wordTermOk_some h'
    refine Or.inr ⟨⟨wd, Or.inr rfl⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
    simp [imm] at hst; omega

section rel

variable {S : SecFacts} {fn : Fn} {kt base n t : Nat} {b : HBlock} {j : Nat} {L : List Nat}
  {g : Ghost} {hst : H.State} {w : World} {envH : HEnv} {envM : Env}

theorem SR.mono (hR : SR S fn kt base n t b j L g hst w envH envM) {L' : List Nat}
    (hL : ∀ x ∈ L', x ∈ L) : SR S fn kt base n t b j L' g hst w envH envM :=
  { hR with vals := fun x hx => hR.vals x (hL x hx) }

/-- A havoc that misses the buffer keeps `SR`. -/
theorem SR.havoc (hR : SR S fn kt base n t b j L g hst w envH envM) {Rs : List (Nat × Nat)}
    {inh : List Nat} {w' : World} (hv : Havoc Rs inh w w')
    (hRs : ∀ k, k < n → ¬ InRanges Rs (base + k)) : SR S fn kt base n t b j L g hst w' envH envM :=
  { hR with
    world := by
      have : { w' with memory := hst.world.memory } = { w with memory := hst.world.memory } := by
        conv_lhs => rw [hv.1]
      exact this.trans hR.world
    buf := fun k hk => by
      have hm : mem w'.memory (base + k) = mem w.memory (base + k) := by
        by_contra hne
        exact hRs k hk (hv.2 _ hne).1
      rw [hm]
      exact hR.buf k hk }

end rel

/-- A step that writes the buffer only keeps a reserve, fixed slots and protected words that miss
    the buffer. -/
theorem WriteBuf.kept {E : SpEnv} {f : String} {inh : List Nat} {s : Stmt} {base n : Nat}
    {w w' : World} (hnr : ∀ k, k < n → ¬ InRanges (E.Res f ++ slotRanges (E.Slots f)) (base + k))
    (hni : ∀ k, k < n → ¬ InWords inh (base + k)) (h : WriteBuf base n w w') :
    Kept (KeptBy E f inh s) w w' := by
  intro x hx
  refine h x fun ⟨h1, h2⟩ => ?_
  obtain ⟨k, rfl⟩ : ∃ k, x = base + k := ⟨x - base, by omega⟩
  rcases hx with hx | ⟨r, hr, hx⟩ | ⟨-, y, hy, hx⟩
  · exact hni k (by omega) hx
  · exact hnr k (by omega) ⟨r, List.mem_append_left _ hr, hx⟩
  · exact hnr k (by omega) ⟨(y, y + 32), List.mem_append_right _ (List.mem_map_of_mem hy), hx⟩

theorem enter_other {structs : List (String × List Ty)} {env env₁ : HEnv} {p : Option Nat}
    {db : HBlock} (h : H.enter structs env p db = some env₁) {y : Nat} (hy : y ∉ db.phis.map (·.dst)) :
    env₁[y]? = env[y]? := by
  simp only [H.enter, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vals, -, hbv⟩ := h
  exact bindVals_other hbv (by simpa [List.map_map, Function.comp_def] using hy)

section defs

variable (P : HSection) (I : Fe.EVM.Env) (S : SecFacts)

/-- H's run of the statements `rest` of block `b` and on, after a site, against the machine's
    result: it halts in an outcome that excuses it. -/
def STail (fn : Fn) (b : HBlock) (rest : List HStmt) (envH : HEnv) (hst : H.State)
    (r : Except (Exit World) (List Val × World)) : Prop :=
  ∃ ob, ExecBody P I envH rest hst ob ∧ match ob with
    | .halt o => Excuses o r
    | .cont env₂ st₂ => ∃ o, TermRun P I fn.f b env₂ st₂ (.halt o) ∧ Excuses o r

/-- A run of machine block `id` after the site, entered from `prev`, at the region start of a
    block after the site entered by H from block `pb` with `SR`: H halts excusing it. -/
def RBQ (fn : Fn) (kt base n t : Nat) (bt : HBlock) (env : Env) (prev : Option Nat) (id : Nat)
    (w : World) (r : Except (Exit World) (List Val × World)) : Prop :=
  ∀ db ∈ fn.f.blocks, ∀ dblk, fn.start db = some (id, dblk) → db.id ∈ fixR fn.f bt →
    ∀ pb ∈ fn.f.blocks, PrevOk fn (some pb.id) prev → ∀ g hst envH,
      SR S fn kt base n t pb pb.body.length (liveOut fn.f fn.L pb) g hst w envH env →
      stepTerm I envH hst pb.term = .goto db.id →
      ∃ o, ExecBlocks P I fn.f envH (some pb.id) db.id hst (.halt o) ∧ Excuses o r

end defs

section unp

variable {src : HSection} {low : Module} {r : Record} {fn : Fn} {fr : FuncRec} {fl : FuncLower}
  {e : HBlock} {me : Block} {be : Nat} {rs : List (Nat × Nat × List (List Nat) × List Nat)}

/-- What follows a block's statements: nothing; the stores of `evm_revert_word` and of the word
    terminals; or `evm_return_code`'s `codecopy` and its return. -/
theorem FnUnp.termShape {hh : Bool} (U : FnUnp src low r fn fr fl e me be rs) :
    ∀ b ∈ fn.f.blocks, ∀ mb ms cs, fn.pos b b.body.length = some (mb, ms, cs) →
      ∀ mblk, fn.c.mf.block? mb = some mblk →
        ms = [] ∨ ((∀ s ∈ ms, LowStmt hh s) ∧ LowTerm mblk.term) ∨
        ((∃ o l, b.term = .returnCode o l) ∧ ∃ o l, ms = [⟨[], .evm .codeCopy [imm 0, o, l]⟩] ∧
          mblk.term = .evmReturn (imm 0) l) := by
  intro b hb mb ms cs hp mblk hmblk
  obtain ⟨mb₀, mblk₀, tbk, ms₀, cs₀, dss, tblk, -, hpos, htb, -, htblk, hto, -⟩ := U.walkOk hb
  rw [hpos] at hp
  simp only [Option.some.injEq, Prod.mk.injEq] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  subst tbk ms₀ cs₀
  rw [htblk] at hmblk
  obtain rfl := Option.some.inj hmblk
  cases ht : b.term with
  | base t =>
    rw [ht] at hto
    simp only [termOk, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hto
    exact Or.inl hto.1
  | returnCode o l =>
    rw [ht] at hto
    exact Or.inr (Or.inr ⟨⟨o, l, rfl⟩, termOk_returnCode hto⟩)
  | _ =>
    rw [ht] at hto
    exact Or.inr (Or.inl (termOk_low hto (fun _ h => by cases h) fun _ _ h => by cases h))

/-- One statement after the site, pure or a store. -/
theorem FnUnp.sfxStmt {efp : Option Nat} (U : FnUnp src low r fn fr fl e me be rs)
    (hS : SecChecked src low efp r) {cM : Ctx} (hcM : cM.symbol = fun s => src.symbols.lookup s)
    (I : Fe.EVM.Env) {b : HBlock} (hb : b ∈ fn.f.blocks) {i : Nat} {s : HStmt}
    (hs : b.body[i]? = some s) {mb : Nat} {ms : List Stmt} {cs : List Nat}
    (hp : fn.pos b i = some (mb, ms, cs)) {vm' : VM} {mb' : Nat} {ms' : List Stmt} {ds : List Nat}
    (hstm : stmt fn.c true fn.F.vm s mb ms (calleeOf s cs).1 = some (vm', mb', ms', ds))
    {kt base n t : Nat} {bt : HBlock} {it : Nat} (hF : FixSite fn bt it t)
    (hok : fixStmtOk ((secX src r).origAt fn.k) (fixM fn.f t) t s = true)
    {g : Ghost} {hst : H.State} {w : World} {envH : HEnv} {envM : Env}
    (hR : SR (secS src r efp) fn kt base n t b i (fn.live b i) g hst w envH envM) (O : Oracle) :
    ∃ pre, ms = pre ++ ms' ∧ mb' = mb ∧ ∀ res, (runBodyO O cM envM pre).exec I w = some res →
      (∃ o, (∀ rest, ExecBody src I envH (s :: rest) hst (.halt o)) ∧ Excuses o res) ∨
      ∃ envM' w', res = .ok (envM', w') ∧ WriteBuf base n w w' ∧ ∃ envH' hst',
        SR (secS src r efp) fn kt base n t b (i + 1) (fn.live b (i + 1)) g hst' w' envH' envM' ∧
        ∀ rest o, ExecBody src I envH' rest hst' o → ExecBody src I envH (s :: rest) hst o := by
  rcases fixStmtOk_cases hok with hpure | ⟨a, v, hkind, hinM⟩
  · obtain ⟨pre, h1, h2, h3⟩ := U.sfxPureStep hS hcM I hb hs hp hstm hpure hF hR O
    refine ⟨pre, h1, h2, fun res hres => ?_⟩
    rcases h3 res hres with h | ⟨envM', w', h4, hwb, envH', h5, h6⟩
    · exact Or.inl h
    · exact Or.inr ⟨envM', w', h4, hwb, envH', hst, h5, h6⟩
  · exact U.sfxStoreStep hS I hb hs hp hstm hkind hinM hR O

/-- The walk after the site, in the site's block or a block after it: every run `ExecSp` allows of
    the machine statements left and the blocks after them, with the words `inh` protected, ends as
    H's run of the rest of the source block does.  The buffer's bytes miss the reserve and the
    protected words, which lie at or above `0x60`; the function has `evm_return_code` only where
    neither has any. -/
theorem FnUnp.sfxWalkSp {efp : Option Nat} (U : FnUnp src low r fn fr fl e me be rs)
    (hS : SecChecked src low efp r) {E : SpEnv} {Cl : SpCallRel}
    (hcM : E.c.symbol = fun s => src.symbols.lookup s) {inh : List Nat}
    (hrc : ∀ b ∈ fn.f.blocks, ∀ o l, b.term = .returnCode o l →
      inh = [] ∧ E.Res fn.c.mf.name = [] ∧ E.Slots fn.c.mf.name = [])
    (hRs : ResOk (secS src r efp) (E.Res fn.c.mf.name) (E.Slots fn.c.mf.name))
    (hstI : ∀ b ∈ fn.f.blocks, ∀ mb ms cs, fn.pos b b.body.length = some (mb, ms, cs) →
      (∀ s ∈ ms, LowStmt (secS src r efp).hasHeap s) →
      ∀ s ∈ ms, ∀ ds a v, s = ⟨ds, .evm .mstore [imm a, v]⟩ → ∀ x ∈ inh, x + 32 ≤ a ∨ a + 32 ≤ x)
    {bt : HBlock} {it t : Nat} (hF : FixSite fn bt it t) {kt base n N : Nat}
    (hnr : ∀ k, k < n →
      ¬ InRanges (E.Res fn.c.mf.name ++ slotRanges (E.Slots fn.c.mf.name)) (base + k))
    (hni : ∀ k, k < n → ¬ InWords inh (base + k))
    (hG : ∀ m, m < N → ∀ env prev id w r', SzB E Cl fn.c.mf inh env prev id w r' m →
      RBQ src E.I (secS src r efp) fn kt base n t bt env prev id w r')
    {b : HBlock} (hb : b ∈ fn.f.blocks) (hRb : b.id ∈ fixR fn.f bt ∨ b = bt) {j₀ : Nat}
    (hok : ∀ j s, j₀ ≤ j → b.body[j]? = some s →
      fixStmtOk ((secX src r).origAt fn.k) (fixM fn.f t) t s = true)
    (htm : fixTermOk ((secX src r).origAt fn.k) (fixM fn.f t) t b.term = true) :
    ∀ k j, j + k = b.body.length → j₀ ≤ j → ∀ mb ms cs, fn.pos b j = some (mb, ms, cs) →
    ∀ mblk, fn.c.mf.block? mb = some mblk → ∀ g hst w envH envM,
      SR (secS src r efp) fn kt base n t b j (fn.live b j) g hst w envH envM →
      ∀ sl res, BTail E Cl fn.c.mf inh sl mb mblk ms envM w res N →
        STail src E.I fn b (b.body.drop j) envH hst res := by
  intro k
  induction k with
  | zero =>
    intro j hj _ mb ms cs hp mblk hmb g hst w envH envM hR sl res h
    simp only [Nat.add_zero] at hj
    subst hj
    rw [List.drop_length]
    obtain ⟨mb₀, mblk₀, tbk, ms₀, cs₀, dss, tblk, -, hpos, htb, -, htblk, hto, -⟩ := U.walkOk hb
    rw [hpos] at hp
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain rfl : mblk = tblk := Option.some.inj (hmb.symm.trans htblk)
    refine ⟨.cont envH hst, ExecBody.nil, ?_⟩
    -- The stores of a word terminator, and its terminator.
    have hword : (∀ s ∈ ms₀, LowStmt (secS src r efp).hasHeap s) → LowTerm mblk.term →
        (∀ W, SlotHavoc E fn.c.mf.name inh w W → ∀ res',
          (runBodyO Ostuck E.c envM ms₀ >>= fun e => runTerm e mblk.term).exec E.I W =
          some res' → ∃ o', stepTerm E.I envH hst b.term = .halt o' ∧ Excuses o' res') →
        ∃ o, TermRun src E.I fn.f b envH hst (.halt o) ∧ Excuses o res := by
      intro hlow hrev hX
      rcases h with ⟨e', D, -⟩ | ⟨env₂, w₂', w₂, D, hs₂, hsf, hterm⟩
      · exact (ExecSpBody.low_noErr hRs _ ms₀ envM w e' hlow (hstI b hb _ _ _ hpos hlow) D).elim
      obtain rfl := hsf (by simp [Block.slotFree, LowTerm.memFree hrev])
      obtain ⟨W₀, W₂, hv₀, hrun, hvW₂⟩ := ExecSpBody.low_run Ostuck hRs _ ms₀ envM w env₂ w₂ hlow D
      have hle : LowEqT W₂ w₂ := Havoc.lowEqT hRs.lo40 hvW₂
      rcases hterm with ⟨vals, hd', hr⟩ | ⟨e', hd', hr⟩ | ⟨dest, m, hgo, hh, hm⟩
      · obtain ⟨e'', he'⟩ := lowTerm_exec hrev env₂ E.I w₂
        rw [he'] at hd'; cases hd'
      · obtain ⟨e₀, he₀, htr⟩ := lowTerm_excuses hrev hle hd'
        obtain ⟨o', ho, hx⟩ := hX W₀ hv₀ _ (by rw [exec_bind_ok hrun]; exact he₀)
        subst hr
        exact ⟨o', Or.inr (Or.inr ⟨o', ho, rfl⟩), htr hx⟩
      · obtain ⟨e'', he'⟩ := lowTerm_exec hrev env₂ E.I w₂
        rw [he'] at hgo; cases hgo
    cases htb' : b.term with
    | returnCode o l =>
      obtain ⟨rfl, hR0, hS0⟩ := hrc b hb o l htb'
      have hRS0 : E.Res fn.c.mf.name ++ slotRanges (E.Slots fn.c.mf.name) = [] := by
        simp [hR0, hS0, slotRanges]
      obtain ⟨o', l', rfl, hmt⟩ := termOk_returnCode (o := o) (l := l) (by rw [htb'] at hto; exact hto)
      have hT' : BTail E Cl fn.c.mf [] sl tbk mblk ([⟨[], .evm .codeCopy [imm 0, o', l']⟩] ++ [])
          envM w res N := h
      obtain ⟨w₁, hv₁, hcase⟩ := btail_sandwich Ostuck hRs (shape_evm1 (nA := 3) rfl) hT'
      have hR₁ := hR.havoc hv₁ hnr
      rcases hcase with ⟨env₂, w₂, w₃, hrun, hv₃, hT₂⟩ | ⟨e', hrun, rfl⟩ |
        ⟨env₂, w₂, s₂, hrun, hnk, -⟩
      · rcases hT₂ with ⟨e', D, -⟩ | ⟨env₄, w₄', w₄, D, hs₂, -, hterm⟩
        · obtain ⟨_, _, ho⟩ := ExecSpBody.nil_inv D
          cases ho
        obtain ⟨w₅, hv₅, ho⟩ := ExecSpBody.nil_inv D
        simp only [Except.ok.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl⟩ := ho
        have hv := (hv₃.trans hv₅.slot).trans hs₂
        rw [hmt] at hterm
        rcases hterm with ⟨vals, hd', -⟩ | ⟨e', hd', hr⟩ | ⟨dest, m, hgo, -⟩
        · exact absurd hd' evmReturn_not_ok
        · obtain ⟨e₀, he₀, htr⟩ :=
            evmReturn_excuses (Havoc.lowEqT (fun r hr => by rw [hRS0] at hr; cases hr) hv)
              (Havoc.nil_byteAt hRS0 hv) hd'
          have hres : (runBodyO Ostuck E.c envM [⟨[], .evm .codeCopy [imm 0, o', l']⟩] >>= fun e =>
              runTerm e mblk.term).exec E.I w₁ = some (.error e₀) := by
            rw [exec_bind_ok hrun, hmt]; exact he₀
          obtain ⟨o₁, ho₁, hx⟩ := U.sfxTermCode E.I E.c hb htb' hto Ostuck hR₁ hres
          subst hr
          exact ⟨o₁, Or.inr (Or.inr ⟨o₁, ho₁, rfl⟩), htr hx⟩
        · exact absurd hgo evmReturn_not_ok
      · obtain ⟨o₁, ho₁, hx⟩ :=
          U.sfxTermCode E.I E.c hb htb' hto Ostuck hR₁ (exec_bind_error hrun)
        exact ⟨o₁, Or.inr (Or.inr ⟨o₁, ho₁, rfl⟩), Excuses.of_error hx⟩
      · exact absurd (fun x hx => absurd hx (by simp [KeptBy, hR0, hS0, InWords, InRanges])) hnk
    | revertWord s wd =>
      obtain ⟨hlow, hrev⟩ := termOk_low (t := .revertWord s wd) (by rw [htb'] at hto; exact hto)
        (fun _ h => by cases h) fun _ _ h => by cases h
      exact hword hlow hrev fun W hv res' h' =>
        U.sfxTermWord E.I E.c hb htb' (htb' ▸ hto) Ostuck (hR.havoc hv hnr) h'
    | returnWord wd =>
      obtain ⟨hlow, hrev⟩ := termOk_low (t := .returnWord wd) (by rw [htb'] at hto; exact hto)
        (fun _ h => by cases h) fun _ _ h => by cases h
      exact hword hlow hrev fun W hv res' h' =>
        U.sfxTermReturnWord E.I E.c hb htb' (htb' ▸ hto) Ostuck (hR.havoc hv hnr) h'
    | revertBareWord wd =>
      obtain ⟨hlow, hrev⟩ := termOk_low (t := .revertBareWord wd) (by rw [htb'] at hto; exact hto)
        (fun _ h => by cases h) fun _ _ h => by cases h
      exact hword hlow hrev fun W hv res' h' =>
        U.sfxTermRevertBareWord E.I E.c hb htb' (htb' ▸ hto) Ostuck (hR.havoc hv hnr) h'
    | base tm =>
      rw [htb'] at hto
      simp only [termOk, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hto
      obtain ⟨rfl, hmt⟩ := hto
      rcases h with ⟨e', D, -⟩ | ⟨env₂, w₂, w₁, D, hs₂, -, hterm⟩
      · obtain ⟨_, _, ho⟩ := ExecSpBody.nil_inv D
        cases ho
      obtain ⟨w₁', hv₁, ho⟩ := ExecSpBody.nil_inv D
      simp only [Except.ok.injEq, Prod.mk.injEq] at ho
      obtain ⟨henv, hw₂⟩ := ho
      rw [henv] at hterm
      rw [hw₂] at hs₂
      have hR₁ := hR.havoc (hv₁.slot.trans hs₂) hnr
      rcases hterm with ⟨vals, hd', hr⟩ | ⟨e', hd', hr⟩ | ⟨dest, m, hgo, hh, hm⟩
      · rcases U.sfxTermBase E.I hb htb' hmt htm hR₁ hd' with ⟨o', ho, hx⟩ | ⟨_, _, heq, _⟩
        · subst hr
          exact ⟨o', Or.inr (Or.inr ⟨o', ho, rfl⟩), Excuses.of_ok hx _⟩
        · cases heq
      · rcases U.sfxTermBase E.I hb htb' hmt htm hR₁ hd' with ⟨o', ho, hx⟩ | ⟨_, _, heq, _⟩
        · subst hr
          exact ⟨o', Or.inr (Or.inr ⟨o', ho, rfl⟩), Excuses.of_error hx⟩
        · cases heq
      · rcases U.sfxTermBase E.I hb htb' hmt htm hR₁ hgo with ⟨o', ho, hx⟩ |
          ⟨d, d', heq, hgo', hbm, hsucc⟩
        · exact ⟨o', Or.inr (Or.inr ⟨o', ho, rfl⟩), Excuses.of_ok hx _⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq, Next.goto.injEq] at heq
          obtain ⟨⟨-, rfl⟩, -⟩ := heq
          obtain ⟨db, hdb, hid⟩ := U.shape'.2.2.2.2.2.2.2.2.2.2.2 b hb d hsucc
          obtain ⟨mbd, mblkd, _, _, _, _, _, hstd, -⟩ := U.walkOk hdb
          have hstd' := hstd
          simp only [Fn.start, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
            Prod.mk.injEq] at hstd'
          obtain ⟨mb', hmb', mblk', -, rfl, rfl⟩ := hstd'
          rw [hid, hbm] at hmb'
          cases hmb'
          have hdR : db.id ∈ fixR fn.f bt := by
            rw [hid]
            rcases hRb with hR' | rfl
            · obtain ⟨cb, hcb, hsc, -, -⟩ := (U.s6 hF).reach _ hR'
              rw [U.blk hb] at hcb
              cases hcb
              exact hsc d hsucc
            · exact succs_fixR fn.f _ hsucc
          obtain ⟨o', hx, hxo⟩ := hG m hm envM (some tbk) dest w₁ res hh db hdb mblk' hstd hdR b hb
            (fun p hp => ⟨tbk, by cases hp; exact htb, rfl⟩) g hst envH
            (hR₁.mono fun x hx => by rw [U.liveEnd hb, mem_nset]; exact List.mem_append_right _ hx)
            (by rw [hid]; exact hgo')
          exact ⟨o', Or.inl ⟨d, hgo', by rw [← hid]; exact hx⟩, hxo⟩
  | succ k ih =>
    intro j hj hj₀ mb ms cs hp mblk hmb g hst w envH envM hR sl res h
    obtain ⟨s, hs⟩ : ∃ s, b.body[j]? = some s :=
      ⟨b.body[j]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨vm', mb', ms', ds, hstm, hp'⟩ := pos_succ hp hs (U.walks hb)
    have hokj := hok j s hj₀ hs
    obtain ⟨pre, hpre, hmm, hT⟩ := U.sfxStmt hS hcM E.I hb hs hp hstm hF hokj hR Ostuck
    obtain ⟨pre', hpre', hsh⟩ := sfx_shape (cM := E.c) (I := E.I) hokj hstm
    obtain rfl : pre = pre' := List.append_cancel_right (hpre.symm.trans hpre')
    rw [hmm] at hp'
    rw [drop_cons hs]
    rw [hpre] at h
    obtain ⟨w₁, hv₁, hcase⟩ := btail_sandwich Ostuck hRs hsh h
    obtain ⟨pre'', hpre'', -, hT₁⟩ := U.sfxStmt hS hcM E.I hb hs hp hstm hF hokj (hR.havoc hv₁ hnr)
      Ostuck
    obtain rfl : pre = pre'' := List.append_cancel_right (hpre.symm.trans hpre'')
    rcases hcase with ⟨env₂, w₂, w₃, hrun, hv₃, hT₂⟩ | ⟨e', hrun, rfl⟩ |
      ⟨env₂, w₂, s₂, hrun, hnk, -⟩
    · rcases hT₁ _ hrun with ⟨o, hall, hx⟩ | ⟨envM', w', heq, -, envH', hst', hR', hc⟩
      · exact ⟨.halt o, hall _, Excuses.of_ok hx res⟩
      · simp only [Except.ok.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨ob, hbody, hk⟩ := ih (j + 1) (by omega) (by omega) mb ms' _ hp' mblk hmb g hst' w₃
          envH' env₂ (hR'.havoc hv₃ hnr) _ res hT₂
        exact ⟨ob, hc _ _ hbody, hk⟩
    · rcases hT₁ _ hrun with ⟨o, hall, hx⟩ | ⟨_, _, heq, _⟩
      · exact ⟨.halt o, hall _, Excuses.of_error hx⟩
      · cases heq
    · -- The statement writes the buffer and below `0x60` only: it changes no protected byte.
      rcases hT₁ _ hrun with ⟨o, hall, hx⟩ | ⟨envM', w', heq, hwb, -⟩
      · exact ⟨.halt o, hall _, Excuses.of_ok hx res⟩
      · simp only [Except.ok.injEq, Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact absurd (WriteBuf.kept (s := s₂) hnr hni hwb) hnk

/-- The blocks after the site, by induction on the number of blocks a run goes through. -/
theorem FnUnp.sfxBlocksSp {efp : Option Nat} (U : FnUnp src low r fn fr fl e me be rs)
    (hS : SecChecked src low efp r) {E : SpEnv} {Cl : SpCallRel}
    (hcM : E.c.symbol = fun s => src.symbols.lookup s) {inh : List Nat}
    (hrc : ∀ b ∈ fn.f.blocks, ∀ o l, b.term = .returnCode o l →
      inh = [] ∧ E.Res fn.c.mf.name = [] ∧ E.Slots fn.c.mf.name = [])
    (hRs : ResOk (secS src r efp) (E.Res fn.c.mf.name) (E.Slots fn.c.mf.name))
    (hstI : ∀ b ∈ fn.f.blocks, ∀ mb ms cs, fn.pos b b.body.length = some (mb, ms, cs) →
      (∀ s ∈ ms, LowStmt (secS src r efp).hasHeap s) →
      ∀ s ∈ ms, ∀ ds a v, s = ⟨ds, .evm .mstore [imm a, v]⟩ → ∀ x ∈ inh, x + 32 ≤ a ∨ a + 32 ≤ x)
    {bt : HBlock} {it t : Nat} (hF : FixSite fn bt it t) {kt base n : Nat}
    (hnr : ∀ k, k < n →
      ¬ InRanges (E.Res fn.c.mf.name ++ slotRanges (E.Slots fn.c.mf.name)) (base + k))
    (hni : ∀ k, k < n → ¬ InWords inh (base + k)) :
    ∀ N env prev id w res, SzB E Cl fn.c.mf inh env prev id w res N →
      RBQ src E.I (secS src r efp) fn kt base n t bt env prev id w res := by
  have hnd := U.defsNodup
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro env prev id w res hD db hdb dblk hstart hdR pb hpb hprev g hst envH hR hgo
    have hblk := start_block hstart
    obtain ⟨b', env₁, w₀, hb', h1, hs₀, hbt⟩ := hD.btail
    obtain rfl : b' = dblk := Option.some.inj (hb'.symm.trans hblk)
    set gE : Ghost := ⟨g.j, fun bb => bb < hst.blocks.size ∧ g.j bb < W,
      fun bb => bb < hst.blocks.size ∧ g.j bb < W⟩ with hgE
    have hedge : EdgeRel (secS src r efp) fn gE hst (some pb.id) db envH env := by
      refine ⟨pb, hpb, rfl, stepTerm_succ hgo, fun x hx => ?_⟩
      obtain ⟨v, m, e1, e2, e3, e4, e5, e6⟩ := hR.vals x hx
      refine ⟨v, m, e1, e2, e3, e4, e5, ?_⟩
      cases v with
      | agg _ => agg_absurd
      | cref _ _ _ => agg_absurd
      | int => trivial
      | ptr bb o => exact Or.inl ⟨e5.1, e6 bb o rfl⟩
    obtain ⟨envH₁, he, hE₁⟩ := U.phiObl hS E.I db hdb id b' hstart (some pb.id) prev gE hst envH
      env w env₁ hedge hprev h1
    have hR₁ : SR (secS src r efp) fn kt base n t db 0 (fn.live db 0) g hst w envH₁ env₁ := by
      refine ⟨hR.world, hR.bsz, hR.exact, hR.zero, fun x hx => ?_, hR.hkt, hR.ksz, hR.jt, hR.bn,
        hR.buf, U.fixEdge E.I pb hpb envH hst db.id hR.q hgo db hdb rfl envH₁ he,
        fun y hy v hv => ?_⟩
      · obtain ⟨v, m, e1, e2, e3, e4, e5, e6⟩ := hE₁ x hx
        refine ⟨v, m, e1, e2, e3, e4, e5, fun bb o hvo => ?_⟩
        subst hvo
        rcases e6 with hh | ⟨hl, -⟩
        · exact hh.2
        · exact hl.2
      · have hyn : y ∉ db.phis.map (·.dst) := by
          intro hm
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
          rcases (U.s6 hF).just _ hy with ht | ⟨b', hb', s', hs', hy', -⟩
          · obtain ⟨st, hst0, htd⟩ := U.siteDef hF
            exact phi_stmt hnd hdb hF.1 hp (List.mem_of_getElem? hst0) (ht ▸ htd)
          · exact phi_stmt hnd hdb hb' hp hs' hy'
        rw [enter_other he hyn] at hv
        exact hR.must y hy v hv
    obtain ⟨cb, hcb, -, hcok, hctm⟩ := (U.s6 hF).reach _ hdR
    rw [U.blk hdb] at hcb
    cases hcb
    obtain ⟨ob, hbody, hk⟩ := U.sfxWalkSp hS hcM hrc hRs hstI hF hnr hni (N := N)
      (fun m hm env prev id w r' hD' => ih m hm env prev id w r' hD') hdb (Or.inl hdR) (j₀ := 0)
      (fun j s _ hs => hcok s (List.mem_of_getElem? hs)) hctm db.body.length 0 (by omega) le_rfl
      id b'.body (fn.cs db.id) (pos_zero hstart) b' hblk g hst w₀ envH₁ env₁
      (hR₁.havoc hs₀ hnr) true res hbt
    rw [List.drop_zero] at hbody
    cases ob with
    | halt o => exact ⟨o, .bodyHalt (U.blk hdb) he hbody, hk⟩
    | cont env₂ st₂ =>
      obtain ⟨o, hrun, hx⟩ := hk
      rcases hrun with ⟨d, hd, hr⟩ | ⟨vals, _, hfo⟩ | ⟨o', ho, hfo⟩
      · exact ⟨o, .goto (U.blk hdb) he hbody hd hr, hx⟩
      · cases hfo
      · injection hfo with hoo
        subst hoo
        exact ⟨_, .halt (U.blk hdb) he hbody ho, hx⟩

/-- The terminal fixed buffer obligation.  The buffer's static range misses the function's reserve
    (rule S9) and is in its footprint, which the words its callers protect miss; a function with
    `evm_return_code` is in a section with no reserve (rule S9). -/
theorem FnUnp.fixOblSp {efp : Option Nat} (U : FnUnp src low r fn fr fl e me be rs)
    (hS : SecChecked src low efp r) {E : SpEnv} (hcM : E.c.symbol = fun s => src.symbols.lookup s)
    (hRs : ResOk (secS src r efp) (E.Res fn.c.mf.name) (E.Slots fn.c.mf.name))
    (hrc : ∀ b ∈ fn.f.blocks, ∀ o l, b.term = .returnCode o l →
      ∀ n, E.Res n = [] ∧ E.Slots n = [])
    (hstores : StoresOk E fn)
    {fns : Nat → Option Fn} {b : HBlock} (hb : b ∈ fn.f.blocks) {i : Nat} {s : HStmt}
    (hs : b.body[i]? = some s) {mb : Nat} {ms : List Stmt} {cs : List Nat}
    (hp : fn.pos b i = some (mb, ms, cs)) {a : Operand} {x : Nat} {tx : Ty}
    (hi : s.inst = .base (.malloc a)) (hd : s.dsts = [(x, tx)]) {base : Nat}
    (hl : fr.mallocs.lookup x = some (.fixed base .terminal))
    (hRt : ∀ rg ∈ E.Res fn.c.mf.name, Disj rg (base, fixedEnd base a))
    (hSt : ∀ x ∈ E.Slots fn.c.mf.name, Disj (x, x + 32) (base, fixedEnd base a))
    (hfp : (base, fixedEnd base a) ∈ fn.F.fpf) {vm' : VM} {mb' : Nat} {ms' : List Stmt}
    {ds : List Nat} (hstm : stmt fn.c true fn.F.vm s mb ms (calleeOf s cs).1 = some (vm', mb', ms', ds)) :
    FixKSp src (secS src r efp) (secX src r).derived FixInv E fns fn b i mb ms := by
  intro inh g₀ hst₀ fe g hst w envH envM N hI hP hE hQ mblk hmblk sl res hres
  have hrc' : ∀ b ∈ fn.f.blocks, ∀ o l, b.term = .returnCode o l →
      inh = [] ∧ E.Res fn.c.mf.name = [] ∧ E.Slots fn.c.mf.name = [] := fun b hb o l ht =>
    ⟨hP.nil_of (hrc b hb o l ht), (hrc b hb o l ht _).1, (hrc b hb o l ht _).2⟩
  have hstI : ∀ b ∈ fn.f.blocks, ∀ mb ms cs, fn.pos b b.body.length = some (mb, ms, cs) →
      (∀ s ∈ ms, LowStmt (secS src r efp).hasHeap s) → ∀ s ∈ ms, ∀ ds a v,
        s = ⟨ds, .evm .mstore [imm a, v]⟩ → ∀ x ∈ inh, x + 32 ≤ a ∨ a + 32 ≤ x :=
    fun b hb mb ms cs hp hlow => hstores.inh hP.toInhOk hb hp hlow
  obtain ⟨hF, hmb, hms, hsite⟩ := U.fixSiteStep hS E.I hb hs hp hi hd hl hstm hI hE hQ
  rw [hmb, hms] at hstm
  rw [drop_cons hs]
  rcases hsite with hex | ⟨n, g', hst', envH', hR, hend, hexec⟩
  · exact ⟨.halt .exhausted, hex _, Or.inr (Or.inl rfl)⟩
  · -- H's buffer lies in the static range: its bytes miss the reserve and the protected words.
    have hnr : ∀ k, k < n →
        ¬ InRanges (E.Res fn.c.mf.name ++ slotRanges (E.Slots fn.c.mf.name)) (base + k) := by
      rintro k hk ⟨rg, hrg, h1, h2⟩
      rcases List.mem_append.mp hrg with hrg | hrg
      · have := hRt rg hrg
        unfold Disj at this; simp only at this; omega
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hrg
        have := hSt x hx
        unfold Disj at this; simp only at this; omega
    have hni : ∀ k, k < n → ¬ InWords inh (base + k) := by
      rintro k hk ⟨y, hy, h1, h2⟩
      have := hP.inh_fp y hy _ hfp
      simp only at this; omega
    obtain ⟨vm'', mb'', ms'', ds'', hstm', hp'⟩ := pos_succ hp hs (U.walks hb)
    rw [hstm] at hstm'
    simp only [Option.some.injEq, Prod.mk.injEq] at hstm'
    obtain ⟨-, rfl, rfl, -⟩ := hstm'
    have h6 := U.s6 hF
    obtain ⟨ob, hbody, hk⟩ := U.sfxWalkSp hS hcM hrc' hRs hstI hF hnr hni (N := N)
      (fun m _ env prev id w r' hD => U.sfxBlocksSp hS hcM hrc' hRs hstI hF hnr hni m env prev
        id w r' hD) hb
      (Or.inr rfl) (j₀ := i + 1)
      (fun j s' hj hs' => h6.rest s' (by
        rw [List.mem_iff_getElem?]
        exact ⟨j - (i + 1), by
          rw [List.getElem?_drop, show i + 1 + (j - (i + 1)) = j by omega]; exact hs'⟩))
      h6.term (b.body.length - (i + 1)) (i + 1)
      (by have := (List.getElem?_eq_some_iff.mp hs).1; omega) le_rfl mb ms _ hp' mblk hmblk g' hst'
      w envH' envM hR sl res hres
    refine ⟨ob, hexec _ _ hbody, ?_⟩
    cases ob with
    | halt o => exact hk
    | cont env₂ st₂ =>
      obtain ⟨o, hrun, hx⟩ := hk
      exact ⟨.halt o, hrun, Or.inl ⟨o, rfl, hx⟩⟩

end unp

end Fe.Sonatina.Stage3.Place
