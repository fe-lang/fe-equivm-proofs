import Fe.Sonatina.Stage3.Place.SpillJoin
import Fe.Sonatina.Stage3.Place.FixQ

/-!
# A constructor that returns the runtime bytes followed by its immutables

Fe's constructor of a contract with immutable fields returns the runtime bytes followed by a buffer of `K` bytes, in a
block of this shape at H's handover (`s4/immutables/DESIGN.md` §3.2), at every level of corpus v21:

```
q = evm_malloc n;  p = ptr_to_int q i256;  evm_code_copy p a l;  p' = add p l;  evm_mcopy p' src K;  evm_return p n
```

with `a = sym_addr sym`, `l = sym_size sym`, `n = add l K` defined in another block.  This file proves what such a block
returns, for the deployment check (`Deploy.lean`):

- Variables of known values: `knownOf` gives the value of `sym_addr`, `sym_size` and `add y K` (`y` known, `K` an
  immediate word, no wrap) from the symbol table; `knownOk syms f ks`: each variable of `ks` is no parameter or phi of
  `f`, and every statement of `f` that declares it declares it alone with its value.  `EnvKnown ks env`: the environment
  binds each, if at all, to its value.  A run of `f` keeps it: entry (`EnvKnown.entry`), block entry (`EnvKnown.enter`),
  statements (`EnvKnown.stmt`, `EnvKnown.body`, through `knownOf_step`).
- `HBlock.appends`: the block above, its `a`, `l`, `n` and `K`; `appends_stop`: entered with `a`, `l`, `n` known as the
  symbol's place `off`, size `size` and `size + K`, a run of it that stops returns `I.code.readWithPadding off size`
  followed by `K` bytes: the copy writes the code's bytes to the block's first `size` cells, the `evm_mcopy` writes only
  past them (`cell_write_at`, `cell_write_below`), and the return reads them back (`readBytes_prefix`).
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Ethereum Ethereum.EVM

/-! ## Runs of statements -/

/-- A run of statements that goes on is a run of a prefix and then of the rest. -/
theorem execBody_append {P : HSection} {I : ExecutionEnv} :
    ∀ {xs ys : List HStmt} {env env₂ : HEnv} {st st₂ : H.State},
      ExecBody P I env (xs ++ ys) st (.cont env₂ st₂) →
      ∃ env₁ st₁, ExecBody P I env xs st (.cont env₁ st₁) ∧
        ExecBody P I env₁ ys st₁ (.cont env₂ st₂)
  | [], _, _, _, _, _, h => ⟨_, _, .nil, h⟩
  | _ :: _, _, _, _, _, _, h => by
    cases h with
    | step hi hb hr =>
      obtain ⟨_, _, h1, h2⟩ := execBody_append hr; exact ⟨_, _, .step hi hb h1, h2⟩
    | alloca hs hn ha hf hb hr =>
      obtain ⟨_, _, h1, h2⟩ := execBody_append hr; exact ⟨_, _, .alloca hs hn ha hf hb h1, h2⟩
    | objAlloc hs hn ha hf hb hr =>
      obtain ⟨_, _, h1, h2⟩ := execBody_append hr; exact ⟨_, _, .objAlloc hs hn ha hf hb h1, h2⟩
    | malloc hs hv hsc hbud ha hf hb hr =>
      obtain ⟨_, _, h1, h2⟩ := execBody_append hr
      exact ⟨_, _, .malloc hs hv hsc hbud ha hf hb h1, h2⟩
    | call hs ha hc hb hr =>
      obtain ⟨_, _, h1, h2⟩ := execBody_append hr; exact ⟨_, _, .call hs ha hc hb h1, h2⟩

/-! ## Variables of known values -/

/-- The value an instruction gives from the section's symbol table `syms` and the known values `ks`: `sym_addr s` and
    `sym_size s` the symbol's place and size, `add y K` (`y` known, `K` an immediate word) the sum, when it does not
    wrap; `none` for any other instruction. -/
def knownOf (syms : List (String × Nat × Nat)) (ks : List (Nat × Nat)) : HInst → Option Nat
  | .base (.symAddr s) => (syms.lookup s).map (·.1)
  | .base (.symSize s) => (syms.lookup s).map (·.2)
  | .base (.bin .add (.var y) (.imm 256 k)) =>
    (ks.lookup y).bind fun m => if m + k < 2 ^ 256 then some (m + k) else none
  | _ => none

/-- Each variable `x` of `ks`, of value `v`, is no parameter and no phi of `f`, and every statement of `f` that declares
    `x` declares it alone, by an instruction of value `v` (`knownOf`). -/
def knownOk (syms : List (String × Nat × Nat)) (f : HFunc) (ks : List (Nat × Nat)) : Bool :=
  ks.all fun (x, v) => !(f.params.any (·.1 == x)) && f.blocks.all fun b =>
    !(b.phis.any (·.dst == x)) && b.body.all fun s =>
      !(s.dsts.any (·.1 == x)) || (s.dsts.length == 1 && knownOf syms ks s.inst == some v)

/-- The environment binds each variable of `ks`, if at all, to its value. -/
def EnvKnown (ks : List (Nat × Nat)) (env : HEnv) : Prop :=
  ∀ x v, (x, v) ∈ ks → ∀ u, env[x]? = some u → u = .int 256 v

theorem knownOk_spec {syms : List (String × Nat × Nat)} {f : HFunc} {ks : List (Nat × Nat)}
    (h : knownOk syms f ks = true) {x v : Nat} (hx : (x, v) ∈ ks) :
    x ∉ f.params.map (·.1) ∧ ∀ b ∈ f.blocks, x ∉ b.phis.map (·.dst) ∧ ∀ s ∈ b.body,
      x ∉ s.dsts.map (·.1) ∨ (s.dsts.length = 1 ∧ knownOf syms ks s.inst = some v) := by
  unfold knownOk at h
  simp only [List.all_eq_true] at h
  have h1 := h (x, v) hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at h1
  refine ⟨fun hm => ?_, fun b hb => ⟨fun hm => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    exact h1.1 p hp rfl
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hm
    exact (h1.2 b hb).1 φ hφ rfl
  · rcases (h1.2 b hb).2 s hs with h2 | h2
    · left
      intro hm
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      exact h2 p hp rfl
    · exact .inr h2

/-- An instruction `knownOf` gives a value of, run in an environment of known values, gives that value. -/
theorem knownOf_step {P : HSection} {I : ExecutionEnv} {env : HEnv} {st st' : H.State} {ks : List (Nat × Nat)}
    {i : HInst} {v : Nat} {vals : List H.Val} (hk : EnvKnown ks env) (hi : knownOf P.symbols ks i = some v)
    (hs : stepInst P.ctx I env st i = .ok vals st') : vals = [.int 256 v] := by
  unfold knownOf at hi
  split at hi
  · next s =>
    simp only [stepInst, HSection.ctx] at hs
    cases hl : P.symbols.lookup s with
    | none => rw [hl] at hi; cases hi
    | some p =>
      rw [hl] at hi hs
      simp only [Option.map_some, Option.some.injEq] at hi
      simp only [IRes.ok.injEq] at hs
      rw [← hs.1, ← hi]
  · next s =>
    simp only [stepInst, HSection.ctx] at hs
    cases hl : P.symbols.lookup s with
    | none => rw [hl] at hi; cases hi
    | some p =>
      rw [hl] at hi hs
      simp only [Option.map_some, Option.some.injEq] at hi
      simp only [IRes.ok.injEq] at hs
      rw [← hs.1, ← hi]
  · next y k =>
    cases hl : ks.lookup y with
    | none => rw [hl] at hi; cases hi
    | some m =>
      rw [hl] at hi
      simp only [Option.bind_some] at hi
      split at hi
      · next hlt =>
        cases hi
        simp only [stepInst, evalOp] at hs
        cases hy : env[y]? with
        | none => rw [hy] at hs; simp at hs
        | some u =>
          rw [hy] at hs
          have hu := hk y m (Fe.Sonatina.mem_of_lookup hl) u hy
          subst hu
          simp [H.Val.isScalar, binVal, BinOp.generic, H.Val.bits, BinOp.eval, wrap] at hs
          rw [← hs.1]
          congr
          omega
      · cases hi
  · cases hi

/-- A statement of a block of `f` keeps the known values. -/
theorem EnvKnown.stmt {P : HSection} {I : ExecutionEnv} {f : HFunc} {ks : List (Nat × Nat)}
    (hok : knownOk P.symbols f ks = true) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body)
    {env env' : HEnv} {st st' : H.State} (h : ExecBody P I env [s] st (.cont env' st')) (hk : EnvKnown ks env) :
    EnvKnown ks env' := by
  obtain ⟨vals, hbind, hrun⟩ := execBody_one h
  intro x v hx u hu
  rcases ((knownOk_spec hok hx).2 b hb).2 s hs with hn | ⟨hlen, hkv⟩
  · rw [bindVals_other hbind hn] at hu
    exact hk x v hx u hu
  · by_cases hm : x ∈ s.dsts.map (·.1)
    · obtain ⟨⟨y, ty⟩, hd, hy⟩ := List.mem_map.mp hm
      simp only at hy
      rw [hy] at hd
      have hds : s.dsts = [(x, ty)] := by
        match hsd : s.dsts, hlen with
        | [d'], _ => rw [hsd] at hd; simp at hd; rw [hd]
      rcases hrun with hst | ⟨_, hi⟩ | ⟨_, hi⟩ | ⟨_, _, hi⟩ | ⟨_, hi⟩
      · have hv := knownOf_step hk hkv hst
        subst hv
        rw [hds] at hbind
        obtain ⟨-, rfl⟩ := bindVals_one hbind
        simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hu
        exact hu.symm
      all_goals rw [hi] at hkv; simp [knownOf] at hkv
    · rw [bindVals_other hbind hm] at hu
      exact hk x v hx u hu

/-- A run of statements of a block of `f` that goes on keeps the known values. -/
theorem EnvKnown.body {P : HSection} {I : ExecutionEnv} {f : HFunc} {ks : List (Nat × Nat)}
    (hok : knownOk P.symbols f ks = true) {b : HBlock} (hb : b ∈ f.blocks) :
    ∀ {ss : List HStmt} {env env' : HEnv} {st st' : H.State}, (∀ s ∈ ss, s ∈ b.body) →
      ExecBody P I env ss st (.cont env' st') → EnvKnown ks env → EnvKnown ks env'
  | [], _, _, _, _, _, h, hk => by cases h; exact hk
  | s :: rest, _, _, _, _, hss, h, hk => by
    obtain ⟨_, _, h1, h2⟩ := execBody_append (xs := [s]) (ys := rest) h
    exact EnvKnown.body hok hb (fun s' hs' => hss s' (List.mem_cons_of_mem _ hs')) h2
      (EnvKnown.stmt hok hb (hss s List.mem_cons_self) h1 hk)

/-- Entering a block of `f` keeps the known values: no phi is one of them. -/
theorem EnvKnown.enter {structs : List (String × List Ty)} {syms : List (String × Nat × Nat)} {f : HFunc}
    {ks : List (Nat × Nat)} (hok : knownOk syms f ks = true) {b : HBlock} (hb : b ∈ f.blocks) {env env₁ : HEnv}
    {prev : Option Nat} (he : H.enter structs env prev b = some env₁) (hk : EnvKnown ks env) : EnvKnown ks env₁ := by
  unfold H.enter at he
  obtain ⟨vals, -, hbv⟩ := Option.bind_eq_some_iff.mp he
  intro x v hx u hu
  have hn : x ∉ (b.phis.map fun φ => (φ.dst, φ.ty)).map (·.1) := by
    rw [List.map_map]
    exact ((knownOk_spec hok hx).2 b hb).1
  rw [bindVals_other hbv hn] at hu
  exact hk x v hx u hu

/-- The parameters of `f` bound at a call are no known values. -/
theorem EnvKnown.entry {structs : List (String × List Ty)} {syms : List (String × Nat × Nat)} {f : HFunc}
    {ks : List (Nat × Nat)} (hok : knownOk syms f ks = true) {args : List H.Val} {env : HEnv}
    (hp : bindVals structs {} f.params args = some env) : EnvKnown ks env := by
  intro x v hx u hu
  rw [bindVals_other hp (knownOk_spec hok hx).1] at hu
  simp at hu

/-- A variable a statement of a block of `f` declares by an instruction of no known value is none of `ks`. -/
theorem knownOk_dst {syms : List (String × Nat × Nat)} {f : HFunc} {ks : List (Nat × Nat)}
    (hok : knownOk syms f ks = true) {b : HBlock} (hb : b ∈ f.blocks) {s : HStmt} (hs : s ∈ b.body)
    (hi : knownOf syms ks s.inst = none) {x : Nat} (hx : x ∈ s.dsts.map (·.1)) (v : Nat) : (x, v) ∉ ks := by
  intro hv
  rcases ((knownOk_spec hok hv).2 b hb).2 s hs with h | ⟨-, h⟩
  · exact h hx
  · rw [hi] at h; cases h

/-! ## The block that returns the runtime bytes followed by `K` bytes -/

/-- The block ends `q = evm_malloc n; p = ptr_to_int q i256; evm_code_copy p a l; p' = add p l;
    evm_mcopy p' src K; evm_return p n` with `p' ≠ p` (`K` an immediate word): its variables `a`, `l`, `n` and `K`. -/
def _root_.Fe.Sonatina.H.HBlock.appends (b : HBlock) : Option (Nat × Nat × Nat × Nat) :=
  match b.term, b.body.reverse with
  | .base (.evmReturn (.var p) (.var n)),
      ⟨[], .base (.evm .mcopy [.var p₂, _, .imm 256 k])⟩ ::
      ⟨[(p₂', _)], .base (.bin .add (.var p₁) (.var l))⟩ ::
      ⟨[], .base (.evm .codeCopy [.var p₀, .var a, .var l'])⟩ ::
      ⟨[(p', _)], .base (.cast .ptrToInt (.var q) (.int 256))⟩ ::
      ⟨[(q', _)], .base (.malloc (.var n'))⟩ :: _ =>
    if p₂ == p₂' && p₁ == p && p₀ == p && p' == p && q' == q && l' == l && n' == n && p₂ != p then
      some (a, l, n, k)
    else none
  | _, _ => none

/-- A block `appends` accepts. -/
theorem appends_spec {b : HBlock} {a l n k : Nat} (h : b.appends = some (a, l, n, k)) :
    ∃ p q p₂ tq tp t₂ src pre, b.term = .base (.evmReturn (.var p) (.var n)) ∧ p₂ ≠ p ∧
      b.body = pre ++ [⟨[(q, tq)], .base (.malloc (.var n))⟩,
        ⟨[(p, tp)], .base (.cast .ptrToInt (.var q) (.int 256))⟩,
        ⟨[], .base (.evm .codeCopy [.var p, .var a, .var l])⟩,
        ⟨[(p₂, t₂)], .base (.bin .add (.var p) (.var l))⟩,
        ⟨[], .base (.evm .mcopy [.var p₂, src, .imm 256 k])⟩] := by
  unfold HBlock.appends at h
  split at h
  · rename_i p n p₂ src k p₂' t₂ p₁ l p₀ a l' p' tp q q' tq n' rest ht hb
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hne⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p', q', p₂, tq, tp, t₂, src, rest.reverse, ht, hne, by rw [← List.reverse_reverse b.body, hb]; simp⟩
    · cases h
  · cases h

theorem range_ptr_or {st : H.State} {b o len : Nat} {r : H.Range} (h : st.range (.ptr b o) len = some r) :
    (len = 0 ∧ r = .empty) ∨ (len ≠ 0 ∧ r = .at b o) := by
  unfold State.range at h
  split at h
  · next hl => cases h; exact .inl ⟨hl, rfl⟩
  · next hl =>
    dsimp only at h
    split at h
    · split at h
      · cases h; exact .inr ⟨hl, rfl⟩
      · cases h
    · cases h

/-- A write at offset `o` of a block leaves every cell below `o`. -/
theorem cell_write_below (st : H.State) (b o : Nat) (cs : List MByte) (b' i : Nat) (hi : i < o) :
    (st.write (.at b o) cs).cell b' i = st.cell b' i := by
  simp only [State.cell, write_blocks_get?, Option.map_map]
  cases st.blocks[b']? with
  | none => rfl
  | some blk =>
    simp only [Option.map_some, Function.comp_apply, Option.getD_some]
    split
    · rw [foldl_set_getD o (.byte 0) cs 0 blk.bytes i]
      split
      · next h => exact absurd h.1 (by omega)
      · rfl
    · rfl

/-- A write of `cs` at offset 0 of a block whose bytes hold them sets its first cells to `cs`. -/
theorem cell_write_at (st : H.State) (b : Nat) (cs : List MByte) (blk : MemBlock) (hb : st.blocks[b]? = some blk)
    (hsz : cs.length ≤ blk.bytes.size) {i : Nat} (hi : i < cs.length) :
    (st.write (.at b 0) cs).cell b i = cs[i] := by
  simp only [State.cell, write_blocks_get?, hb, Option.map_some, ite_true, Option.getD_some]
  rw [foldl_set_getD 0 (.byte 0) cs 0 blk.bytes i]
  split
  · simp [List.getElem?_eq_getElem hi]
  · next h => exact absurd ⟨by omega, by omega⟩ h

/-- Bytes read from the cells of a block whose first `c.size` hold the bytes of `c` start with `c`. -/
theorem readBytes_prefix {st : H.State} {b N : Nat} {c d : ByteArray} (hb : b < st.blocks.size) (hc : c.size ≤ N)
    (hcell : ∀ i (h : i < c.size), st.cell b i = .byte c[i]) (hd : st.readBytes (.at b 0) N = some d) :
    ∃ X, d = c ++ X ∧ X.size = N - c.size := by
  unfold State.readBytes State.cells at hd
  dsimp only at hd
  rw [cellsAt_eq hb] at hd
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨hlen, hget⟩ := mapM_val?_getElem hl
  simp only [List.length_map, List.length_range] at hlen
  refine ⟨⟨(l.drop c.size).toArray⟩, ?_, by show (l.drop c.size).toArray.size = N - c.size; simp [hlen]⟩
  have htake : c.data.toList = l.take c.size := by
    apply List.ext_getElem
    · simp only [Array.length_toList, List.length_take, hlen]
      exact (Nat.min_eq_left hc).symm
    · intro i h1 h2
      have hi : i < c.size := by simpa using h1
      have := hget i (by simp; omega)
      simp only [List.getElem_map, List.getElem_range, Nat.zero_add, hcell i hi, MByte.val?,
        Option.some.injEq] at this
      simp only [Array.getElem_toList, List.getElem_take]
      rw [← this]
      rfl
  apply ByteArray.ext
  simp only [ByteArray.data_append]
  apply Array.toList_inj.mp
  simp only [Array.toList_append, htake, List.take_append_drop]

/-- Where the block that `appends` accepts stops, it returns the code's `size` bytes at `off` followed by `K` bytes, when
    its variables `a`, `l`, `n` are known as `off`, `size` and `size + K`. -/
theorem appends_stop {P : HSection} {I : ExecutionEnv} {f : HFunc} {ks : List (Nat × Nat)}
    (hok : knownOk P.symbols f ks = true) {b : HBlock} (hb : b ∈ f.blocks) {a l n K off size : Nat}
    (hap : b.appends = some (a, l, n, K)) (ha : (a, off) ∈ ks) (hl : (l, size) ∈ ks) (hn : (n, size + K) ∈ ks)
    (hsz : size + K < 2 ^ 256) {env env₂ : HEnv} {st st₂ : H.State} (hk : EnvKnown ks env)
    (hbody : ExecBody P I env b.body st (.cont env₂ st₂)) {d : ByteArray} {w : World}
    (ht : stepTerm I env₂ st₂ b.term = .halt (.ends (.error (.stop d w)))) :
    ∃ X, d = I.code.readWithPadding off size ++ X ∧ X.size = K := by
  obtain ⟨p, q, p₂, tq, tp, t₂, src, pre, hterm, hne, hbd⟩ := appends_spec hap
  have hin : ∀ s, s ∈ pre ∨ s ∈ [(⟨[(q, tq)], .base (.malloc (.var n))⟩ : HStmt),
      ⟨[(p, tp)], .base (.cast .ptrToInt (.var q) (.int 256))⟩,
      ⟨[], .base (.evm .codeCopy [.var p, .var a, .var l])⟩,
      ⟨[(p₂, t₂)], .base (.bin .add (.var p) (.var l))⟩,
      ⟨[], .base (.evm .mcopy [.var p₂, src, .imm 256 K])⟩] → s ∈ b.body := by
    intro s hs
    rw [hbd]
    exact List.mem_append.mpr hs
  have hq : ∀ v, (q, v) ∉ ks :=
    knownOk_dst hok hb (hin ⟨[(q, tq)], .base (.malloc (.var n))⟩ (.inr (by simp))) rfl (by simp)
  have hp : ∀ v, (p, v) ∉ ks :=
    knownOk_dst hok hb (hin ⟨[(p, tp)], .base (.cast .ptrToInt (.var q) (.int 256))⟩ (.inr (by simp))) rfl (by simp)
  have hp₂ : ∀ v, (p₂, v) ∉ ks :=
    knownOk_dst hok hb (hin ⟨[(p₂, t₂)], .base (.bin .add (.var p) (.var l))⟩ (.inr (by simp))) rfl (by simp)
  rw [hbd] at hbody
  obtain ⟨env₁, st₁, hpre, hfive⟩ := execBody_append hbody
  have hk₁ := EnvKnown.body hok hb (fun s hs => hin s (.inl hs)) hpre hk
  have hqa : q ≠ a := fun h => hq off (h ▸ ha)
  have hql : q ≠ l := fun h => hq size (h ▸ hl)
  have hqn : q ≠ n := fun h => hq (size + K) (h ▸ hn)
  have hpa : p ≠ a := fun h => hp off (h ▸ ha)
  have hpl : p ≠ l := fun h => hp size (h ▸ hl)
  have hpn : p ≠ n := fun h => hp (size + K) (h ▸ hn)
  have hp₂n : p₂ ≠ n := fun h => hp₂ (size + K) (h ▸ hn)
  -- `q = evm_malloc n`
  cases hfive with
  | step hi => simp [stepInst] at hi
  | alloca hs => simp at hs
  | objAlloc hs => simp at hs
  | call hs => simp at hs
  | malloc hs hv hsc hbud haddr hfr hb1 hr =>
    simp only [HInst.base.injEq, Inst.malloc.injEq] at hs
    subst hs
    have hv' := hk₁ n (size + K) hn _ hv
    subst hv'
    obtain ⟨-, rfl⟩ := bindVals_one hb1
    rename_i addr fresh
    simp only [H.State.word, H.Val.word] at hr hfr
    have hblk : ({ st₁.alloc .malloc (size + K) addr fresh with heapReq := st₁.heapReq + align32 (size + K) } :
        H.State).blocks[st₁.blocks.size]? = some ⟨size + K, (fresh.map .byte).toArray, addr, .malloc⟩ := by
      simp [State.alloc]
    have hsize : ({ st₁.alloc .malloc (size + K) addr fresh with heapReq := st₁.heapReq + align32 (size + K) } :
        H.State).blocks.size = st₁.blocks.size + 1 := by
      simp [State.alloc]
    generalize ({ st₁.alloc .malloc (size + K) addr fresh with heapReq := st₁.heapReq + align32 (size + K) } :
        H.State) = S1 at hr hblk hsize
    -- `p = ptr_to_int q i256`
    cases hr with
    | alloca hs => simp at hs
    | objAlloc hs => simp at hs
    | malloc hs => simp at hs
    | call hs => simp at hs
    | step hi hb2 hr =>
      simp [stepInst, evalOp, castVal, H.Val.isScalar, Ty.value, widths] at hi
      obtain ⟨rfl, rfl⟩ := hi
      obtain ⟨-, rfl⟩ := bindVals_one hb2
      -- `evm_code_copy p a l`
      cases hr with
      | alloca hs => simp at hs
      | objAlloc hs => simp at hs
      | malloc hs => simp at hs
      | call hs => simp at hs
      | step hi hb3 hr =>
        cases hA : env₁[a]? with
        | none => simp [stepInst, evalOp, Std.TreeMap.getElem?_insert, hpa, hqa, hA] at hi
        | some ua =>
          have := hk₁ a off ha ua hA
          subst this
          cases hL : env₁[l]? with
          | none => simp [stepInst, evalOp, Std.TreeMap.getElem?_insert, hpl, hql, hA, hL] at hi
          | some ul =>
            have := hk₁ l size hl ul hL
            subst this
            simp [stepInst, evalOp, Std.TreeMap.getElem?_insert, hpa, hqa, hpl, hql, hA, hL,
              H.Val.isScalar, evmH, EvmOp.arity, EvmOp.memFree, H.State.word, H.Val.word] at hi
            split at hi
            · next r3 hr3 =>
              cases hi
              simp [bindVals] at hb3
              subst hb3
              -- `p₂ = add p l`
              cases hr with
              | alloca hs => simp at hs
              | objAlloc hs => simp at hs
              | malloc hs => simp at hs
              | call hs => simp at hs
              | step hi hb4 hr =>
                have hmod : size % 115792089237316195423570985008687907853269984665640564039457584007913129639936 = size :=
                  Nat.mod_eq_of_lt (by omega)
                simp [stepInst, evalOp, Std.TreeMap.getElem?_insert, hpl, hql, hL, binVal, BinOp.generic,
                  H.Val.bits, ptrBin, H.Val.isScalar, hmod] at hi
                obtain ⟨rfl, rfl⟩ := hi
                obtain ⟨-, rfl⟩ := bindVals_one hb4
                -- `evm_mcopy p₂ src K`
                cases hr with
                | alloca hs => simp at hs
                | objAlloc hs => simp at hs
                | malloc hs => simp at hs
                | call hs => simp at hs
                | step hi hb5 hr =>
                  simp [stepInst, evalOp, Std.TreeMap.getElem?_insert] at hi
                  split at hi
                  · next vs hvs =>
                    simp only [Option.bind_eq_some_iff, Option.some.injEq] at hvs
                    obtain ⟨_, ⟨sv, -, rfl⟩, rfl⟩ := hvs
                    split at hi
                    · next hsc =>
                      simp [evmH, EvmOp.arity, EvmOp.memFree, H.State.word, H.Val.word] at hi
                      split at hi
                      · next rd hrd =>
                        split at hi
                        · next rs hrs =>
                          cases hi
                          simp [bindVals] at hb5
                          subst hb5
                          cases hr
                          rw [hterm] at ht
                          have hN : env₁[n]? = some (.int 256 (size + K)) := hv
                          have hP : (((env₁.insert q (.ptr st₁.blocks.size 0)).insert p (.ptr st₁.blocks.size 0)).insert
                              p₂ (.ptr st₁.blocks.size size))[p]? = some (.ptr st₁.blocks.size 0) := by
                            simp only [Std.TreeMap.getElem?_insert, compare_eq_iff_eq, hne, ite_true, ite_false]
                          have hNN : (((env₁.insert q (.ptr st₁.blocks.size 0)).insert p (.ptr st₁.blocks.size 0)).insert
                              p₂ (.ptr st₁.blocks.size size))[n]? = some (.int 256 (size + K)) := by
                            simp only [Std.TreeMap.getElem?_insert, compare_eq_iff_eq, hp₂n, hpn, hqn, hN, ite_false]
                          simp only [stepTerm, evalOp, hP, hNN, H.Val.isScalar, Bool.and_self, ite_true,
                            H.State.word, H.Val.word] at ht
                          split at ht
                          · next r hrr =>
                            split at ht
                            · next bs hbs =>
                              cases ht
                              have hcs : (I.code.readWithPadding off size).size = size := H.readWithPadding_size _ _ _
                              have h3 : ∀ i (h : i < (I.code.readWithPadding off size).size),
                                  (S1.writeBytes r3 (I.code.readWithPadding off size)).cell st₁.blocks.size i =
                                    .byte (I.code.readWithPadding off size)[i] := by
                                intro i hi
                                rcases range_ptr_or hr3 with ⟨h0, -⟩ | ⟨-, rfl⟩
                                · omega
                                · unfold State.writeBytes
                                  have hfr' : fresh.length = size + K := by simpa [H.State.word, H.Val.word] using hfr
                                  rw [cell_write_at S1 _ _ _ hblk (by simp [toList_length, hfr']; omega)
                                    (by simp [toList_length]; omega)]
                                  simp only [List.getElem_map, Reasoning.Theory.byteArray_toList_eq, Array.getElem_toList]
                                  rfl
                              have h5 : ∀ i (h : i < (I.code.readWithPadding off size).size),
                                  ((S1.writeBytes r3 (I.code.readWithPadding off size)).write rd
                                    (List.map MByte.init ((S1.writeBytes r3 (I.code.readWithPadding off size)).cells rs
                                      K))).cell st₁.blocks.size i = .byte (I.code.readWithPadding off size)[i] := by
                                intro i hi
                                rcases range_ptr_or hrd with ⟨-, rfl⟩ | ⟨-, rfl⟩
                                · exact h3 i hi
                                · rw [cell_write_below _ _ _ _ _ _ (by omega)]
                                  exact h3 i hi
                              by_cases hz : size + K = 0
                              · rcases range_ptr_or hrr with ⟨-, rfl⟩ | ⟨h0, -⟩
                                · simp [State.readBytes, State.cells] at hbs
                                  refine ⟨.empty, ?_, by simp; omega⟩
                                  rw [ByteArray.append_empty, ← hbs]
                                  apply ByteArray.ext
                                  exact (Array.eq_empty_of_size_eq_zero (show (I.code.readWithPadding off size).size = 0
                                    by omega)).symm
                                · exact absurd hz h0
                              · rcases range_ptr_or hrr with ⟨h0, -⟩ | ⟨-, rfl⟩
                                · exact absurd h0 hz
                                · have hb5 : st₁.blocks.size < ((S1.writeBytes r3 (I.code.readWithPadding off size)).write rd
                                      (List.map MByte.init ((S1.writeBytes r3 (I.code.readWithPadding off size)).cells rs
                                        K))).blocks.size := by
                                    rw [write_size, State.writeBytes, write_size, hsize]
                                    omega
                                  obtain ⟨X, hX, hXs⟩ := readBytes_prefix hb5 (by omega) h5 hbs
                                  exact ⟨X, hX, by omega⟩
                            · cases ht
                          · cases ht
                        · cases hi
                      · cases hi
                    · cases hi
                  · cases hi
            · cases hi

end Fe.Sonatina.Stage3.Place
