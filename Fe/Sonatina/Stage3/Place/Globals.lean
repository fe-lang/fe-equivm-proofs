import Fe.Sonatina.Stage3.Place.Deploy

/-!
# The code holds each global's initializer

In H, `sym_addr $g` and `sym_size $g` give the offset and size the section's symbol table has for
`$g`, and `evm_code_copy` and `evm_code_load` read the running code, `I.code`: in `RefinesOnH` and
`RefinesDeployH` the code the theorem is about (`s.code "runtime"` and what follows it; `s.code "init" ++ args`).
Nothing in `slice1_sound` ties those bytes to the global's declared initializer (the vault note
"The proof chain does not cover constant global data"): a fault in the data section would pass every
check, because H and the EVM read the same bytes.  This file adds the check and the lemma, without
changing a definition or statement of the chain, but for `placeCheck`, which now includes it (see
`Sidecar.lean`, where the definitions below up to `Sidecar.embedsGlobals` are):

- `HSection.embedsGlobals hs code codeSize` (`Sidecar.lean`): every symbol of the section's table that is a global
  (`$name`) is declared by the section's module, and for each declared global `g` and each entry of
  the table for it (the table is read by its first entry, so every entry is checked), `encodeGlobal`
  of its type and initializer (`Global.lean`, Sonatina's data-section encoder) is some `bs`, the
  symbol's size is `bs.size`, the range `[offset, offset + size)` starts at or after the code size
  and ends inside `code`, and the code's bytes there are `bs`.  Two symbols may share bytes (the
  synthetic `__sonatina_const_words_*` globals are merged); a declared global with no symbol is
  not emitted, and is not checked.
- The code size is the lowering record's number (`Lowering.codeSize`, as the sidecar writes it),
  which `embedsGlobals` takes on trust.  The check against it mirrors Sonatina's own test of the
  record (`crates/codegen/tests/lowering_record.rs`, `check_record`: the data starts at or after
  the code size) and is a sanity check, not a bound the proof uses: nothing in the byte checker
  bounds the function code by it (`Check.check` uses it only as the step fuel of a block's run,
  `2 * low.codeSize + 2`; only the diagnostic `Hints.check`, which is not part of the proved
  checker, scans the first `codeSize` bytes), the data may lie inside the function code or the
  embedded runtime and still be accepted when the bytes there are `bs`, and `GlobalsRead` does
  not depend on it (the code is immutable, and reading it does not care which part a read starts
  in).
- `Sidecar.embedsGlobals s h`: both sections of the handover object `h` against the bytes of the
  sidecar `s` and the code size of its lowering.
- `HSection.GlobalsRead hs code`: the symbol of each global lies inside `code` (`off + size ≤
  code.size`, so that `off + k` of an address inside the global does not wrap) and the code starting
  with `code` reads `bs` there, where `readWithPadding` is what `evm_code_copy`
  (`I.code.readWithPadding o l`) and `evm_code_load` (`Fe.EVM.cload`, 32 bytes) read.
  `embedsGlobals_read`: from `embedsGlobals`.  `globalsRead_window`: the same for a window of the
  global's bytes, which is what a `evm_code_load` of 32 bytes inside a larger global reads.

`embedsGlobals` is part of `placeCheck` (`Sidecar.lean`), so `slice1_sound` and every theorem that takes `placeCheck`
has it, and `globalsRead_of_placeCheck` gives the reads from `placeCheck` alone.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps Ethereum Ethereum.EVM

/-- Code that starts with `code` reads, at the symbol of each global of the section's module (the
    lookup `sym_addr` and `sym_size` use, `HSection.ctx`), the bytes of its initializer, which
    `encodeGlobal` gives, and the symbol's size is their length.  The symbol's range lies inside
    `code`, so an address `off + k` with `k < size` is below the code's size, and does not wrap
    modulo `2 ^ 256` when `code.size < 2 ^ 256`. -/
def _root_.Fe.Sonatina.H.HSection.GlobalsRead (hs : HSection) (code : ByteArray) : Prop :=
  ∀ g ∈ hs.module.globals, ∀ off size, hs.ctx.symbol g.name = some (off, size) →
    off + size ≤ code.size ∧
    ∃ bs, encodeGlobal hs.module.structs g.ty g.init = some bs ∧ bs.size = size ∧
      ∀ args : ByteArray, (code ++ args).readWithPadding off size = bs

/-- A section that `embedsGlobals` accepts reads each global's initializer at its symbol. -/
theorem _root_.Fe.Sonatina.H.HSection.globalsRead_of_embeds {hs : HSection} {code : ByteArray}
    {codeSize : Nat} (he : hs.embedsGlobals code codeSize = true) : hs.GlobalsRead code := by
  intro g hg off size hsym
  have hmem : (g.name, off, size) ∈ hs.symbols := mem_of_lookup hsym
  simp only [HSection.embedsGlobals, Bool.and_eq_true, List.all_eq_true] at he
  have h1 := he.2 g hg (g.name, off, size) hmem
  simp only [bne_self_eq_false, Bool.false_or] at h1
  unfold HGlobal.embedded at h1
  split at h1
  · next bs hbs =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨hsize, -⟩, hrange⟩, hbytes⟩ := h1
    refine ⟨hrange, bs, hbs, hsize, fun args => ?_⟩
    subst hsize
    rw [readWithPadding_prefix _ _ hrange]
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      Nat.add_sub_cancel_left]
    exact hbytes
  · cases h1

/-- A window of a read: the `n` bytes at `a + k` are the bytes `k` to `k + n` of the `size` bytes at
    `a`, when they lie inside them. -/
theorem readWithPadding_sub (M : ByteArray) (a k n size : Nat) (h : k + n ≤ size) :
    M.readWithPadding (a + k) n = (M.readWithPadding a size).extract k (k + n) := by
  have hs : (M.readWithPadding (a + k) n).data.size = n := Check.readWithPadding_size' _ _ _
  have hR : (M.readWithPadding a size).data.size = size := Check.readWithPadding_size' _ _ _
  have he : ((M.readWithPadding a size).extract k (k + n)).data.size = n := by
    simp only [ByteArray.data_extract, Array.size_extract]
    omega
  apply ByteArray.ext
  apply Array.ext (hs.trans he.symm)
  intro i h1 h2
  have hi : i < n := hs ▸ h1
  have hk : k + i < (M.readWithPadding a size).data.size := by omega
  rw [← getD_eq_getElem h1, Check.readWithPadding_getD _ _ _ _ hi]
  simp only [ByteArray.data_extract, Array.getElem_extract]
  rw [← getD_eq_getElem hk, Check.readWithPadding_getD _ _ _ _ (by omega : k + i < size)]
  congr 1
  omega

/-- Reading `n` bytes at `k` bytes into a global reads the bytes `k` to `k + n` of its initializer's
    encoding: what `evm_code_load` of a word inside a larger global (an array of bytes, say)
    reads.  The global's range lies inside the code (`off + size ≤ code.size`). -/
theorem globalsRead_window {hs : HSection} {code : ByteArray} (h : hs.GlobalsRead code)
    {g : HGlobal} (hg : g ∈ hs.module.globals) {off size : Nat}
    (hsym : hs.ctx.symbol g.name = some (off, size)) {k n : Nat} (hkn : k + n ≤ size) :
    off + size ≤ code.size ∧ ∃ bs, encodeGlobal hs.module.structs g.ty g.init = some bs ∧
      ∀ args : ByteArray, (code ++ args).readWithPadding (off + k) n = bs.extract k (k + n) := by
  obtain ⟨hrange, bs, hbs, hsize, hread⟩ := h g hg off size hsym
  exact ⟨hrange, bs, hbs, fun args => by rw [readWithPadding_sub _ _ _ _ _ hkn, hread args]⟩

/-- The section `name` of the sidecar embeds its globals: code that starts with its bytes reads
    each global at its symbol. -/
theorem embedsGlobalsAt_read {s : Sidecar} {name : String} {hs : HSection}
    (he : s.embedsGlobalsAt name hs = true) : hs.GlobalsRead (s.code name) := by
  unfold Sidecar.embedsGlobalsAt at he
  split at he
  · exact HSection.globalsRead_of_embeds he
  · cases he

/-- With `embedsGlobals`, code that starts with each section's bytes reads, at the symbol of each
    global of the section, the bytes `encodeGlobal` gives for its initializer: for both sections,
    for `s.code "runtime"` and `s.code "init" ++ args`. -/
theorem embedsGlobals_read {s : Sidecar} {h : H.Object} (he : s.embedsGlobals h = true) :
    h.runtime.GlobalsRead (s.code "runtime") ∧ h.init.GlobalsRead (s.code "init") := by
  simp only [Sidecar.embedsGlobals, Bool.and_eq_true] at he
  exact ⟨embedsGlobalsAt_read he.1, embedsGlobalsAt_read he.2⟩

/-- A sidecar `placeCheck` accepts reads each global at its symbol, in both sections: code that
    starts with each section's bytes reads, at the symbol of each global of the section, the bytes
    `encodeGlobal` gives for its initializer. -/
theorem globalsRead_of_placeCheck {s : Sidecar} {h : H.Object} {rr ri : Record}
    (hp : s.placeCheck h rr ri = true) :
    h.runtime.GlobalsRead (s.code "runtime") ∧ h.init.GlobalsRead (s.code "init") :=
  embedsGlobals_read (Sidecar.embedsGlobals_of_placeCheck hp)

end Fe.Sonatina.Stage3.Place
