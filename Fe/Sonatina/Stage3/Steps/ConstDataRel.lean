import Ethereum.Theory.Modexp
import Fe.Sonatina.Cfg.Scope
import Fe.Sonatina.Stage3.Place.Globals
import Fe.Sonatina.Stage3.Steps.ConstData
import Fe.Sonatina.Stage3.Steps.EarlyHead

/-!
# What the code holds for a `constref`: the words, the relation, the bridge (`s3/constdata`, stage 2)

- `ginitToVal_cells`: the cells of the value `const.load` reads from an initializer are the bytes `encodeConstWords` gives.
- `ConstRel c' c ty g path addr`: the output's `i256` value `addr` stands for the input's `cref ty g path`: the input's path is
  out of its array's bounds (a `const.load` there is `ub`, so any output is excused) or leads to the leaf `(ty, init)`, and
  the output's blob, at its symbol, holds the leaf's words at the offset `addr` has in it.
- `globalsRead_constRel_cells`: with the section's `GlobalsRead` of the code (`placeCheck` gives it), the code the call runs
  reads from `addr` the leaf's words: the bytes of the cells of the value `const.load` gives.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Fe.Sonatina Fe.Sonatina.H

/-- `wordBytesL` agrees with `(H.wordBytes x).toList`. -/
theorem wordBytesL_eq (x : Nat) : wordBytesL x = (wordBytes x).toList := by
  have hlt : x % 2 ^ 256 < 2 ^ (8 * 32) := Nat.mod_lt _ (Nat.two_pow_pos 256)
  have hpad := Ethereum.pad_BE 32 (x % 2 ^ 256) hlt
  have htoNat : (Ethereum.UInt256.ofNat x).toNat = x % 2 ^ 256 := rfl
  have hwb : wordBytes x = Ethereum.Modexp.toBytesBE 32 (x % 2 ^ 256) := by
    rw [wordBytes, Ethereum.UInt256.toByteArray, htoNat]
    exact hpad
  rw [hwb, Reasoning.Theory.byteArray_toList_eq]
  exact Array.toList_ofFn.symm

/-! ## The words of a constant are the cells of its value -/

theorem mapM_cells {α : Type} (p : α → Option H.Val) (q : α → Option (List UInt8)) :
    ∀ (l : List α), (∀ a ∈ l, ∀ v, p a = some v → ∃ bs, q a = some bs ∧ v.cells = bs.map H.MByte.byte) →
    ∀ vs, l.mapM p = some vs →
      ∃ bss, l.mapM q = some bss ∧ H.Val.cellsAll vs = (bss.flatten).map H.MByte.byte
  | [], _, vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, rfl⟩
  | a :: l, hp, vs, h => by
    rw [List.mapM_cons] at h
    cases hpa : p a with
    | none => simp [hpa] at h
    | some v =>
      cases hl : l.mapM p with
      | none => simp [hpa, hl] at h
      | some vs' =>
        simp [hpa, hl] at h
        subst h
        obtain ⟨bs, hq, hc⟩ := hp a (List.mem_cons_self ..) v hpa
        obtain ⟨bss, hqs, hcs⟩ := mapM_cells p q l (fun b hb => hp b (List.mem_cons_of_mem _ hb)) vs' hl
        refine ⟨bs :: bss, ?_, ?_⟩
        · rw [List.mapM_cons]
          simp [hq, hqs]
        · simp only [H.Val.cellsAll, hc, hcs, List.flatten_cons, List.map_append]

/-- An integer leaf's value has its word as cells. -/
theorem int_cells (structs : List (String × List Ty)) (f bits : Nat) (n : Int) (v : H.Val)
    (h : ginitToVal structs f (.int bits) (.int n) = some v) :
    ∃ bs, encodeConstWords structs f (.int bits) (.int n) = some bs ∧ v.cells = bs.map H.MByte.byte := by
  rw [ginitToVal] at h
  split at h
  · next hc =>
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨(wordBytes (wrap bits n)).toList, ?_, ?_⟩
    · rw [encodeConstWords, if_pos hc, wordBytesL_eq]
    · simp [H.Val.cells]
  · cases h

/-- The value of an initializer has the words of the initializer as its cells. -/
theorem ginitToVal_cells (structs : List (String × List Ty)) :
    ∀ (f : Nat) (ty : Ty) (init : GInit) (v : H.Val), ginitToVal structs f ty init = some v →
      ∃ bs, encodeConstWords structs f ty init = some bs ∧ v.cells = bs.map H.MByte.byte := by
  intro f
  induction f with
  | zero =>
    intro ty init v h
    cases ty with
    | int bits =>
      cases init with
      | int n => exact int_cells structs 0 bits n v h
      | array _ => simp [ginitToVal] at h
      | struct _ => simp [ginitToVal] at h
    | _ => cases init <;> simp [ginitToVal] at h
  | succ f ih =>
    intro ty init v h
    cases ty with
    | int bits =>
      cases init with
      | int n => exact int_cells structs (f + 1) bits n v h
      | array _ => simp [ginitToVal] at h
      | struct _ => simp [ginitToVal] at h
    | array e len =>
      cases init with
      | array items =>
        simp only [ginitToVal] at h
        split at h
        · next hl =>
          simp only [Functor.map, Option.map_eq_some_iff] at h
          obtain ⟨vs, hvs, rfl⟩ := h
          obtain ⟨bss, hq, hc⟩ := mapM_cells (ginitToVal structs f e) (encodeConstWords structs f e) items
            (fun a _ w hw => ih e a w hw) vs hvs
          refine ⟨bss.flatten, ?_, ?_⟩
          · simp [encodeConstWords, hl, hq]
          · simpa [H.Val.cells] using hc
        · cases h
      | int _ => simp [ginitToVal] at h
      | struct _ => simp [ginitToVal] at h
    | struct name =>
      cases init with
      | struct fields =>
        simp only [ginitToVal] at h
        cases hs : structs.lookup name with
        | none => simp [hs] at h
        | some tys =>
          rw [hs] at h
          change (if (tys.length == fields.length) = true then H.Val.agg <$> List.mapM (fun x => ginitToVal structs f x.1 x.2) (tys.zip fields) else none) = some v at h
          split at h
          · next hl =>
            simp only [Functor.map, Option.map_eq_some_iff] at h
            obtain ⟨vs, hvs, rfl⟩ := h
            obtain ⟨bss, hq, hc⟩ := mapM_cells (fun p : Ty × GInit => ginitToVal structs f p.1 p.2)
              (fun p : Ty × GInit => encodeConstWords structs f p.1 p.2) (tys.zip fields)
              (fun a _ w hw => ih a.1 a.2 w hw) vs hvs
            refine ⟨bss.flatten, ?_, ?_⟩
            · simp [encodeConstWords, hs, beq_iff_eq.mp hl, hq]
            · simpa [H.Val.cells] using hc
          · cases h
      | int _ => simp [ginitToVal] at h
      | array _ => simp [ginitToVal] at h
    | _ => cases init <;> simp [ginitToVal] at h

/-! ## The relation: an address of the output for a reference of the input -/

/-- The output's value `addr` stands for the input's reference `cref ty g path`: the input's path runs out of its array (a `const.load`
    there is `ub`, and excuses any output), or it leads to the leaf `(ty, init)` of the global `g` of the input, and the words of
    the leaf are the bytes of a blob of the output (a global of its module, with a symbol) that start `rel` bytes into the blob,
    at the address `addr = symbol + rel`, below `2^256` all along. -/
def ConstRel (c' c : H.Ctx) (ty : Ty) (g : String) (path : List Nat) (addr : Nat) : Prop :=
  addr < 2 ^ 256 ∧ ∃ gl, c.global? g = some gl ∧
    match evalConstPath c.structs gl.ty gl.init path with
    | .oob => True
    | .invalid => False
    | .ok ty' init' =>
      ty' = ty ∧ ∃ blob ∈ c'.globals, ∃ off N rel bs leaf,
        c'.symbol blob.name = some (off, N) ∧ off + N < 2 ^ 256 ∧
        encodeGlobal c'.structs blob.ty blob.init = some bs ∧ bs.size = N ∧
        encodeConstWords c.structs sizeFuel ty' init' = some leaf ∧
        rel + leaf.length ≤ N ∧ addr = off + rel ∧
        (bs.data.toList.drop rel).take leaf.length = leaf

open Fe.Sonatina.Stage3.Place in
/-- What the running code holds at the address of a reference: the words of the leaf it stands for.  `hgr` is the output
    section's `GlobalsRead` of the code the call runs (`placeCheck` gives it), `tail` is what follows it (a deployment's
    arguments). -/
theorem constRel_readWithPadding {S' : HSection} {c : H.Ctx} {code tail : ByteArray}
    (hgr : S'.GlobalsRead code) {ty : Ty} {g : String} {path : List Nat} {addr : Nat}
    (hrel : ConstRel S'.ctx c ty g path addr) {gl : HGlobal} (hgl : c.global? g = some gl)
    {init : GInit} (hpath : evalConstPath c.structs gl.ty gl.init path = .ok ty init)
    {leaf : List UInt8} (hleaf : encodeConstWords c.structs sizeFuel ty init = some leaf) :
    ((code ++ tail).readWithPadding addr leaf.length).data.toList = leaf := by
  obtain ⟨-, gl', hgl', hr⟩ := hrel
  rw [hgl] at hgl'
  obtain rfl := Option.some.inj hgl'
  rw [hpath] at hr
  obtain ⟨-, blob, hblob, off, N, rel, bs, leaf', hsym, -, hbs, hsz, hleaf', hrelN, haddr, hbytes⟩ := hr
  rw [hleaf] at hleaf'
  obtain rfl := Option.some.inj hleaf'
  obtain ⟨-, bs', hbs', hsz', hread⟩ := hgr blob hblob off N hsym
  have hstructs : S'.ctx.structs = S'.module.structs := rfl
  rw [hstructs] at hbs
  rw [hbs] at hbs'
  obtain rfl := Option.some.inj hbs'
  subst haddr
  rw [readWithPadding_sub (code ++ tail) off rel leaf.length N hrelN, hread tail]
  refine Eq.trans ?_ hbytes
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left]

/-! ## Zero fill: past the code's end the code reads zeros -/

/-- `evm_code_copy` from the code's size on (the zero fill `evm_code_size; evm_code_copy p z n`) copies `n` zero bytes. -/
theorem readWithPadding_size_zero (m : ByteArray) (n : Nat) :
    (m.readWithPadding m.size n).data.toList = List.replicate n 0 := by
  apply List.ext_getElem
  · simp only [List.length_replicate]
    exact Check.readWithPadding_size' m m.size n
  · intro i h1 h2
    have hi : i < n := by simpa using h2
    have hg := Check.readWithPadding_getD m m.size n i hi
    have hz : m.data.getD (m.size + i) 0 = 0 := by
      have hsz : m.data.size ≤ m.size + i := by rw [ByteArray.size_data]; exact Nat.le_add_right _ _
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hsz]
      rfl
    rw [hz] at hg
    simp only [Array.getD_eq_getD_getElem?] at hg
    simp only [List.getElem_replicate]
    rw [Array.getElem?_eq_getElem (by simpa using h1)] at hg
    simpa using hg

theorem allZero_iff : ∀ es : List GInit, GInit.allZero es = true ↔ ∀ e ∈ es, GInit.isZero e = true
  | [] => by simp [GInit.allZero]
  | e :: es => by simp [GInit.allZero, allZero_iff es]

theorem mapM_mem {α β : Type} (q : α → Option β) :
    ∀ (l : List α) (bss : List β), l.mapM q = some bss → ∀ b ∈ bss, ∃ a ∈ l, q a = some b
  | [], bss, h, b, hb => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    cases hb
  | a :: l, bss, h, b, hb => by
    rw [List.mapM_cons] at h
    cases hqa : q a with
    | none => simp [hqa] at h
    | some x =>
      cases hl : l.mapM q with
      | none => simp [hqa, hl] at h
      | some xs =>
        simp [hqa, hl] at h
        subst h
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨a, List.mem_cons_self .., hqa⟩
        · obtain ⟨a', ha', hq'⟩ := mapM_mem q l xs hl b hb
          exact ⟨a', List.mem_cons_of_mem _ ha', hq'⟩

theorem wordBytes_zero : (wordBytes 0).toList = List.replicate 32 0 := by decide +kernel

/-- The words of a zero initializer are zero bytes. -/
theorem encodeConstWords_zero (structs : List (String × List Ty)) :
    ∀ (f : Nat) (ty : Ty) (init : GInit) (bs : List UInt8), GInit.isZero init = true →
      encodeConstWords structs f ty init = some bs → ∀ b ∈ bs, b = 0 := by
  intro f
  induction f with
  | zero =>
    intro ty init bs hz h b hb
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        have hn : n = 0 := by simpa [GInit.isZero] using hz
        subst hn
        simp only [encodeConstWords] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          have : wrap bits 0 = 0 := by simp [wrap]
          rw [this, wordBytesL_eq, wordBytes_zero] at hb
          exact (List.eq_of_mem_replicate hb)
        · cases h
      | _ => simp [encodeConstWords] at h
    | _ => cases init <;> simp [encodeConstWords] at h
  | succ f ih =>
    intro ty init bs hz h b hb
    cases ty with
    | int bits =>
      cases init with
      | int n =>
        have hn : n = 0 := by simpa [GInit.isZero] using hz
        subst hn
        simp only [encodeConstWords] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          have : wrap bits 0 = 0 := by simp [wrap]
          rw [this, wordBytesL_eq, wordBytes_zero] at hb
          exact (List.eq_of_mem_replicate hb)
        · cases h
      | _ => simp [encodeConstWords] at h
    | array e len =>
      cases init with
      | array items =>
        simp only [encodeConstWords] at h
        split at h
        · simp only [Functor.map, Option.map_eq_some_iff] at h
          obtain ⟨bss, hbss, rfl⟩ := h
          obtain ⟨L, hL, hbL⟩ := List.mem_flatten.mp hb
          obtain ⟨a, ha, hqa⟩ := mapM_mem _ items bss hbss L hL
          exact ih e a L ((allZero_iff items).mp (by simpa [GInit.isZero] using hz) a ha) hqa b hbL
        · cases h
      | _ => simp [encodeConstWords] at h
    | struct name =>
      cases init with
      | struct fields =>
        simp only [encodeConstWords] at h
        cases hs : structs.lookup name with
        | none => simp [hs] at h
        | some tys =>
          rw [hs] at h
          change (if (tys.length == fields.length) = true then
            ((tys.zip fields).mapM fun p => encodeConstWords structs f p.1 p.2).map List.flatten else none) = some bs at h
          split at h
          · simp only [Functor.map, Option.map_eq_some_iff] at h
            obtain ⟨bss, hbss, rfl⟩ := h
            obtain ⟨L, hL, hbL⟩ := List.mem_flatten.mp hb
            obtain ⟨⟨t, g⟩, hp, hqa⟩ := mapM_mem _ (tys.zip fields) bss hbss L hL
            have hg : g ∈ fields := (List.of_mem_zip hp).2
            exact ih t g L ((allZero_iff fields).mp (by simpa [GInit.isZero] using hz) g hg) hqa b hbL
          · cases h
      | _ => simp [encodeConstWords] at h
    | _ => cases init <;> simp [encodeConstWords] at h

end Fe.Sonatina.Stage3.Place.ConstData

namespace Fe.Sonatina

/-- The bytes of a sidecar the byte checker accepts fit a word: `evm_code_size` is the size, with no wrap
    (`slice3g_runtime_exact` takes the runtime bytes' bound from it, for `RefinesOnH.exact`). -/
theorem Check.checkSpills_code_lt {s : Sidecar} (hc : Check.checkSpills s = true) :
    (s.code "runtime").size < 2 ^ 256 ∧ (s.code "init").size < 2 ^ 256 := by
  obtain ⟨hall, hinit, hrun⟩ := Check.checkWith_ok (Check.checkSpills_checkWith hc)
  have key : ∀ name, ((Check.entries s).lookup name).isSome = true → (s.code name).size < 2 ^ 256 := by
    intro name hsome
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
    have hmem : (name, e) ∈ Check.entries s := mem_of_lookup he
    have hent := hall (name, e) hmem
    unfold Check.checkEntry at hent
    cases hs : s.section? name with
    | none => simp [hs] at hent
    | some code =>
      simp only [hs] at hent
      cases hcs : Check.checkSection code e (s.spillPlan name) with
      | error err => simp [hcs] at hent
      | ok u =>
        obtain ⟨-, -, hlt, -⟩ := Check.checkSection_ok hcs
        simp only [Sidecar.code, hs, Option.map_some, Option.getD_some]
        exact hlt
  exact ⟨key "runtime" hrun, key "init" hinit⟩

end Fe.Sonatina
