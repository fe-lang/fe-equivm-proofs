import Fe.Sonatina.Stage3.Steps.ConstData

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
    · rw [encodeConstWords, if_pos hc]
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

end Fe.Sonatina.Stage3.Place.ConstData
