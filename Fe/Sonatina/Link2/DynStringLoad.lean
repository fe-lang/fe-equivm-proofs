import Fe.Sonatina.Link2.DynStringLoadHelpers
import Fe.Sonatina.Link2.ExecM

/-!
# Link 2 M5b Phase 2: `SolString::load` soundness

Proves `dynStringLoad_sound` and `dynStringLoadRec_sound` (`FuncPost` shape) for
`weth9::sol_string::SolString::load at (0: storage)`.
-/

namespace Fe.Link2.DynString

open Ethereum Ethereum.EVM Fe Fe.IR Fe.Sem Fe.EVM Fe.Link2 Fe.Link2.Events
open Fe.Sonatina.H (HStmt HInst HTerm HFunc HBlock HModule HSection HEnv BOut FOut
  ExecBody ExecBlocks ExecFunc stepInst stepTerm evalOp bindVals align32 heapBudget)

/-! ## Section 1: Memory, Cell, Entry, and Root Utilities -/

private theorem wrap_mul_lt {a b : Nat} (h : a * b < 2 ^ 256) :
    ((((a : Nat) : Int) * ((b : Nat) : Int)) % (2 ^ 256 : Int)).toNat = a * b := by
  have h1 : (((a : Nat) : Int) * ((b : Nat) : Int)) = ((a * b : Nat) : Int) := by simp
  have h2 : (2 ^ 256 : Int) = ((2 ^ 256 : Nat) : Int) := by simp
  rw [h1, h2, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt h]

private theorem wrap_sub_lt {a b : Nat} (hle : b ≤ a) (h : a < 2 ^ 256) :
    ((((a : Nat) : Int) - ((b : Nat) : Int)) % (2 ^ 256 : Int)).toNat = a - b := by
  have h1 : (((a : Nat) : Int) - ((b : Nat) : Int)) = ((a - b : Nat) : Int) := by omega
  have h2 : (2 ^ 256 : Int) = ((2 ^ 256 : Nat) : Int) := by simp
  rw [h1, h2, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]

private theorem wrap_add_lt {a b : Nat} (h : a + b < 2 ^ 256) :
    ((((a : Nat) : Int) + ((b : Nat) : Int)) % (2 ^ 256 : Int)).toNat = a + b := by
  have h1 : (((a : Nat) : Int) + ((b : Nat) : Int)) = ((a + b : Nat) : Int) := by simp
  have h2 : (2 ^ 256 : Int) = ((2 ^ 256 : Nat) : Int) := by simp
  rw [h1, h2, ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt h]

private theorem ba_get!_eq_data (ba : ByteArray) {i : Nat} (hi : i < ba.data.size) :
    ba.get! i = ba.data[i]'hi := by
  change ba.data[i]! = ba.data[i]'hi
  exact getElem!_pos ba.data i hi

private theorem readWithPadding_write_self_aux (src m : ByteArray) (addr : Nat)
    (hsrcSz : src.size = 32) (hfit : addr + 32 ≤ m.size) :
    (src.write 0 m addr 32).readWithPadding addr 32 = src := by
  have hwrSz : (src.write 0 m addr 32).size = m.size := by
    rw [← hsrcSz]; exact byteArray_write_size src m addr (by omega) (by omega)
  have hsz1 : ((src.write 0 m addr 32).readWithPadding addr 32).size = 32 :=
    readWithPadding_size_of_le (src.write 0 m addr 32) addr 32 (by rw [hwrSz]; exact hfit)
  apply ByteArray.ext
  apply Array.ext
  · change ((src.write 0 m addr 32).readWithPadding addr 32).size = src.size
    rw [hsz1, hsrcSz]
  · intro i hi1 hi2
    have hi32 : i < 32 := by change i < src.size at hi2; omega
    have h1 := readWithPadding_get!_of_le (src.write 0 m addr 32) addr 32 i (by rw [hwrSz]; exact hfit) hi32
    have h2 : (src.write 0 m addr 32).get! (addr + i) = src.get! i := by
      have h := byteArray_write_get! src m addr (addr + i) (by omega) (by omega) (by omega)
      rw [hsrcSz] at h
      have hcond : addr ≤ addr + i ∧ addr + i < addr + 32 := ⟨by omega, by omega⟩
      simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left] at h
      exact h
    rw [← ba_get!_eq_data _ hi1, ← ba_get!_eq_data src hi2, h1, h2]

private theorem readWithPadding_write_self {m : ByteArray} {addr val : Nat}
    (hfit : addr + 32 ≤ m.size) (hval : val < 2 ^ 256) :
    Fe.Sem.bytesNat (((Fe.Sem.natBytes val 32).write 0 m addr 32).readWithPadding addr 32) = val := by
  rw [readWithPadding_write_self_aux (Fe.Sem.natBytes val 32) m addr (natBytes_size val 32) hfit]
  rw [Fe.Sem.bytesNat_natBytes]
  have h256 : 256 ^ 32 = 2 ^ 256 := by decide
  rw [h256, Nat.mod_eq_of_lt hval]

private theorem readWithPadding_write_disjoint_aux (src m : ByteArray) (addr off : Nat)
    (hsrcSz : src.size = 32) (hge : 32 ≤ off) (hfit : addr + off + 32 ≤ m.size) :
    (src.write 0 m (addr + off) 32).readWithPadding addr 32 = m.readWithPadding addr 32 := by
  have hwrSz : (src.write 0 m (addr + off) 32).size = m.size := by
    rw [← hsrcSz]; exact byteArray_write_size src m (addr + off) (by omega) (by omega)
  have hsz1 : ((src.write 0 m (addr + off) 32).readWithPadding addr 32).size = 32 :=
    readWithPadding_size_of_le (src.write 0 m (addr + off) 32) addr 32 (by rw [hwrSz]; omega)
  have hsz2 : (m.readWithPadding addr 32).size = 32 :=
    readWithPadding_size_of_le m addr 32 (by omega)
  apply ByteArray.ext
  apply Array.ext
  · change ((src.write 0 m (addr + off) 32).readWithPadding addr 32).size = (m.readWithPadding addr 32).size
    rw [hsz1, hsz2]
  · intro i hi1 hi2
    have hi32 : i < 32 := by change i < (m.readWithPadding addr 32).size at hi2; omega
    have h1 := readWithPadding_get!_of_le (src.write 0 m (addr + off) 32) addr 32 i (by rw [hwrSz]; omega) hi32
    have h2 := readWithPadding_get!_of_le m addr 32 i (by omega) hi32
    have h3 : (src.write 0 m (addr + off) 32).get! (addr + i) = m.get! (addr + i) := by
      have h := byteArray_write_get! src m (addr + off) (addr + i) (by omega) (by omega) (by omega)
      rw [hsrcSz] at h
      have hneg : ¬(addr + off ≤ addr + i ∧ addr + i < addr + off + 32) := by omega
      simp only [hneg, ↓reduceIte] at h
      exact h
    rw [← ba_get!_eq_data _ hi1, ← ba_get!_eq_data _ hi2, h1, h2, h3]

private theorem readWithPadding_write_disjoint {m : ByteArray} {addr off val : Nat}
    (hge : 32 ≤ off) (hfit : addr + off + 32 ≤ m.size) :
    ((Fe.Sem.natBytes val 32).write 0 m (addr + off) 32).readWithPadding addr 32 =
    m.readWithPadding addr 32 :=
  readWithPadding_write_disjoint_aux (Fe.Sem.natBytes val 32) m addr off (natBytes_size val 32) hge hfit

private theorem objs_lt_cells {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    (hrel : StRel G s w st) : ∀ o ∈ G.objs, o.cell < s.cells.size := by
  intro o ho
  obtain ⟨_, hcell, _⟩ := hrel.objs.cell o ho
  exact (Array.getElem?_eq_some_iff.mp hcell).1

private theorem stRel_pushCell_fresh {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {val : Option Value} {ty : TypeId}
    (hrel : StRel G s w st) :
    StRel G { s with cells := s.cells.push val, tys := s.tys.push ty } w st :=
  hrel.cellsAgree fun o ho => by
    have hlt := objs_lt_cells hrel o ho
    show (s.cells.push val)[o.cell]? = s.cells[o.cell]?
    rw [Array.getElem?_push_lt hlt, Array.getElem?_eq_getElem hlt]

private theorem stRel_setCell_fresh {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {c : Nat} {val : Option Value}
    (hrel : StRel G s w st)
    (hne : ∀ o ∈ G.objs, o.cell ≠ c) :
    StRel G { s with cells := s.cells.set! c val } w st :=
  hrel.cellsAgree fun o ho => by
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    split
    · exact absurd (by omega) (hne o ho)
    · rfl

private theorem cellsKeep_pushCell_none {n0 : Nat} {s0 s : InterpState} {G0 G : W}
    {val : Option Value} {ty : TypeId}
    (hk : CellsKeep n0 s0 s G0 G) (hle : n0 ≤ s.cells.size) :
    CellsKeep n0 s0 { s with cells := s.cells.push val, tys := s.tys.push ty } G0 G :=
  ⟨by simp; have := hk.1; omega,
   fun i hi hok => by
     have hlt : i < s.cells.size := Nat.lt_of_lt_of_le hi hle
     show (s.cells.push val)[i]? = s0.cells[i]?
     rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
     exact hk.2.1 i hi hok,
   hk.2.2.1,
   fun i hi x hx => by
     have hlt : i < s.cells.size := Nat.lt_of_lt_of_le hi hle
     obtain ⟨x', hx'⟩ := hk.2.2.2 i hi x hx
     exact ⟨x', by show (s.cells.push val)[i]? = _; rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]; exact hx'⟩⟩

private theorem cellsKeep_setCell_above {n0 c : Nat} {s0 s : InterpState} {G0 G : W}
    {val : Option Value}
    (hk : CellsKeep n0 s0 s G0 G) (hle : n0 ≤ c) :
    CellsKeep n0 s0 { s with cells := s.cells.set! c val } G0 G :=
  ⟨by simpa [Array.set!_eq_setIfInBounds] using hk.1,
   fun i hi hok => by
     rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
     split
     · omega
     · exact hk.2.1 i hi hok,
   hk.2.2.1,
   fun i hi x hx => by
     obtain ⟨x', hx'⟩ := hk.2.2.2 i hi x hx
     refine ⟨x', ?_⟩
     rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
     split
     · omega
     · exact hx'⟩

private theorem cellsKeep_trans_pure {n0 : Nat} {s0 s1 s2 : InterpState} {G0 G1 : W}
    (h1 : CellsKeep n0 s0 s1 G0 G1) (h2 : CellsKeep s1.cells.size s1 s2)
    (hle : n0 ≤ s1.cells.size) :
    CellsKeep n0 s0 s2 G0 G1 :=
  ⟨Nat.le_trans h1.1 h2.1,
   fun i hi hok => (h2.2.1 i (Nat.lt_of_lt_of_le hi hle) (.inr fun ⟨_, hm, _⟩ => nomatch hm)).trans (h1.2.1 i hi hok),
   h1.2.2.1,
   fun i hi x hx => by
     obtain ⟨x1, hx1⟩ := h1.2.2.2 i hi x hx
     exact h2.2.2.2 i (Nat.lt_of_lt_of_le hi hle) x1 hx1⟩

private theorem nodup_ne {l : List Nat} (h : l.Nodup) {i j a b : Nat}
    (hi : l[i]? = some a) (hj : l[j]? = some b) (hne : i ≠ j) : a ≠ b := by
  intro heq; subst heq
  obtain ⟨hiLt, hiEq⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjLt, hjEq⟩ := List.getElem?_eq_some_iff.mp hj
  have hinj := List.nodup_iff_injective_getElem.mp h
  have hfin : (⟨i, hiLt⟩ : Fin l.length) = ⟨j, hjLt⟩ := hinj (hiEq.trans hjEq.symm)
  exact hne (congrArg Fin.val hfin)

private theorem isU256Val_ty {P : Program} {b : Body} {v : ValueId}
    (h : isU256Val P b v = true) : isIntTy P (b.values[v]!.ty) 256 false = true := by
  obtain ⟨vi, ti, hvi, hti, htk⟩ := isU256Val_spec h
  have hlt := (Array.getElem?_eq_some_iff.mp hvi).1
  have hbang : b.values[v]! = vi := by
    rw [getElem!_pos b.values v hlt]
    exact Option.some.inj ((Array.getElem?_eq_getElem hlt).symm.trans hvi)
  rw [hbang]; unfold isIntTy; simp [hti, htk]

private theorem step_define_u256_mulWrap {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {lo ro : Fe.IR.Operand} {a b : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.mul .wrapping) lo ro)⟩)
    (hl : fr.env[lo.value]? = some (some (.int a)))
    (hr : fr.env[ro.value]? = some (some (.int b)))
    (htl : isU256Val P fr.body lo.value = true)
    (hlt : a * b < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int ((a * b : Nat) : Int))).succ :: rest⟩ s w :=
  step_define_u256_bin hat hl hr htl (by
    rw [binaryValue_u256_mulWrap (isU256Val_ty htl), Nat.mod_eq_of_lt hlt]) hv

private theorem step_define_u256_addWrap {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {lo ro : Fe.IR.Operand} {a b : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.add .wrapping) lo ro)⟩)
    (hl : fr.env[lo.value]? = some (some (.int a)))
    (hr : fr.env[ro.value]? = some (some (.int b)))
    (htl : isU256Val P fr.body lo.value = true)
    (hlt : a + b < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int ((a + b : Nat) : Int))).succ :: rest⟩ s w :=
  step_define_u256_bin hat hl hr htl (by
    rw [binaryValue_u256_addWrap (isU256Val_ty htl), Nat.mod_eq_of_lt hlt]) hv

private theorem step_define_u256_subWrap_le {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {lo ro : Fe.IR.Operand} {a b : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary (.sub .wrapping) lo ro)⟩)
    (hl : fr.env[lo.value]? = some (some (.int a)))
    (hr : fr.env[ro.value]? = some (some (.int b)))
    (htl : isU256Val P fr.body lo.value = true)
    (ha : a < 2 ^ 256) (hle : b ≤ a) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int ((a - b : Nat) : Int))).succ :: rest⟩ s w :=
  step_define_u256_bin hat hl hr htl (binaryValue_u256_subWrap_le (isU256Val_ty htl) ha hle) hv

private theorem step_define_constInt_ds {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid v : Nat} {c : SConst} {k : Nat}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.const c)⟩)
    (hc : sconstInt? P c = some k) (hk : k < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int k)).succ :: rest⟩ s w :=
  step_define_constInt hat hk (sconstInt?_to_is hc) hv

private theorem succ_setVal_root0 {fr : Frame} {v : ValueId} {x : Value} {rt0 : RootInfo} {r : Option Ref}
    (hrt0 : fr.body.roots[0]? = some rt0) (hslot : isRootSlot rt0 = true)
    (hr : fr.roots[0]? = some r) :
    (fr.setVal v x).succ.roots[0]? = some r := by
  have hlt1 : 0 < fr.roots.size := (Array.getElem?_eq_some_iff.mp hr).1
  have hlt2 : 0 < fr.body.roots.size := (Array.getElem?_eq_some_iff.mp hrt0).1
  have hr0 : fr.roots[0]'hlt1 = r := by
    have := Array.getElem?_eq_getElem hlt1; rw [hr] at this; exact Option.some.inj this.symm
  have hb0 : fr.body.roots[0]'hlt2 = rt0 := by
    have := Array.getElem?_eq_getElem hlt2; rw [hrt0] at this; exact Option.some.inj this.symm
  have hltz : 0 < (fr.roots.zip fr.body.roots).size := by simp [hlt1, hlt2]
  show ((fr.roots.zip fr.body.roots).map _)[0]? = some r
  rw [Array.getElem?_map, Array.getElem?_eq_getElem hltz]
  simp only [Option.map_some, Array.getElem_zip, hr0, hb0]
  unfold isRootSlot at hslot
  cases hk : rt0.kind <;> simp [hk] at hslot ⊢

private theorem cellsKeep_sameObjs {n0 : Nat} {s0 s : InterpState} {G0 G1 G2 : W}
    (hk : CellsKeep n0 s0 s G0 G1) (hobjs : G2.objs = G1.objs) :
    CellsKeep n0 s0 s G0 G2 :=
  ⟨hk.1, hk.2.1, fun e he hlt => hk.2.2.1 e (hobjs ▸ he) hlt, hk.2.2.2⟩

/-- Load a `SolString` payload entry (`capabilityTarget 0`, path `[.field 0, .entry keyV]`)
    given a single-`rest` `ReturnsTo` proof for `entry0.locate`. -/
private theorem steps_load_solStringEntry_at {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {resV keyV : ValueId}
    {pl : Fe.IR.Place} {md : ReadMode} {entry0 : EntryLocate} {payTy : TypeId}
    {slot key locSlot : Nat} {rest : List Frame} {s s' : InterpState} {w : World}
    (info : SolStringStorageInfo P fr.body 0 payTy)
    (hat : AtStmt fr blk ⟨sid, .define resV (.load pl md)⟩)
    (hpend : fr.pending = none)
    (hplB : pl.base = .capabilityTarget 0) (hplP : pl.path.toList = [.field 0, .entry keyV])
    (hplTy : isIntTy P pl.ty 256 false = true)
    (hent : fr.body.entries.find? (·.collection == payTy) = some entry0)
    (hsp : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (h0 : fr.env[0]? = some (some (.ref (.host .storage slot none))))
    (hslot : slot < 2 ^ 256)
    (hkey : fr.env[keyV]? = some (some (.int key)))
    (hlocBody : (bodyOf P entry0.locate).isSome = true)
    (hlocRet : ReturnsTo P (specHost regionLen creations) I entry0.locate
      #[.ref (.host .storage slot none), .int slot, .int key] #[]
      ({ fr with work := [.located entry0 .storage [] (.load resV pl.ty)], pending := some ⟨.item, #[]⟩ } :: rest)
      s w (.agg #[.int locSlot, .int 0]) s' w)
    (hresV : resV < fr.env.size) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal resV (.int (slotWord I w.accounts (UInt256.ofNat locSlot)).toNat)).succ :: rest⟩ s' w := by
  obtain ⟨ti, hti, htk⟩ := isIntTy_spec hplTy
  have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk (.host .storage slot none) info.sty [.field 0, .entry keyV] (.load resV pl.ty)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P _ hat]
    simp only [execStatement, statementWork, placeBase, hplB, hplP, Frame.value, h0, Frame.valueTy,
      info.hvi, selectAccess, typeInfo, info.hti, info.hck, info.pinRef_sty slot, expectSome_some,
      map_pure, pure_bind, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
  have hsWalk : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.walk (.host .storage slot none) info.sty [.field 0, .entry keyV] (.load resV pl.ty)] } :: rest⟩ s w
      ⟨{ fr with work := [.call entry0.locate #[.ref (.host .storage slot none), .int slot, .int key],
                          .located entry0 .storage [] (.load resV pl.ty)] } :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      info.walkPlain_field0 (fr := { fr with work := _ }) hslot, hent, Frame.value, hkey,
      List.cons_append, List.nil_append,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
  obtain ⟨bLoc, hbLoc⟩ := Option.isSome_iff_exists.mp hlocBody
  obtain ⟨fnLoc, oLoc, pLoc, dLoc, rLoc, hfnLoc, hfkLoc⟩ := bodyOf_func_kind hbLoc
  let callerLoc : Frame := { fr with work := [.located entry0 .storage [] (.load resV pl.ty)], pending := some ⟨.item, #[]⟩ }
  obtain ⟨frLoc0, sLoc0, wLoc0, frLocRet, hEntLoc, hStepsLoc, hRetLoc⟩ := hlocRet
  have hsPush : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.call entry0.locate #[.ref (.host .storage slot none), .int slot, .int key],
                          .located entry0 .storage [] (.load resV pl.ty)] } :: rest⟩ s w
      ⟨frLoc0 :: callerLoc :: rest⟩ sLoc0 wLoc0 := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, hfnLoc, hfkLoc,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
    unfold EnterOk at hEntLoc
    rw [hEntLoc]
    simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map]
    rfl
  have hpinE' : pinRef P entry0.entryTy (.host .storage locSlot none) = .host .storage locSlot none := by
    dsimp only [pinRef]
    rw [pinnedSpace_storage (by
      cases h : P.types[entry0.entryTy]? with
      | none => trivial
      | some ti => rw [h] at hpinE; simp at hpinE; exact .inl hpinE)]
  have hsDeliver : StepTo P (specHost regionLen creations) I
      ⟨frLocRet :: callerLoc :: rest⟩ s' w
      ⟨{ fr with work := [.walk (.host .storage locSlot none) entry0.entryTy [] (.load resV pl.ty)] } :: rest⟩ s' w := by
    rcases hRetLoc with ⟨hwR, hsesR, hborR, hflR, blkR, retR, hblkR, hstR, htmR, hrvR⟩
    unfold StepTo
    simp only [Sem.step, hblkR, hstR, hwR, expectSome_some, pure_bind, execTerminator,
      hsesR, hborR, Array.isEmpty_empty, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, ExceptT.run_bind, hflR]
    cases retR with
    | none => simp [RetVal, unitValue] at hrvR
    | some rOp =>
      simp only [RetVal] at hrvR
      simp only [htmR, Frame.value, hrvR, pure_bind, callerLoc, deliver, hsp, hcod,
        Option.getD_some, Int.toNat_natCast, hpinE', List.cons_append, List.nil_append,
        StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, hpend]
  have hsLoad : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.walk (.host .storage locSlot none) entry0.entryTy [] (.load resV pl.ty)] } :: rest⟩ s' w
      ⟨{ fr with work := [.define resV (.int (slotWord I w.accounts (UInt256.ofNat locSlot)).toNat)] } :: rest⟩ s' w := by
    have hlt : (slotWord I w.accounts (UInt256.ofNat locSlot)).toNat < 2 ^ 256 :=
      (slotWord I w.accounts (UInt256.ofNat locSlot)).val.isLt
    have hpat : (Sem.IntTy.mk 256 false).ofPattern ((slotWord I w.accounts (UInt256.ofNat locSlot)).toNat % 2 ^ 256) =
        ((slotWord I w.accounts (UInt256.ofNat locSlot)).toNat : Int) := by
      simp only [Sem.IntTy.ofPattern, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace, loadRef]
    rw [loadState]
    simp only [typeInfo, hti, htk, expectSome_some, pure_bind, stateRead, specHost_sload]
    change some (Except.ok (Except.ok (Sum.inl ({ frames := { fr with work := [.define resV (.int ((Sem.IntTy.mk 256 false).ofPattern ((slotWord I w.accounts (UInt256.ofNat locSlot)).toNat % 2 ^ 256)))] } :: rest } : Machine), s'), w)) = _
    rw [hpat]
  have hsDef : StepTo P (specHost regionLen creations) I
      ⟨{ fr with work := [.define resV (.int (slotWord I w.accounts (UInt256.ofNat locSlot)).toNat)] } :: rest⟩ s' w
      ⟨(fr.setVal resV (.int (slotWord I w.accounts (UInt256.ofNat locSlot)).toNat)).succ :: rest⟩ s' w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      define_eq (fr := { fr with work := _ }) (by simpa using hresV),
      next_eq (fr := ({ fr with work := _ }).setVal resV _) hat.flags hat.block hat.stmt,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
    simp [Frame.setVal, Frame.succ]
  exact .step hs1 (.step hsWalk (.step hsPush (hStepsLoc.trans (.step hsDeliver (.step hsLoad (.single hsDef))))))

private theorem enterDynStringLoad {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {slot : Nat} {effects : Array (Nat × Ref)} {s : InterpState} {w : World}
    {i0 : Input} {rt0 : RootInfo} {vi0 : ValueInfo}
    (hfn : bodyOf P fid = some b)
    (hbPC : b.paramCount = 1) (hbNoFl : simpleNoFlags b = true)
    (hbVals : 1 ≤ b.values.size)
    (hins : b.inputs.toList = [i0]) (hroots : b.roots.toList = [rt0])
    (hvi0 : b.values[0]? = some vi0)
    (hi0 : (match i0.input with | .param 0 _ false => true | _ => false) = true)
    (ht0 : i0.target = .value 0)
    (hty0 : P.types[vi0.ty]?.isSome = true)
    (hrt0 : isRootSlot rt0 = true) :
    let s1 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt0.ty }
    let fr0 : Frame := (frame0 fid b effects s.cells.size).setVal 0 (.ref (.host .storage slot none))
    EnterOk P host I fid #[.ref (.host .storage slot none)] effects s w fr0 s1 w := by
  intro s1 fr0
  have hnf : NoFlags b := simpleNoFlags_noFlags hbNoFl
  have hflE : (b.drops.map (·.flags)).getD #[] = #[] := simpleNoFlags_flags_empty hbNoFl
  have hinsArr : b.inputs = #[i0] := by have := congrArg List.toArray hins; simpa using this
  have hrootsArr : b.roots = #[rt0] := by have := congrArg List.toArray hroots; simpa using this
  have hrtK : (∃ k, rt0.kind = .localSlot k) ∨ (∃ k, rt0.kind = .paramPlace k) := by
    unfold isRootSlot at hrt0
    cases hk : rt0.kind <;> simp [hk] at hrt0
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩
  obtain ⟨ti0, hti0⟩ := Option.isSome_iff_exists.mp hty0
  have hmat0 : (materialize P vi0.ty (.ref (.host .storage slot none)) : InterpM Env World Value) =
      pure (.ref (.host .storage slot none)) := by
    unfold materialize; simp only [typeInfo, hti0, expectSome_some, pure_bind]
    cases ti0.kind <;> rfl
  obtain ⟨fn, oFn, pFn, dFn, rFn, hfnEq, hfkEq⟩ := bodyOf_func_kind hfn
  have hi0k : ∃ sp0, i0.input = .param 0 sp0 false := by
    cases hk : i0.input with
    | effect _ => rw [hk] at hi0; cases hi0
    | param k sp sc =>
      rw [hk] at hi0
      cases k with
      | succ _ => cases hi0
      | zero => cases sc with | true => cases hi0 | false => exact ⟨sp, rfl⟩
  obtain ⟨sp0, hi0k⟩ := hi0k
  have hflS := applyFlags_eq (ρ := Env) (σ := World) (fr := frame0 fid b effects s.cells.size) hnf (.blockStart b.entry)
  have hroots0 : (rootsFrom effects s.cells.size b.roots.toList).toArray = #[some (Ref.cell s.cells.size [])] := by
    rcases hrtK with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [rootsFrom, rootRefAt, hrootsArr, h]
  have hfr0Eq : Frame.mk fid b b.entry 0 (Array.replicate b.values.size none) #[some (.cell s.cells.size [])] #[] none #[] []
      ((b.drops.map (·.flags)).getD #[]) = frame0 fid b effects s.cells.size := by
    unfold frame0; rw [hroots0, hflE]
  have hdef0 : ((frame0 fid b effects s.cells.size).define 0 (.ref (.host .storage slot none)) : InterpM Env World Frame) =
      pure fr0 :=
    define_eq (fr := frame0 fid b effects s.cells.size) (by show 0 < (Array.replicate b.values.size none).size; rw [Array.size_replicate]; omega)
  have hnewCell : ((newCell rt0.ty none : InterpM Env World Nat).run s).run = pure (.ok (s.cells.size, s1)) := rfl
  have hbd0 : (frame0 fid b effects s.cells.size).body = b := rfl
  unfold EnterOk enter
  simp only [hfnEq, hfkEq, hbPC, Array.size_singleton, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    expectSome_some, pure_bind, hrootsArr, Array.mapM_eq_mapM_toList, List.toList_toArray,
    List.mapM_cons, List.mapM_nil]
  rcases hrtK with ⟨_, hrt⟩ | ⟨_, hrt⟩ <;>
  · simp only [hrt, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, hnewCell,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, Except.map,
      hfr0Eq, hflS, hinsArr, ← Array.foldlM_toList,
      List.foldlM_cons, List.foldlM_nil, hi0k, ht0, Frame.valueTy, hbd0, hvi0, hmat0, hdef0,
      show (#[Value.ref (.host .storage slot none)] : Array Value)[0]? = some (.ref (.host .storage slot none)) from rfl,
      expectSome_some, pure_bind, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
      StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]

/-! ## Section 2: Return Tail (`bRet` on U + `nb3` on N) -/

private theorem dynStringLoad_ret {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {f : HFunc} {b : Body}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {len encSz : Nat} {rest : List Frame}
    {env : HEnv} {prev : Option Nat} {bidRet : Nat} {bRet : HBlock}
    {vLen vPtr vEncSz vLU vRes : Nat} {resTy : Fe.Sonatina.Ty} {duncU2 fatU : String}
    {fr : Frame} {nb3 : Block} {vLenN vEncN vPtrN : Nat}
    {sid3_0 vLu sid3_1 vResN : Nat} {csDu csF : String} {duncN2 fatN : FuncId}
    {aDu aF : Array Fe.IR.Operand} {eDu eF : Array EffectArg} {rr3 : Fe.IR.Operand}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hlen64 : len < 2 ^ 64)
    (hencEq : encSz = 32 + roundUpWords len)
    (heLen : e.len = encSz)
    (hwr : ∀ j < encSz, Written G e.block j)
    (hlenWord : Fe.Sem.bytesNat (w.memory.readWithPadding e.addr 32) = len)
    -- U side
    (hEvLen : evalOp env (.var vLen) = some (.int 256 len))
    (hEvPtr : evalOp env (.var vPtr) = some (.ptr e.block 0))
    (hEvEnc : evalOp env (.var vEncSz) = some (.int 256 encSz))
    (hndR : [vPtr, vEncSz, vLU].Nodup)
    (hbRet : f.block? bidRet = some bRet) (hbRetP : bRet.phis = [])
    (hbRetB : bRet.body =
      [⟨[(vLU, .int 256)], .base (.call duncU2 [.var vLen])⟩,
       ⟨[(vRes, resTy)], .base (.call fatU [.var vPtr, .var vLU, .var vEncSz])⟩])
    (hbRetT : bRet.term = .base (.ret [.var vRes]))
    (hblks : ExecBlocks S I f env prev bidRet st o)
    -- N side
    (hnf : NoFlags b) (hnb3 : b.blocks[3]? = some nb3)
    (hss3 : nb3.statements.toList =
      [⟨sid3_0, .define vLu (.call csDu duncN2 aDu eDu)⟩,
       ⟨sid3_1, .define vResN (.call csF fatN aF eF)⟩])
    (htm3 : nb3.terminator = .return (some rr3))
    (hvLuLt : vLu < b.values.size) (hvResNLt : vResN < b.values.size)
    (hnd3 : [vPtrN, vEncN, vLenN, vLu, vResN].Nodup)
    (haDu : callArgsIs aDu eDu [vLenN] = true)
    (haF : callArgsIs aF eF [vPtrN, vLu, vEncN] = true)
    (hrr3V : rr3.value = vResN)
    (hfrB : fr.body = b) (hfrBlk : fr.block = 3) (hfrSt : fr.stmt = 0) (hfrW : fr.work = [])
    (hfrPend : fr.pending = none) (hfrSz : fr.env.size = b.values.size)
    (hfrSess : fr.sessions = #[]) (hfrBor : fr.borrows = #[])
    (hfrLen : fr.env[vLenN]? = some (some (.int len)))
    (hfrPtr : fr.env[vPtrN]? = some (some (.ptr e.addr)))
    (hfrEnc : fr.env[vEncN]? = some (some (.int encSz)))
    -- Callees
    (hduncOk : Fe.Link2.downcastUncheckedOk P S.module duncU2 duncN2 = true)
    (hfatOk : fromAbiTailOk P S.module fatU fatN = true) :
    o = .ret [.agg [.ptr e.block 0, .int 256 len, .int 256 encSz]] st ∧
    (∃ fr', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w ∧
      AtReturn fr' (.agg #[.ptr e.addr, .int len, .int encSz])) ∧
    ValRel G s .dynString (.agg #[.ptr e.addr, .int len, .int encSz])
      (some (.agg [.ptr e.block 0, .int 256 len, .int 256 encSz])) := by
  have hlenLt : len < 2 ^ 256 := by omega
  have hencLt : encSz < 2 ^ 256 := by
    rw [hencEq, roundUpWords_eq_wordCount_mul_32]; unfold wordCount; omega
  have hencForm : encSz = 32 + ((len + 31) / 32) * 32 := by
    rw [hencEq, roundUpWords_eq_wordCount_mul_32]; rfl
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndR hnd3
  -- U side
  obtain ⟨boR, hbmR, hresR⟩ := hblocks_step_body hbRet hbRetP hblks
  rw [hbRetB] at hbmR
  obtain ⟨oDu, hcDu, hbmR2⟩ := hbody_call_out_ds (vs := [.int 256 len]) hbmR (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp, show env[vLen]? = some (.int 256 len) from hEvLen, pure_bind]; rfl)
  have ⟨hoDu, _⟩ := Fe.Link2.downcastUnchecked_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s) (w := w) (rest := []) hduncOk hlenLt hcDu
  subst hoDu
  obtain ⟨envR1, hbvR1, hbmR3⟩ := hbmR2
  have henvR1 := bindVals_one_eq hbvR1; subst henvR1
  obtain ⟨oFat, hcFat, hbmR4⟩ := hbody_call_out_ds (vs := [.ptr e.block 0, .int 256 len, .int 256 encSz]) hbmR3 (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp,
      env_get_ne (Ne.symm hndR.1.2), show env[vPtr]? = some (.ptr e.block 0) from hEvPtr,
      Std.TreeMap.getElem?_insert_self,
      env_get_ne (Ne.symm hndR.2.1), show env[vEncSz]? = some (.int 256 encSz) from hEvEnc, pure_bind]; rfl)
  have ⟨hoFat, _⟩ := fromAbiTail_sound (regionLen := regionLen) (creations := creations) (I := I)
    (rest := []) hfatOk hrel he hlen64 hencEq (by omega) (fun j hj => hwr j (by omega)) hlenWord hcFat
  subst hoFat
  obtain ⟨envR2, hbvR2, hbmR5⟩ := hbmR4
  have henvR2 := bindVals_one_eq hbvR2; subst henvR2
  have hboR := hbody_nil_eq hbmR5; subst hboR
  dsimp only at hresR
  have hoRet : o = .ret [.agg [.ptr e.block 0, .int 256 len, .int 256 encSz]] st :=
    hblocks_ret_vals_ds hbRetT (by simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl) hresR
  -- N side
  have hSt3 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid3_0, .define vLu (.call csDu duncN2 aDu eDu)⟩,
        ⟨sid3_1, .define vResN (.call csF fatN aF eF)⟩][k]? = some st_k) → nb3.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss3]; exact hk
  obtain ⟨heDu, hmaDu⟩ := mapM_args_1_ds (fr := fr) haDu hfrLen
  subst heDu
  have hduncB : (bodyOf P duncN2).isSome = true := by
    cases h : nBodyOf P duncN2 with
    | none => unfold Fe.Link2.downcastUncheckedOk at hduncOk; simp [h] at hduncOk
    | some _ => exact by simp [bodyOf, h]
  have hDuRet := (Fe.Link2.downcastUnchecked_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s) (w := w) (rest := { fr with work := [], pending := some ⟨.define vLu, #[]⟩ } :: rest)
    hduncOk hlenLt hcDu).2
  have hN0 : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
      ⟨(fr.setVal vLu (.int len)).succ :: rest⟩ s w :=
    steps_call_body_define ⟨hfrB ▸ hnf, by rw [hfrB, hfrBlk]; exact hnb3, by rw [hfrSt]; exact hSt3 0 _ rfl, hfrW⟩
      hmaDu hduncB (by rw [hfrSz]; exact hvLuLt) hfrPend hDuRet
  let fr1 := (fr.setVal vLu (.int len)).succ
  have hmaF : eF = #[] ∧ (aF.mapM (fun o => fr1.value o.value) : InterpM Env World (Array Value)) =
      pure #[.ptr e.addr, .int len, .int encSz] := by
    unfold callArgsIs argVals at haF; simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at haF
    obtain ⟨he_, ha⟩ := haF
    cases h : aF.toList with | nil => simp [h] at ha | cons a0 t1 =>
    cases t1 with | nil => simp [h] at ha | cons a1 t2 =>
    cases t2 with | nil => simp [h] at ha | cons a2 t3 =>
    cases t3 with | cons _ _ => simp [h] at ha | nil =>
    simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
    have hArr : aF = #[a0, a1, a2] := by have := congrArg List.toArray h; simpa using this
    have h0 : fr1.env[vPtrN]? = some (some (.ptr e.addr)) := by
      rw [succ_setVal_env_ne hnd3.1.2.2.1]; exact hfrPtr
    have h1 : fr1.env[vLu]? = some (some (.int len)) :=
      succ_setVal_env_self (fr := fr) (by rw [hfrSz]; exact hvLuLt)
    have h2 : fr1.env[vEncN]? = some (some (.int encSz)) := by
      rw [succ_setVal_env_ne hnd3.2.1.2.1]; exact hfrEnc
    exact ⟨he_, by rw [hArr, Array.mapM_eq_mapM_toList]; simp [Frame.value, ha.1, ha.2.1, ha.2.2, h0, h1, h2]⟩
  obtain ⟨heF, hmaF⟩ := hmaF; subst heF
  have hfatB : (bodyOf P fatN).isSome = true := by
    cases h : bodyOf P fatN with
    | none => unfold fromAbiTailOk at hfatOk; simp [h] at hfatOk
    | some _ => rfl
  have hFatRet := (fromAbiTail_sound (regionLen := regionLen) (creations := creations) (I := I)
    (rest := { fr1 with work := [], pending := some ⟨.define vResN, #[]⟩ } :: rest)
    hfatOk hrel he hlen64 hencEq (by omega) (fun j hj => hwr j (by omega)) hlenWord hcFat).2
  have hN1 : Steps P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w
      ⟨(fr1.setVal vResN (.agg #[.ptr e.addr, .int len, .int encSz])).succ :: rest⟩ s w :=
    steps_call_body_define
      ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb3,
       by show nb3.statements[fr.stmt + 1]? = _; rw [hfrSt]; exact hSt3 1 _ rfl, rfl⟩
      hmaF hfatB (by rw [succ_setVal_env_size, hfrSz]; exact hvResNLt) hfrPend hFatRet
  have hSt3End : nb3.statements[2]? = none := by rw [← Array.getElem?_toList, hss3]; rfl
  refine ⟨hoRet, ⟨(fr1.setVal vResN (.agg #[.ptr e.addr, .int len, .int encSz])).succ, hN0.trans hN1, ?_⟩, ?_⟩
  · exact atReturn_some_ds (fr := (fr1.setVal vResN (.agg #[.ptr e.addr, .int len, .int encSz])).succ)
      (blk := nb3) (rr := rr3)
      (by simp only [fr1, Frame.setVal, Frame.succ, hfrB]; exact hnf)
      (by simp only [fr1, Frame.setVal, Frame.succ, hfrB, hfrBlk]; exact hnb3)
      (by simp only [fr1, Frame.setVal, Frame.succ, hfrSt]; exact hSt3End)
      htm3 rfl
      (by simp only [fr1, Frame.setVal, Frame.succ, hfrSess])
      (by simp only [fr1, Frame.setVal, Frame.succ, hfrBor])
      (by rw [hrr3V]; exact succ_setVal_env_self (fr := fr1) (by rw [succ_setVal_env_size, hfrSz]; exact hvResNLt))
  · exact ⟨e.addr, len, encSz, e.block, 0, len, encSz, e,
      rfl, rfl, he, rfl, by omega, rfl, rfl, hencForm, by omega, hencLt,
      fun j hj => by simpa using hwr j hj⟩

/-! ## Section 3: Long-String Copy Loop (`bLoop`..`bLoopExit` on U + `nb7`..`nb9` on N) -/

private theorem dynStringLoad_loop {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {f : HFunc} {gN : FuncId} {b : Body}
    {entry0 : EntryLocate} {payTy : TypeId} {rt0 : RootInfo}
    {slot len encSz cRoot0 n0 : Nat} {e : HeapEntry} {s0 : InterpState} {G0 : W} {rest : List Frame}
    -- U block params
    {bidLong bidLoop bidLoopBody bidLoopExit bidRet : Nat}
    {bLoop bLoopBody bLoopExit : HBlock}
    {vSlot vLen vEncSz vPtr vI vWc2 vLt vLoc vSlotI vWord vOff1 vRem vLead vOff2 vDstOff vDstU vDstPtr vNext : Nat}
    {locTy : Fe.Sonatina.Ty} {wcU locU lbU duncU1 stwU : String}
    -- N block params
    {nb7 nb8 nb9 : Block} {vLenN vEncN vPtrN : Nat}
    {sid7_0 vI7 sid7_1 vIF7 sid7_2 vWc2N sid7_3 vLt7 : Nat}
    {plR0_7 : Fe.IR.Place} {md7 : ReadMode} {fI7 l7 r7 cnd7 : Fe.IR.Operand}
    {csW7 : String} {wcN : FuncId} {aW7 : Array Fe.IR.Operand} {eW7 : Array EffectArg} {t8 t9 : Successor}
    {sid8_0 vKey sid8_1 vWordN sid8_2 vI1 sid8_3 vIF1 sid8_4 v32a sid8_5 vOff1N sid8_6 vRemN
     sid8_7 vLbN sid8_8 vLbF sid8_9 v32b sid8_10 vI2 sid8_11 vIF2 sid8_12 v32c sid8_13 vOff2N
     sid8_14 vDstOffN sid8_15 vDstUN sid8_16 vDstPN sid8_17 vSwN sid8_18 v1N sid8_19 vI3
     sid8_20 vNxtN sid8_21 vNxtF sid8_22 sid8_23 vU8 : Nat}
    {plR0a plEnt plR0b plR0c plR0d plR0e : Fe.IR.Place}
    {md8a md8e md8b md8c md8d : ReadMode}
    {c32a c32b c32c c1 cu8 : SConst}
    {fI1 l8_1 r8_1 l8_2 r8_2 fLb fI2 l8_3 r8_3 l8_4 r8_4 l8_5 r8_5 fNxt svNxt : Fe.IR.Operand}
    {csLb csDu1 csOff2 csSw2 : String} {lbN duncN1 offN2 stwN : FuncId}
    {aLb aDu1 aO2 aSw2 : Array Fe.IR.Operand} {eLb eDu1 eO2 eSw2 : Array EffectArg} {t7b : Successor}
    {sid9_0 vU9 sid9_1 vUF9 : Nat} {cu9 : SConst} {fu9 : Fe.IR.Operand} {t3b : Successor}
    -- Static invariants
    (info : SolStringStorageInfo P b 0 payTy)
    (hslot : slot < 2 ^ 256) (hlen64 : len < 2 ^ 64)
    (hencEq : encSz = 32 + wordCount len * 32) (heLen : e.len = encSz)
    (hroots0 : b.roots[0]? = some rt0) (hrt0Slot : isRootSlot rt0 = true)
    (hent : b.entries.find? (·.collection == payTy) = some entry0)
    (hspE : entry0.space = some .storage) (hcod : entry0.codec = none)
    (hpinE : P.types[entry0.entryTy]?.map (·.pinned) = some none)
    (hcRootGe : n0 ≤ cRoot0) (hn0Sz : n0 ≤ s0.cells.size)
    (hnf : NoFlags b)
    -- U CFG
    (hbLoop : f.block? bidLoop = some bLoop)
    (hbLoopP : bLoop.phis = [⟨vI, .int 256, [(.imm 256 0, bidLong), (.var vNext, bidLoopBody)]⟩])
    (hbLoopB : bLoop.body =
      [⟨[(vWc2, .int 256)], .base (.call wcU [.var vLen])⟩,
       ⟨[(vLt, .int 1)], .base (.cmp .lt (.var vI) (.var vWc2))⟩])
    (hbLoopT : bLoop.term = .base (.br (.var vLt) bidLoopBody bidLoopExit))
    (hbidNe : bidLong ≠ bidLoopBody)
    (hndL : [vSlot, vLen, vEncSz, vPtr, vI, vWc2, vLt].Nodup)
    (hbBody : f.block? bidLoopBody = some bLoopBody) (hbBodyP : bLoopBody.phis = [])
    (hbBodyB : bLoopBody.body =
      [⟨[(vLoc, locTy)], .base (.call locU [.var vSlot, .var vSlot, .var vI])⟩,
       ⟨[(vSlotI, .int 256)], .extractConst (.var vLoc) 0⟩,
       ⟨[(vWord, .int 256)], .base (.evm .sload [.var vSlotI])⟩,
       ⟨[(vOff1, .int 256)], .base (.bin .mul (.var vI) (.imm 256 32))⟩,
       ⟨[(vRem, .int 256)], .base (.bin .sub (.var vLen) (.var vOff1))⟩,
       ⟨[(vLead, .int 256)], .base (.call lbU [.var vWord, .var vRem])⟩,
       ⟨[(vOff2, .int 256)], .base (.bin .mul (.var vI) (.imm 256 32))⟩,
       ⟨[(vDstOff, .int 256)], .base (.bin .add (.imm 256 32) (.var vOff2))⟩,
       ⟨[(vDstU, .int 256)], .base (.call duncU1 [.var vDstOff])⟩,
       ⟨[(vDstPtr, .int 256)], .base (.bin .add (.var vPtr) (.var vDstU))⟩,
       ⟨[], .base (.call stwU [.var vDstPtr, .var vLead])⟩,
       ⟨[(vNext, .int 256)], .base (.bin .add (.var vI) (.imm 256 1))⟩])
    (hbBodyT : bLoopBody.term = .base (.jump bidLoop))
    (hndB : [vSlot, vLen, vEncSz, vPtr, vI, vLoc, vSlotI, vWord, vOff1, vRem, vLead, vOff2, vDstOff, vDstU, vDstPtr, vNext].Nodup)
    (hbExit : f.block? bidLoopExit = some bLoopExit)
    (hbExitP : bLoopExit.phis = []) (hbExitB : bLoopExit.body = [])
    (hbExitT : bLoopExit.term = .base (.jump bidRet))
    -- N CFG
    (hnb7 : b.blocks[7]? = some nb7) (hnb8 : b.blocks[8]? = some nb8) (hnb9 : b.blocks[9]? = some nb9)
    (hp7 : nb7.params = #[]) (hp8 : nb8.params = #[]) (hp9 : nb9.params = #[])
    (hnb3Exists : ∃ nb3, b.blocks[3]? = some nb3 ∧ nb3.params = #[])
    (hss7 : nb7.statements.toList =
      [⟨sid7_0, .define vI7 (.load plR0_7 md7)⟩, ⟨sid7_1, .define vIF7 (.forward fI7)⟩,
       ⟨sid7_2, .define vWc2N (.call csW7 wcN aW7 eW7)⟩, ⟨sid7_3, .define vLt7 (.binary (.comp .lt) l7 r7)⟩])
    (htm7 : nb7.terminator = .branch cnd7 t8 t9)
    (hvI7Lt : vI7 < b.values.size) (hvIF7Lt : vIF7 < b.values.size)
    (hvWc2NLt : vWc2N < b.values.size) (hvLt7Lt : vLt7 < b.values.size)
    (hnd7 : [0, vLenN, vEncN, vPtrN, vI7, vIF7, vWc2N, vLt7].Nodup)
    (htuIF7 : isU256Val P b vIF7 = true)
    (hplR0_7 : plR0_7.base = .root 0 ∧ plR0_7.path = #[])
    (hfI7V : fI7.value = vI7) (haW7 : callArgsIs aW7 eW7 [vLenN] = true)
    (hl7V : l7.value = vIF7) (hr7V : r7.value = vWc2N) (hcnd7V : cnd7.value = vLt7)
    (ht8B : t8.block = 8) (ht8A : t8.args = #[]) (ht9B : t9.block = 9) (ht9A : t9.args = #[])
    (hss8 : nb8.statements.toList =
      [⟨sid8_0, .define vKey (.load plR0a md8a)⟩,
       ⟨sid8_1, .define vWordN (.load plEnt md8e)⟩,
       ⟨sid8_2, .define vI1 (.load plR0b md8b)⟩,
       ⟨sid8_3, .define vIF1 (.forward fI1)⟩,
       ⟨sid8_4, .define v32a (.const c32a)⟩,
       ⟨sid8_5, .define vOff1N (.binary (.mul .wrapping) l8_1 r8_1)⟩,
       ⟨sid8_6, .define vRemN (.binary (.sub .wrapping) l8_2 r8_2)⟩,
       ⟨sid8_7, .define vLbN (.call csLb lbN aLb eLb)⟩,
       ⟨sid8_8, .define vLbF (.forward fLb)⟩,
       ⟨sid8_9, .define v32b (.const c32b)⟩,
       ⟨sid8_10, .define vI2 (.load plR0c md8c)⟩,
       ⟨sid8_11, .define vIF2 (.forward fI2)⟩,
       ⟨sid8_12, .define v32c (.const c32c)⟩,
       ⟨sid8_13, .define vOff2N (.binary (.mul .wrapping) l8_3 r8_3)⟩,
       ⟨sid8_14, .define vDstOffN (.binary (.add .wrapping) l8_4 r8_4)⟩,
       ⟨sid8_15, .define vDstUN (.call csDu1 duncN1 aDu1 eDu1)⟩,
       ⟨sid8_16, .define vDstPN (.call csOff2 offN2 aO2 eO2)⟩,
       ⟨sid8_17, .define vSwN (.call csSw2 stwN aSw2 eSw2)⟩,
       ⟨sid8_18, .define v1N (.const c1)⟩,
       ⟨sid8_19, .define vI3 (.load plR0d md8d)⟩,
       ⟨sid8_20, .define vNxtN (.binary (.add .wrapping) l8_5 r8_5)⟩,
       ⟨sid8_21, .define vNxtF (.forward fNxt)⟩,
       ⟨sid8_22, .store plR0e svNxt⟩,
       ⟨sid8_23, .define vU8 (.const cu8)⟩])
    (htm8 : nb8.terminator = .goto t7b)
    (hvKeyLt : vKey < b.values.size) (hvWordNLt : vWordN < b.values.size)
    (hvI1Lt : vI1 < b.values.size) (hvIF1Lt : vIF1 < b.values.size)
    (hv32aLt : v32a < b.values.size) (hvOff1NLt : vOff1N < b.values.size)
    (hvRemNLt : vRemN < b.values.size) (hvLbNLt : vLbN < b.values.size)
    (hvLbFLt : vLbF < b.values.size) (hv32bLt : v32b < b.values.size)
    (hvI2Lt : vI2 < b.values.size) (hvIF2Lt : vIF2 < b.values.size)
    (hv32cLt : v32c < b.values.size) (hvOff2NLt : vOff2N < b.values.size)
    (hvDstOffNLt : vDstOffN < b.values.size) (hvDstUNLt : vDstUN < b.values.size)
    (hvDstPNLt : vDstPN < b.values.size) (hvSwNLt : vSwN < b.values.size)
    (hv1NLt : v1N < b.values.size) (hvI3Lt : vI3 < b.values.size)
    (hvNxtNLt : vNxtN < b.values.size) (hvNxtFLt : vNxtF < b.values.size)
    (hvU8Lt : vU8 < b.values.size)
    (hnd8 : [0, vLenN, vEncN, vPtrN, vKey, vWordN, vI1, vIF1, v32a, vOff1N, vRemN, vLbN, vLbF,
             v32b, vI2, vIF2, v32c, vOff2N, vDstOffN, vDstUN, vDstPN, vSwN, v1N, vI3, vNxtN, vNxtF, vU8].Nodup)
    (htuLenN : isU256Val P b vLenN = true)
    (htuIF1 : isU256Val P b vIF1 = true) (htu32b : isU256Val P b v32b = true)
    (htuIF2 : isU256Val P b vIF2 = true) (htuI3 : isU256Val P b vI3 = true)
    (hplR0a : plR0a.base = .root 0 ∧ plR0a.path = #[])
    (hplEntB : plEnt.base = .capabilityTarget 0) (hplEntP : plEnt.path.toList = [.field 0, .entry vKey])
    (hplEntTy : isIntTy P plEnt.ty 256 false = true)
    (hplR0b : plR0b.base = .root 0 ∧ plR0b.path = #[]) (hfI1V : fI1.value = vI1)
    (hc32a : sconstInt? P c32a = some 32) (hl81V : l8_1.value = vIF1) (hr81V : r8_1.value = v32a)
    (hl82V : l8_2.value = vLenN) (hr82V : r8_2.value = vOff1N)
    (haLb : callArgsIs aLb eLb [vWordN, vRemN] = true) (hfLbV : fLb.value = vLbN)
    (hc32b : sconstInt? P c32b = some 32) (hplR0c : plR0c.base = .root 0 ∧ plR0c.path = #[])
    (hfI2V : fI2.value = vI2) (hc32c : sconstInt? P c32c = some 32)
    (hl83V : l8_3.value = vIF2) (hr83V : r8_3.value = v32c)
    (hl84V : l8_4.value = v32b) (hr84V : r8_4.value = vOff2N)
    (haDu1 : callArgsIs aDu1 eDu1 [vDstOffN] = true)
    (hoff2Ok : isPtrOffsetBytesN P offN2 = true) (haO2 : callArgsIs aO2 eO2 [vPtrN, vDstUN] = true)
    (haSw2 : callArgsIs aSw2 eSw2 [vDstPN, vLbF] = true)
    (hc1 : sconstInt? P c1 = some 1) (hplR0d : plR0d.base = .root 0 ∧ plR0d.path = #[])
    (hl85V : l8_5.value = vI3) (hr85V : r8_5.value = v1N) (hfNxtV : fNxt.value = vNxtN)
    (hplR0e : plR0e.base = .root 0 ∧ plR0e.path = #[]) (hsvNxtV : svNxt.value = vNxtF)
    (hcu8 : sconstUnitIs cu8 = true) (ht7bB : t7b.block = 7) (ht7bA : t7b.args = #[])
    (hss9 : nb9.statements.toList = [⟨sid9_0, .define vU9 (.const cu9)⟩, ⟨sid9_1, .define vUF9 (.forward fu9)⟩])
    (htm9 : nb9.terminator = .goto t3b)
    (hvU9Lt : vU9 < b.values.size) (hvUF9Lt : vUF9 < b.values.size)
    (hnd9 : [vLenN, vEncN, vPtrN, vU9, vUF9].Nodup)
    (hcu9 : sconstUnitIs cu9 = true) (hfu9V : fu9.value = vU9)
    (ht3bB : t3b.block = 3) (ht3bA : t3b.args = #[])
    -- Callees
    (hwcOk : wordCountOk P S.module wcU wcN = true)
    (hlocOk : payloadLocateOk P S.module locU entry0.locate = true)
    (hlbOk : leadingBytesOk P S.module lbU lbN = true)
    (hdunc1Ok : Fe.Link2.downcastUncheckedOk P S.module duncU1 duncN1 = true)
    (hstwOk : abiStoreWordOk P S.module stwU stwN = true) :
    ∀ (rem i : Nat) (G : W) (s : InterpState) (w : World) (st : Fe.Sonatina.H.State) (o : FOut)
      (env : HEnv) (prev : Nat) (fr : Frame),
      i + rem = wordCount len →
      (prev = bidLong ∧ i = 0 ∨ prev = bidLoopBody ∧ evalOp env (.var vNext) = some (.int 256 i)) →
      evalOp env (.var vSlot) = some (.int 256 slot) →
      evalOp env (.var vLen) = some (.int 256 len) →
      evalOp env (.var vEncSz) = some (.int 256 encSz) →
      evalOp env (.var vPtr) = some (.ptr e.block 0) →
      StRel G s w st → e ∈ G.heap →
      G0 ≤ G → G.spent = G0.spent →
      (∀ obj ∈ G.objs, obj.cell ≠ cRoot0) →
      (∀ j < 32 + i * 32, Written G e.block j) →
      Fe.Sem.bytesNat (w.memory.readWithPadding e.addr 32) = len →
      CellsKeep n0 s0 s G0 G →
      s.cells[cRoot0]? = some (some (.int i)) →
      fr.func = gN → fr.body = b → fr.block = 7 → fr.stmt = 0 → fr.work = [] →
      fr.pending = none → fr.env.size = b.values.size →
      fr.roots[0]? = some (some (.cell cRoot0 [])) →
      fr.sessions = #[] → fr.borrows = #[] →
      fr.env[0]? = some (some (.ref (.host .storage slot none))) →
      fr.env[vLenN]? = some (some (.int len)) →
      fr.env[vEncN]? = some (some (.int encSz)) →
      fr.env[vPtrN]? = some (some (.ptr e.addr)) →
      ExecBlocks S I f env (some prev) bidLoop st o →
      ∃ (G' : W) (s' : InterpState) (w' : World) (st' : Fe.Sonatina.H.State)
        (env' : HEnv) (fr' : Frame),
        G ≤ G' ∧ G'.spent = G.spent ∧
        StRel G' s' w' st' ∧ e ∈ G'.heap ∧
        CellsKeep n0 s0 s' G0 G' ∧
        (∀ j < encSz, Written G' e.block j) ∧
        Fe.Sem.bytesNat (w'.memory.readWithPadding e.addr 32) = len ∧
        evalOp env' (.var vLen) = some (.int 256 len) ∧
        evalOp env' (.var vPtr) = some (.ptr e.block 0) ∧
        evalOp env' (.var vEncSz) = some (.int 256 encSz) ∧
        ExecBlocks S I f env' (some bidLoopExit) bidRet st' o ∧
        Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧
        fr'.body = b ∧ fr'.block = 3 ∧ fr'.stmt = 0 ∧ fr'.work = [] ∧
        fr'.pending = none ∧ fr'.env.size = b.values.size ∧
        fr'.sessions = #[] ∧ fr'.borrows = #[] ∧
        fr'.env[vLenN]? = some (some (.int len)) ∧
        fr'.env[vEncN]? = some (some (.int encSz)) ∧
        fr'.env[vPtrN]? = some (some (.ptr e.addr)) := by
  intro rem
  induction rem with
  | zero =>
    intro i G s w st o env prev fr hrem hprev hEvSl hEvLen hEvEnc hEvPtr
      hrel he hG0 hsp hnoObj hwr hlenWord hck hcR0
      hfrF hfrB hfrBlk hfrSt hfrW hfrPend hfrSz hfrR0 hfrSess hfrBor
      hfr0 hfrLen hfrEnc hfrPtr hblks
    have hiEq : i = wordCount len := by omega
    subst hiEq
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndL hnd7 hnd9
    -- U: phi -> word_count -> lt false -> bLoopExit -> jump bidRet
    obtain ⟨boL, hbmL, hresL⟩ := hblocks_step_phi1_2 (val := .int 256 (wordCount len)) (hrun := hblks) hbLoop hbLoopP (by
      rcases hprev with ⟨rfl, hi0⟩ | ⟨rfl, hEvN⟩
      · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp, ← hi0]
      · simp only [beq_eq_false_iff_ne.mpr hbidNe.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          Option.bind_some, hEvN])
    rw [hbLoopB] at hbmL
    obtain ⟨oWc, hcWc, hbmL2⟩ := hbody_call_out_ds (vs := [.int 256 len]) hbmL (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne (Ne.symm hndL.2.1.2.2.1),
        show env[vLen]? = some (.int 256 len) from hEvLen, pure_bind]; rfl)
    have ⟨hoWc, _, _⟩ := wordCount_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := []) hwcOk (by omega) hcWc
    subst hoWc
    obtain ⟨envL1, hbvL1, hbmL3⟩ := hbmL2
    have henvL1 := bindVals_one_eq hbvL1; subst henvL1
    obtain ⟨envL2, hbvL2, hbmL4⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st) hbmL3 (by
      simp only [stepInst, evalOp, env_get_ne (Ne.symm hndL.2.2.2.2.1.1), Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, Nat.lt_irrefl, decide_false, ↓reduceIte]; rfl)
    have henvL2 := bindVals_one_eq hbvL2; subst henvL2
    have hboL := hbody_nil_eq hbmL4; subst hboL
    dsimp only at hresL
    have hblksEx := hblocks_br_next_ds (cond := false) hbLoopT (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hresL
    simp only [Bool.false_eq_true, ↓reduceIte] at hblksEx
    obtain ⟨boEx, hbmEx, hresEx⟩ := hblocks_step_body hbExit hbExitP hblksEx
    rw [hbExitB] at hbmEx; have hboEx := hbody_nil_eq hbmEx; subst hboEx
    dsimp only at hresEx
    have hblksRet := hblocks_jump_next_ds hbExitT hresEx
    -- N: nb7 (lt false) -> nb9 -> goto nb3
    have hSt7 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid7_0, .define vI7 (.load plR0_7 md7)⟩, ⟨sid7_1, .define vIF7 (.forward fI7)⟩,
          ⟨sid7_2, .define vWc2N (.call csW7 wcN aW7 eW7)⟩, ⟨sid7_3, .define vLt7 (.binary (.comp .lt) l7 r7)⟩][k]? = some st_k) →
        nb7.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss7]; exact hk
    have hplR0_7Eq : plR0_7 = ⟨.root 0, #[], plR0_7.ty⟩ := by cases plR0_7; simp at hplR0_7; simp [hplR0_7.1, hplR0_7.2]
    have hN7_0 : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
        ⟨(fr.setVal vI7 (.int (wordCount len))).succ :: rest⟩ s w :=
      steps_load_root0 ⟨hfrB ▸ hnf, by rw [hfrB, hfrBlk]; exact hnb7,
        by rw [hfrSt, ← hplR0_7Eq]; exact hSt7 0 _ rfl, hfrW⟩
        (by rw [hfrB]; exact hroots0) hfrR0 hcR0 (by rw [hfrSz]; exact hvI7Lt)
    let fr7_1 := (fr.setVal vI7 (.int (wordCount len))).succ
    have hN7_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr7_1) (rest := rest) (s := s) (w := w)
      ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
       by show nb7.statements[fr.stmt + 1]? = _; rw [hfrSt]; exact hSt7 1 _ rfl, rfl⟩
      (by rw [hfI7V]; exact succ_setVal_env_self (fr := fr) (by rw [hfrSz]; exact hvI7Lt))
      (by rw [succ_setVal_env_size, hfrSz]; exact hvIF7Lt)
    let fr7_2 := (fr7_1.setVal vIF7 (.int (wordCount len))).succ
    obtain ⟨heW7, hmaW7⟩ := mapM_args_1_ds (fr := fr7_2) haW7 (by
      rw [succ_setVal_env_ne hnd7.2.1.2.2.2.1, succ_setVal_env_ne hnd7.2.1.2.2.1]; exact hfrLen)
    subst heW7
    have hwcB : (bodyOf P wcN).isSome = true := by
      cases h : bodyOf P wcN with | none => unfold wordCountOk at hwcOk; simp [h] at hwcOk | some _ => rfl
    have hWcRet := (wordCount_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := { fr7_2 with work := [], pending := some ⟨.define vWc2N, #[]⟩ } :: rest)
      hwcOk (by omega) hcWc).2.2
    have hN7_2 : Steps P (specHost regionLen creations) I ⟨fr7_2 :: rest⟩ s w
        ⟨(fr7_2.setVal vWc2N (.int (wordCount len))).succ :: rest⟩ s w :=
      steps_call_body_define
        ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
         by show nb7.statements[fr.stmt + 1 + 1]? = _; rw [hfrSt]; exact hSt7 2 _ rfl, rfl⟩
        hmaW7 hwcB (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvWc2NLt) hfrPend hWcRet
    let fr7_3 := (fr7_2.setVal vWc2N (.int (wordCount len))).succ
    have hN7_3 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr7_3) (rest := rest) (s := s) (w := w)
      ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
       by show nb7.statements[fr.stmt + 1 + 1 + 1]? = _; rw [hfrSt]; exact hSt7 3 _ rfl, rfl⟩
      (by rw [hl7V, succ_setVal_env_ne hnd7.2.2.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr7_1) (by rw [succ_setVal_env_size, hfrSz]; exact hvIF7Lt))
      (by rw [hr7V]; exact succ_setVal_env_self (fr := fr7_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvWc2NLt))
      (by show isU256Val P fr.body l7.value = true; rw [hfrB, hl7V]; exact htuIF7)
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt7Lt)
    have hcmpF : Fe.Sem.IntTy.compare .lt ((wordCount len : Nat) : Int) ((wordCount len : Nat) : Int) = false := by
      simp [Fe.Sem.IntTy.compare]
    rw [hcmpF] at hN7_3
    let fr7_4 := (fr7_3.setVal vLt7 (.bool false)).succ
    have hSt7End : nb7.statements[4]? = none := by rw [← Array.getElem?_toList, hss7]; rfl
    have hBr9 : StepTo P (specHost regionLen creations) I ⟨fr7_4 :: rest⟩ s w
        ⟨{ fr7_4 with block := 9, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr7_4) (blk := nb7) (tgtBlk := nb9) (cnd := cnd7) (tT := t8) (tF := t9) (cond := false)
        (rest := rest) (s := s) (w := w)
        (hfrB ▸ hnf) (by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7)
        (by show nb7.statements[fr.stmt + 1 + 1 + 1 + 1]? = none; rw [hfrSt]; exact hSt7End) rfl htm7
        (by rw [hcnd7V]; exact succ_setVal_env_self (fr := fr7_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt7Lt))
        (by show fr.body.blocks[t9.block]? = some nb9; rw [hfrB, ht9B]; exact hnb9) hp9 (by simp [ht9A])
      simpa [ht9B] using h
    let fr9_0_raw : Frame := { fr7_4 with block := 9, stmt := 0, work := [] }
    obtain ⟨fr9_0, hfr9_0Eq, _, h90B, h90Blk, h90St, h90W, h90Pend, _, h90Sz, h90Env, h90Sess, h90Bor, _⟩ :=
      frame_seal_ds (fr := fr9_0_raw) (f := gN) (b := b) (blk := 9) (st := 0) (rs := fr9_0_raw.roots) (n := b.values.size)
        hfrF hfrB rfl rfl rfl hfrPend rfl (by simp [fr9_0_raw, fr7_4, fr7_3, fr7_2, fr7_1, hfrSz])
    have h90_len : fr9_0.env[vLenN]? = some (some (.int len)) := by
      rw [h90Env, succ_setVal_env_ne hnd7.2.1.2.2.2.2.2, succ_setVal_env_ne hnd7.2.1.2.2.2.2.1,
        succ_setVal_env_ne hnd7.2.1.2.2.2.1, succ_setVal_env_ne hnd7.2.1.2.2.1]; exact hfrLen
    have h90_enc : fr9_0.env[vEncN]? = some (some (.int encSz)) := by
      rw [h90Env, succ_setVal_env_ne hnd7.2.2.1.2.2.2.2, succ_setVal_env_ne hnd7.2.2.1.2.2.2.1,
        succ_setVal_env_ne hnd7.2.2.1.2.2.1, succ_setVal_env_ne hnd7.2.2.1.2.1]; exact hfrEnc
    have h90_ptr : fr9_0.env[vPtrN]? = some (some (.ptr e.addr)) := by
      rw [h90Env, succ_setVal_env_ne hnd7.2.2.2.1.2.2.2, succ_setVal_env_ne hnd7.2.2.2.1.2.2.1,
        succ_setVal_env_ne hnd7.2.2.2.1.2.1, succ_setVal_env_ne hnd7.2.2.2.1.1]; exact hfrPtr
    have hN9_0 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr9_0) (rest := rest) (s := s) (w := w)
      ⟨h90B ▸ hnf, by rw [h90B, h90Blk]; exact hnb9, by rw [h90St, ← Array.getElem?_toList, hss9]; rfl, h90W⟩
      hcu9 (by rw [h90Sz]; exact hvU9Lt)
    let fr9_1 := (fr9_0.setVal vU9 unitValue).succ
    have hN9_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr9_1) (rest := rest) (s := s) (w := w)
      ⟨h90B ▸ hnf, by show fr9_0.body.blocks[fr9_0.block]? = _; rw [h90B, h90Blk]; exact hnb9,
       by show nb9.statements[fr9_0.stmt + 1]? = _; rw [h90St, ← Array.getElem?_toList, hss9]; rfl, rfl⟩
      (by rw [hfu9V]; exact succ_setVal_env_self (fr := fr9_0) (by rw [h90Sz]; exact hvU9Lt))
      (by rw [succ_setVal_env_size, h90Sz]; exact hvUF9Lt)
    let fr9_2 := (fr9_1.setVal vUF9 unitValue).succ
    obtain ⟨nb3, hnb3, hp3⟩ := hnb3Exists
    have hG3 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr9_2) (blk := nb9) (tgtBlk := nb3) (tgt := t3b)
      (rest := rest) (s := s) (w := w)
      (h90B ▸ hnf) (by show fr9_0.body.blocks[fr9_0.block]? = _; rw [h90B, h90Blk]; exact hnb9)
      (by show nb9.statements[fr9_0.stmt + 1 + 1]? = none; rw [h90St, ← Array.getElem?_toList, hss9]; rfl) rfl htm9
      (by show fr9_0.body.blocks[t3b.block]? = some nb3; rw [h90B, ht3bB]; exact hnb3) hp3 ht3bA
    let fr3 : Frame := { fr9_2 with block := t3b.block, stmt := 0, work := [] }
    have hSteps : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr3 :: rest⟩ s w := by
      have h7to9 : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr9_0 :: rest⟩ s w := by
        rw [← hfr9_0Eq]; exact hN7_0.trans (.step hN7_1 (hN7_2.trans (.step hN7_3 (.single hBr9))))
      exact h7to9.trans (.step hN9_0 (.step hN9_1 (.single hG3)))
    refine ⟨G, s, w, st, (((env.insert vI (.int 256 (wordCount len))).insert vWc2 (.int 256 (wordCount len))).insert vLt (.int 1 0)), fr3,
      W.le_refl G, rfl, hrel, he, hck, by rw [hencEq]; exact hwr, hlenWord,
      by simp only [evalOp, env_get_ne (Ne.symm hndL.2.1.2.2.2.2), env_get_ne (Ne.symm hndL.2.1.2.2.2.1), env_get_ne (Ne.symm hndL.2.1.2.2.1)]; exact hEvLen,
      by simp only [evalOp, env_get_ne (Ne.symm hndL.2.2.2.1.2.2), env_get_ne (Ne.symm hndL.2.2.2.1.2.1), env_get_ne (Ne.symm hndL.2.2.2.1.1)]; exact hEvPtr,
      by simp only [evalOp, env_get_ne (Ne.symm hndL.2.2.1.2.2.2), env_get_ne (Ne.symm hndL.2.2.1.2.2.1), env_get_ne (Ne.symm hndL.2.2.1.2.1)]; exact hEvEnc,
      hblksRet, hSteps,
      by simp only [fr3, fr9_2, fr9_1, Frame.setVal, Frame.succ, h90B],
      ht3bB, rfl, rfl, h90Pend,
      by simp only [fr3, fr9_2, fr9_1, Frame.setVal, Frame.succ, Array.size_setIfInBounds, h90Sz],
      by simp only [fr3, fr9_2, fr9_1, Frame.setVal, Frame.succ, h90Sess, fr9_0_raw, fr7_4, fr7_3, fr7_2, fr7_1, hfrSess],
      by simp only [fr3, fr9_2, fr9_1, Frame.setVal, Frame.succ, h90Bor, fr9_0_raw, fr7_4, fr7_3, fr7_2, fr7_1, hfrBor],
      by rw [succ_setVal_env_ne hnd9.1.2.2.2, succ_setVal_env_ne hnd9.1.2.2.1]; exact h90_len,
      by rw [succ_setVal_env_ne hnd9.2.1.2.2, succ_setVal_env_ne hnd9.2.1.2.1]; exact h90_enc,
      by rw [succ_setVal_env_ne hnd9.2.2.1.2, succ_setVal_env_ne hnd9.2.2.1.1]; exact h90_ptr⟩
  | succ rem' ih =>
    intro i G s w st o env prev fr hrem hprev hEvSl hEvLen hEvEnc hEvPtr
      hrel he hG0 hsp hnoObj hwr hlenWord hck hcR0
      hfrF hfrB hfrBlk hfrSt hfrW hfrPend hfrSz hfrR0 hfrSess hfrBor
      hfr0 hfrLen hfrEnc hfrPtr hblks
    have hiLtWc : i < wordCount len := by omega
    have hwcLt : wordCount len < 2 ^ 64 := by unfold wordCount; omega
    have hiLt64 : i < 2 ^ 64 := by omega
    have hi32Lt : i * 32 < len := by unfold wordCount at hiLtWc; omega
    have hi32LeLen : i * 32 ≤ len := Nat.le_of_lt hi32Lt
    have hlen256 : len < 2 ^ 256 := by omega
    have hi32_256 : i * 32 < 2 ^ 256 := by omega
    have hi1_256 : i + 1 < 2 ^ 256 := by omega
    have hremPos : len - i * 32 < 2 ^ 256 := by omega
    have hdstOffLt : 32 + i * 32 < 2 ^ 256 := by omega
    have hdstFit : 32 + i * 32 + 32 ≤ e.len := by rw [heLen, hencEq]; omega
    have hnd8_orig := hnd8
    have hndB_orig := hndB
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hndL hndB hnd7 hnd8
    -- U: phi -> word_count -> lt true -> bLoopBody -> jump bidLoop
    obtain ⟨boL, hbmL, hresL⟩ := hblocks_step_phi1_2 (val := .int 256 i) (hrun := hblks) hbLoop hbLoopP (by
      rcases hprev with ⟨rfl, hi0⟩ | ⟨rfl, hEvN⟩
      · simp only [beq_self_eq_true, ↓reduceIte, Option.bind_some, evalOp, hi0]
      · simp only [beq_eq_false_iff_ne.mpr hbidNe.symm, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          Option.bind_some, hEvN])
    rw [hbLoopB] at hbmL
    obtain ⟨oWc, hcWc, hbmL2⟩ := hbody_call_out_ds (vs := [.int 256 len]) hbmL (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne (Ne.symm hndL.2.1.2.2.1),
        show env[vLen]? = some (.int 256 len) from hEvLen, pure_bind]; rfl)
    have ⟨hoWc, _, _⟩ := wordCount_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := []) hwcOk (by omega) hcWc
    subst hoWc
    obtain ⟨envL1, hbvL1, hbmL3⟩ := hbmL2
    have henvL1 := bindVals_one_eq hbvL1; subst henvL1
    obtain ⟨envL2, hbvL2, hbmL4⟩ := hbody_step_ok_ds (vals := [.int 1 1]) (st1 := st) hbmL3 (by
      simp only [stepInst, evalOp, env_get_ne (Ne.symm hndL.2.2.2.2.1.1), Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, beq_self_eq_true, ↓reduceIte,
        decide_eq_true_eq, hiLtWc])
    have henvL2 := bindVals_one_eq hbvL2; subst henvL2
    have hboL := hbody_nil_eq hbmL4; subst hboL
    dsimp only at hresL
    have hblksB := hblocks_br_next_ds (cond := true) hbLoopT (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, ↓reduceIte]) hresL
    simp only [↓reduceIte] at hblksB
    obtain ⟨boB, hbmB, hresB⟩ := hblocks_step_body hbBody hbBodyP hblksB
    rw [hbBodyB] at hbmB
    let envB0 : HEnv := ((env.insert vI (.int 256 i)).insert vWc2 (.int 256 (wordCount len))).insert vLt (.int 1 1)
    have hEvB0_slot : evalOp envB0 (.var vSlot) = some (.int 256 slot) := by
      simp only [envB0, evalOp, env_get_ne (Ne.symm hndL.1.2.2.2.2.2), env_get_ne (Ne.symm hndL.1.2.2.2.2.1),
        env_get_ne (Ne.symm hndL.1.2.2.2.1)]; exact hEvSl
    have hEvB0_len : evalOp envB0 (.var vLen) = some (.int 256 len) := by
      simp only [envB0, evalOp, env_get_ne (Ne.symm hndL.2.1.2.2.2.2), env_get_ne (Ne.symm hndL.2.1.2.2.2.1),
        env_get_ne (Ne.symm hndL.2.1.2.2.1)]; exact hEvLen
    have hEvB0_enc : evalOp envB0 (.var vEncSz) = some (.int 256 encSz) := by
      simp only [envB0, evalOp, env_get_ne (Ne.symm hndL.2.2.1.2.2.2), env_get_ne (Ne.symm hndL.2.2.1.2.2.1),
        env_get_ne (Ne.symm hndL.2.2.1.2.1)]; exact hEvEnc
    have hEvB0_ptr : evalOp envB0 (.var vPtr) = some (.ptr e.block 0) := by
      simp only [envB0, evalOp, env_get_ne (Ne.symm hndL.2.2.2.1.2.2), env_get_ne (Ne.symm hndL.2.2.2.1.2.1),
        env_get_ne (Ne.symm hndL.2.2.2.1.1)]; exact hEvPtr
    have hEvB0_i : evalOp envB0 (.var vI) = some (.int 256 i) := by
      simp only [envB0, evalOp, env_get_ne (Ne.symm hndL.2.2.2.2.1.2), env_get_ne (Ne.symm hndL.2.2.2.2.1.1),
        Std.TreeMap.getElem?_insert_self]
    -- Body step 1: Payload::locate
    let dataSlot := fromByteArrayBigEndian (KEC (Fe.Sem.natBytes slot 32)) % 2 ^ 256
    let locSlot := (dataSlot + i) % 2 ^ 256
    obtain ⟨oLoc, hcLoc, hbmB2⟩ := hbody_call_out_ds (vs := [.int 256 slot, .int 256 slot, .int 256 i]) hbmB (by
      show ([Fe.Sonatina.Operand.var vSlot, Fe.Sonatina.Operand.var vSlot, Fe.Sonatina.Operand.var vI].mapM (evalOp envB0)) = _
      simp only [List.mapM_cons, List.mapM_nil, evalOp, show envB0[vSlot]? = some (.int 256 slot) from hEvB0_slot,
        show envB0[vI]? = some (.int 256 i) from hEvB0_i, pure_bind]; rfl)
    have ⟨hoLoc, _⟩ := payloadLocate_sound (regionLen := regionLen) (creations := creations) (I := I)
      (G := {}) (s := s) (w := w) (rest := []) hlocOk hslot (by omega) hcLoc
    subst hoLoc
    obtain ⟨envB1, hbvB1, hbmB3⟩ := hbmB2
    have henvB1 := bindVals_one_eq hbvB1; subst henvB1
    -- Body step 2: extractConst vLoc 0 -> locSlot
    obtain ⟨envB2, hbvB2, hbmB4⟩ := hbody_step_ok_ds (vals := [.int 256 locSlot]) (st1 := st) hbmB3 (by
      simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, List.getElem?_cons_zero]; rfl)
    have henvB2 := bindVals_one_eq hbvB2; subst henvB2
    -- Body step 3: evm_sload vSlotI -> word
    let word := (slotWord I w.accounts (UInt256.ofNat locSlot)).toNat
    have hwordLt : word < 2 ^ 256 := (slotWord I w.accounts (UInt256.ofNat locSlot)).val.isLt
    have hslEq : (slotWord I st.world.accounts (UInt256.ofNat locSlot)).toNat = word := by
      simp only [word, hrel.world.1]
    obtain ⟨envB3, hbvB3, hbmB5⟩ := hbody_step_ok_ds (vals := [.int 256 word]) (st1 := st) hbmB4 (by
      rw [← hslEq]; exact stepInst_sload (by simp only [Std.TreeMap.getElem?_insert_self]))
    have henvB3 := bindVals_one_eq hbvB3; subst henvB3
    -- Body step 4: i * 32
    have hmul32 : (((((i : Nat) : Int) * ((32 : Nat) : Int)) % (2 ^ 256 : Int)).toNat) = i * 32 :=
      wrap_mul_lt (by omega)
    obtain ⟨envB4, hbvB4, hbmB6⟩ := hbody_step_ok_ds (vals := [.int 256 (i * 32)]) (st1 := st) hbmB5 (by
      show stepInst S.ctx I (((envB0.insert vLoc _).insert vSlotI _).insert vWord _) st _ = _
      simp only [stepInst, evalOp, env_get_ne (Ne.symm hndB.2.2.2.2.1.2.2.1),
        env_get_ne (Ne.symm hndB.2.2.2.2.1.2.1), env_get_ne (Ne.symm hndB.2.2.2.2.1.1),
        show envB0[vI]? = some (.int 256 i) from hEvB0_i,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hmul32, ↓reduceIte]; rfl)
    have henvB4 := bindVals_one_eq hbvB4; subst henvB4
    -- Body step 5: len - i*32
    have hsubRem : (((((len : Nat) : Int) - ((i * 32 : Nat) : Int)) % (2 ^ 256 : Int)).toNat) = len - i * 32 :=
      wrap_sub_lt (by omega) (by omega)
    obtain ⟨envB5, hbvB5, hbmB7⟩ := hbody_step_ok_ds (vals := [.int 256 (len - i * 32)]) (st1 := st) hbmB6 (by
      show stepInst S.ctx I ((((envB0.insert vLoc _).insert vSlotI _).insert vWord _).insert vOff1 _) st _ = _
      simp only [stepInst, evalOp, env_get_ne (Ne.symm hndB.2.1.2.2.2.2.2.2.1),
        env_get_ne (Ne.symm hndB.2.1.2.2.2.2.2.1), env_get_ne (Ne.symm hndB.2.1.2.2.2.2.1),
        env_get_ne (Ne.symm hndB.2.1.2.2.2.1), show envB0[vLen]? = some (.int 256 len) from hEvB0_len,
        Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
        Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval,
        Fe.Sonatina.wrap, hsubRem, ↓reduceIte]; rfl)
    have henvB5 := bindVals_one_eq hbvB5; subst henvB5
    -- Body step 6: leading_bytes(word, len - i*32)
    let lead := solStringLeadingBytes word (len - i * 32)
    obtain ⟨oLb, hcLb, hbmB8⟩ := hbody_call_out_ds (vs := [.int 256 word, .int 256 (len - i * 32)]) hbmB7 (by
      show ([Fe.Sonatina.Operand.var vWord, Fe.Sonatina.Operand.var vRem].mapM
        (evalOp (((((envB0.insert vLoc _).insert vSlotI _).insert vWord _).insert vOff1 _).insert vRem _))) = _
      simp only [List.mapM_cons, List.mapM_nil, evalOp, env_get_ne (Ne.symm hndB.2.2.2.2.2.2.2.1.2.1),
        env_get_ne (Ne.symm hndB.2.2.2.2.2.2.2.1.1), Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
    have ⟨hoLb, hleadLt, _⟩ := leadingBytes_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := []) hlbOk hwordLt hremPos hcLb
    subst hoLb
    obtain ⟨envB6, hbvB6, hbmB9⟩ := hbmB8
    have henvB6 := bindVals_one_eq hbvB6; subst henvB6
    let envB6s : HEnv := ((((((envB0.insert vLoc (.agg [.int 256 locSlot, .int 256 0])).insert vSlotI (.int 256 locSlot)).insert
      vWord (.int 256 word)).insert vOff1 (.int 256 (i * 32))).insert vRem (.int 256 (len - i * 32))).insert vLead (.int 256 lead))
    have hEvB6_i : envB6s[vI]? = some (.int 256 i) := by
      simp only [envB6s, env_get_ne (Ne.symm hndB.2.2.2.2.1.2.2.2.2.2.1), env_get_ne (Ne.symm hndB.2.2.2.2.1.2.2.2.2.1),
        env_get_ne (Ne.symm hndB.2.2.2.2.1.2.2.2.1), env_get_ne (Ne.symm hndB.2.2.2.2.1.2.2.1),
        env_get_ne (Ne.symm hndB.2.2.2.2.1.2.1), env_get_ne (Ne.symm hndB.2.2.2.2.1.1)]; exact hEvB0_i
    have hEvB6_ptr : envB6s[vPtr]? = some (.ptr e.block 0) := by
      simp only [envB6s, env_get_ne (Ne.symm hndB.2.2.2.1.2.2.2.2.2.2.1), env_get_ne (Ne.symm hndB.2.2.2.1.2.2.2.2.2.1),
        env_get_ne (Ne.symm hndB.2.2.2.1.2.2.2.2.1), env_get_ne (Ne.symm hndB.2.2.2.1.2.2.2.1),
        env_get_ne (Ne.symm hndB.2.2.2.1.2.2.1), env_get_ne (Ne.symm hndB.2.2.2.1.2.1)]; exact hEvB0_ptr
    -- Body step 7: vOff2 = i * 32
    obtain ⟨envB7, hbvB7, hbmB10⟩ := hbody_step_ok_ds (vals := [.int 256 (i * 32)]) (st1 := st) hbmB9 (by
      show stepInst S.ctx I envB6s st _ = _
      simp only [stepInst, evalOp, hEvB6_i, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
        Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval,
        Fe.Sonatina.wrap, hmul32, ↓reduceIte]; rfl)
    have henvB7 := bindVals_one_eq hbvB7; subst henvB7
    -- Body step 8: vDstOff = 32 + i * 32
    have hadd32 : (((((32 : Nat) : Int) + ((i * 32 : Nat) : Int)) % (2 ^ 256 : Int)).toNat) = 32 + i * 32 :=
      wrap_add_lt (by omega)
    obtain ⟨envB8, hbvB8, hbmB11⟩ := hbody_step_ok_ds (vals := [.int 256 (32 + i * 32)]) (st1 := st) hbmB10 (by
      simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar,
        Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits,
        Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hadd32, ↓reduceIte]; rfl)
    have henvB8 := bindVals_one_eq hbvB8; subst henvB8
    -- Body step 9: downcast_unchecked(32 + i*32)
    obtain ⟨oDu1, hcDu1, hbmB12⟩ := hbody_call_out_ds (vs := [.int 256 (32 + i * 32)]) hbmB11 (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
    have ⟨hoDu1, _⟩ := Fe.Link2.downcastUnchecked_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := []) hdunc1Ok hdstOffLt hcDu1
    subst hoDu1
    obtain ⟨envB9, hbvB9, hbmB13⟩ := hbmB12
    have henvB9 := bindVals_one_eq hbvB9; subst henvB9
    -- Body step 10: vDstPtr = vPtr + vDstU -> .ptr e.block (32 + i*32)
    have hadd0 : (0 + (32 + i * 32)) % 2 ^ 256 = 32 + i * 32 := by omega
    obtain ⟨envB10, hbvB10, hbmB14⟩ := hbody_step_ok_ds (vals := [.ptr e.block (32 + i * 32)]) (st1 := st) hbmB13 (by
      show stepInst S.ctx I (((envB6s.insert vOff2 _).insert vDstOff _).insert vDstU _) st _ = _
      simp only [stepInst, evalOp, env_get_ne (Ne.symm hndB.2.2.2.1.2.2.2.2.2.2.2.2.2.1),
        env_get_ne (Ne.symm hndB.2.2.2.1.2.2.2.2.2.2.2.2.1), env_get_ne (Ne.symm hndB.2.2.2.1.2.2.2.2.2.2.2.1),
        hEvB6_ptr, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
        Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.ptrBin, hadd0,
        Option.getD_some, ↓reduceIte]; rfl)
    have henvB10 := bindVals_one_eq hbvB10; subst henvB10
    -- Body step 11: store_word(vDstPtr, vLead)
    obtain ⟨oSw, hcSw, hbmB15⟩ := hbody_call_out_ds (vs := [.ptr e.block (32 + i * 32), .int 256 lead]) hbmB14 (by
      show ([Fe.Sonatina.Operand.var vDstPtr, Fe.Sonatina.Operand.var vLead].mapM
        (evalOp ((((envB6s.insert vOff2 _).insert vDstOff _).insert vDstU _).insert vDstPtr _))) = _
      simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self,
        env_get_ne (Ne.symm hndB.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1), env_get_ne (Ne.symm hndB.2.2.2.2.2.2.2.2.2.2.1.2.2.1),
        env_get_ne (Ne.symm hndB.2.2.2.2.2.2.2.2.2.2.1.2.1), env_get_ne (Ne.symm hndB.2.2.2.2.2.2.2.2.2.2.1.1),
        envB6s, pure_bind]; rfl)
    have hswRes := abiStoreWord_sound (regionLen := regionLen) (creations := creations) (I := I)
      (e := e) (b := e.block) (off := 32 + i * 32) (val := lead) (rest := [])
      hstwOk hrel he rfl hdstFit hleadLt hcSw
    obtain ⟨hoSw, hG1Le, hrel1, hwrNew, _⟩ := hswRes
    let w1 : World := { w with memory := (Fe.Sem.natBytes lead 32).write 0 w.memory (e.addr + (32 + i * 32)) 32 }
    let st1 : Fe.Sonatina.H.State := st.write (.at e.block (32 + i * 32)) (Fe.Sonatina.H.Val.int 256 lead).cells
    let G1 : W := { G with written := (e.block, 32 + i * 32, 32 + i * 32 + 32) :: G.written }
    subst hoSw
    obtain ⟨envB11, hbvB11, hbmB16⟩ := hbmB15
    have henvB11 : envB11 = ((((envB6s.insert vOff2 (.int 256 (i * 32))).insert vDstOff (.int 256 (32 + i * 32))).insert
        vDstU (.int 256 (32 + i * 32))).insert vDstPtr (.ptr e.block (32 + i * 32))) := by
      simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
        Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at hbvB11
      exact hbvB11.symm
    subst henvB11
    -- Body step 12: vNext = vI + 1 -> jump bidLoop
    have hadd1 : (((((i : Nat) : Int) + ((1 : Nat) : Int)) % (2 ^ 256 : Int)).toNat) = i + 1 :=
      wrap_add_lt (by omega)
    obtain ⟨envB12, hbvB12, hbmB17⟩ := hbody_step_ok_ds (vals := [.int 256 (i + 1)]) (st1 := st1) hbmB16 (by
      show stepInst S.ctx I ((((envB6s.insert vOff2 _).insert vDstOff _).insert vDstU _).insert vDstPtr _) st1 _ = _
      simp only [stepInst, evalOp, env_get_ne (Ne.symm hndB.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1),
        env_get_ne (Ne.symm hndB.2.2.2.2.1.2.2.2.2.2.2.2.2.1), env_get_ne (Ne.symm hndB.2.2.2.2.1.2.2.2.2.2.2.2.1),
        env_get_ne (Ne.symm hndB.2.2.2.2.1.2.2.2.2.2.2.1), hEvB6_i,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hadd1, ↓reduceIte]; rfl)
    have henvB12 := bindVals_one_eq hbvB12; subst henvB12
    have hboB := hbody_nil_eq hbmB17; subst hboB
    dsimp only at hresB
    have hblksNext := hblocks_jump_next_ds hbBodyT hresB
    -- N side: nb7 (lt true) -> nb8 (24 stmts) -> goto nb7
    have hSt7 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid7_0, .define vI7 (.load plR0_7 md7)⟩, ⟨sid7_1, .define vIF7 (.forward fI7)⟩,
          ⟨sid7_2, .define vWc2N (.call csW7 wcN aW7 eW7)⟩, ⟨sid7_3, .define vLt7 (.binary (.comp .lt) l7 r7)⟩][k]? = some st_k) →
        nb7.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss7]; exact hk
    have hplR0_7Eq : plR0_7 = ⟨.root 0, #[], plR0_7.ty⟩ := by cases plR0_7; simp at hplR0_7; simp [hplR0_7.1, hplR0_7.2]
    have hN7_0 : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
        ⟨(fr.setVal vI7 (.int i)).succ :: rest⟩ s w :=
      steps_load_root0 ⟨hfrB ▸ hnf, by rw [hfrB, hfrBlk]; exact hnb7,
        by rw [hfrSt, ← hplR0_7Eq]; exact hSt7 0 _ rfl, hfrW⟩
        (by rw [hfrB]; exact hroots0) hfrR0 hcR0 (by rw [hfrSz]; exact hvI7Lt)
    let fr7_1 := (fr.setVal vI7 (.int i)).succ
    have hN7_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr7_1) (rest := rest) (s := s) (w := w)
      ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
       by show nb7.statements[fr.stmt + 1]? = _; rw [hfrSt]; exact hSt7 1 _ rfl, rfl⟩
      (by rw [hfI7V]; exact succ_setVal_env_self (fr := fr) (by rw [hfrSz]; exact hvI7Lt))
      (by rw [succ_setVal_env_size, hfrSz]; exact hvIF7Lt)
    let fr7_2 := (fr7_1.setVal vIF7 (.int i)).succ
    obtain ⟨heW7, hmaW7⟩ := mapM_args_1_ds (fr := fr7_2) haW7 (by
      rw [succ_setVal_env_ne hnd7.2.1.2.2.2.1, succ_setVal_env_ne hnd7.2.1.2.2.1]; exact hfrLen)
    subst heW7
    have hwcB : (bodyOf P wcN).isSome = true := by
      cases h : bodyOf P wcN with | none => unfold wordCountOk at hwcOk; simp [h] at hwcOk | some _ => rfl
    have hWcRet := (wordCount_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := { fr7_2 with work := [], pending := some ⟨.define vWc2N, #[]⟩ } :: rest)
      hwcOk (by omega) hcWc).2.2
    have hN7_2 : Steps P (specHost regionLen creations) I ⟨fr7_2 :: rest⟩ s w
        ⟨(fr7_2.setVal vWc2N (.int (wordCount len))).succ :: rest⟩ s w :=
      steps_call_body_define
        ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
         by show nb7.statements[fr.stmt + 1 + 1]? = _; rw [hfrSt]; exact hSt7 2 _ rfl, rfl⟩
        hmaW7 hwcB (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvWc2NLt) hfrPend hWcRet
    let fr7_3 := (fr7_2.setVal vWc2N (.int (wordCount len))).succ
    have hN7_3 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr7_3) (rest := rest) (s := s) (w := w)
      ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7,
       by show nb7.statements[fr.stmt + 1 + 1 + 1]? = _; rw [hfrSt]; exact hSt7 3 _ rfl, rfl⟩
      (by rw [hl7V, succ_setVal_env_ne hnd7.2.2.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr7_1) (by rw [succ_setVal_env_size, hfrSz]; exact hvIF7Lt))
      (by rw [hr7V]; exact succ_setVal_env_self (fr := fr7_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvWc2NLt))
      (by show isU256Val P fr.body l7.value = true; rw [hfrB, hl7V]; exact htuIF7)
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt7Lt)
    have hcmpT : Fe.Sem.IntTy.compare .lt (i : Int) ((wordCount len : Nat) : Int) = true := by
      simp [Fe.Sem.IntTy.compare]; omega
    rw [hcmpT] at hN7_3
    let fr7_4 := (fr7_3.setVal vLt7 (.bool true)).succ
    have hSt7End : nb7.statements[4]? = none := by rw [← Array.getElem?_toList, hss7]; rfl
    have hBr8 : StepTo P (specHost regionLen creations) I ⟨fr7_4 :: rest⟩ s w
        ⟨{ fr7_4 with block := 8, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr7_4) (blk := nb7) (tgtBlk := nb8) (cnd := cnd7) (tT := t8) (tF := t9) (cond := true)
        (rest := rest) (s := s) (w := w)
        (hfrB ▸ hnf) (by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb7)
        (by show nb7.statements[fr.stmt + 1 + 1 + 1 + 1]? = none; rw [hfrSt]; exact hSt7End) rfl htm7
        (by rw [hcnd7V]; exact succ_setVal_env_self (fr := fr7_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfrSz]; exact hvLt7Lt))
        (by show fr.body.blocks[t8.block]? = some nb8; rw [hfrB, ht8B]; exact hnb8) hp8 (by simp [ht8A])
      simpa [ht8B] using h
    let fr8_0_raw : Frame := { fr7_4 with block := 8, stmt := 0, work := [] }
    obtain ⟨fr8_0, hfr8_0Eq, h80F, h80B, h80Blk, h80St, h80W, h80Pend, h80Rts, h80Sz, h80Env, h80Sess, h80Bor, _⟩ :=
      frame_seal_ds (fr := fr8_0_raw) (f := gN) (b := b) (blk := 8) (st := 0) (rs := fr8_0_raw.roots) (n := b.values.size)
        hfrF hfrB rfl rfl rfl hfrPend rfl (by simp [fr8_0_raw, fr7_4, fr7_3, fr7_2, fr7_1, hfrSz])
    have h80_r0 : fr8_0.roots[0]? = some (some (.cell cRoot0 [])) := by
      rw [h80Rts]
      have hr0_1 : fr7_1.roots[0]? = some (some (.cell cRoot0 [])) :=
        succ_setVal_root0 (hfrB ▸ hroots0) hrt0Slot hfrR0
      have hr0_2 : fr7_2.roots[0]? = some (some (.cell cRoot0 [])) :=
        succ_setVal_root0 (hfrB ▸ hroots0) hrt0Slot hr0_1
      have hr0_3 : fr7_3.roots[0]? = some (some (.cell cRoot0 [])) :=
        succ_setVal_root0 (hfrB ▸ hroots0) hrt0Slot hr0_2
      show fr7_4.roots[0]? = some (some (.cell cRoot0 []))
      exact succ_setVal_root0 (hfrB ▸ hroots0) hrt0Slot hr0_3
    have h80_0 : fr8_0.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h80Env, succ_setVal_env_ne hnd7.1.2.2.2.2.2.2, succ_setVal_env_ne hnd7.1.2.2.2.2.2.1,
        succ_setVal_env_ne hnd7.1.2.2.2.2.1, succ_setVal_env_ne hnd7.1.2.2.2.1]; exact hfr0
    have h80_len : fr8_0.env[vLenN]? = some (some (.int len)) := by
      rw [h80Env, succ_setVal_env_ne hnd7.2.1.2.2.2.2.2, succ_setVal_env_ne hnd7.2.1.2.2.2.2.1,
        succ_setVal_env_ne hnd7.2.1.2.2.2.1, succ_setVal_env_ne hnd7.2.1.2.2.1]; exact hfrLen
    have h80_enc : fr8_0.env[vEncN]? = some (some (.int encSz)) := by
      rw [h80Env, succ_setVal_env_ne hnd7.2.2.1.2.2.2.2, succ_setVal_env_ne hnd7.2.2.1.2.2.2.1,
        succ_setVal_env_ne hnd7.2.2.1.2.2.1, succ_setVal_env_ne hnd7.2.2.1.2.1]; exact hfrEnc
    have h80_ptr : fr8_0.env[vPtrN]? = some (some (.ptr e.addr)) := by
      rw [h80Env, succ_setVal_env_ne hnd7.2.2.2.1.2.2.2, succ_setVal_env_ne hnd7.2.2.2.1.2.2.1,
        succ_setVal_env_ne hnd7.2.2.2.1.2.1, succ_setVal_env_ne hnd7.2.2.2.1.1]; exact hfrPtr
    -- Step nb8 (statements 0..23, sealing every 4-6 statements)
    have hSt8 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid8_0, .define vKey (.load plR0a md8a)⟩, ⟨sid8_1, .define vWordN (.load plEnt md8e)⟩,
          ⟨sid8_2, .define vI1 (.load plR0b md8b)⟩, ⟨sid8_3, .define vIF1 (.forward fI1)⟩,
          ⟨sid8_4, .define v32a (.const c32a)⟩, ⟨sid8_5, .define vOff1N (.binary (.mul .wrapping) l8_1 r8_1)⟩,
          ⟨sid8_6, .define vRemN (.binary (.sub .wrapping) l8_2 r8_2)⟩, ⟨sid8_7, .define vLbN (.call csLb lbN aLb eLb)⟩,
          ⟨sid8_8, .define vLbF (.forward fLb)⟩, ⟨sid8_9, .define v32b (.const c32b)⟩,
          ⟨sid8_10, .define vI2 (.load plR0c md8c)⟩, ⟨sid8_11, .define vIF2 (.forward fI2)⟩,
          ⟨sid8_12, .define v32c (.const c32c)⟩, ⟨sid8_13, .define vOff2N (.binary (.mul .wrapping) l8_3 r8_3)⟩,
          ⟨sid8_14, .define vDstOffN (.binary (.add .wrapping) l8_4 r8_4)⟩, ⟨sid8_15, .define vDstUN (.call csDu1 duncN1 aDu1 eDu1)⟩,
          ⟨sid8_16, .define vDstPN (.call csOff2 offN2 aO2 eO2)⟩, ⟨sid8_17, .define vSwN (.call csSw2 stwN aSw2 eSw2)⟩,
          ⟨sid8_18, .define v1N (.const c1)⟩, ⟨sid8_19, .define vI3 (.load plR0d md8d)⟩,
          ⟨sid8_20, .define vNxtN (.binary (.add .wrapping) l8_5 r8_5)⟩, ⟨sid8_21, .define vNxtF (.forward fNxt)⟩,
          ⟨sid8_22, .store plR0e svNxt⟩, ⟨sid8_23, .define vU8 (.const cu8)⟩][k]? = some st_k) →
        nb8.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss8]; exact hk
    have hplR0aEq : plR0a = ⟨.root 0, #[], plR0a.ty⟩ := by cases plR0a; simp at hplR0a; simp [hplR0a.1, hplR0a.2]
    have hplR0bEq : plR0b = ⟨.root 0, #[], plR0b.ty⟩ := by cases plR0b; simp at hplR0b; simp [hplR0b.1, hplR0b.2]
    have hplR0cEq : plR0c = ⟨.root 0, #[], plR0c.ty⟩ := by cases plR0c; simp at hplR0c; simp [hplR0c.1, hplR0c.2]
    have hplR0dEq : plR0d = ⟨.root 0, #[], plR0d.ty⟩ := by cases plR0d; simp at hplR0d; simp [hplR0d.1, hplR0d.2]
    have hplR0eEq : plR0e = ⟨.root 0, #[], plR0e.ty⟩ := by cases plR0e; simp at hplR0e; simp [hplR0e.1, hplR0e.2]
    -- nb8[0]: vKey <- root 0
    have hN8_0 : Steps P (specHost regionLen creations) I ⟨fr8_0 :: rest⟩ s w
        ⟨(fr8_0.setVal vKey (.int i)).succ :: rest⟩ s w :=
      steps_load_root0 ⟨h80B ▸ hnf, by rw [h80B, h80Blk]; exact hnb8,
        by rw [h80St, ← hplR0aEq]; exact hSt8 0 _ rfl, h80W⟩
        (by rw [h80B]; exact hroots0) h80_r0 hcR0 (by rw [h80Sz]; exact hvKeyLt)
    let fr8_1 := (fr8_0.setVal vKey (.int i)).succ
    -- nb8[1]: vWordN <- plEnt (via Payload::locate -> sLoc)
    have hlocB : (bodyOf P entry0.locate).isSome = true := by
      cases h : bodyOf P entry0.locate with | none => unfold payloadLocateOk at hlocOk; simp [h] at hlocOk | some _ => rfl
    obtain ⟨_, sLoc, hckLoc, hLocRet⟩ := payloadLocate_sound (regionLen := regionLen) (creations := creations) (I := I)
      (G := {}) (s := s) (w := w)
      (rest := { fr8_1 with work := [.located entry0 .storage [] (.load vWordN plEnt.ty)], pending := some ⟨.item, #[]⟩ } :: rest)
      hlocOk hslot (by omega) hcLoc
    have hN8_1 : Steps P (specHost regionLen creations) I ⟨fr8_1 :: rest⟩ s w
        ⟨(fr8_1.setVal vWordN (.int word)).succ :: rest⟩ sLoc w :=
      steps_load_solStringEntry_at (h80B ▸ info)
        ⟨h80B ▸ hnf, by show fr8_0.body.blocks[fr8_0.block]? = _; rw [h80B, h80Blk]; exact hnb8,
         by show nb8.statements[fr8_0.stmt + 1]? = _; rw [h80St]; exact hSt8 1 _ rfl, rfl⟩
        h80Pend hplEntB hplEntP hplEntTy (by show fr8_0.body.entries.find? _ = _; rw [h80B]; exact hent)
        hspE hcod hpinE (by rw [succ_setVal_env_ne hnd8.1.2.2.2.1]; exact h80_0) hslot
        (succ_setVal_env_self (fr := fr8_0) (by rw [h80Sz]; exact hvKeyLt))
        hlocB hLocRet (by rw [succ_setVal_env_size, h80Sz]; exact hvWordNLt)
    -- sLoc keeps every cell below s.cells.size!
    have hcR0LtS : cRoot0 < s.cells.size := (Array.getElem?_eq_some_iff.mp hcR0).1
    have hcR0Loc : sLoc.cells[cRoot0]? = some (some (.int i)) := by
      rw [hckLoc.2.1 cRoot0 hcR0LtS (.inr fun ⟨_, hm, _⟩ => nomatch hm)]; exact hcR0
    have hrelLoc : StRel G sLoc w st := hrel.keepCells hckLoc
    let fr8_2 := (fr8_1.setVal vWordN (.int word)).succ
    have h8_1_r0 : fr8_1.roots[0]? = some (some (.cell cRoot0 [])) :=
      succ_setVal_root0 (h80B ▸ hroots0) hrt0Slot h80_r0
    have h8_2_r0 : fr8_2.roots[0]? = some (some (.cell cRoot0 [])) :=
      succ_setVal_root0 (h80B ▸ hroots0) hrt0Slot h8_1_r0
    -- nb8[2]: vI1 <- root 0
    have hN8_2 : Steps P (specHost regionLen creations) I ⟨fr8_2 :: rest⟩ sLoc w
        ⟨(fr8_2.setVal vI1 (.int i)).succ :: rest⟩ sLoc w :=
      steps_load_root0
        ⟨h80B ▸ hnf, by show fr8_0.body.blocks[fr8_0.block]? = _; rw [h80B, h80Blk]; exact hnb8,
         by show nb8.statements[fr8_0.stmt + 1 + 1]? = _; rw [h80St, ← hplR0bEq]; exact hSt8 2 _ rfl, rfl⟩
        (by show fr8_0.body.roots[0]? = _; rw [h80B]; exact hroots0)
        h8_2_r0 hcR0Loc (by rw [succ_setVal_env_size, succ_setVal_env_size, h80Sz]; exact hvI1Lt)
    let fr8_3 := (fr8_2.setVal vI1 (.int i)).succ
    -- nb8[3]: vIF1 <- forward vI1
    have hN8_3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_3) (rest := rest) (s := sLoc) (w := w)
      ⟨h80B ▸ hnf, by show fr8_0.body.blocks[fr8_0.block]? = _; rw [h80B, h80Blk]; exact hnb8,
       by show nb8.statements[fr8_0.stmt + 1 + 1 + 1]? = _; rw [h80St]; exact hSt8 3 _ rfl, rfl⟩
      (by rw [hfI1V]; exact succ_setVal_env_self (fr := fr8_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h80Sz]; exact hvI1Lt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h80Sz]; exact hvIF1Lt)
    let fr8_4 := (fr8_3.setVal vIF1 (.int i)).succ
    -- nb8[4]: v32a <- const 32
    have hN8_4 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_4) (rest := rest) (s := sLoc) (w := w)
      ⟨h80B ▸ hnf, by show fr8_0.body.blocks[fr8_0.block]? = _; rw [h80B, h80Blk]; exact hnb8,
       by show nb8.statements[fr8_0.stmt + 1 + 1 + 1 + 1]? = _; rw [h80St]; exact hSt8 4 _ rfl, rfl⟩
      hc32a (by decide) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h80Sz]; exact hv32aLt)
    let fr8_5 := (fr8_4.setVal v32a (.int 32)).succ
    -- Seal fr8_5!
    obtain ⟨fr8_5s, hfr8_5Eq, h85F, h85B, h85Blk, h85St, h85W, h85Pend, h85Rts, h85Sz, h85Env, h85Sess, h85Bor, _⟩ :=
      frame_seal_ds (fr := fr8_5) (f := gN) (b := b) (blk := 8) (st := 5) (rs := fr8_5.roots) (n := b.values.size)
        h80F h80B h80Blk (by simp [fr8_5, fr8_4, fr8_3, fr8_2, fr8_1, Frame.succ, Frame.setVal, h80St])
        rfl h80Pend rfl
        (by simp [fr8_5, fr8_4, fr8_3, fr8_2, fr8_1, Frame.succ, Frame.setVal, h80Sz])
    have h85_r0 : fr8_5s.roots[0]? = some (some (.cell cRoot0 [])) := by
      rw [h85Rts]
      exact succ_setVal_root0 (h80B ▸ hroots0) hrt0Slot
        (succ_setVal_root0 (h80B ▸ hroots0) hrt0Slot
          (succ_setVal_root0 (h80B ▸ hroots0) hrt0Slot h8_2_r0))
    have h85_0 : fr8_5s.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h85Env, succ_setVal_env_ne hnd8.1.2.2.2.2.2.2.2.1, succ_setVal_env_ne hnd8.1.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.1.2.2.2.2.2.1, succ_setVal_env_ne hnd8.1.2.2.2.2.1,
        succ_setVal_env_ne hnd8.1.2.2.2.1]; exact h80_0
    have h85_len : fr8_5s.env[vLenN]? = some (some (.int len)) := by
      rw [h85Env, succ_setVal_env_ne hnd8.2.1.2.2.2.2.2.2.1, succ_setVal_env_ne hnd8.2.1.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.1.2.2.2.2.1, succ_setVal_env_ne hnd8.2.1.2.2.2.1,
        succ_setVal_env_ne hnd8.2.1.2.2.1]; exact h80_len
    have h85_enc : fr8_5s.env[vEncN]? = some (some (.int encSz)) := by
      rw [h85Env, succ_setVal_env_ne hnd8.2.2.1.2.2.2.2.2.1, succ_setVal_env_ne hnd8.2.2.1.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.1.2.2.2.1, succ_setVal_env_ne hnd8.2.2.1.2.2.1,
        succ_setVal_env_ne hnd8.2.2.1.2.1]; exact h80_enc
    have h85_ptr : fr8_5s.env[vPtrN]? = some (some (.ptr e.addr)) := by
      rw [h85Env, succ_setVal_env_ne hnd8.2.2.2.1.2.2.2.2.1, succ_setVal_env_ne hnd8.2.2.2.1.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.1.2.2.1, succ_setVal_env_ne hnd8.2.2.2.1.2.1,
        succ_setVal_env_ne hnd8.2.2.2.1.1]; exact h80_ptr
    have h85_word : fr8_5s.env[vWordN]? = some (some (.int word)) := by
      rw [h85Env, succ_setVal_env_ne hnd8.2.2.2.2.2.1.2.2.1, succ_setVal_env_ne hnd8.2.2.2.2.2.1.2.1,
        succ_setVal_env_ne hnd8.2.2.2.2.2.1.1]
      exact succ_setVal_env_self (fr := fr8_1) (by rw [succ_setVal_env_size, h80Sz]; exact hvWordNLt)
    have h85_if1 : fr8_5s.env[vIF1]? = some (some (.int i)) := by
      rw [h85Env, succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.1.1]
      exact succ_setVal_env_self (fr := fr8_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h80Sz]; exact hvIF1Lt)
    have h85_32a : fr8_5s.env[v32a]? = some (some (.int 32)) := by
      rw [h85Env]; exact succ_setVal_env_self (fr := fr8_4)
        (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h80Sz]; exact hv32aLt)
    -- nb8[5]: vOff1N = vIF1 * v32a
    have hN8_5 := step_define_u256_mulWrap (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_5s) (rest := rest) (s := sLoc) (w := w)
      ⟨h85B ▸ hnf, by rw [h85B, h85Blk]; exact hnb8, by rw [h85St]; exact hSt8 5 _ rfl, h85W⟩
      (by rw [hl81V]; exact h85_if1) (by rw [hr81V]; exact h85_32a)
      (by show isU256Val P fr8_5s.body l8_1.value = true; rw [h85B, hl81V]; exact htuIF1)
      hi32_256 (by rw [h85Sz]; exact hvOff1NLt)
    let fr8_6 := (fr8_5s.setVal vOff1N (.int ((i * 32 : Nat) : Int))).succ
    -- nb8[6]: vRemN = vLenN - vOff1N
    have hN8_6 := step_define_u256_subWrap_le (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_6) (rest := rest) (s := sLoc) (w := w)
      ⟨h85B ▸ hnf, by show fr8_5s.body.blocks[fr8_5s.block]? = _; rw [h85B, h85Blk]; exact hnb8,
       by show nb8.statements[fr8_5s.stmt + 1]? = _; rw [h85St]; exact hSt8 6 _ rfl, rfl⟩
      (by rw [hl82V, succ_setVal_env_ne hnd8.2.1.2.2.2.2.2.2.2.1]; exact h85_len)
      (by rw [hr82V]; exact succ_setVal_env_self (fr := fr8_5s) (by rw [h85Sz]; exact hvOff1NLt))
      (by show isU256Val P fr8_5s.body l8_2.value = true; rw [h85B, hl82V]; exact htuLenN)
      hlen256 hi32LeLen (by rw [succ_setVal_env_size, h85Sz]; exact hvRemNLt)
    let fr8_7 := (fr8_6.setVal vRemN (.int ((len - i * 32 : Nat) : Int))).succ
    -- nb8[7]: vLbN <- call lbN [vWordN, vRemN]
    obtain ⟨heLb, hmaLb⟩ := mapM_args_2_ds (fr := fr8_7) haLb
      (by rw [succ_setVal_env_ne hnd8.2.2.2.2.2.1.2.2.2.2.1, succ_setVal_env_ne hnd8.2.2.2.2.2.1.2.2.2.1]; exact h85_word)
      (succ_setVal_env_self (fr := fr8_6) (by rw [succ_setVal_env_size, h85Sz]; exact hvRemNLt))
    subst heLb
    have hlbB : (bodyOf P lbN).isSome = true := by
      cases h : bodyOf P lbN with | none => unfold leadingBytesOk at hlbOk; simp [h] at hlbOk | some _ => rfl
    have hLbRet := (leadingBytes_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := sLoc) (w := w) (rest := { fr8_7 with work := [], pending := some ⟨.define vLbN, #[]⟩ } :: rest)
      hlbOk hwordLt hremPos hcLb).2.2
    have hN8_7 : Steps P (specHost regionLen creations) I ⟨fr8_7 :: rest⟩ sLoc w
        ⟨(fr8_7.setVal vLbN (.int lead)).succ :: rest⟩ sLoc w :=
      steps_call_body_define
        ⟨h85B ▸ hnf, by show fr8_5s.body.blocks[fr8_5s.block]? = _; rw [h85B, h85Blk]; exact hnb8,
         by show nb8.statements[fr8_5s.stmt + 1 + 1]? = _; rw [h85St]; exact hSt8 7 _ rfl, rfl⟩
        hmaLb hlbB (by rw [succ_setVal_env_size, succ_setVal_env_size, h85Sz]; exact hvLbNLt) h85Pend hLbRet
    let fr8_8 := (fr8_7.setVal vLbN (.int lead)).succ
    -- nb8[8]: vLbF <- forward vLbN
    have hN8_8 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_8) (rest := rest) (s := sLoc) (w := w)
      ⟨h85B ▸ hnf, by show fr8_5s.body.blocks[fr8_5s.block]? = _; rw [h85B, h85Blk]; exact hnb8,
       by show nb8.statements[fr8_5s.stmt + 1 + 1 + 1]? = _; rw [h85St]; exact hSt8 8 _ rfl, rfl⟩
      (by rw [hfLbV]; exact succ_setVal_env_self (fr := fr8_7) (by rw [succ_setVal_env_size, succ_setVal_env_size, h85Sz]; exact hvLbNLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h85Sz]; exact hvLbFLt)
    let fr8_9 := (fr8_8.setVal vLbF (.int lead)).succ
    -- nb8[9]: v32b <- const 32
    have hN8_9 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_9) (rest := rest) (s := sLoc) (w := w)
      ⟨h85B ▸ hnf, by show fr8_5s.body.blocks[fr8_5s.block]? = _; rw [h85B, h85Blk]; exact hnb8,
       by show nb8.statements[fr8_5s.stmt + 1 + 1 + 1 + 1]? = _; rw [h85St]; exact hSt8 9 _ rfl, rfl⟩
      hc32b (by decide) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h85Sz]; exact hv32bLt)
    let fr8_10 := (fr8_9.setVal v32b (.int 32)).succ
    -- Seal fr8_10!
    obtain ⟨fr8_10s, hfr8_10Eq, h810F, h810B, h810Blk, h810St, h810W, h810Pend, h810Rts, h810Sz, h810Env, h810Sess, h810Bor, _⟩ :=
      frame_seal_ds (fr := fr8_10) (f := gN) (b := b) (blk := 8) (st := 10) (rs := fr8_10.roots) (n := b.values.size)
        h85F h85B h85Blk (by simp [fr8_10, fr8_9, fr8_8, fr8_7, fr8_6, Frame.succ, Frame.setVal, h85St])
        rfl h85Pend rfl
        (by simp [fr8_10, fr8_9, fr8_8, fr8_7, fr8_6, Frame.succ, Frame.setVal, h85Sz])
    have h810_r0 : fr8_10s.roots[0]? = some (some (.cell cRoot0 [])) := by
      rw [h810Rts]
      exact succ_setVal_root0 (h85B ▸ hroots0) hrt0Slot
        (succ_setVal_root0 (h85B ▸ hroots0) hrt0Slot
          (succ_setVal_root0 (h85B ▸ hroots0) hrt0Slot
            (succ_setVal_root0 (h85B ▸ hroots0) hrt0Slot
              (succ_setVal_root0 (h85B ▸ hroots0) hrt0Slot h85_r0))))
    have h810_0 : fr8_10s.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h810Env, succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 13) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 11) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 9) rfl rfl (by decide))]; exact h85_0
    have h810_len : fr8_10s.env[vLenN]? = some (some (.int len)) := by
      rw [h810Env, succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 13) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 11) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 9) rfl rfl (by decide))]; exact h85_len
    have h810_enc : fr8_10s.env[vEncN]? = some (some (.int encSz)) := by
      rw [h810Env, succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 13) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 11) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 9) rfl rfl (by decide))]; exact h85_enc
    have h810_ptr : fr8_10s.env[vPtrN]? = some (some (.ptr e.addr)) := by
      rw [h810Env, succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 13) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 12) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 11) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 10) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 9) rfl rfl (by decide))]; exact h85_ptr
    have h810_lbF : fr8_10s.env[vLbF]? = some (some (.int lead)) := by
      rw [h810Env, succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.1.1]
      exact succ_setVal_env_self (fr := fr8_8)
        (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h85Sz]; exact hvLbFLt)
    have h810_32b : fr8_10s.env[v32b]? = some (some (.int 32)) := by
      rw [h810Env]
      exact succ_setVal_env_self (fr := fr8_9)
        (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h85Sz]; exact hv32bLt)
    -- nb8[10]: vI2 <- root 0
    have hN8_10 : Steps P (specHost regionLen creations) I ⟨fr8_10s :: rest⟩ sLoc w
        ⟨(fr8_10s.setVal vI2 (.int i)).succ :: rest⟩ sLoc w :=
      steps_load_root0
        ⟨h810B ▸ hnf, by rw [h810B, h810Blk]; exact hnb8,
         by rw [h810St, ← hplR0cEq]; exact hSt8 10 _ rfl, h810W⟩
        (by rw [h810B]; exact hroots0) h810_r0 hcR0Loc (by rw [h810Sz]; exact hvI2Lt)
    let fr8_11 := (fr8_10s.setVal vI2 (.int i)).succ
    -- nb8[11]: vIF2 <- forward vI2
    have hN8_11 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_11) (rest := rest) (s := sLoc) (w := w)
      ⟨h810B ▸ hnf, by show fr8_10s.body.blocks[fr8_10s.block]? = _; rw [h810B, h810Blk]; exact hnb8,
       by show nb8.statements[fr8_10s.stmt + 1]? = _; rw [h810St]; exact hSt8 11 _ rfl, rfl⟩
      (by rw [hfI2V]; exact succ_setVal_env_self (fr := fr8_10s) (by rw [h810Sz]; exact hvI2Lt))
      (by rw [succ_setVal_env_size, h810Sz]; exact hvIF2Lt)
    let fr8_12 := (fr8_11.setVal vIF2 (.int i)).succ
    -- nb8[12]: v32c <- const 32
    have hN8_12 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_12) (rest := rest) (s := sLoc) (w := w)
      ⟨h810B ▸ hnf, by show fr8_10s.body.blocks[fr8_10s.block]? = _; rw [h810B, h810Blk]; exact hnb8,
       by show nb8.statements[fr8_10s.stmt + 1 + 1]? = _; rw [h810St]; exact hSt8 12 _ rfl, rfl⟩
      hc32c (by decide) (by rw [succ_setVal_env_size, succ_setVal_env_size, h810Sz]; exact hv32cLt)
    let fr8_13 := (fr8_12.setVal v32c (.int 32)).succ
    -- nb8[13]: vOff2N = vIF2 * v32c
    have hN8_13 := step_define_u256_mulWrap (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_13) (rest := rest) (s := sLoc) (w := w)
      ⟨h810B ▸ hnf, by show fr8_10s.body.blocks[fr8_10s.block]? = _; rw [h810B, h810Blk]; exact hnb8,
       by show nb8.statements[fr8_10s.stmt + 1 + 1 + 1]? = _; rw [h810St]; exact hSt8 13 _ rfl, rfl⟩
      (by rw [hl83V, succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr8_11) (by rw [succ_setVal_env_size, h810Sz]; exact hvIF2Lt))
      (by rw [hr83V]; exact succ_setVal_env_self (fr := fr8_12) (by rw [succ_setVal_env_size, succ_setVal_env_size, h810Sz]; exact hv32cLt))
      (by show isU256Val P fr8_10s.body l8_3.value = true; rw [h810B, hl83V]; exact htuIF2)
      hi32_256 (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h810Sz]; exact hvOff2NLt)
    let fr8_14 := (fr8_13.setVal vOff2N (.int ((i * 32 : Nat) : Int))).succ
    -- nb8[14]: vDstOffN = v32b + vOff2N
    have hN8_14 := step_define_u256_addWrap (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_14) (rest := rest) (s := sLoc) (w := w)
      ⟨h810B ▸ hnf, by show fr8_10s.body.blocks[fr8_10s.block]? = _; rw [h810B, h810Blk]; exact hnb8,
       by show nb8.statements[fr8_10s.stmt + 1 + 1 + 1 + 1]? = _; rw [h810St]; exact hSt8 14 _ rfl, rfl⟩
      (by rw [hl84V, succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1,
        succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1]; exact h810_32b)
      (by rw [hr84V]; exact succ_setVal_env_self (fr := fr8_13) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h810Sz]; exact hvOff2NLt))
      (by show isU256Val P fr8_10s.body l8_4.value = true; rw [h810B, hl84V]; exact htu32b)
      hdstOffLt (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h810Sz]; exact hvDstOffNLt)
    let fr8_15 := (fr8_14.setVal vDstOffN (.int ((32 + i * 32 : Nat) : Int))).succ
    -- Seal fr8_15!
    obtain ⟨fr8_15s, hfr8_15Eq, h815F, h815B, h815Blk, h815St, h815W, h815Pend, h815Rts, h815Sz, h815Env, h815Sess, h815Bor, _⟩ :=
      frame_seal_ds (fr := fr8_15) (f := gN) (b := b) (blk := 8) (st := 15) (rs := fr8_15.roots) (n := b.values.size)
        h810F h810B h810Blk (by simp [fr8_15, fr8_14, fr8_13, fr8_12, fr8_11, Frame.succ, Frame.setVal, h810St])
        rfl h810Pend rfl
        (by simp [fr8_15, fr8_14, fr8_13, fr8_12, fr8_11, Frame.succ, Frame.setVal, h810Sz])
    have h815_r0 : fr8_15s.roots[0]? = some (some (.cell cRoot0 [])) := by
      rw [h815Rts]
      exact succ_setVal_root0 (h810B ▸ hroots0) hrt0Slot
        (succ_setVal_root0 (h810B ▸ hroots0) hrt0Slot
          (succ_setVal_root0 (h810B ▸ hroots0) hrt0Slot
            (succ_setVal_root0 (h810B ▸ hroots0) hrt0Slot
              (succ_setVal_root0 (h810B ▸ hroots0) hrt0Slot h810_r0))))
    have h815_0 : fr8_15s.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h815Env, succ_setVal_env_ne hnd8.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h810_0
    have h815_len : fr8_15s.env[vLenN]? = some (some (.int len)) := by
      rw [h815Env, succ_setVal_env_ne hnd8.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h810_len
    have h815_enc : fr8_15s.env[vEncN]? = some (some (.int encSz)) := by
      rw [h815Env, succ_setVal_env_ne hnd8.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1]; exact h810_enc
    have h815_ptr : fr8_15s.env[vPtrN]? = some (some (.ptr e.addr)) := by
      rw [h815Env, succ_setVal_env_ne hnd8.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1]; exact h810_ptr
    have h815_lbF : fr8_15s.env[vLbF]? = some (some (.int lead)) := by
      rw [h815Env, succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1]; exact h810_lbF
    have h815_dstOff : fr8_15s.env[vDstOffN]? = some (some (.int ((32 + i * 32 : Nat) : Int))) := by
      rw [h815Env]; exact succ_setVal_env_self (fr := fr8_14)
        (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h810Sz]; exact hvDstOffNLt)
    -- nb8[15]: vDstUN <- call duncN1 [vDstOffN]
    obtain ⟨heDu1, hmaDu1⟩ := mapM_args_1_ds (fr := fr8_15s) haDu1 h815_dstOff
    subst heDu1
    have hdunc1B : (bodyOf P duncN1).isSome = true := by
      cases h : nBodyOf P duncN1 with | none => unfold Fe.Link2.downcastUncheckedOk at hdunc1Ok; simp [h] at hdunc1Ok | some _ => simp [bodyOf, h]
    have hDu1Ret := (Fe.Link2.downcastUnchecked_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := sLoc) (w := w) (rest := { fr8_15s with work := [], pending := some ⟨.define vDstUN, #[]⟩ } :: rest)
      hdunc1Ok hdstOffLt hcDu1).2
    have hN8_15 : Steps P (specHost regionLen creations) I ⟨fr8_15s :: rest⟩ sLoc w
        ⟨(fr8_15s.setVal vDstUN (.int ((32 + i * 32 : Nat) : Int))).succ :: rest⟩ sLoc w :=
      steps_call_body_define
        ⟨h815B ▸ hnf, by rw [h815B, h815Blk]; exact hnb8, by rw [h815St]; exact hSt8 15 _ rfl, h815W⟩
        hmaDu1 hdunc1B (by rw [h815Sz]; exact hvDstUNLt) h815Pend hDu1Ret
    let fr8_16 := (fr8_15s.setVal vDstUN (.int ((32 + i * 32 : Nat) : Int))).succ
    -- nb8[16]: vDstPN <- call offN2 [vPtrN, vDstUN]
    obtain ⟨heO2, hmaO2⟩ := mapM_args_2_ds (fr := fr8_16) haO2
      (by rw [succ_setVal_env_ne hnd8.2.2.2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h815_ptr)
      (succ_setVal_env_self (fr := fr8_15s) (by rw [h815Sz]; exact hvDstUNLt))
    subst heO2
    have heAddrLt : e.addr < 2 ^ 256 := by
      have hm := hrel.heap.memLt; have hin := (hrel.heap.inMem e he).2; simp only [UInt256.size] at hm; omega
    have heAddrOffLt : e.addr + (32 + i * 32) < 2 ^ 256 := by
      have hm := hrel.heap.memLt; have hin := (hrel.heap.inMem e he).2; simp only [UInt256.size] at hm; omega
    have hN8_16 : Steps P (specHost regionLen creations) I ⟨fr8_16 :: rest⟩ sLoc w
        ⟨(fr8_16.setVal vDstPN (.ptr (e.addr + (32 + i * 32)))).succ :: rest⟩ sLoc w := by
      have h := step_call_ptrOffsetBytes_ds (P := P) (regionLen := regionLen) (creations := creations) (I := I)
        (fr := fr8_16) (rest := rest) (s := sLoc) (w := w)
        ⟨h815B ▸ hnf, by show fr8_15s.body.blocks[fr8_15s.block]? = _; rw [h815B, h815Blk]; exact hnb8,
         by show nb8.statements[fr8_15s.stmt + 1]? = _; rw [h815St]; exact hSt8 16 _ rfl, rfl⟩
        hmaO2 hoff2Ok heAddrLt hdstOffLt (by rw [succ_setVal_env_size, h815Sz]; exact hvDstPNLt)
      rwa [Nat.mod_eq_of_lt heAddrOffLt] at h
    let fr8_17 := (fr8_16.setVal vDstPN (.ptr (e.addr + (32 + i * 32)))).succ
    -- nb8[17]: vSwN <- call stwN [vDstPN, vLbF] -> updates w -> w1!
    obtain ⟨heSw2, hmaSw2⟩ := mapM_args_2_ds (fr := fr8_17) haSw2
      (succ_setVal_env_self (fr := fr8_16) (by rw [succ_setVal_env_size, h815Sz]; exact hvDstPNLt))
      (by rw [succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1,
        succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1]; exact h815_lbF)
    subst heSw2
    have hstwB : (bodyOf P stwN).isSome = true := by
      cases h : bodyOf P stwN with | none => unfold abiStoreWordOk at hstwOk; simp [h] at hstwOk | some _ => rfl
    have hswResLoc := abiStoreWord_sound (regionLen := regionLen) (creations := creations) (I := I)
      (e := e) (b := e.block) (off := 32 + i * 32) (val := lead)
      (rest := { fr8_17 with work := [], pending := some ⟨.define vSwN, #[]⟩ } :: rest)
      hstwOk hrelLoc he rfl hdstFit hleadLt hcSw
    obtain ⟨_, _, hrel1Loc, _, hSwRet⟩ := hswResLoc
    have hN8_17 : Steps P (specHost regionLen creations) I ⟨fr8_17 :: rest⟩ sLoc w
        ⟨(fr8_17.setVal vSwN .unit).succ :: rest⟩ sLoc w1 :=
      steps_call_body_define
        ⟨h815B ▸ hnf, by show fr8_15s.body.blocks[fr8_15s.block]? = _; rw [h815B, h815Blk]; exact hnb8,
         by show nb8.statements[fr8_15s.stmt + 1 + 1]? = _; rw [h815St]; exact hSt8 17 _ rfl, rfl⟩
        hmaSw2 hstwB (by rw [succ_setVal_env_size, succ_setVal_env_size, h815Sz]; exact hvSwNLt) h815Pend hSwRet
    let fr8_18 := (fr8_17.setVal vSwN .unit).succ
    -- Seal fr8_18!
    obtain ⟨fr8_18s, hfr8_18Eq, h818F, h818B, h818Blk, h818St, h818W, h818Pend, h818Rts, h818Sz, h818Env, h818Sess, h818Bor, _⟩ :=
      frame_seal_ds (fr := fr8_18) (f := gN) (b := b) (blk := 8) (st := 18) (rs := fr8_18.roots) (n := b.values.size)
        h815F h815B h815Blk (by simp [fr8_18, fr8_17, fr8_16, Frame.succ, Frame.setVal, h815St])
        rfl h815Pend rfl
        (by simp [fr8_18, fr8_17, fr8_16, Frame.succ, Frame.setVal, h815Sz])
    have h818_r0 : fr8_18s.roots[0]? = some (some (.cell cRoot0 [])) := by
      rw [h818Rts]
      exact succ_setVal_root0 (h815B ▸ hroots0) hrt0Slot
        (succ_setVal_root0 (h815B ▸ hroots0) hrt0Slot
          (succ_setVal_root0 (h815B ▸ hroots0) hrt0Slot h815_r0))
    have h818_0 : fr8_18s.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h818Env, succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 21) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 20) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 19) rfl rfl (by decide))]; exact h815_0
    have h818_len : fr8_18s.env[vLenN]? = some (some (.int len)) := by
      rw [h818Env, succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 21) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 20) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 19) rfl rfl (by decide))]; exact h815_len
    have h818_enc : fr8_18s.env[vEncN]? = some (some (.int encSz)) := by
      rw [h818Env, succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 21) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 20) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 19) rfl rfl (by decide))]; exact h815_enc
    have h818_ptr : fr8_18s.env[vPtrN]? = some (some (.ptr e.addr)) := by
      rw [h818Env, succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 21) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 20) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 19) rfl rfl (by decide))]; exact h815_ptr
    -- nb8[18]: v1N <- const 1
    have hN8_18 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_18s) (rest := rest) (s := sLoc) (w := w1)
      ⟨h818B ▸ hnf, by rw [h818B, h818Blk]; exact hnb8, by rw [h818St]; exact hSt8 18 _ rfl, h818W⟩
      hc1 (by decide) (by rw [h818Sz]; exact hv1NLt)
    let fr8_19 := (fr8_18s.setVal v1N (.int 1)).succ
    have h819_r0 : fr8_19.roots[0]? = some (some (.cell cRoot0 [])) :=
      succ_setVal_root0 (h818B ▸ hroots0) hrt0Slot h818_r0
    -- nb8[19]: vI3 <- load root 0
    have hN8_19 : Steps P (specHost regionLen creations) I ⟨fr8_19 :: rest⟩ sLoc w1
        ⟨(fr8_19.setVal vI3 (.int i)).succ :: rest⟩ sLoc w1 :=
      steps_load_root0
        ⟨h818B ▸ hnf, by show fr8_18s.body.blocks[fr8_18s.block]? = _; rw [h818B, h818Blk]; exact hnb8,
         by show nb8.statements[fr8_18s.stmt + 1]? = _; rw [h818St, ← hplR0dEq]; exact hSt8 19 _ rfl, rfl⟩
        (by show fr8_18s.body.roots[0]? = _; rw [h818B]; exact hroots0)
        h819_r0 hcR0Loc (by rw [succ_setVal_env_size, h818Sz]; exact hvI3Lt)
    let fr8_20 := (fr8_19.setVal vI3 (.int i)).succ
    -- nb8[20]: vNxtN = vI3 + v1N
    have hN8_20 := step_define_u256_addWrap (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_20) (rest := rest) (s := sLoc) (w := w1)
      ⟨h818B ▸ hnf, by show fr8_18s.body.blocks[fr8_18s.block]? = _; rw [h818B, h818Blk]; exact hnb8,
       by show nb8.statements[fr8_18s.stmt + 1 + 1]? = _; rw [h818St]; exact hSt8 20 _ rfl, rfl⟩
      (by rw [hl85V]; exact succ_setVal_env_self (fr := fr8_19) (by rw [succ_setVal_env_size, h818Sz]; exact hvI3Lt))
      (by rw [hr85V, succ_setVal_env_ne hnd8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1]; exact succ_setVal_env_self (fr := fr8_18s) (by rw [h818Sz]; exact hv1NLt))
      (by show isU256Val P fr8_18s.body l8_5.value = true; rw [h818B, hl85V]; exact htuI3)
      hi1_256 (by rw [succ_setVal_env_size, succ_setVal_env_size, h818Sz]; exact hvNxtNLt)
    let fr8_21 := (fr8_20.setVal vNxtN (.int ((i + 1 : Nat) : Int))).succ
    -- nb8[21]: vNxtF <- forward vNxtN
    have hN8_21 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_21) (rest := rest) (s := sLoc) (w := w1)
      ⟨h818B ▸ hnf, by show fr8_18s.body.blocks[fr8_18s.block]? = _; rw [h818B, h818Blk]; exact hnb8,
       by show nb8.statements[fr8_18s.stmt + 1 + 1 + 1]? = _; rw [h818St]; exact hSt8 21 _ rfl, rfl⟩
      (by rw [hfNxtV]; exact succ_setVal_env_self (fr := fr8_20) (by rw [succ_setVal_env_size, succ_setVal_env_size, h818Sz]; exact hvNxtNLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h818Sz]; exact hvNxtFLt)
    let fr8_22 := (fr8_21.setVal vNxtF (.int ((i + 1 : Nat) : Int))).succ
    have h822_r0 : fr8_22.roots[0]? = some (some (.cell cRoot0 [])) :=
      succ_setVal_root0 (h818B ▸ hroots0) hrt0Slot
        (succ_setVal_root0 (h818B ▸ hroots0) hrt0Slot
          (succ_setVal_root0 (h818B ▸ hroots0) hrt0Slot h819_r0))
    have hcR0LtLoc : cRoot0 < sLoc.cells.size := Nat.lt_of_lt_of_le hcR0LtS hckLoc.1
    -- nb8[22]: store root 0 <- vNxtF
    let s2 : InterpState := { sLoc with cells := sLoc.cells.set! cRoot0 (some (.int ((i + 1 : Nat) : Int))) }
    have hN8_22 : Steps P (specHost regionLen creations) I ⟨fr8_22 :: rest⟩ sLoc w1
        ⟨fr8_22.succ :: rest⟩ s2 w1 :=
      steps_store_rootK_ds
        ⟨h818B ▸ hnf, by show fr8_18s.body.blocks[fr8_18s.block]? = _; rw [h818B, h818Blk]; exact hnb8,
         by show nb8.statements[fr8_18s.stmt + 1 + 1 + 1 + 1]? = _; rw [h818St, ← hplR0eEq]; exact hSt8 22 _ rfl, rfl⟩
        (by show fr8_18s.body.roots[0]? = _; rw [h818B]; exact hroots0)
        h822_r0 (by
          rw [hsvNxtV]
          exact succ_setVal_env_self (fr := fr8_21)
            (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h818Sz]; exact hvNxtFLt))
        hcR0LtLoc
    let fr8_23 := fr8_22.succ
    -- nb8[23]: vU8 <- const unit
    have hN8_23 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_23) (rest := rest) (s := s2) (w := w1)
      ⟨h818B ▸ hnf, by show fr8_18s.body.blocks[fr8_18s.block]? = _; rw [h818B, h818Blk]; exact hnb8,
       by show nb8.statements[fr8_18s.stmt + 1 + 1 + 1 + 1 + 1]? = _; rw [h818St]; exact hSt8 23 _ rfl, rfl⟩
      hcu8 (by rw [show fr8_23.env.size = fr8_22.env.size from rfl, succ_setVal_env_size, succ_setVal_env_size,
        succ_setVal_env_size, succ_setVal_env_size, h818Sz]; exact hvU8Lt)
    let fr8_24 := (fr8_23.setVal vU8 unitValue).succ
    -- goto nb7!
    have hSt8End : nb8.statements[24]? = none := by rw [← Array.getElem?_toList, hss8]; rfl
    have hG7 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr8_24) (blk := nb8) (tgtBlk := nb7) (tgt := t7b)
      (rest := rest) (s := s2) (w := w1)
      (h818B ▸ hnf) (by show fr8_18s.body.blocks[fr8_18s.block]? = _; rw [h818B, h818Blk]; exact hnb8)
      (by show nb8.statements[fr8_18s.stmt + 1 + 1 + 1 + 1 + 1 + 1]? = none; rw [h818St]; exact hSt8End)
      rfl htm8 (by show fr8_18s.body.blocks[t7b.block]? = some nb7; rw [h818B, ht7bB]; exact hnb7) hp7 ht7bA
    let fr7_next_raw : Frame := { fr8_24 with block := t7b.block, stmt := 0, work := [] }
    obtain ⟨fr7_next, hfr7N_Eq, h7NF, h7NB, h7NBlk, h7NSt, h7NW, h7NPend, h7NRts, h7NSz, h7NEnv, h7NSess, h7NBor, _⟩ :=
      frame_seal_ds (fr := fr7_next_raw) (f := gN) (b := b) (blk := 7) (st := 0) (rs := fr7_next_raw.roots) (n := b.values.size)
        h818F h818B ht7bB rfl rfl h818Pend rfl
        (by simp [fr7_next_raw, fr8_24, fr8_23, fr8_22, fr8_21, fr8_20, fr8_19, Frame.succ, Frame.setVal, h818Sz])
    -- Compose all N steps of this iteration
    have hIterSteps : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr7_next :: rest⟩ s2 w1 := by
      have hA : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr8_0 :: rest⟩ s w := by
        rw [← hfr8_0Eq]; exact hN7_0.trans (.step hN7_1 (hN7_2.trans (.step hN7_3 (.single hBr8))))
      have hB : Steps P (specHost regionLen creations) I ⟨fr8_0 :: rest⟩ s w ⟨fr8_5s :: rest⟩ sLoc w := by
        rw [← hfr8_5Eq]; exact hN8_0.trans (hN8_1.trans (hN8_2.trans (.step hN8_3 (.single hN8_4))))
      have hC : Steps P (specHost regionLen creations) I ⟨fr8_5s :: rest⟩ sLoc w ⟨fr8_10s :: rest⟩ sLoc w := by
        rw [← hfr8_10Eq]; exact .step hN8_5 (.step hN8_6 (hN8_7.trans (.step hN8_8 (.single hN8_9))))
      have hD : Steps P (specHost regionLen creations) I ⟨fr8_10s :: rest⟩ sLoc w ⟨fr8_15s :: rest⟩ sLoc w := by
        rw [← hfr8_15Eq]; exact hN8_10.trans (.step hN8_11 (.step hN8_12 (.step hN8_13 (.single hN8_14))))
      have hE : Steps P (specHost regionLen creations) I ⟨fr8_15s :: rest⟩ sLoc w ⟨fr8_18s :: rest⟩ sLoc w1 := by
        rw [← hfr8_18Eq]; exact hN8_15.trans (hN8_16.trans hN8_17)
      have hF : Steps P (specHost regionLen creations) I ⟨fr8_18s :: rest⟩ sLoc w1 ⟨fr7_next :: rest⟩ s2 w1 := by
        rw [← hfr7N_Eq]; exact .step hN8_18 (hN8_19.trans (.step hN8_20 (.step hN8_21 (hN8_22.trans (.step hN8_23 (.single hG7))))))
      exact hA.trans (hB.trans (hC.trans (hD.trans (hE.trans hF))))
    -- Re-establish loop invariants for i + 1
    let envNext : HEnv := (((((envB6s.insert vOff2 (.int 256 (i * 32))).insert vDstOff (.int 256 (32 + i * 32))).insert
      vDstU (.int 256 (32 + i * 32))).insert vDstPtr (.ptr e.block (32 + i * 32))).insert vNext (.int 256 (i + 1)))
    have hrel2 : StRel G1 s2 w1 st1 := stRel_setCell_fresh hrel1Loc hnoObj
    have hcR0_2 : s2.cells[cRoot0]? = some (some (.int (i + 1))) := by
      simp [s2, Array.set!_eq_setIfInBounds, hcR0LtLoc]
    have hck2 : CellsKeep n0 s0 s2 G0 G1 :=
      cellsKeep_sameObjs (cellsKeep_setCell_above (cellsKeep_trans_pure hck hckLoc (Nat.le_trans hn0Sz hck.1)) hcRootGe) rfl
    have hwr1 : ∀ j < 32 + (i + 1) * 32, Written G1 e.block j := by
      intro j hj
      by_cases hj' : j < 32 + i * 32
      · obtain ⟨lo, hi, hmem, hlo, hhi⟩ := hwr j hj'
        exact ⟨lo, hi, List.mem_cons_of_mem _ hmem, hlo, hhi⟩
      · exact hwrNew j (by omega) (by omega)
    have hlenWord1 : Fe.Sem.bytesNat (w1.memory.readWithPadding e.addr 32) = len := by
      have hfitMem : e.addr + (32 + i * 32) + 32 ≤ w.memory.size := by
        have hin := (hrel.heap.inMem e he).2; omega
      change Fe.Sem.bytesNat (((Fe.Sem.natBytes lead 32).write 0 w.memory (e.addr + (32 + i * 32)) 32).readWithPadding e.addr 32) = len
      rw [readWithPadding_write_disjoint (by omega) hfitMem]; exact hlenWord
    have h7N_env_eq : fr7_next.env = fr8_24.env := h7NEnv
    have h823_env_eq : fr8_23.env = fr8_22.env := rfl
    have h7N_0 : fr7_next.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h7N_env_eq]
      dsimp only [fr8_24]
      rw [succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 26) rfl rfl (by decide)), h823_env_eq]
      dsimp only [fr8_22, fr8_21, fr8_20, fr8_19]
      rw [succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 25) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 24) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 23) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 0) (j := 22) rfl rfl (by decide))]; exact h818_0
    have h7N_len : fr7_next.env[vLenN]? = some (some (.int len)) := by
      rw [h7N_env_eq]
      dsimp only [fr8_24]
      rw [succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 26) rfl rfl (by decide)), h823_env_eq]
      dsimp only [fr8_22, fr8_21, fr8_20, fr8_19]
      rw [succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 25) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 24) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 23) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 1) (j := 22) rfl rfl (by decide))]; exact h818_len
    have h7N_enc : fr7_next.env[vEncN]? = some (some (.int encSz)) := by
      rw [h7N_env_eq]
      dsimp only [fr8_24]
      rw [succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 26) rfl rfl (by decide)), h823_env_eq]
      dsimp only [fr8_22, fr8_21, fr8_20, fr8_19]
      rw [succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 25) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 24) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 23) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 2) (j := 22) rfl rfl (by decide))]; exact h818_enc
    have h7N_ptr : fr7_next.env[vPtrN]? = some (some (.ptr e.addr)) := by
      rw [h7N_env_eq]
      dsimp only [fr8_24]
      rw [succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 26) rfl rfl (by decide)), h823_env_eq]
      dsimp only [fr8_22, fr8_21, fr8_20, fr8_19]
      rw [succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 25) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 24) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 23) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd8_orig (i := 3) (j := 22) rfl rfl (by decide))]; exact h818_ptr
    have hEvN_slot : evalOp envNext (.var vSlot) = some (.int 256 slot) := by
      simp only [envNext, envB6s, evalOp,
        env_get_ne (nodup_ne hndB_orig (i := 15) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 14) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 13) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 12) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 11) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 10) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 9) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 8) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 7) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 6) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 5) (j := 0) rfl rfl (by decide))]; exact hEvB0_slot
    have hEvN_len : evalOp envNext (.var vLen) = some (.int 256 len) := by
      simp only [envNext, envB6s, evalOp,
        env_get_ne (nodup_ne hndB_orig (i := 15) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 14) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 13) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 12) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 11) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 10) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 9) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 8) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 7) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 6) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 5) (j := 1) rfl rfl (by decide))]; exact hEvB0_len
    have hEvN_enc : evalOp envNext (.var vEncSz) = some (.int 256 encSz) := by
      simp only [envNext, envB6s, evalOp,
        env_get_ne (nodup_ne hndB_orig (i := 15) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 14) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 13) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 12) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 11) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 10) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 9) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 8) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 7) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 6) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 5) (j := 2) rfl rfl (by decide))]; exact hEvB0_enc
    have hEvN_ptr : evalOp envNext (.var vPtr) = some (.ptr e.block 0) := by
      simp only [envNext, evalOp,
        env_get_ne (nodup_ne hndB_orig (i := 15) (j := 3) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 14) (j := 3) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 13) (j := 3) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 12) (j := 3) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndB_orig (i := 11) (j := 3) rfl rfl (by decide))]; exact hEvB6_ptr
    have h7N_r0 : fr7_next.roots[0]? = some (some (.cell cRoot0 [])) := by
      rw [h7NRts]
      show fr8_24.roots[0]? = some (some (.cell cRoot0 []))
      exact succ_setVal_root0 (h818B ▸ hroots0) hrt0Slot h822_r0
    have h7N_sess : fr7_next.sessions = #[] := by
      rw [h7NSess]; change fr8_24.sessions = #[]
      have h1 : fr8_18s.sessions = #[] := by
        rw [h818Sess]; change fr8_15s.sessions = #[]
        rw [h815Sess]; change fr8_10s.sessions = #[]
        rw [h810Sess]; change fr8_5s.sessions = #[]
        rw [h85Sess]; change fr8_0.sessions = #[]
        rw [h80Sess]; exact hfrSess
      exact h1
    have h7N_bor : fr7_next.borrows = #[] := by
      rw [h7NBor]; change fr8_24.borrows = #[]
      have h1 : fr8_18s.borrows = #[] := by
        rw [h818Bor]; change fr8_15s.borrows = #[]
        rw [h815Bor]; change fr8_10s.borrows = #[]
        rw [h810Bor]; change fr8_5s.borrows = #[]
        rw [h85Bor]; change fr8_0.borrows = #[]
        rw [h80Bor]; exact hfrBor
      exact h1
    obtain ⟨G', s', w', st', env', fr', hG1Le', hsp', hrel', he', hck', hwr', hlenWord',
      hEvL', hEvP', hEvE', hblks', hSteps', hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11⟩ :=
      ih (i + 1) G1 s2 w1 st1 o envNext bidLoopBody fr7_next (by omega)
        (.inr ⟨rfl, by simp only [envNext, evalOp, Std.TreeMap.getElem?_insert_self]⟩)
        hEvN_slot hEvN_len hEvN_enc hEvN_ptr
        hrel2 he (W.le_trans hG0 hG1Le) hsp hnoObj hwr1 hlenWord1 hck2 hcR0_2
        h7NF h7NB h7NBlk h7NSt h7NW h7NPend h7NSz h7N_r0 h7N_sess h7N_bor
        h7N_0 h7N_len h7N_enc h7N_ptr hblksNext
    exact ⟨G', s', w', st', env', fr', W.le_trans hG1Le hG1Le', hsp', hrel', he', hck', hwr', hlenWord',
      hEvL', hEvP', hEvE', hblks', hIterSteps.trans hSteps', hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9, hF10, hF11⟩

/-! ## Section 4: Short Branch (`bShort`..`bSJoin` + `nb1`,`nb4`,`nb5`,`nb6`) and Main `dynStringLoad_sound` -/

private theorem step_define_u256_bitAnd {P : Program} {host : Fe.Host.Host Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId}
    {lo ro : Fe.IR.Operand} {a b : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.binary .bitAnd lo ro)⟩)
    (hl : fr.env[lo.value]? = some (some (.int a)))
    (hr : fr.env[ro.value]? = some (some (.int b)))
    (htl : isU256Val P fr.body lo.value = true)
    (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) (hv : v < fr.env.size) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.int ((a &&& b : Nat) : Int))).succ :: rest⟩ s w :=
  step_define_u256_bin hat hl hr htl (binaryValue_u256_bitAnd (isU256Val_ty htl) ha hb) hv

private theorem dynStringLoad_short {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {f : HFunc} {gN : FuncId} {b : Body}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {e : HeapEntry} {slot0 len encSz : Nat} {rest : List Frame}
    {env : HEnv} {prev : Option Nat}
    {bidShort bidSNonZero bidSZero bidSJoin bidRet : Nat}
    {bShort bSNonZero bSZero bSJoin : HBlock}
    {vSlot0 vLen vEncSz vPtr vEqZ vNeZ vP32 vLead : Nat} {lbU stwU : String}
    {fr : Frame} {nb1 nb3 nb4 nb5 nb6 : Block} {vS0F vLenN vEncN vPtrN : Nat}
    {sid1_0 v0_1 sid1_1 vNe1 : Nat} {c0_1 : SConst} {l1_1 r1_1 cnd1 : Fe.IR.Operand} {t4 t5 : Successor}
    {sid4_0 v32_4 sid4_1 vP32N sid4_2 vLbN sid4_3 vSwN sid4_4 vF4 : Nat}
    {c32_4 : SConst} {csO4 csL4 csSw4 : String} {offN4 lbN stwN : FuncId}
    {aO4 aL4 aSw4 : Array Fe.IR.Operand} {eO4 eL4 eSw4 : Array EffectArg} {fSw4 : Fe.IR.Operand} {t6a : Successor}
    {sid5_0 vU5 sid5_1 vUF5 : Nat} {cu5 : SConst} {fu5 : Fe.IR.Operand} {t6b : Successor}
    {p6 sid6_0 vF6 : Nat} {fp6 : Fe.IR.Operand} {t3a : Successor}
    (hrel : StRel G s w st) (he : e ∈ G.heap)
    (hslot0 : slot0 < 2 ^ 256) (hlen32 : len < 32)
    (hencEq : encSz = 32 + wordCount len * 32) (heLen : e.len = encSz)
    (hwr : ∀ j < 32, Written G e.block j)
    (hlenWord : Fe.Sem.bytesNat (w.memory.readWithPadding e.addr 32) = len)
    -- U side
    (hEvS0 : evalOp env (.var vSlot0) = some (.int 256 slot0))
    (hEvLen : evalOp env (.var vLen) = some (.int 256 len))
    (hEvEnc : evalOp env (.var vEncSz) = some (.int 256 encSz))
    (hEvPtr : evalOp env (.var vPtr) = some (.ptr e.block 0))
    (hbShort : f.block? bidShort = some bShort) (hbShortP : bShort.phis = [])
    (hbShortB : bShort.body =
      [⟨[(vEqZ, .int 1)], .base (.cmp .eq (.var vLen) (.imm 256 0))⟩,
       ⟨[(vNeZ, .int 1)], .base (.isZero (.var vEqZ))⟩])
    (hbShortT : bShort.term = .base (.br (.var vNeZ) bidSNonZero bidSZero))
    (hndS : [vSlot0, vLen, vEncSz, vPtr, vEqZ, vNeZ].Nodup)
    (hbSNZ : f.block? bidSNonZero = some bSNonZero) (hbSNZP : bSNonZero.phis = [])
    (hbSNZB : bSNonZero.body =
      [⟨[(vP32, .int 256)], .base (.bin .add (.var vPtr) (.imm 256 32))⟩,
       ⟨[(vLead, .int 256)], .base (.call lbU [.var vSlot0, .var vLen])⟩,
       ⟨[], .base (.call stwU [.var vP32, .var vLead])⟩])
    (hbSNZT : bSNonZero.term = .base (.jump bidSJoin))
    (hndNZ : [vSlot0, vLen, vEncSz, vPtr, vP32, vLead].Nodup)
    (hbSZ : f.block? bidSZero = some bSZero) (hbSZP : bSZero.phis = []) (hbSZB : bSZero.body = [])
    (hbSZT : bSZero.term = .base (.jump bidSJoin))
    (hbSJ : f.block? bidSJoin = some bSJoin) (hbSJP : bSJoin.phis = []) (hbSJB : bSJoin.body = [])
    (hbSJT : bSJoin.term = .base (.jump bidRet))
    (hblks : ExecBlocks S I f env prev bidShort st o)
    -- N side
    (hnf : NoFlags b)
    (hnb1 : b.blocks[1]? = some nb1) (hnb3 : b.blocks[3]? = some nb3) (hp3 : nb3.params = #[])
    (hnb4 : b.blocks[4]? = some nb4) (hp4 : nb4.params = #[])
    (hnb5 : b.blocks[5]? = some nb5) (hp5 : nb5.params = #[])
    (hnb6 : b.blocks[6]? = some nb6)
    (hss1 : nb1.statements.toList =
      [⟨sid1_0, .define v0_1 (.const c0_1)⟩, ⟨sid1_1, .define vNe1 (.binary (.comp .notEq) l1_1 r1_1)⟩])
    (htm1 : nb1.terminator = .branch cnd1 t4 t5)
    (hv01Lt : v0_1 < b.values.size) (hvNe1Lt : vNe1 < b.values.size)
    (hnd1 : [0, vS0F, vLenN, vEncN, vPtrN, v0_1, vNe1].Nodup)
    (htuLenN : isU256Val P b vLenN = true)
    (hc01 : sconstInt? P c0_1 = some 0) (hl11 : l1_1.value = vLenN) (hr11 : r1_1.value = v0_1)
    (hcnd1 : cnd1.value = vNe1) (ht4B : t4.block = 4) (ht4A : t4.args = #[])
    (ht5B : t5.block = 5) (ht5A : t5.args = #[])
    (hss4 : nb4.statements.toList =
      [⟨sid4_0, .define v32_4 (.const c32_4)⟩,
       ⟨sid4_1, .define vP32N (.call csO4 offN4 aO4 eO4)⟩,
       ⟨sid4_2, .define vLbN (.call csL4 lbN aL4 eL4)⟩,
       ⟨sid4_3, .define vSwN (.call csSw4 stwN aSw4 eSw4)⟩,
       ⟨sid4_4, .define vF4 (.forward fSw4)⟩])
    (htm4 : nb4.terminator = .goto t6a)
    (hv324Lt : v32_4 < b.values.size) (hvP32NLt : vP32N < b.values.size)
    (hvLbNLt : vLbN < b.values.size) (hvSwNLt : vSwN < b.values.size) (hvF4Lt : vF4 < b.values.size)
    (hnd4 : [0, vS0F, vLenN, vEncN, vPtrN, v32_4, vP32N, vLbN, vSwN, vF4].Nodup)
    (hc324 : sconstInt? P c32_4 = some 32) (hoff4Ok : isPtrOffsetBytesN P offN4 = true)
    (haO4 : callArgsIs aO4 eO4 [vPtrN, v32_4] = true)
    (haL4 : callArgsIs aL4 eL4 [vS0F, vLenN] = true)
    (haSw4 : callArgsIs aSw4 eSw4 [vP32N, vLbN] = true)
    (hfSw4 : fSw4.value = vSwN) (ht6aB : t6a.block = 6) (ht6aA : argVals t6a.args = [vF4])
    (hss5 : nb5.statements.toList = [⟨sid5_0, .define vU5 (.const cu5)⟩, ⟨sid5_1, .define vUF5 (.forward fu5)⟩])
    (htm5 : nb5.terminator = .goto t6b)
    (hvU5Lt : vU5 < b.values.size) (hvUF5Lt : vUF5 < b.values.size)
    (hnd5 : [vLenN, vEncN, vPtrN, vU5, vUF5].Nodup)
    (hcu5 : sconstUnitIs cu5 = true) (hfu5 : fu5.value = vU5)
    (ht6bB : t6b.block = 6) (ht6bA : argVals t6b.args = [vUF5])
    (hp6 : nb6.params.toList = [p6])
    (hss6 : nb6.statements.toList = [⟨sid6_0, .define vF6 (.forward fp6)⟩])
    (htm6 : nb6.terminator = .goto t3a)
    (hp6Lt : p6 < b.values.size) (hvF6Lt : vF6 < b.values.size)
    (hnd6 : [vLenN, vEncN, vPtrN, p6, vF6].Nodup)
    (hfp6 : fp6.value = p6) (ht3aB : t3a.block = 3) (ht3aA : t3a.args = #[])
    (hfrF : fr.func = gN) (hfrB : fr.body = b) (hfrBlk : fr.block = 1) (hfrSt : fr.stmt = 0)
    (hfrW : fr.work = []) (hfrPend : fr.pending = none) (hfrSz : fr.env.size = b.values.size)
    (hfrSess : fr.sessions = #[]) (hfrBor : fr.borrows = #[])
    (hfrS0 : fr.env[vS0F]? = some (some (.int slot0)))
    (hfrLen : fr.env[vLenN]? = some (some (.int len)))
    (hfrEnc : fr.env[vEncN]? = some (some (.int encSz)))
    (hfrPtr : fr.env[vPtrN]? = some (some (.ptr e.addr)))
    -- Callees
    (hlbOk : leadingBytesOk P S.module lbU lbN = true)
    (hstwOk : abiStoreWordOk P S.module stwU stwN = true) :
    ∃ (G' : W) (w' : World) (st' : Fe.Sonatina.H.State) (env' : HEnv) (fr' : Frame),
      G ≤ G' ∧ G'.spent = G.spent ∧ G'.objs = G.objs ∧
      StRel G' s w' st' ∧ e ∈ G'.heap ∧
      (∀ j < encSz, Written G' e.block j) ∧
      Fe.Sem.bytesNat (w'.memory.readWithPadding e.addr 32) = len ∧
      evalOp env' (.var vLen) = some (.int 256 len) ∧
      evalOp env' (.var vPtr) = some (.ptr e.block 0) ∧
      evalOp env' (.var vEncSz) = some (.int 256 encSz) ∧
      ExecBlocks S I f env' (some bidSJoin) bidRet st' o ∧
      Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s w' ∧
      fr'.body = b ∧ fr'.block = 3 ∧ fr'.stmt = 0 ∧ fr'.work = [] ∧
      fr'.pending = none ∧ fr'.env.size = b.values.size ∧
      fr'.sessions = #[] ∧ fr'.borrows = #[] ∧
      fr'.env[vLenN]? = some (some (.int len)) ∧
      fr'.env[vEncN]? = some (some (.int encSz)) ∧
      fr'.env[vPtrN]? = some (some (.ptr e.addr)) := by
  have hp6Arr : nb6.params = #[p6] := by have := congrArg List.toArray hp6; simpa using this
  have hSt1 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid1_0, .define v0_1 (.const c0_1)⟩, ⟨sid1_1, .define vNe1 (.binary (.comp .notEq) l1_1 r1_1)⟩][k]? = some st_k) →
      nb1.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss1]; exact hk
  have hSt1End : nb1.statements[2]? = none := by rw [← Array.getElem?_toList, hss1]; rfl
  -- Step nb1[0..1]
  have hN1_0 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr) (rest := rest) (s := s) (w := w)
    ⟨hfrB ▸ hnf, by rw [hfrB, hfrBlk]; exact hnb1, by rw [hfrSt]; exact hSt1 0 _ rfl, hfrW⟩
    hc01 (by decide) (by rw [hfrSz]; exact hv01Lt)
  let fr1_1 := (fr.setVal v0_1 (.int 0)).succ
  have hN1_1 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr1_1) (rest := rest) (s := s) (w := w)
    ⟨hfrB ▸ hnf, by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb1,
     by show nb1.statements[fr.stmt + 1]? = _; rw [hfrSt]; exact hSt1 1 _ rfl, rfl⟩
    (by rw [hl11, succ_setVal_env_ne (nodup_ne hnd1 (i := 2) (j := 5) rfl rfl (by decide))]; exact hfrLen)
    (by rw [hr11]; exact succ_setVal_env_self (fr := fr) (by rw [hfrSz]; exact hv01Lt))
    (by show isU256Val P fr.body l1_1.value = true; rw [hfrB, hl11]; exact htuLenN)
    (by rw [succ_setVal_env_size, hfrSz]; exact hvNe1Lt)
  -- Helper to step nb6 -> nb3 given a frame entering nb6
  have hStep6 : ∀ {w' : World} {fr6 : Frame},
      fr6.body = b → fr6.block = 6 → fr6.stmt = 0 → fr6.work = [] →
      fr6.pending = none → fr6.env.size = b.values.size →
      fr6.sessions = #[] → fr6.borrows = #[] →
      fr6.env[p6]? = some (some unitValue) →
      fr6.env[vLenN]? = some (some (.int len)) →
      fr6.env[vEncN]? = some (some (.int encSz)) →
      fr6.env[vPtrN]? = some (some (.ptr e.addr)) →
      ∃ fr3, Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ s w' ⟨fr3 :: rest⟩ s w' ∧
        fr3.body = b ∧ fr3.block = 3 ∧ fr3.stmt = 0 ∧ fr3.work = [] ∧
        fr3.pending = none ∧ fr3.env.size = b.values.size ∧
        fr3.sessions = #[] ∧ fr3.borrows = #[] ∧
        fr3.env[vLenN]? = some (some (.int len)) ∧
        fr3.env[vEncN]? = some (some (.int encSz)) ∧
        fr3.env[vPtrN]? = some (some (.ptr e.addr)) := by
    intro w' fr6 h6B h6Blk h6St h6W h6Pend h6Sz h6Sess h6Bor h6P h6Len h6Enc h6Ptr
    have hN6_0 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr6) (rest := rest) (s := s) (w := w')
      ⟨h6B ▸ hnf, by rw [h6B, h6Blk]; exact hnb6, by rw [h6St, ← Array.getElem?_toList, hss6]; rfl, h6W⟩
      (by rw [hfp6]; exact h6P) (by rw [h6Sz]; exact hvF6Lt)
    let fr6_1 := (fr6.setVal vF6 unitValue).succ
    have hG3 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr6_1) (blk := nb6) (tgtBlk := nb3) (tgt := t3a) (rest := rest) (s := s) (w := w')
      (h6B ▸ hnf) (by show fr6.body.blocks[fr6.block]? = _; rw [h6B, h6Blk]; exact hnb6)
      (by show nb6.statements[fr6.stmt + 1]? = none; rw [h6St, ← Array.getElem?_toList, hss6]; rfl)
      rfl htm6 (by show fr6.body.blocks[t3a.block]? = some nb3; rw [h6B, ht3aB]; exact hnb3) hp3 ht3aA
    refine ⟨{ fr6_1 with block := t3a.block, stmt := 0, work := [] }, .step hN6_0 (.single hG3),
      h6B, ht3aB, rfl, rfl, h6Pend, by rw [show ({ fr6_1 with block := t3a.block, stmt := 0, work := [] } : Frame).env.size = fr6_1.env.size from rfl, succ_setVal_env_size, h6Sz],
      h6Sess, h6Bor,
      by change fr6_1.env[vLenN]? = _; rw [succ_setVal_env_ne (nodup_ne hnd6 (i := 0) (j := 4) rfl rfl (by decide))]; exact h6Len,
      by change fr6_1.env[vEncN]? = _; rw [succ_setVal_env_ne (nodup_ne hnd6 (i := 1) (j := 4) rfl rfl (by decide))]; exact h6Enc,
      by change fr6_1.env[vPtrN]? = _; rw [succ_setVal_env_ne (nodup_ne hnd6 (i := 2) (j := 4) rfl rfl (by decide))]; exact h6Ptr⟩
  -- Step U bShort
  obtain ⟨boS, hbmS, hresS⟩ := hblocks_step_body hbShort hbShortP hblks
  rw [hbShortB] at hbmS
  by_cases hlen0 : len = 0
  · subst hlen0
    have henc32 : encSz = 32 := by rw [hencEq]; unfold wordCount; omega
    -- U: eq 0 -> 1, isZero 1 -> 0, br false -> bSZero -> bSJoin -> bRet
    obtain ⟨envS1, hbvS1, hbmS2⟩ := hbody_step_ok_ds (vals := [.int 1 1]) (st1 := st) hbmS (by
      simp only [stepInst, evalOp, show env[vLen]? = some (.int 256 0) from hEvLen,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, beq_self_eq_true, ↓reduceIte])
    have henvS1 := bindVals_one_eq hbvS1; subst henvS1
    obtain ⟨envS2, hbvS2, hbmS3⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st) hbmS2 (by
      simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, ↓reduceIte]; rfl)
    have henvS2 := bindVals_one_eq hbvS2; subst henvS2
    have hboS := hbody_nil_eq hbmS3; subst hboS
    dsimp only at hresS
    have hblksZ := hblocks_br_next_ds (cond := false) hbShortT
      (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hresS
    simp only [Bool.false_eq_true, ↓reduceIte] at hblksZ
    obtain ⟨boZ, hbmZ, hresZ⟩ := hblocks_step_body hbSZ hbSZP hblksZ
    rw [hbSZB] at hbmZ; have hboZ := hbody_nil_eq hbmZ; subst hboZ; dsimp only at hresZ
    have hblksJ := hblocks_jump_next_ds hbSZT hresZ
    obtain ⟨boJ, hbmJ, hresJ⟩ := hblocks_step_body hbSJ hbSJP hblksJ
    rw [hbSJB] at hbmJ; have hboJ := hbody_nil_eq hbmJ; subst hboJ; dsimp only at hresJ
    have hblksR := hblocks_jump_next_ds hbSJT hresJ
    -- N: nb1 (notEq false) -> nb5 -> nb6 -> nb3
    have hcmpF : Fe.Sem.IntTy.compare .notEq ((0 : Nat) : Int) ((0 : Nat) : Int) = false := by simp [Fe.Sem.IntTy.compare]
    rw [hcmpF] at hN1_1
    let fr1_2 := (fr1_1.setVal vNe1 (.bool false)).succ
    have hBr5 : StepTo P (specHost regionLen creations) I ⟨fr1_2 :: rest⟩ s w
        ⟨{ fr1_2 with block := 5, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr1_2) (blk := nb1) (tgtBlk := nb5) (cnd := cnd1) (tT := t4) (tF := t5) (cond := false)
        (rest := rest) (s := s) (w := w)
        (hfrB ▸ hnf) (by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb1)
        (by show nb1.statements[fr.stmt + 1 + 1]? = none; rw [hfrSt]; exact hSt1End) rfl htm1
        (by rw [hcnd1]; exact succ_setVal_env_self (fr := fr1_1) (by rw [succ_setVal_env_size, hfrSz]; exact hvNe1Lt))
        (by show fr.body.blocks[t5.block]? = some nb5; rw [hfrB, ht5B]; exact hnb5) hp5 ht5A
      simpa [ht5B] using h
    let fr5_0 : Frame := { fr1_2 with block := 5, stmt := 0, work := [] }
    have hN5_0 := step_define_constUnit_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr5_0) (rest := rest) (s := s) (w := w)
      ⟨hfrB ▸ hnf, by show fr.body.blocks[5]? = _; rw [hfrB]; exact hnb5,
       by rw [← Array.getElem?_toList, hss5]; rfl, rfl⟩
      hcu5 (by show fr1_2.env.size > vU5; simp only [fr1_2, fr1_1, succ_setVal_env_size, hfrSz]; exact hvU5Lt)
    let fr5_1 := (fr5_0.setVal vU5 unitValue).succ
    have hN5_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr5_1) (rest := rest) (s := s) (w := w)
      ⟨hfrB ▸ hnf, by show fr.body.blocks[5]? = _; rw [hfrB]; exact hnb5,
       by show nb5.statements[1]? = _; rw [← Array.getElem?_toList, hss5]; rfl, rfl⟩
      (by rw [hfu5]; exact succ_setVal_env_self (fr := fr5_0) (by show fr1_2.env.size > vU5; simp only [fr1_2, fr1_1, succ_setVal_env_size, hfrSz]; exact hvU5Lt))
      (by rw [succ_setVal_env_size]; show fr1_2.env.size > vUF5; simp only [fr1_2, fr1_1, succ_setVal_env_size, hfrSz]; exact hvUF5Lt)
    let fr5_2 := (fr5_1.setVal vUF5 unitValue).succ
    obtain ⟨arg5, harg5Arr, harg5V⟩ : ∃ op, t6b.args = #[op] ∧ op.value = vUF5 := by
      unfold argVals at ht6bA
      cases h : t6b.args.toList with
      | nil => simp [h] at ht6bA
      | cons op tl => cases tl with | cons _ _ => simp [h] at ht6bA | nil =>
        simp [h] at ht6bA; exact ⟨op, by have := congrArg List.toArray h; simpa using this, ht6bA⟩
    have hG6 := step_goto_one_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr5_2) (blk := nb5) (tgtBlk := nb6) (tgt := t6b) (p0 := p6) (argOp := arg5) (val := unitValue)
      (rest := rest) (s := s) (w := w)
      (hfrB ▸ hnf) (by show fr.body.blocks[5]? = _; rw [hfrB]; exact hnb5)
      (by show nb5.statements[2]? = none; rw [← Array.getElem?_toList, hss5]; rfl) rfl htm5
      (by show fr.body.blocks[t6b.block]? = some nb6; rw [hfrB, ht6bB]; exact hnb6) hp6Arr harg5Arr
      (by
        rw [harg5V]
        exact succ_setVal_env_self (fr := fr5_1)
          (by rw [succ_setVal_env_size]; show fr1_2.env.size > vUF5; simp only [fr1_2, fr1_1, succ_setVal_env_size, hfrSz]; exact hvUF5Lt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size]; show fr1_2.env.size > p6; simp only [fr1_2, fr1_1, succ_setVal_env_size, hfrSz]; exact hp6Lt)
    let fr6_0 : Frame := { fr5_2.setVal p6 unitValue with block := t6b.block, stmt := 0, work := [] }
    have h52Sz : fr5_2.env.size = b.values.size := by
      simp only [fr5_2, fr5_1, fr5_0, fr1_2, fr1_1, succ_setVal_env_size, hfrSz]
    have h12_len : fr1_2.env[vLenN]? = some (some (.int 0)) := by
      rw [succ_setVal_env_ne (nodup_ne hnd1 (i := 2) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd1 (i := 2) (j := 5) rfl rfl (by decide))]; exact hfrLen
    have h12_enc : fr1_2.env[vEncN]? = some (some (.int encSz)) := by
      rw [succ_setVal_env_ne (nodup_ne hnd1 (i := 3) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd1 (i := 3) (j := 5) rfl rfl (by decide))]; exact hfrEnc
    have h12_ptr : fr1_2.env[vPtrN]? = some (some (.ptr e.addr)) := by
      rw [succ_setVal_env_ne (nodup_ne hnd1 (i := 4) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd1 (i := 4) (j := 5) rfl rfl (by decide))]; exact hfrPtr
    have h60Env : fr6_0.env = (fr5_2.setVal p6 unitValue).env := rfl
    obtain ⟨fr3, hSteps6, h3B, h3Blk, h3St, h3W, h3P, h3Sz, h3Sess, h3Bor, h3Len, h3Enc, h3Ptr⟩ :=
      hStep6 (w' := w) (fr6 := fr6_0) hfrB ht6bB rfl rfl hfrPend
        (by rw [h60Env, setVal_env_size, h52Sz])
        hfrSess hfrBor
        (by rw [h60Env]; exact setVal_env_self (by rw [h52Sz]; exact hp6Lt))
        (by rw [h60Env, setVal_env_ne (nodup_ne hnd6 (i := 0) (j := 3) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd5 (i := 0) (j := 4) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd5 (i := 0) (j := 3) rfl rfl (by decide))]; exact h12_len)
        (by rw [h60Env, setVal_env_ne (nodup_ne hnd6 (i := 1) (j := 3) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd5 (i := 1) (j := 4) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd5 (i := 1) (j := 3) rfl rfl (by decide))]; exact h12_enc)
        (by rw [h60Env, setVal_env_ne (nodup_ne hnd6 (i := 2) (j := 3) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd5 (i := 2) (j := 4) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd5 (i := 2) (j := 3) rfl rfl (by decide))]; exact h12_ptr)
    exact ⟨G, w, st, (env.insert vEqZ (.int 1 1)).insert vNeZ (.int 1 0), fr3,
      W.le_refl G, rfl, rfl, hrel, he, by rw [henc32]; exact hwr, hlenWord,
      by simp only [evalOp, env_get_ne (nodup_ne hndS (i := 5) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndS (i := 4) (j := 1) rfl rfl (by decide))]; exact hEvLen,
      by simp only [evalOp, env_get_ne (nodup_ne hndS (i := 5) (j := 3) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndS (i := 4) (j := 3) rfl rfl (by decide))]; exact hEvPtr,
      by simp only [evalOp, env_get_ne (nodup_ne hndS (i := 5) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndS (i := 4) (j := 2) rfl rfl (by decide))]; exact hEvEnc,
      hblksR, .step hN1_0 (.step hN1_1 (.step hBr5 (.step hN5_0 (.step hN5_1 (.step hG6 hSteps6))))),
      h3B, h3Blk, h3St, h3W, h3P, h3Sz, h3Sess, h3Bor, h3Len, h3Enc, h3Ptr⟩
  · -- len ≠ 0, 0 < len < 32 => wordCount len = 1, encSz = 64
    have henc64 : encSz = 64 := by rw [hencEq]; unfold wordCount; omega
    -- U: eq 0 -> 0, isZero 0 -> 1, br true -> bSNonZero -> bSJoin -> bRet
    obtain ⟨envS1, hbvS1, hbmS2⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st) hbmS (by
      simp only [stepInst, evalOp, show env[vLen]? = some (.int 256 len) from hEvLen,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
        Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, beq_eq_false_iff_ne.mpr hlen0,
        Bool.false_eq_true, ↓reduceIte]; rfl)
    have henvS1 := bindVals_one_eq hbvS1; subst henvS1
    obtain ⟨envS2, hbvS2, hbmS3⟩ := hbody_step_ok_ds (vals := [.int 1 1]) (st1 := st) hbmS2 (by
      simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word, ↓reduceIte]; rfl)
    have henvS2 := bindVals_one_eq hbvS2; subst henvS2
    have hboS := hbody_nil_eq hbmS3; subst hboS
    dsimp only at hresS
    have hblksNZ := hblocks_br_next_ds (cond := true) hbShortT
      (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, ↓reduceIte]) hresS
    simp only [↓reduceIte] at hblksNZ
    obtain ⟨boNZ, hbmNZ, hresNZ⟩ := hblocks_step_body hbSNZ hbSNZP hblksNZ
    rw [hbSNZB] at hbmNZ
    let envNZ0 : HEnv := (env.insert vEqZ (.int 1 0)).insert vNeZ (.int 1 1)
    have hNZ0_s0 : envNZ0[vSlot0]? = some (.int 256 slot0) := by
      simp only [envNZ0, env_get_ne (nodup_ne hndS (i := 5) (j := 0) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndS (i := 4) (j := 0) rfl rfl (by decide))]; exact hEvS0
    have hNZ0_len : envNZ0[vLen]? = some (.int 256 len) := by
      simp only [envNZ0, env_get_ne (nodup_ne hndS (i := 5) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndS (i := 4) (j := 1) rfl rfl (by decide))]; exact hEvLen
    have hNZ0_enc : envNZ0[vEncSz]? = some (.int 256 encSz) := by
      simp only [envNZ0, env_get_ne (nodup_ne hndS (i := 5) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndS (i := 4) (j := 2) rfl rfl (by decide))]; exact hEvEnc
    have hNZ0_ptr : envNZ0[vPtr]? = some (.ptr e.block 0) := by
      simp only [envNZ0, env_get_ne (nodup_ne hndS (i := 5) (j := 3) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndS (i := 4) (j := 3) rfl rfl (by decide))]; exact hEvPtr
    -- bSNonZero[0]: vP32 = vPtr + 32 -> .ptr e.block 32
    obtain ⟨envNZ1, hbvNZ1, hbmNZ2⟩ := hbody_step_ok_ds (vals := [.ptr e.block 32]) (st1 := st) hbmNZ (by
      show stepInst S.ctx I envNZ0 st _ = _
      simp only [stepInst, evalOp, hNZ0_ptr, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
        Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.ptrBin,
        Option.getD_some, ↓reduceIte]; rfl)
    have henvNZ1 := bindVals_one_eq hbvNZ1; subst henvNZ1
    -- bSNonZero[1]: vLead = leading_bytes(vSlot0, vLen)
    let lead := solStringLeadingBytes slot0 len
    obtain ⟨oLb, hcLb, hbmNZ3⟩ := hbody_call_out_ds (vs := [.int 256 slot0, .int 256 len]) hbmNZ2 (by
      show [Fe.Sonatina.Operand.var vSlot0, Fe.Sonatina.Operand.var vLen].mapM
        (evalOp (envNZ0.insert vP32 (.ptr e.block 32))) = _
      simp only [List.mapM_cons, List.mapM_nil, evalOp,
        env_get_ne (nodup_ne hndNZ (i := 4) (j := 0) rfl rfl (by decide)), hNZ0_s0,
        env_get_ne (nodup_ne hndNZ (i := 4) (j := 1) rfl rfl (by decide)), hNZ0_len, pure_bind]; rfl)
    have ⟨hoLb, hleadLt, _⟩ := leadingBytes_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := []) hlbOk hslot0 (by omega) hcLb
    subst hoLb
    obtain ⟨envNZ2, hbvNZ2, hbmNZ4⟩ := hbmNZ3
    have henvNZ2 := bindVals_one_eq hbvNZ2; subst henvNZ2
    -- bSNonZero[2]: store_word(vP32, vLead)
    obtain ⟨oSw, hcSw, hbmNZ5⟩ := hbody_call_out_ds (vs := [.ptr e.block 32, .int 256 lead]) hbmNZ4 (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp,
        env_get_ne (nodup_ne hndNZ (i := 5) (j := 4) rfl rfl (by decide)),
        Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
    have hswRes := abiStoreWord_sound (regionLen := regionLen) (creations := creations) (I := I)
      (e := e) (b := e.block) (off := 32) (val := lead) (rest := [])
      hstwOk hrel he rfl (by omega) hleadLt hcSw
    obtain ⟨hoSw, hG1Le, hrel1, hwrNew, _⟩ := hswRes
    let w1 : World := { w with memory := (Fe.Sem.natBytes lead 32).write 0 w.memory (e.addr + 32) 32 }
    let st1 : Fe.Sonatina.H.State := st.write (.at e.block 32) (Fe.Sonatina.H.Val.int 256 lead).cells
    let G1 : W := { G with written := (e.block, 32, 32 + 32) :: G.written }
    subst hoSw
    obtain ⟨envNZ3, hbvNZ3, hbmNZ6⟩ := hbmNZ5
    have henvNZ3 : envNZ3 = (envNZ0.insert vP32 (.ptr e.block 32)).insert vLead (.int 256 lead) := by
      simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
        Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at hbvNZ3
      exact hbvNZ3.symm
    subst henvNZ3
    have hboNZ := hbody_nil_eq hbmNZ6; subst hboNZ
    dsimp only at hresNZ
    have hblksJ := hblocks_jump_next_ds hbSNZT hresNZ
    obtain ⟨boJ, hbmJ, hresJ⟩ := hblocks_step_body hbSJ hbSJP hblksJ
    rw [hbSJB] at hbmJ; have hboJ := hbody_nil_eq hbmJ; subst hboJ; dsimp only at hresJ
    have hblksR := hblocks_jump_next_ds hbSJT hresJ
    -- N: nb1 (notEq true) -> nb4 -> nb6 -> nb3
    have hcmpT : Fe.Sem.IntTy.compare .notEq (len : Int) ((0 : Nat) : Int) = true := by
      simp [Fe.Sem.IntTy.compare]; omega
    rw [hcmpT] at hN1_1
    let fr1_2 := (fr1_1.setVal vNe1 (.bool true)).succ
    have hBr4 : StepTo P (specHost regionLen creations) I ⟨fr1_2 :: rest⟩ s w
        ⟨{ fr1_2 with block := 4, stmt := 0, work := [] } :: rest⟩ s w := by
      have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr1_2) (blk := nb1) (tgtBlk := nb4) (cnd := cnd1) (tT := t4) (tF := t5) (cond := true)
        (rest := rest) (s := s) (w := w)
        (hfrB ▸ hnf) (by show fr.body.blocks[fr.block]? = _; rw [hfrB, hfrBlk]; exact hnb1)
        (by show nb1.statements[fr.stmt + 1 + 1]? = none; rw [hfrSt]; exact hSt1End) rfl htm1
        (by rw [hcnd1]; exact succ_setVal_env_self (fr := fr1_1) (by rw [succ_setVal_env_size, hfrSz]; exact hvNe1Lt))
        (by show fr.body.blocks[t4.block]? = some nb4; rw [hfrB, ht4B]; exact hnb4) hp4 ht4A
      simpa [ht4B] using h
    let fr4_0_raw : Frame := { fr1_2 with block := 4, stmt := 0, work := [] }
    obtain ⟨fr4_0, hfr4_0Eq, h40F, h40B, h40Blk, h40St, h40W, h40Pend, _, h40Sz, h40Env, h40Sess, h40Bor, _⟩ :=
      frame_seal_ds (fr := fr4_0_raw) (f := gN) (b := b) (blk := 4) (st := 0) (rs := fr4_0_raw.roots) (n := b.values.size)
        hfrF hfrB rfl rfl rfl hfrPend rfl (by simp [fr4_0_raw, fr1_2, fr1_1, hfrSz])
    have h40_s0 : fr4_0.env[vS0F]? = some (some (.int slot0)) := by
      rw [h40Env, succ_setVal_env_ne (nodup_ne hnd1 (i := 1) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd1 (i := 1) (j := 5) rfl rfl (by decide))]; exact hfrS0
    have h40_len : fr4_0.env[vLenN]? = some (some (.int len)) := by
      rw [h40Env, succ_setVal_env_ne (nodup_ne hnd1 (i := 2) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd1 (i := 2) (j := 5) rfl rfl (by decide))]; exact hfrLen
    have h40_enc : fr4_0.env[vEncN]? = some (some (.int encSz)) := by
      rw [h40Env, succ_setVal_env_ne (nodup_ne hnd1 (i := 3) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd1 (i := 3) (j := 5) rfl rfl (by decide))]; exact hfrEnc
    have h40_ptr : fr4_0.env[vPtrN]? = some (some (.ptr e.addr)) := by
      rw [h40Env, succ_setVal_env_ne (nodup_ne hnd1 (i := 4) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd1 (i := 4) (j := 5) rfl rfl (by decide))]; exact hfrPtr
    have hSt4 : ∀ (k : Nat) (st_k : Statement),
        ([⟨sid4_0, .define v32_4 (.const c32_4)⟩,
          ⟨sid4_1, .define vP32N (.call csO4 offN4 aO4 eO4)⟩,
          ⟨sid4_2, .define vLbN (.call csL4 lbN aL4 eL4)⟩,
          ⟨sid4_3, .define vSwN (.call csSw4 stwN aSw4 eSw4)⟩,
          ⟨sid4_4, .define vF4 (.forward fSw4)⟩][k]? = some st_k) → nb4.statements[k]? = some st_k := by
      intro k st_k hk; rw [← Array.getElem?_toList, hss4]; exact hk
    have hN4_0 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr4_0) (rest := rest) (s := s) (w := w)
      ⟨h40B ▸ hnf, by rw [h40B, h40Blk]; exact hnb4, by rw [h40St]; exact hSt4 0 _ rfl, h40W⟩
      hc324 (by decide) (by rw [h40Sz]; exact hv324Lt)
    let fr4_1 := (fr4_0.setVal v32_4 (.int 32)).succ
    obtain ⟨heO4, hmaO4⟩ := mapM_args_2_ds (fr := fr4_1) haO4
      (by rw [succ_setVal_env_ne (nodup_ne hnd4 (i := 4) (j := 5) rfl rfl (by decide))]; exact h40_ptr)
      (succ_setVal_env_self (fr := fr4_0) (by rw [h40Sz]; exact hv324Lt))
    subst heO4
    have heAddrLt : e.addr < 2 ^ 256 := by
      have hm := hrel.heap.memLt; have hin := (hrel.heap.inMem e he).2; simp only [UInt256.size] at hm; omega
    have heAddr32Lt : e.addr + 32 < 2 ^ 256 := by
      have hm := hrel.heap.memLt; have hin := (hrel.heap.inMem e he).2; simp only [UInt256.size] at hm; omega
    have hN4_1 : Steps P (specHost regionLen creations) I ⟨fr4_1 :: rest⟩ s w
        ⟨(fr4_1.setVal vP32N (.ptr (e.addr + 32))).succ :: rest⟩ s w := by
      have h := step_call_ptrOffsetBytes_ds (P := P) (regionLen := regionLen) (creations := creations) (I := I)
        (fr := fr4_1) (rest := rest) (s := s) (w := w)
        ⟨h40B ▸ hnf, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
         by show nb4.statements[fr4_0.stmt + 1]? = _; rw [h40St]; exact hSt4 1 _ rfl, rfl⟩
        hmaO4 hoff4Ok heAddrLt (by decide) (by rw [succ_setVal_env_size, h40Sz]; exact hvP32NLt)
      rwa [Nat.mod_eq_of_lt heAddr32Lt] at h
    let fr4_2 := (fr4_1.setVal vP32N (.ptr (e.addr + 32))).succ
    obtain ⟨heL4, hmaL4⟩ := mapM_args_2_ds (fr := fr4_2) haL4
      (by rw [succ_setVal_env_ne (nodup_ne hnd4 (i := 1) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd4 (i := 1) (j := 5) rfl rfl (by decide))]; exact h40_s0)
      (by rw [succ_setVal_env_ne (nodup_ne hnd4 (i := 2) (j := 6) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd4 (i := 2) (j := 5) rfl rfl (by decide))]; exact h40_len)
    subst heL4
    have hlbB : (bodyOf P lbN).isSome = true := by
      cases h : bodyOf P lbN with | none => unfold leadingBytesOk at hlbOk; simp [h] at hlbOk | some _ => rfl
    have hLbRet := (leadingBytes_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s) (w := w) (rest := { fr4_2 with work := [], pending := some ⟨.define vLbN, #[]⟩ } :: rest)
      hlbOk hslot0 (by omega) hcLb).2.2
    have hN4_2 : Steps P (specHost regionLen creations) I ⟨fr4_2 :: rest⟩ s w
        ⟨(fr4_2.setVal vLbN (.int lead)).succ :: rest⟩ s w :=
      steps_call_body_define
        ⟨h40B ▸ hnf, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
         by show nb4.statements[fr4_0.stmt + 1 + 1]? = _; rw [h40St]; exact hSt4 2 _ rfl, rfl⟩
        hmaL4 hlbB (by rw [succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvLbNLt) h40Pend hLbRet
    let fr4_3 := (fr4_2.setVal vLbN (.int lead)).succ
    obtain ⟨heSw4, hmaSw4⟩ := mapM_args_2_ds (fr := fr4_3) haSw4
      (by rw [succ_setVal_env_ne (nodup_ne hnd4 (i := 6) (j := 7) rfl rfl (by decide))]
          exact succ_setVal_env_self (fr := fr4_1) (by rw [succ_setVal_env_size, h40Sz]; exact hvP32NLt))
      (succ_setVal_env_self (fr := fr4_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvLbNLt))
    subst heSw4
    have hstwB : (bodyOf P stwN).isSome = true := by
      cases h : bodyOf P stwN with | none => unfold abiStoreWordOk at hstwOk; simp [h] at hstwOk | some _ => rfl
    have hSwRet := (abiStoreWord_sound (regionLen := regionLen) (creations := creations) (I := I)
      (e := e) (b := e.block) (off := 32) (val := lead)
      (rest := { fr4_3 with work := [], pending := some ⟨.define vSwN, #[]⟩ } :: rest)
      hstwOk hrel he rfl (by omega) hleadLt hcSw).2.2.2.2
    have hN4_3 : Steps P (specHost regionLen creations) I ⟨fr4_3 :: rest⟩ s w
        ⟨(fr4_3.setVal vSwN .unit).succ :: rest⟩ s w1 :=
      steps_call_body_define
        ⟨h40B ▸ hnf, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
         by show nb4.statements[fr4_0.stmt + 1 + 1 + 1]? = _; rw [h40St]; exact hSt4 3 _ rfl, rfl⟩
        hmaSw4 hstwB (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvSwNLt) h40Pend hSwRet
    let fr4_4 := (fr4_3.setVal vSwN .unit).succ
    have hN4_4 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr4_4) (rest := rest) (s := s) (w := w1)
      ⟨h40B ▸ hnf, by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4,
       by show nb4.statements[fr4_0.stmt + 1 + 1 + 1 + 1]? = _; rw [h40St]; exact hSt4 4 _ rfl, rfl⟩
      (by rw [hfSw4]; exact succ_setVal_env_self (fr := fr4_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvSwNLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvF4Lt)
    let fr4_5 := (fr4_4.setVal vF4 .unit).succ
    obtain ⟨arg4, harg4Arr, harg4V⟩ : ∃ op, t6a.args = #[op] ∧ op.value = vF4 := by
      unfold argVals at ht6aA
      cases h : t6a.args.toList with
      | nil => simp [h] at ht6aA
      | cons op tl => cases tl with | cons _ _ => simp [h] at ht6aA | nil =>
        simp [h] at ht6aA; exact ⟨op, by have := congrArg List.toArray h; simpa using this, ht6aA⟩
    have h45Sz : fr4_5.env.size = b.values.size := by
      simp only [fr4_5, fr4_4, fr4_3, fr4_2, fr4_1, succ_setVal_env_size, h40Sz]
    have hG6 := step_goto_one_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr4_5) (blk := nb4) (tgtBlk := nb6) (tgt := t6a) (p0 := p6) (argOp := arg4) (val := unitValue)
      (rest := rest) (s := s) (w := w1)
      (h40B ▸ hnf) (by show fr4_0.body.blocks[fr4_0.block]? = _; rw [h40B, h40Blk]; exact hnb4)
      (by show nb4.statements[fr4_0.stmt + 1 + 1 + 1 + 1 + 1]? = none; rw [h40St, ← Array.getElem?_toList, hss4]; rfl)
      rfl htm4 (by show fr4_0.body.blocks[t6a.block]? = some nb6; rw [h40B, ht6aB]; exact hnb6) hp6Arr harg4Arr
      (by rw [harg4V]; exact succ_setVal_env_self (fr := fr4_4) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h40Sz]; exact hvF4Lt))
      (by rw [h45Sz]; exact hp6Lt)
    let fr6_0 : Frame := { fr4_5.setVal p6 unitValue with block := t6a.block, stmt := 0, work := [] }
    have h60B : fr6_0.body = b := by simp only [fr6_0, fr4_5, fr4_4, fr4_3, fr4_2, fr4_1, Frame.setVal, Frame.succ, h40B]
    have h60Pend : fr6_0.pending = none := by simp only [fr6_0, fr4_5, fr4_4, fr4_3, fr4_2, fr4_1, Frame.setVal, Frame.succ, h40Pend]
    have h60Sess : fr6_0.sessions = #[] := by
      simp only [fr6_0, fr4_5, fr4_4, fr4_3, fr4_2, fr4_1, Frame.setVal, Frame.succ]; rw [h40Sess]; exact hfrSess
    have h60Bor : fr6_0.borrows = #[] := by
      simp only [fr6_0, fr4_5, fr4_4, fr4_3, fr4_2, fr4_1, Frame.setVal, Frame.succ]; rw [h40Bor]; exact hfrBor
    have h60Env : fr6_0.env = (fr4_5.setVal p6 unitValue).env := by simp only [fr6_0]
    obtain ⟨fr3, hSteps6, h3B, h3Blk, h3St, h3W, h3P, h3Sz, h3Sess, h3Bor, h3Len, h3Enc, h3Ptr⟩ :=
      hStep6 (w' := w1) (fr6 := fr6_0) h60B ht6aB rfl rfl h60Pend
        (by rw [h60Env, setVal_env_size, h45Sz])
        h60Sess h60Bor
        (by rw [h60Env]; exact setVal_env_self (by rw [h45Sz]; exact hp6Lt))
        (by rw [h60Env, setVal_env_ne (nodup_ne hnd6 (i := 0) (j := 3) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 2) (j := 9) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 2) (j := 8) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 2) (j := 7) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 2) (j := 6) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 2) (j := 5) rfl rfl (by decide))]; exact h40_len)
        (by rw [h60Env, setVal_env_ne (nodup_ne hnd6 (i := 1) (j := 3) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 3) (j := 9) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 3) (j := 8) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 3) (j := 7) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 3) (j := 6) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 3) (j := 5) rfl rfl (by decide))]; exact h40_enc)
        (by rw [h60Env, setVal_env_ne (nodup_ne hnd6 (i := 2) (j := 3) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 4) (j := 9) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 4) (j := 8) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 4) (j := 7) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 4) (j := 6) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd4 (i := 4) (j := 5) rfl rfl (by decide))]; exact h40_ptr)
    have hStepsAll : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr3 :: rest⟩ s w1 := by
      have hA : Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr4_0 :: rest⟩ s w := by
        rw [← hfr4_0Eq]; exact .step hN1_0 (.step hN1_1 (.single hBr4))
      have hB : Steps P (specHost regionLen creations) I ⟨fr4_0 :: rest⟩ s w ⟨fr3 :: rest⟩ s w1 :=
        .step hN4_0 (hN4_1.trans (hN4_2.trans (hN4_3.trans (.step hN4_4 (.step hG6 hSteps6)))))
      exact hA.trans hB
    have hwr1 : ∀ j < encSz, Written G1 e.block j := by
      intro j hj; rw [henc64] at hj
      by_cases hj32 : j < 32
      · obtain ⟨lo, hi, hm, hlo, hhi⟩ := hwr j hj32
        exact ⟨lo, hi, List.mem_cons_of_mem _ hm, hlo, hhi⟩
      · exact hwrNew j (by omega) (by omega)
    have hlenWord1 : Fe.Sem.bytesNat (w1.memory.readWithPadding e.addr 32) = len := by
      have hfitMem : e.addr + 32 + 32 ≤ w.memory.size := by
        have hin := (hrel.heap.inMem e he).2; omega
      change Fe.Sem.bytesNat (((Fe.Sem.natBytes lead 32).write 0 w.memory (e.addr + 32) 32).readWithPadding e.addr 32) = len
      rw [readWithPadding_write_disjoint (by omega) hfitMem]; exact hlenWord
    exact ⟨G1, w1, st1, (envNZ0.insert vP32 (.ptr e.block 32)).insert vLead (.int 256 lead), fr3,
      hG1Le, rfl, rfl, hrel1, he, hwr1, hlenWord1,
      by simp only [evalOp, env_get_ne (nodup_ne hndNZ (i := 5) (j := 1) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndNZ (i := 4) (j := 1) rfl rfl (by decide))]; exact hNZ0_len,
      by simp only [evalOp, env_get_ne (nodup_ne hndNZ (i := 5) (j := 3) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndNZ (i := 4) (j := 3) rfl rfl (by decide))]; exact hNZ0_ptr,
      by simp only [evalOp, env_get_ne (nodup_ne hndNZ (i := 5) (j := 2) rfl rfl (by decide)),
        env_get_ne (nodup_ne hndNZ (i := 4) (j := 2) rfl rfl (by decide))]; exact hNZ0_enc,
      hblksR, hStepsAll, h3B, h3Blk, h3St, h3W, h3P, h3Sz, h3Sess, h3Bor, h3Len, h3Enc, h3Ptr⟩

private theorem match_param_i256_dl {α : Type} {ps : List (Nat × Fe.Sonatina.Ty)} {f : Nat → Option α} {x : α}
    (h : (match ps with | [(v0, .int 256)] => f v0 | _ => none) = some x) :
    ∃ v0, ps = [(v0, .int 256)] ∧ f v0 = some x := by
  rcases ps with _ | ⟨⟨v0, ty⟩, _ | _⟩
  · cases h
  · cases ty with
    | int w =>
      by_cases hw : w = 256
      · subst hw; exact ⟨v0, rfl, h⟩
      · simp [hw] at h
    | _ => simp only at h; cases h
  · simp only at h; cases h

private theorem match_empty_jump_dl {α : Type} {blk : HBlock} {f : Nat → Option α} {x : α}
    (h : (have __do_jp := f;
      match blk.phis, blk.body, blk.term with
      | [], [], .base (.jump tgt) => (do let __x ← some tgt; __do_jp __x)
      | _, _, _ => (do let __x ← none; __do_jp __x)) = some x) :
    ∃ tgt, blk.phis = [] ∧ blk.body = [] ∧ blk.term = .base (.jump tgt) ∧ f tgt = some x := by
  cases h1 : blk.phis with | cons _ _ => simp [h1] at h | nil =>
  cases h2 : blk.body with | cons _ _ => simp [h1, h2] at h | nil =>
  cases h3 : blk.term with | base t => _ | _ => simp [h1, h2, h3] at h
  cases t with | jump tgt => exact ⟨tgt, rfl, rfl, rfl, by simpa [h1, h2, h3] using h⟩ | _ => simp [h1, h2, h3] at h

private theorem pb_beq_cap0 {pb : PlaceBase} (h : (pb == .capabilityTarget 0) = true) :
    pb = .capabilityTarget 0 := by
  cases pb with
  | capabilityTarget k =>
    have hk : k = 0 := beq_iff_eq.mp (by simpa [BEq.beq, instBEqPlaceBase.beq] using h)
    rw [hk]
  | _ => cases h

private theorem pb_beq_root0 {pb : PlaceBase} (h : (pb == .root 0) = true) :
    pb = .root 0 := by
  cases pb with
  | root k =>
    have hk : k = 0 := beq_iff_eq.mp (by simpa [BEq.beq, instBEqPlaceBase.beq] using h)
    rw [hk]
  | _ => cases h

private theorem path_beq_f00 {l : List Step} (h : (l == [.field 0, .field 0]) = true) :
    l = [.field 0, .field 0] := by
  cases l with
  | nil => simp at h
  | cons s0 l1 =>
    cases l1 with
    | nil => simp at h
    | cons s1 l2 =>
      cases l2 with
      | cons _ _ => simp at h
      | nil =>
        cases s0 with
        | field k0 =>
          cases s1 with
          | field k1 =>
            have hk : k0 = 0 ∧ k1 = 0 := by
              simpa [List.beq, BEq.beq, instBEqStep.beq, Bool.and_eq_true, beq_iff_eq] using h
            rw [hk.1, hk.2]
          | _ => simp [List.beq, BEq.beq, instBEqStep.beq] at h
        | _ => simp [List.beq, BEq.beq, instBEqStep.beq] at h

private theorem path_beq_f0e {l : List Step} {k : ValueId} (h : (l == [.field 0, .entry k]) = true) :
    l = [.field 0, .entry k] := by
  cases l with
  | nil => simp at h
  | cons s0 l1 =>
    cases l1 with
    | nil => simp at h
    | cons s1 l2 =>
      cases l2 with
      | cons _ _ => simp at h
      | nil =>
        cases s0 with
        | field k0 =>
          cases s1 with
          | entry k1 =>
            have hk : k0 = 0 ∧ k1 = k := by
              simpa [List.beq, BEq.beq, instBEqStep.beq, Bool.and_eq_true, beq_iff_eq] using h
            rw [hk.1, hk.2]
          | _ => simp [List.beq, BEq.beq, instBEqStep.beq] at h
        | _ => simp [List.beq, BEq.beq, instBEqStep.beq] at h

private theorem dynStringLoad_nb2_init {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {gN : FuncId} {b : Body} {nb2 nb7 : Block} {rt0 : RootInfo}
    {vLenN vEncN vPtrN v0_2 v0F_2 : ValueId} {sid2_0 sid2_1 sid2_2 : Nat}
    {c0_2 : SConst} {f0_2 sv0_2 : Fe.IR.Operand} {plR0_2 : Fe.IR.Place} {t7a : Fe.IR.Successor}
    {G G2 : W} {s sDs : InterpState} {w2 : World} {st2 : Fe.Sonatina.H.State}
    {slot len encSz addr : Nat} {fr2_0 : Frame} {rest : List Frame}
    (hnf : NoFlags b) (hnb2 : b.blocks[2]? = some nb2) (hnb7 : b.blocks[7]? = some nb7) (hp7 : nb7.params = #[])
    (hroots0 : b.roots[0]? = some rt0) (hrt0Slot : isRootSlot rt0 = true)
    (hss2 : nb2.statements.toList =
      [⟨sid2_0, .define v0_2 (.const c0_2)⟩, ⟨sid2_1, .define v0F_2 (.forward f0_2)⟩,
       ⟨sid2_2, .store plR0_2 sv0_2⟩])
    (htm2 : nb2.terminator = .goto t7a)
    (hv02Lt : v0_2 < b.values.size) (hv0F2Lt : v0F_2 < b.values.size)
    (hnd2 : [0, vLenN, vEncN, vPtrN, v0_2, v0F_2].Nodup)
    (hc02 : sconstInt? P c0_2 = some 0) (hf02V : f0_2.value = v0_2)
    (hplR02B : plR0_2.base = .root 0) (hplR02P : plR0_2.path = #[])
    (hsv02V : sv0_2.value = v0F_2) (ht7aB : t7a.block = 7) (ht7aA : t7a.args = #[])
    (hrel2 : StRel G2 sDs w2 st2) (hckToDs : CellsKeep s.cells.size s sDs G G)
    (hG2Objs : G2.objs = G.objs) (hnoObj : ∀ obj ∈ G2.objs, obj.cell ≠ s.cells.size)
    (hc0LtDs : s.cells.size < sDs.cells.size)
    (h20F : fr2_0.func = gN) (h20B : fr2_0.body = b) (h20Blk : fr2_0.block = 2)
    (h20St : fr2_0.stmt = 0) (h20W : fr2_0.work = []) (h20Pend : fr2_0.pending = none)
    (h20Sz : fr2_0.env.size = b.values.size) (h20Sess : fr2_0.sessions = #[]) (h20Bor : fr2_0.borrows = #[])
    (h20_r0 : fr2_0.roots[0]? = some (some (.cell s.cells.size [])))
    (h20_0 : fr2_0.env[0]? = some (some (.ref (.host .storage slot none))))
    (h20_len : fr2_0.env[vLenN]? = some (some (.int len)))
    (h20_enc : fr2_0.env[vEncN]? = some (some (.int encSz)))
    (h20_ptr : fr2_0.env[vPtrN]? = some (some (.ptr addr))) :
    let sLoop0 : InterpState := { sDs with cells := sDs.cells.set! s.cells.size (some (.int 0)) }
    ∃ fr7_0,
      StRel G2 sLoop0 w2 st2 ∧
      CellsKeep s.cells.size s sLoop0 G G2 ∧
      sLoop0.cells[s.cells.size]? = some (some (.int 0)) ∧
      Steps P (specHost regionLen creations) I ⟨fr2_0 :: rest⟩ sDs w2 ⟨fr7_0 :: rest⟩ sLoop0 w2 ∧
      fr7_0.func = gN ∧ fr7_0.body = b ∧ fr7_0.block = 7 ∧ fr7_0.stmt = 0 ∧ fr7_0.work = [] ∧
      fr7_0.pending = none ∧ fr7_0.env.size = b.values.size ∧
      fr7_0.roots[0]? = some (some (.cell s.cells.size [])) ∧
      fr7_0.sessions = #[] ∧ fr7_0.borrows = #[] ∧
      fr7_0.env[0]? = some (some (.ref (.host .storage slot none))) ∧
      fr7_0.env[vLenN]? = some (some (.int len)) ∧
      fr7_0.env[vEncN]? = some (some (.int encSz)) ∧
      fr7_0.env[vPtrN]? = some (some (.ptr addr)) := by
  intro sLoop0
  have hSt2 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid2_0, .define v0_2 (.const c0_2)⟩, ⟨sid2_1, .define v0F_2 (.forward f0_2)⟩,
        ⟨sid2_2, .store plR0_2 sv0_2⟩][k]? = some st_k) → nb2.statements[k]? = some st_k := by
    intro k st_k hk; rw [← Array.getElem?_toList, hss2]; exact hk
  have hplR02Eq : plR0_2 = ⟨.root 0, #[], plR0_2.ty⟩ := by
    rcases plR0_2 with ⟨pb, pp, pty⟩; dsimp only at hplR02B hplR02P ⊢; rw [hplR02B, hplR02P]
  have hN2_0 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr2_0) (rest := rest) (s := sDs) (w := w2)
    ⟨h20B ▸ hnf, by rw [h20B, h20Blk]; exact hnb2, by rw [h20St]; exact hSt2 0 _ rfl, h20W⟩
    hc02 (by decide) (by rw [h20Sz]; exact hv02Lt)
  let fr2_1 := (fr2_0.setVal v0_2 (.int 0)).succ
  have hN2_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr2_1) (rest := rest) (s := sDs) (w := w2)
    ⟨h20B ▸ hnf, by show fr2_0.body.blocks[fr2_0.block]? = _; rw [h20B, h20Blk]; exact hnb2,
     by show nb2.statements[fr2_0.stmt + 1]? = _; rw [h20St]; exact hSt2 1 _ rfl, rfl⟩
    (by rw [hf02V]; exact succ_setVal_env_self (fr := fr2_0) (by rw [h20Sz]; exact hv02Lt))
    (by rw [succ_setVal_env_size, h20Sz]; exact hv0F2Lt)
  let fr2_2 := (fr2_1.setVal v0F_2 (.int 0)).succ
  have h22_r0 : fr2_2.roots[0]? = some (some (.cell s.cells.size [])) :=
    succ_setVal_root0 (h20B ▸ hroots0) hrt0Slot
      (succ_setVal_root0 (h20B ▸ hroots0) hrt0Slot h20_r0)
  have hN2_2 : Steps P (specHost regionLen creations) I ⟨fr2_2 :: rest⟩ sDs w2
      ⟨fr2_2.succ :: rest⟩ sLoop0 w2 :=
    steps_store_rootK_ds
      ⟨h20B ▸ hnf, by show fr2_0.body.blocks[fr2_0.block]? = _; rw [h20B, h20Blk]; exact hnb2,
       by show nb2.statements[fr2_0.stmt + 1 + 1]? = _; rw [h20St, ← hplR02Eq]; exact hSt2 2 _ rfl, rfl⟩
      (by show fr2_0.body.roots[0]? = _; rw [h20B]; exact hroots0)
      h22_r0 (by rw [hsv02V]; exact succ_setVal_env_self (fr := fr2_1) (by rw [succ_setVal_env_size, h20Sz]; exact hv0F2Lt))
      hc0LtDs
  let fr2_3 := fr2_2.succ
  have hG7 := step_goto_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr2_3) (blk := nb2) (tgtBlk := nb7) (tgt := t7a) (rest := rest) (s := sLoop0) (w := w2)
    (h20B ▸ hnf) (by show fr2_0.body.blocks[fr2_0.block]? = _; rw [h20B, h20Blk]; exact hnb2)
    (by show nb2.statements[fr2_0.stmt + 1 + 1 + 1]? = none; rw [h20St, ← Array.getElem?_toList, hss2]; rfl)
    rfl htm2 (by show fr2_0.body.blocks[t7a.block]? = some nb7; rw [h20B, ht7aB]; exact hnb7) hp7 ht7aA
  let fr7_0 : Frame := { fr2_3 with block := t7a.block, stmt := 0, work := [] }
  refine ⟨fr7_0, stRel_setCell_fresh hrel2 hnoObj,
    cellsKeep_sameObjs (cellsKeep_setCell_above hckToDs (Nat.le_refl _)) hG2Objs,
    by simp [sLoop0, Array.set!_eq_setIfInBounds, hc0LtDs],
    .step hN2_0 (.step hN2_1 (hN2_2.trans (.single hG7))),
    h20F, h20B, ht7aB, rfl, rfl, h20Pend,
    by change fr2_2.env.size = _; rw [succ_setVal_env_size, succ_setVal_env_size, h20Sz],
    h22_r0, h20Sess, h20Bor,
    by change fr2_2.env[0]? = _
       rw [succ_setVal_env_ne (nodup_ne hnd2 (i := 0) (j := 5) rfl rfl (by decide)),
         succ_setVal_env_ne (nodup_ne hnd2 (i := 0) (j := 4) rfl rfl (by decide))]; exact h20_0,
    by change fr2_2.env[vLenN]? = _
       rw [succ_setVal_env_ne (nodup_ne hnd2 (i := 1) (j := 5) rfl rfl (by decide)),
         succ_setVal_env_ne (nodup_ne hnd2 (i := 1) (j := 4) rfl rfl (by decide))]; exact h20_len,
    by change fr2_2.env[vEncN]? = _
       rw [succ_setVal_env_ne (nodup_ne hnd2 (i := 2) (j := 5) rfl rfl (by decide)),
         succ_setVal_env_ne (nodup_ne hnd2 (i := 2) (j := 4) rfl rfl (by decide))]; exact h20_enc,
    by change fr2_2.env[vPtrN]? = _
       rw [succ_setVal_env_ne (nodup_ne hnd2 (i := 3) (j := 5) rfl rfl (by decide)),
         succ_setVal_env_ne (nodup_ne hnd2 (i := 3) (j := 4) rfl rfl (by decide))]; exact h20_ptr⟩

private theorem dynStringLoad_nb0_5_10 {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gN wcN : FuncId}
    {b : Body} {nb0 : Block} {wcU : String} {rt0 : RootInfo}
    {vS0F vLenN v32a0 vWcN v32b0 vMulN vAddN vEncN : ValueId}
    {sid0_5 sid0_6 sid0_7 sid0_8 sid0_9 : Nat} {csW0}
    {aW0 : Array Fe.IR.Operand} {eW0} {c32b0 : SConst}
    {l0_1 r0_1 l0_2 r0_2 fSz : Fe.IR.Operand}
    {rest : List Frame} {s1 : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {slot slot0 len : Nat} {c0 : Nat} {fr0_5s : Frame}
    (hnf : NoFlags b)
    (hnb0 : b.blocks[0]? = some nb0)
    (hroots0 : b.roots[0]? = some rt0)
    (hrt0Slot : isRootSlot rt0 = true)
    (hSt0_5 : nb0.statements[5]? = some ⟨sid0_5, .define vWcN (.call csW0 wcN aW0 eW0)⟩)
    (hSt0_6 : nb0.statements[6]? = some ⟨sid0_6, .define v32b0 (.const c32b0)⟩)
    (hSt0_7 : nb0.statements[7]? = some ⟨sid0_7, .define vMulN (.binary (.mul .wrapping) l0_1 r0_1)⟩)
    (hSt0_8 : nb0.statements[8]? = some ⟨sid0_8, .define vAddN (.binary (.add .wrapping) l0_2 r0_2)⟩)
    (hSt0_9 : nb0.statements[9]? = some ⟨sid0_9, .define vEncN (.forward fSz)⟩)
    (hvWcNLt : vWcN < b.values.size) (hv32b0Lt : v32b0 < b.values.size)
    (hvMulNLt : vMulN < b.values.size) (hvAddNLt : vAddN < b.values.size)
    (hvEncNLt : vEncN < b.values.size)
    (hnd5 : ([0, vS0F, vLenN, v32a0, vWcN, v32b0, vMulN, vAddN, vEncN] : List Nat).Nodup)
    (haW0 : callArgsIs aW0 eW0 [vLenN] = true)
    (hc32b0 : sconstInt? P c32b0 = some 32)
    (hl01 : l0_1.value = vWcN) (hr01 : r0_1.value = v32b0)
    (htuWcN : isU256Val P b vWcN = true)
    (hl02 : l0_2.value = v32a0) (hr02 : r0_2.value = vMulN)
    (htu32a0 : isU256Val P b v32a0 = true)
    (hfSzV : fSz.value = vAddN)
    (hwcOk : wordCountOk P S.module wcU wcN = true)
    (hlen255 : len < 2 ^ 255)
    (hcWc : ExecFunc S I wcU [.int 256 len] st (.ret [.int 256 (wordCount len)] st))
    (h05F : fr0_5s.func = gN) (h05B : fr0_5s.body = b) (h05Blk : fr0_5s.block = 0)
    (h05St : fr0_5s.stmt = 5) (h05W : fr0_5s.work = []) (h05Pend : fr0_5s.pending = none)
    (h05Sz : fr0_5s.env.size = b.values.size)
    (h05_r0 : fr0_5s.roots[0]? = some (some (.cell c0 [])))
    (h05_0 : fr0_5s.env[0]? = some (some (.ref (.host .storage slot none))))
    (h05_s0 : fr0_5s.env[vS0F]? = some (some (.int slot0)))
    (h05_len : fr0_5s.env[vLenN]? = some (some (.int len)))
    (h05_32a : fr0_5s.env[v32a0]? = some (some (.int 32))) :
    let encSz := 32 + wordCount len * 32
    ∃ fr0_10s,
      Steps P (specHost regionLen creations) I ⟨fr0_5s :: rest⟩ s1 w ⟨fr0_10s :: rest⟩ s1 w ∧
      fr0_10s.func = gN ∧ fr0_10s.body = b ∧ fr0_10s.block = 0 ∧ fr0_10s.stmt = 10 ∧
      fr0_10s.work = [] ∧ fr0_10s.pending = none ∧ fr0_10s.env.size = b.values.size ∧
      fr0_10s.sessions = fr0_5s.sessions ∧ fr0_10s.borrows = fr0_5s.borrows ∧
      fr0_10s.roots[0]? = some (some (.cell c0 [])) ∧
      fr0_10s.env[0]? = some (some (.ref (.host .storage slot none))) ∧
      fr0_10s.env[vS0F]? = some (some (.int slot0)) ∧
      fr0_10s.env[vLenN]? = some (some (.int len)) ∧
      fr0_10s.env[vEncN]? = some (some (.int encSz)) := by
  intro encSz
  have hwc32Lt : wordCount len * 32 < 2 ^ 256 := by unfold wordCount; omega
  have henc256 : encSz < 2 ^ 256 := by dsimp [encSz]; unfold wordCount; omega
  obtain ⟨heW0, hmaW0⟩ := mapM_args_1_ds (fr := fr0_5s) haW0 h05_len
  subst heW0
  have hwcB : (bodyOf P wcN).isSome = true := by
    cases h : bodyOf P wcN with | none => unfold wordCountOk at hwcOk; simp [h] at hwcOk | some _ => rfl
  have hWcRet := (wordCount_sound (regionLen := regionLen) (creations := creations) (I := I)
    (s := s1) (w := w) (rest := { fr0_5s with work := [], pending := some ⟨.define vWcN, #[]⟩ } :: rest)
    hwcOk (by omega) hcWc).2.2
  have hN0_5 : Steps P (specHost regionLen creations) I ⟨fr0_5s :: rest⟩ s1 w
      ⟨(fr0_5s.setVal vWcN (.int (wordCount len))).succ :: rest⟩ s1 w :=
    steps_call_body_define
      ⟨h05B ▸ hnf, by rw [h05B, h05Blk]; exact hnb0, by rw [h05St]; exact hSt0_5, h05W⟩
      hmaW0 hwcB (by rw [h05Sz]; exact hvWcNLt) h05Pend hWcRet
  let fr0_6 := (fr0_5s.setVal vWcN (.int (wordCount len))).succ
  have hN0_6 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_6) (rest := rest) (s := s1) (w := w)
    ⟨h05B ▸ hnf, by show fr0_5s.body.blocks[fr0_5s.block]? = _; rw [h05B, h05Blk]; exact hnb0,
     by show nb0.statements[fr0_5s.stmt + 1]? = _; rw [h05St]; exact hSt0_6, rfl⟩
    hc32b0 (by decide) (by rw [succ_setVal_env_size, h05Sz]; exact hv32b0Lt)
  let fr0_7 := (fr0_6.setVal v32b0 (.int 32)).succ
  have hN0_7 := step_define_u256_mulWrap (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_7) (rest := rest) (s := s1) (w := w)
    ⟨h05B ▸ hnf, by show fr0_5s.body.blocks[fr0_5s.block]? = _; rw [h05B, h05Blk]; exact hnb0,
     by show nb0.statements[fr0_5s.stmt + 1 + 1]? = _; rw [h05St]; exact hSt0_7, rfl⟩
    (by rw [hl01, succ_setVal_env_ne (nodup_ne hnd5 (i := 4) (j := 5) rfl rfl (by decide))]; exact succ_setVal_env_self (fr := fr0_5s) (by rw [h05Sz]; exact hvWcNLt))
    (by rw [hr01]; exact succ_setVal_env_self (fr := fr0_6) (by rw [succ_setVal_env_size, h05Sz]; exact hv32b0Lt))
    (by show isU256Val P fr0_5s.body l0_1.value = true; rw [h05B, hl01]; exact htuWcN)
    hwc32Lt (by rw [succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hvMulNLt)
  let fr0_8 := (fr0_7.setVal vMulN (.int ((wordCount len * 32 : Nat) : Int))).succ
  have hN0_8 := step_define_u256_addWrap (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_8) (rest := rest) (s := s1) (w := w)
    ⟨h05B ▸ hnf, by show fr0_5s.body.blocks[fr0_5s.block]? = _; rw [h05B, h05Blk]; exact hnb0,
     by show nb0.statements[fr0_5s.stmt + 1 + 1 + 1]? = _; rw [h05St]; exact hSt0_8, rfl⟩
    (by rw [hl02, succ_setVal_env_ne (nodup_ne hnd5 (i := 3) (j := 6) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 3) (j := 5) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 3) (j := 4) rfl rfl (by decide))]; exact h05_32a)
    (by rw [hr02]; exact succ_setVal_env_self (fr := fr0_7) (by rw [succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hvMulNLt))
    (by show isU256Val P fr0_5s.body l0_2.value = true; rw [h05B, hl02]; exact htu32a0)
    henc256 (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hvAddNLt)
  let fr0_9 := (fr0_8.setVal vAddN (.int encSz)).succ
  have hN0_9 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_9) (rest := rest) (s := s1) (w := w)
    ⟨h05B ▸ hnf, by show fr0_5s.body.blocks[fr0_5s.block]? = _; rw [h05B, h05Blk]; exact hnb0,
     by show nb0.statements[fr0_5s.stmt + 1 + 1 + 1 + 1]? = _; rw [h05St]; exact hSt0_9, rfl⟩
    (by rw [hfSzV]; exact succ_setVal_env_self (fr := fr0_8) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hvAddNLt))
    (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hvEncNLt)
  let fr0_10 := (fr0_9.setVal vEncN (.int encSz)).succ
  obtain ⟨fr0_10s, hfr0_10Eq, h010F, h010B, h010Blk, h010St, h010W, h010Pend, h010Rts, h010Sz, h010Env, h010Sess, h010Bor, _⟩ :=
    frame_seal_ds (fr := fr0_10) (f := gN) (b := b) (blk := 0) (st := 10) (rs := fr0_10.roots) (n := b.values.size)
      h05F h05B h05Blk (by simp [fr0_10, fr0_9, fr0_8, fr0_7, fr0_6, Frame.succ, Frame.setVal, h05St])
      rfl h05Pend rfl (by simp [fr0_10, fr0_9, fr0_8, fr0_7, fr0_6, Frame.succ, Frame.setVal, h05Sz])
  refine ⟨fr0_10s, ?_, h010F, h010B, h010Blk, h010St, h010W, h010Pend, h010Sz, h010Sess, h010Bor, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hfr0_10Eq]; exact hN0_5.trans (.step hN0_6 (.step hN0_7 (.step hN0_8 (.single hN0_9))))
  · rw [h010Rts]
    exact succ_setVal_root0 (h05B ▸ hroots0) hrt0Slot
      (succ_setVal_root0 (h05B ▸ hroots0) hrt0Slot
        (succ_setVal_root0 (h05B ▸ hroots0) hrt0Slot
          (succ_setVal_root0 (h05B ▸ hroots0) hrt0Slot
            (succ_setVal_root0 (h05B ▸ hroots0) hrt0Slot h05_r0))))
  · rw [h010Env, succ_setVal_env_ne (nodup_ne hnd5 (i := 0) (j := 8) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 0) (j := 7) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 0) (j := 6) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 0) (j := 5) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 0) (j := 4) rfl rfl (by decide))]; exact h05_0
  · rw [h010Env, succ_setVal_env_ne (nodup_ne hnd5 (i := 1) (j := 8) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 1) (j := 7) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 1) (j := 6) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 1) (j := 5) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 1) (j := 4) rfl rfl (by decide))]; exact h05_s0
  · rw [h010Env, succ_setVal_env_ne (nodup_ne hnd5 (i := 2) (j := 8) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 2) (j := 7) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 2) (j := 6) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 2) (j := 5) rfl rfl (by decide)),
      succ_setVal_env_ne (nodup_ne hnd5 (i := 2) (j := 4) rfl rfl (by decide))]; exact h05_len
  · rw [h010Env]; exact succ_setVal_env_self (fr := fr0_9)
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h05Sz]; exact hvEncNLt)

theorem dynStringLoad_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU revU : String} {gN revN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {slot : Nat} {effects : Array (Nat × Ref)} {rest : List Frame}
    (hok : dynStringLoadOk P S.module gU gN = some (revU, revN))
    (hrel : StRel G s w st)
    (hbud : G.req0 + G.spent + 2 ^ 64 < heapBudget)
    (hrun : ExecFunc S I gU [.int 256 slot] st o) :
    (∀ vals hs', o = .ret vals hs' →
      ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + 2 ^ 64 ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I gN #[.ref (.host .storage slot none)] effects rest s w v s' w' ∧
        ValRel G' s' .dynString v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out →
      ∃ e, ExitsWith P (specHost regionLen creations) I gN #[.ref (.host .storage slot none)] effects rest s w e ∧
        OutMatches out e) := by
  unfold dynStringLoadOk at hok
  obtain ⟨⟨params, b1⟩, hus, hok1⟩ := Option.bind_eq_some_iff.mp hok
  obtain ⟨f, huf, hok2⟩ := Option.bind_eq_some_iff.mp hok1
  obtain ⟨b, hbn, hok3⟩ := Option.bind_eq_some_iff.mp hok2
  obtain ⟨vSlot, rfl, hok3b⟩ := match_param_i256_dl hok3
  obtain ⟨hcfg, hok3c⟩ := guard_jp_ds hok3b
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcfg
  obtain ⟨⟨⟨⟨⟨⟨⟨hbEnt, hbPC⟩, hbBlkSz⟩, hbRtSz⟩, hbInSz⟩, hbEntSz⟩, hbNoFl⟩, hbVals1⟩ := hcfg
  obtain ⟨entry0, hent0, hok4a⟩ := Option.bind_eq_some_iff.mp hok3c
  obtain ⟨hentOk, hok4b⟩ := guard_jp_ds hok4a
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hentOk
  obtain ⟨⟨⟨⟨⟨hspE, hcod⟩, _⟩, _⟩, hpinE⟩, hssCap⟩ := hentOk
  obtain ⟨info⟩ := solStringStorageCapOk_spec hssCap
  have hentFind : b.entries.find? (·.collection == entry0.collection) = some entry0 := by
    have hlen1 : b.entries.toList.length = 1 := by simpa using hbEntSz
    cases h : b.entries.toList with
    | nil => simp [h] at hlen1
    | cons e0 tl =>
      cases tl with
      | cons _ _ => simp [h] at hlen1
      | nil =>
        have he0 : e0 = entry0 := by
          have := Array.getElem?_toList (xs := b.entries) (i := 0)
          rw [h] at this; simp at this; rw [hent0] at this; exact Option.some.inj this
        subst he0
        have hArr : b.entries = #[e0] := by have := congrArg List.toArray h; simpa using this
        rw [hArr]; simp
  obtain ⟨hinRtRaw, hok4⟩ := guard_jp_ds hok4b
  cases hinL : b.inputs.toList with | nil => simp [hinL] at hinRtRaw | cons i0 itl =>
  cases itl with | cons _ _ => simp [hinL] at hinRtRaw | nil =>
  cases hrtL : b.roots.toList with | nil => simp [hinL, hrtL] at hinRtRaw | cons rt0 rtl =>
  cases rtl with | cons _ _ => simp [hinL, hrtL] at hinRtRaw | nil =>
  cases hvi0 : b.values[0]? with | none => simp [hinL, hrtL, hvi0] at hinRtRaw | some vi0 =>
  simp only [hinL, hrtL, hvi0, Bool.and_eq_true] at hinRtRaw
  obtain ⟨⟨⟨⟨⟨hi0, ht0⟩, hty0⟩, _⟩, hrt0Slot⟩, _⟩ := hinRtRaw
  have hroots0 : b.roots[0]? = some rt0 := by
    rw [← Array.getElem?_toList, hrtL]; rfl
  -- Destructure U entry block b1
  obtain ⟨⟨vSlot0_0, vLen_0, vEncSz_0, vPtr_0, storedLenU_0, wcU_0, dsatU_0, allocU_0, stwU_0, bidShort_0, bidLong_0⟩, hb1M, hok5⟩ :=
    Option.bind_eq_some_iff.mp hok4
  unfold dsLoadUB1 at hb1M
  split at hb1M; swap; · cases hb1M
  rename_i vSlot0 aSlot vLen storedLenU aS0 vWc wcU aL vBytes aWc vEncSz aBytes vSat dsatU aSz vPtr allocU aSat
    stwU aP aL2 vBit aS0' vEq0 aBit aEq0 bidShort bidLong hb1B hb1T
  split at hb1M; swap; · cases hb1M
  rename_i hb1C
  simp only [Option.some.injEq, Prod.mk.injEq] at hb1M
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hb1M
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb1C
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haSlot, haS0⟩, haL⟩, haWc⟩, haBytes⟩, haSz⟩, haSat⟩, haP⟩, haL2⟩, haS0'⟩, haBit⟩, haEq0⟩, hndU0⟩ := hb1C
  subst aSlot aS0 aL aWc aBytes aSz aSat aP aL2 aS0' aBit aEq0
  -- Destructure U short branch
  obtain ⟨bShort, hbShort, hok6a⟩ := Option.bind_eq_some_iff.mp hok5
  obtain ⟨hbShortP, hok6⟩ := guard_jp_ds hok6a
  rw [List.isEmpty_iff] at hbShortP
  obtain ⟨⟨bidSNonZero_0, bidSZero_0⟩, hbSM, hok7⟩ := Option.bind_eq_some_iff.mp hok6
  unfold dsLoadUShort at hbSM
  split at hbSM; swap; · cases hbSM
  rename_i vEqZ aLS vNeZ aEqZ aNeZ bidSNonZero bidSZero hbShortB hbShortT
  split at hbSM; swap; · cases hbSM
  rename_i hbSC
  simp only [Option.some.injEq, Prod.mk.injEq] at hbSM
  obtain ⟨rfl, rfl⟩ := hbSM
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbSC
  obtain ⟨⟨⟨haLS, haEqZ⟩, haNeZ⟩, hndS⟩ := hbSC
  subst aLS aEqZ aNeZ
  obtain ⟨bSNonZero, hbSNZ, hok8a⟩ := Option.bind_eq_some_iff.mp hok7
  obtain ⟨hbSNZP, hok8⟩ := guard_jp_ds hok8a
  rw [List.isEmpty_iff] at hbSNZP
  obtain ⟨⟨lbU_0, bidSJoin_0⟩, hbNZM, hok9⟩ := Option.bind_eq_some_iff.mp hok8
  unfold dsLoadUSNZ at hbNZM
  split at hbNZM; swap; · cases hbNZM
  rename_i vP32 aPNZ vLead lbU aS0NZ aLNZ swU' aP32 aLead bidSJoin hbSNZB hbSNZT
  split at hbNZM; swap; · cases hbNZM
  rename_i hbNZC
  simp only [Option.some.injEq, Prod.mk.injEq] at hbNZM
  obtain ⟨rfl, rfl⟩ := hbNZM
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbNZC
  obtain ⟨⟨⟨⟨⟨⟨haPNZ, haS0NZ⟩, haLNZ⟩, hswU'⟩, haP32⟩, haLead⟩, hndNZ⟩ := hbNZC
  subst aPNZ aS0NZ aLNZ swU' aP32 aLead
  obtain ⟨bSZero, hbSZ, hok10a⟩ := Option.bind_eq_some_iff.mp hok9
  obtain ⟨hbSZC, hok10⟩ := guard_jp_ds hok10a
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hbSZC
  obtain ⟨⟨hbSZP, hbSZB⟩, hbSZT⟩ := hbSZC
  obtain ⟨bSJoin, hbSJ, hok11⟩ := Option.bind_eq_some_iff.mp hok10
  obtain ⟨bidRet, hbSJP, hbSJB, hbSJT, hok12⟩ := match_empty_jump_dl hok11
  -- Destructure U long branch
  obtain ⟨bLong, hbLong, hok13⟩ := Option.bind_eq_some_iff.mp hok12
  obtain ⟨bidLoop, hbLongP, hbLongB, hbLongT, hok14⟩ := match_empty_jump_dl hok13
  obtain ⟨bLoop, hbLoop, hok15⟩ := Option.bind_eq_some_iff.mp hok14
  obtain ⟨⟨vI_0, vNextPhi_0, bidLoopBody_0, bidLoopExit_0⟩, hbLpM, hok16⟩ := Option.bind_eq_some_iff.mp hok15
  split at hbLpM; swap; · cases hbLpM
  rename_i vI p0 vNextPhi pBack vWc2 wU' aLL vLt aIdx aWc2 aLt bidLoopBody bidLoopExit hbLoopP hbLoopB hbLoopT
  split at hbLpM; swap; · cases hbLpM
  rename_i hbLpC
  simp only [Option.some.injEq, Prod.mk.injEq] at hbLpM
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbLpM
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hbLpC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp0, hpBack⟩, hbidNe⟩, hwU'⟩, haLL⟩, haIdx⟩, haWc2⟩, haLt⟩, hndL⟩ := hbLpC
  subst p0 pBack wU' aLL aIdx aWc2 aLt
  obtain ⟨bLoopBody, hbBody, hok17a⟩ := Option.bind_eq_some_iff.mp hok16
  obtain ⟨hbBodyP, hok17⟩ := guard_jp_ds hok17a
  rw [List.isEmpty_iff] at hbBodyP
  obtain ⟨⟨locU_0, duncU1_0⟩, hbBM, hok18⟩ := Option.bind_eq_some_iff.mp hok17
  split at hbBM; swap; · cases hbBM
  rename_i vLoc locTy locU aS0B aS1B aI0 vSlotI aLoc vWord aSlotI vOff1 aI1 vRem aLB aOff1
    vLeadB lbU' aWordB aRemB vOff2 aI2 vDstOff aOff2 vDstU duncU1 aDstOff vDstPtr aPB aDstU
    swU'' aDstPtr aLeadB vNext aI3 bBack hbBodyB hbBodyT
  split at hbBM; swap; · cases hbBM
  rename_i hbBC
  simp only [Option.some.injEq, Prod.mk.injEq] at hbBM
  obtain ⟨rfl, rfl⟩ := hbBM
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hbBC
  obtain ⟨haS0B, haS1B, haI0, haLoc, haSlotI, haI1, haLB, haOff1, hlbU',
    haWordB, haRemB, haI2, haOff2, haDstOff, haPB, haDstU, hswU'', haDstPtr, haLeadB, haI3, hbBack, hvNxtEq, hndB⟩ := hbBC
  subst aS0B aS1B aI0 aLoc aSlotI aI1 aLB aOff1 lbU' aWordB aRemB aI2 aOff2 aDstOff
    aPB aDstU swU'' aDstPtr aLeadB aI3 bBack vNext
  obtain ⟨bLoopExit, hbExit, hok19a⟩ := Option.bind_eq_some_iff.mp hok18
  obtain ⟨hbExC, hok19⟩ := guard_jp_ds hok19a
  simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hbExC
  obtain ⟨⟨hbExitP, hbExitB⟩, hbExitT⟩ := hbExC
  obtain ⟨bRet, hbRet, hok20a⟩ := Option.bind_eq_some_iff.mp hok19
  obtain ⟨hbRetP, hok20⟩ := guard_jp_ds hok20a
  rw [List.isEmpty_iff] at hbRetP
  obtain ⟨⟨duncU2_0, fatU_0⟩, hbRM, hok21⟩ := Option.bind_eq_some_iff.mp hok20
  unfold dsLoadURet at hbRM
  split at hbRM; swap; · cases hbRM
  rename_i vLU duncU2 aLR vRes resTy fatU aPR aLU aSzR rRes hbRetB hbRetT
  split at hbRM; swap; · cases hbRM
  rename_i hbRC
  simp only [Option.some.injEq, Prod.mk.injEq] at hbRM
  obtain ⟨rfl, rfl⟩ := hbRM
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hbRC
  obtain ⟨⟨⟨⟨⟨⟨haLR, _⟩, haPR⟩, haLU⟩, haSzR⟩, hrRes⟩, hndR⟩ := hbRC
  subst aLR aPR aLU aSzR rRes
  -- Destructure N blocks nb0..nb9
  obtain ⟨nb0, hnb0, hok22⟩ := Option.bind_eq_some_iff.mp hok21
  obtain ⟨nb1, hnb1, hok23⟩ := Option.bind_eq_some_iff.mp hok22
  obtain ⟨nb2, hnb2, hok24⟩ := Option.bind_eq_some_iff.mp hok23
  obtain ⟨nb3, hnb3, hok25⟩ := Option.bind_eq_some_iff.mp hok24
  obtain ⟨nb4, hnb4, hok26⟩ := Option.bind_eq_some_iff.mp hok25
  obtain ⟨nb5, hnb5, hok27⟩ := Option.bind_eq_some_iff.mp hok26
  obtain ⟨nb6, hnb6, hok28⟩ := Option.bind_eq_some_iff.mp hok27
  obtain ⟨nb7, hnb7, hok29⟩ := Option.bind_eq_some_iff.mp hok28
  obtain ⟨nb8, hnb8, hok30⟩ := Option.bind_eq_some_iff.mp hok29
  obtain ⟨nb9, hnb9, hok31a⟩ := Option.bind_eq_some_iff.mp hok30
  obtain ⟨hpAll, hok31⟩ := guard_jp_ds hok31a
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hpAll
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp7⟩, hp8⟩, hp9⟩ := hpAll
  -- nb0
  obtain ⟨⟨vS0F_0, vLenN_0, vEncN_0, vPtrN_0, storedLenN_0, wcN_0, dsatN_0, allocN_0, stwN_0⟩, hnb0M, hok32⟩ :=
    Option.bind_eq_some_iff.mp hok31
  unfold dsLoadNB0 at hnb0M
  split at hnb0M; swap; · cases hnb0M
  rename_i sid0_0 vS0N pl0 md0 sid0_1 vS0F fS0 sid0_2 vLN csSl0 storedLenN aSl eSl
    sid0_3 vLenN fL sid0_4 v32a0 c32a0 sid0_5 vWcN csW0 wcN aW0 eW0
    sid0_6 v32b0 c32b0 sid0_7 vMulN l0_1 r0_1 sid0_8 vAddN l0_2 r0_2
    sid0_9 vEncN fSz sid0_10 vSatN csDs0 dsatN aDs eDs sid0_11 vPN csAl0 allocN aAl eAl
    sid0_12 vPtrN fP sid0_13 vSwN0 csSw0 stwN aSw0 eSw0 sid0_14 v1_0 c1_0
    sid0_15 vBitN l0_3 r0_3 sid0_16 v0_0 c0_0 sid0_17 vEqN l0_4 r0_4
    cnd0 t1_0 t2_0 hss0 htm0
  split at hnb0M; swap; · cases hnb0M
  rename_i hnb0C
  simp only [Option.some.injEq, Prod.mk.injEq] at hnb0M
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hnb0M
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb0C
  obtain ⟨hvS0NLt, hvS0FLt, hvLNLt, hvLenNLt, hv32a0Lt, hvWcNLt, hv32b0Lt, hvMulNLt,
    hvAddNLt, hvEncNLt, hvSatNLt, hvPNLt, hvPtrNLt, hvSwN0Lt, hv10Lt, hvBitNLt,
    hv00Lt, hvEqNLt, hnd0, htuS0F, htuLenN, htu32a0, htuWcN, htu32b0, htuMulN,
    htu10, htuBitN, htu00, hpl0B, hpl0P, hpl0Ty, hfS0V, haSl, hfLV, hc32a0, haW0,
    hc32b0, hl01, hr01, hl02, hr02, hfSzV, haDs, haAl, hfPV, haSw0, hc10, hl03, hr03,
    hc00, hl04, hr04, hcnd0, ht10B, ht10A, ht20B, ht20A⟩ := hnb0C
  -- nb3
  obtain ⟨⟨duncN2_0, fatN_0⟩, hnb3M, hok33⟩ := Option.bind_eq_some_iff.mp hok32
  unfold dsLoadNB3 at hnb3M
  split at hnb3M; swap; · cases hnb3M
  rename_i sid3_0 vLu csDu2 duncN2 aDu2 eDu2 sid3_1 vResN csFat fatN aF eF rr3 hss3 htm3
  split at hnb3M; swap; · cases hnb3M
  rename_i hnb3C
  simp only [Option.some.injEq, Prod.mk.injEq] at hnb3M
  obtain ⟨rfl, rfl⟩ := hnb3M
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hnb3C
  obtain ⟨hvLuLt, hvResNLt, hnd3, haDu2, haF, hrr3V⟩ := hnb3C
  -- nb4
  obtain ⟨lbN_0, hnb4M, hok34⟩ := Option.bind_eq_some_iff.mp hok33
  unfold dsLoadNB4 at hnb4M
  split at hnb4M; swap; · cases hnb4M
  rename_i sid4_0 v32_4 c32_4 sid4_1 vP32N csO4 offN4 aO4 eO4 sid4_2 vLbN4 csL4 lbN aL4 eL4
    sid4_3 vSwN4 csSw4 swN4 aSw4 eSw4 sid4_4 vF4 fSw4 t6a hss4 htm4
  split at hnb4M; swap; · cases hnb4M
  rename_i hnb4C
  simp only [Option.some.injEq] at hnb4M; subst lbN_0
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hnb4C
  obtain ⟨hv324Lt, hvP32NLt, hvLbN4Lt, hvSwN4Lt, hvF4Lt, hnd4, hc324, hoff4Ok,
    haO4, haL4, hswN4Eq, haSw4, hfSw4, ht6aB, ht6aA⟩ := hnb4C
  subst swN4
  -- nb8
  obtain ⟨duncN1_0, hnb8M, hok35a⟩ := Option.bind_eq_some_iff.mp hok34
  unfold dsLoadNB8 at hnb8M
  split at hnb8M; swap; · cases hnb8M
  rename_i sid8_0 vKey plR0a md8a sid8_1 vWordN plEnt md8e sid8_2 vI1 plR0b md8b
    sid8_3 vIF1 fI1 sid8_4 v32a c32a sid8_5 vOff1N l8_1 r8_1 sid8_6 vRemN l8_2 r8_2
    sid8_7 vLbN csLb lbN2 aLb eLb sid8_8 vLbF fLb sid8_9 v32b c32b sid8_10 vI2 plR0c md8c
    sid8_11 vIF2 fI2 sid8_12 v32c c32c sid8_13 vOff2N l8_3 r8_3 sid8_14 vDstOffN l8_4 r8_4
    sid8_15 vDstUN csDu1 duncN1 aDu1 eDu1 sid8_16 vDstPN csOff2 offN2 aO2 eO2
    sid8_17 vSwN csSw2 swN2 aSw2 eSw2 sid8_18 v1N c1 sid8_19 vI3 plR0d md8d
    sid8_20 vNxtN l8_5 r8_5 sid8_21 vNxtF fNxt sid8_22 plR0e svNxt sid8_23 vU8 cu8 t7b hss8 htm8
  split at hnb8M; swap; · cases hnb8M
  rename_i hnb8C
  simp only [Option.some.injEq] at hnb8M; subst duncN1_0
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb8C
  obtain ⟨hvKeyLt, hvWordNLt, hvI1Lt, hvIF1Lt, hv32aLt, hvOff1NLt, hvRemNLt, hvLbNLt,
    hvLbFLt, hv32bLt, hvI2Lt, hvIF2Lt, hv32cLt, hvOff2NLt, hvDstOffNLt, hvDstUNLt,
    hvDstPNLt, hvSwNLt, hv1NLt, hvI3Lt, hvNxtNLt, hvNxtFLt, hvU8Lt, hnd8,
    htuIF1, _, _, htu32b, htuIF2, _, _, _, htuI3,
    hplR0aB, hplR0aP, hplEntB, hplEntP, hplEntTy, hplR0bB, hplR0bP, hfI1V,
    hc32a, hl81V, hr81V, hl82V, hr82V, hlbN2Eq, haLb, hfLbV, hc32b,
    hplR0cB, hplR0cP, hfI2V, hc32c, hl83V, hr83V, hl84V, hr84V, haDu1, hoff2Ok, haO2,
    hswN2Eq, haSw2, hc1, hplR0dB, hplR0dP, hl85V, hr85V, hfNxtV, hplR0eB, hplR0eP,
    hsvNxtV, hcu8, ht7bB, ht7bA⟩ := hnb8C
  subst lbN2 swN2
  obtain ⟨hrestOk, hslOk⟩ := guard_jp_ds hok35a
  simp only [Bool.and_eq_true, and_assoc] at hrestOk
  obtain ⟨hnb1Ok, hnb2Ok, hnb5Ok, hnb6Ok, hnb7Ok, hnb9Ok,
    hwcOk, hdsatOk, hallocOk, hp65Ok, hstwOk, hlbOk, hlocOk, hdunc1Ok, hdunc2Ok, hfatOk⟩ := hrestOk
  -- Destructure nb1, nb2, nb5, nb6, nb7, nb9
  split at hnb1Ok; swap; · cases hnb1Ok
  rename_i sid1_0 v0_1 c0_1 sid1_1 vNe1 l1_1 r1_1 cnd1 t4 t5 hss1 htm1
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb1Ok
  obtain ⟨hv01Lt, hvNe1Lt, hnd1, _, hc01, hl11, hr11, hcnd1, ht4B, ht4A, ht5B, ht5A⟩ := hnb1Ok
  split at hnb2Ok; swap; · cases hnb2Ok
  rename_i sid2_0 v0_2 c0_2 sid2_1 v0F_2 f0_2 sid2_2 plR0_2 sv0_2 t7a hss2 htm2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb2Ok
  obtain ⟨hv02Lt, hv0F2Lt, hnd2, hc02, hf02V, hplR02B, hplR02P, hsv02V, ht7aB, ht7aA⟩ := hnb2Ok
  split at hnb5Ok; swap; · cases hnb5Ok
  rename_i sid5_0 vU5 cu5 sid5_1 vUF5 fu5 t6b hss5 htm5
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hnb5Ok
  obtain ⟨hvU5Lt, hvUF5Lt, hnd5, hcu5, hfu5, ht6bB, ht6bA⟩ := hnb5Ok
  split at hnb6Ok; swap; · cases hnb6Ok
  rename_i p6 sid6_0 vF6 fp6 t3a hp6L hss6 htm6
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb6Ok
  obtain ⟨hp6Lt, hvF6Lt, hnd6, hfp6, ht3aB, ht3aA⟩ := hnb6Ok
  split at hnb7Ok; swap; · cases hnb7Ok
  rename_i sid7_0 vI7 plR0_7 md7 sid7_1 vIF7 fI7 sid7_2 vWc2N csW7 wN7 aW7 eW7
    sid7_3 vLt7 l7 r7 cnd7 t8 t9 hss7 htm7
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb7Ok
  obtain ⟨hvI7Lt, hvIF7Lt, hvWc2NLt, hvLt7Lt, hnd7, htuIF7, _, hplR07B, hplR07P,
    hfI7V, hwN7Eq, haW7, hl7V, hr7V, hcnd7V, ht8B, ht8A, ht9B, ht9A⟩ := hnb7Ok
  subst wN7
  split at hnb9Ok; swap; · cases hnb9Ok
  rename_i sid9_0 vU9 cu9 sid9_1 vUF9 fu9 t3b hss9 htm9
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.isEmpty_iff, and_assoc] at hnb9Ok
  obtain ⟨hvU9Lt, hvUF9Lt, hnd9, hcu9, hfu9V, ht3bB, ht3bA⟩ := hnb9Ok
  -- ================================================================
  -- Now execute U entry (`b1`) and N entry (`nb0`) together!
  -- ================================================================
  have hnf : NoFlags b := simpleNoFlags_noFlags hbNoFl
  let s1 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push rt0.ty }
  let fr0 : Frame := (frame0 gN b effects s.cells.size).setVal 0 (.ref (.host .storage slot none))
  have ht0Eq : i0.target = .value 0 := by
    cases ht : i0.target with
    | value n =>
      have hn : n = 0 := beq_iff_eq.mp (by simpa [ht, BEq.beq, instBEqInputTarget.beq] using ht0)
      rw [hn]
    | root _ => rw [ht] at ht0; cases ht0
  have hEnt0 : EnterOk P (specHost regionLen creations) I gN #[.ref (.host .storage slot none)] effects s w fr0 s1 w :=
    enterDynStringLoad hbn hbPC hbNoFl hbVals1 hinL hrtL hvi0 hi0 ht0Eq hty0 hrt0Slot
  have hfr0F : fr0.func = gN := rfl
  have hfr0B : fr0.body = b := rfl
  have hfr0Blk : fr0.block = 0 := by simp [fr0, Frame.setVal, frame0, hbEnt]
  have hfr0St : fr0.stmt = 0 := rfl
  have hfr0W : fr0.work = [] := rfl
  have hfr0Pend : fr0.pending = none := rfl
  have hfr0Sz : fr0.env.size = b.values.size := by simp [fr0, Frame.setVal, frame0]
  have hfr0Sess : fr0.sessions = #[] := rfl
  have hfr0Bor : fr0.borrows = #[] := rfl
  have hfr0_0 : fr0.env[0]? = some (some (.ref (.host .storage slot none))) :=
    setVal_env_self (by show (frame0 gN b effects s.cells.size).env.size > 0; simp only [frame0, Array.size_replicate]; omega)
  have hfr0_r0 : fr0.roots[0]? = some (some (.cell s.cells.size [])) := by
    have hrtK : (∃ k, rt0.kind = .localSlot k) ∨ (∃ k, rt0.kind = .paramPlace k) := by
      unfold isRootSlot at hrt0Slot; cases hk : rt0.kind <;> simp [hk] at hrt0Slot
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    have hr0pre : (frame0 gN b effects s.cells.size).roots[0]? = some (some (.cell s.cells.size [])) := by
      rcases hrtK with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [frame0, rootsFrom, rootRefAt, hrtL, h]
    exact succ_setVal_root0 (fr := frame0 gN b effects s.cells.size) (v := 0)
      (x := .ref (.host .storage slot none)) hroots0 hrt0Slot hr0pre
  have hrelS1 : StRel G s1 w st := stRel_pushCell_fresh hrel
  have hckS1 : CellsKeep s.cells.size s s1 G G :=
    cellsKeep_pushCell_none (CellsKeep.refl s.cells.size s G) (Nat.le_refl _)
  -- U side: start b1
  obtain ⟨fU, env0, hfU, _, _, hb1_, hph1, hbind, hblks0⟩ := uSingleBlock_exec hus hrun
  have hslot : slot < 2 ^ 256 := by
    simp [bindVals, Fe.Sonatina.H.Val.fitsIn] at hbind; exact hbind.1
  rw [huf] at hfU; cases hfU
  have henv0 : env0 = ({} : HEnv).insert vSlot (.int 256 slot) := bindVals_one_eq hbind
  subst henv0
  obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body hb1_ hph1 hblks0
  rw [hb1B] at hbm0
  -- Step 0: sload slot -> slot0
  let slot0 := (slotWord I w.accounts (UInt256.ofNat slot)).toNat
  have hslot0Lt : slot0 < 2 ^ 256 := (slotWord I w.accounts (UInt256.ofNat slot)).val.isLt
  have hsl0Eq : (slotWord I st.world.accounts (UInt256.ofNat slot)).toNat = slot0 := by
    simp only [slot0, hrel.world.1]
  obtain ⟨envU1, hbvU1, hbm1⟩ := hbody_step_ok_ds (vals := [.int 256 slot0]) (st1 := st) hbm0 (by
    rw [← hsl0Eq]; exact stepInst_sload (by simp only [Std.TreeMap.getElem?_insert_self]))
  have henvU1 := bindVals_one_eq hbvU1; subst henvU1
  -- Step 1: stored_len(slot0)
  obtain ⟨oSl, hcSl, hbm2⟩ := hbody_call_out_ds (vs := [.int 256 slot0]) hbm1 (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
  -- N side nb0[0..1]
  have hSt0 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid0_0, .define vS0N (.load pl0 md0)⟩, ⟨sid0_1, .define vS0F (.forward fS0)⟩,
        ⟨sid0_2, .define vLN (.call csSl0 storedLenN aSl eSl)⟩, ⟨sid0_3, .define vLenN (.forward fL)⟩,
        ⟨sid0_4, .define v32a0 (.const c32a0)⟩, ⟨sid0_5, .define vWcN (.call csW0 wcN aW0 eW0)⟩,
        ⟨sid0_6, .define v32b0 (.const c32b0)⟩, ⟨sid0_7, .define vMulN (.binary (.mul .wrapping) l0_1 r0_1)⟩,
        ⟨sid0_8, .define vAddN (.binary (.add .wrapping) l0_2 r0_2)⟩, ⟨sid0_9, .define vEncN (.forward fSz)⟩,
        ⟨sid0_10, .define vSatN (.call csDs0 dsatN aDs eDs)⟩, ⟨sid0_11, .define vPN (.call csAl0 allocN aAl eAl)⟩,
        ⟨sid0_12, .define vPtrN (.forward fP)⟩, ⟨sid0_13, .define vSwN0 (.call csSw0 stwN aSw0 eSw0)⟩,
        ⟨sid0_14, .define v1_0 (.const c1_0)⟩, ⟨sid0_15, .define vBitN (.binary .bitAnd l0_3 r0_3)⟩,
        ⟨sid0_16, .define v0_0 (.const c0_0)⟩, ⟨sid0_17, .define vEqN (.binary (.comp .eq) l0_4 r0_4)⟩][k]? = some st_k) →
      nb0.statements[k]? = some st_k := by intro k st_k hk; rw [← Array.getElem?_toList, hss0]; exact hk
  have hN0_0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w
      ⟨(fr0.setVal vS0N (.int slot0)).succ :: rest⟩ s1 w :=
    steps_load_solStringHead (hfr0B ▸ info)
      ⟨hfr0B ▸ hnf, by rw [hfr0B, hfr0Blk]; exact hnb0, by rw [hfr0St]; exact hSt0 0 _ rfl, hfr0W⟩
      (pb_beq_cap0 hpl0B) (path_beq_f00 hpl0P) hpl0Ty hfr0_0 (by rw [hfr0Sz]; exact hvS0NLt)
  let fr0_1 := (fr0.setVal vS0N (.int slot0)).succ
  have hN0_1 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := fr0_1) (rest := rest) (s := s1) (w := w)
    ⟨hfr0B ▸ hnf, by show fr0.body.blocks[fr0.block]? = _; rw [hfr0B, hfr0Blk]; exact hnb0,
     by show nb0.statements[fr0.stmt + 1]? = _; rw [hfr0St]; exact hSt0 1 _ rfl, rfl⟩
    (by rw [hfS0V]; exact succ_setVal_env_self (fr := fr0) (by rw [hfr0Sz]; exact hvS0NLt))
    (by rw [succ_setVal_env_size, hfr0Sz]; exact hvS0FLt)
  let fr0_2 := (fr0_1.setVal vS0F (.int slot0)).succ
  obtain ⟨heSl, hmaSl⟩ := mapM_args_1_ds (fr := fr0_2) haSl
    (succ_setVal_env_self (fr := fr0_1) (by rw [succ_setVal_env_size, hfr0Sz]; exact hvS0FLt))
  subst heSl
  have hslB : (bodyOf P storedLenN).isSome = true := by
    unfold storedLenOk at hslOk
    obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.mp hslOk
    obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp h1
    obtain ⟨_, hb, _⟩ := Option.bind_eq_some_iff.mp h2
    simp [hb]
  have hslRes := storedLen_sound (regionLen := regionLen) (creations := creations) (I := I)
    (rest := { fr0_2 with work := [], pending := some ⟨.define vLN, #[]⟩ } :: rest)
    hslOk hrelS1 hslot0Lt (by omega) hcSl
  cases hlenOpt : solStringStoredLen slot0 with
  | none =>
    rw [hlenOpt] at hslRes
    obtain ⟨outSl, eSl', hoSl, hExSl, hOutSl⟩ := hslRes
    subst hoSl
    have hbo0 := hbm2; subst hbo0
    have hoHalt : o = .halt outSl := by cases hres0; rfl
    subst hoHalt
    refine ⟨fun _ _ h => (by cases h), fun out' h => ?_⟩
    cases h
    obtain ⟨mEx, sEx, wEx, hStEx, hExit⟩ := steps_call_body_exits
      ⟨hfr0B ▸ hnf, by show fr0.body.blocks[fr0.block]? = _; rw [hfr0B, hfr0Blk]; exact hnb0,
       by show nb0.statements[fr0.stmt + 1 + 1]? = _; rw [hfr0St]; exact hSt0 2 _ rfl, rfl⟩
      hmaSl hslB hExSl
    exact ⟨eSl', .inr ⟨fr0, s1, w, mEx, sEx, wEx, hEnt0, (hN0_0.trans (.step hN0_1 hStEx)), hExit⟩, hOutSl⟩
  | some len =>
    rw [hlenOpt] at hslRes
    obtain ⟨hoSl, hlen255, hlenShortImp, hlenLongImp, hSlRet⟩ := hslRes
    subst hoSl
    obtain ⟨envU2, hbvU2, hbm3⟩ := hbm2
    have henvU2 := bindVals_one_eq hbvU2; subst henvU2
    -- Step 2: word_count(len)
    have hlen256 : len < 2 ^ 256 := by omega
    obtain ⟨oWc, hcWc, hbm4⟩ := hbody_call_out_ds (vs := [.int 256 len]) hbm3 (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
    have ⟨hoWc, _, _⟩ := wordCount_sound (regionLen := regionLen) (creations := creations) (I := I)
      (s := s1) (w := w) (rest := []) hwcOk (by omega) hcWc
    subst hoWc
    obtain ⟨envU3, hbvU3, hbm5⟩ := hbm4
    have henvU3 := bindVals_one_eq hbvU3; subst henvU3
    -- Step 3: vBytes = wc * 32
    have hwc32Lt : wordCount len * 32 < 2 ^ 256 := by unfold wordCount; omega
    have hmul32U := wrap_mul_lt hwc32Lt
    obtain ⟨envU4, hbvU4, hbm6⟩ := hbody_step_ok_ds (vals := [.int 256 (wordCount len * 32)]) (st1 := st) hbm5 (by
      simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hmul32U, ↓reduceIte]; rfl)
    have henvU4 := bindVals_one_eq hbvU4; subst henvU4
    -- Step 4: vSz = 32 + wc * 32 = encSz
    let encSz := 32 + wordCount len * 32
    have henc256 : encSz < 2 ^ 256 := by dsimp [encSz]; unfold wordCount; omega
    have hadd32U := wrap_add_lt henc256
    obtain ⟨envU5, hbvU5, hbm7⟩ := hbody_step_ok_ds (vals := [.int 256 encSz]) (st1 := st) hbm6 (by
      simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self,
        Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
        Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap, hadd32U, ↓reduceIte]; rfl)
    have henvU5 := bindVals_one_eq hbvU5; subst henvU5
    -- Step 5: downcast_saturate(encSz)
    obtain ⟨oDs, hcDs, hbm8⟩ := hbody_call_out_ds (vs := [.int 256 encSz]) hbm7 (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
    have ⟨hoDs, _⟩ := Fe.Link2.downcastSat_sound (regionLen := regionLen) (creations := creations) (I := I)
      (G := {}) (s := s1) (w := w) (rest := []) hdsatOk henc256 hcDs
    subst hoDs
    obtain ⟨envU6, hbvU6, hbm9⟩ := hbm8
    have henvU6 := bindVals_one_eq hbvU6; subst henvU6
    -- Step 6: alloc_bytes(encSz)
    obtain ⟨oAl, hcAl, hbm10⟩ := hbody_call_out_ds (vs := [.int 256 encSz]) hbm9 (by
      simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, pure_bind]; rfl)
    -- N side nb0[2..10]
    have hN0_2 : Steps P (specHost regionLen creations) I ⟨fr0_2 :: rest⟩ s1 w
        ⟨(fr0_2.setVal vLN (.int len)).succ :: rest⟩ s1 w :=
      steps_call_body_define
        ⟨hfr0B ▸ hnf, by show fr0.body.blocks[fr0.block]? = _; rw [hfr0B, hfr0Blk]; exact hnb0,
         by show nb0.statements[fr0.stmt + 1 + 1]? = _; rw [hfr0St]; exact hSt0 2 _ rfl, rfl⟩
        hmaSl hslB (by rw [succ_setVal_env_size, succ_setVal_env_size, hfr0Sz]; exact hvLNLt) hfr0Pend hSlRet
    let fr0_3 := (fr0_2.setVal vLN (.int len)).succ
    have hN0_3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr0_3) (rest := rest) (s := s1) (w := w)
      ⟨hfr0B ▸ hnf, by show fr0.body.blocks[fr0.block]? = _; rw [hfr0B, hfr0Blk]; exact hnb0,
       by show nb0.statements[fr0.stmt + 1 + 1 + 1]? = _; rw [hfr0St]; exact hSt0 3 _ rfl, rfl⟩
      (by rw [hfLV]; exact succ_setVal_env_self (fr := fr0_2) (by rw [succ_setVal_env_size, succ_setVal_env_size, hfr0Sz]; exact hvLNLt))
      (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfr0Sz]; exact hvLenNLt)
    let fr0_4 := (fr0_3.setVal vLenN (.int len)).succ
    have hN0_4 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
      (fr := fr0_4) (rest := rest) (s := s1) (w := w)
      ⟨hfr0B ▸ hnf, by show fr0.body.blocks[fr0.block]? = _; rw [hfr0B, hfr0Blk]; exact hnb0,
       by show nb0.statements[fr0.stmt + 1 + 1 + 1 + 1]? = _; rw [hfr0St]; exact hSt0 4 _ rfl, rfl⟩
      hc32a0 (by decide) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfr0Sz]; exact hv32a0Lt)
    let fr0_5 := (fr0_4.setVal v32a0 (.int 32)).succ
    -- Seal fr0_5
    obtain ⟨fr0_5s, hfr0_5Eq, h05F, h05B, h05Blk, h05St, h05W, h05Pend, h05Rts, h05Sz, h05Env, h05Sess, h05Bor, _⟩ :=
      frame_seal_ds (fr := fr0_5) (f := gN) (b := b) (blk := 0) (st := 5) (rs := fr0_5.roots) (n := b.values.size)
        hfr0F hfr0B hfr0Blk (by simp [fr0_5, fr0_4, fr0_3, fr0_2, fr0_1, Frame.succ, Frame.setVal, hfr0St])
        rfl hfr0Pend rfl (by simp [fr0_5, fr0_4, fr0_3, fr0_2, fr0_1, Frame.succ, Frame.setVal, hfr0Sz])
    have h05_r0 : fr0_5s.roots[0]? = some (some (.cell s.cells.size [])) := by
      rw [h05Rts]
      exact succ_setVal_root0 (hfr0B ▸ hroots0) hrt0Slot
        (succ_setVal_root0 (hfr0B ▸ hroots0) hrt0Slot
          (succ_setVal_root0 (hfr0B ▸ hroots0) hrt0Slot
            (succ_setVal_root0 (hfr0B ▸ hroots0) hrt0Slot
              (succ_setVal_root0 (hfr0B ▸ hroots0) hrt0Slot hfr0_r0))))
    have h05_0 : fr0_5s.env[0]? = some (some (.ref (.host .storage slot none))) := by
      rw [h05Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 5) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 4) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 3) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 2) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 1) rfl rfl (by decide))]; exact hfr0_0
    have h05_s0 : fr0_5s.env[vS0F]? = some (some (.int slot0)) := by
      rw [h05Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 5) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 4) rfl rfl (by decide)),
        succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 3) rfl rfl (by decide))]
      exact succ_setVal_env_self (fr := fr0_1) (by rw [succ_setVal_env_size, hfr0Sz]; exact hvS0FLt)
    have h05_len : fr0_5s.env[vLenN]? = some (some (.int len)) := by
      rw [h05Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 5) rfl rfl (by decide))]
      exact succ_setVal_env_self (fr := fr0_3) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfr0Sz]; exact hvLenNLt)
    have h05_32a : fr0_5s.env[v32a0]? = some (some (.int 32)) := by
      rw [h05Env]; exact succ_setVal_env_self (fr := fr0_4)
        (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, hfr0Sz]; exact hv32a0Lt)
    -- nb0[5..9]
    have hnd0_5 : ([0, vS0F, vLenN, v32a0, vWcN, v32b0, vMulN, vAddN, vEncN] : List Nat).Nodup :=
      hnd0.sublist (.cons_cons _ (.cons _ (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))))))))))
    obtain ⟨fr0_10s, hSteps0_5_10, h010F, h010B, h010Blk, h010St, h010W, h010Pend, h010Sz,
      h010Sess, h010Bor, h010_r0, h010_0, h010_s0, h010_len, h010_enc⟩ :=
      dynStringLoad_nb0_5_10 (rest := rest) hnf hnb0 hroots0 hrt0Slot
        (hSt0 5 _ rfl) (hSt0 6 _ rfl) (hSt0 7 _ rfl) (hSt0 8 _ rfl) (hSt0 9 _ rfl)
        hvWcNLt hv32b0Lt hvMulNLt hvAddNLt hvEncNLt hnd0_5 haW0 hc32b0 hl01 hr01 htuWcN hl02 hr02 htu32a0 hfSzV
        hwcOk hlen255 hcWc h05F h05B h05Blk h05St h05W h05Pend h05Sz h05_r0 h05_0 h05_s0 h05_len h05_32a
    -- nb0[10]: downcast_saturate(encSz) -> sDs
    obtain ⟨heDs, hmaDs⟩ := mapM_args_1_ds (fr := fr0_10s) haDs h010_enc
    subst heDs
    have hdsatB : (bodyOf P dsatN).isSome = true := by
      cases h : nBodyOf P dsatN with | none => unfold Fe.Link2.downcastSatOk Fe.Link2.downcastSatNOk at hdsatOk; simp [h] at hdsatOk | some _ => simp [bodyOf, h]
    obtain ⟨_, sDs, hckDs, hDsRet⟩ := Fe.Link2.downcastSat_sound (regionLen := regionLen) (creations := creations) (I := I)
      (G := {}) (s := s1) (w := w)
      (rest := { fr0_10s with work := [], pending := some ⟨.define vSatN, #[]⟩ } :: rest)
      hdsatOk henc256 hcDs
    have hN0_10 : Steps P (specHost regionLen creations) I ⟨fr0_10s :: rest⟩ s1 w
        ⟨(fr0_10s.setVal vSatN (.int encSz)).succ :: rest⟩ sDs w :=
      steps_call_body_define
        ⟨h010B ▸ hnf, by rw [h010B, h010Blk]; exact hnb0, by rw [h010St]; exact hSt0 10 _ rfl, h010W⟩
        hmaDs hdsatB (by rw [h010Sz]; exact hvSatNLt) h010Pend hDsRet
    let fr0_11 := (fr0_10s.setVal vSatN (.int encSz)).succ
    have hrelDs : StRel G sDs w st := hrelS1.keepCells hckDs
    have hckToDs : CellsKeep s.cells.size s sDs G G :=
      cellsKeep_trans_pure hckS1 hckDs (by simp [s1])
    -- nb0[11]: alloc_bytes(encSz) — split on encSz < 2^64!
    obtain ⟨heAl, hmaAl⟩ := mapM_args_1_ds (fr := fr0_11) haAl
      (succ_setVal_env_self (fr := fr0_10s) (by rw [h010Sz]; exact hvSatNLt))
    subst heAl
    have hallocB : (bodyOf P allocN).isSome = true := by
      cases h : nBodyOf P allocN with
      | none => unfold Fe.Link2.allocBytesOk Fe.Link2.allocBytesNOk at hallocOk; simp [h] at hallocOk
      | some _ => simp [bodyOf, h]
    have hPre11 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr0_11 :: rest⟩ sDs w := by
      have hA : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr0_5s :: rest⟩ s1 w := by
        rw [← hfr0_5Eq]; exact hN0_0.trans (.step hN0_1 (hN0_2.trans (.step hN0_3 (.single hN0_4))))
      exact hA.trans (hSteps0_5_10.trans hN0_10)
    by_cases henc64 : encSz < 2 ^ 64
    · -- Normal path: encSz < 2^64 (so len < 2^64 and align32 encSz = encSz < 2^64)
      have hlen64 : len < 2 ^ 64 := by dsimp [encSz] at henc64; unfold wordCount at henc64; omega
      have halEnc : align32 encSz = encSz := by
        dsimp [encSz]; unfold align32; omega
      have hbudAl : st.heapReq + align32 encSz < heapBudget := by
        have hreq := hrelDs.req; omega
      obtain ⟨G1, w1, st1, e, hG_G1, hG1Eq, _, heAddr, heLen, heBlk, _, hoAl, hAlRet, hrel1⟩ :=
        Fe.Link2.allocBytes_sound (regionLen := regionLen) (creations := creations) (I := I)
          (rest := { fr0_11 with work := [], pending := some ⟨.define vPN, #[]⟩ } :: rest)
          hallocOk hrelDs henc64 hbudAl hcAl
      have heIn1 : e ∈ G1.heap := by rw [hG1Eq]; exact List.mem_cons_self
      have hG1Objs : G1.objs = G.objs := by rw [hG1Eq]
      have hG1Sp : G1.spent ≤ G.spent + 2 ^ 64 := by rw [hG1Eq]; simp only; omega
      subst hoAl
      obtain ⟨envU7, hbvU7, hbm11⟩ := hbm10
      have henvU7 := bindVals_one_eq hbvU7; subst henvU7
      -- Step 7: store_word(vP, vL) -> writes len at offset 0
      obtain ⟨oSw0, hcSw0, hbm12⟩ := hbody_call_out_ds (vs := [.ptr e.block 0, .int 256 len]) hbm11 (by
        simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, heBlk,
          env_get_ne (nodup_ne hndU0 (i := 7) (j := 2) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 6) (j := 2) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 5) (j := 2) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 4) (j := 2) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 3) (j := 2) rfl rfl (by decide)), pure_bind]; rfl)
      have hsw0Res := abiStoreWord_sound (regionLen := regionLen) (creations := creations) (I := I)
        (e := e) (b := e.block) (off := 0) (val := len) (rest := [])
        hstwOk hrel1 heIn1 rfl (by rw [heLen]; dsimp [encSz]; omega) hlen256 hcSw0
      obtain ⟨hoSw0, hG1_G2, hrel2, hwr0, _⟩ := hsw0Res
      let w2 : World := { w1 with memory := (Fe.Sem.natBytes len 32).write 0 w1.memory (e.addr + 0) 32 }
      let st2 : Fe.Sonatina.H.State := st1.write (.at e.block 0) (Fe.Sonatina.H.Val.int 256 len).cells
      let G2 : W := { G1 with written := (e.block, 0, 0 + 32) :: G1.written }
      have heIn2 : e ∈ G2.heap := heIn1
      have hG2Objs : G2.objs = G.objs := hG1Objs
      have hlenWord2 : Fe.Sem.bytesNat (w2.memory.readWithPadding e.addr 32) = len := by
        have hfitMem : e.addr + 32 ≤ w1.memory.size := by
          have hin := (hrel1.heap.inMem e heIn1).2; rw [heLen] at hin; dsimp [encSz] at hin; omega
        change Fe.Sem.bytesNat (((Fe.Sem.natBytes len 32).write 0 w1.memory (e.addr + 0) 32).readWithPadding e.addr 32) = len
        rw [Nat.add_zero]
        exact readWithPadding_write_self hfitMem hlen256
      have hwr2 : ∀ j < 32, Written G2 e.block j := fun j hj => hwr0 j (by omega) (by omega)
      subst hoSw0
      obtain ⟨envU8, hbvU8, hbm13⟩ := hbm12
      have henvU8 : envU8 = (((((((({} : HEnv).insert vSlot (.int 256 slot)).insert vSlot0 (.int 256 slot0)).insert
          vLen (.int 256 len)).insert vWc (.int 256 (wordCount len))).insert vBytes (.int 256 (wordCount len * 32))).insert
          vEncSz (.int 256 encSz)).insert vSat (.int 256 encSz)).insert vPtr (.ptr e.block 0) := by
        simp only [bindVals, List.length_nil, beq_self_eq_true, List.zip_nil_left, List.all_nil,
          Bool.and_self, ↓reduceIte, List.foldl_nil, Option.some.injEq] at hbvU8
        rw [← heBlk] at hbvU8; exact hbvU8.symm
      subst henvU8
      let envU8s : HEnv := (((((((({} : HEnv).insert vSlot (.int 256 slot)).insert vSlot0 (.int 256 slot0)).insert
          vLen (.int 256 len)).insert vWc (.int 256 (wordCount len))).insert vBytes (.int 256 (wordCount len * 32))).insert
          vEncSz (.int 256 encSz)).insert vSat (.int 256 encSz)).insert vPtr (.ptr e.block 0)
      have hU8_slot : envU8s[vSlot]? = some (.int 256 slot) := by
        simp only [envU8s,
          env_get_ne (nodup_ne hndU0 (i := 7) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 6) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 5) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 4) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 3) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 2) (j := 0) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 1) (j := 0) rfl rfl (by decide)),
          Std.TreeMap.getElem?_insert_self]
      have hU8_s0 : envU8s[vSlot0]? = some (.int 256 slot0) := by
        simp only [envU8s,
          env_get_ne (nodup_ne hndU0 (i := 7) (j := 1) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 6) (j := 1) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 5) (j := 1) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 4) (j := 1) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 3) (j := 1) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 2) (j := 1) rfl rfl (by decide)),
          Std.TreeMap.getElem?_insert_self]
      have hU8_len : envU8s[vLen]? = some (.int 256 len) := by
        simp only [envU8s,
          env_get_ne (nodup_ne hndU0 (i := 7) (j := 2) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 6) (j := 2) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 5) (j := 2) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 4) (j := 2) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 3) (j := 2) rfl rfl (by decide)),
          Std.TreeMap.getElem?_insert_self]
      have hU8_enc : envU8s[vEncSz]? = some (.int 256 encSz) := by
        simp only [envU8s,
          env_get_ne (nodup_ne hndU0 (i := 7) (j := 5) rfl rfl (by decide)),
          env_get_ne (nodup_ne hndU0 (i := 6) (j := 5) rfl rfl (by decide)),
          Std.TreeMap.getElem?_insert_self]
      have hU8_ptr : envU8s[vPtr]? = some (.ptr e.block 0) := by
        simp only [envU8s, Std.TreeMap.getElem?_insert_self]
      -- Step 8: vBit = vSlot0 & 1
      obtain ⟨envU9, hbvU9, hbm14⟩ := hbody_step_ok_ds (vals := [.int 256 (slot0 &&& 1)]) (st1 := st2) hbm13 (by
        show stepInst S.ctx I envU8s st2 _ = _
        simp only [stepInst, evalOp, hU8_s0, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal,
          Fe.Sonatina.BinOp.generic, Fe.Sonatina.H.Val.bits, Fe.Sonatina.BinOp.eval, ↓reduceIte]
        rfl)
      have henvU9 := bindVals_one_eq hbvU9; subst henvU9
      -- N side nb0[11..17]
      have hN0_11 : Steps P (specHost regionLen creations) I ⟨fr0_11 :: rest⟩ sDs w
          ⟨(fr0_11.setVal vPN (.ptr e.addr)).succ :: rest⟩ sDs w1 :=
        steps_call_body_define
          ⟨h010B ▸ hnf, by show fr0_10s.body.blocks[fr0_10s.block]? = _; rw [h010B, h010Blk]; exact hnb0,
           by show nb0.statements[fr0_10s.stmt + 1]? = _; rw [h010St]; exact hSt0 11 _ rfl, rfl⟩
          hmaAl hallocB (by rw [succ_setVal_env_size, h010Sz]; exact hvPNLt) h010Pend hAlRet
      let fr0_12 := (fr0_11.setVal vPN (.ptr e.addr)).succ
      have hN0_12 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_12) (rest := rest) (s := sDs) (w := w1)
        ⟨h010B ▸ hnf, by show fr0_10s.body.blocks[fr0_10s.block]? = _; rw [h010B, h010Blk]; exact hnb0,
         by show nb0.statements[fr0_10s.stmt + 1 + 1]? = _; rw [h010St]; exact hSt0 12 _ rfl, rfl⟩
        (by rw [hfPV]; exact succ_setVal_env_self (fr := fr0_11) (by rw [succ_setVal_env_size, h010Sz]; exact hvPNLt))
        (by rw [succ_setVal_env_size, succ_setVal_env_size, h010Sz]; exact hvPtrNLt)
      let fr0_13 := (fr0_12.setVal vPtrN (.ptr e.addr)).succ
      obtain ⟨heSw0, hmaSw0⟩ := mapM_args_2_ds (fr := fr0_13) haSw0
        (succ_setVal_env_self (fr := fr0_12) (by rw [succ_setVal_env_size, succ_setVal_env_size, h010Sz]; exact hvPtrNLt))
        (by rw [succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 13) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 12) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 11) rfl rfl (by decide))]; exact h010_len)
      subst heSw0
      have hstwB : (bodyOf P stwN).isSome = true := by
        cases h : bodyOf P stwN with | none => unfold abiStoreWordOk at hstwOk; simp [h] at hstwOk | some _ => rfl
      have hSw0Ret := (abiStoreWord_sound (regionLen := regionLen) (creations := creations) (I := I)
        (e := e) (b := e.block) (off := 0) (val := len)
        (rest := { fr0_13 with work := [], pending := some ⟨.define vSwN0, #[]⟩ } :: rest)
        hstwOk hrel1 heIn1 rfl (by rw [heLen]; dsimp [encSz]; omega) hlen256 hcSw0).2.2.2.2
      have hN0_13 : Steps P (specHost regionLen creations) I ⟨fr0_13 :: rest⟩ sDs w1
          ⟨(fr0_13.setVal vSwN0 .unit).succ :: rest⟩ sDs w2 :=
        steps_call_body_define
          ⟨h010B ▸ hnf, by show fr0_10s.body.blocks[fr0_10s.block]? = _; rw [h010B, h010Blk]; exact hnb0,
           by show nb0.statements[fr0_10s.stmt + 1 + 1 + 1]? = _; rw [h010St]; exact hSt0 13 _ rfl, rfl⟩
          hmaSw0 hstwB (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h010Sz]; exact hvSwN0Lt) h010Pend hSw0Ret
      let fr0_14 := (fr0_13.setVal vSwN0 .unit).succ
      -- Seal fr0_14
      obtain ⟨fr0_14s, hfr0_14Eq, h014F, h014B, h014Blk, h014St, h014W, h014Pend, h014Rts, h014Sz, h014Env, h014Sess, h014Bor, _⟩ :=
        frame_seal_ds (fr := fr0_14) (f := gN) (b := b) (blk := 0) (st := 14) (rs := fr0_14.roots) (n := b.values.size)
          h010F h010B h010Blk (by simp [fr0_14, fr0_13, fr0_12, fr0_11, Frame.succ, Frame.setVal, h010St])
          rfl h010Pend rfl (by simp [fr0_14, fr0_13, fr0_12, fr0_11, Frame.succ, Frame.setVal, h010Sz])
      have h014_r0 : fr0_14s.roots[0]? = some (some (.cell s.cells.size [])) := by
        rw [h014Rts]
        exact succ_setVal_root0 (h010B ▸ hroots0) hrt0Slot
          (succ_setVal_root0 (h010B ▸ hroots0) hrt0Slot
            (succ_setVal_root0 (h010B ▸ hroots0) hrt0Slot
              (succ_setVal_root0 (h010B ▸ hroots0) hrt0Slot h010_r0)))
      have h014_0 : fr0_14s.env[0]? = some (some (.ref (.host .storage slot none))) := by
        rw [h014Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 14) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 13) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 12) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 11) rfl rfl (by decide))]; exact h010_0
      have h014_s0 : fr0_14s.env[vS0F]? = some (some (.int slot0)) := by
        rw [h014Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 14) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 13) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 12) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 11) rfl rfl (by decide))]; exact h010_s0
      have h014_len : fr0_14s.env[vLenN]? = some (some (.int len)) := by
        rw [h014Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 14) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 13) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 12) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 11) rfl rfl (by decide))]; exact h010_len
      have h014_enc : fr0_14s.env[vEncN]? = some (some (.int encSz)) := by
        rw [h014Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 14) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 13) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 12) rfl rfl (by decide)),
          succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 11) rfl rfl (by decide))]; exact h010_enc
      have h014_ptr : fr0_14s.env[vPtrN]? = some (some (.ptr e.addr)) := by
        rw [h014Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 13) (j := 14) rfl rfl (by decide))]
        exact succ_setVal_env_self (fr := fr0_12) (by rw [succ_setVal_env_size, succ_setVal_env_size, h010Sz]; exact hvPtrNLt)
      -- nb0[14..17]
      have hN0_14 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_14s) (rest := rest) (s := sDs) (w := w2)
        ⟨h014B ▸ hnf, by rw [h014B, h014Blk]; exact hnb0, by rw [h014St]; exact hSt0 14 _ rfl, h014W⟩
        hc10 (by decide) (by rw [h014Sz]; exact hv10Lt)
      let fr0_15 := (fr0_14s.setVal v1_0 (.int 1)).succ
      have hN0_15 := step_define_u256_bitAnd (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_15) (rest := rest) (s := sDs) (w := w2)
        ⟨h014B ▸ hnf, by show fr0_14s.body.blocks[fr0_14s.block]? = _; rw [h014B, h014Blk]; exact hnb0,
         by show nb0.statements[fr0_14s.stmt + 1]? = _; rw [h014St]; exact hSt0 15 _ rfl, rfl⟩
        (by rw [hl03, succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 15) rfl rfl (by decide))]; exact h014_s0)
        (by rw [hr03]; exact succ_setVal_env_self (fr := fr0_14s) (by rw [h014Sz]; exact hv10Lt))
        (by show isU256Val P fr0_14s.body l0_3.value = true; rw [h014B, hl03]; exact htuS0F)
        hslot0Lt (by decide) (by rw [succ_setVal_env_size, h014Sz]; exact hvBitNLt)
      let fr0_16 := (fr0_15.setVal vBitN (.int ((slot0 &&& 1 : Nat) : Int))).succ
      have hN0_16 := step_define_constInt_ds (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_16) (rest := rest) (s := sDs) (w := w2)
        ⟨h014B ▸ hnf, by show fr0_14s.body.blocks[fr0_14s.block]? = _; rw [h014B, h014Blk]; exact hnb0,
         by show nb0.statements[fr0_14s.stmt + 1 + 1]? = _; rw [h014St]; exact hSt0 16 _ rfl, rfl⟩
        hc00 (by decide) (by rw [succ_setVal_env_size, succ_setVal_env_size, h014Sz]; exact hv00Lt)
      let fr0_17 := (fr0_16.setVal v0_0 (.int 0)).succ
      have hN0_17 := step_define_u256_comp (P := P) (host := specHost regionLen creations) (I := I)
        (fr := fr0_17) (rest := rest) (s := sDs) (w := w2)
        ⟨h014B ▸ hnf, by show fr0_14s.body.blocks[fr0_14s.block]? = _; rw [h014B, h014Blk]; exact hnb0,
         by show nb0.statements[fr0_14s.stmt + 1 + 1 + 1]? = _; rw [h014St]; exact hSt0 17 _ rfl, rfl⟩
        (by rw [hl04, succ_setVal_env_ne (nodup_ne hnd0 (i := 16) (j := 17) rfl rfl (by decide))]
            exact succ_setVal_env_self (fr := fr0_15) (by rw [succ_setVal_env_size, h014Sz]; exact hvBitNLt))
        (by rw [hr04]; exact succ_setVal_env_self (fr := fr0_16) (by rw [succ_setVal_env_size, succ_setVal_env_size, h014Sz]; exact hv00Lt))
        (by show isU256Val P fr0_14s.body l0_4.value = true; rw [h014B, hl04]; exact htuBitN)
        (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h014Sz]; exact hvEqNLt)
      have hSt0End : nb0.statements[18]? = none := by rw [← Array.getElem?_toList, hss0]; rfl
      have h014SessEq : fr0_14s.sessions = #[] := by
        rw [h014Sess]; change fr0_10s.sessions = #[]
        rw [h010Sess, h05Sess]; exact hfr0Sess
      have h014BorEq : fr0_14s.borrows = #[] := by
        rw [h014Bor]; change fr0_10s.borrows = #[]
        rw [h010Bor, h05Bor]; exact hfr0Bor
      have hPre14 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr0_14s :: rest⟩ sDs w2 := by
        have hC : Steps P (specHost regionLen creations) I ⟨fr0_11 :: rest⟩ sDs w ⟨fr0_14s :: rest⟩ sDs w2 := by
          rw [← hfr0_14Eq]; exact hN0_11.trans (.step hN0_12 hN0_13)
        exact hPre11.trans hC
      -- Branch on (slot0 &&& 1) == 0!
      by_cases hbit0 : slot0 &&& 1 = 0
      · -- SHORT BRANCH!
        have hlen32 : len < 32 := hlenShortImp hbit0
        -- U: cmp eq 0 -> 1, br true -> bidShort
        obtain ⟨envU10, hbvU10, hbm15⟩ := hbody_step_ok_ds (vals := [.int 1 1]) (st1 := st2) hbm14 (by
          simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self, hbit0,
            Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
            Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, beq_self_eq_true, ↓reduceIte])
        have henvU10 := bindVals_one_eq hbvU10; subst henvU10
        have hbo0 := hbody_nil_eq hbm15; subst hbo0
        dsimp only at hres0
        have hblksS := hblocks_br_next_ds (cond := true) hb1T
          (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, ↓reduceIte]) hres0
        simp only [↓reduceIte] at hblksS
        -- N: cmp eq true -> br nb1
        have hcmpT : Fe.Sem.IntTy.compare .eq ((slot0 &&& 1 : Nat) : Int) ((0 : Nat) : Int) = true := by
          simp [Fe.Sem.IntTy.compare, hbit0]
        rw [hcmpT] at hN0_17
        let fr0_18 := (fr0_17.setVal vEqN (.bool true)).succ
        have hBr1 : StepTo P (specHost regionLen creations) I ⟨fr0_18 :: rest⟩ sDs w2
            ⟨{ fr0_18 with block := 1, stmt := 0, work := [] } :: rest⟩ sDs w2 := by
          have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
            (fr := fr0_18) (blk := nb0) (tgtBlk := nb1) (cnd := cnd0) (tT := t1_0) (tF := t2_0) (cond := true)
            (rest := rest) (s := sDs) (w := w2)
            (h014B ▸ hnf) (by show fr0_14s.body.blocks[fr0_14s.block]? = _; rw [h014B, h014Blk]; exact hnb0)
            (by show nb0.statements[fr0_14s.stmt + 1 + 1 + 1 + 1]? = none; rw [h014St]; exact hSt0End) rfl htm0
            (by rw [hcnd0]; exact succ_setVal_env_self (fr := fr0_17) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h014Sz]; exact hvEqNLt))
            (by show fr0_14s.body.blocks[t1_0.block]? = some nb1; rw [h014B, ht10B]; exact hnb1) hp1 ht10A
          simpa [ht10B] using h
        let fr1_0_raw : Frame := { fr0_18 with block := 1, stmt := 0, work := [] }
        obtain ⟨fr1_0, hfr1_0Eq, h10F, h10B, h10Blk, h10St, h10W, h10Pend, _, h10Sz, h10Env, h10Sess, h10Bor, _⟩ :=
          frame_seal_ds (fr := fr1_0_raw) (f := gN) (b := b) (blk := 1) (st := 0) (rs := fr1_0_raw.roots) (n := b.values.size)
            h014F h014B rfl rfl rfl h014Pend rfl (by simp [fr1_0_raw, fr0_18, fr0_17, fr0_16, fr0_15, h014Sz])
        obtain ⟨G3, w3, st3, env3, fr3, hG2_G3, hG3Sp, hG3Objs, hrel3, heIn3, hwr3, hlenWord3,
          hEv3L, hEv3P, hEv3E, hblksRet, hStepsShort, h3B, h3Blk, h3St, h3W, h3P, h3Sz, h3Sess, h3Bor, h3Len, h3Enc, h3Ptr⟩ :=
          dynStringLoad_short (rest := rest) hrel2 heIn2 hslot0Lt hlen32 rfl heLen hwr2 hlenWord2
            (by simp only [evalOp, env_get_ne (nodup_ne hndU0 (i := 9) (j := 1) rfl rfl (by decide)),
              env_get_ne (nodup_ne hndU0 (i := 8) (j := 1) rfl rfl (by decide))]; exact hU8_s0)
            (by simp only [evalOp, env_get_ne (nodup_ne hndU0 (i := 9) (j := 2) rfl rfl (by decide)),
              env_get_ne (nodup_ne hndU0 (i := 8) (j := 2) rfl rfl (by decide))]; exact hU8_len)
            (by simp only [evalOp, env_get_ne (nodup_ne hndU0 (i := 9) (j := 5) rfl rfl (by decide)),
              env_get_ne (nodup_ne hndU0 (i := 8) (j := 5) rfl rfl (by decide))]; exact hU8_enc)
            (by simp only [evalOp, env_get_ne (nodup_ne hndU0 (i := 9) (j := 7) rfl rfl (by decide)),
              env_get_ne (nodup_ne hndU0 (i := 8) (j := 7) rfl rfl (by decide))]; exact hU8_ptr)
            hbShort hbShortP hbShortB hbShortT hndS hbSNZ hbSNZP hbSNZB hbSNZT hndNZ
            hbSZ hbSZP hbSZB hbSZT hbSJ hbSJP hbSJB hbSJT hblksS
            hnf hnb1 hnb3 hp3 hnb4 hp4 hnb5 hp5 hnb6
            hss1 htm1 hv01Lt hvNe1Lt hnd1 htuLenN hc01 hl11 hr11 hcnd1 ht4B ht4A ht5B ht5A
            hss4 htm4 hv324Lt hvP32NLt hvLbN4Lt hvSwN4Lt hvF4Lt hnd4 hc324 hoff4Ok haO4 haL4 haSw4 hfSw4 ht6aB ht6aA
            hss5 htm5 hvU5Lt hvUF5Lt hnd5 hcu5 hfu5 ht6bB ht6bA
            hp6L hss6 htm6 hp6Lt hvF6Lt hnd6 hfp6 ht3aB ht3aA
            h10F h10B h10Blk h10St h10W h10Pend h10Sz
            (by rw [h10Sess]; exact h014SessEq) (by rw [h10Bor]; exact h014BorEq)
            (by rw [h10Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 18) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 17) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 16) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 2) (j := 15) rfl rfl (by decide))]; exact h014_s0)
            (by rw [h10Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 18) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 17) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 16) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 15) rfl rfl (by decide))]; exact h014_len)
            (by rw [h10Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 18) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 17) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 16) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 15) rfl rfl (by decide))]; exact h014_enc)
            (by rw [h10Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 13) (j := 18) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 13) (j := 17) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 13) (j := 16) rfl rfl (by decide)),
              succ_setVal_env_ne (nodup_ne hnd0 (i := 13) (j := 15) rfl rfl (by decide))]; exact h014_ptr)
            hlbOk hstwOk
        obtain ⟨hoRet, ⟨frRet, hStepsRet, hAtRet⟩, hvr⟩ :=
          dynStringLoad_ret (rest := rest) hrel3 heIn3 hlen64
            (by dsimp [encSz]; rw [roundUpWords_eq_wordCount_mul_32]) heLen hwr3 hlenWord3
            hEv3L hEv3P hEv3E hndR hbRet hbRetP hbRetB hbRetT hblksRet
            hnf hnb3 hss3 htm3 hvLuLt hvResNLt hnd3 haDu2 haF hrr3V
            h3B h3Blk h3St h3W h3P h3Sz h3Sess h3Bor h3Len h3Ptr h3Enc hdunc2Ok hfatOk
        subst hoRet
        refine ⟨fun vals hs' heq => ?_, fun _ heq => (by cases heq)⟩
        cases heq
        have hTo1 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr1_0 :: rest⟩ sDs w2 :=
          hPre14.trans (by rw [← hfr1_0Eq]; exact .step hN0_14 (.step hN0_15 (.step hN0_16 (.step hN0_17 (.single hBr1)))))
        exact ⟨G3, .agg #[.ptr e.addr, .int len, .int encSz], sDs, w3,
          W.le_trans hG_G1 (W.le_trans hG1_G2 hG2_G3),
          by rw [hG3Sp]; exact hG1Sp,
          cellsKeep_sameObjs hckToDs (hG3Objs.trans hG2Objs),
          ⟨fr0, s1, w, frRet, hEnt0, hTo1.trans (hStepsShort.trans hStepsRet), hAtRet⟩,
          hvr, hrel3⟩
      · -- LONG BRANCH!
        -- U: cmp eq 0 -> 0, br false -> bLong -> bLoop
        obtain ⟨envU10, hbvU10, hbm15⟩ := hbody_step_ok_ds (vals := [.int 1 0]) (st1 := st2) hbm14 (by
          simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self,
            Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.Val.bits, Fe.Sonatina.H.State.word,
            Fe.Sonatina.H.Val.word, Fe.Sonatina.CmpOp.eval, beq_eq_false_iff_ne.mpr hbit0,
            Bool.false_eq_true, ↓reduceIte]; rfl)
        have henvU10 := bindVals_one_eq hbvU10; subst henvU10
        have hbo0 := hbody_nil_eq hbm15; subst hbo0
        dsimp only at hres0
        have hblksL0 := hblocks_br_next_ds (cond := false) hb1T
          (by simp only [evalOp, Std.TreeMap.getElem?_insert_self, Bool.false_eq_true, ↓reduceIte]) hres0
        simp only [Bool.false_eq_true, ↓reduceIte] at hblksL0
        obtain ⟨boL0, hbmL0, hresL0⟩ := hblocks_step_body hbLong hbLongP hblksL0
        rw [hbLongB] at hbmL0; have hboL0 := hbody_nil_eq hbmL0; subst hboL0; dsimp only at hresL0
        have hblksLoop := hblocks_jump_next_ds hbLongT hresL0
        -- N: cmp eq false -> br nb2 -> store 0 to root 0 -> goto nb7
        have hcmpF : Fe.Sem.IntTy.compare .eq ((slot0 &&& 1 : Nat) : Int) ((0 : Nat) : Int) = false := by
          unfold Fe.Sem.IntTy.compare
          exact beq_eq_false_iff_ne.mpr (by exact_mod_cast hbit0)
        rw [hcmpF] at hN0_17
        let fr0_18 := (fr0_17.setVal vEqN (.bool false)).succ
        have hBr2 : StepTo P (specHost regionLen creations) I ⟨fr0_18 :: rest⟩ sDs w2
            ⟨{ fr0_18 with block := 2, stmt := 0, work := [] } :: rest⟩ sDs w2 := by
          have h := step_branch_empty_ds (P := P) (host := specHost regionLen creations) (I := I)
            (fr := fr0_18) (blk := nb0) (tgtBlk := nb2) (cnd := cnd0) (tT := t1_0) (tF := t2_0) (cond := false)
            (rest := rest) (s := sDs) (w := w2)
            (h014B ▸ hnf) (by show fr0_14s.body.blocks[fr0_14s.block]? = _; rw [h014B, h014Blk]; exact hnb0)
            (by show nb0.statements[fr0_14s.stmt + 1 + 1 + 1 + 1]? = none; rw [h014St]; exact hSt0End) rfl htm0
            (by rw [hcnd0]; exact succ_setVal_env_self (fr := fr0_17) (by rw [succ_setVal_env_size, succ_setVal_env_size, succ_setVal_env_size, h014Sz]; exact hvEqNLt))
            (by show fr0_14s.body.blocks[t2_0.block]? = some nb2; rw [h014B, ht20B]; exact hnb2) hp2 ht20A
          simpa [ht20B] using h
        let fr2_0_raw : Frame := { fr0_18 with block := 2, stmt := 0, work := [] }
        obtain ⟨fr2_0, hfr2_0Eq, h20F, h20B, h20Blk, h20St, h20W, h20Pend, h20Rts, h20Sz, h20Env, h20Sess, h20Bor, _⟩ :=
          frame_seal_ds (fr := fr2_0_raw) (f := gN) (b := b) (blk := 2) (st := 0) (rs := fr2_0_raw.roots) (n := b.values.size)
            h014F h014B rfl rfl rfl h014Pend rfl (by simp [fr2_0_raw, fr0_18, fr0_17, fr0_16, fr0_15, h014Sz])
        have h20_r0 : fr2_0.roots[0]? = some (some (.cell s.cells.size [])) := by
          rw [h20Rts]
          show fr0_18.roots[0]? = some (some (.cell s.cells.size []))
          exact succ_setVal_root0 (h014B ▸ hroots0) hrt0Slot
            (succ_setVal_root0 (h014B ▸ hroots0) hrt0Slot
              (succ_setVal_root0 (h014B ▸ hroots0) hrt0Slot
                (succ_setVal_root0 (h014B ▸ hroots0) hrt0Slot h014_r0)))
        have h20_0 : fr2_0.env[0]? = some (some (.ref (.host .storage slot none))) := by
          rw [h20Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 18) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 17) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 16) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 0) (j := 15) rfl rfl (by decide))]; exact h014_0
        have h20_len : fr2_0.env[vLenN]? = some (some (.int len)) := by
          rw [h20Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 18) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 17) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 16) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 4) (j := 15) rfl rfl (by decide))]; exact h014_len
        have h20_enc : fr2_0.env[vEncN]? = some (some (.int encSz)) := by
          rw [h20Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 18) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 17) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 16) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 10) (j := 15) rfl rfl (by decide))]; exact h014_enc
        have h20_ptr : fr2_0.env[vPtrN]? = some (some (.ptr e.addr)) := by
          rw [h20Env, succ_setVal_env_ne (nodup_ne hnd0 (i := 13) (j := 18) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 13) (j := 17) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 13) (j := 16) rfl rfl (by decide)),
            succ_setVal_env_ne (nodup_ne hnd0 (i := 13) (j := 15) rfl rfl (by decide))]; exact h014_ptr
        have hc0LtDs : s.cells.size < sDs.cells.size := by
          have h1 : s.cells.size < s1.cells.size := by simp [s1]
          exact Nat.lt_of_lt_of_le h1 hckDs.1
        have hnoObj : ∀ obj ∈ G2.objs, obj.cell ≠ s.cells.size := by
          intro obj hobj
          have hlt := objs_lt_cells hrel obj (hG2Objs ▸ hobj)
          omega
        let sLoop0 : InterpState := { sDs with cells := sDs.cells.set! s.cells.size (some (.int 0)) }
        obtain ⟨fr7_0, hrelL0, hckL0, hc0Loop, hStepsNb2, h70F, h70B, h70Blk, h70St, h70W, h70Pend, h70Sz,
          h70_r0, h70Sess, h70Bor, h70_0, h70_len, h70_enc, h70_ptr⟩ :=
          dynStringLoad_nb2_init (rest := rest) hnf hnb2 hnb7 hp7 hroots0 hrt0Slot
            hss2 htm2 hv02Lt hv0F2Lt hnd2 hc02 hf02V (pb_beq_root0 hplR02B) hplR02P hsv02V ht7aB ht7aA
            hrel2 hckToDs hG2Objs hnoObj hc0LtDs h20F h20B h20Blk h20St h20W h20Pend h20Sz
            (h20Sess.trans h014SessEq) (h20Bor.trans h014BorEq) h20_r0 h20_0 h20_len h20_enc h20_ptr
        let envL0 : HEnv := (envU8s.insert vBit (.int 256 (slot0 &&& 1))).insert vEq0 (.int 1 0)
        have hL0_slot : evalOp envL0 (.var vSlot) = some (.int 256 slot) := by
          simp only [envL0, evalOp, env_get_ne (nodup_ne hndU0 (i := 9) (j := 0) rfl rfl (by decide)),
            env_get_ne (nodup_ne hndU0 (i := 8) (j := 0) rfl rfl (by decide))]; exact hU8_slot
        have hL0_len : evalOp envL0 (.var vLen) = some (.int 256 len) := by
          simp only [envL0, evalOp, env_get_ne (nodup_ne hndU0 (i := 9) (j := 2) rfl rfl (by decide)),
            env_get_ne (nodup_ne hndU0 (i := 8) (j := 2) rfl rfl (by decide))]; exact hU8_len
        have hL0_enc : evalOp envL0 (.var vEncSz) = some (.int 256 encSz) := by
          simp only [envL0, evalOp, env_get_ne (nodup_ne hndU0 (i := 9) (j := 5) rfl rfl (by decide)),
            env_get_ne (nodup_ne hndU0 (i := 8) (j := 5) rfl rfl (by decide))]; exact hU8_enc
        have hL0_ptr : evalOp envL0 (.var vPtr) = some (.ptr e.block 0) := by
          simp only [envL0, evalOp, env_get_ne (nodup_ne hndU0 (i := 9) (j := 7) rfl rfl (by decide)),
            env_get_ne (nodup_ne hndU0 (i := 8) (j := 7) rfl rfl (by decide))]; exact hU8_ptr
        have hG12Le : G ≤ G2 := W.le_trans hG_G1 hG1_G2
        have hckL0G2 : CellsKeep s.cells.size s sLoop0 G2 G2 :=
          ⟨hckL0.1,
           fun id hid h => hckL0.2.1 id hid (by simpa [G2, hG1Eq] using h),
           fun e' he' hlt => by
             obtain ⟨e'', he'', hce⟩ := hckL0.2.2.1 e' he' hlt
             exact ⟨e'', hG2Objs ▸ he'', hce⟩,
           hckL0.2.2.2⟩
        obtain ⟨G3, s3, w3, st3, env3, fr3, hG2_G3, hG3Sp, hrel3, heIn3, hck3, hwr3, hlenWord3,
          hEv3L, hEv3P, hEv3E, hblksRet, hStepsLoop, h3B, h3Blk, h3St, h3W, h3P, h3Sz, h3Sess, h3Bor, h3Len, h3Enc, h3Ptr⟩ :=
          dynStringLoad_loop (rest := rest) (s0 := s) (G0 := G2) (n0 := s.cells.size) (cRoot0 := s.cells.size)
            info hslot hlen64 rfl heLen hroots0 hrt0Slot hentFind hspE hcod hpinE
            (Nat.le_refl _) (Nat.le_refl _) hnf
            hbLoop hbLoopP hbLoopB hbLoopT hbidNe hndL
            hbBody hbBodyP hbBodyB hbBodyT hndB hbExit hbExitP hbExitB hbExitT
            hnb7 hnb8 hnb9 hp7 hp8 hp9 ⟨nb3, hnb3, hp3⟩
            hss7 htm7 hvI7Lt hvIF7Lt hvWc2NLt hvLt7Lt hnd7 htuIF7 ⟨pb_beq_root0 hplR07B, hplR07P⟩
            hfI7V haW7 hl7V hr7V hcnd7V ht8B ht8A ht9B ht9A
            hss8 htm8 hvKeyLt hvWordNLt hvI1Lt hvIF1Lt hv32aLt hvOff1NLt hvRemNLt hvLbNLt
            hvLbFLt hv32bLt hvI2Lt hvIF2Lt hv32cLt hvOff2NLt hvDstOffNLt hvDstUNLt
            hvDstPNLt hvSwNLt hv1NLt hvI3Lt hvNxtNLt hvNxtFLt hvU8Lt hnd8
            htuLenN htuIF1 htu32b htuIF2 htuI3
            ⟨pb_beq_root0 hplR0aB, hplR0aP⟩ (pb_beq_cap0 hplEntB) (path_beq_f0e hplEntP) hplEntTy ⟨pb_beq_root0 hplR0bB, hplR0bP⟩ hfI1V
            hc32a hl81V hr81V hl82V hr82V haLb hfLbV hc32b ⟨pb_beq_root0 hplR0cB, hplR0cP⟩ hfI2V
            hc32c hl83V hr83V hl84V hr84V haDu1 hoff2Ok haO2 haSw2 hc1 ⟨pb_beq_root0 hplR0dB, hplR0dP⟩
            hl85V hr85V hfNxtV ⟨pb_beq_root0 hplR0eB, hplR0eP⟩ hsvNxtV hcu8 ht7bB ht7bA
            hss9 htm9 hvU9Lt hvUF9Lt hnd9 hcu9 hfu9V ht3bB ht3bA
            hwcOk hlocOk hlbOk hdunc1Ok hstwOk
            (wordCount len) 0 G2 sLoop0 w2 st2 o envL0 bidLong fr7_0
            (by omega) (.inl ⟨rfl, rfl⟩)
            hL0_slot hL0_len hL0_enc hL0_ptr
            hrelL0 heIn2 (W.le_refl G2) rfl hnoObj
            (by simpa using hwr2) hlenWord2 hckL0G2 hc0Loop
            h70F h70B h70Blk h70St h70W h70Pend h70Sz h70_r0 h70Sess h70Bor
            h70_0 h70_len h70_enc h70_ptr hblksLoop
        obtain ⟨hoRet, ⟨frRet, hStepsRet, hAtRet⟩, hvr⟩ :=
          dynStringLoad_ret (rest := rest) hrel3 heIn3 hlen64
            (by dsimp [encSz]; rw [roundUpWords_eq_wordCount_mul_32]) heLen hwr3 hlenWord3
            hEv3L hEv3P hEv3E hndR hbRet hbRetP hbRetB hbRetT hblksRet
            hnf hnb3 hss3 htm3 hvLuLt hvResNLt hnd3 haDu2 haF hrr3V
            h3B h3Blk h3St h3W h3P h3Sz h3Sess h3Bor h3Len h3Ptr h3Enc hdunc2Ok hfatOk
        subst hoRet
        refine ⟨fun vals hs' heq => ?_, fun _ heq => (by cases heq)⟩
        cases heq
        have hTo7 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr7_0 :: rest⟩ sLoop0 w2 :=
          hPre14.trans (by
            have hA : Steps P (specHost regionLen creations) I ⟨fr0_14s :: rest⟩ sDs w2 ⟨fr2_0 :: rest⟩ sDs w2 := by
              rw [← hfr2_0Eq]; exact .step hN0_14 (.step hN0_15 (.step hN0_16 (.step hN0_17 (.single hBr2))))
            exact hA.trans hStepsNb2)
        have hck3G : CellsKeep s.cells.size s s3 G G3 :=
          ⟨hck3.1,
           fun id hid h => hck3.2.1 id hid (by simpa [G2, hG1Eq] using h),
           fun e' he' hlt => by
             obtain ⟨e'', he'', hce⟩ := hck3.2.2.1 e' he' hlt
             exact ⟨e'', hG2Objs.symm ▸ he'', hce⟩,
           hck3.2.2.2⟩
        exact ⟨G3, .agg #[.ptr e.addr, .int len, .int encSz], s3, w3,
          W.le_trans hG12Le hG2_G3,
          by rw [hG3Sp]; exact hG1Sp,
          hck3G,
          ⟨fr0, s1, w, frRet, hEnt0, hTo7.trans (hStepsLoop.trans hStepsRet), hAtRet⟩,
          hvr, hrel3⟩
    · -- OOM Panic(65): 2^64 ≤ encSz < 2^256
      have hencGe : 2 ^ 64 ≤ encSz := by omega
      obtain ⟨hoAl, hExAl⟩ := allocBytes_panic65 (regionLen := regionLen) (creations := creations) (I := I)
        (s := sDs) (w := w)
        (rest := { fr0_11 with work := [], pending := some ⟨.define vPN, #[]⟩ } :: rest)
        hallocOk hp65Ok hencGe henc256 hcAl
      rw [hoAl] at hbm10
      rw [hbm10] at hres0
      refine ⟨fun _ _ h => (by rw [hres0] at h; cases h), fun out' h => ?_⟩
      rw [hres0] at h; cases h
      obtain ⟨mEx, sEx, wEx, hStEx, hExit⟩ := steps_call_body_exits
        ⟨h010B ▸ hnf, by show fr0_10s.body.blocks[fr0_10s.block]? = _; rw [h010B, h010Blk]; exact hnb0,
         by show nb0.statements[fr0_10s.stmt + 1]? = _; rw [h010St]; exact hSt0 11 _ rfl, rfl⟩
        hmaAl hallocB hExAl
      exact ⟨.panic 65, .inr ⟨fr0, s1, w, mEx, sEx, wEx, hEnt0, hPre11.trans hStEx, hExit⟩,
        .revert (panicData 65), rfl, .panic 65⟩

/-! ## Section 5: Whole-Function Recognizer Wrapper (`FuncPost` shape for `LibFunc.lean`) -/

def dynStringLoadRecOk (B : Budgets) (P : Program) (U : HModule) (r : FnRec) : Bool :=
  !B.isEmpty && decide (2 ^ 64 ≤ budgetOf B r.symbol) &&
  match r.origin, r.params, r.ret with
  | .body fid [.stateRef .storage] false, [⟨.param 0, .stateRef .storage⟩], .dynString =>
    (dynStringLoadOk P U r.symbol fid).isSome
  | _, _, _ => false

theorem dynStringLoadRecOk_body {B : Budgets} {P : Program} {U : HModule} {r : FnRec}
    (h : dynStringLoadRecOk B P U r = true) :
    ∃ f func owner proj dimpl res body,
      r.func? = some f ∧ P.funcs[f]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  unfold dynStringLoadRecOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, hmatch⟩ := h
  split at hmatch; swap; · cases hmatch
  rename_i fid horig hparams hret
  obtain ⟨spec, hspec⟩ := Option.isSome_iff_exists.mp hmatch
  unfold dynStringLoadOk at hspec
  obtain ⟨_, _, h1⟩ := Option.bind_eq_some_iff.mp hspec
  obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨b, hb, _⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨fn, ow, pr, di, rs, hfn, hfk⟩ := bodyOf_func_kind hb
  exact ⟨fid, fn, ow, pr, di, rs, b, by simp [FnRec.func?, horig], hfn, hfk⟩

theorem dynStringLoadRecOk_budget {B : Budgets} {P : Program} {U : HModule} {r : FnRec}
    (h : dynStringLoadRecOk B P U r = true) : 2 ^ 64 ≤ budgetOf B r.symbol := by
  unfold dynStringLoadRecOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem dynStringLoadRec_sound {B : Budgets} {P : Program} {S : HSection} {r : FnRec} {fid : FuncId}
    {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State} {o : FOut} {G : W}
    {s : InterpState} {w : World} {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (hok : dynStringLoadRecOk B P S.module r = true) (hfid : r.func? = some fid)
    (hbd : budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < heapBudget)
    (ha : ArgsRelB G s r args effects vs)
    (hrel : StRel G s w hs)
    (hrun : ExecFunc S I r.symbol vs hs o) :
    (∀ vals hs', o = .ret vals hs' → ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → QuietB rest → ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
        OutMatches out e) := by
  unfold dynStringLoadRecOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨_, hbudGe⟩, hmatch⟩ := hok
  split at hmatch; swap; · cases hmatch
  rename_i fid' horig hparams hret
  have hfidEq : fid' = fid := by simp [FnRec.func?, horig] at hfid; exact hfid
  subst fid'
  obtain ⟨⟨revU, revN⟩, hspec⟩ := Option.isSome_iff_exists.mp hmatch
  have ⟨hargsSz, hvsLen⟩ : args.size = 1 ∧ vs.length = 1 := by
    have h1 := ha.1; have h2 := ha.2.1
    simp [FnRec.arity, horig, hparams] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨arg0, hargsEq⟩ : ∃ a0, args = #[a0] := by
    have hlen : args.toList.length = 1 := by simpa using hargsSz
    cases h : args.toList with
    | nil => simp [h] at hlen
    | cons a0 tl => cases tl with | cons _ _ => simp [h] at hlen | nil => exact ⟨a0, by cases args; simp at h; subst h; rfl⟩
  obtain ⟨v0U, hvsEq⟩ : ∃ v, vs = [v] := by
    cases vs with | nil => simp at hvsLen | cons v tl => cases tl with | nil => exact ⟨v, rfl⟩ | cons _ _ => simp at hvsLen
  subst hargsEq hvsEq
  have hvr0 : ValRel G s (.stateRef .storage) arg0 (some v0U) := by
    have h := ha.2.2.1 0 ⟨.param 0, .stateRef .storage⟩ v0U (by simp [hparams]) rfl
    simpa [InputRelB] using h
  cases arg0 with
  | ref r' =>
    cases r' with
    | host sp slot lane =>
      cases lane with
      | some _ => cases v0U <;> simp [ValRel] at hvr0
      | none =>
        cases v0U with
        | int bits slotU =>
          simp only [ValRel] at hvr0
          obtain ⟨rfl, _, rfl, rfl⟩ := hvr0
          have hpos : budgetOf B r.symbol > 0 := by omega
          have hbud64 : G.req0 + G.spent + 2 ^ 64 < heapBudget := by have := hbd hpos; omega
          have hres := dynStringLoad_sound (regionLen := regionLen) (creations := creations) (I := I)
            (effects := effects) (rest := rest) hspec hrel hbud64 hrun
          refine ⟨fun vals hs' heq => ?_, fun out heq _ => hres.2 out heq⟩
          obtain ⟨G', v, s', w', hle, hsp, hck, hRet, hvr, hrel'⟩ := hres.1 vals hs' heq
          exact ⟨G', v, s', w', hle, by omega, hck, hRet, by rw [hret]; exact hvr, hrel'⟩
        | _ => simp [ValRel] at hvr0
    | _ => cases v0U <;> simp [ValRel] at hvr0
  | _ => cases v0U <;> simp [ValRel] at hvr0

end Fe.Link2.DynString
