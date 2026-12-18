import Fe.Sonatina.Link2.DynStringReturnHelpers
import Fe.Sonatina.Link2.DynStringLit
import Fe.Sonatina.Link2.EventsEncode2
import Fe.Sonatina.Link2.EventsEncode3
import Fe.Sonatina.Link2.EventsEncode4
import Fe.Sonatina.Link2.EventsBodyHelpers
import Fe.Sonatina.Link2.ExecM

/-!
# Soundness for Dynamic ABI Return of `DynString` (M5b)

Proves simulation for the 4 top-level functions of the `DynString` return path:
1. `encodeFieldDyn_sound`: `core::abi::encode_field<Sol, DynString>` (live dynamic path)
2. `encodeSingleRootAllocDyn_sound`: `core::abi::encode_single_root_alloc<Sol, DynString>`
3. `encodeReturnAllocDyn_sound`: `core::abi::encode_return_alloc<Sol, DynString>`
4. `returnValueDyn_sound` & `returnValueDynRec_sound`: `<Evm as ContractHost>::return_value<Sol, DynString>`
-/

namespace Fe.Link2.DynString

open Ethereum Ethereum.EVM Fe Fe.IR Fe.Sem Fe.EVM Fe.Link2 Fe.Link2.Events Fe.Link2.SendValue
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HSection HModule HFunc HBlock BOut FOut
  ExecBody ExecBlocks ExecFunc stepInst stepTerm evalOp bindVals align32 heapBudget)

/-! ## Section 1: Small `EnterOk`, Stepping, and U-side Helpers -/

private theorem guard_some {α : Type} {c : Bool} {k : Option α} {x : α}
    (h : (if (!c) = true then none else k) = some x) : c = true ∧ k = some x := by
  cases hc : c with
  | false => simp [hc] at h
  | true => simp [hc] at h; exact ⟨rfl, h⟩

private theorem if_pos_some {α : Type} {c : Bool} {k : Option α} {x : α}
    (h : (if c = true then k else none) = some x) : c = true ∧ k = some x := by
  cases hc : c with
  | false => simp [hc] at h
  | true => simp [hc] at h; exact ⟨rfl, h⟩

private theorem opt_bind_some_eq {α β : Type} {a : α} {f : α → Option β} {y : β}
    (h : Option.bind (some a) f = some y) : f a = some y := h

private theorem hbody_call_out {S : HSection} {I : ExecutionEnv} {env : HEnv} {st : Fe.Sonatina.H.State}
    {dsts : List (Nat × Fe.Sonatina.Ty)} {g : String} {ops : List Fe.Sonatina.Operand}
    {vs : List Fe.Sonatina.H.Val} {rest : List HStmt} {bo : BOut}
    (h : ExecBody S I env (⟨dsts, .base (.call g ops)⟩ :: rest) st bo)
    (hev : ops.mapM (evalOp env) = some vs) :
    ∃ o, ExecFunc S I g vs st o ∧
      match o with
      | .ret vals st1 => ∃ env1, bindVals S.module.structs env dsts vals = some env1 ∧ ExecBody S I env1 rest st1 bo
      | .halt out => bo = .halt out := by
  rcases Fe.Link2.DynString.hbody_call_step h hev with ⟨vals, st1, env1, hc, hb, hr⟩ | ⟨out, hc, rfl⟩
  · exact ⟨.ret vals st1, hc, env1, hb, hr⟩
  · exact ⟨.halt out, hc, rfl⟩

private theorem getElem?_set!_self {α : Type} [Inhabited α] {xs : Array α} {i : Nat} {v : α}
    (h : i < xs.size) : (xs.set! i v)[i]? = some v := by
  simp [Array.set!_eq_setIfInBounds, h]

private theorem getElem?_set!_of_ne {α : Type} [Inhabited α] {xs : Array α} {i j : Nat} {v : α}
    (h : i ≠ j) : (xs.set! i v)[j]? = xs[j]? := by
  simp [Array.set!_eq_setIfInBounds, h]

private theorem setVal_env_self {fr : Frame} {v : ValueId} {x : Value} (h : v < fr.env.size) :
    (fr.setVal v x).env[v]? = some (some x) := by
  simp [Frame.setVal, h]

private theorem setVal_env_ne {fr : Frame} {v w : ValueId} {x : Value} (h : v ≠ w) :
    (fr.setVal v x).env[w]? = fr.env[w]? := by
  simp [Frame.setVal, h]

private theorem setVal_env_size {fr : Frame} {v : ValueId} {x : Value} :
    (fr.setVal v x).env.size = fr.env.size := by
  simp [Frame.setVal]

private theorem succ_setVal_env_self {fr : Frame} {v : ValueId} {x : Value} (h : v < fr.env.size) :
    (fr.setVal v x).succ.env[v]? = some (some x) := setVal_env_self h

private theorem succ_setVal_env_ne {fr : Frame} {v w : ValueId} {x : Value} (h : v ≠ w) :
    (fr.setVal v x).succ.env[w]? = fr.env[w]? := setVal_env_ne h

private theorem succ_setVal_env_size {fr : Frame} {v : ValueId} {x : Value} :
    (fr.setVal v x).succ.env.size = fr.env.size := setVal_env_size

private theorem frame_seal {fr : Frame} {f : FuncId} {b : Body} {blk st : Nat}
    {rs : Array (Option Ref)} {n : Nat}
    (hf : fr.func = f) (hb : fr.body = b) (hblk : fr.block = blk) (hst : fr.stmt = st)
    (hw : fr.work = []) (hp : fr.pending = none) (hr : fr.roots = rs) (hsz : fr.env.size = n) :
    ∃ fr' : Frame, fr' = fr ∧
      fr'.func = f ∧ fr'.body = b ∧ fr'.block = blk ∧ fr'.stmt = st ∧
      fr'.work = [] ∧ fr'.pending = none ∧ fr'.roots = rs ∧ fr'.env.size = n ∧
      (∀ i : Nat, fr'.env[i]? = fr.env[i]?) ∧
      fr'.sessions = fr.sessions ∧ fr'.flags = fr.flags ∧
      frameCopies fr' = frameCopies fr :=
  ⟨fr, rfl, hf, hb, hblk, hst, hw, hp, hr, hsz, fun _ => rfl, rfl, rfl, rfl⟩

private theorem frameCopies_succ_setVal {fr : Frame} (hw : fr.work = []) (v : ValueId) (x : Value) :
    frameCopies (fr.setVal v x).succ = frameCopies fr := by
  cases fr; simp only [Frame.setVal, Frame.succ] at *; subst hw; rfl

private theorem frameCopies_succ {fr : Frame} (hw : fr.work = []) :
    frameCopies fr.succ = frameCopies fr := by
  cases fr; simp only [Frame.succ] at *; subst hw; rfl

private theorem hblocks_jump_next {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv}
    {st : Fe.Sonatina.H.State} {t : HTerm} {d : Nat} {prev : Option Nat} {o : FOut}
    (ht : t = .base (.jump d))
    (hres : (∃ d', stepTerm I env st t = .goto d' ∧ ExecBlocks S I f env prev d' st o) ∨
            (∃ vs, stepTerm I env st t = .ret vs ∧ o = .ret vs st) ∨
            (∃ out, stepTerm I env st t = .halt out ∧ o = .halt out)) :
    ExecBlocks S I f env prev d st o := by
  subst ht
  rcases hres with ⟨d', h, hblks⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
  · simp only [stepTerm] at h; cases h; exact hblks
  · simp only [stepTerm] at h; cases h
  · simp only [stepTerm] at h; cases h

private theorem list_foldlM_congr {m : Type → Type} [Monad m] {α β : Type}
    {f g : α → β → m α} {xs : List β} {init : α}
    (h : ∀ a b, b ∈ xs → f a b = g a b) : xs.foldlM f init = xs.foldlM g init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldlM_cons, h init x (by simp)]
    congr 1; funext a; exact ih fun a' b' hb' => h a' b' (List.mem_cons_of_mem x hb')

private theorem plainRef_pinRef {P : Program} {ty : TypeId} {r : Ref} (h : plainRef r = true) :
    plainRef (pinRef P ty r) = true := by
  cases r with
  | cell _ _ => rfl
  | host _ _ l => cases l <;> simp [pinRef, plainRef] at h ⊢; exact h
  | entryLane _ _ _ _ _ _ _ => simp [plainRef] at h

private theorem frameCopies_borrows_empty (fr : Frame) (h : frameCopies fr = #[]) :
    fr.borrows.map (·.2) = #[] := by
  cases fr with
  | mk _ _ _ _ _ _ _ _ s _ =>
    cases s
    simp only [frameCopies, Array.append_eq_empty_iff] at h
    exact h.2

private theorem steps_makeView_capTarget_plain {P : Program} {host : Fe.Host.Host Fe.EVM.Env World}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid : Nat} {v car : ValueId}
    {ty innerTy : TypeId} {ck : Fe.IR.CapabilityKind} {cinfo : Fe.IR.TypeInfo}
    {r0 : Ref} {vi : Fe.IR.ValueInfo}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.makeView ⟨.capabilityTarget car, #[], ty⟩ .read)⟩)
    (hvi : fr.body.values[car]? = some vi)
    (hcinfo : P.types[vi.ty]? = some cinfo)
    (hck : cinfo.kind = .capability ck innerTy)
    (hcar : fr.env[car]? = some (some (.ref r0)))
    (hpr : plainRef r0 = true)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (wholeRef (pinRef P innerTy r0)))).succ :: rest⟩ s w := by
  have hcarTy : (fr.valueTy car : InterpM Fe.EVM.Env World TypeId) = pure vi.ty := by
    simp [Frame.valueTy, hvi, expectSome_some]
  set r1 := pinRef P innerTy r0
  have hpr1 : plainRef r1 = true := plainRef_pinRef hpr
  have hs1 : StepTo P host I ⟨fr :: rest⟩ s w
      ⟨{ fr with work := [.walk r1 innerTy [] (.borrow v ty false)] } :: rest⟩ s w := by
    unfold StepTo; rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, placeBase, Frame.value, hcar, hcarTy, selectAccess,
      typeInfo, hcinfo, hck, expectSome_some, pure_bind,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
    rfl
  have hs2 : StepTo P host I
      ⟨{ fr with work := [.walk r1 innerTy [] (.borrow v ty false)] } :: rest⟩ s w
      ⟨{ fr with work := [.define v (.ref (wholeRef r1))] } :: rest⟩ s w := by
    cases hr1 : r1 with
    | entryLane _ _ _ _ _ _ _ => rw [hr1] at hpr1; simp [plainRef] at hpr1
    | cell _ _ =>
      unfold StepTo
      simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
        wholeRef, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
        Except.map]
      rfl
    | host sp a l =>
      rw [hr1] at hpr1
      cases l with
      | none =>
        unfold StepTo
        simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
          wholeRef, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
          Except.map]
        rfl
      | some lane =>
        have hnp : lane.partial = false := by cases hp : lane.partial <;> simp [plainRef, hp] at hpr1; rfl
        unfold StepTo
        simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
          wholeRef, hnp, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
          Except.map]
        rfl
  have hs3 : StepTo P host I
      ⟨{ fr with work := [.define v (.ref (wholeRef r1))] } :: rest⟩ s w
      ⟨(fr.setVal v (.ref (wholeRef r1))).succ :: rest⟩ s w := by
    unfold StepTo
    simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
      define_eq (fr := { fr with work := [.define v (.ref (wholeRef r1))] }) (by simpa using hv),
      next_eq (fr := ({ fr with work := [.define v (.ref (wholeRef r1))] }).setVal v (.ref (wholeRef r1)))
        hat.flags hat.block hat.stmt,
      StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure,
      Except.map]
    simp [Frame.setVal, Frame.succ]
  exact .step hs1 (.step hs2 (.step hs3 (.refl _ _ _)))

private theorem stRel_writeTempSlice {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    {objBlk b o len : Nat}
    (hrel : StRel G s w st)
    (hobj : ObjBlock st objBlk 64) (ho : o < 2 ^ 256) (hlen : len < 2 ^ 256)
    (hNotObj : ∀ e ∈ G.objs, e.block ≠ objBlk)
    (hNotHeap : ∀ e ∈ G.heap, e.block ≠ objBlk) :
    let v : Fe.Sonatina.H.Val := .agg [.ptr b o, .int 256 len]
    let st' : Fe.Sonatina.H.State := st.write (.at objBlk 0) v.cells
    StRel G s w st' := by
  intro v st'
  obtain ⟨hobj', hwr0, hwr1, _, _⟩ := tempSlice_store_loads (b := b) (o := o) (len := len) hobj ho hlen
  have hb_ne : ∀ b', b' ≠ objBlk → st'.blocks[b']? = st.blocks[b']? := fun b' hne => by
    show (st.write (.at objBlk 0) v.cells).blocks[b']? = _
    rw [Fe.Sonatina.H.write_blocks_get?]; cases st.blocks[b']? <;> simp [hne]
  have haddr : st'.addrOf = st.addrOf := Fe.Sonatina.H.addrOf_write st (.at objBlk 0) v.cells
  have hsz : st'.blocks.size = st.blocks.size := Fe.Sonatina.H.write_blocks_size st objBlk 0 v.cells
  have hcells_ne : ∀ b', b' ≠ objBlk → ∀ o' n, st'.cellsAt b' o' n = st.cellsAt b' o' n := by
    intro b' hne o' n; simp [Fe.Sonatina.H.State.cellsAt, hb_ne b' hne]
  have hload_ne : ∀ b', b' ≠ objBlk → ∀ o' ty, st'.load b' o' ty = st.load b' o' ty := by
    intro b' hne o' ty; simp [Fe.Sonatina.H.State.load, hcells_ne b' hne, haddr]
  have hloadTy_ne : ∀ structs b', b' ≠ objBlk → ∀ fuel o' ty,
      st'.loadTy structs b' fuel o' ty = st.loadTy structs b' fuel o' ty := by
    intro structs b' hne fuel
    induction fuel with
    | zero => intro o' ty; cases ty <;> simp [Fe.Sonatina.H.State.loadTy, hload_ne b' hne]
    | succ fuel ih =>
      intro o' ty
      cases ty with
      | int _ | ptr _ | objRef _ => simp [Fe.Sonatina.H.State.loadTy, hload_ne b' hne]
      | struct _ | array _ _ | unit | constRef _ | enum _ =>
        unfold Fe.Sonatina.H.State.loadTy
        congr 1; funext tys; congr 1
        exact list_foldlM_congr fun acc t _ => by rw [ih]
  have hloadV_ne : ∀ structs b', b' ≠ objBlk → ∀ fuel o' ty,
      st'.loadV structs b' fuel o' ty = st.loadV structs b' fuel o' ty := by
    intro structs b' hne fuel
    induction fuel with
    | zero => intro o' ty; cases ty <;> simp [Fe.Sonatina.H.State.loadV, hcells_ne b' hne, hload_ne b' hne]
    | succ fuel ih =>
      intro o' ty
      cases ty with
      | int _ | ptr _ | objRef _ => simp [Fe.Sonatina.H.State.loadV, hcells_ne b' hne, hload_ne b' hne]
      | enum name =>
        unfold Fe.Sonatina.H.State.loadV
        congr 1; funext ⟨tb, vs⟩; dsimp only; rw [ih]; congr 1; funext ⟨tag, _⟩
        cases tag with
        | int _ t =>
          dsimp only; split
          · congr 1; funext tys; congr 1; exact list_foldlM_congr fun acc t' _ => by rw [ih]
          · rfl
        | _ => rfl
      | struct _ | array _ _ | unit | constRef _ =>
        unfold Fe.Sonatina.H.State.loadV
        congr 1; funext tys; congr 1; exact list_foldlM_congr fun acc t _ => by rw [ih]
  have hallObj : ∀ lo n, (st'.cellsAt objBlk lo n).all Fe.Sonatina.H.MByte.written = true := by
    obtain ⟨blk', hget', _, hsz', hby', _⟩ := hobj'
    have hget'' : st'.blocks[objBlk]? = some blk' := hget'
    have hbyteW : ∀ k, (blk'.bytes.getD k (.byte 0)).written = true := by
      intro k
      by_cases hk32 : k < 32
      · have hmem : blk'.bytes.getD (0 + k) (.byte 0) ∈ st'.cellsAt objBlk 0 32 := by
          rw [Fe.Sonatina.H.State.cellsAt, hget'']
          exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk32, rfl⟩
        simpa using List.all_eq_true.mp hwr0 _ hmem
      · by_cases hk64 : k < 64
        · have hmem : blk'.bytes.getD (32 + (k - 32)) (.byte 0) ∈ st'.cellsAt objBlk 32 32 := by
            rw [Fe.Sonatina.H.State.cellsAt, hget'']
            exact List.mem_map.mpr ⟨k - 32, List.mem_range.mpr (by omega), rfl⟩
          have heq : 32 + (k - 32) = k := by omega
          simpa [heq] using List.all_eq_true.mp hwr1 _ hmem
        · simp [Array.getD, hby', show ¬(k < 64) from hk64, Fe.Sonatina.H.MByte.written]
    intro lo n
    rw [Fe.Sonatina.H.State.cellsAt, hget'', List.all_eq_true]
    intro mb hmem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
    exact hbyteW (lo + i)
  refine
    { world := ⟨hrel.world.1, hrel.world.2.1, hrel.world.2.2.1, hrel.world.2.2.2.1, hrel.world.2.2.2.2⟩
      objs :=
        { inj := hrel.objs.inj
          cellFree := hrel.objs.cellFree
          tyMatch := hrel.objs.tyMatch
          frags := fun e he blk hblk => by
            rw [hb_ne e.block (hNotObj e he)] at hblk; rw [hsz]; exact hrel.objs.frags e he blk hblk
          block := fun e he => by
            obtain ⟨n, hn, blk, hblk, rest⟩ := hrel.objs.block e he
            exact ⟨n, hn, blk, (hb_ne e.block (hNotObj e he)).trans hblk, rest⟩
          cell := fun e he => by
            have hne := hNotObj e he
            obtain ⟨x, hx, hrest⟩ := hrel.objs.cell e he
            refine ⟨x, hx, ?_⟩
            cases x with
            | none => intro n hn; rw [hcells_ne e.block hne]; exact hrest n hn
            | some val =>
              obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
              refine ⟨n, hv, hn, by rw [hcells_ne e.block hne]; exact hall, ?_, hvr⟩
              unfold LoadAt at hld ⊢
              by_cases hht : Fe.Sonatina.H.Ty.hType G.structs Fe.Sonatina.H.sizeFuel e.ty = true
              · simp only [hht, ite_true] at hld ⊢
                cases hsz' : Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel e.ty with
                | none => simp [hsz'] at hld
                | some m =>
                  cases m with
                  | zero => simpa [hsz'] using hld
                  | succ m' => simp only [hsz'] at hld ⊢; rwa [hloadTy_ne G.structs e.block hne]
              · simp only [hht] at hld ⊢
                by_cases hvt : Fe.Sonatina.H.Ty.vType G.structs Fe.Sonatina.H.sizeFuel e.ty = true
                · simp only [hvt, ite_true] at hld ⊢; rwa [hloadV_ne G.structs e.block hne]
                · simp only [hvt] at hld ⊢; exact hld }
      heap :=
        { block := fun e he => by
            obtain ⟨blk, hblk, rest⟩ := hrel.heap.block e he
            exact ⟨blk, (hb_ne e.block (hNotHeap e he)).trans hblk, rest⟩
          inj := hrel.heap.inj
          disj := hrel.heap.disj
          inMem := hrel.heap.inMem
          bytes := fun e he o' ho' hwr' => by
            obtain ⟨blk, hblk, hbyte⟩ := hrel.heap.bytes e he o' ho' hwr'
            exact ⟨blk, (hb_ne e.block (hNotHeap e he)).trans hblk, hbyte⟩
          size := hrel.heap.size
          memGe := hrel.heap.memGe
          memLt := hrel.heap.memLt }
      writtenLt := fun b' lo hi hmem => by rw [hsz]; exact hrel.writtenLt b' lo hi hmem
      objWritten := fun b' lo hi hmem ⟨blk, hblk, hkind⟩ => by
        by_cases heq : b' = objBlk
        · subst heq; exact hallObj lo (hi - lo)
        · rw [hcells_ne b' heq]
          exact hrel.objWritten b' lo hi hmem ⟨blk, (hb_ne b' heq).symm.trans hblk, hkind⟩
      req := hrel.req
      sum := hrel.sum }

private theorem inputTarget_beq_eq {a b : InputTarget} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | exact congrArg _ (beq_iff_eq.mp h) | cases h

local instance : LawfulBEq PlaceBase where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | exact congrArg _ (beq_iff_eq.mp h) | cases h
  rfl {a} := by
    cases a <;> exact Nat.beq_refl _

private theorem step_branch_empty {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk dst : Block} {cnd : Fe.IR.Operand} {tT tF : Fe.IR.Successor} {cv : Bool}
    {bid : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hnf : NoFlags fr.body) (hw : fr.work = [])
    (hblk : fr.body.blocks[fr.block]? = some blk)
    (hend : blk.statements[fr.stmt]? = none)
    (hterm : blk.terminator = .branch cnd tT tF)
    (hcv : fr.env[cnd.value]? = some (some (.bool cv)))
    (hbid : (if cv then tT else tF).block = bid)
    (hargs : (if cv then tT else tF).args = #[])
    (hdst : fr.body.blocks[bid]? = some dst)
    (hdp : dst.params = #[]) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨{ fr with block := bid, stmt := 0 } :: rest⟩ s w := by
  have hst := stepTo_branch (P := P) (host := host) (I := I) (vs := []) (rest := rest) (s := s) (w := w)
    ⟨hnf, hblk, hend, hw⟩ hterm hcv (by rw [hbid]; exact hdst)
    (by simp [hdp, hargs]) (by simp [hdp]) (by simp [hargs]) (by intro _ _ _ _ h; cases h)
  simpa [Frame.jumpArgs, hbid, hdp, hw] using hst

private theorem step_goto_empty {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk dst : Block} {jt : Fe.IR.Successor}
    {bid : Nat} {rest : List Frame} {s : InterpState} {w : World}
    (hnf : NoFlags fr.body) (hw : fr.work = [])
    (hblk : fr.body.blocks[fr.block]? = some blk)
    (hend : blk.statements[fr.stmt]? = none)
    (hterm : blk.terminator = .goto jt)
    (hbid : jt.block = bid)
    (hargs : jt.args = #[])
    (hdst : fr.body.blocks[bid]? = some dst)
    (hdp : dst.params = #[]) :
    StepTo P host I ⟨fr :: rest⟩ s w ⟨{ fr with block := bid, stmt := 0 } :: rest⟩ s w := by
  have hst := stepTo_goto (P := P) (host := host) (I := I) (vs := []) (rest := rest) (s := s) (w := w)
    ⟨hnf, hblk, hend, hw⟩ hterm (by rw [hbid]; exact hdst)
    (by simp [hdp, hargs]) (by simp [hdp]) (by simp [hargs]) (by intro _ _ _ _ h; cases h)
  simpa [Frame.jumpArgs, hbid, hdp, hw] using hst

private theorem bodyOf_func_kind {P : Program} {fid : FuncId} {b : Body} (h : bodyOf P fid = some b) :
    ∃ func owner proj dimpl res, P.funcs[fid]? = some func ∧ func.kind = .body owner proj dimpl res b := by
  unfold bodyOf nBodyOf at h
  cases hfn : P.funcs[fid]? with
  | none => simp [hfn] at h
  | some func =>
    rw [hfn] at h; dsimp only at h
    cases hfk : func.kind with
    | intrinsic _ _ _ _ => simp [hfk] at h
    | body owner proj dimpl res b' =>
      rw [hfk] at h; cases h
      exact ⟨func, owner, proj, dimpl, res, rfl, hfk⟩

private theorem bodyOf_isSome_nBodyOf {P : Program} {g : FuncId} {b : Body} (h : bodyOf P g = some b) :
    (nBodyOf P g).isSome = true := by
  change nBodyOf P g = some b at h
  rw [h]; rfl

private theorem callArgsIs_spec {args : Array Fe.IR.Operand} {effs : Array Fe.IR.EffectArg} {vs : List ValueId}
    (h : callArgsIs args effs vs = true) :
    effs = #[] ∧ args.toList.map (·.value) = vs := by
  unfold callArgsIs at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, argVals] at h
  exact ⟨h.1, h.2⟩

private theorem mapM_args_1 {fr : Frame} {args : Array Fe.IR.Operand} {effs : Array Fe.IR.EffectArg}
    {v0 : ValueId} {x0 : Value}
    (hc : callArgsIs args effs [v0] = true) (h0 : fr.env[v0]? = some (some x0)) :
    effs = #[] ∧ args.mapM (fun o => fr.value o.value) = (pure #[x0] : InterpM Fe.EVM.Env World (Array Value)) := by
  obtain ⟨he, ha⟩ := callArgsIs_spec hc
  refine ⟨he, ?_⟩
  cases h : args.toList with
  | nil => simp [h] at ha
  | cons a0 tl =>
    cases tl with
    | cons _ _ => simp [h] at ha
    | nil =>
      simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
      have hA : args = #[a0] := by cases args; simp at h; subst h; rfl
      rw [hA, Array.mapM_eq_mapM_toList]; simp [Frame.value, ha, h0]

private theorem mapM_args_2 {fr : Frame} {args : Array Fe.IR.Operand} {effs : Array Fe.IR.EffectArg}
    {v0 v1 : ValueId} {x0 x1 : Value}
    (hc : callArgsIs args effs [v0, v1] = true)
    (h0 : fr.env[v0]? = some (some x0)) (h1 : fr.env[v1]? = some (some x1)) :
    effs = #[] ∧ args.mapM (fun o => fr.value o.value) = (pure #[x0, x1] : InterpM Fe.EVM.Env World (Array Value)) := by
  obtain ⟨he, ha⟩ := callArgsIs_spec hc
  refine ⟨he, ?_⟩
  cases h : args.toList with
  | nil => simp [h] at ha
  | cons a0 t1 =>
    cases t1 with
    | nil => simp [h] at ha
    | cons a1 t2 =>
      cases t2 with
      | cons _ _ => simp [h] at ha
      | nil =>
        simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
        obtain ⟨ha0, ha1⟩ := ha
        have hA : args = #[a0, a1] := by cases args; simp at h; subst h; rfl
        rw [hA, Array.mapM_eq_mapM_toList]; simp [Frame.value, ha0, ha1, h0, h1]

private theorem mapM_args_3 {fr : Frame} {args : Array Fe.IR.Operand} {effs : Array Fe.IR.EffectArg}
    {v0 v1 v2 : ValueId} {x0 x1 x2 : Value}
    (hc : callArgsIs args effs [v0, v1, v2] = true)
    (h0 : fr.env[v0]? = some (some x0)) (h1 : fr.env[v1]? = some (some x1)) (h2 : fr.env[v2]? = some (some x2)) :
    effs = #[] ∧ args.mapM (fun o => fr.value o.value) = (pure #[x0, x1, x2] : InterpM Fe.EVM.Env World (Array Value)) := by
  obtain ⟨he, ha⟩ := callArgsIs_spec hc
  refine ⟨he, ?_⟩
  cases h : args.toList with
  | nil => simp [h] at ha
  | cons a0 t1 =>
    cases t1 with
    | nil => simp [h] at ha
    | cons a1 t2 =>
      cases t2 with
      | nil => simp [h] at ha
      | cons a2 t3 =>
        cases t3 with
        | cons _ _ => simp [h] at ha
        | nil =>
          simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
          obtain ⟨ha0, ha1, ha2⟩ := ha
          have hA : args = #[a0, a1, a2] := by cases args; simp at h; subst h; rfl
          rw [hA, Array.mapM_eq_mapM_toList]; simp [Frame.value, ha0, ha1, ha2, h0, h1, h2]

private theorem mapM_args_4 {fr : Frame} {args : Array Fe.IR.Operand} {effs : Array Fe.IR.EffectArg}
    {v0 v1 v2 v3 : ValueId} {x0 x1 x2 x3 : Value}
    (hc : callArgsIs args effs [v0, v1, v2, v3] = true)
    (h0 : fr.env[v0]? = some (some x0)) (h1 : fr.env[v1]? = some (some x1))
    (h2 : fr.env[v2]? = some (some x2)) (h3 : fr.env[v3]? = some (some x3)) :
    effs = #[] ∧ args.mapM (fun o => fr.value o.value) = (pure #[x0, x1, x2, x3] : InterpM Fe.EVM.Env World (Array Value)) := by
  obtain ⟨he, ha⟩ := callArgsIs_spec hc
  refine ⟨he, ?_⟩
  cases h : args.toList with
  | nil => simp [h] at ha
  | cons a0 t1 =>
    cases t1 with
    | nil => simp [h] at ha
    | cons a1 t2 =>
      cases t2 with
      | nil => simp [h] at ha
      | cons a2 t3 =>
        cases t3 with
        | nil => simp [h] at ha
        | cons a3 t4 =>
          cases t4 with
          | cons _ _ => simp [h] at ha
          | nil =>
            simp only [h, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
            obtain ⟨ha0, ha1, ha2, ha3⟩ := ha
            have hA : args = #[a0, a1, a2, a3] := by cases args; simp at h; subst h; rfl
            rw [hA, Array.mapM_eq_mapM_toList]; simp [Frame.value, ha0, ha1, ha2, ha3, h0, h1, h2, h3]

private theorem enterEncodeFieldDyn {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {c0 c1 : Nat} {v2 : Int} {xs3 : Array Value} {s : InterpState} {w : World}
    {r0 rt1 rt2 : RootInfo} {vi0 vi1 vi2 : ValueInfo} {i0 i1 i2 i3 : Input}
    (hfn : bodyOf P fid = some b)
    (hp : b.paramCount = 4) (hroots : b.roots = #[r0, rt1, rt2])
    (hins : b.inputs = #[i0, i1, i2, i3])
    (hi0 : (match i0.input with | .param 0 _ false => true | _ => false) = true) (ht0 : i0.target = .value 0)
    (hi1 : (match i1.input with | .param 1 _ false => true | _ => false) = true) (ht1 : i1.target = .value 1)
    (hi2 : (match i2.input with | .param 2 _ false => true | _ => false) = true) (ht2 : i2.target = .value 2)
    (hi3 : (match i3.input with | .param 3 _ false => true | _ => false) = true) (ht3 : i3.target = .root 0)
    (hv0 : b.values[0]? = some vi0) (hv1 : b.values[1]? = some vi1) (hv2 : b.values[2]? = some vi2)
    (hty0 : P.types[vi0.ty]?.isSome = true) (hty1 : P.types[vi1.ty]?.isSome = true)
    (hty2 : P.types[vi2.ty]?.isSome = true) (htyR0 : P.types[r0.ty]?.isSome = true)
    (_hc0 : capTy P vi0.ty = true) (_hc1 : capTy P vi1.ty = true) (hc2 : capTy P vi2.ty = false)
    (hcR0 : capTy P r0.ty = false)
    (hr0 : isRootSlot r0 = true) (hr1 : isRootSlot rt1 = true) (hr2 : isRootSlot rt2 = true)
    (hfl : NoFlags b) :
    let s1 : InterpState :=
      { s with cells := ((s.cells.push (some (.agg xs3))).push none).push none,
               tys := ((s.tys.push r0.ty).push rt1.ty).push rt2.ty }
    let fr0 : Frame :=
      (((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell c0 []))).setVal 1 (.ref (.cell c1 []))).setVal 2 (.int v2)
    EnterOk P host I fid #[.ref (.cell c0 []), .ref (.cell c1 []), .int v2, .agg xs3] #[] s w fr0 s1 w := by
  intro s1 fr0
  obtain ⟨func, owner, proj, dimpl, res, hfunc, hfk⟩ := bodyOf_func_kind hfn
  have hv0lt : 0 < b.values.size := (Array.getElem?_eq_some_iff.mp hv0).1
  have hv1lt : 1 < b.values.size := (Array.getElem?_eq_some_iff.mp hv1).1
  have hv2lt : 2 < b.values.size := (Array.getElem?_eq_some_iff.mp hv2).1
  have hlocB : ∀ i (hi : i < b.roots.size),
      (match (b.roots[i]).kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
    intro i hi
    have hi3' : i < 3 := by rw [hroots] at hi; exact hi
    match i with
    | 0 =>
      have h0 : b.roots[0] = r0 := by simp [hroots]
      rw [h0]; exact hr0
    | 1 =>
      have h1 : b.roots[1] = rt1 := by simp [hroots]
      rw [h1]; exact hr1
    | 2 =>
      have h2 : b.roots[2] = rt2 := by simp [hroots]
      rw [h2]; exact hr2
  have hbrL : b.roots.toList = [r0, rt1, rt2] := by rw [hroots]
  have hfrInit :
      Frame.mk fid b b.entry 0 (Array.replicate b.values.size none)
        #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])]
        #[] none #[] [] ((b.drops.map (·.flags)).getD #[]) =
      frame0 fid b #[] s.cells.size := by
    have ha0 : allocRoot #[] r0 = true ∧ rootRefAt #[] s.cells.size r0 = some (.cell s.cells.size []) := by
      unfold isRootSlot at hr0
      cases hk : r0.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr0; cases hr0)
    have ha1 : allocRoot #[] rt1 = true ∧ rootRefAt #[] (s.cells.size + 1) rt1 = some (.cell (s.cells.size + 1) []) := by
      unfold isRootSlot at hr1
      cases hk : rt1.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr1; cases hr1)
    have ha2 : allocRoot #[] rt2 = true ∧ rootRefAt #[] (s.cells.size + 2) rt2 = some (.cell (s.cells.size + 2) []) := by
      unfold isRootSlot at hr2
      cases hk : rt2.kind <;> first | (simp [allocRoot, rootRefAt, hk]; done) | (rw [hk] at hr2; cases hr2)
    simp [frame0, rootsFrom, hbrL, ha0.1, ha0.2, ha1.1, ha1.2, ha2.2]
  let frInit := frame0 fid b #[] s.cells.size
  have hflEq : ((frame0 fid b #[] s.cells.size).applyFlags (.blockStart b.entry) : InterpM Fe.EVM.Env World Frame) = pure (frame0 fid b #[] s.cells.size) :=
    applyFlags_eq (fr := frame0 fid b #[] s.cells.size) hfl _
  have hmat0 : (materialize P vi0.ty (.ref (.cell c0 [])) : InterpM Fe.EVM.Env World Value) = pure (.ref (.cell c0 [])) := by
    obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.mp hty0
    unfold materialize; simp only [typeInfo, hti, expectSome_some, pure_bind]; cases ti.kind <;> rfl
  have hmat1 : (materialize P vi1.ty (.ref (.cell c1 [])) : InterpM Fe.EVM.Env World Value) = pure (.ref (.cell c1 [])) := by
    obtain ⟨ti, hti⟩ := Option.isSome_iff_exists.mp hty1
    unfold materialize; simp only [typeInfo, hti, expectSome_some, pure_bind]; cases ti.kind <;> rfl
  have hmat2 : (materialize P vi2.ty (.int v2) : InterpM Fe.EVM.Env World Value) = pure (.int v2) :=
    materialize_nonCap hty2 hc2
  have hmat3 : (materialize P r0.ty (.agg xs3) : InterpM Fe.EVM.Env World Value) = pure (.agg xs3) :=
    materialize_nonCap htyR0 hcR0
  have hvt0 : ((frame0 fid b #[] s.cells.size).valueTy 0 : InterpM Fe.EVM.Env World TypeId) = pure vi0.ty := by
    simp [Frame.valueTy, frame0, hv0, expectSome_some]
  have hvt1 : (((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell c0 []))).valueTy 1 : InterpM Fe.EVM.Env World TypeId) = pure vi1.ty := by
    simp [Frame.valueTy, frame0, hv1, expectSome_some]
  have hvt2 : ((((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell c0 []))).setVal 1 (.ref (.cell c1 []))).valueTy 2 : InterpM Fe.EVM.Env World TypeId) = pure vi2.ty := by
    simp [Frame.valueTy, frame0, hv2, expectSome_some]
  have hdef0 : 0 < (frame0 fid b #[] s.cells.size).env.size := by simp [frame0, hv0lt]
  have hdef1 : 1 < ((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell c0 []))).env.size := by simp [frame0, hv1lt]
  have hdef2 : 2 < (((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell c0 []))).setVal 1 (.ref (.cell c1 []))).env.size := by simp [frame0, hv2lt]
  have hcellEq :
      (((s.cells.push none).push none).push none).setIfInBounds s.cells.size (some (.agg xs3)) =
      ((s.cells.push (some (.agg xs3))).push none).push none := by
    apply Array.ext; · simp
    intro k hk1 hk2
    rw [Array.getElem_setIfInBounds (by simp at hk1 ⊢; exact hk1)]
    by_cases hke : k = s.cells.size
    · subst hke; simp only [↓reduceIte]
      rw [Array.getElem_push_lt (by simp), Array.getElem_push_lt (by simp), Array.getElem_push_eq]
    · simp only [Ne.symm hke, ↓reduceIte]
      by_cases hlt : k < s.cells.size
      · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt (by simp; omega),
          Array.getElem_push_lt hlt, Array.getElem_push_lt (by simp; omega),
          Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt hlt]
      · by_cases h1 : k = s.cells.size + 1
        · subst h1
          have hlt1 : s.cells.size + 1 < ((s.cells.push none).push none).size := by simp
          have hlt2 : s.cells.size + 1 < ((s.cells.push (some (.agg xs3))).push none).size := by simp
          have he1 : (s.cells.push none).size = s.cells.size + 1 := by simp
          have he2 : (s.cells.push (some (.agg xs3))).size = s.cells.size + 1 := by simp
          rw [Array.getElem_push_lt hlt1, Array.getElem_push_lt hlt2]
          simp [Array.getElem_push, he1, he2]
        · have h2 : k = s.cells.size + 2 := by simp at hk1; omega
          subst h2
          have he1 : ((s.cells.push none).push none).size = s.cells.size + 2 := by simp
          have he2 : ((s.cells.push (some (.agg xs3))).push none).size = s.cells.size + 2 := by simp
          simp [Array.getElem_push, he1, he2]
  have hfrInit_roots : frInit.roots = #[some (.cell s.cells.size []), some (.cell (s.cells.size + 1) []), some (.cell (s.cells.size + 2) [])] :=
    congrArg Frame.roots hfrInit.symm
  have hfr0_roots : fr0.roots = frInit.roots := by
    have hsz0 : frInit.roots.size = b.roots.size := by rw [hfrInit_roots, hroots]; rfl
    have h1 : (frInit.setVal 0 (.ref (.cell c0 []))).roots = frInit.roots := setVal_roots_local hsz0 hlocB
    have h2 : ((frInit.setVal 0 (.ref (.cell c0 []))).setVal 1 (.ref (.cell c1 []))).roots = frInit.roots := by
      rw [setVal_roots_local (by rw [h1]; exact hsz0) hlocB, h1]
    rw [show fr0 = (((frInit.setVal 0 (.ref (.cell c0 []))).setVal 1 (.ref (.cell c1 []))).setVal 2 (.int v2)) from rfl,
      setVal_roots_local (by rw [h2]; exact hsz0) hlocB, h2]
  have hfr0_r0 : fr0.roots[0]? = some (some (.cell s.cells.size [])) := by
    rw [hfr0_roots, hfrInit_roots]; rfl
  have hwc : (writeCell s.cells.size [] (.agg xs3) : InterpM Fe.EVM.Env World Unit).run
      { s with cells := ((s.cells.push none).push none).push none,
               tys := ((s.tys.push r0.ty).push rt1.ty).push rt2.ty } =
      pure ((), s1) := by
    have hltC : s.cells.size < (((s.cells.push none).push none).push none).size := by simp; omega
    have hgetC : (((s.cells.push none).push none).push none)[s.cells.size]'hltC = none := by
      rw [Array.getElem_push_lt (by simp), Array.getElem_push_lt (by simp), Array.getElem_push_eq]
    have hsetC : (((s.cells.push none).push none).push none).set s.cells.size (some (.agg xs3)) hltC =
        ((s.cells.push (some (.agg xs3))).push none).push none := by
      have h := hcellEq; rw [Array.setIfInBounds, dite_eq_left hltC] at h; exact h
    have hgetRun : ∀ (st : InterpState), (getThe InterpState : InterpM Fe.EVM.Env World InterpState).run st = pure (st, st) := fun _ => rfl
    have hsetRun : ∀ (st st' : InterpState), (MonadStateOf.set st' : InterpM Fe.EVM.Env World Unit).run st = pure ((), st') := fun _ _ => rfl
    simp only [writeCell, StateT.run_bind, hgetRun, pure_bind, hltC, ↓reduceDIte, hgetC,
      List.isEmpty_nil, ↓reduceIte, hsetRun, hsetC, s1]
  cases hi0k : i0.input with
  | effect _ => rw [hi0k] at hi0; cases hi0
  | param k0 sp0 sc0 =>
    rw [hi0k] at hi0
    have hk0 : k0 = 0 ∧ sc0 = false := by
      cases k0 with | zero => cases sc0 <;> simp at hi0 ⊢ | succ _ => cases hi0
    obtain ⟨rfl, rfl⟩ := hk0
    cases hi1k : i1.input with
    | effect _ => rw [hi1k] at hi1; cases hi1
    | param k1 sp1 sc1 =>
      rw [hi1k] at hi1
      have hk1 : k1 = 1 ∧ sc1 = false := by
        cases k1 with | zero => cases hi1 | succ m => cases m with | zero => cases sc1 <;> simp at hi1 ⊢ | succ _ => cases hi1
      obtain ⟨rfl, rfl⟩ := hk1
      cases hi2k : i2.input with
      | effect _ => rw [hi2k] at hi2; cases hi2
      | param k2 sp2 sc2 =>
        rw [hi2k] at hi2
        have hk2 : k2 = 2 ∧ sc2 = false := by
          cases k2 with | zero => cases hi2 | succ m => cases m with | zero => cases hi2 | succ m2 => cases m2 with | zero => cases sc2 <;> simp at hi2 ⊢ | succ _ => cases hi2
        obtain ⟨rfl, rfl⟩ := hk2
        cases hi3k : i3.input with
        | effect _ => rw [hi3k] at hi3; cases hi3
        | param k3 sp3 sc3 =>
          rw [hi3k] at hi3
          have hk3 : k3 = 3 ∧ sc3 = false := by
            cases k3 with | zero => cases hi3 | succ m => cases m with | zero => cases hi3 | succ m2 => cases m2 with | zero => cases hi3 | succ m3 => cases m3 with | zero => cases sc3 <;> simp at hi3 ⊢ | succ _ => cases hi3
          obtain ⟨rfl, rfl⟩ := hk3
          have hmap3 : ∀ (f : RootInfo → InterpM Fe.EVM.Env World (Option Ref)),
              (#[r0, rt1, rt2].mapM f) = (do let a ← f r0; let b ← f rt1; let c ← f rt2; pure #[a, b, c]) := by
            intro f; simp [Array.mapM_eq_mapM_toList]
          have hfold4 : ∀ (f : Frame → Input → InterpM Fe.EVM.Env World Frame) (fr : Frame),
              (#[i0, i1, i2, i3].foldlM f fr) = (do
                let fr ← f fr i0; let fr ← f fr i1; let fr ← f fr i2; f fr i3) := by
            intro f fr; simp
          have hncRun : ∀ (ty : TypeId) (st : InterpState),
              ((some <$> (Ref.cell · []) <$> newCell ty none : InterpM Fe.EVM.Env World (Option Ref)).run st) =
              pure (some (.cell st.cells.size []), { st with cells := st.cells.push none, tys := st.tys.push ty }) := by
            intro ty st; rfl
          have hk0' : (∃ nm, r0.kind = .localSlot nm) ∨ (∃ pm, r0.kind = .paramPlace pm) := by
            unfold isRootSlot at hr0; cases h : r0.kind <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | (rw [h] at hr0; cases hr0)
          have hk1' : (∃ nm, rt1.kind = .localSlot nm) ∨ (∃ pm, rt1.kind = .paramPlace pm) := by
            unfold isRootSlot at hr1; cases h : rt1.kind <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | (rw [h] at hr1; cases hr1)
          have hk2' : (∃ nm, rt2.kind = .localSlot nm) ∨ (∃ pm, rt2.kind = .paramPlace pm) := by
            unfold isRootSlot at hr2; cases h : rt2.kind <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | (rw [h] at hr2; cases hr2)
          have hsz4 : (#[Value.ref (.cell c0 []), Value.ref (.cell c1 []), Value.int v2, Value.agg xs3] : Array Value).size = 4 := rfl
          have hget0 : (#[Value.ref (.cell c0 []), Value.ref (.cell c1 []), Value.int v2, Value.agg xs3] : Array Value)[0]? = some (.ref (.cell c0 [])) := rfl
          have hget1 : (#[Value.ref (.cell c0 []), Value.ref (.cell c1 []), Value.int v2, Value.agg xs3] : Array Value)[1]? = some (.ref (.cell c1 [])) := rfl
          have hget2 : (#[Value.ref (.cell c0 []), Value.ref (.cell c1 []), Value.int v2, Value.agg xs3] : Array Value)[2]? = some (.int v2) := rfl
          have hget3 : (#[Value.ref (.cell c0 []), Value.ref (.cell c1 []), Value.int v2, Value.agg xs3] : Array Value)[3]? = some (.agg xs3) := rfl
          have hr0g : (#[r0, rt1, rt2] : Array RootInfo)[0]? = some r0 := rfl
          unfold EnterOk enter
          simp only [hfunc, hfk, hp, hsz4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            expectSome_some, pure_bind,
            hroots, hins, hmap3, hfold4, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
          rcases hk0' with ⟨_, hr0e⟩ | ⟨_, hr0e⟩ <;> rcases hk1' with ⟨_, hr1e⟩ | ⟨_, hr1e⟩ <;>
            rcases hk2' with ⟨_, hr2e⟩ | ⟨_, hr2e⟩ <;>
            simp only [hr0e, hr1e, hr2e, hncRun, Array.size_push, StateT.run_pure, ExceptT.run_pure,
              Fe.M.exec_pure, pure_bind, hfrInit, hflEq,
              ht0, ht1, ht2, ht3, hi0k, hi1k, hi2k, hi3k,
              hvt0, hvt1, hvt2, hget0, hget1, hget2, hget3, hr0g, expectSome_some, map_pure,
              hmat0, hmat1, hmat2, hmat3, define_eq hdef0, define_eq hdef1, define_eq hdef2,
              show ((((frame0 fid b #[] s.cells.size).setVal 0 (.ref (.cell c0 []))).setVal 1 (.ref (.cell c1 []))).setVal 2 (.int v2)) = fr0 from rfl,
              hfr0_r0, StateT.run_bind, hwc, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]

private theorem enterReturnValueDyn {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fid : FuncId} {b : Body} {arg0 : Value} {xs1 : Array Value} {effects : Array (Nat × Ref)}
    {s : InterpState} {w : World} {i0 i1 : Input} {r0 : RootInfo} {restRoots : List RootInfo} {vi0 : ValueInfo}
    (hfn : bodyOf P fid = some b)
    (hent0 : b.entry = 0) (hp : b.paramCount = 2)
    (hins : b.inputs = #[i0, i1]) (hroots : b.roots.toList = r0 :: restRoots)
    (hi0 : (match i0.input with | .param 0 _ false => true | _ => false) = true) (ht0 : i0.target = .value 0)
    (hi1 : (match i1.input with | .param 1 _ false => true | _ => false) = true) (ht1 : i1.target = .root 0)
    (hv0 : b.values[0]? = some vi0) (hty0 : P.types[vi0.ty]?.isSome = true) (hc0 : capTy P vi0.ty = true)
    (hr0 : isRootSlot r0 = true) (htyR0 : P.types[r0.ty]?.isSome = true) (hcR0 : capTy P r0.ty = false)
    (hrest : restRoots.all (fun rt => match rt.kind with | .localSlot _ => true | _ => false) = true)
    (hfl : NoFlags b)
    (hpe0 : PlainErasedArg arg0) :
    ∃ (ref0 : Ref) (s1 : InterpState),
      plainRef ref0 = true ∧
      s.cells.size + b.roots.size ≤ s1.cells.size ∧
      (∀ id < s.cells.size, s1.cells[id]? = s.cells[id]?) ∧
      s1.cells[s.cells.size]? = some (some (.agg xs1)) ∧
      (∀ k, 1 ≤ k → k < b.roots.size → s1.cells[s.cells.size + k]? = some none) ∧
      let rootsArr : Array (Option Ref) :=
        ((List.range b.roots.size).map (fun j => some (.cell (s.cells.size + j) []))).toArray
      let fr0 : Frame :=
        ({ func := fid, body := b, block := 0, stmt := 0,
           env := Array.replicate b.values.size none, roots := rootsArr,
           borrows := #[], pending := none, sessions := #[],
           flags := (b.drops.map (·.flags)).getD #[] } : Frame).setVal 0 (.ref ref0)
      EnterOk P host I fid #[arg0, .agg xs1] effects s w fr0 s1 w := by
  obtain ⟨func, owner, proj, dimpl, res, hfunc, hfk⟩ := bodyOf_func_kind hfn
  have hrestL : restRoots.all (fun rt => match rt.kind with | .localSlot _ => true | _ => false) = true := hrest
  let sR0 : InterpState := { s with cells := s.cells.push none, tys := s.tys.push r0.ty }
  let sR := pushLocalSlots sR0 restRoots
  have hsR_sz : sR.cells.size = s.cells.size + b.roots.size := by
    have h1 := pushLocalSlots_size sR0 restRoots
    have h2 : b.roots.size = restRoots.length + 1 := by
      have := congrArg List.length hroots; simp at this; omega
    simp only [sR, sR0, Array.size_push] at h1 ⊢; omega
  have hsR_keep : CellsKeep sR0.cells.size sR0 sR := pushLocalSlots_keep sR0 restRoots
  obtain ⟨ref0, sM, hpr0, hsM_keep, hmat0⟩ :=
    materialize_plainErased (P := P) (ty := vi0.ty) (arg := arg0) (s := sR) hty0 hc0 hpe0
  have hs_lt_sM : s.cells.size < sM.cells.size := by
    have := hsM_keep.1; have hsz : b.roots.size ≥ 1 := by
      have := congrArg List.length hroots; simp at this; omega
    omega
  have hsM_at0 : sM.cells[s.cells.size]? = some none := by
    have hltR : s.cells.size < sR.cells.size := by
      have hsz : b.roots.size ≥ 1 := by have := congrArg List.length hroots; simp at this; omega
      omega
    rw [hsM_keep.2.1 s.cells.size hltR (.inr fun ⟨_, hm, _⟩ => nomatch hm)]
    rw [hsR_keep.2.1 s.cells.size (by simp [sR0]) (.inr fun ⟨_, hm, _⟩ => nomatch hm)]
    simp [sR0]
  set s1 : InterpState := { sM with cells := sM.cells.set! s.cells.size (some (.agg xs1)) }
  refine ⟨ref0, s1, hpr0, by have := hsM_keep.1; simp only [s1, Array.size_set!]; omega, ?_, ?_, ?_, ?_⟩
  · intro id hid
    have hne : s.cells.size ≠ id := by omega
    simp only [s1, getElem?_set!_of_ne hne]
    rw [hsM_keep.2.1 id (by omega) (.inr fun ⟨_, hm, _⟩ => nomatch hm)]
    rw [hsR_keep.2.1 id (by simp [sR0]; omega) (.inr fun ⟨_, hm, _⟩ => nomatch hm)]
    simp [sR0, Array.getElem?_push_lt hid]
  · exact getElem?_set!_self hs_lt_sM
  · intro k hk1 hklt
    have hne : s.cells.size ≠ s.cells.size + k := by omega
    simp only [s1, getElem?_set!_of_ne hne]
    rw [hsM_keep.2.1 (s.cells.size + k) (by omega) (.inr fun ⟨_, hm, _⟩ => nomatch hm)]
    have hltRest : k - 1 < restRoots.length := by
      have := congrArg List.length hroots; simp at this; omega
    have hnew := pushLocalSlots_get?_new sR0 restRoots hltRest
    simpa [sR0, show s.cells.size + 1 + (k - 1) = s.cells.size + k by omega] using hnew
  · let rootsArr : Array (Option Ref) :=
      ((List.range b.roots.size).map (fun j => some (.cell (s.cells.size + j) []))).toArray
    let frInit : Frame :=
      { func := fid, body := b, block := 0, stmt := 0,
        env := Array.replicate b.values.size none, roots := rootsArr,
        borrows := #[], pending := none, sessions := #[],
        flags := (b.drops.map (·.flags)).getD #[] }
    have hflInit : (Frame.applyFlags
        ({ func := fid, body := b, block := 0, stmt := 0,
           env := Array.replicate b.values.size none, roots := rootsArr,
           borrows := #[], pending := none, sessions := #[],
           flags := (b.drops.map (·.flags)).getD #[] } : Frame) (.blockStart 0) :
        InterpM Fe.EVM.Env World Frame) = pure frInit :=
      applyFlags_eq (fr := frInit) hfl _
    have hv0lt : 0 < b.values.size := (Array.getElem?_eq_some_iff.mp hv0).1
    have hdef0 : (frInit.define 0 (.ref ref0) : InterpM Fe.EVM.Env World Frame) = pure (frInit.setVal 0 (.ref ref0)) :=
      define_eq (fr := frInit) (by show 0 < (Array.replicate b.values.size (none : Option Value)).size; simp; omega)
    have hmatR0 : (materialize P r0.ty (.agg xs1) : InterpM Fe.EVM.Env World Value) = pure (.agg xs1) :=
      materialize_nonCap htyR0 hcR0
    have hr0Get : b.roots[0]? = some r0 := by rw [← Array.getElem?_toList, hroots]; rfl
    have hlocAll : ∀ i (hi : i < b.roots.size),
        (match (b.roots[i]).kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
      intro i hi
      cases i with
      | zero =>
        have hg : b.roots[0] = r0 := Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans hr0Get)
        rw [hg]; exact hr0
      | succ j =>
        have hltJ : j < restRoots.length := by have := congrArg List.length hroots; simp at this; omega
        have hg : b.roots[j + 1] = restRoots[j] := by
          have : b.roots[j + 1]? = some restRoots[j] := by
            rw [← Array.getElem?_toList, hroots]; simp [hltJ]
          exact Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans this)
        rw [hg]
        have hm := List.all_eq_true.mp hrest restRoots[j] (List.getElem_mem hltJ)
        cases hk : restRoots[j].kind <;> simp [hk] at hm ⊢
    have hfr0_roots : (frInit.setVal 0 (.ref ref0)).roots = rootsArr :=
      setVal_roots_local (by simp [frInit, rootsArr]) hlocAll
    have hfr0_r0 : (frInit.setVal 0 (.ref ref0)).roots[0]? = some (some (.cell s.cells.size [])) := by
      rw [hfr0_roots]
      have hsz : 0 < b.roots.size := by have := congrArg List.length hroots; simp at this; omega
      simp [rootsArr, List.getElem?_range hsz]
    have hwc : (writeCell s.cells.size [] (.agg xs1) : InterpM Fe.EVM.Env World Unit).run sM = pure ((), s1) := by
      have hgetC : sM.cells[s.cells.size]'hs_lt_sM = none := by
        have := (Array.getElem?_eq_getElem hs_lt_sM).symm.trans hsM_at0
        exact Option.some.inj this
      have hsetC : sM.cells.set s.cells.size (some (.agg xs1)) hs_lt_sM = sM.cells.set! s.cells.size (some (.agg xs1)) := by
        rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_left hs_lt_sM]
      have hgetRun : ∀ (st : InterpState), (getThe InterpState : InterpM Fe.EVM.Env World InterpState).run st = pure (st, st) := fun _ => rfl
      have hsetRun : ∀ (st st' : InterpState), (MonadStateOf.set st' : InterpM Fe.EVM.Env World Unit).run st = pure ((), st') := fun _ _ => rfl
      simp only [writeCell, StateT.run_bind, hgetRun, pure_bind, hs_lt_sM, ↓reduceDIte, hgetC,
        List.isEmpty_nil, ↓reduceIte, hsetRun, hsetC, s1]
    have hmapRoots : ∀ (f : RootInfo → InterpM Fe.EVM.Env World (Option Ref)),
        (∀ rt, (∃ nm, rt.kind = .localSlot nm) ∨ (∃ pm, rt.kind = .paramPlace pm) →
          f rt = some <$> (Ref.cell · []) <$> newCell rt.ty none) →
        ((b.roots.mapM f).run s).run = pure (.ok (rootsArr, sR)) := by
      intro f hf
      rw [Array.mapM_eq_mapM_toList, hroots, List.mapM_cons, StateT.run_map, ExceptT.run_map, StateT.run_bind, ExceptT.run_bind]
      have hr0k : (∃ nm, r0.kind = .localSlot nm) ∨ (∃ pm, r0.kind = .paramPlace pm) := by
        unfold isRootSlot at hr0; cases hk : r0.kind <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | (rw [hk] at hr0; cases hr0)
      have hstep0 : ((f r0).run s).run = pure (.ok (some (.cell s.cells.size []), sR0)) := by
        rw [hf r0 hr0k]; rfl
      rw [hstep0]
      simp only [pure_bind, StateT.run_bind, ExceptT.run_bind]
      have hmapLocal : ∀ (rs : List RootInfo) (st : InterpState),
          rs.all (fun rt => match rt.kind with | .localSlot _ => true | _ => false) = true →
          ((rs.mapM f).run st).run =
          pure (.ok ((List.range rs.length).map (fun j => some (.cell (st.cells.size + j) [])), pushLocalSlots st rs)) := by
        intro rs; induction rs with
        | nil => intro st _; simp [pushLocalSlots]
        | cons r rs ih =>
          intro st hloc
          simp only [List.all_cons, Bool.and_eq_true] at hloc
          cases hk : r.kind with
          | localSlot nm =>
            have hfr : f r = some <$> (Ref.cell · []) <$> newCell r.ty none := hf r (.inl ⟨nm, hk⟩)
            have hnc : ((newCell r.ty none : InterpM Fe.EVM.Env World Nat).run st).run =
                pure (.ok (st.cells.size, { st with cells := st.cells.push none, tys := st.tys.push r.ty })) := rfl
            have hih := ih { st with cells := st.cells.push none, tys := st.tys.push r.ty } hloc.2
            simp only [List.mapM_cons, hfr, StateT.run_bind, ExceptT.run_bind, StateT.run_map, ExceptT.run_map,
              hnc, Except.map, pure_bind, map_pure, hih, List.length_cons, List.range_succ_eq_map,
              List.map_cons, List.map_map, pushLocalSlots, Array.size_push]
            have h0 : st.cells.size = st.cells.size + 0 := (Nat.add_zero _).symm
            have h1 : List.map (fun j => some (Ref.cell (st.cells.size + 1 + j) [])) (List.range rs.length) =
                List.map ((fun j => some (Ref.cell (st.cells.size + j) [])) ∘ Nat.succ) (List.range rs.length) := by
              apply List.map_congr_left; intro j _; simp [Nat.add_assoc, Nat.add_comm 1 j]
            rw [h1, ← h0]; rfl
          | _ => rw [hk] at hloc; cases hloc.1
      rw [hmapLocal restRoots sR0 hrestL]
      simp only [pure_bind, StateT.run_pure, ExceptT.run_pure, map_pure, Except.map]
      congr 1; congr 1; congr 1
      apply Array.ext_getElem?
      intro i
      have hszB : b.roots.size = restRoots.length + 1 := by
        have := congrArg List.length hroots; simp at this; omega
      simp only [rootsArr, List.getElem?_toArray, List.getElem?_cons, List.getElem?_map, hszB]
      cases i with
      | zero => simp
      | succ j =>
        by_cases hj : j < restRoots.length
        · simp [List.getElem?_range hj, List.getElem?_range (show j + 1 < restRoots.length + 1 by omega), sR0]
          omega
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
          rfl
    have hi0k : ∃ sp0, i0.input = .param 0 sp0 false := by
      cases h : i0.input with
      | param idx sp sc =>
        rw [h] at hi0; cases idx with
        | zero => cases sc with | false => exact ⟨sp, rfl⟩ | true => cases hi0
        | succ _ => cases hi0
      | effect _ => rw [h] at hi0; cases hi0
    have hi1k : ∃ sp1, i1.input = .param 1 sp1 false := by
      cases h : i1.input with
      | param idx sp sc =>
        rw [h] at hi1; cases idx with
        | zero => cases hi1
        | succ n => cases n with
          | zero => cases sc with | false => exact ⟨sp, rfl⟩ | true => cases hi1
          | succ _ => cases hi1
      | effect _ => rw [h] at hi1; cases hi1
    obtain ⟨sp0, hsp0⟩ := hi0k; obtain ⟨sp1, hsp1⟩ := hi1k
    have hsz2 : (#[arg0, Value.agg xs1] : Array Value).size = 2 := rfl
    unfold EnterOk enter
    simp only [hfunc, hfk, hp, hsz2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      expectSome_some, pure_bind, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
    rw [hmapRoots _ (fun rt hrt => by rcases hrt with ⟨_, hk⟩ | ⟨_, hk⟩ <;> simp [hk])]
    simp only [Fe.M.exec_pure, hent0, hflInit, StateT.run_pure, ExceptT.run_pure, pure_bind, hins]
    rw [← Array.foldlM_toList]
    have hfrInitB : frInit.body = b := rfl
    have ha0 : (#[arg0, Value.agg xs1] : Array Value)[0]? = some arg0 := rfl
    have ha1 : (#[arg0, Value.agg xs1] : Array Value)[1]? = some (.agg xs1) := rfl
    simp only [List.foldlM_cons, List.foldlM_nil, ht0, ht1, hsp0, hsp1,
      Frame.valueTy, hfrInitB, hv0, expectSome_some, map_pure, pure_bind, ha0, ha1]
    rcases arg0 with _ | _ | _ | _ | _ | _ | r0a | _
    all_goals try (rcases r0a with _ | ⟨sp0', _, _⟩ | _)
    all_goals try cases sp0'
    all_goals (
      simp only [StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
      rw [hmat0]
      simp only [Fe.M.exec_pure, hdef0, hr0Get, expectSome_some, map_pure, pure_bind,
        hmatR0, hfr0_r0, StateT.run_bind, hwc, StateT.run_pure, ExceptT.run_pure])
    all_goals rfl

private theorem steps_drop_noop_place {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {pl : Fe.IR.Place} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .drop (.place pl)⟩)
    (hnoop : isNoopDrop fr.body sid = true) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  unfold isNoopDrop at hnoop
  cases hdr : fr.body.drops with
  | none => simp [hdr] at hnoop
  | some d =>
    rw [hdr] at hnoop; dsimp only at hnoop
    simp only [Bool.and_eq_true] at hnoop
    obtain ⟨_, hfdOk⟩ := hnoop
    cases hfd : d.drops.find? (·.statement == sid) with
    | none => simp [hfd] at hfdOk
    | some dr =>
      rw [hfd] at hfdOk
      have hempty : dr.parts = #[] := Array.isEmpty_iff.mp hfdOk
      let fw : Bool :=
        (pl.path.isEmpty && match pl.base with
          | .root root => fr.body.roots[root]?.map (·.kind) == some (.paramPlace 0)
          | _ => false) &&
        (match P.funcs[fr.func]? with
          | some { kind := .body _ _ dropImpl _ _, .. } => dropImpl
          | _ => false)
      have h1 : StepTo P host I ⟨fr :: rest⟩ s w ⟨{ fr with work := [.dropParts (.place pl) pl.ty [] fw, .finish] } :: rest⟩ s w := by
        unfold StepTo
        rw [step_atStmt P host hat]
        simp only [execStatement, statementWork, hdr, hfd, hempty, expectSome_some, map_pure, pure_bind,
          
          StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure, fw]
        rfl
      have h1b : StepTo P host I ⟨{ fr with work := [.dropParts (.place pl) pl.ty [] fw, .finish] } :: rest⟩ s w
          ⟨{ fr with work := [.finish] } :: rest⟩ s w := by
        unfold StepTo
        simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
          StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
        rfl
      have h2 : StepTo P host I ⟨{ fr with work := [.finish] } :: rest⟩ s w ⟨fr.succ :: rest⟩ s w :=
        stepTo_finish P host I (fr := { fr with work := [.finish] }) hat.flags hat.block hat.stmt rfl
      exact .step h1 (.step h1b (.single h2))

private theorem steps_unary_not_bool {P : Program} {host : Fe.Host.Host Fe.EVM.Env World} {I : ExecutionEnv}
    {fr : Frame} {blk : Block} {sid : Nat} {v : ValueId} {op : Fe.IR.Operand} {bv : Bool}
    {viOp : ValueInfo} {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .define v (.unary .not op)⟩)
    (hop : fr.env[op.value]? = some (some (.bool bv)))
    (hviOp : fr.body.values[op.value]? = some viOp)
    (hv : v < fr.env.size) :
    Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.bool (!bv))).succ :: rest⟩ s w := by
  have h1 : StepTo P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.bool (!bv))).succ :: rest⟩ s w := by
    unfold StepTo
    rw [step_atStmt P host hat]
    simp only [execStatement, statementWork, evalExpr, Frame.value, Frame.valueTy, hop, hviOp,
      expectSome_some, map_pure, unaryValue, pure_bind,
      define_eq hv, next_eq (fr := fr.setVal v (.bool (!bv))) hat.flags hat.block hat.stmt]
    rfl
  exact .single h1

private theorem steps_drop_root_call_gen {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)}
    {I : ExecutionEnv} {fr : Frame} {blk : Block} {sid ridx : Nat} {ty : TypeId} {ti : Fe.IR.TypeInfo}
    {rt : Fe.IR.RootInfo} {c : Nat} {gDrop : FuncId} {val : Value} {func : Func}
    {owner : Owner} {proj : Bool} {res : TypeId} {fb : Body}
    {rest : List Frame} {s : InterpState} {w : World}
    (hat : AtStmt fr blk ⟨sid, .drop (.place ⟨.root ridx, #[], ty⟩)⟩)
    (hfn : P.funcs[fr.func]? = some func) (hfk : func.kind = .body owner proj false res fb)
    (hd : dropSingleOkDS fr.body sid = true)
    (hrt : fr.body.roots[ridx]? = some rt)
    (hrc : fr.roots[ridx]? = some (some (.cell c [])))
    (hti : P.types[ty]? = some ti) (hglue : ti.dropGlue = true) (himpl : ti.dropImpl = some gDrop)
    (hcell : s.cells[c]? = some (some val))
    (hpend : fr.pending = none)
    (hbodyD : (nBodyOf P gDrop).isSome = true)
    (hdrop : ∀ r', ReturnsTo P (specHost regionLen creations) I gDrop #[val] #[] r' s w unitValue s w) :
    Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
  unfold dropSingleOkDS at hd
  cases hds : fr.body.drops with
  | none => simp [hds] at hd
  | some d =>
    rw [hds] at hd; dsimp only at hd
    cases hdr : d.drops.find? (·.statement == sid) with
    | none => simp [hdr] at hd
    | some dr =>
      rw [hdr] at hd; dsimp only at hd
      cases hpts : dr.parts.toList with
      | nil => simp [hpts] at hd
      | cons pt restP =>
        cases restP with
        | cons _ _ => simp [hpts] at hd
        | nil =>
          simp only [hpts, Bool.and_eq_true, Array.isEmpty_iff] at hd
          obtain ⟨hptFl, hptPth⟩ := hd
          let pl : Fe.IR.Place := ⟨.root ridx, #[], ty⟩
          have hs1 : StepTo P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
              ⟨{ fr with work := [.dropParts (.place pl) ty [pt] false, .finish] } :: rest⟩ s w := by
            unfold StepTo; rw [step_atStmt P (specHost regionLen creations) hat]
            cases func; simp only at hfk; subst hfk
            simp only [execStatement, statementWork, hds, hdr, expectSome_some, map_pure, pure_bind,
              hpts, hfn, Bool.and_false, 
              StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
            rfl
          have hflAll : (pt.flags.allM (fun flag => expectSome s!"no drop flag {flag}" fr.flags[flag]?) :
              InterpM Fe.EVM.Env World Bool) = pure true := by
            rw [hptFl]; simp
          have hs2 : StepTo P (specHost regionLen creations) I
              ⟨{ fr with work := [.dropParts (.place pl) ty [pt] false, .finish] } :: rest⟩ s w
              ⟨{ fr with work := [.dropPart ⟨.place pl, [], ty, [], false⟩, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
            unfold StepTo
            simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
              hflAll, hptPth, Array.toList_empty, List.map_nil, List.length_nil,
              List.range_zero, List.zip_nil_left, List.filterMapM_nil,
              StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
            rfl
          have hs3 : StepTo P (specHost regionLen creations) I
              ⟨{ fr with work := [.dropPart ⟨.place pl, [], ty, [], false⟩, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
              ⟨{ fr with work := [.destroy (.place pl) [] ty false, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
            unfold StepTo
            simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
              StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
            rfl
          have hs4 : StepTo P (specHost regionLen creations) I
              ⟨{ fr with work := [.destroy (.place pl) [] ty false, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
              ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.dropRead ty (.call gDrop)), .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
            unfold StepTo
            simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
              Fold.typeInfo_eq hti, hglue, Bool.not_true, Bool.and_false, Bool.false_eq_true,
              himpl, readForDrop, placeBase, hrt, hrc, pl, List.nil_append,
              List.cons_append, StateT.run_map, ExceptT.run_map, Fe.M.exec_map]
            rfl
          have hs5 : StepTo P (specHost regionLen creations) I
              ⟨{ fr with work := [.walk (.cell c []) rt.ty [] (.dropRead ty (.call gDrop)), .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
              ⟨{ fr with work := [.call gDrop #[val], .dropped, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w := by
            unfold StepTo
            simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, walkPlain, afterPlace,
              loadRef, StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind,
              readCell_run (path := []) (x := val) (y := val) hcell rfl,
              afterDropRead, List.cons_append, List.nil_append]
            rfl
          unfold nBodyOf at hbodyD
          cases hfnD : P.funcs[gDrop]? with
          | none => simp [hfnD] at hbodyD
          | some fnD =>
            rw [hfnD] at hbodyD
            cases hfkD : fnD.kind with
            | intrinsic _ _ _ _ => simp [hfkD] at hbodyD
            | body oD pD diD rD bD =>
              let frWait : Frame := { fr with work := [.dropped, .dropParts (.place pl) ty [] false, .finish], pending := some ⟨.item, #[]⟩ }
              obtain ⟨frD0, sD0, wD0, frDR, hentD, hstepsD, hatRD⟩ := hdrop (frWait :: rest)
              have hs6 : StepTo P (specHost regionLen creations) I
                  ⟨{ fr with work := [.call gDrop #[val], .dropped, .dropParts (.place pl) ty [] false, .finish] } :: rest⟩ s w
                  ⟨frD0 :: frWait :: rest⟩ sD0 wD0 := by
                unfold StepTo
                simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork, hfnD, hfkD,
                  StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_bind, ExceptT.run_bind, Fe.M.exec_bind]
                unfold EnterOk at hentD
                rw [hentD]
                simp only [StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                rfl
              have hs7 : StepTo P (specHost regionLen creations) I ⟨frDR :: frWait :: rest⟩ s w
                  ⟨{ fr with work := [.dropParts (.place pl) ty [] false, .finish], pending := none } :: rest⟩ s w := by
                obtain ⟨hwR, hsR, hbR, hfR, blkR, retR, hblkR, hstR, htR, hvR⟩ := hatRD
                unfold StepTo
                simp only [Sem.step, hblkR, expectSome_some, pure_bind, hwR, hstR, hfR, htR, execTerminator,
                  hsR, hbR, Array.isEmpty_empty, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                  StateT.run_bind, ExceptT.run_bind]
                cases retR with
                | none =>
                  simp only [pure_bind, frWait, deliver, List.nil_append,
                    StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                | some opR =>
                  simp only [RetVal] at hvR
                  simp only [Frame.value, hvR, pure_bind, frWait, deliver, List.nil_append,
                    StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
              have hs8 : StepTo P (specHost regionLen creations) I
                  ⟨{ fr with work := [.dropParts (.place pl) ty [] false, .finish], pending := none } :: rest⟩ s w
                  ⟨{ fr with work := [.finish], pending := none } :: rest⟩ s w := by
                unfold StepTo
                simp only [Sem.step, hat.block, expectSome_some, pure_bind, stepWork,
                  StateT.run_map, ExceptT.run_map, Fe.M.exec_map, StateT.run_pure, ExceptT.run_pure, Fe.M.exec_pure]
                rfl
              have hs9 : StepTo P (specHost regionLen creations) I
                  ⟨{ fr with work := [.finish], pending := none } :: rest⟩ s w ⟨fr.succ :: rest⟩ s w := by
                have h9 := stepTo_finish P (specHost regionLen creations) I
                  (fr := { fr with work := [.finish], pending := none }) (rest := rest) (s := s) (w := w) hat.flags hat.block hat.stmt rfl
                simpa [Frame.succ, hpend] using h9
              exact .step hs1 (.step hs2 (.step hs3 (.step hs4 (.step hs5 (.step hs6
                (hstepsD.trans (.step hs7 (.step hs8 (.single hs9)))))))))

/-- Run a sequence of `obj.alloc` instructions of 64-byte `{i256, i256}` structs in `b0`. -/
private theorem exec_objAllocs_pair64 {S : HSection} {I : ExecutionEnv} {G : W} {s : InterpState} {w : World}
    {stmts : List HStmt} {env : HEnv} {st : Fe.Sonatina.H.State} {bo : BOut} {vStr : Nat}
    (hall : stmts.all (fun stmt => match stmt.dsts, stmt.inst with
        | [(v, .objRef ty)], .objAlloc ty2 => ty2 == ty && isPairI256Struct S.module ty && v != vStr
        | _, _ => false) = true)
    (hnodup : noDupsNat (stmts.flatMap (fun stmt => stmt.dsts.map (·.1))) = true)
    (hrel : StRel G s w st)
    (hbm : ExecBody S I env stmts st bo) :
    ∃ (env' : HEnv) (st' : Fe.Sonatina.H.State),
      bo = .cont env' st' ∧
      st'.heapReq = st.heapReq ∧
      st.blocks.size ≤ st'.blocks.size ∧
      (∀ k < st.blocks.size, st'.blocks[k]? = st.blocks[k]?) ∧
      StRel G s w st' ∧
      env'[vStr]? = env[vStr]? ∧
      (∀ v, v ∈ stmts.flatMap (fun stmt => stmt.dsts.map (·.1)) →
        ∃ blk, st.blocks.size ≤ blk ∧ blk < st'.blocks.size ∧
          env'[v]? = some (.ptr blk 0) ∧ ObjBlock st' blk 64) := by
  induction stmts generalizing env st with
  | nil =>
    have hbo := hbody_nil_eq hbm
    exact ⟨env, st, hbo, rfl, Nat.le_refl _, fun _ _ => rfl, hrel, rfl, fun _ h => by cases h⟩
  | cons stmt rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    obtain ⟨hstmt, hrest⟩ := hall
    cases hd : stmt.dsts with
    | nil => simp [hd] at hstmt
    | cons d ds =>
      cases ds with
      | cons _ _ => simp [hd] at hstmt
      | nil =>
        obtain ⟨v, dty⟩ := d
        cases dty <;> try (simp [hd] at hstmt; done)
        rename_i ty
        cases hi : stmt.inst <;> try (simp [hd, hi] at hstmt; done)
        rename_i ty2
        simp only [hd, hi, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hstmt
        obtain ⟨⟨htyEq, hpair⟩, hvNeStr⟩ := hstmt
        subst ty2
        obtain ⟨sName, rfl, hlu⟩ := isPairI256Struct_spec hpair
        have ⟨_, hsz64, _⟩ := pairI256_info hlu
        have hbm' : ExecBody S I env ({ dsts := [(v, .objRef (.struct sName))], inst := .objAlloc (.struct sName) } :: rest) st bo := by
          cases stmt; simp only at hd hi; subst hd hi; exact hbm
        obtain ⟨addr, fresh, env1, hfresh, hbv1, hbmRest⟩ := hbody_objAlloc_step hbm' hsz64
        have henv1 := bindVals_one_eq hbv1; subst henv1
        set st1 : Fe.Sonatina.H.State := st.allocObj 64 addr fresh
        have hrel1 : StRel G s w st1 :=
          StRel.keepBlocks hrel rfl rfl (by simp [st1, Fe.Sonatina.H.State.allocObj])
            (fun k hk => by simp [st1, Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hk])
        have hflat : (stmt :: rest).flatMap (fun stmt => stmt.dsts.map (·.1)) =
            v :: rest.flatMap (fun stmt => stmt.dsts.map (·.1)) := by
          simp [hd]
        rw [hflat] at hnodup
        simp only [noDupsNat, Bool.and_eq_true, Bool.not_eq_true'] at hnodup
        have hnotMem : v ∉ rest.flatMap (fun stmt => stmt.dsts.map (·.1)) := by
          intro hm; have := List.contains_iff_mem.mpr hm; rw [this] at hnodup; cases hnodup.1
        have hnodupRest := hnodup.2
        obtain ⟨env', st', hbo', hreq', hsz', hblks', hrel', hvStr', hvs'⟩ := ih hrest hnodupRest hrel1 hbmRest
        have hst1Sz : st1.blocks.size = st.blocks.size + 1 := by simp [st1, Fe.Sonatina.H.State.allocObj]
        have hobjV : ObjBlock st' st.blocks.size 64 := by
          have hblkAt : st'.blocks[st.blocks.size]? = st1.blocks[st.blocks.size]? :=
            hblks' st.blocks.size (by omega)
          have hgetSt1 : st1.blocks[st.blocks.size]? =
              some { size := 64, bytes := (fresh.map Fe.Sonatina.H.MByte.unw).toArray, addr := addr, kind := .obj } := by
            simp [st1, Fe.Sonatina.H.State.allocObj]
          exact ⟨{ size := 64, bytes := (fresh.map Fe.Sonatina.H.MByte.unw).toArray, addr := addr, kind := .obj },
            hblkAt.trans hgetSt1, rfl, rfl, by simp [hfresh], by decide⟩
        have hvUnchanged : ∀ (rs : List HStmt) (e0 : HEnv) (s0 : Fe.Sonatina.H.State) (e1 : HEnv) (s1 : Fe.Sonatina.H.State),
            rs.all (fun stmt => match stmt.dsts, stmt.inst with
              | [(w, .objRef ty)], .objAlloc ty2 => ty2 == ty && isPairI256Struct S.module ty && w != vStr
              | _, _ => false) = true →
            v ∉ rs.flatMap (fun stmt => stmt.dsts.map (·.1)) →
            ExecBody S I e0 rs s0 (.cont e1 s1) →
            e1[v]? = e0[v]? := by
          intro rs
          induction rs with
          | nil => intro e0 s0 e1 s1 _ _ h; cases hbody_nil_eq h; rfl
          | cons r0 rs' ihr =>
            intro e0 s0 e1 s1 ha hn hb
            simp only [List.all_cons, Bool.and_eq_true] at ha
            cases hr0d : r0.dsts with
            | nil => simp [hr0d] at ha
            | cons p ps =>
              cases ps with
              | cons _ _ => simp [hr0d] at ha
              | nil =>
                obtain ⟨w0, wty⟩ := p
                cases wty <;> try (simp [hr0d] at ha; done)
                cases hr0i : r0.inst <;> try (simp [hr0d, hr0i] at ha; done)
                rename_i tyA tyB
                simp only [hr0d, hr0i, Bool.and_eq_true, beq_iff_eq] at ha
                obtain ⟨⟨⟨htyAB, hpA⟩, _⟩, haRest⟩ := ha
                subst tyB
                obtain ⟨sA, rfl, hluA⟩ := isPairI256Struct_spec hpA
                have ⟨_, hszA, _⟩ := pairI256_info hluA
                have hb' : ExecBody S I e0 ({ dsts := [(w0, .objRef (.struct sA))], inst := .objAlloc (.struct sA) } :: rs') s0 (.cont e1 s1) := by
                  cases r0; simp only at hr0d hr0i; subst hr0d hr0i; exact hb
                obtain ⟨_, _, eMid, _, hbvM, hbRest⟩ := hbody_objAlloc_step hb' hszA
                have heMid := bindVals_one_eq hbvM; subst heMid
                have hne : w0 ≠ v := fun heq => hn (by simp [hr0d, heq])
                have hnRest : v ∉ rs'.flatMap (fun stmt => stmt.dsts.map (·.1)) := fun hm => hn (by simp [hr0d, hm])
                rw [ihr _ _ _ _ haRest hnRest hbRest, env_get_ne hne]
        refine ⟨env', st', hbo', by rw [hreq']; simp [st1, Fe.Sonatina.H.State.allocObj], by omega, ?_, hrel', ?_, ?_⟩
        · intro k hk
          rw [hblks' k (by omega)]
          simp [st1, Fe.Sonatina.H.State.allocObj, Array.getElem?_push_lt hk]
        · rw [hvStr', env_get_ne hvNeStr]
        · intro u hu
          rw [hflat] at hu
          rcases List.mem_cons.mp hu with hEq | huRest
          · subst hEq
            refine ⟨st.blocks.size, Nat.le_refl _, by omega, ?_, hobjV⟩
            rw [hvUnchanged rest (env.insert u (.ptr st.blocks.size 0)) st1 env' st' hrest hnotMem (hbo' ▸ hbmRest)]
            simp
          · obtain ⟨blk, hge, hlt, hget, hobj⟩ := hvs' u huRest
            exact ⟨blk, by omega, hlt, hget, hobj⟩

private theorem simpleBody_noFlags {P : Program} {b : Body} {n : Nat} {caps : List Nat}
    (h : simpleBody P b n caps = true) : NoFlags b := by
  unfold simpleBody at h
  simp only [Bool.and_eq_true, and_assoc] at h
  exact simpleNoFlags_noFlags h.2.2.2.2.1

private theorem simpleBody_values_ge {P : Program} {b : Body} {n : Nat} {caps : List Nat}
    (h : simpleBody P b n caps = true) : n ≤ b.values.size := by
  unfold simpleBody at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h.2.2.2.2.2.1

/-! ## Section 2: `encodeFieldDyn_sound` -/

theorem encodeFieldDyn_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {dst src : HeapEntry} {frmBase flen off tailBase tlen srcOff len enc cStr cFrm : Nat}
    {rest : List Frame}
    (hok : encodeFieldDynOk P S.module gU gN = true)
    (hrel : StRel G s w st) (hdst : dst ∈ G.heap) (hsrc : src ∈ G.heap)
    (hflen : flen < 2 ^ 256) (htlen : tlen ≤ flen) (hoffFit : off + 32 ≤ flen)
    (hfrmHeap : frmBase + off + 32 ≤ dst.len)
    (htailFit : enc ≤ tlen) (htailHeap : tailBase + enc ≤ dst.len)
    (htailOff : tailBase + enc < 2 ^ 256) (htailAddr : dst.addr + tailBase + enc < 2 ^ 256)
    (hsFit : srcOff + enc ≤ src.len) (hsrcWr : ∀ j < enc, Written G src.block (srcOff + j))
    (hsrcOffLt : srcOff < 2 ^ 256)
    (hcStr : s.cells[cStr]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])))
    (hcFrm : s.cells[cFrm]? = some (some (.agg #[.ptr (dst.addr + frmBase), .int flen])))
    (hrun : ExecFunc S I gU
      [.agg [.ptr src.block srcOff, .int 256 len, .int 256 enc],
       .agg [.ptr dst.block frmBase, .int 256 flen],
       .int 256 off,
       .agg [.ptr dst.block tailBase, .int 256 tlen]] st o) :
    ∃ (G' : W) (s' : InterpState) (w' : World) (st' : Fe.Sonatina.H.State),
      o = .ret [.agg [.ptr dst.block (tailBase + enc), .int 256 (tlen - enc)]] st' ∧
      st'.heapReq = st.heapReq ∧
      (∀ k < st.blocks.size, k ≠ dst.block → st'.blocks[k]? = st.blocks[k]?) ∧
      G ≤ G' ∧ G'.heap = G.heap ∧ G'.objs = G.objs ∧ G'.frozen = G.frozen ∧
      G'.spent = G.spent ∧ G'.req0 = G.req0 ∧
      s.cells.size ≤ s'.cells.size ∧
      (∀ id < s.cells.size, s'.cells[id]? = s.cells[id]?) ∧
      StRel G' s' w' st' ∧
      ReturnsTo P (specHost regionLen creations) I gN
        #[.ref (.cell cStr []), .ref (.cell cFrm []), .int off,
          .agg #[.ptr (dst.addr + tailBase), .int tlen]] #[] rest s w
        (.agg #[.ptr (dst.addr + tailBase + enc), .int (tlen - enc : Nat)]) s' w' := by
  unfold encodeFieldDynOk at hok
  split at hok; swap; · cases hok
  rename_i vStr strTy vFrm frmTy vOff vTail tailTy b1 f b hus huf hbn
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨hstrTy, hfrmTy, htailTy, hbEnt, hbPC, hbBlks, hbRootsSz, hbInSz, hbNoFl, hInR, hRest⟩ := hok
  cases hInL : b.inputs.toList with
  | nil => simp [hInL] at hInR
  | cons i0 t1 =>
    cases t1 with
    | nil => simp [hInL] at hInR
    | cons i1 t2 =>
      cases t2 with
      | nil => simp [hInL] at hInR
      | cons i2 t3 =>
        cases t3 with
        | nil => simp [hInL] at hInR
        | cons i3 t4 =>
          cases t4 with
          | cons _ _ => simp [hInL] at hInR
          | nil =>
            cases hRL : b.roots.toList with
            | nil => simp [hInL, hRL] at hInR
            | cons r0 rt1L =>
              cases rt1L with
              | nil => simp [hInL, hRL] at hInR
              | cons rt1 rt2L =>
                cases rt2L with
                | nil => simp [hInL, hRL] at hInR
                | cons rt2 rt3L =>
                  cases rt3L with
                  | cons _ _ => simp [hInL, hRL] at hInR
                  | nil =>
                    rw [hInL, hRL] at hInR; dsimp only at hInR
                    simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hInR
                    obtain ⟨hi0, ht0, hi1, ht1, hi2, ht2, hi3, ht3, hr0, hr1, hr2, htyR0, hncR0, hvis⟩ := hInR
                    cases hv0_ : b.values[0]? with
                    | none => simp [hv0_] at hvis
                    | some vi0 =>
                      cases hv1_ : b.values[1]? with
                      | none => simp [hv0_, hv1_] at hvis
                      | some vi1 =>
                        cases hv2_ : b.values[2]? with
                        | none => simp [hv0_, hv1_, hv2_] at hvis
                        | some vi2 =>
                          rw [hv0_, hv1_, hv2_] at hvis; dsimp only at hvis
                          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvis
                          obtain ⟨⟨⟨⟨⟨hty0, hc0⟩, hty1⟩, hc1⟩, hty2⟩, hnc2⟩ := hvis
                          split at hRest; swap; · cases hRest
                          rename_i bidDyn _ hb1B hb1T
                          cases hbDyn_ : f.block? bidDyn with
                          | none => simp [hbDyn_] at hRest
                          | some bDyn =>
                            rw [hbDyn_] at hRest; dsimp only at hRest
                            simp only [Bool.and_eq_true] at hRest
                            obtain ⟨hbDynPhi, hDynRest⟩ := hRest
                            split at hDynRest; swap; · cases hDynRest
                            rename_i vPs psU aStr vFL lenU1 aFrm vTL lenU2 aTail vRel aFL aTL
                              stwU aFrm2 aOff aRel vSub subTy sliceU aTail2 aPs encU aStr2 aSub
                              vNext nextTy tailU aTail3 aPs2 rNext hbDynB hbDynT
                            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hDynRest
                            obtain ⟨hne_SF, hne_SO, hne_ST, hne_FO, hne_FT, hne_OT,
                                  hne_PS, hne_PF, hne_PO, hne_PT,
                                  hne_FS, hne_FF, hne_FO', hne_FT', hne_FP,
                                  hne_TS, hne_TF, hne_TO, hne_TT, hne_TP, hne_TFL,
                                  hne_RS, hne_RF, hne_RO, hne_RT, hne_RP,
                                  hne_SubS, hne_SubT, hne_SubP,
                                  haStr, haFrm, haTail, hlenUeq,
                                  haFL, haTL, haFrm2, haOff, haRel,
                                  hsubTy, haTail2, haPs,
                                  haStr2, haSub, hnextTy,
                                  haTail3, haPs2, hrNext, hNblks⟩ := hDynRest
                            subst aStr aFrm aTail lenU2 aFL aTL aFrm2 aOff aRel aTail2 aPs aStr2 aSub aTail3 aPs2 rNext
                            cases hnb0_ : b.blocks[0]? with
                            | none => simp [hnb0_] at hNblks
                            | some nb0 =>
                              cases hnb1_ : b.blocks[1]? with
                              | none => simp [hnb0_, hnb1_] at hNblks
                              | some nb1 =>
                                rw [hnb0_, hnb1_] at hNblks; dsimp only at hNblks
                                simp only [Bool.and_eq_true] at hNblks
                                obtain ⟨hnb0Ok, hnb1Ok⟩ := hNblks
                                split at hnb0Ok; swap; · cases hnb0Ok
                                rename_i sid0 vDyn cDyn cnd tT _ hnb0St hnb0T
                                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hnb0Ok
                                obtain ⟨hnb0P, hnb1P, hvDynLt, hvDynNe0, hvDynNe1, hvDynNe2, hcDyn, hcndV, htTBlk, htTArgs⟩ := hnb0Ok
                                split at hnb1Ok; swap; · cases hnb1Ok
                                rename_i sid1 vPsN cs1 psN aPsN ePsN sid2 vPsF fPs sid3 vFLN cs2 lenN1 aL1 eL1
                                  sid4 vMT1 plT1 sid5 vTLN cs3 lenN2 aL2 eL2 sid6 vRelN lSub rSub
                                  sid7 vStwN cs4 stwN aSw eSw sid8 vZ cZ sid9 vMT2 plT2
                                  sid10 vSubN cs5 sliceN aSl eSl sid11 plR1 svSub sid12 vMR1 plR1'
                                  sid13 vEncN cs6 encN aEnc eEnc sid14 vMT3 plT3 sid15 vNextN cs7 tailN aTl eTl rr
                                  hnb1St hnb1T
                                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hnb1Ok
                                obtain ⟨hvPsNLt, hvPsFLt, hvFLNLt, hvMT1Lt, hvTLNLt, hvRelNLt,
                                  hvStwNLt, hvZLt, hvMT2Lt, hvSubNLt, hvMR1Lt, hvEncNLt, hvMT3Lt, hvNextNLt,
                                  hisU256FL,
                                  hvPsN0, hvPsN1, hvPsN2,
                                  hvPsF0, hvPsF1, hvPsF2,
                                  hvFLN0, hvFLN1, hvFLN2, hvFLNPs,
                                  hvMT10, hvMT11, hvMT12, hvMT1Ps, hvMT1FL,
                                  hvTLN0, hvTLN1, hvTLN2, hvTLNPs, hvTLNFL,
                                  hvRelN0, hvRelN1, hvRelN2, hvRelNPs,
                                  hvStwN0, hvStwNPs, hvZ0, hvZPs,
                                  hvMT20, hvMT2Ps, hvMT2Z,
                                  hvSubN0, hvSubNPs, hvMR10, hvMR1Ps,
                                  hvEncNPs, hvMT3Ps,
                                  haPsN, hfPsV, haL1,
                                  hplT1B, hplT1P, haL2,
                                  hlSubV, hrSubV, haSw,
                                  hcZ, hplT2B, hplT2P,
                                  haSl, hplR1B, hplR1P,
                                  hsvSubV, hplR1'B, hplR1'P,
                                  haEnc, hplT3B, hplT3P,
                                  haTl, hrrV,
                                  hpsOk, hlenOk, hlenNeq, hstwOk, hsliceOk, hencOk, htailOk⟩ := hnb1Ok
                                subst lenN2
                                have hnf : NoFlags b := simpleNoFlags_noFlags hbNoFl
                                obtain ⟨fU', env0, hfU', _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
                                rw [huf] at hfU'; cases hfU'
                                have henv0 : env0 = ((((({} : HEnv).insert vStr (.agg [.ptr src.block srcOff, .int 256 len, .int 256 enc])).insert
                                    vFrm (.agg [.ptr dst.block frmBase, .int 256 flen])).insert
                                    vOff (.int 256 off)).insert
                                    vTail (.agg [.ptr dst.block tailBase, .int 256 tlen])) := by
                                  simp [bindVals] at hbind
                                  obtain ⟨_, h1⟩ := hbind; cases h1; rfl
                                subst henv0
                                obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
                                rw [hb1B] at hbm1
                                have hbo1 := hbody_nil_eq hbm1; subst hbo1
                                rcases hres1 with ⟨d1, ht1', hblksDyn⟩ | ⟨_, ht1', _⟩ | ⟨_, ht1', _⟩
                                swap; · rw [hb1T] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht1'
                                swap; · rw [hb1T] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht1'
                                rw [hb1T] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht1'; subst d1
                                obtain ⟨boDyn, hbmDyn, hresDyn⟩ := hblocks_step_body hbDyn_ (List.isEmpty_iff.mp hbDynPhi) hblksDyn
                                rw [hbDynB] at hbmDyn
                                have hInArr : b.inputs = #[i0, i1, i2, i3] := by
                                  cases h : b.inputs; simp [h] at hInL; subst hInL; rfl
                                have hRArr : b.roots = #[r0, rt1, rt2] := by
                                  cases h : b.roots; simp [h] at hRL; subst hRL; rfl
                                have hEnt := enterEncodeFieldDyn (host := specHost regionLen creations) (I := I)
                                  (c0 := cStr) (c1 := cFrm)
                                  (v2 := off) (xs3 := #[.ptr (dst.addr + tailBase), .int tlen])
                                  (s := s) (w := w)
                                  hbn hbPC hRArr hInArr hi0 (inputTarget_beq_eq ht0) hi1 (inputTarget_beq_eq ht1)
                                  hi2 (inputTarget_beq_eq ht2) hi3 (inputTarget_beq_eq ht3)
                                  hv0_ hv1_ hv2_ hty0 hty1 hty2 htyR0 hc0 hc1 hnc2 hncR0 hr0 hr1 hr2 hnf
                                set s1 : InterpState :=
                                  { s with cells := ((s.cells.push (some (.agg #[.ptr (dst.addr + tailBase), .int tlen]))).push none).push none,
                                           tys := ((s.tys.push r0.ty).push rt1.ty).push rt2.ty }
                                set cR0 := s.cells.size
                                set cR1 := s.cells.size + 1
                                have hs1_sz : s1.cells.size = s.cells.size + 3 := by simp [s1]
                                have hs1_eq : ∀ id < s.cells.size, s1.cells[id]? = s.cells[id]? := by
                                  intro id hid
                                  have h1 : id < (s.cells.push (some (.agg #[.ptr (dst.addr + tailBase), .int tlen]))).size := by simp; omega
                                  have h2 : id < ((s.cells.push (some (.agg #[.ptr (dst.addr + tailBase), .int tlen]))).push none).size := by simp; omega
                                  show (((s.cells.push (some (.agg #[.ptr (dst.addr + tailBase), .int tlen]))).push none).push none)[id]? = s.cells[id]?
                                  rw [Array.getElem?_push_lt h2, Array.getElem_push_lt h1, Array.getElem_push_lt hid, ← Array.getElem?_eq_getElem hid]
                                have hcStr1 : s1.cells[cStr]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])) := by
                                  have hlt : cStr < s.cells.size := (Array.getElem?_eq_some_iff.mp hcStr).1
                                  rw [hs1_eq cStr hlt]; exact hcStr
                                have hcFrm1 : s1.cells[cFrm]? = some (some (.agg #[.ptr (dst.addr + frmBase), .int flen])) := by
                                  have hlt : cFrm < s.cells.size := (Array.getElem?_eq_some_iff.mp hcFrm).1
                                  rw [hs1_eq cFrm hlt]; exact hcFrm
                                have hcR0_1 : s1.cells[cR0]? = some (some (.agg #[.ptr (dst.addr + tailBase), .int tlen])) := by
                                  have h1 : cR0 < (s.cells.push (some (.agg #[.ptr (dst.addr + tailBase), .int tlen]))).size := by simp [cR0]
                                  have h2 : cR0 < ((s.cells.push (some (.agg #[.ptr (dst.addr + tailBase), .int tlen]))).push none).size := by simp [cR0]
                                  show (((s.cells.push (some (.agg #[.ptr (dst.addr + tailBase), .int tlen]))).push none).push none)[cR0]? = _
                                  rw [Array.getElem?_push_lt h2, Array.getElem_push_lt h1, Array.getElem_push_eq]
                                have hrel1 : StRel G s1 w st :=
                                  StRel.pushCell_fresh (StRel.pushCell_fresh (StRel.pushCell_fresh hrel))
                                -- 1. U call dynStringPayloadSize
                                obtain ⟨oPs, hcPs, hbmDyn1⟩ := hbody_call_out hbmDyn (by
                                  simp only [List.mapM_cons, List.mapM_nil, evalOp,
                                    env_get_ne hne_ST.symm, env_get_ne hne_SO.symm, env_get_ne hne_SF.symm,
                                    Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                                have hoPs := (dynStringPayloadSize_sound (regionLen := regionLen) (creations := creations) (I := I)
                                  (w := w) (rest := []) hpsOk hcStr1 hcPs).1
                                have hPsN := fun r' => (dynStringPayloadSize_sound (regionLen := regionLen) (creations := creations) (I := I)
                                  (w := w) (rest := r') hpsOk hcStr1 hcPs).2
                                subst hoPs
                                obtain ⟨env1, hbv1, hbmDyn2⟩ := hbmDyn1
                                have henv1 := bindVals_one_eq hbv1; subst henv1
                                -- 2. U call abiFrameLen (frm)
                                obtain ⟨oFL, hcFL, hbmDyn3⟩ := hbody_call_out hbmDyn2 (by
                                  simp only [List.mapM_cons, List.mapM_nil, evalOp,
                                    env_get_ne hne_PF, env_get_ne hne_FT.symm, env_get_ne hne_FO.symm,
                                    Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                                have hoFL := (abiFrameLen_sound (regionLen := regionLen) (creations := creations) (I := I)
                                  (w := w) (rest := []) hlenOk hcFrm1 hcFL).1
                                have hFLN := fun r' => (abiFrameLen_sound (regionLen := regionLen) (creations := creations) (I := I)
                                  (w := w) (rest := r') hlenOk hcFrm1 hcFL).2
                                subst hoFL
                                obtain ⟨env2, hbv2, hbmDyn4⟩ := hbmDyn3
                                have henv2 := bindVals_one_eq hbv2; subst henv2
                                -- 3. U call abiFrameLen (tail)
                                obtain ⟨oTL, hcTL, hbmDyn5⟩ := hbody_call_out hbmDyn4 (by
                                  simp only [List.mapM_cons, List.mapM_nil, evalOp,
                                    env_get_ne hne_FT', env_get_ne hne_PT,
                                    Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                                have hoTL := (abiFrameLen_sound (regionLen := regionLen) (creations := creations) (I := I)
                                  (w := w) (rest := []) hlenOk hcR0_1 hcTL).1
                                have hTLN := fun r' => (abiFrameLen_sound (regionLen := regionLen) (creations := creations) (I := I)
                                  (w := w) (rest := r') hlenOk hcR0_1 hcTL).2
                                subst hoTL
                                obtain ⟨env3, hbv3, hbmDyn6⟩ := hbmDyn5
                                have henv3 := bindVals_one_eq hbv3; subst henv3
                                -- 4. U sub vFL - vTL
                                have hsubVal : Fe.Sonatina.BinOp.eval .sub 256 flen tlen = flen - tlen := by
                                  simp [Fe.Sonatina.BinOp.eval, Fe.Sonatina.wrap]
                                  have h1 : flen % 2 ^ 256 = flen := Nat.mod_eq_of_lt hflen
                                  have h2 : tlen % 2 ^ 256 = tlen := Nat.mod_eq_of_lt (by omega)
                                  omega
                                have hnsSub : ¬ (∃ t, HInst.base (.bin .sub (.var vFL) (.var vTL)) = .base (.alloca t)) ∧
                                    ¬ (∃ t, HInst.base (.bin .sub (.var vFL) (.var vTL)) = .objAlloc t) ∧
                                    ¬ (∃ o, HInst.base (.bin .sub (.var vFL) (.var vTL)) = .base (.malloc o)) ∧
                                    ¬ (∃ g as, HInst.base (.bin .sub (.var vFL) (.var vTL)) = .base (.call g as)) :=
                                  ⟨(fun ⟨_, h⟩ => nomatch h), (fun ⟨_, h⟩ => nomatch h),
                                   (fun ⟨_, h⟩ => nomatch h), (fun ⟨_, _, h⟩ => nomatch h)⟩
                                obtain ⟨env4, hbv4, hbmDyn7⟩ := hbody_inst_step hbmDyn6 (by
                                  simp only [stepInst, evalOp, env_get_ne hne_TFL, Std.TreeMap.getElem?_insert_self,
                                    Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.binVal, Fe.Sonatina.BinOp.generic,
                                    Fe.Sonatina.H.Val.bits, hsubVal]
                                  rfl) hnsSub
                                have henv4 := bindVals_one_eq hbv4; subst henv4
                                -- 5. U call abiFrameStoreWord
                                obtain ⟨oSw, hcSw, hbmDyn8⟩ := hbody_call_out hbmDyn7 (by
                                  simp only [List.mapM_cons, List.mapM_nil, evalOp,
                                    env_get_ne hne_RF, env_get_ne hne_TF, env_get_ne hne_FF, env_get_ne hne_PF,
                                    env_get_ne hne_FT.symm, env_get_ne hne_FO.symm,
                                    env_get_ne hne_RO, env_get_ne hne_TO, env_get_ne hne_FO', env_get_ne hne_PO,
                                    env_get_ne hne_OT.symm,
                                    Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                                have hrelValLt : flen - tlen < 2 ^ 256 := by omega
                                have hSwAll := fun r' =>
                                  abiFrameStoreWord_sound (regionLen := regionLen) (creations := creations) (I := I)
                                    (rest := r') hstwOk hrel1 hdst rfl hoffFit hflen hfrmHeap hrelValLt hcFrm1 hcSw
                                have ⟨hoSw, hG1le, hrel2, _, _⟩ := hSwAll []
                                have hSwN := fun r' => (hSwAll r').2.2.2.2
                                subst hoSw
                                obtain ⟨env5, hbv5, hbmDyn9⟩ := hbmDyn8
                                have henv5 := bindVals_nil_eq hbv5; subst henv5
                                set G1 : W := { G with written := (dst.block, frmBase + off, frmBase + off + 32) :: G.written }
                                set st1 : Fe.Sonatina.H.State :=
                                  st.write (Fe.Sonatina.H.Range.at dst.block (frmBase + off))
                                    (Fe.Sonatina.H.Val.int 256 (flen - tlen)).cells
                                set w1 : World :=
                                  { w with memory := (Fe.Sem.natBytes (flen - tlen) 32).write 0 w.memory (dst.addr + frmBase + off) 32 }
                                -- 6. U call abiFrameSlice
                                obtain ⟨oSl, hcSl, hbmDyn10⟩ := hbody_call_out hbmDyn9 (by
                                  simp only [List.mapM_cons, List.mapM_nil, evalOp,
                                    env_get_ne hne_RT, env_get_ne hne_TT, env_get_ne hne_FT', env_get_ne hne_PT,
                                    env_get_ne hne_RP, env_get_ne hne_TP, env_get_ne hne_FP,
                                    Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                                have hSlAll := fun r' => abiFrameSlice_sound (regionLen := regionLen) (creations := creations) (I := I)
                                  (off := 0) (slen := enc) (w := w1) (rest := r') hsliceOk (by omega) (by omega) (by omega) (by omega) hcR0_1 hcSl
                                have hoSl := (hSlAll []).1
                                have hSlN := fun r' => (hSlAll r').2
                                simp only [Nat.add_zero] at hoSl hSlN
                                subst hoSl
                                obtain ⟨env6, hbv6, hbmDyn11⟩ := hbmDyn10
                                have henv6 := bindVals_one_eq hbv6; subst henv6
                                -- 7. U call dynStringEncode
                                obtain ⟨oEnc, hcEnc, hbmDyn12⟩ := hbody_call_out hbmDyn11 (by
                                  simp only [List.mapM_cons, List.mapM_nil, evalOp,
                                    env_get_ne hne_SubS, env_get_ne hne_RS, env_get_ne hne_TS,
                                    env_get_ne hne_FS, env_get_ne hne_PS, env_get_ne hne_ST.symm,
                                    env_get_ne hne_SO.symm, env_get_ne hne_SF.symm,
                                    Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                                set s2 : InterpState := { s1 with cells := s1.cells.set! cR1 (some (.agg #[.ptr (dst.addr + tailBase), .int enc])) }
                                have hs2_lt : cR1 < s1.cells.size := by simp [s1, cR1]
                                have hs2_eq : ∀ id < s.cells.size, s2.cells[id]? = s.cells[id]? := by
                                  intro id hid; have hne : cR1 ≠ id := by simp [cR1]; omega
                                  show (s1.cells.set! cR1 _)[id]? = s.cells[id]?
                                  rw [getElem?_set!_of_ne hne]; exact hs1_eq id hid
                                have hs2_cR0 : s2.cells[cR0]? = some (some (.agg #[.ptr (dst.addr + tailBase), .int tlen])) := by
                                  have hne : cR1 ≠ cR0 := by simp [cR0, cR1]
                                  show (s1.cells.set! cR1 _)[cR0]? = _
                                  rw [getElem?_set!_of_ne hne]; exact hcR0_1
                                have hs2_cR1 : s2.cells[cR1]? = some (some (.agg #[.ptr (dst.addr + tailBase), .int enc])) := by
                                  exact getElem?_set!_self hs2_lt
                                have hs2_cStr : s2.cells[cStr]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])) := by
                                  have hlt : cStr < s.cells.size := (Array.getElem?_eq_some_iff.mp hcStr).1
                                  rw [hs2_eq cStr hlt]; exact hcStr
                                have hrel2' : StRel G1 s2 w1 st1 :=
                                  hrel2.cellsAgree fun e he => by
                                    obtain ⟨_, hx, -⟩ := hrel.objs.cell e he
                                    have hlt : e.cell < s.cells.size := (Array.getElem?_eq_some_iff.mp hx).1
                                    have hne : cR1 ≠ e.cell := by simp [cR1]; omega
                                    show (s1.cells.set! cR1 _)[e.cell]? = s1.cells[e.cell]?
                                    rw [getElem?_set!_of_ne hne]
                                have hsrcWr1 : ∀ j < enc, Written G1 src.block (srcOff + j) := fun j hj => by
                                  obtain ⟨lo, hi, hr, h1, h2⟩ := hsrcWr j hj
                                  exact ⟨lo, hi, List.mem_cons_of_mem _ hr, h1, h2⟩
                                -- N side stepping through nb0 -> nb1 (steps 0..12 before dynStringEncode)
                                let fr0_raw : Frame :=
                                  (((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell cStr []))).setVal 1 (.ref (.cell cFrm []))).setVal 2 (.int off)
                                have hszEnv_raw : fr0_raw.env.size = b.values.size := by simp [fr0_raw, frame0, Frame.setVal]
                                have hfr0_0_raw : fr0_raw.env[0]? = some (some (.ref (.cell cStr []))) := by
                                  simp only [fr0_raw, setVal_env_ne (by decide : 2 ≠ 0), setVal_env_ne (by decide : 1 ≠ 0)]
                                  exact setVal_env_self (by simp [frame0]; exact (Array.getElem?_eq_some_iff.mp hv0_).1)
                                have hfr0_1_raw : fr0_raw.env[1]? = some (some (.ref (.cell cFrm []))) := by
                                  simp only [fr0_raw, setVal_env_ne (by decide : 2 ≠ 1)]
                                  exact setVal_env_self (by simp [frame0]; exact (Array.getElem?_eq_some_iff.mp hv1_).1)
                                have hfr0_2_raw : fr0_raw.env[2]? = some (some (.int off)) := by
                                  exact setVal_env_self (by simp [frame0]; exact (Array.getElem?_eq_some_iff.mp hv2_).1)
                                have hlocAllEF : ∀ i (hi : i < b.roots.size),
                                    (match (b.roots[i]).kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
                                  intro i hi
                                  have hi3 : i < 3 := by rw [hRArr] at hi; exact hi
                                  match i, hi3 with
                                  | 0, _ => simp only [hRArr]; exact hr0
                                  | 1, _ => simp only [hRArr]; exact hr1
                                  | 2, _ => simp only [hRArr]; exact hr2
                                have hfr0R_raw : fr0_raw.roots = (frame0 gN b #[] s.cells.size).roots := by
                                  have hsz0 : (frame0 gN b #[] s.cells.size).roots.size = b.roots.size := by
                                    simp [frame0, rootsFrom, hRArr]
                                  have h1 := setVal_roots_local (fr := frame0 gN b #[] s.cells.size) (v := 0) (x := .ref (.cell cStr [])) hsz0 hlocAllEF
                                  have h2 := setVal_roots_local (fr := (frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell cStr []))) (v := 1) (x := .ref (.cell cFrm [])) (by rw [h1]; exact hsz0) hlocAllEF
                                  have h3 := setVal_roots_local (fr := ((frame0 gN b #[] s.cells.size).setVal 0 (.ref (.cell cStr []))).setVal 1 (.ref (.cell cFrm []))) (v := 2) (x := .int off) (by rw [h2, h1]; exact hsz0) hlocAllEF
                                  exact h3.trans (h2.trans h1)
                                obtain ⟨fr0, hfr0Eq, h0F, h0B, h0Blk, h0St, h0W, h0Pend, hfr0R_eq, hszEnv, h0Env, h0Sess, _, _⟩ :=
                                  frame_seal (fr := fr0_raw) (f := gN) (b := b) (blk := b.entry) (st := 0)
                                    (rs := (frame0 gN b #[] s.cells.size).roots) (n := b.values.size)
                                    rfl rfl rfl rfl rfl rfl hfr0R_raw hszEnv_raw
                                have hfr0_0 : fr0.env[0]? = some (some (.ref (.cell cStr []))) := by rw [h0Env]; exact hfr0_0_raw
                                have hfr0_1 : fr0.env[1]? = some (some (.ref (.cell cFrm []))) := by rw [h0Env]; exact hfr0_1_raw
                                have hfr0_2 : fr0.env[2]? = some (some (.int off)) := by rw [h0Env]; exact hfr0_2_raw
                                have hfr0RszEF : fr0.roots.size = b.roots.size := by
                                  rw [hfr0R_eq]; simp [frame0, rootsFrom, hRArr]
                                have hfr0_r0 : fr0.roots[0]? = some (some (.cell cR0 [])) := by
                                  rw [hfr0R_eq]
                                  have ha0 : allocRoot #[] r0 = true ∧ rootRefAt #[] s.cells.size r0 = some (.cell cR0 []) := by
                                    unfold isRootSlot at hr0; cases hk : r0.kind <;> first | (simp [allocRoot, rootRefAt, hk, cR0]; done) | (rw [hk] at hr0; cases hr0)
                                  simp [frame0, rootsFrom, hRL, ha0.1, ha0.2]
                                have hfr0_r1 : fr0.roots[1]? = some (some (.cell cR1 [])) := by
                                  rw [hfr0R_eq]
                                  have ha0 : allocRoot #[] r0 = true := by
                                    unfold isRootSlot at hr0; cases hk : r0.kind <;> first | (simp [allocRoot, hk]; done) | (rw [hk] at hr0; cases hr0)
                                  have ha1 : allocRoot #[] rt1 = true ∧ rootRefAt #[] (s.cells.size + 1) rt1 = some (.cell cR1 []) := by
                                    unfold isRootSlot at hr1; cases hk : rt1.kind <;> first | (simp [allocRoot, rootRefAt, hk, cR1]; done) | (rw [hk] at hr1; cases hr1)
                                  simp [frame0, rootsFrom, hRL, ha0, ha1.1, ha1.2]
                                have hR0At : b.roots[0]? = some r0 := by rw [hRArr]; rfl
                                have hR1At : b.roots[1]? = some rt1 := by rw [hRArr]; rfl
                                have hSt0 : nb0.statements[0]? = some ⟨sid0, .define vDyn (.const cDyn)⟩ := by
                                  rw [← Array.getElem?_toList, hnb0St]; rfl
                                have hSt0End : nb0.statements[1]? = none := by
                                  rw [← Array.getElem?_toList, hnb0St]; rfl
                                have hfr0Blk : fr0.body.blocks[fr0.block]? = some nb0 := by
                                  rw [h0B, h0Blk, hbEnt]; exact hnb0_
                                have hS0 := step_define_constBool (P := P) (host := specHost regionLen creations) (I := I)
                                  (fr := fr0) (rest := rest) (s := s1) (w := w)
                                  (AtStmt.mk (h0B ▸ hnf) hfr0Blk (by rw [h0St]; exact hSt0) h0W) hcDyn (by rw [hszEnv]; exact hvDynLt)
                                let fr1 := (fr0.setVal vDyn (.bool true)).succ
                                have hS1 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s1 w
                                    ⟨{ fr1 with block := 1, stmt := 0 } :: rest⟩ s1 w :=
                                  step_branch_empty (h0B ▸ hnf) rfl hfr0Blk (by show nb0.statements[fr0.stmt + 1]? = _; rw [h0St]; exact hSt0End) hnb0T
                                    (by rw [hcndV]; exact succ_setVal_env_self (fr := fr0) (by rw [hszEnv]; exact hvDynLt))
                                    (by simp [htTBlk]) (by simp [Array.isEmpty_iff.mp htTArgs]) (h0B.symm ▸ hnb1_) (Array.isEmpty_iff.mp hnb1P)
                                let frB1 := { fr1 with block := 1, stmt := 0 }
                                have hStB1 : ∀ (k : Nat) (st_k : Statement),
                                    ([⟨sid1, .define vPsN (.call cs1 psN aPsN ePsN)⟩,
                                      ⟨sid2, .define vPsF (.forward fPs)⟩,
                                      ⟨sid3, .define vFLN (.call cs2 lenN1 aL1 eL1)⟩,
                                      ⟨sid4, .define vMT1 (.makeView plT1 .read)⟩,
                                      ⟨sid5, .define vTLN (.call cs3 lenN1 aL2 eL2)⟩,
                                      ⟨sid6, .define vRelN (.binary (.sub .wrapping) lSub rSub)⟩,
                                      ⟨sid7, .define vStwN (.call cs4 stwN aSw eSw)⟩,
                                      ⟨sid8, .define vZ (.const cZ)⟩,
                                      ⟨sid9, .define vMT2 (.makeView plT2 .read)⟩,
                                      ⟨sid10, .define vSubN (.call cs5 sliceN aSl eSl)⟩,
                                      ⟨sid11, .store plR1 svSub⟩,
                                      ⟨sid12, .define vMR1 (.makeView plR1' .read)⟩,
                                      ⟨sid13, .define vEncN (.call cs6 encN aEnc eEnc)⟩,
                                      ⟨sid14, .define vMT3 (.makeView plT3 .read)⟩,
                                      ⟨sid15, .define vNextN (.call cs7 tailN aTl eTl)⟩] : List Statement)[k]? = some st_k →
                                    nb1.statements[k]? = some st_k := by
                                  intro k st_k h; rw [← Array.getElem?_toList, hnb1St]; exact h
                                -- Call 1: psN
                                have hpsB : (nBodyOf P psN).isSome = true := by
                                  unfold dynStringPayloadSizeOk at hpsOk; split at hpsOk; swap; · cases hpsOk
                                  rename_i bS _ hbnS; exact bodyOf_isSome_nBodyOf hbnS
                                have hlenB : (nBodyOf P lenN1).isSome = true := by
                                  unfold abiFrameLenOk at hlenOk; split at hlenOk; swap; · cases hlenOk
                                  rename_i bS _ hbnS; exact bodyOf_isSome_nBodyOf hbnS
                                have hstwB : (nBodyOf P stwN).isSome = true := by
                                  unfold abiFrameStoreWordOk at hstwOk; split at hstwOk; swap; · cases hstwOk
                                  rename_i bS _ hbnS; exact bodyOf_isSome_nBodyOf hbnS
                                have hsliceB : (nBodyOf P sliceN).isSome = true := by
                                  unfold abiFrameSliceOk at hsliceOk; split at hsliceOk; swap; · cases hsliceOk
                                  rename_i bS hbnS _; exact bodyOf_isSome_nBodyOf hbnS
                                have hencB : (nBodyOf P encN).isSome = true := by
                                  unfold dynStringEncodeOk at hencOk; split at hencOk; swap; · cases hencOk
                                  rename_i bS _ hbnS; exact bodyOf_isSome_nBodyOf hbnS
                                have htailB : (nBodyOf P tailN).isSome = true := by
                                  unfold abiFrameTailOk at htailOk; split at htailOk; swap; · cases htailOk
                                  rename_i bS hbnS _; exact bodyOf_isSome_nBodyOf hbnS
                                have hsetREF : ∀ (fr : Frame) (v : ValueId) {x : Value},
                                    fr.body = b → fr.roots = fr0.roots → (fr.setVal v x).succ.roots = fr0.roots := by
                                  intro fr v x hfb hfrR
                                  show (fr.setVal v x).roots = fr0.roots
                                  rw [← hfrR]
                                  exact setVal_roots_local (hfb ▸ hfrR ▸ hfr0RszEF) (hfb ▸ hlocAllEF)
                                have hfr1R : fr1.roots = fr0.roots := hsetREF fr0 vDyn h0B rfl
                                have hszB1 : frB1.env.size = b.values.size := by
                                  show (fr0.setVal vDyn (.bool true)).succ.env.size = b.values.size
                                  rw [succ_setVal_env_size, hszEnv]
                                obtain ⟨frC0, hfrC0Eq, hC0F, hC0B, hC0Blk, hC0St, hC0W, hC0Pend, hC0R, hC0Sz, hC0Env, hC0Sess, _, _⟩ :=
                                  frame_seal (fr := frB1) (f := gN) (b := b) (blk := 1) (st := 0) (rs := fr0.roots) (n := b.values.size)
                                    h0F h0B rfl rfl rfl h0Pend hfr1R hszB1
                                have hC0_0 : frC0.env[0]? = some (some (.ref (.cell cStr []))) := by
                                  rw [hC0Env]; show (fr0.setVal vDyn _).succ.env[0]? = _; rw [succ_setVal_env_ne hvDynNe0]; exact hfr0_0
                                have hC0_1 : frC0.env[1]? = some (some (.ref (.cell cFrm []))) := by
                                  rw [hC0Env]; show (fr0.setVal vDyn _).succ.env[1]? = _; rw [succ_setVal_env_ne hvDynNe1]; exact hfr0_1
                                have hC0_2 : frC0.env[2]? = some (some (.int off)) := by
                                  rw [hC0Env]; show (fr0.setVal vDyn _).succ.env[2]? = _; rw [succ_setVal_env_ne hvDynNe2]; exact hfr0_2
                                have hN1 : Steps P (specHost regionLen creations) I ⟨frC0 :: rest⟩ s1 w
                                    ⟨(frC0.setVal vPsN (.int enc)).succ :: rest⟩ s1 w := by
                                  obtain ⟨he, hma⟩ := mapM_args_1 (fr := frC0) haPsN hC0_0
                                  subst he
                                  exact steps_call_body_define (AtStmt.mk (hC0B ▸ hnf) (by rw [hC0B, hC0Blk]; exact hnb1_) (by rw [hC0St]; exact hStB1 0 _ rfl) hC0W)
                                    hma hpsB (by rw [hC0Sz]; exact hvPsNLt) hC0Pend (hPsN _)
                                let frB1_1 := (frC0.setVal vPsN (.int enc)).succ
                                have hfrB1_1R : frB1_1.roots = fr0.roots := hsetREF frC0 vPsN hC0B hC0R
                                have hszB1_1 : frB1_1.env.size = b.values.size := by rw [succ_setVal_env_size, hC0Sz]
                                have hN2 : Steps P (specHost regionLen creations) I ⟨frB1_1 :: rest⟩ s1 w
                                    ⟨(frB1_1.setVal vPsF (.int enc)).succ :: rest⟩ s1 w :=
                                  .single (step_define_forward (fr := frB1_1)
                                    (AtStmt.mk (hC0B ▸ hnf) (by show frC0.body.blocks[frC0.block]? = _; rw [hC0B, hC0Blk]; exact hnb1_) (by show nb1.statements[frC0.stmt + 1]? = _; rw [hC0St]; exact hStB1 1 _ rfl) rfl)
                                    (by rw [hfPsV]; exact succ_setVal_env_self (fr := frC0) (by rw [hC0Sz]; exact hvPsNLt))
                                    (by rw [hszB1_1]; exact hvPsFLt))
                                let frB1_2 := (frB1_1.setVal vPsF (.int enc)).succ
                                have hfrB1_2R : frB1_2.roots = fr0.roots := hsetREF frB1_1 vPsF hC0B hfrB1_1R
                                have hszB1_2 : frB1_2.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_1]
                                have hN3 : Steps P (specHost regionLen creations) I ⟨frB1_2 :: rest⟩ s1 w
                                    ⟨(frB1_2.setVal vFLN (.int flen)).succ :: rest⟩ s1 w := by
                                  obtain ⟨he, hma⟩ := mapM_args_1 (fr := frB1_2) haL1 (by
                                    rw [succ_setVal_env_ne hvPsF1, succ_setVal_env_ne hvPsN1]; exact hC0_1)
                                  subst he
                                  exact steps_call_body_define
                                    (AtStmt.mk (hC0B ▸ hnf) (by show frC0.body.blocks[frC0.block]? = _; rw [hC0B, hC0Blk]; exact hnb1_) (by show nb1.statements[frC0.stmt + 1 + 1]? = _; rw [hC0St]; exact hStB1 2 _ rfl) rfl)
                                    hma hlenB (by rw [hszB1_2]; exact hvFLNLt) hC0Pend (hFLN _)
                                let frB1_3_raw := (frB1_2.setVal vFLN (.int flen)).succ
                                have hfrB1_3R_raw : frB1_3_raw.roots = fr0.roots := hsetREF frB1_2 vFLN hC0B hfrB1_2R
                                have hszB1_3_raw : frB1_3_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_2]
                                obtain ⟨frB1_3, hfrB1_3Eq, hC3F, hC3B, hC3Blk, hC3St, hC3W, hC3Pend, hfrB1_3R, hszB1_3, hC3Env, hC3Sess, _, _⟩ :=
                                  frame_seal (fr := frB1_3_raw) (f := gN) (b := b) (blk := 1) (st := 3) (rs := fr0.roots) (n := b.values.size)
                                    hC0F hC0B hC0Blk (by show frC0.stmt + 1 + 1 + 1 = 3; omega) rfl hC0Pend hfrB1_3R_raw hszB1_3_raw
                                have hC3_0 : frB1_3.env[0]? = some (some (.ref (.cell cStr []))) := by
                                  rw [hC3Env, succ_setVal_env_ne hvFLN0, succ_setVal_env_ne hvPsF0, succ_setVal_env_ne hvPsN0]; exact hC0_0
                                have hC3_1 : frB1_3.env[1]? = some (some (.ref (.cell cFrm []))) := by
                                  rw [hC3Env, succ_setVal_env_ne hvFLN1, succ_setVal_env_ne hvPsF1, succ_setVal_env_ne hvPsN1]; exact hC0_1
                                have hC3_2 : frB1_3.env[2]? = some (some (.int off)) := by
                                  rw [hC3Env, succ_setVal_env_ne hvFLN2, succ_setVal_env_ne hvPsF2, succ_setVal_env_ne hvPsN2]; exact hC0_2
                                have hC3_PsF : frB1_3.env[vPsF]? = some (some (.int enc)) := by
                                  rw [hC3Env, succ_setVal_env_ne hvFLNPs]; exact succ_setVal_env_self (fr := frB1_1) (by rw [hszB1_1]; exact hvPsFLt)
                                have hC3_FLN : frB1_3.env[vFLN]? = some (some (.int flen)) := by
                                  rw [hC3Env]; exact succ_setVal_env_self (fr := frB1_2) (by rw [hszB1_2]; exact hvFLNLt)
                                have hN4 : Steps P (specHost regionLen creations) I ⟨frB1_3 :: rest⟩ s1 w
                                    ⟨(frB1_3.setVal vMT1 (.ref (.cell cR0 []))).succ :: rest⟩ s1 w := by
                                  obtain ⟨pb, pth, pty⟩ := plT1
                                  simp only at hplT1B hplT1P; subst hplT1B
                                  have hpth : pth = #[] := Array.isEmpty_iff.mp hplT1P; subst hpth
                                  exact steps_makeView_rootK
                                    (AtStmt.mk (hC3B ▸ hnf) (by rw [hC3B, hC3Blk]; exact hnb1_) (by rw [hC3St]; exact hStB1 3 _ rfl) hC3W)
                                    (hC3B.symm ▸ hR0At) (by rw [hfrB1_3R]; exact hfr0_r0)
                                    (by rw [hszB1_3]; exact hvMT1Lt)
                                let frB1_4 := (frB1_3.setVal vMT1 (.ref (.cell cR0 []))).succ
                                have hfrB1_4R : frB1_4.roots = fr0.roots := hsetREF frB1_3 vMT1 hC3B hfrB1_3R
                                have hszB1_4 : frB1_4.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_3]
                                have hN5 : Steps P (specHost regionLen creations) I ⟨frB1_4 :: rest⟩ s1 w
                                    ⟨(frB1_4.setVal vTLN (.int tlen)).succ :: rest⟩ s1 w := by
                                  obtain ⟨he, hma⟩ := mapM_args_1 (fr := frB1_4) haL2
                                    (succ_setVal_env_self (fr := frB1_3) (by rw [hszB1_3]; exact hvMT1Lt))
                                  subst he
                                  exact steps_call_body_define
                                    (AtStmt.mk (hC3B ▸ hnf) (by show frB1_3.body.blocks[frB1_3.block]? = _; rw [hC3B, hC3Blk]; exact hnb1_) (by show nb1.statements[frB1_3.stmt + 1]? = _; rw [hC3St]; exact hStB1 4 _ rfl) rfl)
                                    hma hlenB (by rw [hszB1_4]; exact hvTLNLt) hC3Pend (hTLN _)
                                let frB1_5 := (frB1_4.setVal vTLN (.int tlen)).succ
                                have hfrB1_5R : frB1_5.roots = fr0.roots := hsetREF frB1_4 vTLN hC3B hfrB1_4R
                                have hszB1_5 : frB1_5.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_4]
                                obtain ⟨viFL, tiFL, hviFL, htiFL, htkFL⟩ := isU256Val_spec hisU256FL
                                have hSubN : Steps P (specHost regionLen creations) I ⟨frB1_5 :: rest⟩ s1 w
                                    ⟨(frB1_5.setVal vRelN (.int (flen - tlen : Nat))).succ :: rest⟩ s1 w :=
                                  .single (step_define_sub_wrapping (P := P)
                                    (host := specHost regionLen creations) (I := I) (fr := frB1_5)
                                    (AtStmt.mk (hC3B ▸ hnf) (by show frB1_3.body.blocks[frB1_3.block]? = _; rw [hC3B, hC3Blk]; exact hnb1_) (by show nb1.statements[frB1_3.stmt + 1 + 1]? = _; rw [hC3St]; exact hStB1 5 _ rfl) rfl)
                                    (by rw [hlSubV, succ_setVal_env_ne hvTLNFL, succ_setVal_env_ne hvMT1FL]; exact hC3_FLN)
                                    (by rw [hrSubV]; exact succ_setVal_env_self (fr := frB1_4) (by rw [hszB1_4]; exact hvTLNLt))
                                    (by show frB1_3.body.values[lSub.value]?.map (·.ty) = _; rw [hC3B, hlSubV, hviFL]; rfl)
                                    (by simp [isIntTy, htiFL, htkFL])
                                    (by omega) hflen
                                    (by rw [hszB1_5]; exact hvRelNLt))
                                let frB1_6_raw := (frB1_5.setVal vRelN (.int (flen - tlen : Nat))).succ
                                have hfrB1_6R_raw : frB1_6_raw.roots = fr0.roots := hsetREF frB1_5 vRelN hC3B hfrB1_5R
                                have hszB1_6_raw : frB1_6_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_5]
                                obtain ⟨frB1_6, hfrB1_6Eq, hC6F, hC6B, hC6Blk, hC6St, hC6W, hC6Pend, hfrB1_6R, hszB1_6, hC6Env, hC6Sess, _, _⟩ :=
                                  frame_seal (fr := frB1_6_raw) (f := gN) (b := b) (blk := 1) (st := 6) (rs := fr0.roots) (n := b.values.size)
                                    hC3F hC3B hC3Blk (by show frB1_3.stmt + 1 + 1 + 1 = 6; omega) rfl hC3Pend hfrB1_6R_raw hszB1_6_raw
                                have hC6_0 : frB1_6.env[0]? = some (some (.ref (.cell cStr []))) := by
                                  rw [hC6Env, succ_setVal_env_ne hvRelN0, succ_setVal_env_ne hvTLN0, succ_setVal_env_ne hvMT10]; exact hC3_0
                                have hC6_1 : frB1_6.env[1]? = some (some (.ref (.cell cFrm []))) := by
                                  rw [hC6Env, succ_setVal_env_ne hvRelN1, succ_setVal_env_ne hvTLN1, succ_setVal_env_ne hvMT11]; exact hC3_1
                                have hC6_2 : frB1_6.env[2]? = some (some (.int off)) := by
                                  rw [hC6Env, succ_setVal_env_ne hvRelN2, succ_setVal_env_ne hvTLN2, succ_setVal_env_ne hvMT12]; exact hC3_2
                                have hC6_PsF : frB1_6.env[vPsF]? = some (some (.int enc)) := by
                                  rw [hC6Env, succ_setVal_env_ne hvRelNPs, succ_setVal_env_ne hvTLNPs, succ_setVal_env_ne hvMT1Ps]; exact hC3_PsF
                                have hC6_RelN : frB1_6.env[vRelN]? = some (some (.int (flen - tlen : Nat))) := by
                                  rw [hC6Env]; exact succ_setVal_env_self (fr := frB1_5) (by rw [hszB1_5]; exact hvRelNLt)
                                have hN7 : Steps P (specHost regionLen creations) I ⟨frB1_6 :: rest⟩ s1 w
                                    ⟨(frB1_6.setVal vStwN unitValue).succ :: rest⟩ s1 w1 := by
                                  obtain ⟨he, hma⟩ := mapM_args_3 (fr := frB1_6) haSw hC6_1 hC6_2 hC6_RelN
                                  subst he
                                  exact steps_call_body_define
                                    (AtStmt.mk (hC6B ▸ hnf) (by rw [hC6B, hC6Blk]; exact hnb1_) (by rw [hC6St]; exact hStB1 6 _ rfl) hC6W)
                                    hma hstwB (by rw [hszB1_6]; exact hvStwNLt) hC6Pend (hSwN _)
                                let frB1_7 := (frB1_6.setVal vStwN unitValue).succ
                                have hfrB1_7R : frB1_7.roots = fr0.roots := hsetREF frB1_6 vStwN hC6B hfrB1_6R
                                have hszB1_7 : frB1_7.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_6]
                                have hN8 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
                                  (fr := frB1_7) (rest := rest) (s := s1) (w := w1)
                                  (AtStmt.mk (hC6B ▸ hnf) (by show frB1_6.body.blocks[frB1_6.block]? = _; rw [hC6B, hC6Blk]; exact hnb1_) (by show nb1.statements[frB1_6.stmt + 1]? = _; rw [hC6St]; exact hStB1 7 _ rfl) rfl)
                                  (by decide : 0 < 2 ^ 256) (sconstInt?_to_is hcZ) (by rw [hszB1_7]; exact hvZLt)
                                let frB1_8 := (frB1_7.setVal vZ (.int 0)).succ
                                have hfrB1_8R : frB1_8.roots = fr0.roots := hsetREF frB1_7 vZ hC6B hfrB1_7R
                                have hszB1_8 : frB1_8.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_7]
                                have hN9 : Steps P (specHost regionLen creations) I ⟨frB1_8 :: rest⟩ s1 w1
                                    ⟨(frB1_8.setVal vMT2 (.ref (.cell cR0 []))).succ :: rest⟩ s1 w1 := by
                                  obtain ⟨pb, pth, pty⟩ := plT2
                                  simp only at hplT2B hplT2P; subst hplT2B
                                  have hpth : pth = #[] := Array.isEmpty_iff.mp hplT2P; subst hpth
                                  exact steps_makeView_rootK
                                    (AtStmt.mk (hC6B ▸ hnf) (by show frB1_6.body.blocks[frB1_6.block]? = _; rw [hC6B, hC6Blk]; exact hnb1_) (by show nb1.statements[frB1_6.stmt + 1 + 1]? = _; rw [hC6St]; exact hStB1 8 _ rfl) rfl)
                                    (hC6B.symm ▸ hR0At) (by rw [hfrB1_8R]; exact hfr0_r0)
                                    (by rw [hszB1_8]; exact hvMT2Lt)
                                let frB1_9_raw := (frB1_8.setVal vMT2 (.ref (.cell cR0 []))).succ
                                have hfrB1_9R_raw : frB1_9_raw.roots = fr0.roots := hsetREF frB1_8 vMT2 hC6B hfrB1_8R
                                have hszB1_9_raw : frB1_9_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_8]
                                obtain ⟨frB1_9, hfrB1_9Eq, hC9F, hC9B, hC9Blk, hC9St, hC9W, hC9Pend, hfrB1_9R, hszB1_9, hC9Env, hC9Sess, _, _⟩ :=
                                  frame_seal (fr := frB1_9_raw) (f := gN) (b := b) (blk := 1) (st := 9) (rs := fr0.roots) (n := b.values.size)
                                    hC6F hC6B hC6Blk (by show frB1_6.stmt + 1 + 1 + 1 = 9; omega) rfl hC6Pend hfrB1_9R_raw hszB1_9_raw
                                have hC9_0 : frB1_9.env[0]? = some (some (.ref (.cell cStr []))) := by
                                  rw [hC9Env, succ_setVal_env_ne hvMT20, succ_setVal_env_ne hvZ0, succ_setVal_env_ne hvStwN0]; exact hC6_0
                                have hC9_PsF : frB1_9.env[vPsF]? = some (some (.int enc)) := by
                                  rw [hC9Env, succ_setVal_env_ne hvMT2Ps, succ_setVal_env_ne hvZPs, succ_setVal_env_ne hvStwNPs]; exact hC6_PsF
                                have hC9_Z : frB1_9.env[vZ]? = some (some (.int 0)) := by
                                  rw [hC9Env, succ_setVal_env_ne hvMT2Z]; exact succ_setVal_env_self (fr := frB1_7) (by rw [hszB1_7]; exact hvZLt)
                                have hC9_MT2 : frB1_9.env[vMT2]? = some (some (.ref (.cell cR0 []))) := by
                                  rw [hC9Env]; exact succ_setVal_env_self (fr := frB1_8) (by rw [hszB1_8]; exact hvMT2Lt)
                                have hN10 : Steps P (specHost regionLen creations) I ⟨frB1_9 :: rest⟩ s1 w1
                                    ⟨(frB1_9.setVal vSubN (.agg #[.ptr (dst.addr + tailBase), .int enc])).succ :: rest⟩ s1 w1 := by
                                  obtain ⟨he, hma⟩ := mapM_args_3 (fr := frB1_9) haSl hC9_MT2 hC9_Z hC9_PsF
                                  subst he
                                  exact steps_call_body_define
                                    (AtStmt.mk (hC9B ▸ hnf) (by rw [hC9B, hC9Blk]; exact hnb1_) (by rw [hC9St]; exact hStB1 9 _ rfl) hC9W)
                                    hma hsliceB (by rw [hszB1_9]; exact hvSubNLt) hC9Pend (hSlN _)
                                let frB1_10 := (frB1_9.setVal vSubN (.agg #[.ptr (dst.addr + tailBase), .int enc])).succ
                                have hfrB1_10R : frB1_10.roots = fr0.roots := hsetREF frB1_9 vSubN hC9B hfrB1_9R
                                have hszB1_10 : frB1_10.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_9]
                                have hN11 : Steps P (specHost regionLen creations) I ⟨frB1_10 :: rest⟩ s1 w1
                                    ⟨frB1_10.succ :: rest⟩ s2 w1 := by
                                  obtain ⟨pb, pth, pty⟩ := plR1
                                  simp only at hplR1B hplR1P; subst hplR1B
                                  have hpth : pth = #[] := Array.isEmpty_iff.mp hplR1P; subst hpth
                                  exact steps_store_rootK
                                    (AtStmt.mk (hC9B ▸ hnf) (by show frB1_9.body.blocks[frB1_9.block]? = _; rw [hC9B, hC9Blk]; exact hnb1_) (by show nb1.statements[frB1_9.stmt + 1]? = _; rw [hC9St]; exact hStB1 10 _ rfl) rfl)
                                    (hC9B.symm ▸ hR1At) (by rw [hfrB1_10R]; exact hfr0_r1)
                                    (by rw [hsvSubV]; exact succ_setVal_env_self (fr := frB1_9) (by rw [hszB1_9]; exact hvSubNLt))
                                    hs2_lt
                                let frB1_11 := frB1_10.succ
                                have hszB1_11 : frB1_11.env.size = b.values.size := hszB1_10
                                have hN12 : Steps P (specHost regionLen creations) I ⟨frB1_11 :: rest⟩ s2 w1
                                    ⟨(frB1_11.setVal vMR1 (.ref (.cell cR1 []))).succ :: rest⟩ s2 w1 := by
                                  obtain ⟨pb, pth, pty⟩ := plR1'
                                  simp only at hplR1'B hplR1'P; subst hplR1'B
                                  have hpth : pth = #[] := Array.isEmpty_iff.mp hplR1'P; subst hpth
                                  exact steps_makeView_rootK
                                    (AtStmt.mk (hC9B ▸ hnf) (by show frB1_9.body.blocks[frB1_9.block]? = _; rw [hC9B, hC9Blk]; exact hnb1_) (by show nb1.statements[frB1_9.stmt + 1 + 1]? = _; rw [hC9St]; exact hStB1 11 _ rfl) rfl)
                                    (hC9B.symm ▸ hR1At) (by show frB1_10.roots[1]? = _; rw [hfrB1_10R]; exact hfr0_r1)
                                    (by rw [hszB1_11]; exact hvMR1Lt)
                                let frB1_12_raw := (frB1_11.setVal vMR1 (.ref (.cell cR1 []))).succ
                                have hfrB1_12R_raw : frB1_12_raw.roots = fr0.roots := hsetREF frB1_11 vMR1 hC9B hfrB1_10R
                                have hszB1_12_raw : frB1_12_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_11]
                                obtain ⟨frB1_12, hfrB1_12Eq, hC12F, hC12B, hC12Blk, hC12St, hC12W, hC12Pend, hfrB1_12R, hszB1_12, hC12Env, hC12Sess, _, _⟩ :=
                                  frame_seal (fr := frB1_12_raw) (f := gN) (b := b) (blk := 1) (st := 12) (rs := fr0.roots) (n := b.values.size)
                                    hC9F hC9B hC9Blk (by show frB1_9.stmt + 1 + 1 + 1 = 12; omega) rfl hC9Pend hfrB1_12R_raw hszB1_12_raw
                                have hC12_0 : frB1_12.env[0]? = some (some (.ref (.cell cStr []))) := by
                                  rw [hC12Env, succ_setVal_env_ne hvMR10]; show frB1_10.env[0]? = _; rw [succ_setVal_env_ne hvSubN0]; exact hC9_0
                                have hC12_PsF : frB1_12.env[vPsF]? = some (some (.int enc)) := by
                                  rw [hC12Env, succ_setVal_env_ne hvMR1Ps]; show frB1_10.env[vPsF]? = _; rw [succ_setVal_env_ne hvSubNPs]; exact hC9_PsF
                                have hC12_MR1 : frB1_12.env[vMR1]? = some (some (.ref (.cell cR1 []))) := by
                                  rw [hC12Env]; exact succ_setVal_env_self (fr := frB1_11) (by rw [hszB1_11]; exact hvMR1Lt)
                                obtain ⟨st2, s3, hs3_sz, hs3_eq, hoEnc, hst2Req, hst2Blks, hG2le, hrel3, _, hEncN⟩ :=
                                  dynStringEncode_sound (regionLen := regionLen) (creations := creations) (I := I)
                                    (rest := { frB1_12 with work := [], pending := some ⟨.define vEncN, #[]⟩ } :: rest)
                                    hencOk hrel2' hdst hsrc (Nat.le_refl enc) (by omega) htailHeap hsFit hsrcWr1 hsrcOffLt
                                    hs2_cStr hs2_cR1 hcEnc
                                subst hoEnc
                                obtain ⟨env7, hbv7, hbmDyn13⟩ := hbmDyn12
                                have henv7 := bindVals_nil_eq hbv7; subst henv7
                                -- 8. U call abiFrameTail
                                obtain ⟨oTl, hcTl, hbmDyn14⟩ := hbody_call_out hbmDyn13 (by
                                  simp only [List.mapM_cons, List.mapM_nil, evalOp,
                                    env_get_ne hne_SubT, env_get_ne hne_RT, env_get_ne hne_TT,
                                    env_get_ne hne_FT', env_get_ne hne_PT,
                                    env_get_ne hne_SubP, env_get_ne hne_RP, env_get_ne hne_TP, env_get_ne hne_FP,
                                    Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                                have hs3_cR0 : s3.cells[cR0]? = some (some (.agg #[.ptr (dst.addr + tailBase), .int tlen])) := by
                                  rw [hs3_eq cR0 (by simp [s2, s1, cR0]; omega)]; exact hs2_cR0
                                have hTlAll := fun r' =>
                                  abiFrameTail_sound (regionLen := regionLen) (creations := creations) (I := I)
                                    (w := { w1 with memory := (w1.memory.readWithPadding (src.addr + srcOff) enc).write 0 w1.memory (dst.addr + tailBase) enc })
                                    (rest := r') htailOk htailFit (by omega) htailOff htailAddr hs3_cR0 hcTl
                                have hoTl := (hTlAll []).1
                                have hTlN := fun r' => (hTlAll r').2
                                subst hoTl
                                obtain ⟨env8, hbv8, hbmDyn15⟩ := hbmDyn14
                                have henv8 := bindVals_one_eq hbv8; subst henv8
                                have hboDyn := hbody_nil_eq hbmDyn15; subst hboDyn
                                have hoU : o = .ret [.agg [.ptr dst.block (tailBase + enc), .int 256 (tlen - enc)]] st2 := by
                                  rcases hresDyn with ⟨_, ht, _⟩ | ⟨vals, ht, hret⟩ | ⟨_, ht, _⟩
                                  · rw [hbDynT] at ht; simp [stepTerm, evalOp] at ht
                                  · rw [hbDynT] at ht; simp [stepTerm, evalOp] at ht; subst vals; exact hret
                                  · rw [hbDynT] at ht; simp [stepTerm, evalOp] at ht
                                let bs2 := w1.memory.readWithPadding (src.addr + srcOff) enc
                                let w2 : World := { w1 with memory := bs2.write 0 w1.memory (dst.addr + tailBase) enc }
                                let G2 : W := { G1 with written := (dst.block, tailBase, tailBase + enc) :: G1.written }
                                have hN13 : Steps P (specHost regionLen creations) I ⟨frB1_12 :: rest⟩ s2 w1
                                    ⟨(frB1_12.setVal vEncN unitValue).succ :: rest⟩ s3 w2 := by
                                  obtain ⟨he, hma⟩ := mapM_args_2 (fr := frB1_12) haEnc hC12_0 hC12_MR1
                                  subst he
                                  exact steps_call_body_define
                                    (AtStmt.mk (hC12B ▸ hnf) (by rw [hC12B, hC12Blk]; exact hnb1_) (by rw [hC12St]; exact hStB1 12 _ rfl) hC12W)
                                    hma hencB (by rw [hszB1_12]; exact hvEncNLt) hC12Pend hEncN
                                let frB1_13 := (frB1_12.setVal vEncN unitValue).succ
                                have hfrB1_13R : frB1_13.roots = fr0.roots := hsetREF frB1_12 vEncN hC12B hfrB1_12R
                                have hszB1_13 : frB1_13.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_12]
                                have hN14 : Steps P (specHost regionLen creations) I ⟨frB1_13 :: rest⟩ s3 w2
                                    ⟨(frB1_13.setVal vMT3 (.ref (.cell cR0 []))).succ :: rest⟩ s3 w2 := by
                                  obtain ⟨pb, pth, pty⟩ := plT3
                                  simp only at hplT3B hplT3P; subst hplT3B
                                  have hpth : pth = #[] := Array.isEmpty_iff.mp hplT3P; subst hpth
                                  exact steps_makeView_rootK
                                    (AtStmt.mk (hC12B ▸ hnf) (by show frB1_12.body.blocks[frB1_12.block]? = _; rw [hC12B, hC12Blk]; exact hnb1_) (by show nb1.statements[frB1_12.stmt + 1]? = _; rw [hC12St]; exact hStB1 13 _ rfl) rfl)
                                    (hC12B.symm ▸ hR0At) (by rw [hfrB1_13R]; exact hfr0_r0)
                                    (by rw [hszB1_13]; exact hvMT3Lt)
                                let frB1_14 := (frB1_13.setVal vMT3 (.ref (.cell cR0 []))).succ
                                have hszB1_14 : frB1_14.env.size = b.values.size := by rw [succ_setVal_env_size, hszB1_13]
                                have hN15 : Steps P (specHost regionLen creations) I ⟨frB1_14 :: rest⟩ s3 w2
                                    ⟨(frB1_14.setVal vNextN (.agg #[.ptr (dst.addr + tailBase + enc), .int (tlen - enc : Nat)])).succ :: rest⟩ s3 w2 := by
                                  obtain ⟨he, hma⟩ := mapM_args_2 (fr := frB1_14) haTl
                                    (succ_setVal_env_self (fr := frB1_13) (by rw [hszB1_13]; exact hvMT3Lt))
                                    (by rw [succ_setVal_env_ne hvMT3Ps, succ_setVal_env_ne hvEncNPs]; exact hC12_PsF)
                                  subst he
                                  exact steps_call_body_define
                                    (AtStmt.mk (hC12B ▸ hnf) (by show frB1_12.body.blocks[frB1_12.block]? = _; rw [hC12B, hC12Blk]; exact hnb1_) (by show nb1.statements[frB1_12.stmt + 1 + 1]? = _; rw [hC12St]; exact hStB1 14 _ rfl) rfl)
                                    hma htailB (by rw [hszB1_14]; exact hvNextNLt) hC12Pend (hTlN _)
                                let frB1_15 := (frB1_14.setVal vNextN (.agg #[.ptr (dst.addr + tailBase + enc), .int (tlen - enc : Nat)])).succ
                                have hAtRet : AtReturn frB1_15 (.agg #[.ptr (dst.addr + tailBase + enc), .int (tlen - enc : Nat)]) := by
                                  refine ⟨rfl, ?_, ?_, fun _ => by rw [applyFlags_eq (hC12B ▸ hnf) _]; rfl, nb1, some rr, by show frB1_12.body.blocks[frB1_12.block]? = _; rw [hC12B, hC12Blk]; exact hnb1_, ?_, hnb1T, ?_⟩
                                  · show frB1_12.sessions = #[]
                                    rw [hfrB1_12Eq]; change frB1_9.sessions = #[]
                                    rw [hfrB1_9Eq]; change frB1_6.sessions = #[]
                                    rw [hfrB1_6Eq]; change frB1_3.sessions = #[]
                                    rw [hfrB1_3Eq]; change frC0.sessions = #[]
                                    rw [hfrC0Eq]; change fr0.sessions = #[]
                                    rw [hfr0Eq]; rfl
                                  · show frB1_12.borrows = #[]
                                    rw [hfrB1_12Eq]; change frB1_9.borrows = #[]
                                    rw [hfrB1_9Eq]; change frB1_6.borrows = #[]
                                    rw [hfrB1_6Eq]; change frB1_3.borrows = #[]
                                    rw [hfrB1_3Eq]; change frC0.borrows = #[]
                                    rw [hfrC0Eq]; change fr0.borrows = #[]
                                    rw [hfr0Eq]; rfl
                                  · show nb1.statements[frB1_12.stmt + 1 + 1 + 1]? = none; rw [hC12St, ← Array.getElem?_toList, hnb1St]; rfl
                                  · show frB1_15.env[rr.value]? = _
                                    rw [hrrV]
                                    exact succ_setVal_env_self (fr := frB1_14) (by rw [hszB1_14]; exact hvNextNLt)
                                have hN3' : Steps P (specHost regionLen creations) I ⟨frB1_2 :: rest⟩ s1 w ⟨frB1_3 :: rest⟩ s1 w := by rw [hfrB1_3Eq]; exact hN3
                                have hSubN' : Steps P (specHost regionLen creations) I ⟨frB1_5 :: rest⟩ s1 w ⟨frB1_6 :: rest⟩ s1 w := by rw [hfrB1_6Eq]; exact hSubN
                                have hN9' : Steps P (specHost regionLen creations) I ⟨frB1_8 :: rest⟩ s1 w1 ⟨frB1_9 :: rest⟩ s1 w1 := by rw [hfrB1_9Eq]; exact hN9
                                have hN12' : Steps P (specHost regionLen creations) I ⟨frB1_11 :: rest⟩ s2 w1 ⟨frB1_12 :: rest⟩ s2 w1 := by rw [hfrB1_12Eq]; exact hN12
                                have hAllSteps1 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨frB1_6 :: rest⟩ s1 w :=
                                  .step hS0 (.step (by rw [hfrC0Eq]; exact hS1) (hN1.trans (hN2.trans (hN3'.trans (hN4.trans (hN5.trans hSubN'))))))
                                have hAllSteps2 : Steps P (specHost regionLen creations) I ⟨frB1_6 :: rest⟩ s1 w ⟨frB1_15 :: rest⟩ s3 w2 :=
                                  hN7.trans (.step hN8 (hN9'.trans (hN10.trans (hN11.trans (hN12'.trans (hN13.trans (hN14.trans hN15)))))))
                                have hAllSteps := hAllSteps1.trans hAllSteps2
                                refine ⟨G2, s3, w2, st2, hoU, ?_, ?_, W.le_trans hG1le hG2le,
                                  rfl, rfl, rfl, rfl, rfl, by simp [s2, s1] at hs3_sz; omega, ?_, hrel3,
                                  ⟨fr0_raw, s1, w, frB1_15, hEnt, hfr0Eq ▸ hAllSteps, hAtRet⟩⟩
                                · rw [hst2Req]; simp [st1, Fe.Sonatina.H.State.write]
                                · intro k hk hne
                                  have hk1 : k < st1.blocks.size := by simp [st1, Fe.Sonatina.H.State.write]; exact hk
                                  rw [hst2Blks k hk1 hne]
                                  simp [st1, Fe.Sonatina.H.State.write, Array.getElem?_modify, hne.symm]
                                · intro id hid
                                  rw [hs3_eq id (by simp [s2, s1]; omega)]
                                  exact hs2_eq id hid

/-! ## Section 3: `encodeSingleRootAllocDyn_sound` -/

theorem encodeSingleRootAllocDyn_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {src : HeapEntry} {srcOff len enc : Nat} {rest : List Frame}
    (hok : encodeSingleRootAllocDynOk P S.module gU gN = true)
    (hrel : StRel G s w st) (hsrc : src ∈ G.heap)
    (hsFit : srcOff + enc ≤ src.len) (hencLt : enc < 2 ^ 256) (hsrcOffLt : srcOff < 2 ^ 256)
    (hsrcWr : ∀ j < enc, Written G src.block (srcOff + j))
    (hbud : 32 + enc < 2 ^ 64 → st.heapReq + align32 (32 + enc) < heapBudget)
    (hrun : ExecFunc S I gU [.agg [.ptr src.block srcOff, .int 256 len, .int 256 enc]] st o) :
    (32 + enc < 2 ^ 64 →
      ∃ (dst : HeapEntry) (G' : W) (s' : InterpState) (w' : World) (st' : Fe.Sonatina.H.State),
        o = .ret [.agg [.ptr dst.block 0, .int 256 (32 + enc), .int 256 (32 + enc)]] st' ∧
        dst ∈ G'.heap ∧ dst.len = 32 + enc ∧
        (∀ j < 32 + enc, Written G' dst.block j) ∧
        st'.heapReq = st.heapReq + align32 (32 + enc) ∧
        G'.spent = G.spent + align32 (32 + enc) ∧
        G'.objs = G.objs ∧ G'.frozen = G.frozen ∧
        (∀ k < st.blocks.size, st'.blocks[k]? = st.blocks[k]?) ∧
        G ≤ G' ∧ s.cells.size ≤ s'.cells.size ∧
        (∀ id < s.cells.size, s'.cells[id]? = s.cells[id]?) ∧
        StRel G' s' w' st' ∧
        ReturnsTo P (specHost regionLen creations) I gN
          #[.agg #[.ptr (src.addr + srcOff), .int len, .int enc]] #[] rest s w
          (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)]) s' w') ∧
    (2 ^ 64 ≤ 32 + enc →
      (32 + enc < 2 ^ 256 →
        o = .halt (.ends (.error (.revert (panicData 65)))) ∧
        ExitsWith P (specHost regionLen creations) I gN
          #[.agg #[.ptr (src.addr + srcOff), .int len, .int enc]] #[] rest s w (.panic 65)) ∧
      (2 ^ 256 ≤ 32 + enc →
        o = .halt (.ends (.error (.revert (panicData 17)))) ∧
        ExitsWith P (specHost regionLen creations) I gN
          #[.agg #[.ptr (src.addr + srcOff), .int len, .int enc]] #[] rest s w (.panic 17))) := by
  unfold encodeSingleRootAllocDynOk at hok
  split at hok; swap; · cases hok
  rename_i vStr strTy b1 b hus hbn
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨hstrTy, hdimpl, hbEnt, hbPC, hbRootsSz, hbInSz, hbBlks, hbNoFl, hInR, hRest⟩ := hok
  cases hInL : b.inputs.toList with
  | nil => simp [hInL] at hInR
  | cons i0 t1 =>
    cases t1 with
    | cons _ _ => simp [hInL] at hInR
    | nil =>
      cases hRL : b.roots.toList with
      | nil => simp [hInL, hRL] at hInR
      | cons r0 rt1L =>
        cases rt1L with
        | nil => simp [hInL, hRL] at hInR
        | cons rt1 rt2L =>
          cases rt2L with
          | nil => simp [hInL, hRL] at hInR
          | cons rt2 rt3L =>
            cases rt3L with
            | cons _ _ => simp [hInL, hRL] at hInR
            | nil =>
              rw [hInL, hRL] at hInR; dsimp only at hInR
              simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hInR
              obtain ⟨hi0, ht0, hr0, hr1, hr2, htyR0, hncR0⟩ := hInR
              split at hRest; swap; · cases hRest
              rename_i vSz srsU aStr0 vAl alenU aSz0 vBuf bufTy mbNewU aAl vPtr mbPtrU aBuf0
                vFrm frmTy frpU aPtr aSz1 vTail tailTy tailU aFrm0 vDisc _ efU aStr1 aFrm1 aTail rBuf nb0
                hb1B hb1T hnb0_
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hRest
              obtain ⟨hbufTy, hfrmTy, htailTy,
                hne_SzStr, hne_AlStr, hne_AlSz,
                hne_BufStr, hne_BufSz, hne_PtrStr, hne_PtrSz, hne_PtrBuf,
                hne_FrmStr, hne_FrmBuf, hne_TailStr, hne_TailBuf, hne_TailFrm, hne_DiscBuf,
                haStr0, haSz0, haAl, haBuf0, haPtr, haSz1,
                haFrm0, haStr1, haFrm1, haTail, hrBuf, halenUOk, hnb0P, hnb0Rest⟩ := hRest
              subst aStr0 aSz0 aAl aBuf0 aPtr aSz1 aFrm0 aStr1 aFrm1 aTail rBuf
              split at hnb0Rest; swap; · cases hnb0Rest
              rename_i sid0 vM0 plR0 sid1 vSzN cs1 srsN aSrs eSrs sid2 vSzF fSz
                sid3 vAlN cs2 alenN aAlN eAlN sid4 vBN cs3 mbNewN aBN eBN sid5 vBF fB
                sid6 plR1 svB sidD1 vd1 sid8 vM1 plR1' sid9 vPN cs4 mbPtrN aPN ePN
                sid10 vFN cs5 frpN aFN eFN sid11 vFF fF sid12 plR2 svF sid13 vZ cZ
                sid14 vHs cs6 hsN aHs eHs sid15 vM2 plR2' sid16 vTlN cs7 tailN aTl eTl
                sid17 vM0' plR0' sid18 vM2' plR2'' sid19 vEfN cs8 efN aEf eEf
                sidD2 plDrop sid21 vRet plRet mdRet rr hnb0St hnb0T
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hnb0Rest
              obtain ⟨hvM0Lt, hvSzNLt, hvSzFLt, hvAlNLt, hvBNLt, hvBFLt,
                hvM1Lt, hvPNLt, hvFNLt, hvFFLt, hvZLt, hvHsLt,
                hvM2Lt, hvTlNLt, hvM0'Lt, hvM2'Lt, hvEfNLt, hvRetLt,
                hvAlNSz, hvBNSz, hvBFSz, hvM1Sz, hvPNSz,
                hvHsZ, hvM2Z, hvM2Hs, hvTlNZ,
                hvM0'Z, hvM0'Tl, hvM2'Z, hvM2'Tl, hvM2'M0,
                hvBFBN, hvd1Eq, hplDropB, hplDropP, hDrop2Ok,
                hplR0B, hplR0P, haSrs, hfSzV, haAlN, haBN,
                hfBV, hplR1B, hplR1P, hsvBV, hDrop1Ok, hplR1'B, hplR1'P,
                haPN, haFN, hfFV, hplR2B, hplR2P, hsvFV,
                hcZ, haHs, heHs, hplR2'B, hplR2'P, haTl,
                hplR0'B, hplR0'P, hplR2''B, hplR2''P, haEf,
                hplRetB, hplRetP, hrrV,
                hsrsOk, halenNOk, hmbNewOk, hmbNewP65, hmbPtrOk, hfrpOk, hhsOk, htailOk, hefOk⟩ := hnb0Rest
              have hnf : NoFlags b := simpleNoFlags_noFlags hbNoFl
              have hInArr : b.inputs = #[i0] := by cases h : b.inputs; simp [h] at hInL; subst hInL; rfl
              have hRArr : b.roots = #[r0, rt1, rt2] := by cases h : b.roots; simp [h] at hRL; subst hRL; rfl
              have hEnt := enterEncodeAlloc (host := specHost regionLen creations) (I := I)
                (v0 := .agg #[.ptr (src.addr + srcOff), .int len, .int enc]) (s := s) (w := w)
                hbn hbPC hRArr hInArr hi0 (inputTarget_beq_eq ht0) htyR0 hncR0 hr0 hr1 hr2 hnf (fun ⟨r, h⟩ => by cases h)
              set s1 : InterpState :=
                { s with cells := ((s.cells.push (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc]))).push none).push none,
                         tys := ((s.tys.push r0.ty).push rt1.ty).push rt2.ty }
              set cR0 := s.cells.size
              set cR1 := s.cells.size + 1
              set cR2 := s.cells.size + 2
              have hs1_sz : s1.cells.size = s.cells.size + 3 := by simp [s1]
              have hs1_eq : ∀ id < s.cells.size, s1.cells[id]? = s.cells[id]? := by
                intro id hid
                have h1 : id < (s.cells.push (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc]))).size := by simp; omega
                have h2 : id < ((s.cells.push (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc]))).push none).size := by simp; omega
                show (((s.cells.push (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc]))).push none).push none)[id]? = s.cells[id]?
                rw [Array.getElem?_push_lt h2, Array.getElem_push_lt h1, Array.getElem_push_lt hid, ← Array.getElem?_eq_getElem hid]
              have hcR0_1 : s1.cells[cR0]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])) := by
                have h1 : cR0 < (s.cells.push (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc]))).size := by simp [cR0]
                have h2 : cR0 < ((s.cells.push (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc]))).push none).size := by simp [cR0]
                show (((s.cells.push (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc]))).push none).push none)[cR0]? = _
                rw [Array.getElem?_push_lt h2, Array.getElem_push_lt h1, Array.getElem_push_eq]
              have hrel1 : StRel G s1 w st :=
                StRel.pushCell_fresh (StRel.pushCell_fresh (StRel.pushCell_fresh hrel))
              set fr0 : Frame := frame0 gN b #[] s.cells.size
              have hszEnv : fr0.env.size = b.values.size := by simp [fr0, frame0]
              have hfr0_r0 : fr0.roots[0]? = some (some (.cell cR0 [])) := by
                have ha0 : allocRoot #[] r0 = true ∧ rootRefAt #[] s.cells.size r0 = some (.cell cR0 []) := by
                  unfold isRootSlot at hr0; cases hk : r0.kind <;> first | (simp [allocRoot, rootRefAt, hk, cR0]; done) | (rw [hk] at hr0; cases hr0)
                simp [fr0, frame0, rootsFrom, hRL, ha0.1, ha0.2]
              have hfr0_r1 : fr0.roots[1]? = some (some (.cell cR1 [])) := by
                have ha0 : allocRoot #[] r0 = true := by
                  unfold isRootSlot at hr0; cases hk : r0.kind <;> first | (simp [allocRoot, hk]; done) | (rw [hk] at hr0; cases hr0)
                have ha1 : allocRoot #[] rt1 = true ∧ rootRefAt #[] (s.cells.size + 1) rt1 = some (.cell cR1 []) := by
                  unfold isRootSlot at hr1; cases hk : rt1.kind <;> first | (simp [allocRoot, rootRefAt, hk, cR1]; done) | (rw [hk] at hr1; cases hr1)
                simp [fr0, frame0, rootsFrom, hRL, ha0, ha1.1, ha1.2]
              have hfr0_r2 : fr0.roots[2]? = some (some (.cell cR2 [])) := by
                have ha0 : allocRoot #[] r0 = true := by
                  unfold isRootSlot at hr0; cases hk : r0.kind <;> first | (simp [allocRoot, hk]; done) | (rw [hk] at hr0; cases hr0)
                have ha1 : allocRoot #[] rt1 = true := by
                  unfold isRootSlot at hr1; cases hk : rt1.kind <;> first | (simp [allocRoot, hk]; done) | (rw [hk] at hr1; cases hr1)
                have ha2 : rootRefAt #[] (s.cells.size + 2) rt2 = some (.cell cR2 []) := by
                  unfold isRootSlot at hr2; cases hk : rt2.kind <;> first | (simp [rootRefAt, hk, cR2]; done) | (rw [hk] at hr2; cases hr2)
                simp [fr0, frame0, rootsFrom, hRL, ha0, ha1, ha2]
              have hR0At : b.roots[0]? = some r0 := by rw [hRArr]; rfl
              have hR1At : b.roots[1]? = some rt1 := by rw [hRArr]; rfl
              have hR2At : b.roots[2]? = some rt2 := by rw [hRArr]; rfl
              have hStN : ∀ (k : Nat) (st_k : Statement),
                  ([⟨sid0, .define vM0 (.makeView plR0 .read)⟩,
                    ⟨sid1, .define vSzN (.call cs1 srsN aSrs eSrs)⟩,
                    ⟨sid2, .define vSzF (.forward fSz)⟩,
                    ⟨sid3, .define vAlN (.call cs2 alenN aAlN eAlN)⟩,
                    ⟨sid4, .define vBN (.call cs3 mbNewN aBN eBN)⟩,
                    ⟨sid5, .define vBF (.forward fB)⟩,
                    ⟨sid6, .store plR1 svB⟩,
                    ⟨sidD1, .drop (.value vd1)⟩,
                    ⟨sid8, .define vM1 (.makeView plR1' .read)⟩,
                    ⟨sid9, .define vPN (.call cs4 mbPtrN aPN ePN)⟩,
                    ⟨sid10, .define vFN (.call cs5 frpN aFN eFN)⟩,
                    ⟨sid11, .define vFF (.forward fF)⟩,
                    ⟨sid12, .store plR2 svF⟩,
                    ⟨sid13, .define vZ (.const cZ)⟩,
                    ⟨sid14, .define vHs (.call cs6 hsN aHs eHs)⟩,
                    ⟨sid15, .define vM2 (.makeView plR2' .read)⟩,
                    ⟨sid16, .define vTlN (.call cs7 tailN aTl eTl)⟩,
                    ⟨sid17, .define vM0' (.makeView plR0' .read)⟩,
                    ⟨sid18, .define vM2' (.makeView plR2'' .read)⟩,
                    ⟨sid19, .define vEfN (.call cs8 efN aEf eEf)⟩,
                    ⟨sidD2, .drop (.place plDrop)⟩,
                    ⟨sid21, .define vRet (.load plRet mdRet)⟩] : List Statement)[k]? = some st_k →
                  nb0.statements[k]? = some st_k := by
                intro k st_k h; rw [← Array.getElem?_toList, hnb0St]; exact h
              have hsrsB : (bodyOf P srsN).isSome = true := by
                unfold abiSingleRootSizeDynOk at hsrsOk; split at hsrsOk; swap; · cases hsrsOk
                rename_i bS _ _ hbnS; rw [hbnS]; rfl
              have halenB : (nBodyOf P alenN).isSome = true := by
                unfold allocationLenNOk at halenNOk; split at halenNOk; swap; · cases halenNOk
                rename_i bS hbnS; exact bodyOf_isSome_nBodyOf hbnS
              have hmbNewB : (bodyOf P mbNewN).isSome = true := by
                unfold memBufferNewOk at hmbNewOk; split at hmbNewOk; swap; · cases hmbNewOk
                rename_i bM _ hbnM; rw [hbnM]; rfl
              have hmbPtrB : (nBodyOf P mbPtrN).isSome = true := by
                have ⟨hmbP, _⟩ := memBufferPtrOk_spec hmbPtrOk
                unfold memBufPtrOk at hmbP; split at hmbP; swap; · cases hmbP
                rename_i bM _ hbnM; exact bodyOf_isSome_nBodyOf hbnM
              have hfrpB : (nBodyOf P frpN).isSome = true := by
                unfold abiFrameFromRawPartsOk at hfrpOk; split at hfrpOk; swap; · cases hfrpOk
                rename_i bM _ hbnM; exact bodyOf_isSome_nBodyOf hbnM
              have hhsB : (nBodyOf P hsN).isSome = true := by
                unfold abiSingleRootHeadSize32NOk at hhsOk; split at hhsOk; swap; · cases hhsOk
                rename_i bM hbnM; exact bodyOf_isSome_nBodyOf hbnM
              have htailB : (nBodyOf P tailN).isSome = true := by
                unfold abiFrameTailOk at htailOk; split at htailOk; swap; · cases htailOk
                rename_i bM hbnM _; exact bodyOf_isSome_nBodyOf hbnM
              have hefB : (nBodyOf P efN).isSome = true := by
                unfold encodeFieldDynOk at hefOk; split at hefOk; swap; · cases hefOk
                rename_i bM _ _ hbnM; exact bodyOf_isSome_nBodyOf hbnM
              obtain ⟨fU, env0, _, _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
              have henv0 := bindVals_one_eq hbind; subst henv0
              obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
              rw [hb1B] at hbm1
              have hfr0Blk : b.blocks[b.entry]? = some nb0 := by
                rw [hbEnt]; exact hnb0_
              have hlocAll : ∀ i (hi : i < b.roots.size),
                  (match (b.roots[i]).kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
                intro i hi
                have hi3 : i < 3 := by rw [hRArr] at hi; exact hi
                match i, hi3 with
                | 0, _ => simp only [hRArr]; exact hr0
                | 1, _ => simp only [hRArr]; exact hr1
                | 2, _ => simp only [hRArr]; exact hr2
              have hfr0Rsz : fr0.roots.size = b.roots.size := by
                simp [fr0, frame0, rootsFrom, hRArr]
              have hsetR : ∀ (fr : Frame) (v : ValueId) {x : Value},
                  fr.body = b → fr.roots = fr0.roots → (fr.setVal v x).succ.roots = fr0.roots := by
                intro fr v x hfb hfrR
                show (fr.setVal v x).roots = fr0.roots
                rw [← hfrR]
                exact setVal_roots_local (hfb ▸ hfrR ▸ hfr0Rsz) (hfb ▸ hlocAll)
              have hN0 : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w
                  ⟨(fr0.setVal vM0 (.ref (.cell cR0 []))).succ :: rest⟩ s1 w := by
                obtain ⟨pb, pth, pty⟩ := plR0
                simp only at hplR0B hplR0P; subst hplR0B
                have hpth : pth = #[] := Array.isEmpty_iff.mp hplR0P; subst hpth
                exact steps_makeView_rootK (AtStmt.mk hnf hfr0Blk (hStN 0 _ rfl) rfl) hR0At hfr0_r0 (by rw [hszEnv]; exact hvM0Lt)
              let fr1 := (fr0.setVal vM0 (.ref (.cell cR0 []))).succ
              have hfr1R : fr1.roots = fr0.roots := hsetR fr0 vM0 rfl rfl
              have hsz1 : fr1.env.size = b.values.size := by rw [succ_setVal_env_size, hszEnv]
              obtain ⟨heSrs, hmaSrs⟩ := mapM_args_1 (fr := fr1) haSrs
                (succ_setVal_env_self (fr := fr0) (by rw [hszEnv]; exact hvM0Lt))
              subst heSrs
              cases hbm1 with
              | step hs _ _ => simp [stepInst] at hs
              | exit hs => simp [stepInst] at hs
              | ub hs => simp [stepInst] at hs
              | alloca hs _ _ _ _ _ => cases hs
              | objAlloc hs _ _ _ _ _ => cases hs
              | malloc hs _ _ _ _ _ _ _ => cases hs
              | exhausted hs _ _ _ => cases hs
              | callHalt hs ha hcSrs =>
                cases hs; simp [evalOp] at ha; subst ha
                have hSrs := abiSingleRootSizeDyn_sound (regionLen := regionLen) (creations := creations) (I := I)
                  (w := w) (rest := { fr1 with work := [], pending := some ⟨.define vSzN, #[]⟩ } :: rest)
                  hsrsOk hencLt hcR0_1 hcSrs
                refine ⟨fun hlt => ?_, fun _ => ⟨fun hlt => ?_, fun hge => ?_⟩⟩
                · have ⟨ho, _⟩ := hSrs.1 (by omega); cases ho
                · have ⟨ho, _⟩ := hSrs.1 hlt; cases ho
                · have ⟨ho, hEx⟩ := hSrs.2 hge
                  cases ho
                  refine ⟨hres1, ?_⟩
                  obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exits (AtStmt.mk hnf hfr0Blk (hStN 1 _ rfl) rfl) hmaSrs hsrsB hEx
                  exact .inr ⟨fr0, s1, w, m, sm, wm, hEnt, hN0.trans hstEx, hExit⟩
              | call hs ha hcSrs hbv1 hbm2 =>
                cases hs; simp [evalOp] at ha; subst ha
                have hSrs := abiSingleRootSizeDyn_sound (regionLen := regionLen) (creations := creations) (I := I)
                  (w := w) (rest := { fr1 with work := [], pending := some ⟨.define vSzN, #[]⟩ } :: rest)
                  hsrsOk hencLt hcR0_1 hcSrs
                by_cases h256 : 2 ^ 256 ≤ 32 + enc
                · have ⟨ho, _⟩ := hSrs.2 h256; cases ho
                push Not at h256
                obtain ⟨hoSrs, hSrsN⟩ := hSrs.1 h256
                cases hoSrs
                have henv1 := bindVals_one_eq hbv1; subst henv1
                obtain ⟨oAl, hcAl, hbm3⟩ := hbody_call_out hbm2 (by
                  simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                have hoAl := allocationLenU_sound halenUOk h256 hcAl
                subst hoAl
                obtain ⟨env2, hbv2, hbm4⟩ := hbm3
                have henv2 := bindVals_one_eq hbv2; subst henv2
                have hN1 : Steps P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s1 w
                    ⟨(fr1.setVal vSzN (.int (32 + enc : Nat))).succ :: rest⟩ s1 w :=
                  steps_call_body_define (AtStmt.mk hnf hfr0Blk (hStN 1 _ rfl) rfl)
                    hmaSrs hsrsB (by rw [hsz1]; exact hvSzNLt) rfl hSrsN
                let fr2 := (fr1.setVal vSzN (.int (32 + enc : Nat))).succ
                have hfr2R : fr2.roots = fr0.roots := hsetR fr1 vSzN rfl hfr1R
                have hsz2 : fr2.env.size = b.values.size := by rw [succ_setVal_env_size, hsz1]
                have hN2 : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s1 w
                    ⟨(fr2.setVal vSzF (.int (32 + enc : Nat))).succ :: rest⟩ s1 w :=
                  .single (step_define_forward (fr := fr2) (AtStmt.mk hnf hfr0Blk (hStN 2 _ rfl) rfl)
                    (by rw [hfSzV]; exact succ_setVal_env_self (fr := fr1) (by rw [hsz1]; exact hvSzNLt))
                    (by rw [hsz2]; exact hvSzFLt))
                let fr3_raw := (fr2.setVal vSzF (.int (32 + enc : Nat))).succ
                have hfr3R_raw : fr3_raw.roots = fr0.roots := hsetR fr2 vSzF rfl hfr2R
                have hsz3_raw : fr3_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hsz2]
                obtain ⟨fr3, hfr3Eq, h3F, h3B, h3Blk, h3St, h3W, h3Pend, hfr3R, hsz3, h3Env, h3Sess, _, _⟩ :=
                  frame_seal (fr := fr3_raw) (f := gN) (b := b) (blk := b.entry) (st := 3) (rs := fr0.roots) (n := b.values.size)
                    rfl rfl rfl rfl rfl rfl hfr3R_raw hsz3_raw
                have h3_SzF : fr3.env[vSzF]? = some (some (.int (32 + enc : Nat))) := by
                  rw [h3Env]; exact succ_setVal_env_self (fr := fr2) (by rw [hsz2]; exact hvSzFLt)
                have hAlN := allocationLenN_sound (regionLen := regionLen) (creations := creations) (I := I)
                  (s := s1) (w := w) (rest := { fr3 with work := [], pending := some ⟨.define vAlN, #[]⟩ } :: rest)
                  halenNOk h256
                have hN3 : Steps P (specHost regionLen creations) I ⟨fr3 :: rest⟩ s1 w
                    ⟨(fr3.setVal vAlN (.int (32 + enc : Nat))).succ :: rest⟩ s1 w := by
                  obtain ⟨he, hma⟩ := mapM_args_1 (fr := fr3) haAlN h3_SzF
                  subst he
                  exact steps_call_body_define
                    (AtStmt.mk (h3B ▸ hnf) (by rw [h3B, h3Blk, hbEnt]; exact hnb0_) (by rw [h3St]; exact hStN 3 _ rfl) h3W)
                    hma halenB (by rw [hsz3]; exact hvAlNLt) h3Pend hAlN
                let fr4 := (fr3.setVal vAlN (.int (32 + enc : Nat))).succ
                have hfr4R : fr4.roots = fr0.roots := hsetR fr3 vAlN h3B hfr3R
                have hsz4 : fr4.env.size = b.values.size := by rw [succ_setVal_env_size, hsz3]
                obtain ⟨heBN, hmaBN⟩ := mapM_args_1 (fr := fr4) haBN
                  (succ_setVal_env_self (fr := fr3) (by rw [hsz3]; exact hvAlNLt))
                subst heBN
                cases hbm4 with
                | step hs _ _ => simp [stepInst] at hs
                | exit hs => simp [stepInst] at hs
                | ub hs => simp [stepInst] at hs
                | alloca hs _ _ _ _ _ => cases hs
                | objAlloc hs _ _ _ _ _ => cases hs
                | malloc hs _ _ _ _ _ _ _ => cases hs
                | exhausted hs _ _ _ => cases hs
                | callHalt hs ha hcMb =>
                  cases hs; simp [evalOp] at ha; subst ha
                  have hMb := memBufferNewN_sound (regionLen := regionLen) (creations := creations) (I := I)
                    (rest := { fr4 with work := [], pending := some ⟨.define vBN, #[]⟩ } :: rest)
                    hmbNewOk hmbNewP65 hrel1 h256 hbud hcMb
                  refine ⟨fun h64 => ?_, fun hge => ⟨fun _ => ?_, fun h256' => absurd h256 (by omega)⟩⟩
                  · obtain ⟨_, _, _, _, _, ho, _⟩ := hMb.1 h64; cases ho
                  · obtain ⟨ho, hEx⟩ := hMb.2 hge
                    cases ho
                    refine ⟨hres1, ?_⟩
                    obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exits
                      (AtStmt.mk (h3B ▸ hnf) (by show fr3.body.blocks[fr3.block]? = _; rw [h3B, h3Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr3.stmt + 1]? = _; rw [h3St]; exact hStN 4 _ rfl) rfl)
                      hmaBN hmbNewB hEx
                    have hN2' : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s1 w ⟨fr3 :: rest⟩ s1 w := by rw [hfr3Eq]; exact hN2
                    exact .inr ⟨fr0, s1, w, m, sm, wm, hEnt, (hN0.trans (hN1.trans (hN2'.trans hN3))).trans hstEx, hExit⟩
                | call hs ha hcMb hbv3 hbm5 =>
                  cases hs; simp [evalOp] at ha; subst ha
                  have hMb := memBufferNewN_sound (regionLen := regionLen) (creations := creations) (I := I)
                    (rest := { fr4 with work := [], pending := some ⟨.define vBN, #[]⟩ } :: rest)
                    hmbNewOk hmbNewP65 hrel1 h256 hbud hcMb
                  refine ⟨fun h64 => ?_, fun hge => ⟨fun _ => ?_, fun h256' => absurd h256 (by omega)⟩⟩
                  swap
                  · obtain ⟨ho, _⟩ := hMb.2 hge; cases ho
                  obtain ⟨bDst, dst, w1, st1, G1, hoMb, hdstGe, hdstIn, hdstBlk, hdstLen, hst1Req, hG1Sp,
                    hG1Objs, hG1Frz, hst1Blks, hG1le, hrel2, hdstWr, hMbN⟩ := hMb.1 h64
                  injection hoMb with hvMb hstMb
                  rw [hvMb] at hbv3
                  rw [hstMb] at hbm5
                  subst hdstBlk
                  have henv3 := bindVals_one_eq hbv3; subst henv3
                  have hN4 : Steps P (specHost regionLen creations) I ⟨fr4 :: rest⟩ s1 w
                      ⟨(fr4.setVal vBN (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])).succ :: rest⟩ s1 w1 :=
                    steps_call_body_define
                      (AtStmt.mk (h3B ▸ hnf) (by show fr3.body.blocks[fr3.block]? = _; rw [h3B, h3Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr3.stmt + 1]? = _; rw [h3St]; exact hStN 4 _ rfl) rfl)
                      hmaBN hmbNewB (by rw [hsz4]; exact hvBNLt) h3Pend hMbN
                  let fr5 := (fr4.setVal vBN (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])).succ
                  have hfr5R : fr5.roots = fr0.roots := hsetR fr4 vBN h3B hfr4R
                  have hsz5 : fr5.env.size = b.values.size := by rw [succ_setVal_env_size, hsz4]
                  have hN5 : Steps P (specHost regionLen creations) I ⟨fr5 :: rest⟩ s1 w1
                      ⟨(fr5.setVal vBF (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])).succ :: rest⟩ s1 w1 :=
                    .single (step_define_forward (fr := fr5)
                      (AtStmt.mk (h3B ▸ hnf) (by show fr3.body.blocks[fr3.block]? = _; rw [h3B, h3Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr3.stmt + 1 + 1]? = _; rw [h3St]; exact hStN 5 _ rfl) rfl)
                      (by rw [hfBV]; exact succ_setVal_env_self (fr := fr4) (by rw [hsz4]; exact hvBNLt))
                      (by rw [hsz5]; exact hvBFLt))
                  let fr6_raw := (fr5.setVal vBF (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])).succ
                  have hfr6R_raw : fr6_raw.roots = fr0.roots := hsetR fr5 vBF h3B hfr5R
                  have hsz6_raw : fr6_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hsz5]
                  obtain ⟨fr6, hfr6Eq, h6F, h6B, h6Blk, h6St, h6W, h6Pend, hfr6R, hsz6, h6Env, h6Sess, _, _⟩ :=
                    frame_seal (fr := fr6_raw) (f := gN) (b := b) (blk := b.entry) (st := 6) (rs := fr0.roots) (n := b.values.size)
                      h3F h3B h3Blk (by show fr3.stmt + 1 + 1 + 1 = 6; omega) rfl h3Pend hfr6R_raw hsz6_raw
                  have h6_SzF : fr6.env[vSzF]? = some (some (.int (32 + enc : Nat))) := by
                    rw [h6Env, succ_setVal_env_ne hvBFSz, succ_setVal_env_ne hvBNSz, succ_setVal_env_ne hvAlNSz]; exact h3_SzF
                  have h6_BN : fr6.env[vBN]? = some (some (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])) := by
                    rw [h6Env, succ_setVal_env_ne hvBFBN]; exact succ_setVal_env_self (fr := fr4) (by rw [hsz4]; exact hvBNLt)
                  have h6_BF : fr6.env[vBF]? = some (some (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])) := by
                    rw [h6Env]; exact succ_setVal_env_self (fr := fr5) (by rw [hsz5]; exact hvBFLt)
                  let s2 : InterpState :=
                    { s1 with cells := s1.cells.set! cR1 (some (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])) }
                  have hs2_lt : cR1 < s1.cells.size := by simp [s1, cR1]
                  have hs2_eq : ∀ id < s.cells.size, s2.cells[id]? = s.cells[id]? := by
                    intro id hid; have hne : cR1 ≠ id := by simp [cR1]; omega
                    show (s1.cells.set! cR1 _)[id]? = s.cells[id]?
                    rw [getElem?_set!_of_ne hne]; exact hs1_eq id hid
                  have hs2_cR0 : s2.cells[cR0]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])) := by
                    have hne : cR1 ≠ cR0 := by simp [cR0, cR1]
                    show (s1.cells.set! cR1 _)[cR0]? = _
                    rw [getElem?_set!_of_ne hne]; exact hcR0_1
                  have hs2_cR1 : s2.cells[cR1]? = some (some (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])) := by
                    exact getElem?_set!_self hs2_lt
                  have hN6 : Steps P (specHost regionLen creations) I ⟨fr6 :: rest⟩ s1 w1 ⟨fr6.succ :: rest⟩ s2 w1 := by
                    obtain ⟨pb, pth, pty⟩ := plR1; simp only at hplR1B hplR1P; subst hplR1B
                    have hpth : pth = #[] := Array.isEmpty_iff.mp hplR1P; subst hpth
                    exact steps_store_rootK
                      (AtStmt.mk (h6B ▸ hnf) (by rw [h6B, h6Blk, hbEnt]; exact hnb0_) (by rw [h6St]; exact hStN 6 _ rfl) h6W)
                      (h6B.symm ▸ hR1At) (by rw [hfr6R]; exact hfr0_r1) (by rw [hsvBV]; exact h6_BF) hs2_lt
                  let fr7 := fr6.succ
                  have hsz7 : fr7.env.size = b.values.size := hsz6
                  have hN7 : Steps P (specHost regionLen creations) I ⟨fr7 :: rest⟩ s2 w1 ⟨fr7.succ :: rest⟩ s2 w1 := by
                    have hviBN : b.values[vBN]? = some b.values[vBN] := Array.getElem?_eq_getElem hvBNLt
                    exact steps_drop_noop_value
                      (AtStmt.mk (h6B ▸ hnf) (by show fr6.body.blocks[fr6.block]? = _; rw [h6B, h6Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr6.stmt + 1]? = _; rw [h6St]; exact hStN 7 _ rfl) rfl)
                      (by rw [hvd1Eq]; exact h6_BN)
                      (by rw [hvd1Eq]; show Option.map (·.ty) fr6.body.values[vBN]? = _; rw [h6B, hviBN]; rfl)
                      (by show isNoopDrop fr6.body sidD1 = true; rw [h6B]; exact hDrop1Ok)
                  let fr8 := fr7.succ
                  have hsz8 : fr8.env.size = b.values.size := hsz7
                  have hN8 : Steps P (specHost regionLen creations) I ⟨fr8 :: rest⟩ s2 w1
                      ⟨(fr8.setVal vM1 (.ref (.cell cR1 []))).succ :: rest⟩ s2 w1 := by
                    obtain ⟨pb, pth, pty⟩ := plR1'; simp only at hplR1'B hplR1'P; subst hplR1'B
                    have hpth : pth = #[] := Array.isEmpty_iff.mp hplR1'P; subst hpth
                    exact steps_makeView_rootK
                      (AtStmt.mk (h6B ▸ hnf) (by show fr6.body.blocks[fr6.block]? = _; rw [h6B, h6Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr6.stmt + 1 + 1]? = _; rw [h6St]; exact hStN 8 _ rfl) rfl)
                      (h6B.symm ▸ hR1At) (by show fr6.roots[1]? = _; rw [hfr6R]; exact hfr0_r1)
                      (by rw [hsz8]; exact hvM1Lt)
                  let fr9_raw := (fr8.setVal vM1 (.ref (.cell cR1 []))).succ
                  have hfr9R_raw : fr9_raw.roots = fr0.roots := hsetR fr8 vM1 h6B hfr6R
                  have hsz9_raw : fr9_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hsz8]
                  obtain ⟨fr9, hfr9Eq, h9F, h9B, h9Blk, h9St, h9W, h9Pend, hfr9R, hsz9, h9Env, h9Sess, _, _⟩ :=
                    frame_seal (fr := fr9_raw) (f := gN) (b := b) (blk := b.entry) (st := 9) (rs := fr0.roots) (n := b.values.size)
                      h6F h6B h6Blk (by show fr6.stmt + 1 + 1 + 1 = 9; omega) rfl h6Pend hfr9R_raw hsz9_raw
                  have h9_SzF : fr9.env[vSzF]? = some (some (.int (32 + enc : Nat))) := by
                    rw [h9Env, succ_setVal_env_ne hvM1Sz]; exact h6_SzF
                  have h9_M1 : fr9.env[vM1]? = some (some (.ref (.cell cR1 []))) := by
                    rw [h9Env]; exact succ_setVal_env_self (fr := fr8) (by rw [hsz8]; exact hvM1Lt)
                  obtain ⟨oPtr, hcPtr, hbm6⟩ := hbody_call_out hbm5 (by
                    simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                  obtain ⟨hmbPtr, capTyP, styP, ciP, siP, sfP, fiP, htyP, hciP, hckP, hsiP, hskP, hsfP⟩ := memBufferPtrOk_spec hmbPtrOk
                  have hoPtr := (memBufPtr_sound (regionLen := regionLen) (creations := creations) (I := I)
                    (w := w1) (rest := []) hmbPtr hs2_cR1 htyP hciP hckP hsiP hskP hsfP hcPtr).1
                  have hPtrN := fun r' => (memBufPtr_sound (regionLen := regionLen) (creations := creations) (I := I)
                    (w := w1) (rest := r') hmbPtr hs2_cR1 htyP hciP hckP hsiP hskP hsfP hcPtr).2
                  subst hoPtr
                  obtain ⟨env4, hbv4, hbm7⟩ := hbm6
                  have henv4 := bindVals_one_eq hbv4; subst henv4
                  have hN9 : Steps P (specHost regionLen creations) I ⟨fr9 :: rest⟩ s2 w1
                      ⟨(fr9.setVal vPN (.ptr dst.addr)).succ :: rest⟩ s2 w1 := by
                    obtain ⟨he, hma⟩ := mapM_args_1 (fr := fr9) haPN h9_M1
                    subst he
                    exact steps_call_body_define
                      (AtStmt.mk (h9B ▸ hnf) (by rw [h9B, h9Blk, hbEnt]; exact hnb0_) (by rw [h9St]; exact hStN 9 _ rfl) h9W)
                      hma hmbPtrB (by rw [hsz9]; exact hvPNLt) h9Pend (hPtrN _)
                  let fr10 := (fr9.setVal vPN (.ptr dst.addr)).succ
                  have hfr10R : fr10.roots = fr0.roots := hsetR fr9 vPN h9B hfr9R
                  have hsz10 : fr10.env.size = b.values.size := by rw [succ_setVal_env_size, hsz9]
                  obtain ⟨oFrm, hcFrm, hbm8⟩ := hbody_call_out hbm7 (by
                    simp only [List.mapM_cons, List.mapM_nil, evalOp,
                      env_get_ne hne_BufSz, env_get_ne hne_AlSz, env_get_ne hne_PtrSz,
                      Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                  have hoFrm := (abiFrameFromRawParts_sound (regionLen := regionLen)
                    (creations := creations) (I := I) (addrN := dst.addr) (s := s2) (w := w1) (rest := []) hfrpOk hcFrm).1
                  have hFrmN := fun r' => (abiFrameFromRawParts_sound (regionLen := regionLen)
                    (creations := creations) (I := I) (addrN := dst.addr) (s := s2) (w := w1) (rest := r') hfrpOk hcFrm).2
                  subst hoFrm
                  obtain ⟨env5, hbv5, hbm9⟩ := hbm8
                  have henv5 := bindVals_one_eq hbv5; subst henv5
                  have hN10 : Steps P (specHost regionLen creations) I ⟨fr10 :: rest⟩ s2 w1
                      ⟨(fr10.setVal vFN (.agg #[.ptr dst.addr, .int (32 + enc)])).succ :: rest⟩ s2 w1 := by
                    obtain ⟨he, hma⟩ := mapM_args_2 (fr := fr10) haFN
                      (succ_setVal_env_self (fr := fr9) (by rw [hsz9]; exact hvPNLt))
                      (by rw [succ_setVal_env_ne hvPNSz]; exact h9_SzF)
                    subst he
                    exact steps_call_body_define
                      (AtStmt.mk (h9B ▸ hnf) (by show fr9.body.blocks[fr9.block]? = _; rw [h9B, h9Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr9.stmt + 1]? = _; rw [h9St]; exact hStN 10 _ rfl) rfl)
                      hma hfrpB (by rw [hsz10]; exact hvFNLt) h9Pend (hFrmN _)
                  let fr11 := (fr10.setVal vFN (.agg #[.ptr dst.addr, .int (32 + enc)])).succ
                  have hfr11R : fr11.roots = fr0.roots := hsetR fr10 vFN h9B hfr10R
                  have hsz11 : fr11.env.size = b.values.size := by rw [succ_setVal_env_size, hsz10]
                  have hN11 : Steps P (specHost regionLen creations) I ⟨fr11 :: rest⟩ s2 w1
                      ⟨(fr11.setVal vFF (.agg #[.ptr dst.addr, .int (32 + enc)])).succ :: rest⟩ s2 w1 :=
                    .single (step_define_forward (fr := fr11)
                      (AtStmt.mk (h9B ▸ hnf) (by show fr9.body.blocks[fr9.block]? = _; rw [h9B, h9Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr9.stmt + 1 + 1]? = _; rw [h9St]; exact hStN 11 _ rfl) rfl)
                      (by rw [hfFV]; exact succ_setVal_env_self (fr := fr10) (by rw [hsz10]; exact hvFNLt))
                      (by rw [hsz11]; exact hvFFLt))
                  let fr12_raw := (fr11.setVal vFF (.agg #[.ptr dst.addr, .int (32 + enc)])).succ
                  have hfr12R_raw : fr12_raw.roots = fr0.roots := hsetR fr11 vFF h9B hfr11R
                  have hsz12_raw : fr12_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hsz11]
                  obtain ⟨fr12, hfr12Eq, h12F, h12B, h12Blk, h12St, h12W, h12Pend, hfr12R, hsz12, h12Env, h12Sess, _, _⟩ :=
                    frame_seal (fr := fr12_raw) (f := gN) (b := b) (blk := b.entry) (st := 12) (rs := fr0.roots) (n := b.values.size)
                      h9F h9B h9Blk (by show fr9.stmt + 1 + 1 + 1 = 12; omega) rfl h9Pend hfr12R_raw hsz12_raw
                  have h12_FF : fr12.env[vFF]? = some (some (.agg #[.ptr dst.addr, .int (32 + enc)])) := by
                    rw [h12Env]; exact succ_setVal_env_self (fr := fr11) (by rw [hsz11]; exact hvFFLt)
                  let s3 : InterpState :=
                    { s2 with cells := s2.cells.set! cR2 (some (.agg #[.ptr dst.addr, .int (32 + enc)])) }
                  have hs3_lt : cR2 < s2.cells.size := by simp [s2, s1, cR2]
                  have hs3_eq : ∀ id < s.cells.size, s3.cells[id]? = s.cells[id]? := by
                    intro id hid; have hne : cR2 ≠ id := by simp [cR2]; omega
                    show (s2.cells.set! cR2 _)[id]? = s.cells[id]?
                    rw [getElem?_set!_of_ne hne]; exact hs2_eq id hid
                  have hs3_cR0 : s3.cells[cR0]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])) := by
                    have hne : cR2 ≠ cR0 := by simp [cR0, cR2]
                    show (s2.cells.set! cR2 _)[cR0]? = _
                    rw [getElem?_set!_of_ne hne]; exact hs2_cR0
                  have hs3_cR1 : s3.cells[cR1]? = some (some (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])) := by
                    have hne : cR2 ≠ cR1 := by simp [cR1, cR2]
                    show (s2.cells.set! cR2 _)[cR1]? = _
                    rw [getElem?_set!_of_ne hne]; exact hs2_cR1
                  have hs3_cR2 : s3.cells[cR2]? = some (some (.agg #[.ptr dst.addr, .int (32 + enc)])) := by
                    exact getElem?_set!_self hs3_lt
                  have hN12 : Steps P (specHost regionLen creations) I ⟨fr12 :: rest⟩ s2 w1 ⟨fr12.succ :: rest⟩ s3 w1 := by
                    obtain ⟨pb, pth, pty⟩ := plR2; simp only at hplR2B hplR2P; subst hplR2B
                    have hpth : pth = #[] := Array.isEmpty_iff.mp hplR2P; subst hpth
                    exact steps_store_rootK
                      (AtStmt.mk (h12B ▸ hnf) (by rw [h12B, h12Blk, hbEnt]; exact hnb0_) (by rw [h12St]; exact hStN 12 _ rfl) h12W)
                      (h12B.symm ▸ hR2At) (by rw [hfr12R]; exact hfr0_r2) (by rw [hsvFV]; exact h12_FF) hs3_lt
                  let fr13 := fr12.succ
                  have hsz13 : fr13.env.size = b.values.size := hsz12
                  have hN13 := step_define_constInt (P := P) (host := specHost regionLen creations) (I := I)
                    (fr := fr13) (rest := rest) (s := s3) (w := w1)
                    (AtStmt.mk (h12B ▸ hnf) (by show fr12.body.blocks[fr12.block]? = _; rw [h12B, h12Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr12.stmt + 1]? = _; rw [h12St]; exact hStN 13 _ rfl) rfl)
                    (by decide : 0 < 2 ^ 256) (sconstInt?_to_is hcZ) (by rw [hsz13]; exact hvZLt)
                  let fr14 := (fr13.setVal vZ (.int 0)).succ
                  have hfr14R : fr14.roots = fr0.roots := hsetR fr13 vZ h12B hfr12R
                  have hsz14 : fr14.env.size = b.values.size := by rw [succ_setVal_env_size, hsz13]
                  have hHsN := abiSingleRootHeadSize32N_sound (regionLen := regionLen) (creations := creations) (I := I)
                    (s := s3) (w := w1) (rest := { fr14 with work := [], pending := some ⟨.define vHs, #[]⟩ } :: rest) hhsOk
                  have hN14 : Steps P (specHost regionLen creations) I ⟨fr14 :: rest⟩ s3 w1
                      ⟨(fr14.setVal vHs (.int 32)).succ :: rest⟩ s3 w1 := by
                    have ha0 : aHs = #[] := Array.isEmpty_iff.mp haHs
                    have he0 : eHs = #[] := Array.isEmpty_iff.mp heHs
                    subst ha0 he0
                    exact steps_call_body_define
                      (AtStmt.mk (h12B ▸ hnf) (by show fr12.body.blocks[fr12.block]? = _; rw [h12B, h12Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr12.stmt + 1 + 1]? = _; rw [h12St]; exact hStN 14 _ rfl) rfl)
                      (by simp) hhsB (by rw [hsz14]; exact hvHsLt) h12Pend hHsN
                  let fr15_raw := (fr14.setVal vHs (.int 32)).succ
                  have hfr15R_raw : fr15_raw.roots = fr0.roots := hsetR fr14 vHs h12B hfr14R
                  have hsz15_raw : fr15_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hsz14]
                  obtain ⟨fr15, hfr15Eq, h15F, h15B, h15Blk, h15St, h15W, h15Pend, hfr15R, hsz15, h15Env, h15Sess, _, _⟩ :=
                    frame_seal (fr := fr15_raw) (f := gN) (b := b) (blk := b.entry) (st := 15) (rs := fr0.roots) (n := b.values.size)
                      h12F h12B h12Blk (by show fr12.stmt + 1 + 1 + 1 = 15; omega) rfl h12Pend hfr15R_raw hsz15_raw
                  have h15_Z : fr15.env[vZ]? = some (some (.int 0)) := by
                    rw [h15Env, succ_setVal_env_ne hvHsZ]; exact succ_setVal_env_self (fr := fr13) (by rw [hsz13]; exact hvZLt)
                  have h15_Hs : fr15.env[vHs]? = some (some (.int 32)) := by
                    rw [h15Env]; exact succ_setVal_env_self (fr := fr14) (by rw [hsz14]; exact hvHsLt)
                  have hN15 : Steps P (specHost regionLen creations) I ⟨fr15 :: rest⟩ s3 w1
                      ⟨(fr15.setVal vM2 (.ref (.cell cR2 []))).succ :: rest⟩ s3 w1 := by
                    obtain ⟨pb, pth, pty⟩ := plR2'; simp only at hplR2'B hplR2'P; subst hplR2'B
                    have hpth : pth = #[] := Array.isEmpty_iff.mp hplR2'P; subst hpth
                    exact steps_makeView_rootK
                      (AtStmt.mk (h15B ▸ hnf) (by rw [h15B, h15Blk, hbEnt]; exact hnb0_) (by rw [h15St]; exact hStN 15 _ rfl) h15W)
                      (h15B.symm ▸ hR2At) (by rw [hfr15R]; exact hfr0_r2)
                      (by rw [hsz15]; exact hvM2Lt)
                  let fr16 := (fr15.setVal vM2 (.ref (.cell cR2 []))).succ
                  have hfr16R : fr16.roots = fr0.roots := hsetR fr15 vM2 h15B hfr15R
                  have hsz16 : fr16.env.size = b.values.size := by rw [succ_setVal_env_size, hsz15]
                  obtain ⟨oTl, hcTl, hbm10⟩ := hbody_call_out hbm9 (by
                    simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                  have hdstMem := hrel2.heap.memLt
                  have hdstFitW := (hrel2.heap.inMem dst hdstIn).2
                  have hU256Sz : UInt256.size = 2 ^ 256 := rfl
                  have hoTl := (abiFrameTail_sound (regionLen := regionLen)
                    (creations := creations) (I := I) (b := dst.block) (baseOff := 0) (flen := 32 + enc) (off := 32)
                    (w := w1) (rest := []) htailOk (by omega) h256 (by omega) (by omega) hs3_cR2 hcTl).1
                  have hTlN := fun r' => (abiFrameTail_sound (regionLen := regionLen)
                    (creations := creations) (I := I) (b := dst.block) (baseOff := 0) (flen := 32 + enc) (off := 32)
                    (w := w1) (rest := r') htailOk (by omega) h256 (by omega) (by omega) hs3_cR2 hcTl).2
                  have h32sub : 32 + enc - 32 = enc := by omega
                  simp only [Nat.zero_add, h32sub] at hoTl hTlN
                  subst hoTl
                  obtain ⟨env6, hbv6, hbm11⟩ := hbm10
                  have henv6 := bindVals_one_eq hbv6; subst henv6
                  have hN16 : Steps P (specHost regionLen creations) I ⟨fr16 :: rest⟩ s3 w1
                      ⟨(fr16.setVal vTlN (.agg #[.ptr (dst.addr + 32), .int enc])).succ :: rest⟩ s3 w1 := by
                    obtain ⟨he, hma⟩ := mapM_args_2 (fr := fr16) haTl
                      (succ_setVal_env_self (fr := fr15) (by rw [hsz15]; exact hvM2Lt))
                      (by rw [succ_setVal_env_ne hvM2Hs]; exact h15_Hs)
                    subst he
                    exact steps_call_body_define
                      (AtStmt.mk (h15B ▸ hnf) (by show fr15.body.blocks[fr15.block]? = _; rw [h15B, h15Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr15.stmt + 1]? = _; rw [h15St]; exact hStN 16 _ rfl) rfl)
                      hma htailB (by rw [hsz16]; exact hvTlNLt) h15Pend (hTlN _)
                  let fr17 := (fr16.setVal vTlN (.agg #[.ptr (dst.addr + 32), .int enc])).succ
                  have hfr17R : fr17.roots = fr0.roots := hsetR fr16 vTlN h15B hfr16R
                  have hsz17 : fr17.env.size = b.values.size := by rw [succ_setVal_env_size, hsz16]
                  have hN17 : Steps P (specHost regionLen creations) I ⟨fr17 :: rest⟩ s3 w1
                      ⟨(fr17.setVal vM0' (.ref (.cell cR0 []))).succ :: rest⟩ s3 w1 := by
                    obtain ⟨pb, pth, pty⟩ := plR0'; simp only at hplR0'B hplR0'P; subst hplR0'B
                    have hpth : pth = #[] := Array.isEmpty_iff.mp hplR0'P; subst hpth
                    exact steps_makeView_rootK
                      (AtStmt.mk (h15B ▸ hnf) (by show fr15.body.blocks[fr15.block]? = _; rw [h15B, h15Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr15.stmt + 1 + 1]? = _; rw [h15St]; exact hStN 17 _ rfl) rfl)
                      (h15B.symm ▸ hR0At) (by rw [hfr17R]; exact hfr0_r0)
                      (by rw [hsz17]; exact hvM0'Lt)
                  let fr18_raw := (fr17.setVal vM0' (.ref (.cell cR0 []))).succ
                  have hfr18R_raw : fr18_raw.roots = fr0.roots := hsetR fr17 vM0' h15B hfr17R
                  have hsz18_raw : fr18_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hsz17]
                  obtain ⟨fr18, hfr18Eq, h18F, h18B, h18Blk, h18St, h18W, h18Pend, hfr18R, hsz18, h18Env, h18Sess, _, _⟩ :=
                    frame_seal (fr := fr18_raw) (f := gN) (b := b) (blk := b.entry) (st := 18) (rs := fr0.roots) (n := b.values.size)
                      h15F h15B h15Blk (by show fr15.stmt + 1 + 1 + 1 = 18; omega) rfl h15Pend hfr18R_raw hsz18_raw
                  have h18_Z : fr18.env[vZ]? = some (some (.int 0)) := by
                    rw [h18Env, succ_setVal_env_ne hvM0'Z, succ_setVal_env_ne hvTlNZ, succ_setVal_env_ne hvM2Z]; exact h15_Z
                  have h18_Tl : fr18.env[vTlN]? = some (some (.agg #[.ptr (dst.addr + 32), .int enc])) := by
                    rw [h18Env, succ_setVal_env_ne hvM0'Tl]; exact succ_setVal_env_self (fr := fr16) (by rw [hsz16]; exact hvTlNLt)
                  have h18_M0' : fr18.env[vM0']? = some (some (.ref (.cell cR0 []))) := by
                    rw [h18Env]; exact succ_setVal_env_self (fr := fr17) (by rw [hsz17]; exact hvM0'Lt)
                  have hN18 : Steps P (specHost regionLen creations) I ⟨fr18 :: rest⟩ s3 w1
                      ⟨(fr18.setVal vM2' (.ref (.cell cR2 []))).succ :: rest⟩ s3 w1 := by
                    obtain ⟨pb, pth, pty⟩ := plR2''; simp only at hplR2''B hplR2''P; subst hplR2''B
                    have hpth : pth = #[] := Array.isEmpty_iff.mp hplR2''P; subst hpth
                    exact steps_makeView_rootK
                      (AtStmt.mk (h18B ▸ hnf) (by rw [h18B, h18Blk, hbEnt]; exact hnb0_) (by rw [h18St]; exact hStN 18 _ rfl) h18W)
                      (h18B.symm ▸ hR2At) (by rw [hfr18R]; exact hfr0_r2)
                      (by rw [hsz18]; exact hvM2'Lt)
                  let fr19 := (fr18.setVal vM2' (.ref (.cell cR2 []))).succ
                  have hfr19R : fr19.roots = fr0.roots := hsetR fr18 vM2' h18B hfr18R
                  have hsz19 : fr19.env.size = b.values.size := by rw [succ_setVal_env_size, hsz18]
                  obtain ⟨oEf, hcEf, hbm12⟩ := hbody_call_out hbm11 (by
                    simp only [List.mapM_cons, List.mapM_nil, evalOp,
                      env_get_ne hne_TailStr, env_get_ne hne_FrmStr, env_get_ne hne_PtrStr,
                      env_get_ne hne_BufStr, env_get_ne hne_AlStr, env_get_ne hne_SzStr,
                      env_get_ne hne_TailFrm,
                      Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
                  have hrel2_s3 : StRel G1 s3 w1 st1 :=
                    hrel2.cellsAgree fun e he => by
                      have he0 : e ∈ G.objs := hG1Objs ▸ he
                      obtain ⟨_, hx, -⟩ := hrel.objs.cell e he0
                      have hlt : e.cell < s.cells.size := (Array.getElem?_eq_some_iff.mp hx).1
                      rw [hs3_eq e.cell hlt, hs1_eq e.cell hlt]
                  have hsrcIn1 : src ∈ G1.heap := hG1le.2.1 src hsrc
                  have hsrcWr1 : ∀ j < enc, Written G1 src.block (srcOff + j) := fun j hj =>
                    let ⟨lo, hi, hm, h1, h2⟩ := hsrcWr j hj
                    ⟨lo, hi, hG1le.2.2.1 _ hm, h1, h2⟩
                  have hs3_cR2' : s3.cells[cR2]? = some (some (.agg #[.ptr (dst.addr + 0), .int (32 + enc)])) := by
                    simpa using hs3_cR2
                  obtain ⟨G2, s4, w2, st2, hoEf, hst2Req, hst2Blks, hG2le, hG2Heap, hG2Objs, hG2Frz, hG2Sp, _,
                    hs4_sz, hs4_eq, hrel3, hEfN⟩ :=
                    encodeFieldDyn_sound (regionLen := regionLen) (creations := creations) (I := I)
                      (frmBase := 0) (flen := 32 + enc) (off := 0) (tailBase := 32) (tlen := enc)
                      (rest := { fr19 with work := [], pending := some ⟨.define vEfN, #[]⟩ } :: rest)
                      hefOk hrel2_s3 hdstIn hsrcIn1 h256 (by omega) (by omega) (by omega)
                      (Nat.le_refl enc) (by omega) (by omega) (by omega) hsFit hsrcWr1 hsrcOffLt
                      hs3_cR0 hs3_cR2' hcEf
                  subst hoEf
                  obtain ⟨env7, hbv7, hbm13⟩ := hbm12
                  have henv7 := bindVals_one_eq hbv7; subst henv7
                  have hbo1 := hbody_nil_eq hbm13; subst hbo1
                  have hoU : o = .ret [.agg [.ptr dst.block 0, .int 256 (32 + enc), .int 256 (32 + enc)]] st2 := by
                    rcases hres1 with ⟨_, ht, _⟩ | ⟨vals, ht, hret⟩ | ⟨_, ht, _⟩
                    · rw [hb1T] at ht
                      simp only [stepTerm, evalOp, List.mapM_cons, List.mapM_nil, env_get_ne hne_DiscBuf,
                        env_get_ne hne_TailBuf, env_get_ne hne_FrmBuf, env_get_ne hne_PtrBuf,
                        Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure] at ht
                      cases ht
                    · rw [hb1T] at ht
                      simp only [stepTerm, evalOp, List.mapM_cons, List.mapM_nil, env_get_ne hne_DiscBuf,
                        env_get_ne hne_TailBuf, env_get_ne hne_FrmBuf, env_get_ne hne_PtrBuf,
                        Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure] at ht
                      cases ht; exact hret
                    · rw [hb1T] at ht
                      simp only [stepTerm, evalOp, List.mapM_cons, List.mapM_nil, env_get_ne hne_DiscBuf,
                        env_get_ne hne_TailBuf, env_get_ne hne_FrmBuf, env_get_ne hne_PtrBuf,
                        Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure] at ht
                      cases ht
                  have hN19 : Steps P (specHost regionLen creations) I ⟨fr19 :: rest⟩ s3 w1
                      ⟨(fr19.setVal vEfN (.agg #[.ptr (dst.addr + 32 + enc), .int (enc - enc : Nat)])).succ :: rest⟩ s4 w2 := by
                    obtain ⟨he, hma⟩ := mapM_args_4 (fr := fr19) haEf
                      (by rw [succ_setVal_env_ne hvM2'M0]; exact h18_M0')
                      (succ_setVal_env_self (fr := fr18) (by rw [hsz18]; exact hvM2'Lt))
                      (by rw [succ_setVal_env_ne hvM2'Z]; exact h18_Z)
                      (by rw [succ_setVal_env_ne hvM2'Tl]; exact h18_Tl)
                    subst he
                    exact steps_call_body_define
                      (AtStmt.mk (h18B ▸ hnf) (by show fr18.body.blocks[fr18.block]? = _; rw [h18B, h18Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr18.stmt + 1]? = _; rw [h18St]; exact hStN 19 _ rfl) rfl)
                      hma hefB (by rw [hsz19]; exact hvEfNLt) h18Pend hEfN
                  let fr20 := (fr19.setVal vEfN (.agg #[.ptr (dst.addr + 32 + enc), .int (enc - enc : Nat)])).succ
                  have hfr20R : fr20.roots = fr0.roots := hsetR fr19 vEfN h18B hfr19R
                  have hsz20 : fr20.env.size = b.values.size := by rw [succ_setVal_env_size, hsz19]
                  have hs4_cR0 : s4.cells[cR0]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])) := by
                    rw [hs4_eq cR0 (by simp [s3, s2, s1, cR0]; omega)]; exact hs3_cR0
                  have hs4_cR1 : s4.cells[cR1]? = some (some (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])) := by
                    rw [hs4_eq cR1 (by simp [s3, s2, s1, cR1])]; exact hs3_cR1
                  have hN20 : Steps P (specHost regionLen creations) I ⟨fr20 :: rest⟩ s4 w2 ⟨fr20.succ :: rest⟩ s4 w2 := by
                    rcases Bool.or_eq_true_iff.mp hDrop2Ok with hnoop2 | hcall2
                    · exact steps_drop_noop_place
                        (AtStmt.mk (h18B ▸ hnf) (by show fr18.body.blocks[fr18.block]? = _; rw [h18B, h18Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr18.stmt + 1 + 1]? = _; rw [h18St]; exact hStN 20 _ rfl) rfl) (h18B.symm ▸ hnoop2)
                    · simp only [Bool.and_eq_true] at hcall2
                      obtain ⟨hdrS, htiDrop⟩ := hcall2
                      cases htiD : P.types[plDrop.ty]? with
                      | none => simp [htiD] at htiDrop
                      | some tiD =>
                        rw [htiD] at htiDrop; simp only [Bool.and_eq_true] at htiDrop
                        obtain ⟨⟨_, hglue⟩, himplOk⟩ := htiDrop
                        cases himpl : tiD.dropImpl with
                        | none => simp [himpl] at himplOk
                        | some gDrop =>
                          rw [himpl] at himplOk
                          obtain ⟨pb, pth, pty⟩ := plDrop
                          simp only at hplDropB hplDropP htiD himplOk; subst hplDropB
                          have hpth : pth = #[] := Array.isEmpty_iff.mp hplDropP; subst hpth
                          have hfr20_r0 : fr20.roots[0]? = some (some (.cell cR0 [])) := by
                            rw [hfr20R]; exact hfr0_r0
                          cases hfnG : P.funcs[gN]? with
                          | none => simp [hfnG] at hdimpl
                          | some fnG =>
                            cases hfkG : fnG.kind with
                            | intrinsic _ _ _ _ => simp [hfnG, hfkG] at hdimpl
                            | body owG prG diG rsG bG =>
                              cases diG with
                              | true => simp [hfnG, hfkG] at hdimpl
                              | false =>
                                exact steps_drop_root_call_gen (regionLen := regionLen) (creations := creations) (I := I)
                                  (hat := AtStmt.mk (h18B ▸ hnf) (by show fr18.body.blocks[fr18.block]? = _; rw [h18B, h18Blk, hbEnt]; exact hnb0_) (by show nb0.statements[fr18.stmt + 1 + 1]? = _; rw [h18St]; exact hStN 20 _ rfl) rfl)
                                  (hfn := h18F.symm ▸ hfnG) (hfk := hfkG) (hd := h18B.symm ▸ hdrS) (hrt := h18B.symm ▸ hR0At) (hrc := hfr20_r0)
                                  (hti := htiD) (hglue := hglue) (himpl := himpl) (hcell := hs4_cR0) (hpend := h18Pend)
                                  (hbodyD := dynStringDropImplNOk_body himplOk)
                                  (hdrop := dynStringDropImplN_sound himplOk (fun _ hr => by cases hr))
                  let fr21_raw := fr20.succ
                  have hsz21_raw : fr21_raw.env.size = b.values.size := hsz20
                  obtain ⟨fr21, hfr21Eq, h21F, h21B, h21Blk, h21St, h21W, h21Pend, hfr21R, hsz21, _, h21Sess, _, _⟩ :=
                    frame_seal (fr := fr21_raw) (f := gN) (b := b) (blk := b.entry) (st := 21) (rs := fr0.roots) (n := b.values.size)
                      h18F h18B h18Blk (by show fr18.stmt + 1 + 1 + 1 = 21; omega) rfl h18Pend hfr20R hsz21_raw
                  have hN21 : Steps P (specHost regionLen creations) I ⟨fr21 :: rest⟩ s4 w2
                      ⟨(fr21.setVal vRet (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])).succ :: rest⟩ s4 w2 := by
                    obtain ⟨pb, pth, pty⟩ := plRet; simp only at hplRetB hplRetP; subst hplRetB
                    have hpth : pth = #[] := Array.isEmpty_iff.mp hplRetP; subst hpth
                    exact steps_load_rootK
                      (AtStmt.mk (h21B ▸ hnf) (by rw [h21B, h21Blk, hbEnt]; exact hnb0_) (by rw [h21St]; exact hStN 21 _ rfl) h21W)
                      (h21B.symm ▸ hR1At) (by rw [hfr21R]; exact hfr0_r1) hs4_cR1
                      (by rw [hsz21]; exact hvRetLt)
                  let fr22 := (fr21.setVal vRet (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])).succ
                  have hAtRet : AtReturn fr22 (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)]) := by
                    refine ⟨rfl, ?_, ?_, fun _ => by rw [applyFlags_eq (h21B ▸ hnf) _]; rfl, nb0, some rr, by show fr21.body.blocks[fr21.block]? = _; rw [h21B, h21Blk, hbEnt]; exact hnb0_, ?_, hnb0T, ?_⟩
                    · show fr21.sessions = #[]
                      rw [hfr21Eq]; change fr18.sessions = #[]
                      rw [hfr18Eq]; change fr15.sessions = #[]
                      rw [hfr15Eq]; change fr12.sessions = #[]
                      rw [hfr12Eq]; change fr9.sessions = #[]
                      rw [hfr9Eq]; change fr6.sessions = #[]
                      rw [hfr6Eq]; change fr3.sessions = #[]
                      rw [hfr3Eq]; rfl
                    · show fr21.borrows = #[]
                      rw [hfr21Eq]; change fr18.borrows = #[]
                      rw [hfr18Eq]; change fr15.borrows = #[]
                      rw [hfr15Eq]; change fr12.borrows = #[]
                      rw [hfr12Eq]; change fr9.borrows = #[]
                      rw [hfr9Eq]; change fr6.borrows = #[]
                      rw [hfr6Eq]; change fr3.borrows = #[]
                      rw [hfr3Eq]; rfl
                    · show nb0.statements[fr21.stmt + 1]? = none; rw [h21St, ← Array.getElem?_toList, hnb0St]; rfl
                    · show fr22.env[rr.value]? = _
                      rw [hrrV]
                      exact succ_setVal_env_self (fr := fr21) (by rw [hsz21]; exact hvRetLt)
                  have hN2' : Steps P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s1 w ⟨fr3 :: rest⟩ s1 w := by rw [hfr3Eq]; exact hN2
                  have hN5' : Steps P (specHost regionLen creations) I ⟨fr5 :: rest⟩ s1 w1 ⟨fr6 :: rest⟩ s1 w1 := by rw [hfr6Eq]; exact hN5
                  have hN8' : Steps P (specHost regionLen creations) I ⟨fr8 :: rest⟩ s2 w1 ⟨fr9 :: rest⟩ s2 w1 := by rw [hfr9Eq]; exact hN8
                  have hN11' : Steps P (specHost regionLen creations) I ⟨fr11 :: rest⟩ s2 w1 ⟨fr12 :: rest⟩ s2 w1 := by rw [hfr12Eq]; exact hN11
                  have hN14' : Steps P (specHost regionLen creations) I ⟨fr14 :: rest⟩ s3 w1 ⟨fr15 :: rest⟩ s3 w1 := by rw [hfr15Eq]; exact hN14
                  have hN17' : Steps P (specHost regionLen creations) I ⟨fr17 :: rest⟩ s3 w1 ⟨fr18 :: rest⟩ s3 w1 := by rw [hfr18Eq]; exact hN17
                  have hN20' : Steps P (specHost regionLen creations) I ⟨fr20 :: rest⟩ s4 w2 ⟨fr21 :: rest⟩ s4 w2 := by rw [hfr21Eq]; exact hN20
                  have hStepsA : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr9 :: rest⟩ s2 w1 :=
                    hN0.trans (hN1.trans (hN2'.trans (hN3.trans (hN4.trans (hN5'.trans (hN6.trans (hN7.trans hN8')))))))
                  have hStepsB : Steps P (specHost regionLen creations) I ⟨fr9 :: rest⟩ s2 w1 ⟨fr18 :: rest⟩ s3 w1 :=
                    hN9.trans (hN10.trans (hN11'.trans (hN12.trans (.step hN13 (hN14'.trans (hN15.trans (hN16.trans hN17')))))))
                  have hStepsC : Steps P (specHost regionLen creations) I ⟨fr18 :: rest⟩ s3 w1 ⟨fr22 :: rest⟩ s4 w2 :=
                    hN18.trans (hN19.trans (hN20'.trans hN21))
                  have hAllSteps : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨fr22 :: rest⟩ s4 w2 :=
                    (hStepsA.trans hStepsB).trans hStepsC
                  refine ⟨dst, G2, s4, w2, st2, hoU, hG2Heap ▸ hdstIn, hdstLen,
                    fun j hj => let ⟨lo, hi, hm, h1, h2⟩ := hdstWr j hj; ⟨lo, hi, hG2le.2.2.1 _ hm, h1, h2⟩,
                    by rw [hst2Req, hst1Req], by rw [hG2Sp, hG1Sp],
                    by rw [hG2Objs, hG1Objs], by rw [hG2Frz, hG1Frz],
                    fun k hk => by
                      have hne : k ≠ dst.block := by omega
                      have hk1 : k < st1.blocks.size := by
                        have := hst1Blks k hk
                        cases hstK : st.blocks[k]? with
                        | none => exact absurd hk (by simp [Array.getElem?_eq_none_iff.mp hstK])
                        | some _ => rw [hstK] at this; exact (Array.getElem?_eq_some_iff.mp this).1
                      rw [hst2Blks k hk1 hne, hst1Blks k hk],
                    W.le_trans hG1le hG2le, by simp [s3, s2, s1] at hs4_sz; omega,
                    fun id hid => by rw [hs4_eq id (by simp [s3, s2, s1]; omega)]; exact hs3_eq id hid,
                    hrel3, ⟨fr0, s1, w, fr22, hEnt, hAllSteps, hAtRet⟩⟩

/-! ## Section 4: `encodeReturnAllocDyn_sound` -/

theorem encodeReturnAllocDyn_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {src : HeapEntry} {srcOff len enc : Nat} {rest : List Frame}
    (hok : encodeReturnAllocDynOk P S.module gU gN = true)
    (hrel : StRel G s w st) (hsrc : src ∈ G.heap)
    (hsFit : srcOff + enc ≤ src.len) (hencLt : enc < 2 ^ 256) (hsrcOffLt : srcOff < 2 ^ 256)
    (hsrcWr : ∀ j < enc, Written G src.block (srcOff + j))
    (hbud : 32 + enc < 2 ^ 64 → st.heapReq + align32 (32 + enc) < heapBudget)
    (hrun : ExecFunc S I gU [.agg [.ptr src.block srcOff, .int 256 len, .int 256 enc]] st o) :
    (32 + enc < 2 ^ 64 →
      ∃ (dst : HeapEntry) (G' : W) (s' : InterpState) (w' : World) (st' : Fe.Sonatina.H.State),
        o = .ret [.agg [.ptr dst.block 0, .int 256 (32 + enc), .int 256 (32 + enc)]] st' ∧
        dst ∈ G'.heap ∧ dst.len = 32 + enc ∧
        (∀ j < 32 + enc, Written G' dst.block j) ∧
        st'.heapReq = st.heapReq + align32 (32 + enc) ∧
        G'.spent = G.spent + align32 (32 + enc) ∧
        G'.objs = G.objs ∧ G'.frozen = G.frozen ∧
        (∀ k < st.blocks.size, st'.blocks[k]? = st.blocks[k]?) ∧
        G ≤ G' ∧ s.cells.size ≤ s'.cells.size ∧
        (∀ id < s.cells.size, s'.cells[id]? = s.cells[id]?) ∧
        StRel G' s' w' st' ∧
        ReturnsTo P (specHost regionLen creations) I gN
          #[.agg #[.ptr (src.addr + srcOff), .int len, .int enc]] #[] rest s w
          (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)]) s' w') ∧
    (2 ^ 64 ≤ 32 + enc →
      (32 + enc < 2 ^ 256 →
        o = .halt (.ends (.error (.revert (panicData 65)))) ∧
        ExitsWith P (specHost regionLen creations) I gN
          #[.agg #[.ptr (src.addr + srcOff), .int len, .int enc]] #[] rest s w (.panic 65)) ∧
      (2 ^ 256 ≤ 32 + enc →
        o = .halt (.ends (.error (.revert (panicData 17)))) ∧
        ExitsWith P (specHost regionLen creations) I gN
          #[.agg #[.ptr (src.addr + srcOff), .int len, .int enc]] #[] rest s w (.panic 17))) := by
  unfold encodeReturnAllocDynOk at hok
  split at hok; swap; · cases hok
  rename_i v0 ty0 b1 f b hus huf hbn
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hty0, hsb⟩, hblks⟩, hRest⟩ := hok
  split at hRest; swap; · cases hRest
  rename_i _ bidElse hb1B hb1T
  cases hbElse_ : f.block? bidElse with
  | none => simp [hbElse_] at hRest
  | some bElse =>
    rw [hbElse_] at hRest; dsimp only at hRest
    simp only [Bool.and_eq_true] at hRest
    obtain ⟨⟨hbElsePhi, hbElseB⟩, hElseT⟩ := hRest
    split at hElseT; swap; · cases hElseT
    rename_i bidWork hbElseTerm
    cases hbWork_ : f.block? bidWork with
    | none => simp [hbWork_] at hElseT
    | some bWork =>
      rw [hbWork_] at hElseT; dsimp only at hElseT
      simp only [Bool.and_eq_true] at hElseT
      obtain ⟨hbWorkPhi, hWorkRest⟩ := hElseT
      split at hWorkRest; swap; · cases hWorkRest
      rename_i vBuf bufTy sraU a0 rBuf hbWorkB hbWorkT
      simp only [Bool.and_eq_true, beq_iff_eq] at hWorkRest
      obtain ⟨⟨⟨hbufTy, ha0⟩, hrBuf⟩, hNblks⟩ := hWorkRest
      subst a0 rBuf
      cases hnb0_ : b.blocks[0]? with
      | none => simp [hnb0_] at hNblks
      | some nb0 =>
        cases hnb2_ : b.blocks[2]? with
        | none => simp [hnb0_, hnb2_] at hNblks
        | some nb2 =>
          cases hnb3_ : b.blocks[3]? with
          | none => simp [hnb0_, hnb2_, hnb3_] at hNblks
          | some nb3 =>
            rw [hnb0_, hnb2_, hnb3_] at hNblks; dsimp only at hNblks
            simp only [Bool.and_eq_true] at hNblks
            obtain ⟨⟨⟨⟨⟨hnb0P, hnb2P⟩, hnb3P⟩, hnb0Ok⟩, hnb2Ok⟩, hnb3Ok⟩ := hNblks
            split at hnb0Ok; swap; · cases hnb0Ok
            rename_i sid0 vPL cPL cnd _ eT hnb0St hnb0T
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hnb0Ok
            obtain ⟨hvPLLt, hvPL0, hcPL, hcndV, heTBlk, heTArgs⟩ := hnb0Ok
            split at hnb2Ok; swap; · cases hnb2Ok
            rename_i sid1 vU0 sid2 vU1 opU t2 hnb2St hnb2T
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hnb2Ok
            obtain ⟨hvU0Lt, hvU1Lt, hvU00, hvU10, hopUV, ht2Blk, ht2Args⟩ := hnb2Ok
            split at hnb3Ok; swap; · cases hnb3Ok
            rename_i sid3 vf f0 sid4 vRes csSra sraN argsN effsN sidD1 vd1 sidD2 vd2 rr hnb3St hnb3T
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hnb3Ok
            obtain ⟨hvFLt, hvResLt, hvf0, hvRes0, hvResF, hvd1, hvd2, hf0V, haSra, hD1, hD2, hrrV, hsraOk⟩ := hnb3Ok
            have hnf : NoFlags b := simpleBody_noFlags hsb
            have hEnt := enterSimpleBody1 (host := specHost regionLen creations) (I := I)
              (v0 := .agg #[.ptr (src.addr + srcOff), .int len, .int enc]) (s := s) (w := w)
              hbn hsb (by intro _ _ h; simp at h)
            set fr0 : Frame := (frame0 gN b #[] s.cells.size).setVal 0 (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])
            have hszEnv : fr0.env.size = b.values.size := by simp [fr0, frame0, Frame.setVal]
            have hv0Lt : 0 < b.values.size := by have := simpleBody_values_ge hsb; omega
            have hbEnt0 : b.entry = 0 := by
              unfold simpleBody at hsb; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hsb; exact hsb.1
            have hfr0_v0 : fr0.env[0]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])) := by
              simp only [fr0, frame0, Frame.setVal]
              exact getElem?_set!_self (by simp; exact hv0Lt)
            have hfr0Blk : fr0.body.blocks[fr0.block]? = some nb0 := by
              simpa [fr0, frame0, Frame.setVal, hbEnt0] using hnb0_
            have hSt0 : nb0.statements[0]? = some ⟨sid0, .define vPL (.const cPL)⟩ := by rw [← Array.getElem?_toList, hnb0St]; rfl
            have hSt0End : nb0.statements[1]? = none := by rw [← Array.getElem?_toList, hnb0St]; rfl
            have hS0 := step_define_constBool (P := P) (host := specHost regionLen creations) (I := I)
              (rest := rest) (s := s) (w := w)
              (AtStmt.mk hnf hfr0Blk hSt0 rfl) hcPL (by rw [hszEnv]; exact hvPLLt)
            set fr1 := (fr0.setVal vPL (.bool false)).succ
            have hS1 : StepTo P (specHost regionLen creations) I ⟨fr1 :: rest⟩ s w
                ⟨{ fr1 with block := 2, stmt := 0 } :: rest⟩ s w :=
              step_branch_empty hnf rfl (by simpa [fr1, Frame.succ, Frame.setVal] using hfr0Blk) hSt0End hnb0T
                (by rw [hcndV]; simp only [fr1, Frame.succ, Frame.setVal]; exact getElem?_set!_self (by rw [hszEnv]; exact hvPLLt))
                (by simp [heTBlk]) (by simp [Array.isEmpty_iff.mp heTArgs]) hnb2_ (Array.isEmpty_iff.mp hnb2P)
            set frB2 := { fr1 with block := 2, stmt := 0 }
            have hSt2_0 : nb2.statements[0]? = some ⟨sid1, .define vU0 (.const (.value .unit))⟩ := by rw [← Array.getElem?_toList, hnb2St]; rfl
            have hSt2_1 : nb2.statements[1]? = some ⟨sid2, .define vU1 (.forward opU)⟩ := by rw [← Array.getElem?_toList, hnb2St]; rfl
            have hSt2End : nb2.statements[2]? = none := by rw [← Array.getElem?_toList, hnb2St]; rfl
            have hltU0 : vU0 < frB2.env.size := by simp [frB2, fr1, Frame.succ, Frame.setVal, hszEnv]; exact hvU0Lt
            have hS2 : StepTo P (specHost regionLen creations) I ⟨frB2 :: rest⟩ s w
                ⟨(frB2.setVal vU0 unitValue).succ :: rest⟩ s w := by
              unfold StepTo; rw [step_atStmt P (specHost regionLen creations) (AtStmt.mk hnf hnb2_ hSt2_0 rfl)]
              simp only [execStatement, statementWork, evalExpr, constValue, pure_bind,
                define_eq hltU0, next_eq (fr := frB2.setVal vU0 unitValue) hnf hnb2_ hSt2_0]
              rfl
            set frB2_1 := (frB2.setVal vU0 unitValue).succ
            have hS3 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
              (fr := frB2_1) (rest := rest) (s := s) (w := w)
              (AtStmt.mk hnf hnb2_ hSt2_1 rfl)
              (by rw [hopUV]; simp only [frB2_1, Frame.succ, Frame.setVal]; exact getElem?_set!_self hltU0)
              (by simp [frB2_1, frB2, fr1, Frame.succ, Frame.setVal, hszEnv]; exact hvU1Lt)
            set frB2_2 := (frB2_1.setVal vU1 unitValue).succ
            have hS4 : StepTo P (specHost regionLen creations) I ⟨frB2_2 :: rest⟩ s w
                ⟨{ frB2_2 with block := 3, stmt := 0 } :: rest⟩ s w :=
              step_goto_empty hnf rfl hnb2_ hSt2End hnb2T ht2Blk (Array.isEmpty_iff.mp ht2Args) hnb3_ (Array.isEmpty_iff.mp hnb3P)
            let frB3_raw := { frB2_2 with block := 3, stmt := 0 }
            have hszB3_raw : frB3_raw.env.size = b.values.size := by
              show (((fr0.setVal vPL _).succ.setVal vU0 _).succ.setVal vU1 _).succ.env.size = b.values.size
              simp only [succ_setVal_env_size, hszEnv]
            obtain ⟨frB3, hfrB3Eq, hB3F, hB3B, hB3Blk, hB3St, hB3W, hB3Pend, _, hszB3, hB3Env, _, _, _⟩ :=
              frame_seal (fr := frB3_raw) (f := gN) (b := b) (blk := 3) (st := 0) (rs := frB3_raw.roots) (n := b.values.size)
                rfl rfl rfl rfl rfl rfl rfl hszB3_raw
            have hSt3_0 : nb3.statements[0]? = some ⟨sid3, .define vf (.forward f0)⟩ := by rw [← Array.getElem?_toList, hnb3St]; rfl
            have hSt3_1 : nb3.statements[1]? = some ⟨sid4, .define vRes (.call csSra sraN argsN effsN)⟩ := by rw [← Array.getElem?_toList, hnb3St]; rfl
            have hSt3_2 : nb3.statements[2]? = some ⟨sidD1, .drop (.value vd1)⟩ := by rw [← Array.getElem?_toList, hnb3St]; rfl
            have hSt3_3 : nb3.statements[3]? = some ⟨sidD2, .drop (.value vd2)⟩ := by rw [← Array.getElem?_toList, hnb3St]; rfl
            have hSt3End : nb3.statements[4]? = none := by rw [← Array.getElem?_toList, hnb3St]; rfl
            have hfrB3_0 : frB3.env[0]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])) := by
              rw [hB3Env]
              show (((fr0.setVal vPL _).succ.setVal vU0 _).succ.setVal vU1 _).succ.env[0]? = _
              rw [succ_setVal_env_ne hvU10, succ_setVal_env_ne hvU00, succ_setVal_env_ne hvPL0]
              exact hfr0_v0
            have hS5 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
              (fr := frB3) (rest := rest) (s := s) (w := w)
              (AtStmt.mk (hB3B ▸ hnf) (by rw [hB3B, hB3Blk]; exact hnb3_) (by rw [hB3St]; exact hSt3_0) hB3W)
              (by rw [hf0V]; exact hfrB3_0)
              (by rw [hszB3]; exact hvFLt)
            let frB3_1 := (frB3.setVal vf (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])).succ
            have hPreN : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s w ⟨frB3_1 :: rest⟩ s w :=
              .step hS0 (.step hS1 (.step hS2 (.step hS3 (.step (by rw [hfrB3Eq]; exact hS4) (.single hS5)))))
            obtain ⟨fU', env0, hfU', _, _, hb1_, hph1, hbind, hblks⟩ := uSingleBlock_exec hus hrun
            rw [huf] at hfU'; cases hfU'
            have henv0 := bindVals_one_eq hbind; subst henv0
            obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hph1 hblks
            rw [hb1B] at hbm1; have hbo1 := hbody_nil_eq hbm1; subst hbo1
            rcases hres1 with ⟨d1, ht1', hblksE⟩ | ⟨_, ht1', _⟩ | ⟨_, ht1', _⟩
            swap; · rw [hb1T] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht1'
            swap; · rw [hb1T] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht1'
            rw [hb1T] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht1'; subst d1
            obtain ⟨boE, hbmE, hresE⟩ := hblocks_step_body hbElse_ (List.isEmpty_iff.mp hbElsePhi) hblksE
            rw [List.isEmpty_iff.mp hbElseB] at hbmE; have hboE := hbody_nil_eq hbmE; subst hboE
            have hblksW := hblocks_jump_next hbElseTerm hresE
            obtain ⟨boW, hbmW, hresW⟩ := hblocks_step_body hbWork_ (List.isEmpty_iff.mp hbWorkPhi) hblksW
            rw [hbWorkB] at hbmW
            obtain ⟨heSra, hmaSra⟩ := mapM_args_1 (fr := frB3_1) haSra
              (succ_setVal_env_self (fr := frB3) (by rw [hszB3]; exact hvFLt))
            subst heSra
            have hsraBody : (bodyOf P sraN).isSome = true := by
              unfold encodeSingleRootAllocDynOk at hsraOk
              split at hsraOk; swap; · cases hsraOk
              rename_i bS _ hbnS; rw [hbnS]; rfl
            obtain ⟨oSra, hcSra, hbmWCont⟩ := hbody_call_out hbmW (by
              simp only [List.mapM_cons, List.mapM_nil, evalOp, Std.TreeMap.getElem?_insert_self, Bind.bind, Option.bind, Pure.pure]; rfl)
            have hSra := encodeSingleRootAllocDyn_sound (regionLen := regionLen) (creations := creations) (I := I)
              (rest := { frB3_1 with work := [], pending := some ⟨.define vRes, #[]⟩ } :: rest)
              hsraOk hrel hsrc hsFit hencLt hsrcOffLt hsrcWr hbud hcSra
            cases oSra with
            | halt outSra =>
              subst hbmWCont
              refine ⟨fun h64 => ?_, fun hge => ⟨fun h256 => ?_, fun h256 => ?_⟩⟩
              · obtain ⟨_, _, _, _, _, ho, _⟩ := hSra.1 h64; cases ho
              · obtain ⟨ho, hEx⟩ := (hSra.2 hge).1 h256
                cases ho
                obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exits
                  (AtStmt.mk (hB3B ▸ hnf) (by show frB3.body.blocks[frB3.block]? = _; rw [hB3B, hB3Blk]; exact hnb3_) (by show nb3.statements[frB3.stmt + 1]? = _; rw [hB3St]; exact hSt3_1) rfl)
                  hmaSra hsraBody hEx
                exact ⟨hresW, .inr ⟨fr0, s, w, m, sm, wm, hEnt, hPreN.trans hstEx, hExit⟩⟩
              · obtain ⟨ho, hEx⟩ := (hSra.2 hge).2 h256
                cases ho
                obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exits
                  (AtStmt.mk (hB3B ▸ hnf) (by show frB3.body.blocks[frB3.block]? = _; rw [hB3B, hB3Blk]; exact hnb3_) (by show nb3.statements[frB3.stmt + 1]? = _; rw [hB3St]; exact hSt3_1) rfl)
                  hmaSra hsraBody hEx
                exact ⟨hresW, .inr ⟨fr0, s, w, m, sm, wm, hEnt, hPreN.trans hstEx, hExit⟩⟩
            | ret valsSra stSra =>
              obtain ⟨envW, hbvW, hbmW'⟩ := hbmWCont
              refine ⟨fun h64 => ?_, fun hge => ⟨fun h256 => ?_, fun h256 => ?_⟩⟩
              swap
              · obtain ⟨ho, _⟩ := (hSra.2 hge).1 h256; cases ho
              swap
              · obtain ⟨ho, _⟩ := (hSra.2 hge).2 h256; cases ho
              obtain ⟨dst, G', s', w', st1, hoSra, hdstIn, hdstLen, hdstWr, hst'Req, hG'Sp,
                hG'Objs, hG'Frz, hst'Blks, hG'le, hs'Sz, hs'Eq, hrel', hSraN⟩ := hSra.1 h64
              injection hoSra with hvalsSra hstSra
              rw [hvalsSra] at hbvW
              rw [hstSra] at hbmW'
              have henvW := bindVals_one_eq hbvW; subst henvW
              have hboW := hbody_nil_eq hbmW'; subst hboW
              have hoU : o = .ret [.agg [.ptr dst.block 0, .int 256 (32 + enc), .int 256 (32 + enc)]] st1 := by
                rcases hresW with ⟨_, ht, _⟩ | ⟨vals, ht, hret⟩ | ⟨_, ht, _⟩
                · rw [hbWorkT] at ht; simp [stepTerm, evalOp] at ht
                · rw [hbWorkT] at ht; simp [stepTerm, evalOp] at ht; subst vals; exact hret
                · rw [hbWorkT] at ht; simp [stepTerm, evalOp] at ht
              have hszB3_1 : frB3_1.env.size = b.values.size := by rw [succ_setVal_env_size, hszB3]
              have hS6 : Steps P (specHost regionLen creations) I ⟨frB3_1 :: rest⟩ s w
                  ⟨(frB3_1.setVal vRes (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])).succ :: rest⟩ s' w' :=
                steps_call_body_define
                  (AtStmt.mk (hB3B ▸ hnf) (by show frB3.body.blocks[frB3.block]? = _; rw [hB3B, hB3Blk]; exact hnb3_) (by show nb3.statements[frB3.stmt + 1]? = _; rw [hB3St]; exact hSt3_1) rfl)
                  hmaSra hsraBody (by rw [hszB3_1]; exact hvResLt) hB3Pend hSraN
              let frB3_2 := (frB3_1.setVal vRes (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])).succ
              have hDropVal : ∀ vd, (vd = 0 ∨ vd = vf) →
                  (∃ v, frB3_2.env[vd]? = some (some v)) ∧ (∃ ty, b.values[vd]?.map (·.ty) = some ty) := by
                intro vd hvd
                rcases hvd with h0 | hf
                · rw [h0]
                  have hvi : b.values[0]? = some b.values[0] := Array.getElem?_eq_getElem hv0Lt
                  refine ⟨⟨.agg #[.ptr (src.addr + srcOff), .int len, .int enc], ?_⟩, ⟨b.values[0].ty, by rw [hvi]; rfl⟩⟩
                  rw [succ_setVal_env_ne hvRes0, succ_setVal_env_ne hvf0]; exact hfrB3_0
                · rw [hf]
                  have hvi : b.values[vf]? = some b.values[vf] := Array.getElem?_eq_getElem hvFLt
                  refine ⟨⟨.agg #[.ptr (src.addr + srcOff), .int len, .int enc], ?_⟩, ⟨b.values[vf].ty, by rw [hvi]; rfl⟩⟩
                  rw [succ_setVal_env_ne hvResF]
                  exact succ_setVal_env_self (fr := frB3) (by rw [hszB3]; exact hvFLt)
              obtain ⟨⟨valD1, hvD1⟩, ⟨tyD1, htyD1⟩⟩ := hDropVal vd1 (Bool.or_eq_true_iff.mp hvd1 |>.imp beq_iff_eq.mp beq_iff_eq.mp)
              obtain ⟨⟨valD2, hvD2⟩, ⟨tyD2, htyD2⟩⟩ := hDropVal vd2 (Bool.or_eq_true_iff.mp hvd2 |>.imp beq_iff_eq.mp beq_iff_eq.mp)
              have hS7 := steps_drop_noop_value (P := P) (host := specHost regionLen creations) (I := I)
                (fr := frB3_2) (rest := rest) (s := s') (w := w')
                (AtStmt.mk (hB3B ▸ hnf) (by show frB3.body.blocks[frB3.block]? = _; rw [hB3B, hB3Blk]; exact hnb3_) (by show nb3.statements[frB3.stmt + 1 + 1]? = _; rw [hB3St]; exact hSt3_2) rfl)
                hvD1 (hB3B.symm ▸ htyD1) (by show isNoopDrop frB3.body sidD1 = true; rw [hB3B]; exact hD1)
              have hS8 := steps_drop_noop_value (P := P) (host := specHost regionLen creations) (I := I)
                (fr := frB3_2.succ) (rest := rest) (s := s') (w := w')
                (AtStmt.mk (hB3B ▸ hnf) (by show frB3.body.blocks[frB3.block]? = _; rw [hB3B, hB3Blk]; exact hnb3_) (by show nb3.statements[frB3.stmt + 1 + 1 + 1]? = _; rw [hB3St]; exact hSt3_3) rfl)
                hvD2 (hB3B.symm ▸ htyD2) (by show isNoopDrop frB3.body sidD2 = true; rw [hB3B]; exact hD2)
              let frB3_4 := frB3_2.succ.succ
              have hAtRet : AtReturn frB3_4 (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)]) := by
                refine ⟨rfl, ?_, ?_, fun _ => by rw [applyFlags_eq (hB3B ▸ hnf) _]; rfl, nb3, some rr, by show frB3.body.blocks[frB3.block]? = _; rw [hB3B, hB3Blk]; exact hnb3_, ?_, hnb3T, ?_⟩
                · show frB3.sessions = #[]; rw [hfrB3Eq]; rfl
                · show frB3.borrows = #[]; rw [hfrB3Eq]; rfl
                · show nb3.statements[frB3.stmt + 1 + 1 + 1 + 1]? = none; rw [hB3St]; exact hSt3End
                · show frB3_2.env[rr.value]? = _
                  rw [hrrV]
                  exact succ_setVal_env_self (fr := frB3_1) (by rw [hszB3_1]; exact hvResLt)
              exact ⟨dst, G', s', w', st1, hoU, hdstIn, hdstLen, hdstWr, hst'Req, hG'Sp,
                hG'Objs, hG'Frz, hst'Blks, hG'le, hs'Sz, hs'Eq, hrel',
                ⟨fr0, s, w, frB3_4, hEnt, hPreN.trans (hS6.trans (hS7.trans hS8)), hAtRet⟩⟩

/-! ## Section 5: `returnValueDyn_sound` and `returnValueDynRecOk` / `returnValueDynRec_sound` -/

private theorem returnValueDyn_spanStore {S : HSection} {I : ExecutionEnv} {f : HFunc}
    {b0 bSpan bStore bAfter bRet : HBlock} {prev : Option Nat}
    {env1 : HEnv} {st st1 st2 : Fe.Sonatina.H.State} {o : FOut}
    {G G2 : W} {s s2 : InterpState} {w w2 : World} {dst : HeapEntry} {enc : Nat}
    {vB' vP' vL' vSl aObj' bSp' bSt' bA' bR' : Nat} {slTy : Fe.Sonatina.Ty} {rU' : String}
    (hblksSpan : ExecBlocks S I f (env1.insert vB' (.agg [.ptr dst.block 0, .int 256 (32 + enc), .int 256 (32 + enc)]))
      prev bSp' st2 o)
    (hbSpan_ : f.block? bSp' = some bSpan) (hbSpanPhi : bSpan.phis = [])
    (hbSpanB : bSpan.body =
      [⟨[(vP', .int 256)], .extractConst (.var vB') 0⟩,
       ⟨[(vL', .int 256)], .extractConst (.var vB') 1⟩])
    (hbSpanT : bSpan.term = .base (.jump bSt'))
    (hbStore_ : f.block? bSt' = some bStore) (hbStorePhi : bStore.phis = [])
    (hbStoreB : bStore.body =
      [⟨[(vSl, slTy)], .aggMake slTy [.op (.var vP'), .op (.var vL')]⟩,
       ⟨[], .objStore slTy (.var aObj') (.var vSl)⟩])
    (hbStoreT : bStore.term = .base (.jump bA'))
    (hbAfter_ : f.block? bA' = some bAfter) (hbAfterPhi : bAfter.phis = [])
    (hbAfterB : bAfter.body = []) (hbAfterT : bAfter.term = .base (.jump bR'))
    (hbRet_ : f.block? bR' = some bRet) (hbRetPhi : bRet.phis = [])
    (hbRetB : bRet.body = [⟨[], .base (.call rU' [.var aObj'])⟩])
    (hvPNeB : vP' ≠ vB') (hvLNeP : vL' ≠ vP') (hvSlNeObj : vSl ≠ aObj')
    (hslTy : isPairI256Struct S.module slTy = true)
    (haObjIn : (b0.body.flatMap fun s => s.dsts.map (·.1)).contains aObj' = true)
    (hvBNotSl : (b0.body.flatMap fun s => s.dsts.map (·.1)).contains vB' = false)
    (hvPNotSl : (b0.body.flatMap fun s => s.dsts.map (·.1)).contains vP' = false)
    (hvLNotSl : (b0.body.flatMap fun s => s.dsts.map (·.1)).contains vL' = false)
    (hObjs1 : ∀ v ∈ b0.body.flatMap (fun stmt => stmt.dsts.map (·.1)),
      ∃ blk, st.blocks.size ≤ blk ∧ blk < st1.blocks.size ∧
        env1[v]? = some (.ptr blk 0) ∧ ObjBlock st1 blk 64)
    (hst2Blks : ∀ k < st1.blocks.size, st2.blocks[k]? = st1.blocks[k]?)
    (hrel : StRel G s w st) (hrel2 : StRel G2 s2 w2 st2) (hG2Objs : G2.objs = G.objs)
    (h64 : 32 + enc < 2 ^ 64) :
    ∃ (objBlk : Nat) (env6 : HEnv) (st3 : Fe.Sonatina.H.State) (boRet : BOut),
      env6[aObj']? = some (.ptr objBlk 0) ∧
      StRel G2 s2 w2 st3 ∧
      ObjBlock st3 objBlk 64 ∧
      (st3.cellsAt objBlk 0 32).all Fe.Sonatina.H.MByte.written = true ∧
      (st3.cellsAt objBlk 32 32).all Fe.Sonatina.H.MByte.written = true ∧
      st3.load objBlk 0 (.int 256) = some (.ptr dst.block 0) ∧
      st3.load objBlk 32 (.int 256) = some (.int 256 (32 + enc)) ∧
      ExecBody S I env6 [⟨[], .base (.call rU' [.var aObj'])⟩] st3 boRet ∧
      (∀ out, boRet = .halt out → o = .halt out) := by
  obtain ⟨boSpan, hbmSpan, hresSpan⟩ := hblocks_step_body hbSpan_ hbSpanPhi hblksSpan
  rw [hbSpanB] at hbmSpan
  obtain ⟨env3, hbv3, hbmSpan1⟩ := hbody_inst_step (vals := [.ptr dst.block 0]) (st1 := st2) hbmSpan
    (by simp only [stepInst, evalOp, Std.TreeMap.getElem?_insert_self]; rfl) (by simp)
  have henv3 := bindVals_one_eq hbv3; subst henv3
  obtain ⟨env4, hbv4, hbmSpan2⟩ := hbody_inst_step (vals := [.int 256 (32 + enc)]) (st1 := st2) hbmSpan1
    (by simp only [stepInst, evalOp, env_get_ne hvPNeB, Std.TreeMap.getElem?_insert_self]; rfl) (by simp)
  have henv4 := bindVals_one_eq hbv4; subst henv4
  have hboSpan := hbody_nil_eq hbmSpan2; subst hboSpan
  have hblksStore := hblocks_jump_next hbSpanT hresSpan
  obtain ⟨boStore, hbmStore, hresStore⟩ := hblocks_step_body hbStore_ hbStorePhi hblksStore
  rw [hbStoreB] at hbmStore
  obtain ⟨slName, rfl, hslLu⟩ := isPairI256Struct_spec hslTy
  have ⟨hslHT, hslSz, _⟩ := pairI256_info hslLu
  have h32lt : 32 + enc < 2 ^ 256 := by omega
  obtain ⟨env5, hbv5, hbmStore1⟩ := hbody_inst_step
    (vals := [.agg [.ptr dst.block 0, .int 256 (32 + enc)]]) (st1 := st2) hbmStore (by
    simp only [stepInst, Fe.Sonatina.H.evalAggArg, evalOp, List.mapM_cons, List.mapM_nil,
      env_get_ne hvLNeP, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.HSection.ctx,
      hslHT, Fe.Sonatina.Ty.fieldTys, hslLu, Fe.Sonatina.H.Val.fitsEach,
      Fe.Sonatina.H.Val.fitsIn, h32lt, decide_true, Bool.and_true, Bool.true_and,
      beq_self_eq_true, Bind.bind, Option.bind, Pure.pure]; rfl) (by simp)
  have henv5 := bindVals_one_eq hbv5
  have haObjMem : aObj' ∈ b0.body.flatMap (fun stmt => stmt.dsts.map (·.1)) :=
    List.contains_iff_mem.mp haObjIn
  obtain ⟨objBlk, hobjGeSt, hobjLtSt1, hobjEnv1, hobj1⟩ := hObjs1 aObj' haObjMem
  have hne_vB : vB' ≠ aObj' := fun h => by rw [h, haObjIn] at hvBNotSl; cases hvBNotSl
  have hne_vP : vP' ≠ aObj' := fun h => by rw [h, haObjIn] at hvPNotSl; cases hvPNotSl
  have hne_vL : vL' ≠ aObj' := fun h => by rw [h, haObjIn] at hvLNotSl; cases hvLNotSl
  have hobjEnv5 : env5[aObj']? = some (.ptr objBlk 0) := by
    rw [henv5, env_get_ne hvSlNeObj, env_get_ne hne_vL,
      env_get_ne hne_vP, env_get_ne hne_vB, hobjEnv1]
  have hvSlEnv5 : env5[vSl]? = some (.agg [.ptr dst.block 0, .int 256 (32 + enc)]) := by
    rw [henv5, Std.TreeMap.getElem?_insert_self]
  have hobj2 : ObjBlock st2 objBlk 64 := by
    obtain ⟨blkData, hget1, hk, hlen, hbytes, hlt256⟩ := hobj1
    exact ⟨blkData, (hst2Blks objBlk hobjLtSt1).trans hget1, hk, hlen, hbytes, hlt256⟩
  have hrangeObj : st2.range (.ptr objBlk 0) 64 = some (Fe.Sonatina.H.Range.at objBlk 0) := by
    obtain ⟨blkData, hget2, _, hlen, _, _⟩ := hobj2
    simp [Fe.Sonatina.H.State.range, hget2, hlen]
  let st3 : Fe.Sonatina.H.State :=
    st2.write (Fe.Sonatina.H.Range.at objBlk 0)
      (Fe.Sonatina.H.Val.agg [.ptr dst.block 0, .int 256 (32 + enc)]).cells
  obtain ⟨env6, hbv6, hbmStore2⟩ := hbody_inst_step (vals := []) (st1 := st3) hbmStore1 (by
    simp only [stepInst, evalOp, hobjEnv5, hvSlEnv5, Fe.Sonatina.H.HSection.ctx,
      hslHT, hslSz, hrangeObj, Fe.Sonatina.Ty.fieldTys, hslLu,
      Fe.Sonatina.H.Val.fitsEach, Fe.Sonatina.H.Val.fitsIn, Fe.Sonatina.H.Val.isScalar,
      h32lt, decide_true, Bool.and_true, Bool.true_and, beq_self_eq_true, ↓reduceIte]; rfl) (by simp)
  have henv6 := bindVals_nil_eq hbv6
  rw [henv6] at hbmStore2
  have hboStore := hbody_nil_eq hbmStore2; subst hboStore
  have hblksAfter := hblocks_jump_next hbStoreT hresStore
  obtain ⟨boAfter, hbmAfter, hresAfter⟩ := hblocks_step_body hbAfter_ hbAfterPhi hblksAfter
  rw [hbAfterB] at hbmAfter; have hboAfter := hbody_nil_eq hbmAfter; subst hboAfter
  have hblksRet := hblocks_jump_next hbAfterT hresAfter
  obtain ⟨boRet, hbmRet, hresRet⟩ := hblocks_step_body hbRet_ hbRetPhi hblksRet
  rw [hbRetB] at hbmRet
  have hNotObj : ∀ e ∈ G2.objs, e.block ≠ objBlk := by
    intro e he hEq
    have he0 : e ∈ G.objs := hG2Objs ▸ he
    obtain ⟨_, _, blkD, hget0, _⟩ := hrel.objs.block e he0
    have hlt0 : e.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hget0).1
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt0 hobjGeSt) hEq
  have hNotHeap : ∀ e ∈ G2.heap, e.block ≠ objBlk := by
    intro e he hEq
    obtain ⟨blkD, hget2, hkHeap, _⟩ := hrel2.heap.block e he
    obtain ⟨blkO, hget2O, hkObj, _⟩ := hobj2
    have hEqB := Option.some.inj ((hEq ▸ hget2).symm.trans hget2O)
    rw [hEqB, hkObj] at hkHeap; exact nomatch hkHeap
  have hrel3 : StRel G2 s2 w2 st3 :=
    stRel_writeTempSlice hrel2 hobj2 (by decide) h32lt hNotObj hNotHeap
  obtain ⟨hobj3, hwr0, hwr1, hld0, hld1⟩ :=
    tempSlice_store_loads (b := dst.block) (o := 0) (len := 32 + enc) hobj2 (by decide) h32lt
  exact ⟨objBlk, env5, st3, boRet, hobjEnv5, hrel3, hobj3, hwr0, hwr1, hld0, hld1, hbmRet,
    fun out hbo => by rw [hbo] at hresRet; exact hresRet⟩

private theorem returnValueDyn_finish {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gN spN rN : FuncId}
    {rU' : String} {b : Body} {nb2 : Block}
    {G G2 : W} {s s1 s2 : InterpState} {w w2 : World} {st st3 : Fe.Sonatina.H.State} {o : FOut}
    {src dst : HeapEntry} {srcOff len enc objBlk aObj' : Nat} {ref0 : Ref}
    {env6 : HEnv} {boRet : BOut}
    {frB2_2 : Frame} {rootsArr : Array (Option Ref)} {rest : List Frame}
    {sid2 sid3 sid4 sid5 sid6 sidD1 sidD2 sid7 sid8 sid9 sid10 sid11 sid12 : Nat}
    {vLd vF1 vB vF2 vd1 vd2 vMB vSp vEvm vMSp vR acc : ValueId}
    {pl0 plBuf plBuf' plEvm plSp : Fe.IR.Place} {md0 : Fe.IR.ReadMode}
    {fLd fB svB : Fe.IR.Operand} {csE csSp csR : String} {eN : FuncId}
    {aE aSp aR : Array Fe.IR.Operand} {eE eSp eR : Array Fe.IR.EffectArg}
    {vi0 : ValueInfo} {r0 : RootInfo} {restRoots : List RootInfo} {eT : Fe.IR.Successor}
    {kBuf : Nat} {rtBuf : RootInfo}
    (hnf : NoFlags b)
    (hnb2_ : b.blocks[eT.block]? = some nb2)
    (hSt2 : ∀ (k : Nat) (st_k : Statement),
      ([⟨sid2, .define vLd (.load pl0 md0)⟩,
        ⟨sid3, .define vF1 (.forward fLd)⟩,
        ⟨sid4, .define vB (.call csE eN aE eE)⟩,
        ⟨sid5, .define vF2 (.forward fB)⟩,
        ⟨sid6, .store plBuf svB⟩,
        ⟨sidD1, .drop (.value vd1)⟩,
        ⟨sidD2, .drop (.value vd2)⟩,
        ⟨sid7, .define vMB (.makeView plBuf' .read)⟩,
        ⟨sid8, .define vSp (.call csSp spN aSp eSp)⟩,
        ⟨sid9, .define vEvm (.makeView plEvm .read)⟩,
        ⟨sid10, .define vMSp (.makeView plSp .read)⟩,
        ⟨sid11, .define vR (.call csR rN aR eR)⟩,
        ⟨sid12, .«end» acc⟩] : List Statement)[k]? = some st_k →
      nb2.statements[k]? = some st_k)
    (h2F : frB2_2.func = gN) (h2B : frB2_2.body = b) (h2Blk : frB2_2.block = eT.block)
    (h2St : frB2_2.stmt = 2) (h2W : frB2_2.work = []) (h2Pend : frB2_2.pending = none)
    (h2Sess : frB2_2.sessions = #[])
    (hfrB2_2R : frB2_2.roots = rootsArr) (hszB2_2 : frB2_2.env.size = b.values.size)
    (h2_0 : frB2_2.env[0]? = some (some (.ref ref0))) (hpr0 : plainRef ref0 = true)
    (h2_F1 : frB2_2.env[vF1]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])))
    (h2Cop0 : frameCopies frB2_2 = #[])
    (hfr0_r : ∀ k < b.roots.size, rootsArr[k]? = some (some (.cell (s.cells.size + k) [])))
    (hsetR_rv : ∀ (fr : Frame) (v : ValueId) {x : Value},
      fr.body = b → fr.roots = rootsArr → (fr.setVal v x).succ.roots = rootsArr)
    (_hRL : b.roots.toList = r0 :: restRoots)
    (hv0_ : b.values[0]? = some vi0) (hty0 : P.types[vi0.ty]?.isSome = true) (hc0 : capTy P vi0.ty = true)
    (hvF1Lt : vF1 < b.values.size) (hvBLt : vB < b.values.size) (hvF2Lt : vF2 < b.values.size)
    (hvMBLt : vMB < b.values.size) (hvSpLt : vSp < b.values.size) (hvEvmLt : vEvm < b.values.size)
    (hvMSpLt : vMSp < b.values.size)
    (hvB0 : vB ≠ 0) (hvF20 : vF2 ≠ 0) (hvMB0 : vMB ≠ 0) (hvSp0 : vSp ≠ 0)
    (hvEvmSp : vEvm ≠ vSp) (hvMSpEvm : vMSp ≠ vEvm)
    (hvBF1 : vB ≠ vF1) (hvF2F1 : vF2 ≠ vF1) (hvF2B : vF2 ≠ vB)
    (hfBV : fB.value = vB) (hsvBV : svB.value = vF2)
    (hvd1 : (vd1 == vB || vd1 == vF1) = true) (hvd2 : (vd2 == vB || vd2 == vF1) = true)
    (hD1 : isNoopDrop b sidD1 = true) (hD2 : isNoopDrop b sidD2 = true)
    (hpb : plBuf.base = .root kBuf) (hplBufP : plBuf.path.isEmpty = true)
    (hplBufEq : plBuf.base = plBuf'.base) (hplBuf'P : plBuf'.path.isEmpty = true)
    (hkBufLt : kBuf < b.roots.size) (hRBufAt : b.roots[kBuf]? = some rtBuf)
    (hplEvmB : plEvm.base = .capabilityTarget 0) (hplEvmP : plEvm.path.isEmpty = true)
    (hplSpB : plSp.base = .capabilityTarget vSp) (hplSpP : plSp.path.isEmpty = true)
    (hcapSp : hasCapTargetDS P b vSp = true)
    (haSp : callArgsIs aSp eSp [vMB] = true) (haR : callArgsIs aR eR [vEvm, vMSp] = true)
    (hmaEra : aE.mapM (fun o => frB2_2.value o.value) =
      (pure #[.agg #[.ptr (src.addr + srcOff), .int len, .int enc]] : InterpM Fe.EVM.Env World (Array Value)))
    (heEra : eE = #[]) (heraBody : (bodyOf P eN).isSome = true)
    (hEraN : ReturnsTo P (specHost regionLen creations) I eN
      #[.agg #[.ptr (src.addr + srcOff), .int len, .int enc]] #[]
      ({ frB2_2 with work := [], pending := some ⟨.define vB, #[]⟩ } :: rest) s1 w
      (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)]) s2 w2)
    (hspOk : memBufferSpanRefOk P spN = true)
    (hrbOk : returnBytesOk P S.module rU' rN = true)
    (hrel3 : StRel G2 s2 w2 st3) (hG2Objs : G2.objs = G.objs)
    (hrel0 : StRel G s w st)
    (hdstIn : dst ∈ G2.heap) (hdstLen : dst.len = 32 + enc)
    (hdstWr : ∀ j < 32 + enc, Written G2 dst.block j)
    (h64 : 32 + enc < 2 ^ 64)
    (hobj3 : ObjBlock st3 objBlk 64)
    (hwr0 : (st3.cellsAt objBlk 0 32).all Fe.Sonatina.H.MByte.written = true)
    (hwr1 : (st3.cellsAt objBlk 32 32).all Fe.Sonatina.H.MByte.written = true)
    (hld0 : st3.load objBlk 0 (.int 256) = some (.ptr dst.block 0))
    (hld1 : st3.load objBlk 32 (.int 256) = some (.int 256 (32 + enc)))
    (hs1Sz : s.cells.size + b.roots.size ≤ s1.cells.size) (hs2Sz : s1.cells.size ≤ s2.cells.size)
    (hq : QuietB rest)
    (haObjEnv6 : env6[aObj']? = some (.ptr objBlk 0))
    (hbmRet : ExecBody S I env6 [⟨[], .base (.call rU' [.var aObj'])⟩] st3 boRet)
    (hresRetH : ∀ out, boRet = .halt out → o = .halt out) :
    ∃ out e m sm wm, o = .halt out ∧
      Steps P (specHost regionLen creations) I ⟨frB2_2 :: rest⟩ s1 w m sm wm ∧
      StepExits P (specHost regionLen creations) I m sm wm e ∧
      OutMatches out e := by
  have hS5 : Steps P (specHost regionLen creations) I ⟨frB2_2 :: rest⟩ s1 w
      ⟨(frB2_2.setVal vB (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])).succ :: rest⟩ s2 w2 := by
    subst heEra
    exact steps_call_body_define
      (AtStmt.mk (h2B ▸ hnf) (by rw [h2B, h2Blk]; exact hnb2_) (by rw [h2St]; exact hSt2 2 _ rfl) h2W) hmaEra heraBody
      (by rw [hszB2_2]; exact hvBLt) h2Pend hEraN
  let frB2_3 := (frB2_2.setVal vB (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])).succ
  have hszB2_3 : frB2_3.env.size = b.values.size := by rw [succ_setVal_env_size, hszB2_2]
  have hfrB2_3R : frB2_3.roots = rootsArr := hsetR_rv frB2_2 vB h2B hfrB2_2R
  have hS6 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
    (fr := frB2_3) (rest := rest) (s := s2) (w := w2)
    (AtStmt.mk (h2B ▸ hnf) (by show frB2_2.body.blocks[frB2_2.block]? = _; rw [h2B, h2Blk]; exact hnb2_) (by show nb2.statements[frB2_2.stmt + 1]? = _; rw [h2St]; exact hSt2 3 _ rfl) rfl)
    (by rw [hfBV]; exact succ_setVal_env_self (fr := frB2_2) (by rw [hszB2_2]; exact hvBLt))
    (by rw [hszB2_3]; exact hvF2Lt)
  let frB2_4_raw := (frB2_3.setVal vF2 (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])).succ
  have hszB2_4_raw : frB2_4_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hszB2_3]
  have hfrB2_4R_raw : frB2_4_raw.roots = rootsArr := hsetR_rv frB2_3 vF2 h2B hfrB2_3R
  obtain ⟨frB2_4, hfrB2_4Eq, h4F, h4B, h4Blk, h4St, h4W, h4Pend, hfrB2_4R, hszB2_4, h4Env, h4Sess, _, h4Cop⟩ :=
    frame_seal (fr := frB2_4_raw) (f := gN) (b := b) (blk := eT.block) (st := 4) (rs := rootsArr) (n := b.values.size)
      h2F h2B h2Blk (by show frB2_2.stmt + 1 + 1 = 4; omega) rfl h2Pend hfrB2_4R_raw hszB2_4_raw
  have h4_0 : frB2_4.env[0]? = some (some (.ref ref0)) := by
    rw [h4Env, succ_setVal_env_ne hvF20, succ_setVal_env_ne hvB0]; exact h2_0
  have h4_F1 : frB2_4.env[vF1]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])) := by
    rw [h4Env, succ_setVal_env_ne hvF2F1, succ_setVal_env_ne hvBF1]; exact h2_F1
  have h4_B : frB2_4.env[vB]? = some (some (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])) := by
    rw [h4Env, succ_setVal_env_ne hvF2B]; exact succ_setVal_env_self (fr := frB2_2) (by rw [hszB2_2]; exact hvBLt)
  have h4_F2 : frB2_4.env[vF2]? = some (some (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])) := by
    rw [h4Env]; exact succ_setVal_env_self (fr := frB2_3) (by rw [hszB2_3]; exact hvF2Lt)
  have h4Cop0 : frameCopies frB2_4 = #[] := by
    rw [h4Cop, frameCopies_succ_setVal rfl, frameCopies_succ_setVal h2W]; exact h2Cop0
  let cBuf := s.cells.size + kBuf
  have hcBufLt : cBuf < s2.cells.size := by omega
  let s3 : InterpState :=
    { s2 with cells := s2.cells.set! cBuf (some (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])) }
  have hs3_cBuf : s3.cells[cBuf]? = some (some (.agg #[.ptr dst.addr, .int (32 + enc), .int (32 + enc)])) :=
    getElem?_set!_self hcBufLt
  have hrel3_s3 : StRel G2 s3 w2 st3 :=
    hrel3.cellsAgree fun e he => by
      have he0 : e ∈ G.objs := hG2Objs ▸ he
      obtain ⟨_, hx, -⟩ := hrel0.objs.cell e he0
      have hlt : e.cell < s.cells.size := (Array.getElem?_eq_some_iff.mp hx).1
      have hne : cBuf ≠ e.cell := by simp [cBuf]; omega
      exact getElem?_set!_of_ne hne
  have hS7 : Steps P (specHost regionLen creations) I ⟨frB2_4 :: rest⟩ s2 w2 ⟨frB2_4.succ :: rest⟩ s3 w2 := by
    obtain ⟨pb, pth, pty⟩ := plBuf; simp only at hpb hplBufP; subst hpb
    have hpth : pth = #[] := Array.isEmpty_iff.mp hplBufP; subst hpth
    exact steps_store_rootK
      (AtStmt.mk (h4B ▸ hnf) (by rw [h4B, h4Blk]; exact hnb2_) (by rw [h4St]; exact hSt2 4 _ rfl) h4W)
      (h4B.symm ▸ hRBufAt) (by rw [hfrB2_4R]; exact hfr0_r kBuf hkBufLt)
      (by rw [hsvBV]; exact h4_F2) hcBufLt
  let frB2_5 := frB2_4.succ
  have hszB2_5 : frB2_5.env.size = b.values.size := hszB2_4
  have hfrB2_5R : frB2_5.roots = rootsArr := hfrB2_4R
  have hDropVal2 : ∀ vd, (vd = vB ∨ vd = vF1) →
      (∃ v, frB2_5.env[vd]? = some (some v)) ∧ (∃ ty, b.values[vd]?.map (·.ty) = some ty) := by
    intro vd hvd
    rcases hvd with hB | hF
    · rw [hB]
      have hvi : b.values[vB]? = some b.values[vB] := Array.getElem?_eq_getElem hvBLt
      exact ⟨⟨_, h4_B⟩, ⟨b.values[vB].ty, by rw [hvi]; rfl⟩⟩
    · rw [hF]
      have hvi : b.values[vF1]? = some b.values[vF1] := Array.getElem?_eq_getElem hvF1Lt
      exact ⟨⟨_, h4_F1⟩, ⟨b.values[vF1].ty, by rw [hvi]; rfl⟩⟩
  obtain ⟨⟨_, hvD1⟩, ⟨_, htyD1⟩⟩ := hDropVal2 vd1 (Bool.or_eq_true_iff.mp hvd1 |>.imp beq_iff_eq.mp beq_iff_eq.mp)
  obtain ⟨⟨_, hvD2⟩, ⟨_, htyD2⟩⟩ := hDropVal2 vd2 (Bool.or_eq_true_iff.mp hvd2 |>.imp beq_iff_eq.mp beq_iff_eq.mp)
  have hS8 := steps_drop_noop_value (P := P) (host := specHost regionLen creations) (I := I)
    (fr := frB2_5) (rest := rest) (s := s3) (w := w2)
    (AtStmt.mk (h4B ▸ hnf) (by show frB2_4.body.blocks[frB2_4.block]? = _; rw [h4B, h4Blk]; exact hnb2_) (by show nb2.statements[frB2_4.stmt + 1]? = _; rw [h4St]; exact hSt2 5 _ rfl) rfl)
    hvD1 (h4B.symm ▸ htyD1) (by show isNoopDrop frB2_4.body sidD1 = true; rw [h4B]; exact hD1)
  have hS9 := steps_drop_noop_value (P := P) (host := specHost regionLen creations) (I := I)
    (fr := frB2_5.succ) (rest := rest) (s := s3) (w := w2)
    (AtStmt.mk (h4B ▸ hnf) (by show frB2_4.body.blocks[frB2_4.block]? = _; rw [h4B, h4Blk]; exact hnb2_) (by show nb2.statements[frB2_4.stmt + 1 + 1]? = _; rw [h4St]; exact hSt2 6 _ rfl) rfl)
    hvD2 (h4B.symm ▸ htyD2) (by show isNoopDrop frB2_4.body sidD2 = true; rw [h4B]; exact hD2)
  let frB2_7_raw := frB2_5.succ.succ
  obtain ⟨frB2_7, hfrB2_7Eq, h7F, h7B, h7Blk, h7St, h7W, h7Pend, hfrB2_7R, hszB2_7, h7Env, h7Sess, _, h7Cop⟩ :=
    frame_seal (fr := frB2_7_raw) (f := gN) (b := b) (blk := eT.block) (st := 7) (rs := rootsArr) (n := b.values.size)
      h4F h4B h4Blk (by show frB2_4.stmt + 1 + 1 + 1 = 7; omega) rfl h4Pend hfrB2_5R hszB2_5
  have h7Sess0 : frB2_7.sessions = #[] := by
    rw [h7Sess]; change frB2_4.sessions = #[]; rw [h4Sess]; exact h2Sess
  have h7_0 : frB2_7.env[0]? = some (some (.ref ref0)) := by rw [h7Env]; exact h4_0
  have h7Cop0 : frameCopies frB2_7 = #[] := by
    rw [h7Cop, frameCopies_succ rfl, frameCopies_succ rfl, frameCopies_succ h4W]; exact h4Cop0
  have hS10 : Steps P (specHost regionLen creations) I ⟨frB2_7 :: rest⟩ s3 w2
      ⟨(frB2_7.setVal vMB (.ref (.cell cBuf []))).succ :: rest⟩ s3 w2 := by
    obtain ⟨pb, pth, pty⟩ := plBuf'; simp only at hplBufEq hplBuf'P
    rw [hpb] at hplBufEq; subst hplBufEq
    have hpth : pth = #[] := Array.isEmpty_iff.mp hplBuf'P; subst hpth
    exact steps_makeView_rootK
      (AtStmt.mk (h7B ▸ hnf) (by rw [h7B, h7Blk]; exact hnb2_) (by rw [h7St]; exact hSt2 7 _ rfl) h7W)
      (h7B.symm ▸ hRBufAt) (by rw [hfrB2_7R]; exact hfr0_r kBuf hkBufLt)
      (by rw [hszB2_7]; exact hvMBLt)
  let frB2_8 := (frB2_7.setVal vMB (.ref (.cell cBuf []))).succ
  have hszB2_8 : frB2_8.env.size = b.values.size := by rw [succ_setVal_env_size, hszB2_7]
  let callerSp : Frame := { frB2_8 with work := [], pending := some ⟨.define vSp, #[]⟩ }
  obtain ⟨rtSp, suspSp, hsuspSpCop, ⟨frSp0, hEntSp, hStepsSp⟩, _⟩ :=
    memBufferSpanRef_sound_quiet (regionLen := regionLen) (creations := creations) (I := I) (w := w2)
      (caller := callerSp) (resV := vSp) (rest := rest)
      hspOk hs3_cBuf rfl (by show (frB2_7.sessions.any _) = false; rw [h7Sess0]; simp) (by rw [show callerSp.env.size = b.values.size from hszB2_8]; exact hvSpLt)
      (h7B ▸ hnf) ⟨nb2, _, by show frB2_7.body.blocks[frB2_7.block]? = _; rw [h7B, h7Blk]; exact hnb2_, by show nb2.statements[frB2_7.stmt + 1]? = _; rw [h7St]; exact hSt2 8 _ rfl⟩
  obtain ⟨heSp, hmaSp⟩ := mapM_args_1 (fr := frB2_8) haSp
    (succ_setVal_env_self (fr := frB2_7) (by rw [hszB2_7]; exact hvMBLt))
  subst heSp
  have hspB : (bodyOf P spN).isSome = true := by
    unfold memBufferSpanRefOk at hspOk
    cases hbSp : bodyOf P spN with
    | none => simp [hbSp] at hspOk
    | some _ => rfl
  let cSp := s3.cells.size
  let s4 : InterpState := { s3 with cells := s3.cells.push (some (.agg #[.ptr dst.addr, .int (32 + enc)])), tys := s3.tys.push rtSp.ty }
  let frB2_9_raw : Frame := ({ callerSp with pending := none, sessions := callerSp.sessions.push (vSp, suspSp, #[]) }.setVal vSp (.ref (.cell cSp []))).succ
  have hszB2_9_raw : frB2_9_raw.env.size = b.values.size := by
    show ({ callerSp with pending := none, sessions := callerSp.sessions.push (vSp, suspSp, #[]) }.setVal vSp _).succ.env.size = b.values.size
    rw [succ_setVal_env_size]; exact hszB2_8
  have hfrB2_9R_raw : frB2_9_raw.roots = rootsArr :=
    hsetR_rv { callerSp with pending := none, sessions := callerSp.sessions.push (vSp, suspSp, #[]) } vSp h7B
      (hsetR_rv (x := .ref (.cell cBuf [])) frB2_7 vMB h7B hfrB2_7R)
  obtain ⟨frB2_9, hfrB2_9Eq, h9F, h9B, h9Blk, h9St, h9W, h9Pend, _, hszB2_9, h9Env, h9Sess, h9Bor, _⟩ :=
    frame_seal (fr := frB2_9_raw) (f := gN) (b := b) (blk := eT.block) (st := 9) (rs := rootsArr) (n := b.values.size)
      h7F h7B h7Blk (by show frB2_7.stmt + 1 + 1 = 9; omega) rfl rfl hfrB2_9R_raw hszB2_9_raw
  have h7BMap : frB2_7.borrows.map (·.2) = #[] := frameCopies_borrows_empty frB2_7 h7Cop0
  have h9SessEq : frB2_9.sessions = #[(vSp, suspSp, #[])] := by
    rw [h9Sess]
    show (frB2_7.sessions.push (vSp, suspSp, #[])) = _
    rw [h7Sess0]; rfl
  have h9BMap : frB2_9.borrows.map (·.2) = #[] := by
    rw [hfrB2_9Eq]; exact h7BMap
  have hS11 : Steps P (specHost regionLen creations) I ⟨frB2_8 :: rest⟩ s3 w2 ⟨frB2_9 :: rest⟩ s4 w2 := by
    rw [hfrB2_9Eq]
    exact steps_call_proj_yield
      (AtStmt.mk (h7B ▸ hnf) (by show frB2_7.body.blocks[frB2_7.block]? = _; rw [h7B, h7Blk]; exact hnb2_) (by show nb2.statements[frB2_7.stmt + 1]? = _; rw [h7St]; exact hSt2 8 _ rfl) rfl)
      hmaSp hspB hEntSp hStepsSp
  have hrel4 : StRel G2 s4 w2 st3 := StRel.pushCell_fresh hrel3_s3
  have hs4_cSp : s4.cells[cSp]? = some (some (.agg #[.ptr dst.addr, .int (32 + enc)])) := by
    simp [s4, cSp]
  obtain ⟨ti0, hti0⟩ := Option.isSome_iff_exists.mp hty0
  have ⟨ck0, inner0, hti0k⟩ : ∃ ck inner, ti0.kind = .capability ck inner := by
    unfold capTy at hc0; rw [hti0] at hc0
    cases hk : ti0.kind <;> simp [hk] at hc0; exact ⟨_, _, rfl⟩
  have hfrB2_9_0 : frB2_9.env[0]? = some (some (.ref ref0)) := by
    rw [h9Env]
    show ({ callerSp with pending := none, sessions := callerSp.sessions.push (vSp, suspSp, #[]) }.setVal vSp _).succ.env[0]? = _
    rw [succ_setVal_env_ne hvSp0]
    show frB2_8.env[0]? = _
    rw [succ_setVal_env_ne hvMB0]; exact h7_0
  have hfrB2_9_Sp : frB2_9.env[vSp]? = some (some (.ref (.cell cSp []))) := by
    rw [h9Env]
    exact succ_setVal_env_self (fr := { callerSp with pending := none, sessions := callerSp.sessions.push (vSp, suspSp, #[]) })
      (by show frB2_8.env.size > vSp; rw [hszB2_8]; exact hvSpLt)
  have hS12 : Steps P (specHost regionLen creations) I ⟨frB2_9 :: rest⟩ s4 w2
      ⟨(frB2_9.setVal vEvm (.ref (wholeRef (pinRef P inner0 ref0)))).succ :: rest⟩ s4 w2 := by
    obtain ⟨pb, pth, pty⟩ := plEvm; simp only at hplEvmB hplEvmP; subst hplEvmB
    have hpth : pth = #[] := Array.isEmpty_iff.mp hplEvmP; subst hpth
    exact steps_makeView_capTarget_plain
      (AtStmt.mk (h9B ▸ hnf) (by rw [h9B, h9Blk]; exact hnb2_) (by rw [h9St]; exact hSt2 9 _ rfl) h9W)
      (h9B.symm ▸ hv0_) hti0 hti0k hfrB2_9_0 hpr0 (by rw [hszB2_9]; exact hvEvmLt)
  let frB2_10 := (frB2_9.setVal vEvm (.ref (wholeRef (pinRef P inner0 ref0)))).succ
  have hszB2_10 : frB2_10.env.size = b.values.size := by rw [succ_setVal_env_size, hszB2_9]
  obtain ⟨viSp, tiSp, ckSp, stySp, hviSp, htiSp, htkSp⟩ := hasCapTargetDS_spec hcapSp
  have hS13 : Steps P (specHost regionLen creations) I ⟨frB2_10 :: rest⟩ s4 w2
      ⟨(frB2_10.setVal vMSp (.ref (.cell cSp []))).succ :: rest⟩ s4 w2 := by
    obtain ⟨pb, pth, pty⟩ := plSp; simp only at hplSpB hplSpP; subst hplSpB
    have hpth : pth = #[] := Array.isEmpty_iff.mp hplSpP; subst hpth
    exact steps_makeView_capTarget
      (AtStmt.mk (h9B ▸ hnf) (by show frB2_9.body.blocks[frB2_9.block]? = _; rw [h9B, h9Blk]; exact hnb2_) (by show nb2.statements[frB2_9.stmt + 1]? = _; rw [h9St]; exact hSt2 10 _ rfl) rfl)
      (h9B.symm ▸ hviSp) htiSp htkSp
      (by rw [succ_setVal_env_ne hvEvmSp]; exact hfrB2_9_Sp)
      (by rw [hszB2_10]; exact hvMSpLt)
  let frB2_11 := (frB2_10.setVal vMSp (.ref (.cell cSp []))).succ
  have hqPark : QuietB ({ frB2_11 with work := [], pending := some ⟨.define vR, #[]⟩ } :: rest) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨rfl, ?_, Option.isSome_iff_exists.mpr ⟨nb2, by show frB2_9.body.blocks[frB2_9.block]? = some nb2; rw [h9B, h9Blk]; exact hnb2_⟩⟩
      have h11S : frB2_11.sessions = #[(vSp, suspSp, #[])] := h9SessEq
      have h11B : frB2_11.borrows.map (·.2) = #[] := h9BMap
      simp [frameCopies, workCopies, sessionsCopies, h11S, h11B, hsuspSpCop]
    · exact hq c hc
  obtain ⟨oRb, hcRb, hbmRetCont⟩ := hbody_call_out hbmRet (by
    simp only [List.mapM_cons, List.mapM_nil, evalOp, haObjEnv6, Bind.bind, Option.bind, Pure.pure]; rfl)
  obtain ⟨hoRb, hExRb, hOutRb⟩ := returnBytes_sound (regionLen := regionLen) (creations := creations) (I := I)
    (off := 0) (len := 32 + enc) (cSl := cSp) (evmRef := wholeRef (pinRef P inner0 ref0)) (rest := { frB2_11 with work := [], pending := some ⟨.define vR, #[]⟩ } :: rest)
    hrbOk hrel4 hdstIn (by omega) (fun i hi => by simpa using hdstWr i hi) (by omega) hobj3 hwr0 hwr1 hld0 hld1
    (by simpa using hs4_cSp) hqPark hcRb
  cases oRb with
  | ret _ _ => cases hoRb
  | halt outRb =>
    cases hoRb
    subst hbmRetCont
    obtain ⟨heRb, hmaRb⟩ := mapM_args_2 (fr := frB2_11) haR
      (by rw [succ_setVal_env_ne hvMSpEvm]; exact succ_setVal_env_self (fr := frB2_9) (by rw [hszB2_9]; exact hvEvmLt))
      (succ_setVal_env_self (fr := frB2_10) (by rw [hszB2_10]; exact hvMSpLt))
    subst heRb
    have hrbBody : (bodyOf P rN).isSome = true := by
      unfold returnBytesOk at hrbOk
      split at hrbOk; swap; · cases hrbOk
      rename_i bR _ hbnR; rw [hbnR]; rfl
    obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exits
      (AtStmt.mk (h9B ▸ hnf) (by show frB2_9.body.blocks[frB2_9.block]? = _; rw [h9B, h9Blk]; exact hnb2_) (by show nb2.statements[frB2_9.stmt + 1 + 1]? = _; rw [h9St]; exact hSt2 11 _ rfl) rfl)
      hmaRb hrbBody hExRb
    have hS9' : Steps P (specHost regionLen creations) I ⟨frB2_5.succ :: rest⟩ s3 w2 ⟨frB2_7 :: rest⟩ s3 w2 := by rw [hfrB2_7Eq]; exact hS9
    have hMidN : Steps P (specHost regionLen creations) I ⟨frB2_2 :: rest⟩ s1 w ⟨frB2_11 :: rest⟩ s4 w2 :=
      hS5.trans (.step (by rw [hfrB2_4Eq]; exact hS6) (hS7.trans (hS8.trans (hS9'.trans (hS10.trans (hS11.trans (hS12.trans hS13)))))))
    exact ⟨_, _, m, sm, wm, hresRetH _ rfl, hMidN.trans hstEx, hExit,
      ⟨.stop (w2.memory.readWithPadding (dst.addr + 0) (32 + enc)) st3.world, rfl, .stop hOutRb⟩⟩

theorem returnValueDyn_sound {S : HSection} {P : Program} {regionLen : Nat}
    {creations : List (String × ByteArray)} {I : ExecutionEnv} {gU : String} {gN : FuncId}
    {spec : DynStringReturnSpec}
    {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} {o : FOut}
    {src : HeapEntry} {srcOff len enc : Nat} {arg0 : Value} {effects : Array (Nat × Ref)}
    {rest : List Frame}
    (hok : returnValueDynOk P S.module gU gN = some spec)
    (hrel : StRel G s w st) (hsrc : src ∈ G.heap)
    (hsFit : srcOff + enc ≤ src.len) (hencLt : enc < 2 ^ 256) (hsrcOffLt : srcOff < 2 ^ 256)
    (hsrcWr : ∀ j < enc, Written G src.block (srcOff + j))
    (hpe0 : PlainErasedArg arg0)
    (hbud : 32 + enc < 2 ^ 64 → st.heapReq + align32 (32 + enc) < heapBudget)
    (hq : QuietB rest)
    (hrun : ExecFunc S I gU [.agg [.ptr src.block srcOff, .int 256 len, .int 256 enc]] st o) :
    ∃ out e, o = .halt out ∧
      ExitsWith P (specHost regionLen creations) I gN
        #[arg0, .agg #[.ptr (src.addr + srcOff), .int len, .int enc]] effects rest s w e ∧
      OutMatches out e := by
  unfold returnValueDynOk at hok
  obtain ⟨f, huf, hok⟩ := Option.bind_eq_some_iff.mp hok
  obtain ⟨b, hbn, hok⟩ := Option.bind_eq_some_iff.mp hok
  cases hfp : f.params with
  | nil => rw [hfp] at hok; cases hok
  | cons p0 ps =>
    cases ps with
    | cons _ _ => rw [hfp] at hok; cases hok
    | nil =>
      obtain ⟨vStr, strTy⟩ := p0
      rw [hfp] at hok; dsimp only at hok
      obtain ⟨hstrTy, hok⟩ := guard_some hok
      obtain ⟨hbHdr, hok⟩ := guard_some hok
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at hbHdr
      obtain ⟨hbEnt, hbPC, hbBlks, hbInSz, hbRootsGe, hbNoFl, hbValsGe⟩ := hbHdr
      obtain ⟨hInOk, hok⟩ := guard_some hok
      cases hInL : b.inputs.toList with
      | nil => simp [hInL] at hInOk
      | cons i0 t1 =>
        cases t1 with
        | nil => simp [hInL] at hInOk
        | cons i1 t2 =>
          cases t2 with
          | cons _ _ => simp [hInL] at hInOk
          | nil =>
            cases hRL : b.roots.toList with
            | nil => simp [hInL, hRL] at hInOk
            | cons r0 restRoots =>
              cases hv0_ : b.values[0]? with
              | none => simp [hInL, hRL, hv0_] at hInOk
              | some vi0 =>
                rw [hInL, hRL, hv0_] at hInOk; dsimp only at hInOk
                simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at hInOk
                obtain ⟨hi0, ht0, hi1, ht1, hty0, hc0, hr0, htyR0, hncR0, hrestR⟩ := hInOk
                obtain ⟨b0, hb0Head, hr1⟩ := Option.bind_eq_some_iff.mp hok
                split at hr1; swap; · cases hr1
                rename_i bid1 hb0Phi hb0Term
                obtain ⟨hb0All, hr2⟩ := if_pos_some hr1
                obtain ⟨hb0NoDup, hr3⟩ := if_pos_some hr2
                obtain ⟨b1, hb1_, hr4⟩ := Option.bind_eq_some_iff.mp (opt_bind_some_eq hr3)
                split at hr4; swap; · cases hr4
                rename_i _ bidDyn hb1Phi hb1B hb1T
                obtain ⟨bDyn, hbDyn_, hr5⟩ := Option.bind_eq_some_iff.mp (opt_bind_some_eq hr4)
                split at hr5; swap; · cases hr5
                rename_i vB' bufTy' eU' aStr' bSp' hbDynPhi hbDynB hbDynT
                obtain ⟨hDynC, hr6⟩ := if_pos_some hr5
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hDynC
                obtain ⟨⟨hbufTy, haStr⟩, hvBNotSl⟩ := hDynC; subst aStr'
                obtain ⟨bSpan, hbSpan_, hr7⟩ := Option.bind_eq_some_iff.mp (opt_bind_some_eq hr6)
                split at hr7; swap; · cases hr7
                rename_i vP' aB0' vL' aB1' bSt' hbSpanPhi hbSpanB hbSpanT
                obtain ⟨hSpanC, hr8⟩ := if_pos_some hr7
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', and_assoc] at hSpanC
                obtain ⟨haB0, haB1, hvPNeB, hvLNeP, hvPNotSl, hvLNotSl⟩ := hSpanC
                subst aB0' aB1'
                obtain ⟨bStore, hbStore_, hr9⟩ := Option.bind_eq_some_iff.mp (opt_bind_some_eq hr8)
                split at hr9; swap; · cases hr9
                rename_i vSl slTy slTy' aP' aL' slTy'' aObj' aSl' bA' hbStorePhi hbStoreB hbStoreT
                obtain ⟨hStoreC, hr10⟩ := if_pos_some hr9
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at hStoreC
                obtain ⟨hslTy, hslTy', hslTy'', haP, haL, haSl, haObjIn, hvSlNeObj⟩ := hStoreC
                subst slTy' slTy'' aP' aL' aSl'
                obtain ⟨bAfter, hbAfter_, hr11⟩ := Option.bind_eq_some_iff.mp (opt_bind_some_eq hr10)
                split at hr11; swap; · cases hr11
                rename_i bR' hbAfterPhi hbAfterB hbAfterT
                obtain ⟨bRet, hbRet_, hr12⟩ := Option.bind_eq_some_iff.mp (opt_bind_some_eq hr11)
                split at hr12; swap; · cases hr12
                rename_i rU' aObj2 hbRetPhi hbRetB hbRetT
                obtain ⟨haObj2, hr13⟩ := if_pos_some hr12
                have haObj2Eq : aObj2 = aObj' := beq_iff_eq.mp haObj2; subst aObj2
                obtain ⟨nb0, hnb0_, hr14⟩ := Option.bind_eq_some_iff.mp (opt_bind_some_eq hr13)
                obtain ⟨hnb0P, hr15⟩ := guard_some hr14
                split at hr15; swap; · cases hr15
                rename_i sid0 vD cD sid1 vNot uD cnd _ eT hnb0St hnb0T
                obtain ⟨hnb0C, hr16⟩ := if_pos_some hr15
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hnb0C
                obtain ⟨hvDLt, hvNotLt, hvD0, hvNot0, hcD, huDV, hcndV, heTArgs⟩ := hnb0C
                obtain ⟨nb2, hnb2_, hr17⟩ := Option.bind_eq_some_iff.mp (opt_bind_some_eq hr16)
                obtain ⟨hnb2P, hr18⟩ := guard_some hr17
                split at hr18; swap; · cases hr18
                rename_i sid2 vLd pl0 md0 sid3 vF1 fLd sid4 vB csE eN aE eE sid5 vF2 fB
                  sid6 plBuf svB sidD1 vd1 sidD2 vd2 sid7 vMB plBuf' sid8 vSp csSp spN aSp eSp
                  sid9 vEvm plEvm sid10 vMSp plSp sid11 vR csR rN aR eR sid12 acc hnb2St hnb2T
                obtain ⟨hnb2C, hr19⟩ := if_pos_some hr18
                simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, and_assoc] at hnb2C
                obtain ⟨hvLdLt, hvF1Lt, hvBLt, hvF2Lt, hvMBLt, hvSpLt, hvEvmLt, hvMSpLt, hvRLt,
                  hvLd0, hvF10, hvB0, hvF20, hvMB0, hvSp0, hvEvmSp, hvMSpEvm,
                  hvBF1, hvF2B, hvF2F1, hvd1, hvd2, hcapSp,
                  hplBufK, hpl0B, hpl0P, hfLdV, haE, hfBV, hplBufEq, hplBufP, hplBuf'P, hsvBV,
                  hD1, hD2, hspOk, haSp, hplEvmB, hplEvmP, hplSpB, hplSpP, haR, haccEq⟩ := hnb2C
                obtain ⟨hSubOk, _⟩ := guard_some (opt_bind_some_eq hr19)
                clear hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr13 hr14 hr15 hr16 hr17 hr18 hr19 hok
                simp only [Bool.and_eq_true] at hSubOk
                obtain ⟨heraOk, hrbOk⟩ := hSubOk
                have hnf : NoFlags b := simpleNoFlags_noFlags hbNoFl
                have hInArr : b.inputs = #[i0, i1] := by cases h : b.inputs; simp [h] at hInL; subst hInL; rfl
                obtain ⟨ref0, s1, hpr0, hs1Sz, hs1Eq, hs1R0, hs1Rest, hEnt⟩ :=
                  enterReturnValueDyn (host := specHost regionLen creations) (I := I)
                    (arg0 := arg0) (xs1 := #[.ptr (src.addr + srcOff), .int len, .int enc]) (effects := effects)
                    hbn hbEnt hbPC hInArr hRL hi0 (inputTarget_beq_eq ht0) hi1 (inputTarget_beq_eq ht1) hv0_ hty0 hc0 hr0 htyR0 hncR0 hrestR hnf hpe0
                have hrel1 : StRel G s1 w st :=
                  hrel.cellsAgree fun e he => by
                    obtain ⟨_, hx, -⟩ := hrel.objs.cell e he
                    exact hs1Eq e.cell (Array.getElem?_eq_some_iff.mp hx).1
                let rootsArr : Array (Option Ref) :=
                  ((List.range b.roots.size).map (fun j => some (.cell (s.cells.size + j) []))).toArray
                let fr0 : Frame :=
                  ({ func := gN, body := b, block := 0, stmt := 0,
                     env := Array.replicate b.values.size none, roots := rootsArr,
                     borrows := #[], pending := none, sessions := #[],
                     flags := (b.drops.map (·.flags)).getD #[] } : Frame).setVal 0 (.ref ref0)
                have hszEnv : fr0.env.size = b.values.size := by simp [fr0, Frame.setVal]
                have hfr0_0 : fr0.env[0]? = some (some (.ref ref0)) := by
                  simp only [fr0, Frame.setVal]
                  exact getElem?_set!_self (by simp; omega)
                have hR0At : b.roots[0]? = some r0 := by rw [← Array.getElem?_toList, hRL]; rfl
                have hlocAllRV : ∀ i (hi : i < b.roots.size),
                    (match (b.roots[i]).kind with | .localSlot _ | .paramPlace _ => true | _ => false) = true := by
                  intro i hi
                  cases i with
                  | zero =>
                    have hg : b.roots[0] = r0 := Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans hR0At)
                    rw [hg]; exact hr0
                  | succ j =>
                    have hltJ : j < restRoots.length := by have := congrArg List.length hRL; simp at this; omega
                    have hg : b.roots[j + 1] = restRoots[j] := by
                      have : b.roots[j + 1]? = some restRoots[j] := by rw [← Array.getElem?_toList, hRL]; simp [hltJ]
                      exact Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans this)
                    rw [hg]
                    have hm := List.all_eq_true.mp hrestR restRoots[j] (List.getElem_mem hltJ)
                    cases hk : restRoots[j].kind <;> simp [hk] at hm ⊢
                have hfr0R : fr0.roots = rootsArr :=
                  setVal_roots_local (by simp [rootsArr]) hlocAllRV
                have hfr0_r : ∀ k < b.roots.size, fr0.roots[k]? = some (some (.cell (s.cells.size + k) [])) := by
                  intro k hk
                  rw [hfr0R]
                  simp [rootsArr, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hk]
                have hfr0Rsz : fr0.roots.size = b.roots.size := by rw [hfr0R]; simp [rootsArr]
                have hsetR_rv : ∀ (fr : Frame) (v : ValueId) {x : Value},
                    fr.body = b → fr.roots = rootsArr → (fr.setVal v x).succ.roots = rootsArr := by
                  intro fr v x hfb hfrR
                  show (fr.setVal v x).roots = rootsArr
                  rw [← hfrR]
                  exact setVal_roots_local (hfb ▸ hfrR ▸ hfr0R ▸ hfr0Rsz) (hfb ▸ hlocAllRV)
                have hSt0_0 : nb0.statements[0]? = some ⟨sid0, .define vD (.const cD)⟩ := by rw [← Array.getElem?_toList, hnb0St]; rfl
                have hSt0_1 : nb0.statements[1]? = some ⟨sid1, .define vNot (.unary .not uD)⟩ := by rw [← Array.getElem?_toList, hnb0St]; rfl
                have hSt0End : nb0.statements[2]? = none := by rw [← Array.getElem?_toList, hnb0St]; rfl
                have hS0 := step_define_constBool (P := P) (host := specHost regionLen creations) (I := I)
                  (rest := rest) (s := s1) (w := w)
                  (AtStmt.mk hnf hnb0_ hSt0_0 rfl) hcD (by rw [hszEnv]; exact hvDLt)
                let fr1 := (fr0.setVal vD (.bool true)).succ
                have hfr1R : fr1.roots = rootsArr := hsetR_rv fr0 vD rfl hfr0R
                have hviD : b.values[vD]? = some b.values[vD] := Array.getElem?_eq_getElem hvDLt
                have hS1 := steps_unary_not_bool (P := P) (host := specHost regionLen creations) (I := I)
                  (fr := fr1) (rest := rest) (s := s1) (w := w)
                  (AtStmt.mk hnf hnb0_ hSt0_1 rfl)
                  (by rw [huDV]; exact setVal_env_self (fr := fr0) (by rw [hszEnv]; exact hvDLt))
                  (by rw [huDV]; exact hviD)
                  (by simp [fr1, hszEnv]; exact hvNotLt)
                let fr2 := (fr1.setVal vNot (.bool false)).succ
                have hfr2R : fr2.roots = rootsArr := hsetR_rv fr1 vNot rfl hfr1R
                have hS2 : StepTo P (specHost regionLen creations) I ⟨fr2 :: rest⟩ s1 w
                    ⟨{ fr2 with block := eT.block, stmt := 0 } :: rest⟩ s1 w :=
                  step_branch_empty hnf rfl hnb0_ hSt0End hnb0T
                    (by rw [hcndV]; exact setVal_env_self (fr := fr1) (by simp [fr1, hszEnv]; exact hvNotLt))
                    rfl (by simp [Array.isEmpty_iff.mp heTArgs]) hnb2_ (Array.isEmpty_iff.mp hnb2P)
                let frB2_raw := { fr2 with block := eT.block, stmt := 0 }
                have hszB2_raw : frB2_raw.env.size = b.values.size := by
                  show ((fr0.setVal vD _).succ.setVal vNot _).succ.env.size = b.values.size
                  simp only [succ_setVal_env_size, hszEnv]
                obtain ⟨frB2, hfrB2Eq, hB2F, hB2B, hB2Blk, hB2St, hB2W, hB2Pend, hfrB2R, hszB2, hB2Env, hB2Sess, _, hB2Cop⟩ :=
                  frame_seal (fr := frB2_raw) (f := gN) (b := b) (blk := eT.block) (st := 0) (rs := rootsArr) (n := b.values.size)
                    rfl rfl rfl rfl rfl rfl hfr2R hszB2_raw
                have hB2_0 : frB2.env[0]? = some (some (.ref ref0)) := by
                  rw [hB2Env]; show fr2.env[0]? = _; rw [succ_setVal_env_ne hvNot0, succ_setVal_env_ne hvD0]; exact hfr0_0
                have hB2Cop0 : frameCopies frB2 = #[] := by
                  rw [hB2Cop]; simp [frameCopies, workCopies, sessionsCopies, frB2_raw, fr2, fr1, fr0, Frame.succ, Frame.setVal]
                have hSt2 : ∀ (k : Nat) (st_k : Statement),
                    ([⟨sid2, .define vLd (.load pl0 md0)⟩,
                      ⟨sid3, .define vF1 (.forward fLd)⟩,
                      ⟨sid4, .define vB (.call csE eN aE eE)⟩,
                      ⟨sid5, .define vF2 (.forward fB)⟩,
                      ⟨sid6, .store plBuf svB⟩,
                      ⟨sidD1, .drop (.value vd1)⟩,
                      ⟨sidD2, .drop (.value vd2)⟩,
                      ⟨sid7, .define vMB (.makeView plBuf' .read)⟩,
                      ⟨sid8, .define vSp (.call csSp spN aSp eSp)⟩,
                      ⟨sid9, .define vEvm (.makeView plEvm .read)⟩,
                      ⟨sid10, .define vMSp (.makeView plSp .read)⟩,
                      ⟨sid11, .define vR (.call csR rN aR eR)⟩,
                      ⟨sid12, .«end» acc⟩] : List Statement)[k]? = some st_k →
                    nb2.statements[k]? = some st_k := by
                  intro k st_k h; rw [← Array.getElem?_toList, hnb2St]; exact h
                have hS3 : Steps P (specHost regionLen creations) I ⟨frB2 :: rest⟩ s1 w
                    ⟨(frB2.setVal vLd (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])).succ :: rest⟩ s1 w := by
                  obtain ⟨pb, pth, pty⟩ := pl0; simp only at hpl0B hpl0P; subst hpl0B
                  have hpth : pth = #[] := Array.isEmpty_iff.mp hpl0P; subst hpth
                  exact steps_load_rootK
                    (AtStmt.mk (hB2B ▸ hnf) (by rw [hB2B, hB2Blk]; exact hnb2_) (by rw [hB2St]; exact hSt2 0 _ rfl) hB2W)
                    (hB2B.symm ▸ hR0At) (by rw [hfrB2R, ← hfr0R]; exact hfr0_r 0 (by omega)) hs1R0
                    (by rw [hszB2]; exact hvLdLt)
                let frB2_1 := (frB2.setVal vLd (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])).succ
                have hszB2_1 : frB2_1.env.size = b.values.size := by rw [succ_setVal_env_size, hszB2]
                have hfrB2_1R : frB2_1.roots = rootsArr := hsetR_rv frB2 vLd hB2B hfrB2R
                have hS4 := step_define_forward (P := P) (host := specHost regionLen creations) (I := I)
                  (fr := frB2_1) (rest := rest) (s := s1) (w := w)
                  (AtStmt.mk (hB2B ▸ hnf) (by show frB2.body.blocks[frB2.block]? = _; rw [hB2B, hB2Blk]; exact hnb2_) (by show nb2.statements[frB2.stmt + 1]? = _; rw [hB2St]; exact hSt2 1 _ rfl) rfl)
                  (by rw [hfLdV]; exact succ_setVal_env_self (fr := frB2) (by rw [hszB2]; exact hvLdLt))
                  (by rw [hszB2_1]; exact hvF1Lt)
                let frB2_2_raw := (frB2_1.setVal vF1 (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])).succ
                have hszB2_2_raw : frB2_2_raw.env.size = b.values.size := by rw [succ_setVal_env_size, hszB2_1]
                have hfrB2_2R_raw : frB2_2_raw.roots = rootsArr := hsetR_rv frB2_1 vF1 hB2B hfrB2_1R
                obtain ⟨frB2_2, hfrB2_2Eq, h2F, h2B, h2Blk, h2St, h2W, h2Pend, hfrB2_2R, hszB2_2, h2Env, h2Sess, _, h2Cop⟩ :=
                  frame_seal (fr := frB2_2_raw) (f := gN) (b := b) (blk := eT.block) (st := 2) (rs := rootsArr) (n := b.values.size)
                    hB2F hB2B hB2Blk (by show frB2.stmt + 1 + 1 = 2; omega) rfl hB2Pend hfrB2_2R_raw hszB2_2_raw
                have h2_0 : frB2_2.env[0]? = some (some (.ref ref0)) := by
                  rw [h2Env, succ_setVal_env_ne hvF10, succ_setVal_env_ne hvLd0]; exact hB2_0
                have h2_F1 : frB2_2.env[vF1]? = some (some (.agg #[.ptr (src.addr + srcOff), .int len, .int enc])) := by
                  rw [h2Env]; exact succ_setVal_env_self (fr := frB2_1) (by rw [hszB2_1]; exact hvF1Lt)
                have h2Cop0 : frameCopies frB2_2 = #[] := by
                  rw [h2Cop, frameCopies_succ_setVal rfl, frameCopies_succ_setVal hB2W]; exact hB2Cop0
                have hPreN : Steps P (specHost regionLen creations) I ⟨fr0 :: rest⟩ s1 w ⟨frB2_2 :: rest⟩ s1 w :=
                  .step hS0 (hS1.trans (.step (by rw [hfrB2Eq]; exact hS2) (hS3.trans (.single (by rw [hfrB2_2Eq]; exact hS4)))))
                cases hrun with
                | mk hf' he0 hbind hblks =>
                  rw [huf] at hf'; cases hf'
                  rw [hb0Head] at he0; cases he0
                  rw [hfp] at hbind
                  have henv0 := bindVals_one_eq hbind; subst henv0
                  have hb0In : f.block? b0.id = some b0 := by
                    cases hbl : f.blocks with
                    | nil => rw [hbl] at hb0Head; cases hb0Head
                    | cons x xs =>
                      rw [hbl] at hb0Head; cases hb0Head
                      simp [HFunc.block?, hbl]
                  obtain ⟨bo0, hbm0, hres0⟩ := hblocks_step_body hb0In hb0Phi hblks
                  obtain ⟨env1, st1, hbo0, hst1Req, hst1Sz, hst1Blks, hrel_st1, hvStr1, hObjs1⟩ :=
                    exec_objAllocs_pair64 hb0All hb0NoDup hrel1 hbm0
                  subst hbo0
                  have hblks1 := hblocks_jump_next hb0Term hres0
                  obtain ⟨bo1, hbm1, hres1⟩ := hblocks_step_body hb1_ hb1Phi hblks1
                  rw [hb1B] at hbm1; have hbo1 := hbody_nil_eq hbm1; subst hbo1
                  rcases hres1 with ⟨d1, ht1', hblksDyn⟩ | ⟨_, ht1', _⟩ | ⟨_, ht1', _⟩
                  swap; · rw [hb1T] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht1'
                  swap; · rw [hb1T] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht1'
                  rw [hb1T] at ht1'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht1'; subst d1
                  obtain ⟨boDyn, hbmDyn, hresDyn⟩ := hblocks_step_body hbDyn_ hbDynPhi hblksDyn
                  rw [hbDynB] at hbmDyn
                  have hvStr1Eq : env1[vStr]? = some (.agg [.ptr src.block srcOff, .int 256 len, .int 256 enc]) := by
                    rw [hvStr1]; simp
                  obtain ⟨heEra, hmaEra⟩ := mapM_args_1 (fr := frB2_2) haE h2_F1
                  subst heEra
                  have heraBody : (bodyOf P eN).isSome = true := by
                    unfold encodeReturnAllocDynOk at heraOk
                    split at heraOk; swap; · cases heraOk
                    rename_i bE _ _ _ hbnE; rw [hbnE]; rfl
                  have hbud1 : 32 + enc < 2 ^ 64 → st1.heapReq + align32 (32 + enc) < heapBudget := by
                    rw [hst1Req]; exact hbud
                  obtain ⟨oEra, hcEra, hbmDynCont⟩ := hbody_call_out hbmDyn (by
                    simp only [List.mapM_cons, List.mapM_nil, evalOp, hvStr1Eq, Bind.bind, Option.bind, Pure.pure]; rfl)
                  have hEra := encodeReturnAllocDyn_sound (regionLen := regionLen) (creations := creations) (I := I)
                    (rest := { frB2_2 with work := [], pending := some ⟨.define vB, #[]⟩ } :: rest)
                    heraOk hrel_st1 hsrc hsFit hencLt hsrcOffLt hsrcWr hbud1 hcEra
                  cases oEra with
                  | halt outEra =>
                    subst hbmDynCont
                    by_cases h64 : 32 + enc < 2 ^ 64
                    · obtain ⟨_, _, _, _, _, ho, _⟩ := hEra.1 h64; cases ho
                    push Not at h64
                    by_cases h256 : 32 + enc < 2 ^ 256
                    · obtain ⟨ho, hEx⟩ := (hEra.2 h64).1 h256
                      cases ho
                      obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exits
                        (AtStmt.mk (h2B ▸ hnf) (by rw [h2B, h2Blk]; exact hnb2_) (by rw [h2St]; exact hSt2 2 _ rfl) h2W) hmaEra heraBody hEx
                      exact ⟨_, .panic 65, hresDyn, .inr ⟨fr0, s1, w, m, sm, wm, hEnt, hPreN.trans hstEx, hExit⟩, ⟨_, rfl, .panic 65⟩⟩
                    · push Not at h256
                      obtain ⟨ho, hEx⟩ := (hEra.2 h64).2 h256
                      cases ho
                      obtain ⟨m, sm, wm, hstEx, hExit⟩ := steps_call_body_exits
                        (AtStmt.mk (h2B ▸ hnf) (by rw [h2B, h2Blk]; exact hnb2_) (by rw [h2St]; exact hSt2 2 _ rfl) h2W) hmaEra heraBody hEx
                      exact ⟨_, .panic 17, hresDyn, .inr ⟨fr0, s1, w, m, sm, wm, hEnt, hPreN.trans hstEx, hExit⟩, ⟨_, rfl, .panic 17⟩⟩
                  | ret valsEra stEra =>
                    obtain ⟨env2, hbvDyn, hbmDyn'⟩ := hbmDynCont
                    by_cases h64 : 32 + enc < 2 ^ 64
                    swap
                    · push Not at h64
                      by_cases h256 : 32 + enc < 2 ^ 256
                      · obtain ⟨ho, _⟩ := (hEra.2 h64).1 h256; cases ho
                      · push Not at h256; obtain ⟨ho, _⟩ := (hEra.2 h64).2 h256; cases ho
                    obtain ⟨dst, G2, s2, w2, st2, hoEra, hdstIn, hdstLen, hdstWr, hst2Req, _,
                      hG2Objs, hG2Frz, hst2Blks, hG2le, hs2Sz, hs2Eq, hrel2, hEraN⟩ := hEra.1 h64
                    injection hoEra with hvalsEra hstEra
                    rw [hvalsEra] at hbvDyn
                    rw [hstEra] at hbmDyn'
                    have henv2 := bindVals_one_eq hbvDyn; subst henv2
                    have hboDyn := hbody_nil_eq hbmDyn'; subst hboDyn
                    have hblksSpan := hblocks_jump_next hbDynT hresDyn
                    obtain ⟨objBlk, env6, st3, boRet, hobjEnv5, hrel3, hobj3, hwr0, hwr1, hld0, hld1, hbmRet, hresRetH⟩ :=
                      returnValueDyn_spanStore (b0 := b0) hblksSpan
                        hbSpan_ hbSpanPhi hbSpanB hbSpanT hbStore_ hbStorePhi hbStoreB hbStoreT
                        hbAfter_ hbAfterPhi hbAfterB hbAfterT hbRet_ hbRetPhi hbRetB
                        hvPNeB hvLNeP hvSlNeObj hslTy haObjIn hvBNotSl hvPNotSl hvLNotSl
                        hObjs1 hst2Blks hrel hrel2 hG2Objs h64
                    cases hpb : plBuf.base <;> try (simp [hpb] at hplBufK; done)
                    rename_i kBuf
                    simp only [hpb, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hplBufK
                    obtain ⟨hkBufLt, _⟩ := hplBufK
                    have hRBufAt : b.roots[kBuf]? = some b.roots[kBuf] := Array.getElem?_eq_getElem hkBufLt
                    have hfr0_rA : ∀ k < b.roots.size, rootsArr[k]? = some (some (.cell (s.cells.size + k) [])) := by
                      intro k hk; rw [← hfr0R]; exact hfr0_r k hk
                    have h2Sess0 : frB2_2.sessions = #[] := by
                      rw [h2Sess]; change frB2.sessions = #[]; rw [hB2Sess]; rfl
                    obtain ⟨out, e, m, sm, wm, hoH, hMidEx, hExit, hOutM⟩ :=
                      returnValueDyn_finish (S := S) (P := P) (regionLen := regionLen) (creations := creations)
                        (I := I) (G2 := G2) (s := s) (s1 := s1) (s2 := s2) (w := w) (w2 := w2) (st3 := st3)
                        (src := src) (dst := dst) (objBlk := objBlk) (aObj' := aObj') (ref0 := ref0)
                        (env6 := env6) (boRet := boRet) (frB2_2 := frB2_2) (rootsArr := rootsArr)
                        (rest := rest) (eT := eT) (kBuf := kBuf) (rtBuf := b.roots[kBuf])
                        hnf hnb2_ hSt2 h2F h2B h2Blk h2St h2W h2Pend h2Sess0 hfrB2_2R hszB2_2 h2_0 hpr0 h2_F1 h2Cop0
                        hfr0_rA hsetR_rv hRL hv0_ hty0 hc0
                        hvF1Lt hvBLt hvF2Lt hvMBLt hvSpLt hvEvmLt hvMSpLt
                        hvB0 hvF20 hvMB0 hvSp0 hvEvmSp hvMSpEvm hvBF1 hvF2F1 hvF2B
                        hfBV hsvBV hvd1 hvd2 hD1 hD2 hpb hplBufP hplBufEq hplBuf'P hkBufLt hRBufAt
                        hplEvmB hplEvmP hplSpB hplSpP hcapSp haSp haR hmaEra rfl heraBody hEraN
                        hspOk hrbOk hrel3 hG2Objs hrel hdstIn hdstLen hdstWr h64
                        hobj3 hwr0 hwr1 hld0 hld1 hs1Sz hs2Sz hq hobjEnv5 hbmRet hresRetH
                    exact ⟨out, e, hoH, .inr ⟨fr0, s1, w, m, sm, wm, hEnt, hPreN.trans hMidEx, hExit⟩, hOutM⟩

/-- Whole-function recognizer for `<Evm as ContractHost>::return_value<Sol, DynString>`. -/
def returnValueDynRecOk (B : Budgets) (P : Program) (U : HModule) (r : FnRec) : Bool :=
  !B.isEmpty && decide (2 ^ 64 ≤ budgetOf B r.symbol) &&
  match r.origin, r.params, r.ret with
  | .body fid [.erased, .dynString] false, [⟨.param 1, .dynString⟩], .erased =>
    (returnValueDynOk P U r.symbol fid).isSome
  | _, _, _ => false

theorem returnValueDynRecOk_body {B : Budgets} {P : Program} {U : HModule} {r : FnRec}
    (h : returnValueDynRecOk B P U r = true) :
    ∃ f func owner proj dimpl res body,
      r.func? = some f ∧ P.funcs[f]? = some func ∧ func.kind = .body owner proj dimpl res body := by
  unfold returnValueDynRecOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, hmatch⟩ := h
  split at hmatch; swap; · cases hmatch
  rename_i fid horig hparams hret
  obtain ⟨spec, hspec⟩ := Option.isSome_iff_exists.mp hmatch
  unfold returnValueDynOk at hspec
  obtain ⟨_, _, hrest⟩ := Option.bind_eq_some_iff.mp hspec
  obtain ⟨b, hbn, _⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨func, owner, proj, dimpl, res, hfunc, hkind⟩ := bodyOf_func_kind hbn
  exact ⟨fid, func, owner, proj, dimpl, res, b, by simp [FnRec.func?, horig], hfunc, hkind⟩

private theorem returnValueDynOk_isErasedCapParam {P : Program} {U : HModule} {r : FnRec}
    {fid : FuncId} {spec : DynStringReturnSpec}
    (hfid : r.func? = some fid)
    (hparams : r.params = [⟨.param 1, .dynString⟩])
    (hspec : returnValueDynOk P U r.symbol fid = some spec) :
    isErasedCapParamP P r 0 = true := by
  unfold returnValueDynOk at hspec
  obtain ⟨fU, _, hrest⟩ := Option.bind_eq_some_iff.mp hspec
  obtain ⟨b, hbn, hrest⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨func, owner, proj, dimpl, res, hfunc, hkind⟩ := bodyOf_func_kind hbn
  have hfind : ((r.params.find? (·.input == .param 0)).map (·.cls)).getD .erased == .erased := by
    simp [hparams]
  unfold isErasedCapParamP isErasedCapParam
  rw [hfid, Option.bind_some, hfunc]; dsimp only
  rw [hkind]; dsimp only
  rw [Bool.and_eq_true]
  refine ⟨hfind, ?_⟩
  cases hfp : fU.params with
  | nil => rw [hfp] at hrest; cases hrest
  | cons p0 ps =>
    cases ps with
    | cons _ _ => rw [hfp] at hrest; cases hrest
    | nil =>
      rw [hfp] at hrest; dsimp only at hrest
      obtain ⟨_, hrest⟩ := guard_some hrest
      obtain ⟨_, hrest⟩ := guard_some hrest
      obtain ⟨hInOk, _⟩ := guard_some hrest
      cases hInL : b.inputs.toList with
      | nil => simp [hInL] at hInOk
      | cons i0 t1 =>
        cases t1 with
        | nil => simp [hInL] at hInOk
        | cons i1 t2 =>
          cases t2 with
          | cons _ _ => simp [hInL] at hInOk
          | nil =>
            cases hRL : b.roots.toList with
            | nil => simp [hInL, hRL] at hInOk
            | cons r0 restRoots =>
              cases hv0_ : b.values[0]? with
              | none => simp [hInL, hRL, hv0_] at hInOk
              | some vi0 =>
                rw [hInL, hRL, hv0_] at hInOk; dsimp only at hInOk
                simp only [Bool.and_eq_true, and_assoc] at hInOk
                obtain ⟨hi0, ht0, _, _, hty0, hc0, _, _, _, _⟩ := hInOk
                obtain ⟨ti0, hti0⟩ := Option.isSome_iff_exists.mp hty0
                have ⟨ck0, inner0, hti0k⟩ : ∃ ck inner, ti0.kind = .capability ck inner := by
                  unfold capTy at hc0; rw [hti0] at hc0
                  cases hk : ti0.kind <;> simp [hk] at hc0; exact ⟨_, _, rfl⟩
                have hki0 : ∃ m, i0.input = .param 0 m false := by
                  cases h : i0.input with
                  | effect _ => rw [h] at hi0; cases hi0
                  | param idx m fl =>
                    rw [h] at hi0
                    cases idx with
                    | succ _ => cases hi0
                    | zero => cases fl with | true => cases hi0 | false => exact ⟨m, rfl⟩
                obtain ⟨m0, hki0⟩ := hki0
                have hIn0Lt : 0 < b.inputs.size := by have := congrArg List.length hInL; simp at this; omega
                have hi0Get : ∀ h, b.inputs[0]'h = i0 := by
                  intro h
                  have : b.inputs[0]? = some i0 := by rw [← Array.getElem?_toList, hInL]; rfl
                  exact Option.some.inj ((Array.getElem?_eq_getElem h).symm.trans this)
                rw [Array.any_iff_exists]
                refine ⟨0, hIn0Lt, ?_⟩
                rw [hi0Get hIn0Lt, hki0, inputTarget_beq_eq ht0]
                simp [hv0_, hti0, hti0k, hIn0Lt]

theorem returnValueDynRec_sound {B : Budgets} {P : Program} {S : HSection} {r : FnRec} {fid : FuncId}
    {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}
    {vs : List Fe.Sonatina.H.Val} {hs : Fe.Sonatina.H.State} {o : FOut}
    {G : W} {s : InterpState} {w : World} {args : Array Value} {effects : Array (Nat × Ref)} {rest : List Frame}
    (hok : returnValueDynRecOk B P S.module r = true)
    (hfid : r.func? = some fid)
    (hbd : budgetOf B r.symbol > 0 → G.req0 + G.spent + budgetOf B r.symbol < heapBudget)
    (ha : ArgsRelB G s r args effects vs)
    (hec : !B.isEmpty = true → ErasedCapsRel P r args)
    (hrel : StRel G s w hs)
    (hrun : ExecFunc S I r.symbol vs hs o) :
    (∀ vals hs', o = .ret vals hs' → ∃ G' v s' w', G ≤ G' ∧ G'.spent ≤ G.spent + budgetOf B r.symbol ∧
        CellsKeep s.cells.size s s' G G' ∧
        ReturnsTo P (specHost regionLen creations) I fid args effects rest s w v s' w' ∧
        ValRel G' s' r.ret v vals.head? ∧ StRel G' s' w' hs') ∧
    (∀ out, o = .halt out → QuietB rest → ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
        OutMatches out e) := by
  unfold returnValueDynRecOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hBne, hbudGe⟩, hmatch⟩ := hok
  split at hmatch; swap; · cases hmatch
  rename_i fid' horig hparams hret
  have hfidEq : fid' = fid := by simp [FnRec.func?, horig] at hfid; exact hfid
  subst fid'
  obtain ⟨spec, hspec⟩ := Option.isSome_iff_exists.mp hmatch
  have ⟨hargsSz, hvsLen⟩ : args.size = 2 ∧ vs.length = 1 := by
    have h1 := ha.1; have h2 := ha.2.1
    simp [FnRec.arity, horig, hparams] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨arg0, arg1, hargsEq⟩ : ∃ a0 a1, args = #[a0, a1] := by
    have hlen : args.toList.length = 2 := by simpa using hargsSz
    cases h : args.toList with
    | nil => simp [h] at hlen
    | cons a0 tl =>
      cases tl with
      | nil => simp [h] at hlen
      | cons a1 tl2 =>
        cases tl2 with
        | cons _ _ => simp [h] at hlen
        | nil => exact ⟨a0, a1, by cases args; simp at h; subst h; rfl⟩
  obtain ⟨vStrU, hvsEq⟩ : ∃ v, vs = [v] := by
    cases vs with
    | nil => simp at hvsLen
    | cons v tl => cases tl with | nil => exact ⟨v, rfl⟩ | cons _ _ => simp at hvsLen
  subst hargsEq hvsEq
  have hvr1 : ValRel G s .dynString arg1 (some vStrU) := by
    have h := ha.2.2.1 0 ⟨.param 1, .dynString⟩ vStrU (by simp [hparams]) rfl
    simpa [InputRelB] using h
  cases arg1 with
  | agg xs =>
    cases vStrU with
    | agg ys =>
      obtain ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs, hys, heIn, hblk, hp, hlen, henc, _, hfit, hencLt, hwr⟩ := hvr1
      subst hxs hys hblk hp hlen henc
      have hpe0 : PlainErasedArg arg0 :=
        hec hBne 0 arg0 (returnValueDynOk_isErasedCapParam hfid hparams hspec) rfl
      have hbud32 : 32 + encSizeU < 2 ^ 64 → hs.heapReq + align32 (32 + encSizeU) < heapBudget := by
        intro h64
        have hreq := hrel.req
        have hpos : budgetOf B r.symbol > 0 := by omega
        have hlt := hbd hpos
        have hal : align32 (32 + encSizeU) ≤ 2 ^ 64 := by
          unfold align32; omega
        omega
      have hoffLt : off < 2 ^ 256 := by
        have hmem := hrel.heap.memLt
        have hrng := (hrel.heap.inMem e heIn).2
        simp only [UInt256.size] at hmem; omega
      refine ⟨fun vals hs' heq => ?_, fun out heq hq => ?_⟩
      · obtain ⟨out', _, hhalt, _, _⟩ := returnValueDyn_sound (regionLen := regionLen) (creations := creations) (I := I)
          (effects := effects) (rest := []) hspec hrel heIn hfit hencLt hoffLt hwr hpe0 hbud32 quietB_nil hrun
        rw [hhalt] at heq; cases heq
      · obtain ⟨out', ev, hhalt, hEx, hOut⟩ := returnValueDyn_sound (regionLen := regionLen) (creations := creations) (I := I)
          (effects := effects) (rest := rest) hspec hrel heIn hfit hencLt hoffLt hwr hpe0 hbud32 hq hrun
        rw [heq] at hhalt; cases hhalt
        exact ⟨ev, hEx, hOut⟩
    | _ => simp [ValRel] at hvr1
  | ref r' => cases r' <;> cases vStrU <;> simp [ValRel] at hvr1
  | _ => cases vStrU <;> simp [ValRel] at hvr1

end Fe.Link2.DynString
