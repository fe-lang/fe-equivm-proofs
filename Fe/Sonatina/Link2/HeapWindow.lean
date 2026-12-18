import Fe.Sonatina.Link2.HeapCall
import Fe.Sonatina.Link2.HeapObj
import Fe.Sonatina.Link2.HeapNewObj
import Fe.Sonatina.Link2.HeapRun
import Fe.Sonatina.Link2.MappingSlotBody

/-!
# The memory slice a projection lends to a call

`mapping_slot` hashes its buffer by a slice of it: the body calls the projection `MemSlice::from_raw_parts`, refers to
the slice it yields, calls `keccak256` on that and ends the projection, while U stores the slice in an object the
prologue made for it and calls its `keccak256` on that (`windowOk`).  The projection's session is open meanwhile, which
no other rule allows, so the four statements are one step of the walk.  The slice's cell is put in the object where the
window begins: the object held nothing the checker's state speaks of (`ValRel.noObj`).
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HTerm HEnv HFunc HBlock HModule HSection BOut FOut MByte stepTerm bindVals evalOp
  ExecBody ExecBlocks ExecFunc)

/-! ## The spec's steps -/

theorem frameCopies_nil {fr : Frame} (hw : fr.work = []) (hp : fr.pending = none) (hs : fr.sessions = #[])
    (hb : fr.borrows = #[]) : frameCopies fr = #[] := by
  cases fr
  simp_all [frameCopies, workCopies, sessionsCopies]

section Steps

variable {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv}

/-- `Fold.steps_return`, the caller holding a session. -/
theorem steps_returnS {host : Fe.Host.Host Env World} {frR c : Frame} {v : ValueId} {x : Value} {rest : List Frame}
    {s : InterpState} {w : World} {blk : Block} {st : Statement} (hat : AtReturn frR x) (hp : c.pending = none)
    (hc : AtStmt c blk st) (hv : v < c.env.size) :
    Steps P host I ⟨frR :: { c with work := [], pending := some ⟨.define v, #[]⟩ } :: rest⟩ s w
      ⟨(c.setVal v x).succ :: rest⟩ s w := by
  obtain ⟨hw, hss, hbr, hf, rblk, ret, hrb, hrs, ht, hrv⟩ := hat
  have heq : (({ c with work := [.define v x], pending := none } : Frame).setVal v x).succ = (c.setVal v x).succ := by
    cases c
    simp only at hp
    subst hp
    rfl
  have h3 := stepTo_define P host I (fr := { c with work := [.define v x], pending := none }) (rest := rest) (s := s)
    (w := w) hc.flags hc.block hc.stmt rfl hv
  rw [heq] at h3
  refine .step (m₁ := ⟨{ c with work := [.storeBacks [], .define v x], pending := none } :: rest⟩) (s₁ := s)
    (w₁ := w) ?_ (.step (m₁ := ⟨{ c with work := [.define v x], pending := none } :: rest⟩) (s₁ := s) (w₁ := w) ?_
    (.single h3))
  · unfold StepTo
    simp only [Sem.step, hrb, expectSome_some, pure_bind, hw, hrs, go_bind, hf, ht, execTerminator, hss, hbr,
      Array.isEmpty_empty, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
    cases ret with
    | none =>
      simp only [RetVal] at hrv
      subst hrv
      rfl
    | some op =>
      simp only [RetVal] at hrv
      simp only [Frame.value, hrv]
      rfl
  · unfold StepTo
    simp only [Sem.step, hc.block, expectSome_some, pure_bind, stepWork]
    rfl

/-- The frame after the projection and the reference to what it lends, but for the session. -/
def lentFrame (fr : Frame) (p q : ValueId) (cid : Nat) : Frame :=
  ((fr.setVal p (.ref (.cell cid []))).succ.setVal q (.ref (.cell cid []))).succ

/-- The four statements: the projection `g` lends the slice at the new cell, `q` refers to it, and what `f` gives of
    `q` is `v`, the projection at its end again. -/
theorem steps_window {fr : Frame} {blk : Block} {id₀ id₁ id₂ id₃ : Nat} {p q v : ValueId} {g f : FuncId}
    {sg sf : String} {x₀ x₁ x₂ : Fe.IR.Operand} {ty inner : TypeId} {acc : Fe.IR.ViewAccess} {vi : Fe.IR.ValueInfo}
    {ti : Fe.IR.TypeInfo} {ck : Fe.IR.CapabilityKind} {addr len : Nat} {func : Func} {owner : Owner} {proj dimpl : Bool}
    {res : TypeId} {body : Body} {s : InterpState} {w : World} (rest : List Frame) (hfr : Fold.FrOk fr)
    (hb : fr.body.blocks[fr.block]? = some blk)
    (h₀ : blk.statements[fr.stmt]? = some ⟨id₀, .define p (.call sg g #[x₀, x₁] #[])⟩)
    (h₁ : blk.statements[fr.stmt + 1]? = some ⟨id₁, .define q (.makeView ⟨.capabilityTarget p, #[], ty⟩ acc)⟩)
    (h₂ : blk.statements[fr.stmt + 2]? = some ⟨id₂, .define v (.call sf f #[x₂] #[])⟩)
    (h₃ : blk.statements[fr.stmt + 3]? = some ⟨id₃, .end p⟩)
    (hg : fromRawPartsNOk P g = true) (hf : P.funcs[f]? = some func) (hk : func.kind = .body owner proj dimpl res body)
    (hv₀ : fr.env[x₀.value]? = some (some (.ptr addr))) (hv₁ : fr.env[x₁.value]? = some (some (.int len)))
    (hx₂ : x₂.value = q) (hp : p < fr.env.size) (hq : q < fr.env.size) (hv : v < fr.env.size) (hpq : p ≠ q)
    (hvi : fr.body.values[p]? = some vi) (hti : P.types[vi.ty]? = some ti) (hck : ti.kind = .capability ck inner) :
    ∃ (T : TypeId) (susp : Frame), let cid := s.cells.size
      let s₁ : InterpState := { s with cells := s.cells.push (some (.agg #[.ptr addr, .int len])), tys := s.tys.push T }
      let frC : Frame := { lentFrame fr p q cid with sessions := #[(p, susp, #[])] }
      (∀ fr₀ s₀ w₀, EnterOk P (specHost regionLen creations) I f #[.ref (.cell cid [])] #[] s₁ w fr₀ s₀ w₀ →
        Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w
          ⟨fr₀ :: { frC with work := [], pending := some ⟨.define v, #[]⟩ } :: rest⟩ s₀ w₀) ∧
      (QuietB rest → QuietB ({ frC with work := [], pending := some ⟨.define v, #[]⟩ } :: rest)) ∧
      (∀ e, (((enter P (specHost regionLen creations) f #[.ref (.cell cid [])] #[]).run s₁).run).exec I w =
          some (.error e) →
        ∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s' w' ∧
          StepExits P (specHost regionLen creations) I m s' w' e) ∧
      ∀ frR x s' w', AtReturn frR x →
        Steps P (specHost regionLen creations) I
          ⟨frR :: { frC with work := [], pending := some ⟨.define v, #[]⟩ } :: rest⟩ s' w'
          ⟨((lentFrame fr p q cid).setVal v x).succ.succ :: rest⟩ s' w' := by
  have hat₀ : AtStmt fr blk ⟨id₀, .define p (.call sg g #[x₀, x₁] #[])⟩ := ⟨hfr.flags, hb, h₀, hfr.work⟩
  have hargs : (#[x₀, x₁] : Array Fe.IR.Operand).mapM (fun o => fr.value o.value) =
      (pure #[.ptr addr, .int len] : InterpM Env World (Array Value)) := by
    simp [Array.mapM_eq_mapM_toList, Frame.value, hv₀, hv₁]
  obtain ⟨rt, susp, hsc, ⟨fr₀, hent, hopen⟩, hclose⟩ := fromRawPartsN_soundQ (regionLen := regionLen)
    (creations := creations) (I := I) (gN := g) (caller := { fr with work := [], pending := some ⟨.define p, #[]⟩ })
    (resV := p) (addr := addr) (len := len) (s := s) (w := w) (rest := rest) hg rfl
    (by simp [hfr.sessions]) hp hfr.flags ⟨blk, _, hb, h₀⟩
  refine ⟨rt.ty, susp, ?_⟩
  intro cid s₁ frC
  have hbg : (nBodyOf P g).isSome = true := by
    unfold fromRawPartsNOk at hg
    split at hg
    · cases hg
    · next h => simp [h]
  let fr₁ : Frame := { (fr.setVal p (.ref (.cell cid []))).succ with sessions := #[(p, susp, #[])] }
  have hfr₁ : (({ ({ fr with work := [], pending := some ⟨.define p, #[]⟩ } : Frame) with
      pending := none, sessions := fr.sessions.push (p, susp, #[]) } : Frame).setVal p (.ref (.cell cid []))).succ =
      fr₁ := by
    have h1 := hfr.pending
    have h2 := hfr.sessions
    simp only [fr₁]
    cases fr
    simp only at h1 h2
    subst h1 h2
    rfl
  have st₀ := steps_call_proj_yield hat₀ hargs hbg hent hopen
  rw [show ({ ({ fr with work := [], pending := some ⟨.define p, #[]⟩ } : Frame) with
      pending := none, sessions := ({ fr with work := [], pending := some ⟨.define p, #[]⟩ } : Frame).sessions.push
        (p, susp, #[]) } : Frame) = ({ ({ fr with work := [], pending := some ⟨.define p, #[]⟩ } : Frame) with
      pending := none, sessions := fr.sessions.push (p, susp, #[]) } : Frame) from rfl, hfr₁] at st₀
  have hat₁ : AtStmt fr₁ blk ⟨id₁, .define q (.makeView ⟨.capabilityTarget p, #[], ty⟩ acc)⟩ :=
    ⟨hfr.flags, hb, h₁, rfl⟩
  have st₁ := steps_makeView_capTarget (host := specHost regionLen creations) (I := I) (rest := rest) (s := s₁) (w := w)
    (c := cid) hat₁ hvi hti hck (by simpa [fr₁] using setVal_env_self hp) (by simpa [fr₁] using hq)
  have hC : (fr₁.setVal q (.ref (.cell cid []))).succ = frC := rfl
  rw [hC] at st₁
  have hatC : AtStmt frC blk ⟨id₂, .define v (.call sf f #[x₂] #[])⟩ := ⟨hfr.flags, hb, h₂, rfl⟩
  have hargC : (#[x₂] : Array Fe.IR.Operand).mapM (fun o => frC.value o.value) =
      (pure #[.ref (.cell cid [])] : InterpM Env World (Array Value)) := by
    have h : frC.env[q]? = some (some (.ref (.cell cid []))) :=
      setVal_env_self (fr := (fr.setVal p (.ref (.cell cid []))).succ) (by simpa using hq)
    simp [Array.mapM_eq_mapM_toList, Frame.value, hx₂, h]
  refine ⟨fun fr₂ s₂ w₂ he => ?_, fun hQ => ?_, fun e he => ?_, fun frR x s' w' hR => ?_⟩
  · exact (st₀.trans st₁).trans (steps_invoke hatC hf hk hargC (refs := []) .nil (by simpa using he))
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨rfl, ?_, by simpa [frC, lentFrame] using (by simp [hb] : (fr.body.blocks[fr.block]?).isSome)⟩
      have h1 : frC.borrows = #[] := hfr.borrows
      have h2 : frC.sessions = #[(p, susp, #[])] := rfl
      clear_value frC
      cases frC
      simp_all [frameCopies, workCopies, sessionsCopies]
    · exact hQ c hc
  · exact ⟨_, s₁, w, (st₀.trans st₁).trans (steps_toInvoke hatC hf hk hargC (refs := []) .nil),
      stepExits_invoke hatC.block (by simpa using he)⟩
  · have hpC : frC.pending = none := hfr.pending
    have st₂ := steps_returnS (P := P) (host := specHost regionLen creations) (I := I) (rest := rest) (s := s')
      (w := w') hR hpC hatC (v := v) (by simpa [frC, lentFrame] using hv)
    have hat₃ : AtStmt (frC.setVal v x).succ blk ⟨id₃, .end p⟩ := ⟨hfr.flags, hb, h₃, rfl⟩
    have st₃ := steps_end_session (P := P) (host := specHost regionLen creations) (I := I) (rest := rest) (s := s')
      (w := w') hat₃ rfl (hclose _ _ _ _ rfl hfr.flags ⟨blk, _, hb, h₃⟩)
    have hE : ({ (frC.setVal v x).succ with sessions := #[], pending := none, work := [] } : Frame).succ =
        ((lentFrame fr p q cid).setVal v x).succ.succ := by
      have h1 := hfr.pending
      have h2 := hfr.sessions
      simp only [frC, lentFrame]
      cases fr
      simp only at h1 h2
      subst h1 h2
      rfl
    rw [hE] at st₃
    exact st₂.trans st₃

end Steps

/-! ## A block taken from the objects -/

mutual

/-- The class says nothing of an object. -/
def Class.noObj : Class → Bool
  | .obj _ => false
  | .agg cs => Fields.noObj cs
  | .enum vs => Variants.noObj vs
  | .snap c => c.noObj
  | _ => true

def Fields.noObj : Fields → Bool
  | .nil => true
  | .cons c cs => c.noObj && Fields.noObj cs

def Variants.noObj : Variants → Bool
  | .vnil => true
  | .vcons fs vs => Fields.noObj fs && Variants.noObj vs

end

/-- A related value of a class that says nothing of an object stays related where the full cells are kept, and those no
    object held are held by none. -/
theorem ValRel.noObj {G G' : W} {s s' : InterpState} (hh : G.heap ⊆ G'.heap) (hwr : G.written ⊆ G'.written)
    (hc : ∀ (id : Nat) (x : Value), s.cells[id]? = some (some x) → s'.cells[id]? = some (some x))
    (hs : ∀ (id : Nat) (x : Value), s.cells[id]? = some (some x) → (id ∈ G.frozen ∨ ¬ ∃ e ∈ G.objs, e.cell = id) →
      id ∈ G'.frozen ∨ ¬ ∃ e ∈ G'.objs, e.cell = id) (c : Class) :
    c.noObj = true → ∀ {x : Value} {h : Option Fe.Sonatina.H.Val}, ValRel G s c x h → ValRel G' s' c x h := by
  refine Class.rec
    (motive_1 := fun c => c.noObj = true → ∀ {x : Value} {h : Option Fe.Sonatina.H.Val},
      ValRel G s c x h → ValRel G' s' c x h)
    (motive_2 := fun cs => Fields.noObj cs = true → ∀ (xs : List Value) (hs : List Fe.Sonatina.H.Val),
      FieldsRel G s cs xs hs → FieldsRel G' s' cs xs hs)
    (motive_3 := fun vs => Variants.noObj vs = true → ∀ (tag : Nat) (xs : List Value) (hs : List Fe.Sonatina.H.Val),
      VariantsRel G s vs tag xs hs → VariantsRel G' s' vs tag xs hs)
    ?word ?erased ?erasedCap ?stateRef ?agg ?snap ?str ?zeroRef ?laneRef ?statePtr ?obj ?memWord ?dynString ?enum ?nil ?cons ?vnil ?vcons c
  case enum =>
    intro vs ih hn x h hr
    simp only [Class.noObj] at hn
    cases h with
    | none => cases x with | ref r => cases r <;> exact hr | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | variant tag xs => cases v with
        | agg hs =>
          obtain ⟨tb, hfs, hhs, hvr⟩ := hr
          exact ⟨tb, hfs, hhs, ih hn tag xs.toList hfs hvr⟩
        | _ => exact hr
      | _ => cases v <;> exact hr
  case vnil => intro _ _ _ _ hr; exact hr
  case vcons =>
    intro fs vs ih₁ ih₂ hn tag xs hs hr
    simp only [Variants.noObj, Bool.and_eq_true] at hn
    cases tag with
    | zero => exact ih₁ hn.1 xs hs hr
    | succ k => exact ih₂ hn.2 k xs hs hr
  case agg =>
    intro cs ih hn x h hr
    simp only [Class.noObj] at hn
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | agg xs => cases v with
        | agg hs => exact ih hn _ _ hr
        | _ => exact hr
      | _ => cases v <;> exact hr
  case snap =>
    intro c ih hn x h hr
    simp only [Class.noObj] at hn
    cases x with
    | ref r => cases r with
      | cell id path =>
        obtain ⟨hcell, y, v, hy, hv, hr'⟩ := hr
        exact ⟨hs id y hy hcell, y, v, hc id y hy, hv, ih hn hr'⟩
      | _ => cases h with
        | none => exact hr
        | some v => cases v <;> exact hr
    | _ => cases h with
      | none => exact hr
      | some v => cases v <;> exact hr
  case obj =>
    intro c _ hn
    simp [Class.noObj] at hn
  case memWord =>
    intro _ x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ptr n => cases v with
        | ptr blk o =>
          obtain ⟨e, he, rest⟩ := hr
          exact ⟨e, hh he, rest⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case dynString =>
    intro _ x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | agg xs => cases v with
        | agg hs =>
          obtain ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs, hhs, he, hblk, hp, hlen, henc, hsz, hfit, hlt, hwrit⟩ := hr
          exact ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs, hhs, hh he, hblk, hp, hlen, henc, hsz, hfit, hlt,
            fun i hi => by
              obtain ⟨lo, hi', hm, hlo, hhi⟩ := hwrit i hi
              exact ⟨lo, hi', hwr hm, hlo, hhi⟩⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case nil =>
    intro _ xs hs hr
    cases xs <;> cases hs <;> exact hr
  case cons =>
    intro c cs ih₁ ih₂ hn xs hs hr
    simp only [Fields.noObj, Bool.and_eq_true] at hn
    cases xs <;> cases hs
    case cons.cons => exact ⟨ih₁ hn.1 hr.1, ih₂ hn.2 _ _ hr.2⟩
    all_goals exact hr
  all_goals
    intros
    rename_i x h hr
    cases h with
    | none => cases x with
      | ref r => cases r with
        | host _ _ l => cases l <;> exact hr
        | _ => exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r with
        | host _ _ l => cases l <;> cases v <;> exact hr
        | _ => cases v <;> exact hr
      | _ => cases v <;> exact hr

/-- `G` without the objects at block `blk`. -/
def W.without (G : W) (blk : Nat) : W := { G with objs := G.objs.filter (·.block != blk) }

theorem mem_without {G : W} {blk : Nat} {e : ObjEntry} : e ∈ (G.without blk).objs ↔ e ∈ G.objs ∧ e.block ≠ blk := by
  simp [W.without]

theorem StRel.without {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State} (h : StRel G s w st)
    (blk : Nat) : StRel (G.without blk) s w st :=
  { world := h.world
    objs :=
      { inj := h.objs.inj.sublist List.filter_sublist
        cellFree := fun e he => h.objs.cellFree e (mem_without.mp he).1
        tyMatch := fun e he => h.objs.tyMatch e (mem_without.mp he).1
        frags := fun e he => h.objs.frags e (mem_without.mp he).1
        block := fun e he => h.objs.block e (mem_without.mp he).1
        cell := fun e he => by
          obtain ⟨y, hy, hrest⟩ := h.objs.cell e (mem_without.mp he).1
          refine ⟨y, hy, ?_⟩
          cases y with
          | none => exact hrest
          | some v =>
            obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
            exact ⟨n, hv, hn, hall, hld, ValRel.free (G := G) (G' := G.without blk) (fun _ h => h) (fun _ _ _ _ h => h) _
              (h.objs.cellFree e (mem_without.mp he).1) hvr⟩ }
    heap := ⟨h.heap.block, h.heap.inj, h.heap.disj, h.heap.inMem, h.heap.bytes, h.heap.size, h.heap.memGe, h.heap.memLt⟩
    writtenLt := h.writtenLt
    objWritten := h.objWritten
    req := h.req
    sum := h.sum }

/-- The checker's state speaks of no object. -/
def noObjs (r : FnRec) (a : Abs) : Bool :=
  a.dN.all (·.2.noObj) && r.roots.all fun p => match p.2 with
    | .obj _ => false
    | _ => true

/-- A new cell put in the block of an object the checker's state does not speak of. -/
theorem Inv.lend {G : W} {s s' : InterpState} {base : Nat} {P : Program} {b : Body} {r : FnRec} {fr : Frame}
    {env : HEnv} {a : Abs} {blk : Nat} {cs : Fields} (h : Inv G s base P b r fr env a) (hn : noObjs r a = true)
    (hsz : s.cells.size ≤ s'.cells.size) (hc : ∀ id, id < s.cells.size → s'.cells[id]? = s.cells[id]?) :
    Inv (addObj (G.without blk) s.cells.size blk cs) s' base P b r fr env a := by
  simp only [noObjs, Bool.and_eq_true, List.all_eq_true] at hn
  obtain ⟨hd, hr⟩ := hn
  have hcell : ∀ id x, s.cells[id]? = some (some x) → s'.cells[id]? = some (some x) := fun id x hx =>
    (hc id (Array.getElem?_eq_some_iff.mp hx).1).trans hx
  have hne : ∀ {id}, id < s.cells.size → (∀ e ∈ G.objs, e.cell ≠ id) →
      ∀ e ∈ (addObj (G.without blk) s.cells.size blk cs).objs, e.cell ≠ id := fun {id} hid h e he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_eq hid h)
    · exact h e (mem_without.mp he).1
  have hval : ∀ {c : Class}, c.noObj = true → ∀ {x h}, ValRel G s c x h →
      ValRel (addObj (G.without blk) s.cells.size blk cs) s' c x h := fun {c} hcn {x h} hv =>
    ValRel.noObj (G := G) (G' := addObj (G.without blk) s.cells.size blk cs) (fun _ h => h) (fun _ h => h) hcell
      (fun id x hx hcl => hcl.imp (fun h => h) fun hno ⟨e, he, hce⟩ =>
      hne (Array.getElem?_eq_some_iff.mp hx).1 (fun e he hce => hno ⟨e, he, hce⟩) e he hce) c hcn hv
  refine ⟨h.work, h.pending, h.borrows, h.sessions, fun v c hv => ?_, h.rho, ?_, h.varsIn, h.body, h.flags, h.envSize,
    Nat.le_trans h.baseLe hsz, h.written, h.spent, h.extIn, h.extSnaps, h.tags⟩
  · obtain ⟨x, hx, hv'⟩ := h.vals v c hv
    exact ⟨x, hx, hval (hd (v, c) (mem_of_lookup hv)) hv'⟩
  · refine ⟨fun k info p hi hk => ?_, fun k hk => ?_, h.roots.distinct, h.roots.rootProvs, h.roots.paramsLt,
      fun k z u c hk _ => ?_⟩
    · obtain ⟨bd, ref, h1, h2, h3⟩ := h.roots.params k info p hi hk
      exact ⟨bd, ref, h1, h2, fun hp => hval rfl (h3 hp)⟩
    · obtain ⟨id, h1, h2, h3, h4, h5⟩ := h.roots.slots k hk
      refine ⟨id, h1, h2, Nat.lt_of_lt_of_le h3 hsz, hne h3 h4, fun o c hl => ?_⟩
      obtain ⟨h6, y, h7, h8⟩ := h5 o c hl
      exact ⟨h6, y, hcell id y h7, ValRel.free (G := G) (G' := addObj (G.without blk) s.cells.size blk cs)
        (fun _ h => h) (fun _ _ _ _ h => h) c h6 h8⟩
    · have := hr (k, .obj z) (mem_of_lookup hk)
      cases this

/-! ## The checks -/

/-- The classes of a memory slice: its address and its length. -/
def sliceCs : Fields := .cons .memWord (.cons (.word 256 false) .nil)

/-- The classes of a memory buffer: its address, its length and its capacity. -/
def bufCs : Fields := .cons .memWord (.cons (.word 256 false) (.cons (.word 256 false) .nil))

/-- `drop` of root 0, a buffer some memory was taken for: its drop function does nothing. -/
def dropBufOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (F : AbsU) (id : Nat) : DropTarget → Bool
  | .place ⟨.root 0, ⟨[]⟩, ty⟩ =>
    ssaSlot b r 0 && (b.roots[0]?).any (fun info => info.kind matches .localSlot _) &&
    (b.drops.bind fun ds => ds.drops.find? (·.statement == id)).any (fun dr => match dr.parts.toList with
      | [pt] => pt.flags.isEmpty && pt.path.isEmpty
      | _ => false) &&
    (P.types[ty]?).any (fun ti => ti.dropGlue && ti.dropImpl.any fun g => memBufferDropNOk P g ty) &&
    match a.slots.slots.lookup 0 with
    | some (o, c) => c == .agg bufCs && match F.op o with
      | .agg [_, _, .int _ cap] => cap != 0 && decide (cap < 2 ^ 256)
      | _ => false
    | none => false
  | _ => false

/-- The value's type is a capability. -/
def isCapB (P : Program) (b : Body) (v : ValueId) : Bool :=
  (b.values[v]?).any fun vi => (P.types[vi.ty]?).any fun ti => ti.kind matches .capability ..

/-- The projection of `x₀` and `x₁` as `p`, the reference `q` to what it lends, and the call that gives `v` of it, in a
    state that speaks of no object. -/
def lendOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (g : FuncId) (p q v : ValueId) (x₀ x₁ : ValueId) : Bool :=
  fromRawPartsNOk P g && isCapB P b p && decide (p < b.values.size) && decide (q < b.values.size) &&
  decide (v < b.values.size) && p != q && v != p && v != q && a.cls p == none && a.cls q == none &&
  a.cls x₀ == some .memWord && a.cls x₁ == some (.word 256 false) && noObjs r a

/-- U's side: the slice of `x₀` and `x₁` made and stored in an object the prologue made for no root, and the call of
    the function of `c` on it, which gives `v`. -/
def lentCallOk (P : Program) (structs : List (String × List Fe.Sonatina.Ty)) (fns : List FnRec) (specs : List HSpec)
    (budget : Nat) (dead : List Nat) (r : FnRec) (a : Abs) (F : AbsU) (c : FuncId) (v x₀ x₁ : ValueId)
    (i₁ i₂ i₃ : HStmt) : Option (Abs × AbsU) :=
  match i₁, i₂, i₃ with
  | ⟨[(z, t₁)], .aggMake ty₁ [.op o₀, .op o₁]⟩, ⟨[], .objStore ty (.var o) (.var z')⟩,
      ⟨[(y, t)], .base (.call g [.var o'])⟩ =>
    match factsStep structs F ⟨[(z, t₁)], .aggMake ty₁ [.op o₀, .op o₁]⟩ with
    | some F₁ => match factsStep structs F₁ ⟨[], .objStore ty (.var o) (.var z')⟩, F₁.op (.var o) with
      | some F₂, .ptr A 0 =>
        let cs := [F₂.op (.var o)]
        let (args, pre, γ) := F₂.callArgs cs
        match findSpec specs g args pre, recOf fns g, F.blks[A]? with
        | some sp, some r', some (.obj 64 _) => match sp.post with
          | some post =>
            if z' = z ∧ o' = o ∧ A ∈ dead ∧ tyMatchesClass structs Fe.Sonatina.H.sizeFuel ty (.agg sliceCs) = true ∧
                valIs r x₀ (some o₀) = true ∧ valIs r x₁ (some o₁) = true ∧ z ∉ a.dU ∧ y ∉ a.dU ∧ sp.symbol = g ∧
                F₂.gives γ cs sp.args sp.pre = true ∧
                ((specTau r' sp.args).all fun (j, c) => γ[j]? == some A && c == .agg sliceCs) = true ∧
                a.spent + sp.budget ≤ budget ∧ r'.params = [⟨.param 0, .obj (.agg sliceCs)⟩] ∧ r'.arity = 1 ∧
                r'.func? = some c ∧ isErasedCapParamP P r' 0 = false ∧ valIs r v (some (.var y)) = true ∧
                F₂.callOk γ post = true then
              some ({ a with dN := (v, r'.ret) :: a.dN, dU := y :: z :: a.dU, spent := a.spent + sp.budget },
                F₂.call [(y, t)] γ post)
            else none
          | none => none
        | _, _, _ => none
      | _, _ => none
    | none => none
  | _, _, _ => none

/-- The four statements from `k` on, against the block `d` U jumps to and the first instruction of the next: the state
    and the facts after, and what is left of that block. -/
def windowOk (P : Program) (structs : List (String × List Fe.Sonatina.Ty)) (f : HFunc) (fns : List FnRec)
    (specs : List HSpec) (budget : Nat) (dead : List Nat) (b : Body) (r : FnRec) (a : Abs) (F : AbsU) (bN : Block)
    (k d : Nat) : Option (Abs × AbsU × Nat × HBlock × List HStmt) :=
  match bN.statements[k]?, bN.statements[k + 1]?, bN.statements[k + 2]?, bN.statements[k + 3]? with
  | some ⟨_, .define p (.call _ g ⟨[x₀, x₁]⟩ ⟨[]⟩)⟩, some ⟨_, .define q (.makeView ⟨.capabilityTarget p₁, ⟨[]⟩, _⟩ _)⟩,
      some ⟨_, .define v (.call _ c ⟨[x₂]⟩ ⟨[]⟩)⟩, some ⟨_, .end p₂⟩ => match f.block? d with
    | some b₃ => match b₃.body, b₃.term with
      | [i₁, i₂], .base (.jump d₂) => match f.block? d₂ with
        | some b₂ => match b₂.body with
          | i₃ :: is =>
            if (p₁ == p && p₂ == p && x₂.value == q && b₃.phis.isEmpty && b₂.phis.isEmpty &&
                lendOk P b r a g p q v x₀.value x₁.value) = true then
              (lentCallOk P structs fns specs budget dead r a F c v x₀.value x₁.value i₁ i₂ i₃).map fun (a', F') =>
                (a', F', d₂, b₂, is)
            else none
          | [] => none
        | none => none
      | _, _ => none
    | none => none
  | _, _, _, _ => none

/-! ## They are sound -/

section Sound

variable {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection}
  {base : Nat} {b : Body} {r : FnRec} {rest : List Frame} {G G₀ : W} {s s₀ : InterpState} {w : World} {fr : Frame}
  {env : HEnv} {hs : Fe.Sonatina.H.State} {β β₁ : List Nat} {F F' : AbsU} {a a' : Abs} {blk : Block}

/-- The number of an unsigned word. -/
theorem word256_nat {G : W} {s : InterpState} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hv : ValRel G s (.word 256 false) x h) : ∃ n : Nat, x = .int n ∧ h = some (.int 256 n) := by
  cases h with
  | none => cases x with
    | ref r => cases r <;> simp [ValRel] at hv
    | _ => simp [ValRel] at hv
  | some h =>
    cases x with
    | int m =>
      cases h with
      | int b x =>
        simp only [ValRel] at hv
        obtain ⟨rfl, rfl, -, hf⟩ := hv
        have h1 := pattern_cast (Sem.IntTy.mk 256 false) m
        simp only [Sem.IntTy.fits, Sem.IntTy.min, Sem.IntTy.max, Bool.false_eq_true, if_false, Bool.and_eq_true,
          decide_eq_true_eq] at hf
        rw [show (2 : Int) ^ (Sem.IntTy.mk 256 false).bits = 2 ^ 256 from rfl,
          Int.emod_eq_of_lt (by omega) (by omega)] at h1
        exact ⟨_, by rw [h1], rfl⟩
      | _ => simp [ValRel] at hv
    | bool _ =>
      cases h <;> simp [ValRel] at hv
    | ref r => cases r <;> cases h <;> simp [ValRel] at hv
    | _ => cases h <;> simp [ValRel] at hv

theorem memWord_inv {G : W} {s : InterpState} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hv : ValRel G s .memWord x h) : ∃ n bk o, x = .ptr n ∧ h = some (.ptr bk o) := by
  cases h with
  | none => cases x with
    | ref r => cases r <;> simp [ValRel] at hv
    | _ => simp [ValRel] at hv
  | some h =>
    cases x with
    | ptr m => cases h with
      | ptr bk o => exact ⟨_, _, _, rfl, rfl⟩
      | _ => simp [ValRel] at hv
    | ref r => cases r <;> cases h <;> simp [ValRel] at hv
    | _ => cases h <;> simp [ValRel] at hv

theorem dropBuf_sound {id : Nat} {t : DropTarget} (hok : dropBufOk P b r a F id t = true)
    (hinv : Inv G s base P b r fr env a) (hf : HFacts β F G env hs) (hat : AtStmt fr blk ⟨id, .drop t⟩)
    (hrel : StRel G s w hs) :
    SimH P (specHost regionLen creations) I base b r rest G s w fr a 1 β F (.cont env hs) := by
  unfold dropBufOk at hok
  split at hok
  swap; · cases hok
  next ty =>
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hssa, hroot⟩, hdrop⟩, hty⟩, hslot⟩ := hok
  obtain ⟨info, hi, hk⟩ := Option.any_eq_true _ _ |>.mp hroot
  obtain ⟨dr, hdr, hp⟩ := Option.any_eq_true _ _ |>.mp hdrop
  obtain ⟨ds, hds, hdr⟩ := Option.bind_eq_some_iff.mp hdr
  obtain ⟨ti, hti, hg⟩ := Option.any_eq_true _ _ |>.mp hty
  simp only [Bool.and_eq_true] at hg
  obtain ⟨hglue, hg⟩ := hg
  obtain ⟨g, hgi, hg⟩ := Option.any_eq_true _ _ |>.mp hg
  split at hslot
  swap; · cases hslot
  next o c hl =>
  simp only [Bool.and_eq_true, beq_iff_eq] at hslot
  obtain ⟨rfl, hcap⟩ := hslot
  split at hcap
  swap; · cases hcap
  next a₀ a₁ bt cap hop =>
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcap
  split at hp
  swap; · cases hp
  next pt hpt =>
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hp
  obtain ⟨name, hname⟩ : ∃ name, info.kind = .localSlot name := by
    cases hkk : info.kind <;> simp_all
  obtain ⟨cid, h1, -, -, -, h5⟩ := hinv.roots.slots 0 hssa
  obtain ⟨-, y, h6, h7⟩ := h5 o _ hl
  obtain ⟨xs, vs, rfl, he, hfr⟩ := h7.flat_inv
  obtain ⟨xs⟩ := xs
  -- the buffer's fields
  obtain ⟨h₀, h₁, h₂, x₀, x₁, x₂, rfl, rfl, hm, hl₁, hl₂⟩ : ∃ h₀ h₁ h₂ x₀ x₁ x₂, vs = [h₀, h₁, h₂] ∧ xs = [x₀, x₁, x₂] ∧
      ValRel G s .memWord x₀ (some h₀) ∧ ValRel G s (.word 256 false) x₁ (some h₁) ∧
      ValRel G s (.word 256 false) x₂ (some h₂) := by
    rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨_, _⟩⟩⟩⟩ <;>
      rcases vs with _ | ⟨h₀, _ | ⟨h₁, _ | ⟨h₂, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp only [bufCs, FieldsRel, and_false, and_true] at hfr
    exact ⟨_, _, _, _, _, _, rfl, rfl, hfr⟩
  obtain ⟨addr, _, _, rfl, -⟩ := memWord_inv hm
  obtain ⟨len, rfl, -⟩ := word256_nat hl₁
  obtain ⟨cap', rfl, hc⟩ := word256_nat hl₂
  have hA := hf.evalOp he
  rw [hop, Option.some.inj hc] at hA
  simp only [AHolds, AHoldsAll] at hA
  obtain ⟨-, -, ⟨-, rfl⟩, -⟩ := hA
  have hbodyD : (nBodyOf P g).isSome = true := by
    unfold memBufferDropNOk at hg
    unfold nBodyOf
    split at hg
    swap; · cases hg
    next fn hfn =>
    split at hg
    swap; · cases hg
    next hk => simp [hfn, hk]
  rw [← hinv.body] at hds hi
  exact ⟨G, s, w, _, β, W.le_refl G, .refl base s G, steps_drop_root0_call hat hds hdr hpt hp.1 hp.2 hi hname h1 hti
    hglue hgi h6 hinv.pending hbodyD (memBufferDropN_sound hg hcap.1 hcap.2), rfl, rfl, hinv.succ, hrel,
    List.prefix_refl β, hf⟩

theorem isCapB_spec {v : ValueId} (h : isCapB P b v = true) : ∃ vi ti ck inner, b.values[v]? = some vi ∧
    P.types[vi.ty]? = some ti ∧ ti.kind = .capability ck inner := by
  obtain ⟨vi, hvi, h⟩ := Option.any_eq_true _ _ |>.mp h
  obtain ⟨ti, hti, h⟩ := Option.any_eq_true _ _ |>.mp h
  cases hk : ti.kind <;> simp_all

/-- A value defined that the checker's state does not speak of. -/
theorem Inv.skipVal {v : ValueId} {x : Value} (h : Inv G s base P b r fr env a) (hn : a.cls v = none) :
    Inv G s base P b r (fr.setVal v x).succ env a := by
  have hne : ∀ {u cu}, a.cls u = some cu → u ≠ v := fun {u cu} hu he => by rw [he, hn] at hu; cases hu
  refine ⟨rfl, h.pending, h.borrows, h.sessions, fun u cu hu => ?_, h.rho, (h.roots.setVal h.body).succ, h.varsIn,
    h.body, h.flags, by simp [h.envSize], h.baseLe, h.written, h.spent, h.extIn, fun u hu hcnt cu hcu => ?_, h.tags⟩
  · simp only [succ_env]
    rw [setVal_env_ne (hne hu)]
    exact h.vals u cu hu
  · obtain ⟨cid, path, hfr, hne'⟩ := h.extSnaps u hu hcnt cu hcu
    refine ⟨cid, path, by simp only [succ_env, setVal_env_ne (hne hcu)]; exact hfr, fun k hk id hid => ?_⟩
    obtain ⟨id0, hfr0, -⟩ := h.roots.slots k hk
    have hsame := (h.roots.roots_setVal (v := v) (y := x) h.body).2 k hk _ hfr0
    simp only [succ_roots] at hid
    rw [hsame] at hid
    simp only [Option.some.injEq, Ref.cell.injEq, and_true] at hid
    exact hne' k hk id (hid ▸ hfr0)

/-- A block kept from the walk's start: in no object of the ghost world there. -/
def DeadAt (β₁ : List Nat) (G₀ : W) (dead : List Nat) : Prop :=
  ∀ d ∈ dead, ∃ blk, β₁[d]? = some blk ∧ ∀ e ∈ G₀.objs, e.block ≠ blk

/-- The ghost world that lends the new cell in block `blk`, from one that grew from `G₀`. -/
theorem lend_le {blk cid : Nat} {cs : Fields} (hG : G₀ ≤ G) (hd : ∀ e ∈ G₀.objs, e.block ≠ blk) :
    G₀ ≤ addObj (G.without blk) cid blk cs :=
  ⟨fun e he => List.mem_cons_of_mem _ (mem_without.mpr ⟨hG.1 e he, hd e he⟩), hG.2⟩

theorem lend_keep {blk : Nat} {cs : Fields} {s' : InterpState} (hk : CellsKeep base s₀ s G₀ G)
    (hb : base ≤ s.cells.size) (hsz : s.cells.size ≤ s'.cells.size)
    (hc : ∀ id, id < s.cells.size → s'.cells[id]? = s.cells[id]?) :
    CellsKeep base s₀ s' G₀ (addObj (G.without blk) s.cells.size blk cs) := by
  refine ⟨Nat.le_trans hk.1 hsz, fun id hid h => (hc id (by omega)).trans (hk.2.1 id hid h), fun e he hlt => ?_,
    fun id hid x hx => ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact absurd hlt (Nat.not_lt.mpr hb)
    · exact hk.2.2.1 e (mem_without.mp he).1 hlt
  · obtain ⟨x', hx'⟩ := hk.2.2.2 id hid x hx
    exact ⟨x', (hc id (by omega)).trans hx'⟩

/-- U makes the slice: it goes on, the slice in the object's block. -/
theorem slice_run {z : Nat} {ty₁ ty : Fe.Sonatina.Ty} {τ₁ : Fe.Sonatina.Ty} {o₀ o₁ : Fe.Sonatina.Operand}
    {p : Nat} {h₀ h₁ : Fe.Sonatina.H.Val} {bk : Nat} {o : BOut}
    (he₀ : evalOp env o₀ = some h₀) (he₁ : evalOp env o₁ = some h₁) (hw : ∀ y ∈ [h₀, h₁], WordVal hs y)
    (hp : ∀ env', InstRun S I env hs ⟨[(z, τ₁)], .aggMake ty₁ [.op o₀, .op o₁]⟩ (.cont env' hs) →
      env'[p]? = some (.ptr bk 0))
    (hblk : ObjBlock hs bk 64)
    (hty : tyMatchesClass S.module.structs Fe.Sonatina.H.sizeFuel ty (.agg sliceCs) = true)
    (hrun : SegRun S I env [⟨[(z, τ₁)], .aggMake ty₁ [.op o₀, .op o₁]⟩, ⟨[], .objStore ty (.var p) (.var z)⟩] hs o) :
    ∃ env₁, o = .cont env₁ (hs.write (.at bk 0) (Fe.Sonatina.H.Val.agg [h₀, h₁]).cells) ∧
      (∀ j, j ≠ z → env₁[j]? = env[j]?) ∧ env₁[p]? = some (.ptr bk 0) ∧ env₁[z]? = some (.agg [h₀, h₁]) ∧
      InstRun S I env hs ⟨[(z, τ₁)], .aggMake ty₁ [.op o₀, .op o₁]⟩ (.cont env₁ hs) ∧
      InstRun S I env₁ hs ⟨[], .objStore ty (.var p) (.var z)⟩
        (.cont env₁ (hs.write (.at bk 0) (Fe.Sonatina.H.Val.agg [h₀, h₁]).cells)) := by
  have hargs : ([.op o₀, .op o₁] : List Fe.Sonatina.H.AggArg).mapM (Fe.Sonatina.H.evalAggArg S.ctx env) =
      some [h₀, h₁] := by
    simp [Fe.Sonatina.H.evalAggArg, he₀, he₁]
  have hmk : ∀ {x}, Fe.Sonatina.H.stepInst S.ctx I env hs (.aggMake ty₁ [.op o₀, .op o₁]) = x →
      x = .ok [.agg [h₀, h₁]] hs ∨ ∃ m, x = .stuck m := by
    intro x hx
    simp only [Fe.Sonatina.H.stepInst, hargs] at hx
    split at hx
    · exact .inl hx.symm
    · split at hx
      · exact .inl hx.symm
      · exact .inr ⟨_, hx.symm⟩
  cases hrun with
  | halt h =>
    cases h with
    | exit hi => rcases hmk hi with h | ⟨m, h⟩ <;> cases h
    | ub hi => rcases hmk hi with h | ⟨m, h⟩ <;> cases h
    | exhausted hi => cases hi
  | cons h hr =>
    have h' := h
    cases h with
    | alloca hi => cases hi
    | objAlloc hi => cases hi
    | malloc hi => cases hi
    | step hi hb =>
      rcases hmk hi with h1 | ⟨m, h1⟩
      swap; · cases h1
      cases h1
      obtain rfl := bindVals_one hb
      have hne : ∀ j, j ≠ z → (env.insert z (.agg [h₀, h₁]) : HEnv)[j]? = env[j]? := fun j hj => by
        rw [Std.TreeMap.getElem?_insert]
        simp [Ne.symm hj]
      have hz : (env.insert z (.agg [h₀, h₁]) : HEnv)[z]? = some (.agg [h₀, h₁]) := by simp
      have hp' := hp _ h'
      have hst := objStore_flat (c := S.ctx) (I := I) (cs := sliceCs) (ty := ty) (p := .var p) (q := .var z) (by rfl)
        (by decide) hty hp' hz rfl hw hblk
      obtain ⟨env', rfl, hb'⟩ := InstRun.of_ok hst hr.one
      obtain ⟨-, rfl⟩ := bindVals_none hb'
      exact ⟨_, rfl, hne, hp', hz, h', hr.one⟩

/-- **The slice lent to a call**: the four statements, U's two blocks entered and the call. -/
theorem window_sound {f : HFunc} {fns : List FnRec} {specs : List HSpec} {budget : Nat} {dead : List Nat}
    {k d u d₂ : Nat}
    {b₂ : HBlock} {is : List HStmt} {o : FOut}
    (hok : windowOk P S.module.structs f fns specs budget dead b r a F blk k d = some (a', F', d₂, b₂, is))
    (hspecs : ∀ sp ∈ specs, SpecHolds P S fns regionLen creations I sp) (hinv : Inv G s base P b r fr env a)
    (hf : HFacts β F G env hs) (hrel : StRel G s w hs) (hbN : b.blocks[fr.block]? = some blk) (hk : fr.stmt = k)
    (hfz : ∀ id ∈ G.frozen, id < s.cells.size) (hbd : 0 < budget → G.req0 + budget < Fe.Sonatina.H.heapBudget)
    (hdead : DeadAt β₁ G₀ dead) (hβ : β₁ <+: β) (hG₀ : G₀ ≤ G) (hk₀ : CellsKeep base s₀ s G₀ G)
    (hrun : RestRun S I f u (.base (.jump d)) env [] hs o) :
    (∃ G' s' w' fr' β' env' hs', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w ⟨fr' :: rest⟩ s' w' ∧
      fr'.block = fr.block ∧ fr'.stmt = fr.stmt + 4 ∧ G₀ ≤ G' ∧ CellsKeep base s₀ s' G₀ G' ∧
      Inv G' s' base P b r fr' env' a' ∧ StRel G' s' w' hs' ∧ β <+: β' ∧ HFacts β' F' G' env' hs' ∧
      RestRun S I f d₂ b₂.term env' is hs' o) ∨
    ∃ out, o = .halt out ∧ (QuietB rest → ∃ e, (∃ m s' w',
      Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s' w' ∧
        StepExits P (specHost regionLen creations) I m s' w' e) ∧ OutMatches out e) := by
  subst hk
  unfold windowOk at hok
  split at hok
  swap; · cases hok
  next id₀ p sg g x₀ x₁ id₁ q p₁ ty acc id₂ v sf c x₂ id₃ p₂ hs₀ hs₁ hs₂ hs₃ =>
  split at hok
  swap; · cases hok
  next b₃ hb₃ =>
  split at hok
  swap; · cases hok
  next i₁ i₂ d₂' hbody₃ hterm₃ =>
  split at hok
  swap; · cases hok
  next b₂' hb₂ =>
  split at hok
  swap; · cases hok
  next i₃ is' hbody₂ =>
  simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq, Bool.and_eq_true,
    beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hphi₃⟩, hphi₂⟩, hlend⟩, _, _, hcall, rfl, rfl, rfl, rfl, rfl⟩ := hok
  -- U goes through the block that makes the slice
  rcases hrun.nil with ⟨dest, h1, h2⟩ | ⟨vals, h1, -⟩ | ⟨out, h1, -⟩
  rotate_left
  · cases h1
  · cases h1
  cases h1
  obtain ⟨b₃', env₁, hb, he, hr⟩ := RestRun.of_blocks h2
  rw [hb₃] at hb
  cases hb
  cases enter_noPhi hphi₃ he
  rw [hbody₃, hterm₃] at hr
  -- the checks
  unfold lentCallOk at hcall
  split at hcall
  swap; · cases hcall
  next z t₁ ty₁ o₀ o₁ ty' oA z' y t g' o' =>
  split at hcall
  swap; · cases hcall
  next F₁ hF₁ =>
  split at hcall
  swap; · cases hcall
  next F₂ A hF₂ hopA =>
  dsimp only at hcall
  split at hcall
  swap; · cases hcall
  next sp r' ls hsp hr' hA =>
  split at hcall
  swap; · cases hcall
  next post hpost =>
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hcall
  obtain ⟨⟨rfl, rfl, hAd, hty, hv₀, hv₁, hzU, hyU, rfl, hgives, hcls, hbud, hparams, harity, hfun, hcap, hvv, hcok⟩,
    rfl, rfl⟩ := hcall
  simp only [lendOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hlend
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, hcapT⟩, hpl⟩, hql⟩, hvl⟩, hpq⟩, hvp⟩, hvq⟩, hcp⟩, hcq⟩, hcx₀⟩, hcx₁⟩, hno⟩ := hlend
  -- the slice's fields
  obtain ⟨X₀, hX₀, hR₀⟩ := hinv.vals _ _ hcx₀
  obtain ⟨X₁, hX₁, hR₁⟩ := hinv.vals _ _ hcx₁
  rw [valIs_eq hv₀, Option.bind_some] at hR₀
  rw [valIs_eq hv₁, Option.bind_some] at hR₁
  obtain ⟨addr, bk, off, rfl, he₀⟩ := memWord_inv hR₀
  obtain ⟨len, rfl, he₁⟩ := word256_nat hR₁
  -- U makes it
  have hnc : ([⟨[(z', t₁)], .aggMake ty₁ [.op o₀, .op o₁]⟩, ⟨[], .objStore ty' (.var o') (.var z')⟩] : List HStmt).all
      noCall = true := rfl
  obtain ⟨bk', hbk', hno₀⟩ := hdead A hAd
  have hbk : β[A]? = some bk' := by
    obtain ⟨δ, rfl⟩ := hβ
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hbk').1]
    exact hbk'
  have hR : FieldsRel G s sliceCs [.ptr addr, .int len] [.ptr bk off, .int 256 len] := by
    rw [he₀] at hR₀
    rw [he₁] at hR₁
    exact ⟨hR₀, hR₁, trivial⟩
  have hp₁ : ∀ {env'}, HFacts β F₁ G env' hs → env'[o']? = some (.ptr bk' 0) := fun {env'} hf' => by
    simp only [AbsU.op] at hopA
    cases hl : F₁.vals.lookup o' with
    | none => rw [hl] at hopA; cases hopA
    | some v' =>
      rw [hl, Option.getD_some] at hopA
      subst hopA
      obtain ⟨h, h1, h2⟩ := hf'.vals o' _ hl
      rw [h1]
      cases h <;> simp only [AHolds] at h2
      obtain ⟨h3, rfl⟩ := h2
      rw [hbk] at h3
      cases h3
      rfl
  have hblk : ObjBlock hs bk' 64 := by
    obtain ⟨b', hb', hB⟩ := hf.blks A _ hA
    rw [hbk] at hb'
    cases hb'
    exact hB.1
  have hslice := fun {o₂ : BOut} (hseg : SegRun S I env [⟨[(z', t₁)], .aggMake ty₁ [.op o₀, .op o₁]⟩,
      ⟨[], .objStore ty' (.var o') (.var z')⟩] hs o₂) =>
    slice_run (bk := bk') he₀ he₁ (FieldsRel.wordVals hrel (cs := sliceCs) rfl hR).2.2
      (fun env' h => hp₁ (factsStep_sound hf h (W.le_refl G) hF₁)) hblk hty hseg
  rcases RestRun.seg (is := []) hnc (by simpa using hr) with ⟨env₂, hs₂, hseg, hr⟩ | ⟨out, rfl, hseg⟩
  swap
  · obtain ⟨_, h, -⟩ := hslice hseg
    cases h
  obtain ⟨_, h, hag, hop, -, hi₁, hi₂⟩ := hslice hseg
  cases h
  -- the world that lends the slice
  have hf₃ := (factsStep_sound (factsStep_sound hf hi₁ (W.le_refl G) hF₁) hi₂ (W.le_refl G) hF₂).world
    (G' := addObj (G.without bk') s.cells.size bk' sliceCs) rfl rfl
  obtain ⟨fid, func, owner, proj, dimpl, res, body, hfid, hfunc, hkind, hcallee⟩ :=
    hspecs sp (findSpec_mem hsp) r' hr'
  rw [hfun] at hfid
  cases hfid
  obtain ⟨vi, ti, ck, inner, hvi, hti, hck⟩ := isCapB_spec hcapT
  have hsz := hinv.envSize
  obtain ⟨T, susp, hent, hquiet, herr, hret⟩ := steps_window (P := P) (regionLen := regionLen) (creations := creations)
    (I := I) (s := s) (w := w) rest hinv.frOk (hinv.body ▸ hbN) hs₀ hs₁ hs₂ hs₃ hg hfunc hkind hX₀ hX₁ rfl
    (hsz ▸ hpl) (hsz ▸ hql) (hsz ▸ hvl) hpq (hinv.body ▸ hvi) hti hck
  dsimp only at hent hquiet herr hret
  generalize hs₁' : ({ s with
    cells := s.cells.push (some (.agg #[.ptr addr, .int len])), tys := s.tys.push T } : InterpState) = s₁ at hent herr
  have hsize : s₁.cells.size = s.cells.size + 1 := by subst hs₁'; simp
  have hcell : s₁.cells[s.cells.size]? = some (some (.agg #[.ptr addr, .int len])) := by subst hs₁'; simp
  have hcells : ∀ id, id < s.cells.size → s₁.cells[id]? = s.cells[id]? := fun id hid => by
    subst hs₁'
    rw [Array.getElem?_push_lt hid, Array.getElem?_eq_getElem hid]
  have hnew : ∀ e ∈ (G.without bk').objs, e.cell ≠ s.cells.size := fun e he h => by
    obtain ⟨y, hy, -⟩ := hrel.objs.cell e (mem_without.mp he).1
    have := (Array.getElem?_eq_some_iff.mp hy).1
    omega
  have hrel₁ := StRel.addFlat (cid := s.cells.size) (cs := sliceCs) (b := bk') (s' := s₁)
    (x := .agg #[.ptr addr, .int len]) (hs := [.ptr bk off, .int 256 len]) (hrel.without bk') rfl (by decide) hblk
    (fun e he => (mem_without.mp he).2) hcell hnew hcells
    (ValRel.free (G := G) (G' := G.without bk') (fun _ h => h) (fun _ _ _ _ h => h) (.agg sliceCs) rfl hR)
  have hinv₁ := hinv.lend (s' := s₁) (blk := bk') (cs := sliceCs) hno (by omega) hcells
  have hG₁ : G₀ ≤ addObj (G.without bk') s.cells.size bk' sliceCs := lend_le hG₀ hno₀
  have hk₁ : CellsKeep base s₀ s₁ G₀ (addObj (G.without bk') s.cells.size bk' sliceCs) :=
    lend_keep hk₀ hinv.baseLe (by omega) hcells
  generalize hG₁' : addObj (G.without bk') s.cells.size bk' sliceCs = G₁ at hf₃ hrel₁ hinv₁ hG₁ hk₁
  have hmem : flatEntry s.cells.size bk' sliceCs ∈ G₁.objs := hG₁' ▸ List.mem_cons_self
  have hfz₁ : ∀ id ∈ G₁.frozen, id < s.cells.size := hG₁' ▸ hfz
  have hspent₁ : G₁.spent = G.spent := hG₁' ▸ rfl
  have hreq₁ : G₁.req0 = G.req0 := hG₁' ▸ rfl
  -- U enters the next block and calls
  rcases hr.nil with ⟨dest, h1, h2⟩ | ⟨vals, h1, -⟩ | ⟨out, h1, -⟩
  rotate_left
  · cases h1
  · cases h1
  cases h1
  obtain ⟨b₂'', env₃, hb, he, hr⟩ := RestRun.of_blocks h2
  rw [hb₂] at hb
  cases hb
  cases enter_noPhi hphi₂ he
  rw [hbody₂] at hr
  obtain ⟨g₁, ops, vs, hi, hvs, hr⟩ := RestRun.call rfl hr
  cases hi
  obtain rfl : vs = [.ptr bk' 0] := by simpa [evalOp, hop] using hvs.symm
  obtain ⟨β', hγ, hl, hf', hvs'⟩ := hf₃.sub hgives (xs := [.ptr bk' 0]) (hf₃.evalOps (ops := [.var o']) hvs)
  have hτ' : Typed β' G₁ (specTau r' sp.args) := fun j c' hm => by
    have h := List.all_eq_true.mp hcls (j, c') hm
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨b', h1, h2⟩ := hγ j A h.1
    rw [hbk] at h1
    cases h1
    exact ⟨_, hmem, h2, h.2.symm⟩
  have hargs : ArgsRelB G₁ s₁ r' #[.ref (.cell s.cells.size [])] #[] [.ptr bk' 0] := by
    refine ⟨by simp [harity], by simp [hparams], fun j p' x hp hx => ?_, by simp [EffectsOk]⟩
    rw [hparams] at hp
    cases j with
    | succ j => simp at hp
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hx
      subst hp hx
      exact ⟨_, rfl, fun h => Nat.lt_irrefl _ (hfz₁ _ h), ⟨_, hcell⟩, _, hmem, rfl, rfl, rfl⟩
  have hcaps : ErasedCapsRel P r' #[.ref (.cell s.cells.size [])] := fun i y hi hy => by
    cases i with
    | zero => rw [hcap] at hi; cases hi
    | succ i => simp at hy
  have hbd₁ : 0 < sp.budget → G₁.req0 + G₁.spent + sp.budget < Fe.Sonatina.H.heapBudget := fun h0 => by
    have h1 := hbd (by omega)
    have h2 := hinv.spent
    omega
  have hgo := fun o (h : ExecFunc S I sp.symbol [.ptr bk' 0] _ o) rest' =>
    hcallee [.ptr bk' 0] _ o G₁ s₁ w #[.ref (.cell s.cells.size [])] #[] rest' β' h hargs hcaps hrel₁
      (fun id h => by have := hfz₁ id h; omega) hbd₁ hf' hvs' hτ'
  rcases hr with ⟨vals, hs₂, env₂', hx, hb, hr⟩ | ⟨out, rfl, hx⟩
  · left
    obtain ⟨G', x, s', w', hG', hsp', hk', ⟨fr₀, s₀', w₀', frR, hent', hst, hatr⟩, hvx, hrel', post', β'', hp, hβ'',
      hf'', hv⟩ := hgo _ hx _
    rw [hpost] at hp
    cases hp
    obtain ⟨β₂, hβ₂, hf₂⟩ := hf₃.call hG' hrel'.heap hγ hl hβ'' hf'' hv hcok hb
    obtain ⟨hv', rfl⟩ : ∃ hv', vals = [hv'] := by
      unfold bindVals at hb
      split at hb
      · next hl =>
        simp only [Bool.and_eq_true, beq_iff_eq, List.length_cons, List.length_nil] at hl
        exact List.length_eq_one_iff.mp hl.1.symm
      · cases hb
    obtain rfl := bindVals_one hb
    have hsp₁ : G'.spent ≤ a.spent + sp.budget := by
      have := hinv.spent
      omega
    have hinv₂ : Inv G' s' base P b r fr env { a with spent := a.spent + sp.budget } :=
      Inv.mono (a := { a with spent := a.spent + sp.budget })
        ⟨hinv₁.work, hinv₁.pending, hinv₁.borrows, hinv₁.sessions, hinv₁.vals, hinv₁.rho, hinv₁.roots, hinv₁.varsIn,
          hinv₁.body, hinv₁.flags, hinv₁.envSize, hinv₁.baseLe, hinv₁.written, Nat.le_trans hinv₁.spent (by simp),
          hinv₁.extIn, hinv₁.extSnaps, hinv₁.tags⟩ hG' hk' hsp₁
    have hinv₃ := (hinv₂.skipVal (v := p₂) (x := .ref (.cell s.cells.size [])) hcp).skipVal (v := x₂.value)
      (x := .ref (.cell s.cells.size [])) hcq
    have hinv₄ := hinv₃.setVal (env' := env₂.insert y hv') (dU' := y :: z' :: a.dU) (v := v) (x := x) (c := r'.ret)
      (fun k hk => by
        have h1 : k ≠ y := fun h => hyU (h ▸ hk)
        have h2 : k ≠ z' := fun h => hzU (h ▸ hk)
        rw [Std.TreeMap.getElem?_insert]
        simp only [Std.compare_eq_iff_eq, Ne.symm h1, if_false]
        exact hag k h2)
      (fun k hk => by simp [show k ∈ a.dU from hk]) hvl
      (by rw [valIs_eq hvv]; simpa [evalOp] using hvx)
      (fun k hk => by rw [valIs_eq hvv] at hk; cases hk; simp)
    refine ⟨G', s', w', _, β₂, _, hs₂, (hent _ _ _ hent').trans (hst.trans (hret frR x s' w' hatr)), rfl, rfl,
      W.le_trans hG₁ hG', hk₁.trans (hk'.mono hinv₁.baseLe) hG₁.2.2.2.1, hinv₄.succ, hrel', hβ₂, hf₂, hr⟩
  · refine .inr ⟨_, rfl, fun hq => ?_⟩
    obtain ⟨e, hex, hout⟩ := hgo _ hx _ (hquiet hq)
    refine ⟨e, ?_, hout⟩
    rcases hex with he | ⟨fr₀, s₀', w₀', m, s', w', hent', hst, hexit⟩
    · exact herr e he
    · exact ⟨m, s', w', (hent _ _ _ hent').trans hst, hexit⟩

end Sound

end Fe.Link2
