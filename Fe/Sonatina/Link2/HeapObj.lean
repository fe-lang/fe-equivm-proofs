import Fe.Sonatina.Link2.HeapObjSteps
import Fe.Sonatina.Link2.HeapObjWrite

/-!
# Statements on a local held in an object, and on memory through a pointer

A local a callee is given a reference to is an object in U (`obj.alloc`): `objHeapOk` checks the statements that store
it, refer to it and load it, those that store to a field of what a reference reaches, and three more the heap functions
use: a store through a memory address, `to_be`, and a drop that destroys nothing.  `objHeapOk_sound` is `SimH`.

An object stored by parts has a flat class (`HeapFlat.lean`).  That a reference reaches the whole of one is known by the
facts: `Typed` gives the classes of the objects some blocks are.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HEnv HSection BOut stepInst bindVals evalOp MByte)

/-! ## The classes of objects -/

/-- Each block `τ` gives a class is an object of it. -/
def Typed (β : List Nat) (G : W) (τ : List (Nat × Class)) : Prop :=
  ∀ a c, (a, c) ∈ τ → ∃ e ∈ G.objs, β[a]? = some e.block ∧ e.cls = c

theorem Typed.mono {β β' : List Nat} {G G' : W} {τ : List (Nat × Class)} (h : Typed β G τ) (hβ : β <+: β')
    (hG : G ≤ G') : Typed β' G' τ := fun a c hm => by
  obtain ⟨e, he, hb, hc⟩ := h a c hm
  obtain ⟨δ, rfl⟩ := hβ
  refine ⟨e, hG.1 e he, ?_, hc⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).1]
  exact hb

/-! ## The checker -/

/-- The object U holds root `k` in, and its class. -/
def objRoot? (r : FnRec) (a : Abs) (k : RootId) : Option (Nat × Class) :=
  match r.root k, a.slots.slots.lookup k with
  | some (.obj _), some (.var u, .obj c) => some (u, c)
  | _, _ => none

/-- The object at `u` has been written. -/
def AbsU.objInit (F : AbsU) (u : Nat) : Bool := match F.op (.var u) with
  | .ptr k _ => match F.blks[k]? with
    | some (.obj n ls) => ls.any fun l => l.1 + 32 ≤ n
    | _ => false
  | _ => false

/-- A drop of no part. -/
def dropNoneOk (b : Body) (a : Abs) (id : Nat) (t : DropTarget) : Bool :=
  ((b.drops.bind fun ds => ds.drops.find? (·.statement == id)).any fun d => d.parts.isEmpty) &&
  match t with
  | .value v => (a.cls v).isSome
  | .place _ => true

/-- A reference to a root: the object's. -/
def rootRefOk (b : Body) (r : FnRec) (a : Abs) (F : AbsU) (v : ValueId) (k : RootId) : Option (Abs × AbsU) :=
  match objRoot? r a k with
  | some (u, c) =>
    if v < b.values.size ∧ F.objInit u = true ∧ valIs r v (some (.var u)) = true then
      some ({ a with dN := (v, .obj c) :: a.dN }, F)
    else none
  | none => none

/-- `x = obj.load ty u`. -/
def rootLoadOk (structs : List (String × List Fe.Sonatina.Ty)) (b : Body) (r : FnRec) (a : Abs) (F : AbsU)
    (v : ValueId) (k : RootId) (i : HStmt) : Option (Abs × AbsU) :=
  match objRoot? r a k, i.dsts, i.inst, factsStep structs F i with
  | some (u, c), [(x, _)], .objLoad ty (.var u'), some F' =>
    if u' = u ∧ tyMatchesClass structs Fe.Sonatina.H.sizeFuel ty c = true ∧ c.byteSize.any (· > 0) = true ∧
        v < b.values.size ∧ x ∉ a.dU ∧ F.objInit u = true ∧ valIs r v (some (.var x)) = true then
      some ({ a with dN := (v, c) :: a.dN, dU := x :: a.dU }, F')
    else none
  | _, _, _, _ => none

/-- `obj.store ty u o` of a whole flat object. -/
def rootStoreOk (structs : List (String × List Fe.Sonatina.Ty)) (r : FnRec) (a : Abs) (F : AbsU) (k : RootId)
    (x : ValueId) (i : HStmt) : Option (Abs × AbsU) :=
  match objRoot? r a k, i.dsts, i.inst, factsStep structs F i with
  | some (u, c), [], .objStore ty (.var u') o, some F' =>
    if u' = u ∧ c.flat = true ∧ a.cls x = some c ∧ valIs r x (some o) = true ∧
        tyMatchesClass structs Fe.Sonatina.H.sizeFuel ty c = true then some (a, F') else none
  | _, _, _, _ => none

/-- `p = obj.proj base o [j]; obj.store ty p q` of a field of a flat object. -/
def fieldStoreOk (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (r : FnRec) (a : Abs)
    (F : AbsU) (τ : List (Nat × Class)) (c : ValueId) (j : Nat) (x : ValueId) (i₁ i₂ : HStmt) : Option (Abs × AbsU) :=
  match i₁.dsts, i₁.inst, i₂.dsts, i₂.inst with
  | [(p, _)], .objProj base o [.imm 256 j'], [], .objStore ty (.var p') q =>
    match a.cls c, F.op o, (factsStep structs F i₁).bind fun F₁ => factsStep structs F₁ i₂ with
    | some (.obj (.agg cs)), .ptr k 0, some F' => match cs.get? j with
      | some cj =>
        if j' = j ∧ p' = p ∧ j < 2 ^ 256 ∧ cs.flat = true ∧ τ.contains (k, .agg cs) = true ∧
            (capFieldTy? P b c j).isSome = true ∧ a.cls x = some cj ∧ p ∉ a.dU ∧ valIs r c (some o) = true ∧
            valIs r x (some q) = true ∧ tyMatchesClass structs Fe.Sonatina.H.sizeFuel base (.agg cs) = true ∧
            tyMatchesClass structs Fe.Sonatina.H.sizeFuel ty cj = true then
          some ({ a with dU := p :: a.dU }, F')
        else none
      | none => none
    | _, _, _ => none
  | _, _, _, _ => none

/-- `mstore p x` of a word at a memory address. -/
def derefStoreOk (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (r : FnRec) (a : Abs)
    (F : AbsU) (p : ValueId) (pty : TypeId) (x : ValueId) (i : HStmt) : Option (Abs × AbsU) :=
  match i.dsts, i.inst, stepU structs F i with
  | [], .base (.mstore o q (.int 256)), some (F', _) => match a.cls x with
    | some (.word 256 _) =>
      if a.cls p = some .memWord ∧ ((b.values[p]?).bind fun info => ptrSpace? P info.ty) = some .memory ∧
          (int256Mem32? P pty).isSome = true ∧ valIs r p (some o) = true ∧ valIs r x (some q) = true then some (a, F')
      else none
    | _ => none
  | _, _, _ => none

/-- `to_be`, which is nothing here, by no instruction. -/
def toBeOk (P : Program) (b : Body) (r : FnRec) (a : Abs) (F : AbsU) (v : ValueId) (g : FuncId) (x : ValueId) :
    Option (Abs × AbsU) :=
  match P.funcs[g]?, a.cls x with
  | some f, some c => match f.kind, c with
    | .intrinsic (.builtin .ToBigEndian) ps _ _, .word 256 _ =>
      if P.target.name = "evm" ∧ ps.size = 1 ∧ ps.toList.all (wordParam P) = true ∧ v < b.values.size ∧
          valEq r v x = true then
        some ({ a with dN := (v, c) :: a.dN }, F)
      else none
    | _, _ => none
  | _, _ => none

/-- A statement on a local in an object, or on memory through a pointer. -/
def objHeapOk (structs : List (String × List Fe.Sonatina.Ty)) (P : Program) (b : Body) (r : FnRec) (a : Abs)
    (F : AbsU) (τ : List (Nat × Class)) : Statement → List HStmt → Option (Abs × AbsU)
  | ⟨id, .drop t⟩, [] => if dropNoneOk b a id t then some (a, F) else none
  | ⟨_, .define v (.makeView ⟨.root k, ⟨[]⟩, _⟩ _)⟩, [] => rootRefOk b r a F v k
  | ⟨_, .define v (.borrow ⟨.root k, ⟨[]⟩, _⟩ _ _)⟩, [] => rootRefOk b r a F v k
  | ⟨_, .define v (.load ⟨.root k, ⟨[]⟩, _⟩ _)⟩, [i] => rootLoadOk structs b r a F v k i
  | ⟨_, .store ⟨.root k, ⟨[]⟩, _⟩ x⟩, [i] => rootStoreOk structs r a F k x.value i
  | ⟨_, .store ⟨.capabilityTarget c, ⟨[.field j]⟩, _⟩ x⟩, [i₁, i₂] => fieldStoreOk structs P b r a F τ c j x.value i₁ i₂
  | ⟨_, .store ⟨.deref p, ⟨[]⟩, pty⟩ x⟩, [i] => derefStoreOk structs P b r a F p pty x.value i
  | ⟨_, .define v (.call _ g ⟨[x]⟩ ⟨[]⟩)⟩, [] => toBeOk P b r a F v g x.value
  | _, _ => none

/-! ## Runs of an object's store -/

section Sound

variable {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection}
  {base : Nat} {b : Body} {r : FnRec} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame}
  {env : HEnv} {hs : Fe.Sonatina.H.State} {β : List Nat} {F F' : AbsU} {a a' : Abs} {blk : Block}
  {id : Nat} {v : ValueId} {o : BOut} {τ : List (Nat × Class)}

theorem fits_words {structs : List (String × List Fe.Sonatina.Ty)} {st : Fe.Sonatina.H.State} :
    ∀ {hs : List Fe.Sonatina.H.Val} {tys : List Fe.Sonatina.Ty}, hs.length = tys.length → (∀ y ∈ hs, WordVal st y) →
      (∀ t ∈ tys, wordTy t) → Fe.Sonatina.H.Val.fitsEach structs hs tys = true
  | [], [], _, _, _ => by simp [Fe.Sonatina.H.Val.fitsEach]
  | y :: hs, t :: tys, hl, hy, ht => by
    have h1 := hy y List.mem_cons_self
    have h2 := ht t List.mem_cons_self
    have : y.fitsIn structs t = true := by
      rcases h2 with rfl | ⟨t', rfl⟩ <;> cases y <;> simp_all [WordVal, Fe.Sonatina.H.Val.fitsIn]
    simp only [Fe.Sonatina.H.Val.fitsEach, this, Bool.true_and]
    exact fits_words (by simpa using hl) (fun y h => hy y (List.mem_cons_of_mem _ h))
      (fun t h => ht t (List.mem_cons_of_mem _ h))
  | [], _ :: _, hl, _, _ | _ :: _, [], hl, _, _ => by simp at hl

/-- `obj.store` of a whole flat object. -/
theorem objStore_flat {c : Fe.Sonatina.H.Ctx} {ty : Fe.Sonatina.Ty} {cs : Fields} {p q : Fe.Sonatina.Operand}
    {ys : List Fe.Sonatina.H.Val} {k : Nat} (hf : cs.flat = true) (h0 : 0 < cs.len)
    (hm : tyMatchesClass c.structs Fe.Sonatina.H.sizeFuel ty (.agg cs) = true)
    (hp : evalOp env p = some (.ptr k 0)) (hq : evalOp env q = some (.agg ys)) (hl : ys.length = cs.len)
    (hy : ∀ y ∈ ys, WordVal hs y) (hb : ObjBlock hs k (32 * cs.len)) :
    stepInst c I env hs (.objStore ty p q) = .ok [] (hs.write (.at k 0) (Fe.Sonatina.H.Val.agg ys).cells) := by
  obtain ⟨tys, h1, h2, h3, h4, h5⟩ := flat_ty (fuel := 63) hf h0 hm
  have hfit : (Fe.Sonatina.H.Val.agg ys).fitsIn c.structs ty = true := by
    rw [Fe.Sonatina.H.Val.fitsIn_agg_of_ne_enum (fun n h => by subst h; simp [Fe.Sonatina.Ty.fieldTys] at h1), h1]
    exact fits_words (by rw [hl, h2]) hy h3
  obtain ⟨blk, hblk, -, hsz, -, hlt⟩ := hb
  have hr : hs.range (.ptr k 0) (32 * cs.len) = some (.at k 0) := by
    unfold Fe.Sonatina.H.State.range
    rw [if_neg (by omega)]
    simp only [hblk, hsz, Nat.zero_add, Nat.le_refl, hlt, and_self, ite_true]
  have h4' : Fe.Sonatina.H.Ty.hType c.structs Fe.Sonatina.H.sizeFuel ty = true := h4
  have h5' : Fe.Sonatina.H.sizeOf c.structs Fe.Sonatina.H.sizeFuel ty = some (32 * cs.len) := h5
  simp only [stepInst, hp, hq, Fe.Sonatina.H.Val.isScalar, ite_true, h4', hfit, Bool.and_self, h5', hr]

/-- `obj.store` of one word of an object. -/
theorem objStore_word {c : Fe.Sonatina.H.Ctx} {ty : Fe.Sonatina.Ty} {p q : Fe.Sonatina.Operand}
    {y : Fe.Sonatina.H.Val} {k n j : Nat} (ht : wordTy ty)
    (hp : evalOp env p = some (.ptr k j)) (hq : evalOp env q = some y)
    (hy : WordVal hs y) (hb : ObjBlock hs k n) (hj : j + 32 ≤ n) :
    stepInst c I env hs (.objStore ty p q) = .ok [] (hs.write (.at k j) y.cells) := by
  have hfit : y.fitsIn c.structs ty = true := by
    rcases ht with rfl | ⟨t', rfl⟩ <;> cases y <;> simp_all [WordVal, Fe.Sonatina.H.Val.fitsIn]
  obtain ⟨blk, hblk, -, hsz, -, hlt⟩ := hb
  have hr : hs.range (.ptr k j) 32 = some (.at k j) := by
    unfold Fe.Sonatina.H.State.range
    rw [if_neg (by omega)]
    simp only [hblk, hsz]
    rw [if_pos ⟨hj, by omega⟩]
  simp only [stepInst, hp, hq, Fe.Sonatina.H.Val.isScalar, ite_true, ht.hType, hfit, Bool.and_self, ht.sizeOf, hr]

/-! ## Soundness -/

/-- Writing a cell an object of the heap tier carries keeps the caller's cells. -/
theorem CellsKeep.setObj {n : Nat} {e : ObjEntry} {x : Value} (he : e ∈ G.objs) (hf : e.cell ∉ G.frozen)
    (hc : e.cell < s.cells.size) : CellsKeep n s (s.setCell e.cell x) G G := by
  refine ⟨Nat.le_of_eq (setCell_size ..).symm, fun id _ h => ?_, fun e he _ => ⟨e, he, rfl⟩, fun id _ y hy => ?_⟩
  · refine setCell_ne fun hid => ?_
    subst hid
    exact h.elim hf fun h => h ⟨e, he, rfl⟩
  · by_cases hid : id = e.cell
    · subst hid; exact ⟨x, setCell_self hc⟩
    · exact ⟨y, by rw [setCell_ne hid]; exact hy⟩

/-- What `objRoot?` finds. -/
theorem objRoot_sound {k u : Nat} {c : Class} (h : objRoot? r a k = some (u, c)) (hinv : Inv G s base P b r fr env a) :
    (∃ info, fr.body.roots[k]? = some info) ∧ ∃ e ∈ G.objs, fr.roots[k]? = some (some (.cell e.cell [])) ∧
      base ≤ e.cell ∧ e.cell ∉ G.frozen ∧ e.cls = c ∧ env[u]? = some (.ptr e.block 0) ∧ u ∈ a.dU := by
  unfold objRoot? at h
  split at h
  · next z u' c' hr hl =>
    cases h
    obtain ⟨hs, e, he, h1, h2, h3, h4, h5⟩ := hinv.roots.objSlots k z _ _ hr hl
    obtain ⟨info, hi, -⟩ := Option.any_eq_true _ _ |>.mp hs
    exact ⟨⟨info, hinv.body ▸ hi⟩, e, he, h1, h2, h3, h4, h5, hinv.varsIn _ (slot_mem_rootVars hl)⟩
  · cases h

/-- An object with a known word has been written. -/
theorem objInit_sound {u : Nat} {e : ObjEntry} (h : F.objInit u = true) (hf : HFacts β F G env hs)
    (hrel : StRel G s w hs) (he : e ∈ G.objs) (hu : env[u]? = some (.ptr e.block 0)) :
    ∃ x, s.cells[e.cell]? = some (some x) := by
  unfold AbsU.objInit at h
  split at h
  swap; · cases h
  next k o hop =>
  split at h
  swap; · cases h
  next n ls hB =>
  obtain ⟨l, hl, hn⟩ := List.any_eq_true.mp h
  simp only [decide_eq_true_eq] at hn
  have ha := hf.evalOp (o := .var u) hu
  rw [hop] at ha
  simp only [AHolds] at ha
  obtain ⟨⟨blk, hblk, -, hsz, hbsz, -⟩, hls⟩ := hf.op hB ha.1
  obtain ⟨y, hy, hok, -⟩ := hls l hl
  obtain ⟨x, hx, hm⟩ := hrel.objs.cell e he
  cases x with
  | some x => exact ⟨x, hx⟩
  | none =>
    exfalso
    obtain ⟨n', hn', blk', hblk', -, hsz', -⟩ := hrel.objs.block e he
    rw [hblk] at hblk'
    cases hblk'
    have hall := hm n' hn'
    obtain rfl : n' = n := hsz'.symm.trans hsz
    have hsub := cellsAt_subrange (o := l.1) (n := 32) hall hn
    rw [hy] at hsub
    obtain ⟨hlen, hwr⟩ : y.cells.length = 32 ∧ ∀ c ∈ y.cells, c.written = true := by
      cases y with
      | int b z =>
        refine ⟨Fe.Sonatina.H.cells_length _ rfl, fun c hc => ?_⟩
        simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hc
        obtain ⟨_, _, rfl⟩ := hc
        rfl
      | ptr b z =>
        refine ⟨Fe.Sonatina.H.cells_length _ rfl, fun c hc => ?_⟩
        simp only [Fe.Sonatina.H.Val.cells, List.mem_map] at hc
        obtain ⟨_, _, rfl⟩ := hc
        rfl
      | _ => exact hok.elim
    cases hc : y.cells with
    | nil => rw [hc] at hlen; simp at hlen
    | cons c cs =>
      rw [hc] at hsub hwr
      have h1 := List.all_eq_true.mp hsub c List.mem_cons_self
      have h2 := hwr c List.mem_cons_self
      cases c <;> simp_all [MByte.written]

theorem valRel_obj_whole {e : ObjEntry} {c : Class} {x : Value} (he : e ∈ G.objs) (hf : e.cell ∉ G.frozen)
    (hc : e.cls = c) (hx : s.cells[e.cell]? = some (some x)) :
    ValRel G s (.obj c) (.ref (.cell e.cell [])) (some (.ptr e.block 0)) := by
  simp only [ValRel]
  exact ⟨hf, ⟨x, hx⟩, e, he, rfl, rfl, by rw [hc]; cases c <;> rfl⟩

/-- A reference to a root. -/
theorem rootRef_sound {host : Fe.Host.Host Env World} {k : RootId} (hok : rootRefOk b r a F v k = some (a', F'))
    (hinv : Inv G s base P b r fr env a) (hf : HFacts β F G env hs) (hrel : StRel G s w hs)
    (hst : ∀ info cid, fr.body.roots[k]? = some info → fr.roots[k]? = some (some (.cell cid [])) → v < fr.env.size →
      Steps P host I ⟨fr :: rest⟩ s w ⟨(fr.setVal v (.ref (.cell cid []))).succ :: rest⟩ s w) :
    SimH P host I base b r rest G s w fr a' 1 β F' (.cont env hs) := by
  unfold rootRefOk at hok
  split at hok
  swap; · cases hok
  next u c hro =>
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hok
  obtain ⟨⟨hv, hin, hvv⟩, rfl, rfl⟩ := hok
  obtain ⟨⟨info, hi⟩, e, he, hloc, -, hnf, hcls, hu, hud⟩ := objRoot_sound hro hinv
  obtain ⟨x, hx⟩ := objInit_sound hin hf hrel he hu
  refine ⟨G, s, w, _, β, W.le_refl G, .refl base s G, hst info _ hi hloc (hinv.envSize ▸ hv), rfl, rfl, ?_, hrel,
    List.prefix_refl β, hf⟩
  refine hinv.setVal (fun _ _ => rfl) (fun _ h => h) hv ?_ (fun j hj => ?_)
  · rw [valIs_eq hvv]
    simp only [Option.bind_some, evalOp, hu]
    exact valRel_obj_whole he hnf hcls hx
  · rw [valIs_eq hvv] at hj
    cases hj
    exact hud

theorem rootLoad_sound {host : Fe.Host.Host Env World} {k : RootId} {pty : TypeId} {mode : ReadMode} {i : HStmt}
    (hok : rootLoadOk S.module.structs b r a F v k i = some (a', F')) (hinv : Inv G s base P b r fr env a)
    (hf : HFacts β F G env hs) (hat : AtStmt fr blk ⟨id, .define v (.load ⟨.root k, #[], pty⟩ mode)⟩)
    (hrel : StRel G s w hs) (hrun : InstRun S I env hs i o) :
    SimH P host I base b r rest G s w fr a' 1 β F' o := by
  unfold rootLoadOk at hok
  split at hok
  swap; · cases hok
  next u c x t ty u' F₁ hro hd hin hF =>
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hok
  obtain ⟨⟨rfl, hm, hpos, hv, hxU, hinit, hvv⟩, rfl, rfl⟩ := hok
  obtain ⟨⟨info, hi⟩, e, he, hloc, -, hnf, hcls, hu, hud⟩ := objRoot_sound hro hinv
  obtain ⟨y, hy⟩ := objInit_sound hinit hf hrel he hu
  obtain ⟨y', z, hy', y'', hg, hvr, hstep⟩ := objLoad_exec (S := S) (I := I) (o := .var u') hrel hu
    (valRel_obj_whole he hnf hcls hy) hm hpos
  cases hg
  obtain ⟨env', rfl, hb⟩ := hrun.of_ok (hin ▸ hstep)
  refine Sim.heap ?_ hf hrun hF
  rw [hd] at hb
  obtain rfl := bindVals_one hb
  refine ⟨G, s, w, _, W.le_refl G, .refl base s G,
    steps_loadCell P host I hat hi hloc hy' (hinv.envSize ▸ hv), rfl, rfl, ?_, hrel⟩
  refine hinv.setVal (fun j hj => insert_ne (fun h => hxU (h ▸ hj))) (fun _ h => List.mem_cons_of_mem _ h) hv ?_
    (fun j hj => ?_)
  · rw [valIs_eq hvv]
    simp only [Option.bind_some, evalOp, Std.TreeMap.getElem?_insert_self]
    exact hvr
  · rw [valIs_eq hvv] at hj
    cases hj
    exact List.mem_cons_self

theorem rootStore_sound {host : Fe.Host.Host Env World} {k : RootId} {pty : TypeId} {x : Fe.IR.Operand} {i : HStmt}
    (hok : rootStoreOk S.module.structs r a F k x.value i = some (a', F')) (hinv : Inv G s base P b r fr env a)
    (hf : HFacts β F G env hs) (hat : AtStmt fr blk ⟨id, .store ⟨.root k, #[], pty⟩ x⟩)
    (hrel : StRel G s w hs) (hrun : InstRun S I env hs i o) :
    SimH P host I base b r rest G s w fr a' 1 β F' o := by
  unfold rootStoreOk at hok
  split at hok
  swap; · cases hok
  next u c ty u' q F₁ hro hd hin hF =>
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hok
  obtain ⟨⟨rfl, hfl, hcx, hvx, hm⟩, rfl, rfl⟩ := hok
  obtain ⟨⟨info, hi⟩, e, he, hloc, -, hnf, hcls, hu, -⟩ := objRoot_sound hro hinv
  obtain ⟨cs, rfl, hfs, h0⟩ := Class.flat_inv hfl
  obtain ⟨y, hy, hvr⟩ := hinv.vals _ _ hcx
  rw [valIs_eq hvx, Option.bind_some] at hvr
  obtain ⟨xs, ys, rfl, hq, hfr⟩ := hvr.flat_inv
  obtain ⟨hl, -, hw⟩ := FieldsRel.wordVals hrel hfs hfr
  have hblk := (hrel.flat_size he hcls hfs h0).2
  have hstep := objStore_flat (c := S.ctx) (I := I) (p := .var u') hfs h0 hm hu hq hl hw hblk
  obtain ⟨env', rfl, hb⟩ := hrun.of_ok (hin ▸ hstep)
  refine Sim.heap ?_ hf hrun hF
  obtain ⟨-, rfl⟩ := bindVals_none hb
  have hcell : e.cell < s.cells.size := by
    obtain ⟨z, hz, -⟩ := hrel.objs.cell e he
    exact (Array.getElem?_eq_some_iff.mp hz).1
  rw [hq] at hvr
  exact ⟨G, _, w, _, W.le_refl G, .setObj he hnf hcell, steps_storeCell P host I hat hi hloc hy hcell, rfl, rfl,
    (hinv.mono (W.le_refl G) (.setObj he hnf hcell) hinv.spent).succ, hrel.flatStore he hcls hfs h0 hvr⟩

theorem flat_prefix : ∀ {cs : Fields} {i : Nat}, cs.flat = true → i ≤ cs.len → cs.prefixSize i = some (32 * i)
  | _, 0, _, _ => by simp [Fields.prefixSize]
  | .nil, _ + 1, _, h => by simp [Fields.len] at h
  | .cons c cs, i + 1, hf, h => by
    simp only [Fields.flat, Bool.and_eq_true] at hf
    have hc : c.byteSize = some 32 := by
      rcases Class.flatField_inv hf.1 with ⟨sg, rfl⟩ | rfl <;> simp [Class.byteSize]
    simp only [Fields.prefixSize, hc, flat_prefix hf.2 (Nat.le_of_succ_le_succ h), Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
    congr 1
    omega

/-- A part of a flat object of the object's own class is the object. -/
theorem flat_part {structs : List (String × List Fe.Sonatina.Ty)} {cs cs' : Fields} {ty : Fe.Sonatina.Ty}
    {path : List CellStep} {n : Nat} (hf : cs.flat = true) (h : partAt structs (.agg cs) ty path = some (.agg cs', n)) :
    path = [] := by
  have hno : ∀ {c : Class} {t : Fe.Sonatina.Ty} {p : List CellStep} {m : Nat}, c.flatField = true →
      partAt structs c t p ≠ some (.agg cs', m) := by
    intro c t p m hc
    rcases Class.flatField_inv hc with ⟨sg, rfl⟩ | rfl <;> cases p <;> simp [partAt]
  cases path with
  | nil => rfl
  | cons st path =>
    exfalso
    cases st with
    | field k =>
      simp only [partAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨c, hc, _, -, t, -, _, -, ⟨c', m⟩, hp, rfl, -⟩ := h
      exact hno (Fields.flat_get? hf hc).1 hp
    | index k =>
      cases ty <;> simp only [partAt, reduceCtorEq] at h
      split at h
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨c, hc, _, -, ⟨c', m⟩, hp, rfl, -⟩ := h
        exact hno (Fields.flat_get? hf hc).1 hp
      · cases h
    | variant => cases ty <;> simp [partAt] at h

theorem fieldStore_sound {host : Fe.Host.Host Env World} {c : ValueId} {j : Nat} {pty : TypeId} {x : Fe.IR.Operand}
    {i₁ i₂ : HStmt} (hok : fieldStoreOk S.module.structs P b r a F τ c j x.value i₁ i₂ = some (a', F'))
    (hinv : Inv G s base P b r fr env a) (hf : HFacts β F G env hs) (hτ : Typed β G τ)
    (hat : AtStmt fr blk ⟨id, .store ⟨.capabilityTarget c, #[.field j], pty⟩ x⟩)
    (hrel : StRel G s w hs) (hrun : SegRun S I env [i₁, i₂] hs o) :
    SimH P host I base b r rest G s w fr a' 1 β F' o := by
  unfold fieldStoreOk at hok
  split at hok
  swap; · cases hok
  next p t bty q j' ty p' q' hd₁ hi₁ hd₂ hi₂ =>
  split at hok
  swap; · cases hok
  next cs k F₂ hcc hopq hF =>
  split at hok
  swap; · cases hok
  next cj hcj =>
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hok
  obtain ⟨⟨rfl, rfl, hj, hfs, hk, hct, hcx, hpU, hvc, hvx, hm₁, hm₂⟩, rfl, rfl⟩ := hok
  obtain ⟨F₁, hF₁, hF₂⟩ := Option.bind_eq_some_iff.mp hF
  -- the object
  obtain ⟨yc, hyc, hvrc⟩ := hinv.vals _ _ hcc
  rw [valIs_eq hvc, Option.bind_some] at hvrc
  obtain ⟨cid, path, bk, off, rfl, hq⟩ := valRel_obj_unpack hvrc
  rw [hq] at hvrc
  have ha := hf.evalOp hq
  rw [hopq] at ha
  simp only [AHolds] at ha
  obtain ⟨hβ, rfl⟩ := ha
  obtain ⟨e, he, hβ', hcls⟩ := hτ k _ (by simpa using hk)
  rw [hβ] at hβ'
  simp only [Option.some.injEq] at hβ'
  subst hβ'
  have hvrc' := hvrc
  simp only [ValRel] at hvrc'
  obtain ⟨hnf, ⟨z, hz⟩, e', he', rfl, heb, hpart⟩ := hvrc'
  obtain rfl := hrel.objs.eq_of he' he (.inl heb)
  rw [hcls] at hpart
  obtain rfl := flat_part hfs hpart
  obtain ⟨hcf, hjl⟩ := Fields.flat_get? hfs hcj
  have h0 : 0 < cs.len := by omega
  -- the projection
  obtain ⟨doff, hpre, hstep₁, -⟩ := objProj_exec (S := S) (I := I) hrel hq hvrc hcj hj hm₁
  rw [flat_prefix hfs (Nat.le_of_lt hjl)] at hpre
  cases hpre
  -- the value stored
  obtain ⟨y, hy, hvry⟩ := hinv.vals _ _ hcx
  rw [valIs_eq hvx, Option.bind_some] at hvry
  obtain ⟨yv, hyv⟩ : ∃ yv, evalOp env q' = some yv := by
    cases hh : evalOp env q' with
    | some yv => exact ⟨yv, rfl⟩
    | none =>
      rw [hh] at hvry
      rcases Class.flatField_inv hcf with ⟨sg, rfl⟩ | rfl <;> cases y <;>
        first | simp [ValRel] at hvry | (next r => cases r <;> simp [ValRel] at hvry)
  rw [hyv] at hvry
  have hwy := hvry.wordVal hrel hcf
  have hty : wordTy ty := wordTy_of_match hcf hm₂
  -- the run
  have run₂ : ∀ {env₁ hs₁}, InstRun S I env hs i₁ (.cont env₁ hs₁) → env₁ = env.insert p' (.ptr e'.block (32 * j')) ∧
      hs₁ = hs := by
    intro env₁ hs₁ h
    obtain ⟨env₂, he, hb⟩ := h.of_ok (hi₁ ▸ hstep₁)
    simp only [BOut.cont.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hd₁, Nat.zero_add] at hb
    exact ⟨bindVals_one hb, rfl⟩
  cases hrun with
  | halt h =>
    obtain ⟨env₂, he, -⟩ := h.of_ok (hi₁ ▸ hstep₁)
    cases he
  | cons h₁ hr =>
    obtain ⟨rfl, rfl⟩ := run₂ h₁
    have hf₁ := factsStep_sound hf h₁ (W.le_refl G) hF₁
    have h₂ := hr.one
    have hq' : evalOp (env.insert p' (.ptr e'.block (32 * j'))) q' = some yv := by
      cases q' with
      | imm => exact hyv
      | var u =>
        have hu := hinv.rho _ _ hcx u (valIs_eq hvx)
        have hne : p' ≠ u := fun h => hpU (h ▸ hu)
        simp only [evalOp] at hyv ⊢
        rw [insert_ne hne]
        exact hyv
    have hblk := (hrel.flat_size he' hcls hfs h0).2
    have hstep₂ := objStore_word (c := S.ctx) (I := I) (p := .var p') (j := 32 * j') hty
      Std.TreeMap.getElem?_insert_self hq' hwy hblk (by omega)
    obtain ⟨env₂, rfl, hb⟩ := h₂.of_ok (hi₂ ▸ hstep₂)
    obtain ⟨-, rfl⟩ := bindVals_none hb
    have hf₂ := factsStep_sound hf₁ h₂ (W.le_refl G) hF₂
    obtain ⟨z', hset, hrel'⟩ := hrel.flatField he' hcls hfs h0 hz hcj hvry
    have hcell : e'.cell < s.cells.size := (Array.getElem?_eq_some_iff.mp hz).1
    obtain ⟨⟨T, part⟩, hct⟩ := Option.isSome_iff_exists.mp hct
    obtain ⟨cinfo, tinfo, ck, T', Tinfo, part', hci, hti, htk, hT, hpt, -⟩ := capFieldTy?_some hct
    have hinv₁ := (hinv.mono (W.le_refl G) (.setObj (x := z') he' hnf hcell) hinv.spent).succ
    refine ⟨G, _, w, _, β, W.le_refl G, .setObj he' hnf hcell,
      steps_storeCapField P host I hat hyc (hinv.body ▸ hci) hti htk hT hpt hy hz hset, rfl, rfl, ?_, hrel',
      List.prefix_refl β, hf₂⟩
    have hag : ∀ k ∈ a.dU, (env.insert p' (.ptr e'.block (32 * j')))[k]? = env[k]? := fun k hk =>
      insert_ne (fun h => hpU (h ▸ hk))
    exact ⟨hinv₁.work, hinv₁.pending, hinv₁.borrows, hinv₁.sessions,
      fun v c hv => (hinv₁.vals v c hv).imp fun _ hc =>
        ⟨hc.1, by rw [bind_evalOp_agree (hinv₁.rho v c hv) hag]; exact hc.2⟩,
      fun v c hv k hk => List.mem_cons_of_mem _ (hinv₁.rho v c hv k hk),
      hinv₁.roots.agree fun k hk => hag k (hinv₁.varsIn k hk),
      fun k hk => List.mem_cons_of_mem _ (hinv₁.varsIn k hk), hinv₁.body, hinv₁.flags, hinv₁.envSize, hinv₁.baseLe,
      fun k off len hw => let ⟨h1, h2⟩ := hinv₁.written k off len hw
        ⟨List.mem_cons_of_mem _ h1, fun blk o ho => h2 blk o (by rw [← hag k h1]; exact ho)⟩,
      hinv₁.spent, hinv₁.extIn, hinv₁.extSnaps,
      fun u k ht => let ⟨hu, tb, hs', he⟩ := hinv₁.tags u k ht; ⟨List.mem_cons_of_mem _ hu, tb, hs', by rwa [hag u hu]⟩⟩

theorem derefStore_sound {p : ValueId} {pty : TypeId} {x : Fe.IR.Operand} {i : HStmt}
    (hok : derefStoreOk S.module.structs P b r a F p pty x.value i = some (a', F'))
    (hinv : Inv G s base P b r fr env a) (hf : HFacts β F G env hs)
    (hat : AtStmt fr blk ⟨id, .store ⟨.deref p, #[], pty⟩ x⟩) (hrel : StRel G s w hs) (hrun : InstRun S I env hs i o) :
    SimH P (specHost regionLen creations) I base b r rest G s w fr a' 1 β F' o := by
  unfold derefStoreOk at hok
  split at hok
  swap; · cases hok
  next q₁ q₂ F₁ k hd hin hF =>
  split at hok
  swap; · cases hok
  next sg hcx =>
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hok
  obtain ⟨⟨hcp, hsp, hty, hvp, hvx⟩, rfl, rfl⟩ := hok
  obtain ⟨y₁, hy₁, hr₁⟩ := hinv.vals _ _ hcp
  obtain ⟨y₂, hy₂, hr₂⟩ := hinv.vals _ _ hcx
  rw [valIs_eq hvp, Option.bind_some] at hr₁
  rw [valIs_eq hvx, Option.bind_some] at hr₂
  obtain ⟨addr, h₁, rfl, hq₁, hw₁⟩ := memWord_ptr hr₁
  obtain ⟨n, rfl, hq₂⟩ := valRel_word256 hr₂
  rw [hq₂] at hr₂
  obtain ⟨m, hm, he, hlt⟩ := word_rel hr₂
  obtain ⟨pinfo, hpi, hsp⟩ := Option.bind_eq_some_iff.mp hsp
  obtain ⟨sg', hty⟩ := Option.isSome_iff_exists.mp hty
  obtain ⟨tinfo, ml, hti, htk, hml, hms⟩ := int256Mem32?_some hty
  obtain ⟨ptinfo, elem, hpt, hpk⟩ :
      ∃ ptinfo elem, P.types[pinfo.ty]? = some ptinfo ∧ ptinfo.kind = .ptr elem .memory := by
    unfold ptrSpace? at hsp
    split at hsp
    · next info hinfo =>
      split at hsp
      · next e sp hk => cases hsp; exact ⟨info, e, hinfo, hk⟩
      · cases hsp
    · cases hsp
  have hst := steps_storeDeref (regionLen := regionLen) (creations := creations) (I := I) (rest := rest) (s := s)
    (w := w) P hat hy₁ (hinv.body ▸ hpi) hpt hpk hti htk hml hms hy₂
  have hpat : (Sem.IntTy.mk 256 sg').pattern n = m := by
    simp only [wordVal?, Option.some.injEq] at hm
    exact hm
  rw [hpat] at hst
  rw [he] at hq₂
  have hR := mstore_put (R := fun x => x = .ok (unitValue, memPut w addr (natBytes m 32))) hin rfl hf hrel hq₁ hw₁ hq₂
    hlt hF hrun
  cases o with
  | halt out => obtain ⟨e, he, -⟩ := hR; cases he
  | cont env' hs' =>
    obtain ⟨x', w', G', hx, hG, ho, hsp, hrel', hf', hb⟩ := hR
    cases hx
    have hinv' : Inv G' s base P b r fr env a := hinv.mono hG (.same ho) (by rw [hsp]; exact hinv.spent)
    rcases hb with ⟨-, rfl, -⟩ | ⟨z, ty, h, hd', -⟩
    · exact ⟨G', s, _, _, β, hG, .same ho, hst, rfl, rfl, hinv'.succ, hrel', List.prefix_refl β, hf'⟩
    · rw [hd] at hd'; cases hd'

theorem toBe_sound {g : FuncId} {sp : String} {x : Fe.IR.Operand}
    (hok : toBeOk P b r a F v g x.value = some (a', F')) (hinv : Inv G s base P b r fr env a)
    (hf : HFacts β F G env hs) (hat : AtStmt fr blk ⟨id, .define v (.call sp g #[x] #[])⟩) (hrel : StRel G s w hs) :
    SimH P (specHost regionLen creations) I base b r rest G s w fr a' 1 β F' (.cont env hs) := by
  unfold toBeOk at hok
  split at hok
  swap; · cases hok
  next f c hfn hcx =>
  split at hok
  swap; · cases hok
  next ps res tyArgs sg hk =>
  simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hok
  obtain ⟨⟨htg, hsz, hpar, hv, hvv⟩, rfl, rfl⟩ := hok
  obtain ⟨y, hy, hr⟩ := hinv.vals _ _ hcx
  obtain ⟨n, rfl, hn⟩ := valRel_word256 hr
  rw [hn] at hr
  obtain ⟨m, hm, -, -⟩ := word_rel hr
  have hwa : WordArgs P ps #[.int n] [m] :=
    ⟨by simpa using hsz, fun p hp => List.all_eq_true.mp hpar p hp, by simp [List.mapM_cons, hm]⟩
  have hex : BuiltinRuns P regionLen creations .ToBigEndian ps res tyArgs #[.int n] I s w (.ok (.int n, w)) := by
    unfold BuiltinRuns
    obtain ⟨t, ht⟩ : ∃ t, ((ps.map (unwrapViewTy P))[0]? <|> some res) = some t := by
      cases (ps.map (unwrapViewTy P))[0]? <;> simp
    unfold intrinsic
    simp only [hwa.size, bne_self_eq_false, Bool.false_eq_true, ite_false, hwa.scalar, pure_bind, ht,
      expectSome_some, htg]
    rfl
  have hargs : ((#[x] : Array Fe.IR.Operand).mapM (fun o => fr.value o.value) : InterpM Env World (Array Value)) =
      pure #[.int n] := by
    rw [Array.mapM_eq_mapM_toList]
    simp [List.mapM_cons, Frame.value, hy]
  have hst := stepTo_builtin (rest := rest) hat hfn hk rfl hargs hwa.scalar hex (by rw [hinv.envSize]; exact hv)
  refine ⟨G, s, w, _, β, W.le_refl G, .refl base s G, .single hst, rfl, rfl, ?_, hrel, List.prefix_refl β, hf⟩
  refine hinv.setVal (fun _ _ => rfl) (fun _ h => h) hv ?_ (fun k hk => hinv.rho _ _ hcx k (valEq_eq hvv ▸ hk))
  rw [valEq_eq hvv, hn]
  exact hr

theorem dropNone_sound {host : Fe.Host.Host Env World} {t : DropTarget} (hok : dropNoneOk b a id t = true)
    (hinv : Inv G s base P b r fr env a) (hf : HFacts β F G env hs) (hat : AtStmt fr blk ⟨id, .drop t⟩)
    (hrel : StRel G s w hs) : SimH P host I base b r rest G s w fr a 1 β F (.cont env hs) := by
  simp only [dropNoneOk, Bool.and_eq_true] at hok
  obtain ⟨hd, ht⟩ := hok
  obtain ⟨d, hd, hp⟩ := Option.any_eq_true _ _ |>.mp hd
  obtain ⟨ds, hds, hd⟩ := Option.bind_eq_some_iff.mp hd
  refine ⟨G, s, w, _, β, W.le_refl G, .refl base s G, steps_dropNone P host I hat (hinv.body ▸ hds) hd
    (Array.isEmpty_iff.mp hp) ?_, rfl, rfl, hinv.succ, hrel, List.prefix_refl β, hf⟩
  rintro v rfl
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨x, hx, -⟩ := hinv.vals _ _ hc
  refine ⟨⟨x, hx⟩, ?_⟩
  have h1 := (Array.getElem?_eq_some_iff.mp hx).1
  rw [hinv.body]
  exact ⟨_, Array.getElem?_eq_getElem (by rw [← hinv.envSize]; exact h1)⟩

/-- **A statement on a local in an object, or on memory through a pointer.** -/
theorem objHeapOk_sound {st : Statement} {seg : List HStmt}
    (hok : objHeapOk S.module.structs P b r a F τ st seg = some (a', F')) (hinv : Inv G s base P b r fr env a)
    (hf : HFacts β F G env hs) (hτ : Typed β G τ) (hat : AtStmt fr blk st) (hrel : StRel G s w hs)
    (hrun : SegRun S I env seg hs o) :
    SimH P (specHost regionLen creations) I base b r rest G s w fr a' 1 β F' o := by
  unfold objHeapOk at hok
  split at hok
  · simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at hok
    obtain ⟨hok, rfl, rfl⟩ := hok
    cases hrun
    exact dropNone_sound hok hinv hf hat hrel
  · cases hrun
    exact rootRef_sound hok hinv hf hrel fun info cid h1 h2 h3 => steps_viewCell P _ I hat h1 h2 h3
  · cases hrun
    exact rootRef_sound hok hinv hf hrel fun info cid h1 h2 h3 => steps_borrowCell P _ I hat h1 h2 h3
  · exact rootLoad_sound hok hinv hf hat hrel hrun.one
  · exact rootStore_sound hok hinv hf hat hrel hrun.one
  · exact fieldStore_sound hok hinv hf hτ hat hrel hrun
  · exact derefStore_sound hok hinv hf hat hrel hrun.one
  · cases hrun
    exact toBe_sound hok hinv hf hat hrel
  · cases hok

end Sound

end Fe.Link2
