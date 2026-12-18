import Fe.Sonatina.Link2.Plan
import Fe.Sonatina.Link2.Statement
import Fe.Sem.Lemmas.Tactic
import Fe.Sem.Theory.Codec

/-!
# Link 2's simulation relation (`s4/link2/POC-PLAN.md` §3.1, `DESIGN-T5.md` §1)

The relation between a state of fe-spec's interpreter and a state of H, extended with the T5 memory interface
(`ObjEntry`, `HeapEntry`, `W`, `partAt`, `ObjRel`, `HeapRel`, `StRel`, and the four T5 `Class` cases in `ValRel`):

- `ValRel W s c x h`: the spec value `x` against what U holds for it (`h`, `none` when U holds nothing), under the
  class `c`.
- `WorldRel w st`: the spec's world against H's state, the same but for memory, which H keeps in its blocks.
- `CellsKeep n s s' G G'`: the cells below `n` that `G` keeps unchanged (frozen or not held in an H object) are the
  same in `s'` as in `s`, none removed, and no new object entry in `G'` claims a cell below `n`; with the default
  `G := {}`, every cell below `n` is unchanged.
- `ObjRel G s st`, `HeapRel G w st`, `StRel G s w st`: the worlds related, object-held cells and heap allocations
  related, written object bytes initialized, and H's heap requests within `G.req0 + G.spent` and above `G.alignedSum`.

The spec side of a simulation is a finite sequence of machine steps (`Steps`), from the frame `enter` makes: to a frame
at its `return` (`ReturnsTo`), or to a step that ends the run with an exit (`ExitsWith`).  `run` (a
`partial_fixpoint`) is unfolded one step at a time by fe-spec's `go_run`: `run_steps`, `run_exits`, `run_atReturn`.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem

/-! ## The ghost world -/

/-- An object-held spec cell: its spec cell id, its H object block, the class of the value it carries, and the
    object's U type (for `sizeOf` and `gepOffset`). -/
structure ObjEntry where
  cell : Nat
  block : Nat
  cls : Class
  ty : Fe.Sonatina.Ty
  deriving Repr, DecidableEq, Inhabited

/-- A heap allocation: the spec address `World.alloc` returned, its byte length, and the H `.malloc` block. -/
structure HeapEntry where
  addr : Nat
  len : Nat
  block : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The ghost world (`DESIGN-T5.md` §1.3): spec cells held in H objects, spec allocations held in H `.malloc` blocks,
    byte ranges written since allocation, caller object cells the running function may not touch, H's `heapReq` when
    the running function was entered, `align32` bytes requested since, and U's struct table for object layouts. -/
structure W where
  objs : List ObjEntry := []
  heap : List HeapEntry := []
  written : List (Nat × Nat × Nat) := []
  frozen : List Nat := []
  req0 : Nat := 0
  spent : Nat := 0
  structs : List (String × List Fe.Sonatina.Ty) := []
  deriving Repr, DecidableEq, Inhabited

/-- `W'` extends `W`: it holds every object, heap allocation, and written range `W` holds, keeps the same frozen set,
    entry heap request watermark, and struct table, and has spent at least as many heap bytes. -/
instance : LE W := ⟨fun a b =>
  (∀ x ∈ a.objs, x ∈ b.objs) ∧
  (∀ x ∈ a.heap, x ∈ b.heap) ∧
  (∀ x ∈ a.written, x ∈ b.written) ∧
  b.frozen = a.frozen ∧
  b.req0 = a.req0 ∧
  a.spent ≤ b.spent ∧
  b.structs = a.structs⟩

theorem W.le_refl (a : W) : a ≤ a :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, rfl, rfl, Nat.le_refl _, rfl⟩

theorem W.le_trans {a b c : W} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c :=
  ⟨fun x h => h₂.1 x (h₁.1 x h),
   fun x h => h₂.2.1 x (h₁.2.1 x h),
   fun x h => h₂.2.2.1 x (h₁.2.2.1 x h),
   h₂.2.2.2.1.trans h₁.2.2.2.1,
   h₂.2.2.2.2.1.trans h₁.2.2.2.2.1,
   Nat.le_trans h₁.2.2.2.2.2.1 h₂.2.2.2.2.2.1,
   h₂.2.2.2.2.2.2.trans h₁.2.2.2.2.2.2⟩

/-- The heap requests the ghost world's allocations account for: each length rounded up to whole words. -/
def W.alignedSum (a : W) : Nat := (a.heap.map fun e => Fe.Sonatina.H.align32 e.len).sum

/-- The callee's initial ghost world from caller world `G`, with frozen set `frozen'` and entry heap request `req0'`. -/
def W.forCall (G : W) (frozen' : List Nat) (req0' : Nat) : W :=
  { G with frozen := frozen', req0 := req0', spent := 0 }

/-- The caller's ghost world restored after a callee returns in `G_out`. -/
def W.afterCall (G G_out : W) : W :=
  { G_out with frozen := G.frozen, req0 := G.req0, spent := G.spent + G_out.spent }

/-! ## Object layout parts and H-memory predicates -/

/-- The `k`-th field class of an aggregate's `Fields`. -/
def Fields.get? : Fields → Nat → Option Class
  | .nil, _ => none
  | .cons c _, 0 => some c
  | .cons _ cs, k + 1 => cs.get? k

mutual
/-- Byte size of a value of class `c` in H object layout, independent of struct names. -/
def Class.byteSize : Class → Option Nat
  | .word _ _ | .stateRef _ | .str | .statePtr _ | .laneRef .. | .obj _ | .zeroRef | .memWord => some 32
  | .agg cs => Fields.byteSize cs
  | .erased | .erasedCap | .snap _ | .dynString | .enum _ => none

def Fields.byteSize : Fields → Option Nat
  | .nil => some 0
  | .cons c cs => do return (← c.byteSize) + (← cs.byteSize)
end

/-- Sum of `Class.byteSize` of the first `k` fields of `cs`. -/
def Fields.prefixSize : Fields → Nat → Option Nat
  | _, 0 => some 0
  | .cons c cs, k + 1 => do return (← c.byteSize) + (← cs.prefixSize k)
  | .nil, _ + 1 => none

/-- Structurally recursive field-list matcher (avoids well-founded recursion so `decide +kernel` reduces). -/
def matchFields (f : Fe.Sonatina.Ty → Class → Bool) : List Fe.Sonatina.Ty → Fields → Bool
  | [], .nil => true
  | t :: ts, .cons c cs => f t c && matchFields f ts cs
  | _, _ => false

/-- Whether H type `ty` has the leaf-for-leaf layout of class `c` under `structs` within `fuel`. -/
def tyMatchesClass (structs : List (String × List Fe.Sonatina.Ty)) : Nat → Fe.Sonatina.Ty → Class → Bool
  | _, .int bits, .word bits' _ => bits == bits' && Fe.Sonatina.H.widths.contains bits
  | _, .int bits, .stateRef _ => bits == 256
  | _, .int bits, .str => bits == 256
  | _, .int bits, .statePtr _ => bits == 256
  | _, .int bits, .laneRef .. => bits == 256
  | _, .ptr _, .memWord => true
  | _, .int bits, .memWord => bits == 256
  | _, .objRef _, .obj _ | _, .ptr _, .obj _ => true
  | _, .objRef _, .zeroRef | _, .ptr _, .zeroRef => true
  | fuel + 1, .struct name, .agg cs =>
    match structs.lookup name with
    | some tys => matchFields (tyMatchesClass structs fuel) tys cs
    | none => false
  | fuel + 1, .array elem len, .agg cs =>
    Fe.Sonatina.H.Ty.hType structs fuel elem && (Fe.Sonatina.H.sizeOf structs fuel elem).isSome &&
      matchFields (tyMatchesClass structs fuel) (List.replicate len elem) cs
  | _, _, _ => false

def fieldsMatchClass (structs : List (String × List Fe.Sonatina.Ty)) (fuel : Nat) :
    List Fe.Sonatina.Ty → Fields → Bool :=
  matchFields (tyMatchesClass structs fuel)

/-- The class and byte offset of the part at `path` inside an object of root class `c` and U type `ty`, under struct
    table `structs`: `[]` gives `(c, 0)`; `.field k` steps through an `.agg` class via `Ty.fieldTys` and `sizeOf`;
    `.index k` steps through an `.agg` class and an `.array` U type (in bounds) via `H.gepOffset`. -/
def partAt (structs : List (String × List Fe.Sonatina.Ty)) :
    Class → Fe.Sonatina.Ty → List CellStep → Option (Class × Nat)
  | c, _, [] => some (c, 0)
  | .agg cs, ty, .field k :: rest => do
    let c' ← cs.get? k
    let fields ← ty.fieldTys structs
    let fty ← fields[k]?
    let off ← (fields.take k).foldlM (fun acc t => (acc + ·) <$> Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel t) 0
    let (c'', off') ← partAt structs c' fty rest
    return (c'', off + off')
  | .agg cs, .array elem len, .index k :: rest => do
    if k < len then
      let c' ← cs.get? k
      let off ← Fe.Sonatina.H.gepOffset structs (·.word fun _ => 0) (.array elem len) [.int 256 k]
      let (c'', off') ← partAt structs c' elem rest
      return (c'', off + off')
    else none
  | _, _, _ :: _ => none

/-- Block `b` of `st` is an H object block of `n < 2 ^ 256` bytes. -/
def ObjBlock (st : Fe.Sonatina.H.State) (b n : Nat) : Prop :=
  ∃ blk, st.blocks[b]? = some blk ∧ blk.kind = .obj ∧ blk.size = n ∧ blk.bytes.size = n ∧ n < 2 ^ 256

/-- Block `b` of `st` is an H `.malloc` block of `n` bytes. -/
def MallocBlock (st : Fe.Sonatina.H.State) (b n : Nat) : Prop :=
  ∃ blk, st.blocks[b]? = some blk ∧ blk.kind = .malloc ∧ blk.size = n ∧ blk.bytes.size = n

/-- Block `b` of `st` is an H object block. -/
def IsObj (st : Fe.Sonatina.H.State) (b : Nat) : Prop :=
  ∃ blk, st.blocks[b]? = some blk ∧ blk.kind = .obj

/-- Byte `o` of block `b` lies in some range recorded as written in `G.written`. -/
def Written (G : W) (b o : Nat) : Prop :=
  ∃ lo hi, (b, lo, hi) ∈ G.written ∧ lo ≤ o ∧ o < hi

/-- Byte `o` of block `b` in `st` is the plain byte `x`. -/
def PlainByte (st : Fe.Sonatina.H.State) (b o : Nat) (x : UInt8) : Prop :=
  ∃ blk, st.blocks[b]? = some blk ∧ blk.bytes[o]? = some (.byte x)

/-- Every pointer fragment stored in block `b` of `st` names an allocated block of `st`. -/
def BlockFragsOk (st : Fe.Sonatina.H.State) (b : Nat) : Prop :=
  ∀ blk, st.blocks[b]? = some blk → ∀ c ∈ blk.bytes, ∀ b' o' i, c = .frag b' o' i → b' < st.blocks.size

/-- A typed load of type `ty` at offset `0` of block `b` in `st` yields `hv`, matching `H/Inst.lean`'s `objLoad`
    cases (`loadTy` / `Val.zeroOf` for `Ty.hType`, or `loadV` for enum-holding `Ty.vType`). -/
def LoadAt (structs : List (String × List Fe.Sonatina.Ty)) (st : Fe.Sonatina.H.State) (b : Nat)
    (ty : Fe.Sonatina.Ty) (hv : Fe.Sonatina.H.Val) : Prop :=
  if Fe.Sonatina.H.Ty.hType structs Fe.Sonatina.H.sizeFuel ty then
    match Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel ty with
    | some 0 => Fe.Sonatina.H.Val.zeroOf structs Fe.Sonatina.H.sizeFuel ty = some hv
    | some _ => ∃ m, st.loadTy structs b Fe.Sonatina.H.sizeFuel 0 ty = some (hv, m)
    | none => False
  else if Fe.Sonatina.H.Ty.vType structs Fe.Sonatina.H.sizeFuel ty then
    ∃ m, st.loadV structs b Fe.Sonatina.H.sizeFuel 0 ty = some (hv, m)
  else False

/-! ## Values, worlds, frames -/

/-- The reference is to a part of a packed storage-map entry, which the spec reaches through the collection's codec:
    `afterPlace` and `effectLocated` call its `get` for it, and copy it into a cell before a value or an effect argument
    holds it. -/
def entryLane? : Ref → Bool
  | .entryLane .. => true
  | _ => false

/-- A reference the spec reaches with no codec and no lane copy: at no entry lane, in no partial lane (`packedLane?`
    of it is false under any `pinRef`, and `wholeRef` keeps it). -/
def plainRef : Ref → Bool
  | .entryLane .. => false
  | .host _ _ (some l) => !l.partial
  | _ => true

theorem plainRef_wholeRef_pinRef {P : Program} {ty : TypeId} {r : Ref} (h : plainRef r = true) :
    entryLane? r = false ∧
    packedLane? (pinRef P ty r) = false ∧
    plainRef (wholeRef (pinRef P ty r)) = true := by
  cases r with
  | cell _ _ => simp [entryLane?, pinRef, packedLane?, wholeRef, plainRef]
  | host sp a l =>
    cases l with
    | none => simp [entryLane?, pinRef, packedLane?, wholeRef, plainRef]
    | some l =>
      simp only [plainRef, Bool.not_eq_true'] at h
      cases hpin : pinnedSpace P ty sp <;> simp [entryLane?, pinRef, hpin, packedLane?, wholeRef, plainRef, h]
  | entryLane _ _ _ _ _ _ _ => simp [plainRef] at h

mutual

/-- A spec value `x` against what U holds for it, under class `c` (`h` is `none` when U holds nothing), in the cells
    `s` and ghost world `W`. -/
def ValRel (W : W) (s : InterpState) : Class → Value → Option Fe.Sonatina.H.Val → Prop
  | .word bits signed, .int n, some (.int b x) =>
    b = bits ∧ x = (IntTy.mk bits signed).pattern n ∧ bits ≠ 1 ∧ (IntTy.mk bits signed).fits n = true
  | .word bits _, .bool c, some (.int b x) => bits = 1 ∧ b = 1 ∧ x = if c then 1 else 0
  | .erased, _, none => True
  | .erasedCap, .ref r, none => plainRef r = true
  | .stateRef sp, .ref (.host sp' a lane), some (.int b a') => sp' = sp ∧ lane = none ∧ b = 256 ∧ a' = a
  | .agg cs, .agg xs, some (.agg hs) => FieldsRel W s cs xs.toList hs
  | .snap c, .ref (.cell id path), h =>
    (id ∈ W.frozen ∨ ¬ ∃ e ∈ W.objs, e.cell = id) ∧
    ∃ x v, s.cells[id]? = some (some x) ∧ x.get path = .ok v ∧ ValRel W s c v h
  | .str, .word w, some (.int b x) => b = 256 ∧ x = w
  | .zeroRef, .ref r, some (.ptr _ _) => plainRef r = true
  | .laneRef sp off wd sh pt, .ref (.host sp' a (some l)), some (.int b a') =>
    sp' = sp ∧ l.offset = off ∧ l.width = wd ∧ l.shared = sh ∧ l.partial = pt ∧ b = 256 ∧ a' = a
  | .statePtr sp, .ptr a, some (.int b a') => sp ≠ .memory ∧ b = 256 ∧ a' = a ∧ a < 2 ^ 256
  | .obj c, .ref (.cell id path), some (.ptr blk o) =>
    id ∉ W.frozen ∧ (∃ x, s.cells[id]? = some (some x)) ∧
    ∃ e ∈ W.objs, e.cell = id ∧ e.block = blk ∧ partAt W.structs e.cls e.ty path = some (c, o)
  | .memWord, .ptr n, some (.ptr blk o) =>
    ∃ e ∈ W.heap, e.block = blk ∧ o ≤ e.len ∧ n = e.addr + o
  | .dynString, .agg xs, some (.agg hs) =>
    ∃ p len encSize blk off lenU encSizeU e,
      xs = #[.ptr p, .int len, .int encSize] ∧
      hs = [.ptr blk off, .int 256 lenU, .int 256 encSizeU] ∧
      e ∈ W.heap ∧ e.block = blk ∧ p = e.addr + off ∧
      len = (lenU : Int) ∧ encSize = (encSizeU : Int) ∧
      encSizeU = 32 + ((lenU + 31) / 32) * 32 ∧
      off + encSizeU ≤ e.len ∧ encSizeU < 2 ^ 256 ∧
      ∀ i < encSizeU, Written W blk (off + i)
  | .enum vs, .variant tag xs, some (.agg hs) =>
    ∃ tb hfs, hs = [.int tb tag, .agg hfs] ∧ VariantsRel W s vs tag xs.toList hfs
  | _, _, _ => False

/-- The fields of a struct or tuple against an aggregate's, each under its class. -/
def FieldsRel (W : W) (s : InterpState) : Fields → List Value → List Fe.Sonatina.H.Val → Prop
  | .nil, [], [] => True
  | .cons c cs, x :: xs, h :: hs => ValRel W s c x (some h) ∧ FieldsRel W s cs xs hs
  | _, _, _ => False

/-- The payload of variant `tag` of an enum against its U payload fields. -/
def VariantsRel (W : W) (s : InterpState) : Variants → Nat → List Value → List Fe.Sonatina.H.Val → Prop
  | .vnil, _, _, _ => False
  | .vcons fs _, 0, xs, hs => FieldsRel W s fs xs hs
  | .vcons _ vs, k + 1, xs, hs => VariantsRel W s vs k xs hs

end

theorem variantsRel_iff {G : W} {s : InterpState} :
    ∀ {vs : Variants} {tag : Nat} {xs : List Value} {hs : List Fe.Sonatina.H.Val},
    VariantsRel G s vs tag xs hs ↔ ∃ fs, vs.get? tag = some fs ∧ FieldsRel G s fs xs hs
  | .vnil, _, _, _ => by simp [VariantsRel, Variants.get?]
  | .vcons _ _, 0, _, _ => by simp [VariantsRel, Variants.get?]
  | .vcons _ vs, k + 1, _, _ => variantsRel_iff (vs := vs) (tag := k)

/-! ## Classes that read no cell -/

mutual

/-- A class whose relation reads no cell: no view of a cell anywhere in it. -/
def Class.cellFree : Class → Bool
  | .snap _ | .obj _ => false
  | .agg cs => Fields.cellFree cs
  | .enum vs => Variants.cellFree vs
  | _ => true

/-- Fields none of whose classes reads a cell. -/
def Fields.cellFree : Fields → Bool
  | .nil => true
  | .cons c cs => c.cellFree && Fields.cellFree cs

/-- Variants none of whose field classes reads a cell. -/
def Variants.cellFree : Variants → Bool
  | .vnil => true
  | .vcons fs vs => Fields.cellFree fs && Variants.cellFree vs

end

theorem Variants.cellFree_get? :
    ∀ {vs : Variants} {k : Nat} {fs : Fields},
    Variants.cellFree vs = true → vs.get? k = some fs → Fields.cellFree fs = true
  | .vnil, _, _, _, hg => by cases hg
  | .vcons _ _, 0, _, hc, hg => by
    simp only [Variants.cellFree, Bool.and_eq_true] at hc
    cases hg; exact hc.1
  | .vcons _ vs, k + 1, _, hc, hg => by
    simp only [Variants.cellFree, Bool.and_eq_true] at hc
    exact Variants.cellFree_get? (vs := vs) (k := k) hc.2 hg

/-- A value related under a class that reads no cell stays related in any cells. -/
theorem ValRel.cells {G : W} {s s' : InterpState} (c : Class) :
    c.cellFree = true → ∀ {x : Value} {h : Option Fe.Sonatina.H.Val}, ValRel G s c x h → ValRel G s' c x h := by
  refine Class.rec
    (motive_1 := fun c => c.cellFree = true → ∀ {x : Value} {h : Option Fe.Sonatina.H.Val},
      ValRel G s c x h → ValRel G s' c x h)
    (motive_2 := fun cs => Fields.cellFree cs = true → ∀ (xs : List Value) (hs : List Fe.Sonatina.H.Val),
      FieldsRel G s cs xs hs → FieldsRel G s' cs xs hs)
    (motive_3 := fun vs => Variants.cellFree vs = true → ∀ (tag : Nat) (xs : List Value) (hs : List Fe.Sonatina.H.Val),
      VariantsRel G s vs tag xs hs → VariantsRel G s' vs tag xs hs)
    ?word ?erased ?erasedCap ?stateRef ?agg ?snap ?str ?zeroRef ?laneRef ?statePtr ?obj ?memWord ?dynString ?enum ?nil ?cons ?vnil ?vcons c
  case enum =>
    intro vs ih hc x h hr
    simp only [Class.cellFree] at hc
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | variant tag xs => cases v with
        | agg hs =>
          obtain ⟨tb, hfs, hhs, hvr⟩ := hr
          exact ⟨tb, hfs, hhs, ih hc tag xs.toList hfs hvr⟩
        | _ => exact hr
      | _ => cases v <;> exact hr
  case vnil =>
    intro _ tag _ _ hr; exact hr
  case vcons =>
    intro fs vs ih₁ ih₂ hc tag xs hs hr
    simp only [Variants.cellFree, Bool.and_eq_true] at hc
    cases tag with
    | zero => exact ih₁ hc.1 xs hs hr
    | succ k => exact ih₂ hc.2 k xs hs hr
  case agg =>
    intro cs ih hc x h hr
    simp only [Class.cellFree] at hc
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | agg xs => cases v with
        | agg hs => exact ih hc _ _ hr
        | _ => exact hr
      | _ => cases v <;> exact hr
  case snap =>
    intro c _ hc
    simp [Class.cellFree] at hc
  case obj =>
    intro c _ hc
    simp [Class.cellFree] at hc
  case nil =>
    intro _ xs hs hr
    cases xs <;> cases hs <;> exact hr
  case cons =>
    intro c cs ih₁ ih₂ hc xs hs hr
    simp only [Fields.cellFree, Bool.and_eq_true] at hc
    cases xs <;> cases hs
    case cons.cons => exact ⟨ih₁ hc.1 hr.1, ih₂ hc.2 _ _ hr.2⟩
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

/-- `ValRel` depends only on `objs`, `heap`, `written`, `frozen`, and `structs` of `W`. -/
theorem ValRel.worldFields {G G' : W} {s : InterpState}
    (ho : G'.objs = G.objs) (hh : G'.heap = G.heap) (hf : G'.frozen = G.frozen) (hs : G'.structs = G.structs)
    (hwr : G'.written = G.written)
    (c : Class) : ∀ {x : Value} {h : Option Fe.Sonatina.H.Val}, ValRel G s c x h → ValRel G' s c x h := by
  intro x h
  refine Class.rec
    (motive_1 := fun c => ∀ (x : Value) (h : Option Fe.Sonatina.H.Val), ValRel G s c x h → ValRel G' s c x h)
    (motive_2 := fun cs => ∀ (xs : List Value) (hs' : List Fe.Sonatina.H.Val), FieldsRel G s cs xs hs' →
      FieldsRel G' s cs xs hs')
    (motive_3 := fun vs => ∀ (tag : Nat) (xs : List Value) (hs' : List Fe.Sonatina.H.Val),
      VariantsRel G s vs tag xs hs' → VariantsRel G' s vs tag xs hs')
    ?word ?erased ?erasedCap ?stateRef ?agg ?snap ?str ?zeroRef ?laneRef ?statePtr ?obj ?memWord ?dynString ?enum ?nil ?cons ?vnil ?vcons c x h
  case enum =>
    intro vs ih x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | variant tag xs => cases v with
        | agg hs' =>
          obtain ⟨tb, hfs, hhs, hvr⟩ := hr
          exact ⟨tb, hfs, hhs, ih tag xs.toList hfs hvr⟩
        | _ => exact hr
      | _ => cases v <;> exact hr
  case vnil =>
    intro tag _ _ hr; exact hr
  case vcons =>
    intro fs vs ih₁ ih₂ tag xs hs' hr
    cases tag with
    | zero => exact ih₁ xs hs' hr
    | succ k => exact ih₂ k xs hs' hr
  case agg =>
    intro cs ih x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | agg xs => cases v with
        | agg hs' => exact ih _ _ hr
        | _ => exact hr
      | _ => cases v <;> exact hr
  case snap =>
    intro c ih x h hr
    cases x with
    | ref r => cases r with
      | cell id path =>
        obtain ⟨hcell, y, v, hy, hv, hr'⟩ := hr
        exact ⟨by rwa [hf, ho], y, v, hy, hv, ih _ _ hr'⟩
      | _ => cases h with
        | none => exact hr
        | some v => cases v <;> exact hr
    | _ => cases h with
      | none => exact hr
      | some v => cases v <;> exact hr
  case obj =>
    intro c _ x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r with
        | cell id path => cases v with
          | ptr blk o =>
            obtain ⟨hnf, hinit, e, he, hc, hb, hp⟩ := hr
            exact ⟨by rwa [hf], hinit, e, by rwa [ho], hc, hb, by rwa [hs]⟩
          | _ => exact hr
        | _ => cases v <;> exact hr
      | _ => cases v <;> exact hr
  case memWord =>
    intro x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ptr n => cases v with
        | ptr blk o =>
          obtain ⟨e, he, rest⟩ := hr
          exact ⟨e, by rwa [hh], rest⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case dynString =>
    intro x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | agg xs =>
        cases v with
        | agg hs' =>
          obtain ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs, hhs, he, hblk, hp, hlen, henc, hsz, hfit, hlt, hwrit⟩ := hr
          exact ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs, hhs, by rwa [hh], hblk, hp, hlen, henc, hsz, hfit, hlt,
            fun i hi => by
              obtain ⟨lo, hi', hm, hlo, hhi⟩ := hwrit i hi
              exact ⟨lo, hi', by rwa [hwr], hlo, hhi⟩⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case nil =>
    intro xs hs' hr
    cases xs <;> cases hs' <;> exact hr
  case cons =>
    intro c cs ih₁ ih₂ xs hs' hr
    cases xs <;> cases hs'
    case cons.cons => exact ⟨ih₁ _ _ hr.1, ih₂ _ _ hr.2⟩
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

/-- The cells below `n` that `G` keeps unchanged (frozen or not held in an H object) are the same in `s'` as in `s`,
    `s'` has at least as many, and no new object entry in `G'` claims a cell below `n`.
    With the defaults `G := {}` and `G' := G`, every cell below `n` is unchanged. -/
def CellsKeep (n : Nat) (s s' : InterpState) (G : W := {}) (G' : W := G) : Prop :=
  s.cells.size ≤ s'.cells.size ∧
  (∀ id, id < n → (id ∈ G.frozen ∨ ¬ ∃ e ∈ G.objs, e.cell = id) → s'.cells[id]? = s.cells[id]?) ∧
  (∀ e ∈ G'.objs, e.cell < n → ∃ e' ∈ G.objs, e'.cell = e.cell) ∧
  (∀ id, id < n → ∀ x, s.cells[id]? = some (some x) → ∃ x', s'.cells[id]? = some (some x'))

theorem CellsKeep.refl (n : Nat) (s : InterpState) (G : W := {}) : CellsKeep n s s G G :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun e he _ => ⟨e, he, rfl⟩, fun _ _ x hx => ⟨x, hx⟩⟩

theorem CellsKeep.weakenG {n : Nat} {s s' : InterpState} (h : CellsKeep n s s') (G : W) : CellsKeep n s s' G G :=
  ⟨h.1, fun id hid _ => h.2.1 id hid (.inr fun ⟨_, hm, _⟩ => nomatch hm), fun e he _ => ⟨e, he, rfl⟩, h.2.2.2⟩

theorem CellsKeep.trans {n : Nat} {s s₁ s₂ : InterpState} {G G₁ G₂ : W}
    (h₁ : CellsKeep n s s₁ G G₁) (h₂ : CellsKeep n s₁ s₂ G₁ G₂) (hf : G₁.frozen = G.frozen) :
    CellsKeep n s s₂ G G₂ :=
  ⟨Nat.le_trans h₁.1 h₂.1,
   fun id hid hok =>
     have hok₁ : id ∈ G₁.frozen ∨ ¬ ∃ e ∈ G₁.objs, e.cell = id := by
       rcases hok with hfr | hno
       · exact .inl (hf ▸ hfr)
       · exact .inr fun ⟨e, he, hc⟩ =>
           let ⟨e', he', hc'⟩ := h₁.2.2.1 e he (hc ▸ hid)
           hno ⟨e', he', hc'.trans hc⟩
     (h₂.2.1 id hid hok₁).trans (h₁.2.1 id hid hok),
   fun e he hlt =>
     let ⟨e₁, he₁, hc₁⟩ := h₂.2.2.1 e he hlt
     let ⟨e₀, he₀, hc₀⟩ := h₁.2.2.1 e₁ he₁ (hc₁ ▸ hlt)
     ⟨e₀, he₀, hc₀.trans hc₁⟩,
   fun id hid x hx =>
     let ⟨x₁, hx₁⟩ := h₁.2.2.2 id hid x hx
     h₂.2.2.2 id hid x₁ hx₁⟩

theorem CellsKeep.mono {n m : Nat} {s s' : InterpState} {G G' : W} (h : CellsKeep n s s' G G') (hm : m ≤ n) :
    CellsKeep m s s' G G' :=
  ⟨h.1, fun id hid hok => h.2.1 id (Nat.lt_of_lt_of_le hid hm) hok,
   fun e he hlt => h.2.2.1 e he (Nat.lt_of_lt_of_le hlt hm),
   fun id hid x hx => h.2.2.2 id (Nat.lt_of_lt_of_le hid hm) x hx⟩

/-- A related value stays related in a larger ghost world and in cells that keep the old ones. -/
theorem ValRel.mono {G G' : W} {s s' : InterpState} (hW : G ≤ G') (hk : CellsKeep s.cells.size s s' G G')
    (c : Class) : ∀ {x : Value} {h : Option Fe.Sonatina.H.Val}, ValRel G s c x h → ValRel G' s' c x h := by
  intro x h
  refine Class.rec
    (motive_1 := fun c => ∀ (x : Value) (h : Option Fe.Sonatina.H.Val), ValRel G s c x h → ValRel G' s' c x h)
    (motive_2 := fun cs => ∀ (xs : List Value) (hs : List Fe.Sonatina.H.Val), FieldsRel G s cs xs hs →
      FieldsRel G' s' cs xs hs)
    (motive_3 := fun vs => ∀ (tag : Nat) (xs : List Value) (hs : List Fe.Sonatina.H.Val),
      VariantsRel G s vs tag xs hs → VariantsRel G' s' vs tag xs hs)
    ?word ?erased ?erasedCap ?stateRef ?agg ?snap ?str ?zeroRef ?laneRef ?statePtr ?obj ?memWord ?dynString ?enum ?nil ?cons ?vnil ?vcons c x h
  case enum =>
    intro vs ih x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | variant tag xs => cases v with
        | agg hs =>
          obtain ⟨tb, hfs, hhs, hvr⟩ := hr
          exact ⟨tb, hfs, hhs, ih tag xs.toList hfs hvr⟩
        | _ => exact hr
      | _ => cases v <;> exact hr
  case vnil =>
    intro tag _ _ hr; exact hr
  case vcons =>
    intro fs vs ih₁ ih₂ tag xs hs hr
    cases tag with
    | zero => exact ih₁ xs hs hr
    | succ k => exact ih₂ k xs hs hr
  case agg =>
    intro cs ih x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r <;> cases v <;> exact hr
      | agg xs => cases v with
        | agg hs => exact ih _ _ hr
        | _ => exact hr
      | _ => cases v <;> exact hr
  case snap =>
    intro c ih x h hr
    cases x with
    | ref r => cases r with
      | cell id path =>
        obtain ⟨hcell, y, v, hy, hv, hr'⟩ := hr
        obtain ⟨hid, -⟩ := Array.getElem?_eq_some_iff.mp hy
        have hcell' : id ∈ G'.frozen ∨ ¬ ∃ e ∈ G'.objs, e.cell = id := by
          rcases hcell with hfr | hno
          · exact .inl (hW.2.2.2.1 ▸ hfr)
          · exact .inr fun ⟨e, he, hc⟩ =>
              let ⟨e', he', hc'⟩ := hk.2.2.1 e he (hc ▸ hid)
              hno ⟨e', he', hc'.trans hc⟩
        exact ⟨hcell', y, v, by rw [hk.2.1 id hid hcell]; exact hy, hv, ih _ _ hr'⟩
      | _ => cases h with
        | none => exact hr
        | some v => cases v <;> exact hr
    | _ => cases h with
      | none => exact hr
      | some v => cases v <;> exact hr
  case obj =>
    intro c _ x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ref r => cases r with
        | cell id path => cases v with
          | ptr blk o =>
            obtain ⟨hnf, ⟨y, hy⟩, e, he, hc, hb, hp⟩ := hr
            obtain ⟨hid, -⟩ := Array.getElem?_eq_some_iff.mp hy
            exact ⟨by rw [hW.2.2.2.1]; exact hnf, hk.2.2.2 id hid y hy, e, hW.1 e he, hc, hb,
              by rw [hW.2.2.2.2.2.2]; exact hp⟩
          | _ => exact hr
        | _ => cases v <;> exact hr
      | _ => cases v <;> exact hr
  case memWord =>
    intro x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | ptr n => cases v with
        | ptr blk o =>
          obtain ⟨e, he, rest⟩ := hr
          exact ⟨e, hW.2.1 e he, rest⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case dynString =>
    intro x h hr
    cases h with
    | none => cases x with
      | ref r => cases r <;> exact hr
      | _ => exact hr
    | some v => cases x with
      | agg xs =>
        cases v with
        | agg hs =>
          obtain ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs, hhs, he, hblk, hp, hlen, henc, hsz, hfit, hlt, hwrit⟩ := hr
          exact ⟨p, len, encSize, blk, off, lenU, encSizeU, e, hxs, hhs, hW.2.1 e he, hblk, hp, hlen, henc, hsz, hfit, hlt,
            fun i hi => by
              obtain ⟨lo, hi', hm, hlo, hhi⟩ := hwrit i hi
              exact ⟨lo, hi', hW.2.2.1 _ hm, hlo, hhi⟩⟩
        | _ => exact hr
      | ref r => cases r <;> cases v <;> exact hr
      | _ => cases v <;> exact hr
  case nil =>
    intro xs hs hr
    cases xs <;> cases hs <;> exact hr
  case cons =>
    intro c cs ih₁ ih₂ xs hs hr
    cases xs <;> cases hs
    case cons.cons => exact ⟨ih₁ _ _ hr.1, ih₂ _ _ hr.2⟩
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

/-- The spec value of class `.word bits sg` that U holds as the word `x` at `i{bits}`: a `bool` at one bit, else the
    integer of the type whose bit pattern `x` is. -/
def wordValue (bits : Nat) (sg : Bool) (x : Nat) : Value :=
  if bits = 1 then .bool (x == 1) else .int ((IntTy.mk bits sg).ofPattern x)

/-- A word U holds is the one spec value of its class with that bit pattern (`wordValue`). -/
theorem valRel_word_eq {W : W} {s : InterpState} {bits : Nat} {sg : Bool} {y : Value} {b x : Nat} (hb : 0 < bits)
    (h : ValRel W s (.word bits sg) y (some (.int b x))) : b = bits ∧ y = wordValue bits sg x := by
  cases y with
  | int n =>
    obtain ⟨rfl, rfl, h1, hf⟩ := h
    exact ⟨rfl, by simp [wordValue, h1, IntTy.ofPattern_pattern _ hb _ hf]⟩
  | bool c =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, by cases c <;> simp [wordValue]⟩
  | _ => simp [ValRel] at h

/-- Two worlds agree but for memory. -/
def WorldEq (w h : World) : Prop :=
  w.accounts = h.accounts ∧ w.logs = h.logs ∧ w.returnData = h.returnData ∧ w.feed = h.feed ∧ w.calls = h.calls

/-- The spec's world against H's state: the same but for memory, which H keeps in its blocks. -/
def WorldRel (w : World) (st : Fe.Sonatina.H.State) : Prop := WorldEq w st.world

/-- Whether values of `ty` take no space, as the compiler's `runtime_zero_sized_ty` says: `never`, an enum of no
    variant, an item; an array of no element or of elements that take none; a tuple, or a struct that is not pinned,
    whose fields all take none (`fuel` bounds the depth; out of fuel, no). -/
def zeroSized (P : Program) : Nat → TypeId → Bool
  | 0, _ => false
  | n + 1, ty =>
    match P.types[ty]? with
    | some info =>
      match info.kind with
      | .never | .item => true
      | .enum variants => variants.isEmpty
      | .array elem len => len == 0 || zeroSized P n elem
      | .tuple fields => fields.all (zeroSized P n)
      | .struct fields => info.pinned.isNone && fields.all fun f => zeroSized P n f.ty
      | _ => false
    | none => false

/-- Whether `info` is `core::abi::DynString` or `core::abi::Bytes` (identical 3-field ABI tail struct
    `{ data: *u8, len: usize, size: u256 }` with `dropGlue` and a `Drop` impl). -/
def isDynBytesLike (P : Program) (info : TypeInfo) : Bool :=
  info.dynString ||
  (info.name == "Bytes" && info.dropGlue && info.dropImpl.isSome &&
    match info.kind with
    | .struct fields =>
      match fields.toList with
      | [f0, f1, f2] =>
        (match P.types[f0.ty]? with | some t0 => (match t0.kind with | .ptr _ .memory => true | _ => false) | none => false) &&
        (match P.types[f1.ty]? with | some t1 => (match t1.kind with | .int 256 false => true | _ => false) | none => false) &&
        (match P.types[f2.ty]? with | some t2 => (match t2.kind with | .int 256 false => true | _ => false) | none => false)
      | _ => false
    | _ => false)

/-- How a value of `ty` is carried as a field of an aggregate: an integer type's word, `bool`'s bit, a fixed string's
    word, a tuple or struct as the aggregate of its fields' (`fuel` bounds the depth). -/
def fieldClass (P : Program) : Nat → TypeId → Option Class
  | 0, _ => none
  | n + 1, ty =>
    match P.types[ty]? with
    | some info =>
      if isDynBytesLike P info then some .dynString
      else match info.kind with
      | .int bits signed => some (.word bits signed)
      | .bool => some (.word 1 false)
      | .string _ => some .str
      | .ptr _ sp => if sp != .memory then some (.statePtr sp) else some .memWord
      | .tuple fields => (fields.toList.mapM (fieldClass P n)).map (.agg ∘ .ofList)
      | .struct fields => (fields.toList.mapM fun f => fieldClass P n f.ty).map (.agg ∘ .ofList)
      | .enum variants =>
        if variants.isEmpty then none
        else (variants.toList.mapM fun (v : VariantInfo) => (v.fields.toList.mapM (fieldClass P n)).map .ofList).map (.enum ∘ .ofList)
      | _ => none
    | none => none

/-- The class of values of type `ty` (with the program's number of types as the depth bound): nothing for a zero-sized
    type; a view of a type that takes space, a snapshot of that type's value; a `mut` or `ref` capability of a
    zero-sized type, an unread reference; else as a field of an aggregate. -/
def classOf (P : Program) (ty : TypeId) : Option Class :=
  let fuel := P.types.size
  if zeroSized P fuel ty then some .erased
  else
    match P.types[ty]? with
    | some info =>
      match info.kind with
      | .capability .view target =>
        if zeroSized P fuel target then some .erased else (fieldClass P fuel target).map .snap
      | .capability _ target => if zeroSized P fuel target then some .zeroRef else none
      | _ => fieldClass P fuel ty
    | none => none

/-- A capability type (`mut`, `ref` or `view`): `materialize` puts a value of it that is no reference in a fresh
    cell. -/
def capTy (P : Program) (ty : TypeId) : Bool :=
  match (P.types[ty]?).map (·.kind) with
  | some (TyKind.capability ..) => true
  | _ => false

theorem capTy_some {P : Program} {ty : TypeId} (h : capTy P ty = true) :
    ∃ info k t, P.types[ty]? = some info ∧ info.kind = .capability k t := by
  unfold capTy at h
  cases hi : P.types[ty]? with
  | none => simp [hi] at h
  | some info =>
    cases hk : info.kind <;> simp [hi, hk] at h
    case capability k t => exact ⟨info, k, t, rfl, hk⟩

theorem zeroSized_none {P : Program} {ty : TypeId} (h : P.types[ty]? = none) (n : Nat) : zeroSized P n ty = false := by
  cases n <;> simp [zeroSized, h]

theorem classOf_none {P : Program} {ty : TypeId} (h : P.types[ty]? = none) : classOf P ty = none := by
  simp [classOf, zeroSized_none h, h]

/-- The class of a capability type: nothing, a snapshot, or an unread reference. -/
theorem classOf_capTy {P : Program} {ty : TypeId} {c : Class} (h : classOf P ty = some c) (hc : capTy P ty = true) :
    c = .erased ∨ (∃ t, c = .snap t) ∨ c = .zeroRef := by
  obtain ⟨info, k, t, hi, hk⟩ := capTy_some hc
  have hz : ∀ n, zeroSized P n ty = false := fun n => by cases n <;> simp [zeroSized, hi, hk]
  cases k with
  | view =>
    simp only [classOf, hz, hi, hk, Bool.false_eq_true, ite_false] at h
    split at h
    · cases h; exact .inl rfl
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨a, -, rfl⟩ := h
      exact .inr (.inl ⟨a, rfl⟩)
  | «mut» | «ref» =>
    simp only [classOf, hz, hi, hk, Bool.false_eq_true, ite_false] at h
    split at h
    · cases h; exact .inr (.inr rfl)
    · cases h

/-- The class of the value `v` of the body `b`, from its N type. -/
def valClass (P : Program) (b : Body) (v : ValueId) : Option Class :=
  b.values[v]?.bind fun info => classOf P info.ty

/-! ## Object, heap, and state relations (`DESIGN-T5.md` §1.5) -/

/-- Cells held in H objects: distinct cells in distinct object blocks of their type's size, each holding a cell-free
    class and valid pointer fragments; an unwritten cell is an object no byte of which is written; a written cell is an
    object whose typed load gives a value `ValRel` relates to the cell's. -/
structure ObjRel (G : W) (s : InterpState) (st : Fe.Sonatina.H.State) : Prop where
  inj : G.objs.Pairwise fun e e' => e.cell ≠ e'.cell ∧ e.block ≠ e'.block
  cellFree : ∀ e ∈ G.objs, e.cls.cellFree = true
  tyMatch : ∀ e ∈ G.objs, tyMatchesClass G.structs Fe.Sonatina.H.sizeFuel e.ty e.cls = true
  frags : ∀ e ∈ G.objs, BlockFragsOk st e.block
  block : ∀ e ∈ G.objs, ∃ n, Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel e.ty = some n ∧
    ObjBlock st e.block n
  cell : ∀ e ∈ G.objs, ∃ x, s.cells[e.cell]? = some x ∧ match x with
    | none => ∀ n, Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel e.ty = some n →
        (st.cellsAt e.block 0 n).all (· matches .unw _)
    | some v => ∃ n hv, Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel e.ty = some n ∧
        (st.cellsAt e.block 0 n).all Fe.Sonatina.H.MByte.written ∧
        LoadAt G.structs st e.block e.ty hv ∧ ValRel G s e.cls v (some hv)

/-- Heap blocks against spec memory: each entry an H `.malloc` block of its length, at a spec range inside memory,
    the ranges disjoint; a byte written since allocation holds the spec's byte; memory no larger than the reserved
    bytes and the entries' aligned lengths. -/
structure HeapRel (G : W) (w : World) (st : Fe.Sonatina.H.State) : Prop where
  block : ∀ e ∈ G.heap, MallocBlock st e.block e.len
  inj : G.heap.Pairwise fun e e' => e.block ≠ e'.block
  disj : G.heap.Pairwise fun e e' => e.addr + e.len ≤ e'.addr ∨ e'.addr + e'.len ≤ e.addr
  inMem : ∀ e ∈ G.heap, reservedMemory ≤ e.addr ∧ e.addr + e.len ≤ w.memory.size
  bytes : ∀ e ∈ G.heap, ∀ o < e.len, Written G e.block o → PlainByte st e.block o (w.memory.get! (e.addr + o))
  size : w.memory.size ≤ reservedMemory + G.alignedSum
  memGe : reservedMemory ≤ w.memory.size
  memLt : w.memory.size < UInt256.size

/-- The spec state against H's (`DESIGN-T5.md` §1.5): worlds related, objects related, heap related, written ranges
    refer to allocated blocks (and if object blocks, their bytes are written), H's `heapReq` within `G.req0 + G.spent`,
    and `G.alignedSum ≤ st.heapReq`. -/
structure StRel (G : W) (s : InterpState) (w : World) (st : Fe.Sonatina.H.State) : Prop where
  world : WorldRel w st
  objs : ObjRel G s st
  heap : HeapRel G w st
  writtenLt : ∀ b lo hi, (b, lo, hi) ∈ G.written → b < st.blocks.size
  objWritten : ∀ b lo hi, (b, lo, hi) ∈ G.written → IsObj st b →
    (st.cellsAt b lo (hi - lo)).all Fe.Sonatina.H.MByte.written
  req : st.heapReq ≤ G.req0 + G.spent
  sum : G.alignedSum ≤ st.heapReq

/-- Initial state relation from reserved memory and empty ghost world with struct table `structs`. -/
theorem StRel.initWith (structs : List (String × List Fe.Sonatina.Ty))
    (σ : AccountMap) (A : Substate) (feed : List Supply) :
    StRel ({ structs := structs } : W) {} (World.init σ A feed).reserved
      (Fe.Sonatina.H.State.init (World.init σ A feed)) :=
  { world := ⟨rfl, rfl, rfl, rfl, rfl⟩
    objs :=
      { inj := .nil
        cellFree := fun _ h => nomatch h
        tyMatch := fun _ h => nomatch h
        frags := fun _ h => nomatch h
        block := fun _ h => nomatch h
        cell := fun _ h => nomatch h }
    heap :=
      { block := fun _ h => nomatch h
        inj := .nil
        disj := .nil
        inMem := fun _ h => nomatch h
        bytes := fun _ h => nomatch h
        size := by
          have hsz : (World.init σ A feed).reserved.memory.size = reservedMemory := by
            simp [World.reserved_size, World.init, reservedMemory]
          simp [hsz, W.alignedSum]
        memGe := by
          have hsz : (World.init σ A feed).reserved.memory.size = reservedMemory := by
            simp [World.reserved_size, World.init, reservedMemory]
          omega
        memLt := by
          have hsz : (World.init σ A feed).reserved.memory.size = reservedMemory := by
            simp [World.reserved_size, World.init, reservedMemory]
          unfold reservedMemory UInt256.size at *; omega }
    writtenLt := fun _ _ _ h => nomatch h
    objWritten := fun _ _ _ h => nomatch h
    req := Nat.zero_le _
    sum := Nat.zero_le _ }

/-- Initial state relation from reserved memory and empty ghost world. -/
theorem StRel.init (σ : AccountMap) (A : Substate) (feed : List Supply) :
    StRel ({} : W) {} (World.init σ A feed).reserved (Fe.Sonatina.H.State.init (World.init σ A feed)) :=
  StRel.initWith [] σ A feed

private theorem list_mapM_congr {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons, h x List.mem_cons_self]
    rw [list_mapM_congr fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem list_foldlM_congr {α β : Type} {f g : β → α → Option β} :
    ∀ {l : List α} {acc : β}, (∀ acc x, x ∈ l → f acc x = g acc x) → l.foldlM f acc = l.foldlM g acc
  | [], _, _ => rfl
  | x :: xs, acc, h => by
    simp only [List.foldlM_cons, h acc x List.mem_cons_self]
    cases g acc x with
    | none => rfl
    | some acc' => exact list_foldlM_congr fun a y hy => h a y (List.mem_cons_of_mem _ hy)

private theorem load_eq_keepBlocks {st st' : Fe.Sonatina.H.State}
    (hb : ∀ b, b < st.blocks.size → st'.blocks[b]? = st.blocks[b]?)
    {b : Nat} (hlt : b < st.blocks.size) (hfr : BlockFragsOk st b) (o : Nat) (ty : Fe.Sonatina.Ty) :
    st'.load b o ty = st.load b o ty := by
  have hcells : st'.cellsAt b o 32 = st.cellsAt b o 32 := by
    simp [Fe.Sonatina.H.State.cellsAt, hb b hlt]
  unfold Fe.Sonatina.H.State.load
  dsimp only
  rw [hcells]
  have hval : ∀ c ∈ st.cellsAt b o 32, c.val? st'.addrOf = c.val? st.addrOf := by
    intro c hc
    cases c with
    | byte _ | unw _ | poison => rfl
    | frag b' o' i =>
      unfold Fe.Sonatina.H.State.cellsAt at hc
      cases hblk : st.blocks[b]? with
      | none => rw [hblk] at hc; cases hc
      | some blk =>
        rw [hblk] at hc
        obtain ⟨k, _, hget⟩ := List.mem_map.mp hc
        have hmem : Fe.Sonatina.H.MByte.frag b' o' i ∈ blk.bytes := by
          unfold Array.getD at hget
          split at hget
          · rw [← hget]; exact Array.getElem_mem _
          · cases hget
        have hlt' : b' < st.blocks.size := hfr blk hblk _ hmem b' o' i rfl
        simp [Fe.Sonatina.H.MByte.val?, Fe.Sonatina.H.State.addrOf, hb b' hlt']
  rw [list_mapM_congr hval]

private theorem loadTy_eq_keepBlocks {structs : List (String × List Fe.Sonatina.Ty)}
    {st st' : Fe.Sonatina.H.State}
    (hb : ∀ b, b < st.blocks.size → st'.blocks[b]? = st.blocks[b]?)
    {b : Nat} (hlt : b < st.blocks.size) (hfr : BlockFragsOk st b) :
    ∀ fuel o ty, st'.loadTy structs b fuel o ty = st.loadTy structs b fuel o ty := by
  intro fuel
  induction fuel with
  | zero =>
    intro o ty
    cases ty <;> simp [Fe.Sonatina.H.State.loadTy, load_eq_keepBlocks hb hlt hfr]
  | succ fuel ih =>
    intro o ty
    cases ty with
    | int _ | ptr _ | objRef _ =>
      simp [Fe.Sonatina.H.State.loadTy, load_eq_keepBlocks hb hlt hfr]
    | struct _ | array _ _ | unit | constRef _ | enum _ =>
      unfold Fe.Sonatina.H.State.loadTy
      congr 1; funext tys; congr 1
      exact list_foldlM_congr fun acc t _ => by rw [ih]

private theorem loadV_eq_keepBlocks {structs : List (String × List Fe.Sonatina.Ty)}
    {st st' : Fe.Sonatina.H.State}
    (hb : ∀ b, b < st.blocks.size → st'.blocks[b]? = st.blocks[b]?)
    {b : Nat} (hlt : b < st.blocks.size) (hfr : BlockFragsOk st b) :
    ∀ fuel o ty, st'.loadV structs b fuel o ty = st.loadV structs b fuel o ty := by
  intro fuel
  induction fuel with
  | zero =>
    intro o ty
    cases ty <;> simp [Fe.Sonatina.H.State.loadV, Fe.Sonatina.H.State.cellsAt, hb b hlt, load_eq_keepBlocks hb hlt hfr]
  | succ fuel ih =>
    intro o ty
    cases ty with
    | int _ | ptr _ | objRef _ =>
      simp [Fe.Sonatina.H.State.loadV, Fe.Sonatina.H.State.cellsAt, hb b hlt, load_eq_keepBlocks hb hlt hfr]
    | enum name =>
      unfold Fe.Sonatina.H.State.loadV
      congr 1; funext ⟨tb, vs⟩
      dsimp only
      rw [ih]
      congr 1; funext ⟨tag, _⟩
      cases tag with
      | int _ t =>
        dsimp only
        split
        · congr 1; funext tys; congr 1
          exact list_foldlM_congr fun acc t' _ => by rw [ih]
        · rfl
      | _ => rfl
    | struct _ | array _ _ | unit | constRef _ =>
      unfold Fe.Sonatina.H.State.loadV
      congr 1; funext tys; congr 1
      exact list_foldlM_congr fun acc t _ => by rw [ih]

/-- `StRel` survives a world change that keeps spec memory and H's blocks and heap requests. -/
theorem StRel.setWorld {G : W} {s : InterpState} {w w' : World} {st st' : Fe.Sonatina.H.State}
    (h : StRel G s w st) (hw : WorldRel w' st') (hm : w'.memory = w.memory)
    (hb : st'.blocks = st.blocks) (hq : st'.heapReq = st.heapReq) :
    StRel G s w' st' := by
  have hb' : ∀ b, b < st.blocks.size → st'.blocks[b]? = st.blocks[b]? := fun b _ => by rw [hb]
  have hload : ∀ structs b ty hv, b < st.blocks.size → BlockFragsOk st b → LoadAt structs st b ty hv →
      LoadAt structs st' b ty hv := by
    intro structs b ty hv hlt hfr hl
    unfold LoadAt at hl ⊢
    by_cases hht : Fe.Sonatina.H.Ty.hType structs Fe.Sonatina.H.sizeFuel ty = true
    · simp only [hht, ite_true] at hl ⊢
      cases hsz' : Fe.Sonatina.H.sizeOf structs Fe.Sonatina.H.sizeFuel ty with
      | none => simp [hsz'] at hl
      | some m =>
        cases m with
        | zero => simpa [hsz'] using hl
        | succ m' =>
          simp only [hsz'] at hl ⊢
          rwa [loadTy_eq_keepBlocks hb' hlt hfr]
    · simp only [hht] at hl ⊢
      by_cases hvt : Fe.Sonatina.H.Ty.vType structs Fe.Sonatina.H.sizeFuel ty = true
      · simp only [hvt, ite_true] at hl ⊢
        rwa [loadV_eq_keepBlocks hb' hlt hfr]
      · simp only [hvt] at hl ⊢
        exact hl
  have hcells : ∀ b o n, st'.cellsAt b o n = st.cellsAt b o n := by
    intro b o n; simp [Fe.Sonatina.H.State.cellsAt, hb]
  refine
    { world := hw
      objs :=
        { inj := h.objs.inj
          cellFree := h.objs.cellFree
          tyMatch := h.objs.tyMatch
          frags := fun e he blk hblk => by
            rw [hb] at hblk ⊢; exact h.objs.frags e he blk hblk
          block := fun e he => by
            obtain ⟨n, hn, blk, hblk, rest⟩ := h.objs.block e he
            exact ⟨n, hn, blk, by rw [hb]; exact hblk, rest⟩
          cell := fun e he => by
            obtain ⟨x, hx, hrest⟩ := h.objs.cell e he
            refine ⟨x, hx, ?_⟩
            cases x with
            | none => intro n hn; rw [hcells]; exact hrest n hn
            | some v =>
              obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
              obtain ⟨_, _, _, hblk₀, -⟩ := h.objs.block e he
              have hlt : e.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk₀).1
              exact ⟨n, hv, hn, by rw [hcells]; exact hall, hload _ _ _ _ hlt (h.objs.frags e he) hld, hvr⟩ }
      heap :=
        { block := fun e he => by
            obtain ⟨blk, hblk, rest⟩ := h.heap.block e he
            exact ⟨blk, by rw [hb]; exact hblk, rest⟩
          inj := h.heap.inj
          disj := h.heap.disj
          inMem := fun e he => by rw [hm]; exact h.heap.inMem e he
          bytes := fun e he o ho hw' => by
            obtain ⟨blk, hblk, hbyte⟩ := h.heap.bytes e he o ho hw'
            exact ⟨blk, by rw [hb]; exact hblk, by rw [hm]; exact hbyte⟩
          size := by rw [hm]; exact h.heap.size
          memGe := by rw [hm]; exact h.heap.memGe
          memLt := by rw [hm]; exact h.heap.memLt }
      writtenLt := fun b lo hi hw' => by rw [hb]; exact h.writtenLt b lo hi hw'
      objWritten := fun b lo hi hw' ⟨blk, hblk, hkind⟩ => by
        rw [hcells]
        exact h.objWritten b lo hi hw' ⟨blk, by rw [← hb]; exact hblk, hkind⟩
      req := by rw [hq]; exact h.req
      sum := by rw [hq]; exact h.sum }

/-- `StRel` survives a spec cell change that agrees on all object-held cells. -/
theorem StRel.cellsAgree {G : W} {s s' : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    (h : StRel G s w st) (hag : ∀ e ∈ G.objs, s'.cells[e.cell]? = s.cells[e.cell]?) :
    StRel G s' w st :=
  { world := h.world
    objs :=
      { inj := h.objs.inj
        cellFree := h.objs.cellFree
        tyMatch := h.objs.tyMatch
        frags := h.objs.frags
        block := h.objs.block
        cell := fun e he => by
          obtain ⟨x, hx, hrest⟩ := h.objs.cell e he
          refine ⟨x, (hag e he).trans hx, ?_⟩
          cases x with
          | none => exact hrest
          | some v =>
            obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
            exact ⟨n, hv, hn, hall, hld, ValRel.cells _ (h.objs.cellFree e he) hvr⟩ }
    heap := h.heap
    writtenLt := h.writtenLt
    objWritten := h.objWritten
    req := h.req
    sum := h.sum }

/-- `StRel` survives spec cell growth that keeps every cell below `s.cells.size`. -/
theorem StRel.keepCells {G : W} {s s' : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    (h : StRel G s w st) (hk : CellsKeep s.cells.size s s') : StRel G s' w st :=
  h.cellsAgree fun e he => by
    obtain ⟨x, hx, -⟩ := h.objs.cell e he
    obtain ⟨hlt, -⟩ := Array.getElem?_eq_some_iff.mp hx
    exact hk.2.1 e.cell hlt (.inr fun ⟨_, hm, _⟩ => nomatch hm)

/-- `StRel` survives an H step that keeps `world`, `heapReq`, and all existing blocks (such as dead `obj.alloc`s). -/
theorem StRel.keepBlocks {G : W} {s : InterpState} {w : World} {st st' : Fe.Sonatina.H.State}
    (h : StRel G s w st) (hw : st'.world = st.world) (hq : st'.heapReq = st.heapReq)
    (hsz : st.blocks.size ≤ st'.blocks.size)
    (hb : ∀ b, b < st.blocks.size → st'.blocks[b]? = st.blocks[b]?) :
    StRel G s w st' := by
  have hcells : ∀ b, b < st.blocks.size → ∀ o n, st'.cellsAt b o n = st.cellsAt b o n := by
    intro b hlt o n; simp [Fe.Sonatina.H.State.cellsAt, hb b hlt]
  refine
    { world := by unfold WorldRel at *; rw [hw]; exact h.world
      objs :=
        { inj := h.objs.inj
          cellFree := h.objs.cellFree
          tyMatch := h.objs.tyMatch
          frags := fun e he blk hblk c hc b' o' i hfrag => by
            obtain ⟨_, _, blk₀, hblk₀, -⟩ := h.objs.block e he
            have hlt : e.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk₀).1
            rw [hb e.block hlt, hblk₀] at hblk; cases hblk
            exact Nat.lt_of_lt_of_le (h.objs.frags e he blk hblk₀ c hc b' o' i hfrag) hsz
          block := fun e he => by
            obtain ⟨n, hn, blk, hblk, rest⟩ := h.objs.block e he
            have hlt : e.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
            exact ⟨n, hn, blk, (hb e.block hlt).trans hblk, rest⟩
          cell := fun e he => by
            obtain ⟨_, _, blk, hblk, -⟩ := h.objs.block e he
            have hlt : e.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
            obtain ⟨x, hx, hrest⟩ := h.objs.cell e he
            refine ⟨x, hx, ?_⟩
            cases x with
            | none => intro n hn; rw [hcells e.block hlt]; exact hrest n hn
            | some v =>
              obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
              refine ⟨n, hv, hn, by rw [hcells e.block hlt]; exact hall, ?_, hvr⟩
              unfold LoadAt at hld ⊢
              by_cases hht : Fe.Sonatina.H.Ty.hType G.structs Fe.Sonatina.H.sizeFuel e.ty = true
              · simp only [hht, ite_true] at hld ⊢
                cases hsz' : Fe.Sonatina.H.sizeOf G.structs Fe.Sonatina.H.sizeFuel e.ty with
                | none => simp [hsz'] at hld
                | some m =>
                  cases m with
                  | zero => simpa [hsz'] using hld
                  | succ m' =>
                    simp only [hsz'] at hld ⊢
                    rwa [loadTy_eq_keepBlocks hb hlt (h.objs.frags e he)]
              · simp only [hht] at hld ⊢
                by_cases hvt : Fe.Sonatina.H.Ty.vType G.structs Fe.Sonatina.H.sizeFuel e.ty = true
                · simp only [hvt, ite_true] at hld ⊢
                  rwa [loadV_eq_keepBlocks hb hlt (h.objs.frags e he)]
                · simp only [hvt] at hld ⊢
                  exact hld }
      heap :=
        { block := fun e he => by
            obtain ⟨blk, hblk, rest⟩ := h.heap.block e he
            have hlt : e.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
            exact ⟨blk, (hb e.block hlt).trans hblk, rest⟩
          inj := h.heap.inj
          disj := h.heap.disj
          inMem := h.heap.inMem
          bytes := fun e he o ho hw' => by
            obtain ⟨blk, hblk, hbyte⟩ := h.heap.bytes e he o ho hw'
            have hlt : e.block < st.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
            exact ⟨blk, (hb e.block hlt).trans hblk, hbyte⟩
          size := h.heap.size
          memGe := h.heap.memGe
          memLt := h.heap.memLt }
      writtenLt := fun b lo hi hw' => Nat.lt_of_lt_of_le (h.writtenLt b lo hi hw') hsz
      objWritten := fun b lo hi hw' ⟨blk, hblk, hkind⟩ => by
        have hlt := h.writtenLt b lo hi hw'
        rw [hcells b hlt]
        exact h.objWritten b lo hi hw' ⟨blk, (hb b hlt).symm.trans hblk, hkind⟩
      req := by rw [hq]; exact h.req
      sum := by rw [hq]; exact h.sum }

/-- Entering a callee with `G.forCall G.frozen st.heapReq` preserves `StRel`. -/
theorem StRel.forCall {G : W} {s : InterpState} {w : World} {st : Fe.Sonatina.H.State}
    (h : StRel G s w st) : StRel (G.forCall G.frozen st.heapReq) s w st :=
  { world := h.world
    objs :=
      { inj := h.objs.inj
        cellFree := h.objs.cellFree
        tyMatch := h.objs.tyMatch
        frags := h.objs.frags
        block := h.objs.block
        cell := fun e he => by
          obtain ⟨x, hx, hrest⟩ := h.objs.cell e he
          refine ⟨x, hx, ?_⟩
          cases x with
          | none => exact hrest
          | some v =>
            obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
            exact ⟨n, hv, hn, hall, hld,
              ValRel.worldFields (G := G) (G' := G.forCall G.frozen st.heapReq) rfl rfl rfl rfl rfl _ hvr⟩ }
    heap := ⟨h.heap.block, h.heap.inj, h.heap.disj, h.heap.inMem, h.heap.bytes, h.heap.size, h.heap.memGe, h.heap.memLt⟩
    writtenLt := h.writtenLt
    objWritten := h.objWritten
    req := by simp [W.forCall]
    sum := h.sum }

/-- Restoring caller world `G` after a callee returns in `G_out` preserves `StRel`. -/
theorem StRel.afterCall {G G_out : W} {s s' : InterpState} {w w' : World} {st st' : Fe.Sonatina.H.State}
    (h : StRel G s w st) (h_out : StRel G_out s' w' st')
    (hreq0 : G_out.req0 = st.heapReq) (hfr : G_out.frozen = G.frozen) :
    StRel (G.afterCall G_out) s' w' st' :=
  { world := h_out.world
    objs :=
      { inj := h_out.objs.inj
        cellFree := h_out.objs.cellFree
        tyMatch := h_out.objs.tyMatch
        frags := h_out.objs.frags
        block := h_out.objs.block
        cell := fun e he => by
          obtain ⟨x, hx, hrest⟩ := h_out.objs.cell e he
          refine ⟨x, hx, ?_⟩
          cases x with
          | none => exact hrest
          | some v =>
            obtain ⟨n, hv, hn, hall, hld, hvr⟩ := hrest
            exact ⟨n, hv, hn, hall, hld,
              ValRel.worldFields (G := G_out) (G' := G.afterCall G_out) rfl rfl hfr.symm rfl rfl _ hvr⟩ }
    heap := ⟨h_out.heap.block, h_out.heap.inj, h_out.heap.disj, h_out.heap.inMem, h_out.heap.bytes, h_out.heap.size, h_out.heap.memGe, h_out.heap.memLt⟩
    writtenLt := h_out.writtenLt
    objWritten := h_out.objWritten
    req := by
      have h1 := h_out.req
      have h2 := h.req
      simp only [W.afterCall]
      omega
    sum := h_out.sum }

/-- What a U parameter carries against the spec call's arguments and effect arguments. -/
def InputRel (W : W) (s : InterpState) (args : Array Value) (effects : Array (Nat × Ref)) (p : ParamRec)
    (x : Fe.Sonatina.H.Val) : Prop :=
  match p.input with
  | .param i => ∃ a, args[i]? = some a ∧ ValRel W s p.cls a (some x)
  | .effect q => ∃ ref, (effects.find? (·.1 == q)).map (·.2) = some ref ∧ ValRel W s p.cls (.ref ref) (some x)

/-- The effect arguments of a call the relation admits: each at a plain reference (`plainRef`), at no entry lane and
    in no partial lane.  The entry code passes contract fields at whole slots (`fieldSlot?`) and fresh root objects, and
    a body call `callOk` accepts passes none, so the two top statements discharge it at their entries.
    It is no invariant of every spec call: the spec copies an entry lane, and a lane a `mut` argument takes, into a
    cell, but passes a non-`mut` effect at a packed field at its partial lane (`wholeRef` keeps one; `effectLocated`,
    `Machine.lean:1114-1118`).  A template for calls that pass effects must refuse such an effect, or this conjunct is
    relaxed then (to effects a U parameter takes as a lane).  What it gives: a root provider's root, which the callee
    borrows, takes no codec call and no lane copy (`RootsInv.rootProvs`). -/
def EffectsOk (effects : Array (Nat × Ref)) : Prop :=
  ∀ q ref, (q, ref) ∈ effects → plainRef ref = true

/-- A spec call's arguments and effect arguments against the U call's argument values, through the plan's parameters:
    as many arguments as the body takes, one U value per U parameter, each related to what it carries; the effect
    arguments as `EffectsOk` admits. -/
def ArgsRel (W : W) (s : InterpState) (r : FnRec) (args : Array Value) (effects : Array (Nat × Ref))
    (vs : List Fe.Sonatina.H.Val) : Prop :=
  args.size = r.arity ∧ vs.length = r.params.length ∧
  (∀ (j : Nat) p x, r.params[j]? = some p → vs[j]? = some x → InputRel W s args effects p x) ∧ EffectsOk effects

theorem ArgsRel.forCall {G : W} {s : InterpState} {r : FnRec} {args : Array Value} {effects : Array (Nat × Ref)}
    {vs : List Fe.Sonatina.H.Val} (h : ArgsRel G s r args effects vs) (req0' : Nat) :
    ArgsRel (G.forCall G.frozen req0') s r args effects vs := by
  refine ⟨h.1, h.2.1, fun j p x hp hx => ?_, h.2.2.2⟩
  have hi := h.2.2.1 j p x hp hx
  obtain ⟨inp, cls⟩ := p
  cases inp with
  | param i =>
    obtain ⟨a, ha, hv⟩ := hi
    exact ⟨a, ha, ValRel.worldFields (G := G) (G' := G.forCall G.frozen req0') rfl rfl rfl rfl rfl _ hv⟩
  | effect q =>
    obtain ⟨ref, hr, hv⟩ := hi
    exact ⟨ref, hr, ValRel.worldFields (G := G) (G' := G.forCall G.frozen req0') rfl rfl rfl rfl rfl _ hv⟩

/-- How H's exit (left) ends against the spec's (right): the same exit; a successful halt with the same data, the
    worlds the same but for memory; a revert with `Panic(code)`'s payload against the panic. -/
inductive ExitRel : Exit World → Exit World → Prop
  | revert (data : ByteArray) : ExitRel (.revert data) (.revert data)
  | panic (code : Nat) : ExitRel (.revert (panicData code)) (.panic code)
  | static : ExitRel .static .static
  | trap : ExitRel .trap .trap
  | oob : ExitRel .oob .oob
  | stop {data : ByteArray} {h w : World} (hw : WorldEq w h) : ExitRel (.stop data h) (.stop data w)

/-- An H halt `o` matches the spec's exit `e`: it is no `ub` and no `exhausted`, but an exit related to `e`. -/
def OutMatches (o : Fe.Sonatina.H.Outcome) (e : Exit World) : Prop :=
  ∃ x, o = .ends (.error x) ∧ ExitRel x e

/-! ## Runs of the specification, step by step -/

section Run

variable (P : Program) (host : Fe.Host.Host Env World) (I : ExecutionEnv)

/-- One machine step from cells `s` and world `w`, under the call `I`, that goes on, to `m'`, `s'`, `w'`. -/
def StepTo (m : Machine) (s : InterpState) (w : World) (m' : Machine) (s' : InterpState) (w' : World) : Prop :=
  (((step P host m).run s).run).exec I w = some (.ok (.ok (.inl m', s'), w'))

/-- Finitely many machine steps that go on. -/
inductive Steps : Machine → InterpState → World → Machine → InterpState → World → Prop
  | refl (m : Machine) (s : InterpState) (w : World) : Steps m s w m s w
  | step {m : Machine} {s : InterpState} {w : World} {m₁ : Machine} {s₁ : InterpState} {w₁ : World}
      {m' : Machine} {s' : InterpState} {w' : World} :
      StepTo P host I m s w m₁ s₁ w₁ → Steps m₁ s₁ w₁ m' s' w' → Steps m s w m' s' w'

/-- The step from `m` ends the run with the exit `e`. -/
def StepExits (m : Machine) (s : InterpState) (w : World) (e : Exit World) : Prop :=
  (((step P host m).run s).run).exec I w = some (.error e)

/-- `enter` makes the frame `fr` of a call of `f`. -/
def EnterOk (f : FuncId) (args : Array Value) (effects : Array (Nat × Ref)) (s : InterpState) (w : World)
    (fr : Frame) (s' : InterpState) (w' : World) : Prop :=
  (((enter P host f args effects).run s).run).exec I w = some (.ok (.ok (fr, s'), w'))

/-- The value a `return` of `ret` returns from the frame: unit for no value, else the operand's. -/
def RetVal (fr : Frame) : Option Operand → Value → Prop
  | none, v => v = unitValue
  | some op, v => fr.env[op.value]? = some (some v)

/-- The frame is at a `return` of `v`: no work, nothing open, the block's statements done, its drop flags unchanged
    there, and the terminator returns `v` (unit for `return` with no value). -/
def AtReturn (fr : Frame) (v : Value) : Prop :=
  fr.work = [] ∧ fr.sessions = #[] ∧ fr.borrows = #[] ∧
  (∀ s : InterpState,
    ((fr.applyFlags (.beforeTerminator fr.block) : InterpM Env World Frame).run s).run = pure (.ok (fr, s))) ∧
  ∃ blk ret, fr.body.blocks[fr.block]? = some blk ∧ blk.statements[fr.stmt]? = none ∧
    blk.terminator = .return ret ∧ RetVal fr ret v

/-- A call of `f` on `args` and `effects`, under the frames `rest`, returns `v`: `enter` makes its frame, which steps
    to its `return` of `v`, with the cells `s'` and the world `w'`. -/
def ReturnsTo (f : FuncId) (args : Array Value) (effects : Array (Nat × Ref)) (rest : List Frame)
    (s : InterpState) (w : World) (v : Value) (s' : InterpState) (w' : World) : Prop :=
  ∃ fr₀ s₀ w₀ frR, EnterOk P host I f args effects s w fr₀ s₀ w₀ ∧
    Steps P host I ⟨fr₀ :: rest⟩ s₀ w₀ ⟨frR :: rest⟩ s' w' ∧ AtReturn frR v

/-- A call of `f` on `args` and `effects`, under the frames `rest`, ends the run with the exit `e`: in `enter`, or at a
    step after it. -/
def ExitsWith (f : FuncId) (args : Array Value) (effects : Array (Nat × Ref)) (rest : List Frame)
    (s : InterpState) (w : World) (e : Exit World) : Prop :=
  (((enter P host f args effects).run s).run).exec I w = some (.error e) ∨
  ∃ fr₀ s₀ w₀ m s' w', EnterOk P host I f args effects s w fr₀ s₀ w₀ ∧
    Steps P host I ⟨fr₀ :: rest⟩ s₀ w₀ m s' w' ∧ StepExits P host I m s' w' e

variable {P host I}

theorem Steps.trans {m s w m₁ s₁ w₁ m₂ s₂ w₂} (h₁ : Steps P host I m s w m₁ s₁ w₁)
    (h₂ : Steps P host I m₁ s₁ w₁ m₂ s₂ w₂) : Steps P host I m s w m₂ s₂ w₂ := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

theorem Steps.single {m s w m' s' w'} (h : StepTo P host I m s w m' s' w') : Steps P host I m s w m' s' w' :=
  .step h (.refl _ _ _)

/-- A run is the run from where its steps lead. -/
theorem run_steps {m s w m' s' w'} (h : Steps P host I m s w m' s' w') :
    (((run P host m).run s).run).exec I w = (((run P host m').run s').run).exec I w' := by
  induction h with
  | refl => rfl
  | step hs _ ih =>
    rw [go_run, Fe.M.exec_bind]
    unfold StepTo at hs
    rw [hs]
    exact ih

/-- A run whose step exits ends with that exit. -/
theorem run_exits {m s w e} (h : StepExits P host I m s w e) :
    (((run P host m).run s).run).exec I w = some (.error e) := by
  rw [go_run, Fe.M.exec_bind]
  unfold StepExits at h
  rw [h]

/-- The return of the outermost frame: no flags change, nothing is open, the value is the run's. -/
theorem step_atReturn {fr : Frame} {v : Value} (h : AtReturn fr v) (s : InterpState) (w : World) :
    (((step P host ⟨[fr]⟩).run s).run).exec I w = some (.ok (.ok (.inr v, s), w)) := by
  obtain ⟨hw, hs, hb, hf, blk, ret, hblk, hst, ht, hv⟩ := h
  simp only [Sem.step, hblk, expectSome_some, pure_bind, hw, hst, go_bind, hf, ht, execTerminator, hs, hb,
    Array.isEmpty_empty, Bool.not_true, Bool.or_false, Bool.false_eq_true, ite_false]
  cases ret with
  | none =>
    simp only [RetVal] at hv
    subst hv
    simp
  | some op =>
    simp only [RetVal] at hv
    simp [Frame.value, hv]

/-- A run from a frame at its `return` of `v`, with no caller, returns `v`. -/
theorem run_atReturn {fr : Frame} {v : Value} (h : AtReturn fr v) (s : InterpState) (w : World) :
    (((run P host ⟨[fr]⟩).run s).run).exec I w = some (.ok (.ok (v, s), w)) := by
  rw [go_run, Fe.M.exec_bind, step_atReturn h]
  rfl

/-- A call that returns, as `callFunc` runs it with no caller. -/
theorem callFunc_returnsTo {f args effects s w v s' w'} (h : ReturnsTo P host I f args effects [] s w v s' w') :
    (((callFunc P host f args effects).run s).run).exec I w = some (.ok (.ok (v, s'), w')) := by
  obtain ⟨fr₀, s₀, w₀, frR, he, hs, hr⟩ := h
  simp only [callFunc, go_bind, Fe.M.exec_bind]
  unfold EnterOk at he
  rw [he]
  simp only
  rw [run_steps hs, run_atReturn hr]

/-- A call that exits, as `callFunc` runs it with no caller. -/
theorem callFunc_exitsWith {f args effects s w e} (h : ExitsWith P host I f args effects [] s w e) :
    (((callFunc P host f args effects).run s).run).exec I w = some (.error e) := by
  simp only [callFunc, go_bind, Fe.M.exec_bind]
  rcases h with he | ⟨fr₀, s₀, w₀, m, s', w', he, hs, hx⟩
  · rw [he]
  · unfold EnterOk at he
    rw [he]
    simp only
    rw [run_steps hs, run_exits hx]

end Run

/-! ## Static heap allocation budgets and materializing `view` arguments (T5d) -/

/-- Per-function static `align32` heap allocation upper bounds (`symbol ↦ bytes`). -/
abbrev Budgets := List (String × Nat)

/-- The static heap allocation budget assigned to U function `g` (0 if absent). -/
def budgetOf (B : Budgets) (g : String) : Nat := (B.lookup g).getD 0

@[simp] theorem budgetOf_nil (g : String) : budgetOf [] g = 0 := rfl

/-- Like `InputRel`, additionally permitting an owned (non-reference) value for a `.snap c` parameter,
    which `enter`'s `materialize` places into a fresh cell on entry (e.g. `StorageMap::locate` called
    from an `.entry` place step with an owned key). -/
def InputRelB (W : W) (s : InterpState) (args : Array Value) (effects : Array (Nat × Ref)) (p : ParamRec)
    (x : Fe.Sonatina.H.Val) : Prop :=
  match p.input with
  | .param i => ∃ a, args[i]? = some a ∧
    match p.cls with
    | .snap c => ValRel W s (.snap c) a (some x) ∨ ((∀ r, a ≠ .ref r) ∧ ValRel W s c a (some x))
    | cls => ValRel W s cls a (some x)
  | .effect q => ∃ ref, (effects.find? (·.1 == q)).map (·.2) = some ref ∧ ValRel W s p.cls (.ref ref) (some x)

/-- Like `ArgsRel`, using `InputRelB` so owned values passed to `view` parameters are admitted. -/
def ArgsRelB (W : W) (s : InterpState) (r : FnRec) (args : Array Value) (effects : Array (Nat × Ref))
    (vs : List Fe.Sonatina.H.Val) : Prop :=
  args.size = r.arity ∧ vs.length = r.params.length ∧
  (∀ (j : Nat) p x, r.params[j]? = some p → vs[j]? = some x → InputRelB W s args effects p x) ∧ EffectsOk effects

theorem InputRel.toB {W : W} {s : InterpState} {args : Array Value} {effects : Array (Nat × Ref)}
    {p : ParamRec} {x : Fe.Sonatina.H.Val} (h : InputRel W s args effects p x) :
    InputRelB W s args effects p x := by
  obtain ⟨inp, cls⟩ := p
  cases inp with
  | param i =>
    obtain ⟨a, ha, hv⟩ := h
    cases cls <;> exact ⟨a, ha, by first | exact .inl hv | exact hv⟩
  | effect q => exact h

theorem ArgsRel.toB {W : W} {s : InterpState} {r : FnRec} {args : Array Value} {effects : Array (Nat × Ref)}
    {vs : List Fe.Sonatina.H.Val} (h : ArgsRel W s r args effects vs) : ArgsRelB W s r args effects vs :=
  ⟨h.1, h.2.1, fun j p x hp hx => (h.2.2.1 j p x hp hx).toB, h.2.2.2⟩

theorem ArgsRelB.forCall {G : W} {s : InterpState} {r : FnRec} {args : Array Value} {effects : Array (Nat × Ref)}
    {vs : List Fe.Sonatina.H.Val} (h : ArgsRelB G s r args effects vs) (req0' : Nat) :
    ArgsRelB (G.forCall G.frozen req0') s r args effects vs := by
  refine ⟨h.1, h.2.1, fun j p x hp hx => ?_, h.2.2.2⟩
  have hi := h.2.2.1 j p x hp hx
  obtain ⟨inp, cls⟩ := p
  cases inp with
  | param i =>
    obtain ⟨a, ha, hv⟩ := hi
    cases cls with
    | snap c =>
      rcases hv with h1 | ⟨hnr, h2⟩
      · exact ⟨a, ha, .inl (ValRel.worldFields (G := G) (G' := G.forCall G.frozen req0') rfl rfl rfl rfl rfl _ h1)⟩
      · exact ⟨a, ha, .inr ⟨hnr, ValRel.worldFields (G := G) (G' := G.forCall G.frozen req0') rfl rfl rfl rfl rfl _ h2⟩⟩
    | _ => exact ⟨a, ha, ValRel.worldFields (G := G) (G' := G.forCall G.frozen req0') rfl rfl rfl rfl rfl _ hv⟩
  | effect q =>
    obtain ⟨ref, href, hv⟩ := hi
    exact ⟨ref, href, ValRel.worldFields (G := G) (G' := G.forCall G.frozen req0') rfl rfl rfl rfl rfl _ hv⟩

/-- A value suitable as an erased capability argument: if it is a reference, it is a `plainRef`. -/
def PlainErasedArg (a : Value) : Prop :=
  ∀ ref, a = .ref ref → plainRef ref = true

/-- Whether class `c` guarantees `PlainErasedArg` for any value related under `c`. -/
def Class.isPlainErased : Class → Bool
  | .erasedCap | .zeroRef | .word _ _ | .stateRef _ | .agg _ | .snap _ | .str | .statePtr _ | .obj _ | .memWord | .dynString | .enum _ => true
  | .erased | .laneRef .. => false

theorem ValRel.plainErasedArg {W : W} {s : InterpState} {c : Class} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hc : c.isPlainErased = true) (hr : ValRel W s c x h) : PlainErasedArg x := by
  intro ref hx
  subst hx
  cases c with
  | erasedCap =>
    cases h with
    | none => exact hr
    | some _ => simp [ValRel] at hr
  | zeroRef =>
    cases h with
    | none => simp [ValRel] at hr
    | some hv => cases hv <;> simp [ValRel] at hr; exact hr
  | stateRef sp =>
    cases h with
    | none => simp [ValRel] at hr
    | some hv =>
      cases ref <;> cases hv <;> simp [ValRel] at hr
      obtain ⟨_, rfl, _, _⟩ := hr
      rfl
  | snap c' =>
    cases ref with
    | cell _ _ => rfl
    | _ => cases h <;> simp [ValRel] at hr
  | obj c' =>
    cases ref with
    | cell _ _ => rfl
    | _ => cases h with | none => simp [ValRel] at hr | some hv => cases hv <;> simp [ValRel] at hr
  | word _ _ | agg _ | str | statePtr _ | memWord | dynString | enum _ =>
    cases h with
    | none => simp [ValRel] at hr
    | some hv => cases hv <;> simp [ValRel] at hr
  | erased | laneRef _ _ _ _ _ => simp [Class.isPlainErased] at hc

theorem ValRel.erasedCap_inv {G : W} {s : InterpState} {x : Value} {h : Option Fe.Sonatina.H.Val}
    (hr : ValRel G s .erasedCap x h) : ∃ ref, x = .ref ref ∧ h = none ∧ plainRef ref = true := by
  cases x <;> cases h <;> simp [ValRel] at hr
  exact ⟨_, rfl, rfl, hr⟩

/-- Whether parameter index `i` of `r` is an erased capability parameter (omitted from `r.params` and targeting
    a value of `.capability` type in `b`). -/
def isErasedCapParam (P : Program) (b : Body) (r : FnRec) (i : Nat) : Bool :=
  (((r.params.find? (·.input == .param i)).map (·.cls)).getD .erased == .erased) &&
  b.inputs.any fun inp =>
    match inp.input, inp.target with
    | .param idx _ _, .value v =>
      idx == i &&
      match b.values[v]?.bind (fun info => P.types[info.ty]?) with
      | some ti => match ti.kind with | .capability .. => true | _ => false
      | none => false
    | _, _ => false

/-- Program-level lookup of `isErasedCapParam` through `r.func?`. -/
def isErasedCapParamP (P : Program) (r : FnRec) (i : Nat) : Bool :=
  match r.func?.bind (P.funcs[·]?) with
  | some func =>
    match func.kind with
    | .body _ _ _ _ b => isErasedCapParam P b r i
    | _ => false
  | none => false

/-- Extra argument invariant for budgeted calls (`allowCap = true`): every erased capability parameter receives a
    `PlainErasedArg` (either a `plainRef` or a non-reference value that `materialize` wraps in a fresh plain cell). -/
def ErasedCapsRel (P : Program) (r : FnRec) (args : Array Value) : Prop :=
  ∀ i a, isErasedCapParamP P r i = true → args[i]? = some a → PlainErasedArg a

end Fe.Link2
