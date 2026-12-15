import Fe.Sonatina.Link2.Inv
import Fe.Sonatina.Cfg.AggFacts
import Fe.Sonatina.H.RunFacts

/-!
# Facts about U values and U blocks

What the general heap tier knows of a U run besides the relation: the words, pointers and aggregates some U values
are known to be (`AVal`), and, per abstract block (`ABlk`), a heap block's length and written ranges, or what the
words of an object hold.  They decide the side conditions of a heap access: its size, that it lies in its block, that
the bytes it reads are initialised.

The facts speak of U alone.  `β` sends the abstract blocks, numbered from 0, to the blocks of H's state, so no fact
names an address word.  Two things tie them to the ghost world: a heap block is an entry of `G.heap`, and its written
ranges are `Written`.  Both only grow (`LE W`), so a heap block's facts survive every step and every call.

`factsStep` runs an instruction on the facts, and `factsStep_sound` says they hold after it, whatever rule related the
instruction to the spec.  It answers `none` for an allocation, a call and a raw memory write: `HFacts.malloc`,
`HFacts.objAlloc` and `HFacts.heapWrite` are for the rules of those.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H

/-! ## The facts -/

/-- What is known of a U value. -/
inductive AVal where
  | top
  /-- This integer of this width. -/
  | int (bits x : Nat)
  /-- The pointer to offset `o` of the abstract block `a`. -/
  | ptr (a o : Nat)
  /-- An aggregate whose first fields are known so. -/
  | agg (fs : List AVal)
  deriving Repr, Inhabited

/-- What is known of a block. -/
inductive ABlk where
  /-- A heap block of `len` bytes, the byte ranges `wr` written. -/
  | heap (len : Nat) (wr : List (Nat × Nat))
  /-- An object of `len` bytes, the words at these offsets holding these values. -/
  | obj (len : Nat) (leaves : List (Nat × AVal))
  deriving Repr, Inhabited

/-- The facts at a point of a U function. -/
structure AbsU where
  vals : List (Nat × AVal) := []
  blks : List ABlk := []
  deriving Repr, Inhabited

mutual
/-- `h` is as `v` says, the abstract blocks being `β`'s. -/
def AHolds (β : List Nat) : AVal → H.Val → Prop
  | .top, _ => True
  | .int b x, .int b' x' => b' = b ∧ x' = x
  | .ptr a o, .ptr blk o' => β[a]? = some blk ∧ o' = o
  | .agg fs, .agg hs => AHoldsAll β fs hs
  | _, _ => False

/-- Each value is as the fact at its place says, as far as both go. -/
def AHoldsAll (β : List Nat) : List AVal → List H.Val → Prop
  | v :: vs, h :: hs => AHolds β v h ∧ AHoldsAll β vs hs
  | _, _ => True
end

/-- A scalar a typed store writes: its word, or its offset, is a word. -/
def leafOk : H.Val → Prop
  | .int _ x => x < 2 ^ 256
  | .ptr _ o => o < 2 ^ 256
  | _ => False

/-- The word at offset `o` of block `b` holds the cells of a scalar that is as `v` says. -/
def LeafHolds (β : List Nat) (hs : H.State) (b o : Nat) (v : AVal) : Prop :=
  ∃ h, hs.cellsAt b o 32 = h.cells ∧ leafOk h ∧ AHolds β v h

/-- Block `b` is as `B` says. -/
def BlkHolds (β : List Nat) (G : W) (hs : H.State) (b : Nat) : ABlk → Prop
  | .heap n wr => (∃ e ∈ G.heap, e.block = b ∧ e.len = n) ∧ ∀ r ∈ wr, ∀ o, r.1 ≤ o → o < r.2 → Written G b o
  | .obj n ls => ObjBlock hs b n ∧ ∀ l ∈ ls, LeafHolds β hs b l.1 l.2

/-- The facts `F` hold of the environment `env` and the state `hs`, the abstract blocks being `β`'s.  An object has one
    name; a heap block may have several (`inj`), for what is said of it only grows: a block a call returns may be one
    the caller knows already. -/
structure HFacts (β : List Nat) (F : AbsU) (G : W) (env : HEnv) (hs : H.State) : Prop where
  len : β.length = F.blks.length
  inj : ∀ (i j b n : Nat) (ls : List (Nat × AVal)), F.blks[i]? = some (.obj n ls) → β[i]? = some b → β[j]? = some b →
    i = j
  lt : ∀ b ∈ β, b < hs.blocks.size
  vals : ∀ (k : Nat) (v : AVal), F.vals.lookup k = some v → ∃ h, env[k]? = some h ∧ AHolds β v h
  blks : ∀ (i : Nat) (B : ABlk), F.blks[i]? = some B → ∃ b, β[i]? = some b ∧ BlkHolds β G hs b B

/-! ## Values -/

@[simp] theorem aHolds_top {β : List Nat} {h : H.Val} : AHolds β .top h := by simp [AHolds]

theorem aHolds_int {β : List Nat} {b x : Nat} : AHolds β (.int b x) (.int b x) := by simp [AHolds]

@[simp] theorem aHoldsAll_nil {β : List Nat} {hs : List H.Val} : AHoldsAll β [] hs := by cases hs <;> simp [AHoldsAll]

theorem aHoldsAll_top {β : List Nat} {hs : List H.Val} : AHoldsAll β [.top] hs := by cases hs <;> simp [AHoldsAll]

theorem AHoldsAll.get {β : List Nat} : ∀ {vs : List AVal} {hs : List H.Val} {k : Nat} {h : H.Val}, AHoldsAll β vs hs →
    hs[k]? = some h → AHolds β (vs.getD k .top) h
  | [], _, _, _, _, _ => by simp
  | _ :: _, [], k, _, _, hk => by simp at hk
  | v :: vs, x :: hs, 0, h, ha, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    simp only [AHoldsAll] at ha
    simpa using ha.1
  | v :: vs, x :: hs, k + 1, h, ha, hk => by
    simp only [AHoldsAll] at ha
    simp only [List.getElem?_cons_succ] at hk
    simpa using ha.2.get hk

theorem AHoldsAll.head {β : List Nat} {vs : List AVal} {h : H.Val} {hs : List H.Val} (ha : AHoldsAll β vs (h :: hs)) :
    AHolds β (vs.headD .top) h := by
  cases vs with
  | nil => simp
  | cons v vs => simp only [AHoldsAll] at ha; exact ha.1

theorem AHoldsAll.tail {β : List Nat} {vs : List AVal} {h : H.Val} {hs : List H.Val} (ha : AHoldsAll β vs (h :: hs)) :
    AHoldsAll β vs.tail hs := by
  cases vs with
  | nil => simp
  | cons v vs => simp only [AHoldsAll] at ha; exact ha.2

mutual
/-- A fact stays when blocks are added. -/
theorem AHolds.append {β : List Nat} (γ : List Nat) : ∀ {v : AVal} {h : H.Val}, AHolds β v h → AHolds (β ++ γ) v h
  | .top, _, _ => by simp
  | .int .., .int .., ha => by simpa [AHolds] using ha
  | .ptr a o, .ptr blk o', ha => by
    simp only [AHolds] at ha ⊢
    obtain ⟨h1, h2⟩ := ha
    have hlt : a < β.length := (List.getElem?_eq_some_iff.mp h1).1
    exact ⟨by rw [List.getElem?_append_left hlt]; exact h1, h2⟩
  | .agg fs, .agg hs, ha => by
    simp only [AHolds] at ha ⊢
    exact AHoldsAll.append γ ha
  | .int .., .ptr .., ha | .int .., .agg _, ha | .int .., .cref .., ha | .ptr .., .int .., ha | .ptr .., .agg _, ha
  | .ptr .., .cref .., ha | .agg _, .int .., ha | .agg _, .ptr .., ha | .agg _, .cref .., ha => by simp [AHolds] at ha

theorem AHoldsAll.append {β : List Nat} (γ : List Nat) : ∀ {vs : List AVal} {hs : List H.Val}, AHoldsAll β vs hs →
    AHoldsAll (β ++ γ) vs hs
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp [AHoldsAll]
  | v :: vs, h :: hs, ha => by
    simp only [AHoldsAll] at ha ⊢
    exact ⟨AHolds.append γ ha.1, AHoldsAll.append γ ha.2⟩
end

/-! ## Binding results -/

/-- The facts of the results `avs` bound to `dsts`; a result with no fact hides the old one. -/
def bindFacts : List (Nat × Ty) → List AVal → List (Nat × AVal) → List (Nat × AVal)
  | [], _, vals => vals
  | d :: ds, avs, vals => bindFacts ds avs.tail ((d.1, avs.headD .top) :: vals)

private theorem bindFacts_holds {β : List Nat} : ∀ {dsts : List (Nat × Ty)} {hvs : List H.Val} {avs : List AVal}
    {vals : List (Nat × AVal)} {env : HEnv}, dsts.length = hvs.length → AHoldsAll β avs hvs →
    (∀ k v, vals.lookup k = some v → ∃ h, env[k]? = some h ∧ AHolds β v h) →
    ∀ k v, (bindFacts dsts avs vals).lookup k = some v →
      ∃ h, ((dsts.zip hvs).foldl (fun env (d, v) => env.insert d.1 v) env)[k]? = some h ∧ AHolds β v h
  | [], _, _, _, _, _, _, hv => by simpa [bindFacts] using hv
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | d :: ds, h :: hvs, avs, vals, env, hl, ha, hv => by
    simp only [bindFacts, List.zip_cons_cons, List.foldl_cons]
    refine bindFacts_holds (by simpa using hl) ha.tail fun k v hk => ?_
    simp only [List.lookup_cons] at hk
    by_cases hkd : k = d.1
    · subst hkd
      simp only [beq_self_eq_true, Option.some.injEq] at hk
      subst hk
      exact ⟨h, by simp, ha.head⟩
    · rw [beq_false_of_ne hkd] at hk
      obtain ⟨x, hx, hax⟩ := hv k v hk
      exact ⟨x, by rw [Std.TreeMap.getElem?_insert]; simp [Ne.symm hkd, hx], hax⟩

/-- The facts after `dsts` are bound to values `avs` describes. -/
theorem HFacts.bind {β : List Nat} {F : AbsU} {G : W} {env env' : HEnv} {hs : H.State} (hf : HFacts β F G env hs)
    {structs : List (String × List Ty)} {dsts : List (Nat × Ty)} {vals : List H.Val} {avs : List AVal}
    (ha : AHoldsAll β avs vals) (hb : bindVals structs env dsts vals = some env') :
    HFacts β { F with vals := bindFacts dsts avs F.vals } G env' hs := by
  unfold bindVals at hb
  split at hb
  · next hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [Option.some.injEq] at hb
    subst hb
    exact ⟨hf.len, hf.inj, hf.lt, bindFacts_holds hc.1 ha hf.vals, hf.blks⟩
  · cases hb

/-! ## Growing ghost world, states that keep the blocks -/

theorem Written.mono {G G' : W} (h : G ≤ G') {b o : Nat} (hw : Written G b o) : Written G' b o := by
  obtain ⟨lo, hi, hm, h1, h2⟩ := hw
  exact ⟨lo, hi, h.2.2.1 _ hm, h1, h2⟩

theorem cellsAt_congr_block {st st' : H.State} {b : Nat} (h : st'.blocks[b]? = st.blocks[b]?) (o n : Nat) :
    st'.cellsAt b o n = st.cellsAt b o n := by
  simp only [State.cellsAt, h]

/-- A block's facts in a larger ghost world and in a state that keeps the block. -/
theorem BlkHolds.mono {β : List Nat} {G G' : W} {hs hs' : H.State} {b : Nat} {B : ABlk} (h : BlkHolds β G hs b B)
    (hG : G ≤ G') (hb : hs'.blocks[b]? = hs.blocks[b]?) : BlkHolds β G' hs' b B := by
  cases B with
  | heap n wr =>
    obtain ⟨⟨e, he, h1, h2⟩, hw⟩ := h
    exact ⟨⟨e, hG.2.1 e he, h1, h2⟩, fun r hr o h1 h2 => (hw r hr o h1 h2).mono hG⟩
  | obj n ls =>
    obtain ⟨⟨blk, hblk, hk⟩, hl⟩ := h
    refine ⟨⟨blk, hb.trans hblk, hk⟩, fun l hlm => ?_⟩
    obtain ⟨x, hx, hok, ha⟩ := hl l hlm
    exact ⟨x, (cellsAt_congr_block hb _ _).trans hx, hok, ha⟩

/-- The facts in a larger ghost world and in a state that keeps the blocks they speak of. -/
theorem HFacts.mono {β : List Nat} {F : AbsU} {G G' : W} {env : HEnv} {hs hs' : H.State} (hf : HFacts β F G env hs)
    (hG : G ≤ G') (hsz : hs.blocks.size ≤ hs'.blocks.size) (hb : ∀ b ∈ β, hs'.blocks[b]? = hs.blocks[b]?) :
    HFacts β F G' env hs' :=
  ⟨hf.len, hf.inj, fun b hm => Nat.lt_of_lt_of_le (hf.lt b hm) hsz, hf.vals, fun i B hi =>
    let ⟨b, hβ, h⟩ := hf.blks i B hi
    ⟨b, hβ, h.mono hG (hb b (List.mem_of_getElem? hβ))⟩⟩

theorem HFacts.op {β : List Nat} {F : AbsU} {G : W} {env : HEnv} {hs : H.State} (hf : HFacts β F G env hs) {i b : Nat}
    {B : ABlk} (hi : F.blks[i]? = some B) (hb : β[i]? = some b) : BlkHolds β G hs b B := by
  obtain ⟨b', hb', h⟩ := hf.blks i B hi
  rw [hb] at hb'
  cases hb'
  exact h

/-! ## Operations on facts -/

/-- What the facts say of an operand. -/
def AbsU.op (F : AbsU) : Operand → AVal
  | .var k => (F.vals.lookup k).getD .top
  | .imm b x => .int b x

theorem HFacts.evalOp {β : List Nat} {F : AbsU} {G : W} {env : HEnv} {hs : H.State} (hf : HFacts β F G env hs)
    {o : Operand} {h : H.Val} (ho : evalOp env o = some h) : AHolds β (F.op o) h := by
  cases o with
  | imm b x =>
    simp only [H.evalOp, Option.some.injEq] at ho
    subst ho
    simp [AbsU.op, AHolds]
  | var k =>
    simp only [H.evalOp] at ho
    simp only [AbsU.op]
    cases hk : F.vals.lookup k with
    | none => simp
    | some v =>
      obtain ⟨x, hx, ha⟩ := hf.vals k v hk
      rw [ho] at hx
      cases hx
      exact ha

/-- A pointer moved by a constant, if the new offset is a word. -/
def ptrMove (op : BinOp) (a o k : Nat) : AVal :=
  match op with
  | .add => if o + k < 2 ^ 256 then .ptr a (o + k) else .top
  | .sub => if k ≤ o ∧ o < 2 ^ 256 then .ptr a (o - k) else .top
  | _ => .top

/-- `binVal` on facts. -/
def binA (op : BinOp) : AVal → AVal → AVal
  | .int b x, .int _ y => .int b (op.eval b x y)
  | .ptr a o, .int _ k => ptrMove op a o k
  | .int _ k, .ptr a o => if op = .add then ptrMove .add a o k else .top
  | _, _ => .top

private theorem AHolds.int_inv {β : List Nat} {b x : Nat} {h : H.Val} (ha : AHolds β (.int b x) h) : h = .int b x := by
  cases h <;> simp [AHolds] at ha
  rw [ha.1, ha.2]

private theorem AHolds.ptr_inv {β : List Nat} {a o : Nat} {h : H.Val} (ha : AHolds β (.ptr a o) h) :
    ∃ blk, β[a]? = some blk ∧ h = .ptr blk o := by
  cases h <;> simp [AHolds] at ha
  exact ⟨_, ha.1, by rw [ha.2]⟩

private theorem AHolds.agg_inv {β : List Nat} {fs : List AVal} {h : H.Val} (ha : AHolds β (.agg fs) h) :
    ∃ hs, h = .agg hs ∧ AHoldsAll β fs hs := by
  cases h <;> simp [AHolds] at ha
  exact ⟨_, rfl, ha⟩

private theorem ptrMove_holds {β : List Nat} {st : H.State} {op : BinOp} {a o k b blk : Nat} {v : H.Val}
    (hβ : β[a]? = some blk) (h : binVal st op (.ptr blk o) (.int b k) = some v) : AHolds β (ptrMove op a o k) v := by
  unfold binVal at h
  split at h
  · cases h
  · simp only [Option.some.injEq] at h
    cases op <;> simp only [ptrMove, aHolds_top]
    · split
      · next hlt =>
        simp only [ptrBin, Option.getD_some, Nat.mod_eq_of_lt hlt] at h
        subst h
        simp [AHolds, hβ]
      · simp
    · split
      · next hlt =>
        have hm : (o + (2 ^ 256 - k % 2 ^ 256)) % 2 ^ 256 = o - k := by
          rw [Nat.mod_eq_of_lt (by omega : k < 2 ^ 256)]
          have : o + (2 ^ 256 - k) = (o - k) + 2 ^ 256 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [ptrBin, ite_true, Option.getD_some, hm] at h
        subst h
        simp [AHolds, hβ]
      · simp

theorem binA_holds {β : List Nat} {st : H.State} {op : BinOp} {a b : AVal} {x y v : H.Val} (hx : AHolds β a x)
    (hy : AHolds β b y) (h : binVal st op x y = some v) : AHolds β (binA op a b) v := by
  cases a with
  | top | agg _ => cases b <;> simp [binA]
  | int bx nx =>
    cases b with
    | top | agg _ => simp [binA]
    | int bb ny =>
      rw [hx.int_inv, hy.int_inv] at h
      unfold binVal at h
      split at h
      · cases h
      · simp only [Option.some.injEq] at h
        subst h
        simp [binA, AHolds]
    | ptr ab ob =>
      simp only [binA]
      split
      · next hop =>
        subst hop
        obtain ⟨blk, hβ, rfl⟩ := hy.ptr_inv
        rw [hx.int_inv] at h
        by_cases hb : bx = 256
        · subst hb
          refine ptrMove_holds (st := st) (b := 256) hβ ?_
          simpa [binVal, BinOp.generic, Val.bits, ptrBin] using h
        · simp [binVal, BinOp.generic, Val.bits, hb] at h
      · simp
  | ptr aa oa =>
    cases b with
    | top | agg _ | ptr _ _ => simp [binA]
    | int bb ny =>
      obtain ⟨blk, hβ, rfl⟩ := hx.ptr_inv
      rw [hy.int_inv] at h
      exact ptrMove_holds hβ h

/-- `castVal` on facts. -/
def castA (op : CastOp) (a : AVal) (ty : Ty) : AVal :=
  match a with
  | .int b x =>
    match op, ty with
    | .intToPtr, .ptr _ | .bitcast, .ptr _ => .int 256 x
    | _, _ => .int ty.bits (op.eval b x ty.bits)
  | .ptr a o =>
    match op, ty with
    | .ptrToInt, .int 256 | .intToPtr, .ptr _ | .bitcast, .ptr _ | .bitcast, .int 256 => .ptr a o
    | _, _ => .top
  | _ => .top

theorem castA_holds {β : List Nat} {st : H.State} {op : CastOp} {a : AVal} {x v : H.Val} {ty : Ty} (hx : AHolds β a x)
    (h : castVal st op x ty = some v) : AHolds β (castA op a ty) v := by
  unfold castVal at h
  dsimp only at h
  split at h
  · cases h
  · cases a with
    | top | agg _ => simp only [castA, aHolds_top]
    | int b n =>
      rw [hx.int_inv] at h
      cases op <;> cases ty <;> cases h <;> exact aHolds_int
    | ptr a o =>
      obtain ⟨blk, hβ, rfl⟩ := hx.ptr_inv
      have hp : AHolds β (.ptr a o) (.ptr blk o) := by simpa only [AHolds, and_true] using hβ
      simp only [castA]
      split <;> first | (cases h; exact hp) | exact aHolds_top

/-- The indices `as` are known integers: the values they are. -/
def idxVals : List AVal → Option (List H.Val)
  | [] => some []
  | .int b x :: as => (idxVals as).map (.int b x :: ·)
  | _ :: _ => none

private theorem idxVals_eq {β : List Nat} {F : AbsU} {G : W} {env : HEnv} {hs : H.State} (hf : HFacts β F G env hs) :
    ∀ {idxs : List Operand} {is vs : List H.Val}, idxs.mapM (H.evalOp env) = some is →
      idxVals (idxs.map F.op) = some vs → is = vs ∧ ∀ v ∈ vs, ∃ b x, v = .int b x
  | [], is, vs, h1, h2 => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq, List.map_nil, idxVals] at h1 h2
    subst h1; subst h2
    simp
  | o :: os, is, vs, h1, h2 => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
    obtain ⟨v, hv, is', his, rfl⟩ := h1
    have ha := hf.evalOp hv
    simp only [List.map_cons] at h2
    cases hop : F.op o with
    | top | ptr _ _ | agg _ => simp [hop, idxVals] at h2
    | int b x =>
      rw [hop] at h2 ha
      simp only [idxVals, Option.map_eq_some_iff] at h2
      obtain ⟨vs', hvs, rfl⟩ := h2
      obtain ⟨rfl, hall⟩ := idxVals_eq hf his hvs
      rw [ha.int_inv]
      exact ⟨rfl, fun v hm => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨_, _, rfl⟩
        · exact hall v hm⟩

/-- `gepOffset` reads the words of its indices alone. -/
private theorem gepOffset_congr (structs : List (String × List Ty)) {w w' : H.Val → Nat} :
    ∀ (is : List H.Val) (ty : Ty), (∀ i ∈ is, w i = w' i) → gepOffset structs w ty is = gepOffset structs w' ty is
  | [], ty, _ => by cases ty <;> simp [gepOffset]
  | i :: is, ty, h => by
    have hi := h i List.mem_cons_self
    have ih := fun ty => gepOffset_congr structs is ty fun j hj => h j (List.mem_cons_of_mem _ hj)
    cases ty <;> simp [gepOffset, hi, ih]

/-- `obj.proj` on facts. -/
def projA (structs : List (String × List Ty)) (baseTy : Ty) (b : AVal) (is : List AVal) : AVal :=
  match b, idxVals is with
  | .ptr a o, some vs =>
    match gepOffset structs (Val.word fun _ => 0) (.ptr baseTy) (.int 256 0 :: vs) with
    | some off => if o + off < 2 ^ 256 then .ptr a (o + off) else .top
    | none => .top
  | _, _ => .top

/-! ## What an object's words hold, at a type -/

/-- What a typed load at `t` gives of a word that holds `v`. -/
def leafAt (v : AVal) (t : Ty) : AVal :=
  match v with
  | .int _ x => match t with
    | .int n => .int n x
    | _ => .int 256 x
  | .ptr a o => .ptr a o
  | _ => .top

/-- The fields at the types `tys` from offset `o`, each as `f` reads it, and the offset after them. -/
def readFold (f : Nat → Ty → Option (AVal × Nat)) : List Ty → Nat → Option (List AVal × Nat)
  | [], o => some ([], o)
  | t :: ts, o =>
    match f o t with
    | some (v, e) => (readFold f ts e).map fun p => (v :: p.1, p.2)
    | none => none

/-- What a typed load at `ty` from offset `o` gives of an object whose words hold `ls`, and the offset after it. -/
def readObj (structs : List (String × List Ty)) (ls : List (Nat × AVal)) : Nat → Nat → Ty → Option (AVal × Nat)
  | _, o, .int n => some (leafAt ((ls.lookup o).getD .top) (.int n), o + 32)
  | _, o, .ptr t => some (leafAt ((ls.lookup o).getD .top) (.ptr t), o + 32)
  | _, o, .objRef t => some (leafAt ((ls.lookup o).getD .top) (.objRef t), o + 32)
  | 0, _, _ => none
  | f + 1, o, ty =>
    match ty.fieldTys structs with
    | some tys => (readFold (readObj structs ls f) tys o).map fun p => (.agg p.1, p.2)
    | none => none

private theorem fragsOf_int_cells (b x : Nat) : fragsOf (H.Val.int b x).cells = none := by
  have hl : (H.Val.int b x).cells.length = 32 := cells_length _ rfl
  simp only [H.Val.cells] at hl ⊢
  cases h : (wordBytes x).toList with
  | nil => rw [h] at hl; simp at hl
  | cons c cs => simp [fragsOf]

private theorem fragsOf_ptr_cells (b o : Nat) : fragsOf (H.Val.ptr b o).cells = some (b, o) := by
  have h : (H.Val.ptr b o).cells = .frag b o 0 :: ((List.finRange 32).map (.frag b o)).tail := by
    simp only [H.Val.cells]; rfl
  unfold fragsOf
  rw [h]
  simp only
  rw [ite_eq_left (by rw [← h]; rfl)]

private theorem wordBytes_toNat (x : Nat) (hx : x < 2 ^ 256) :
    (uInt256OfByteArray ⟨(wordBytes x).toList.toArray⟩).toNat = x := by
  have h1 : (⟨(wordBytes x).toList.toArray⟩ : ByteArray) = wordBytes x := by
    rw [Reasoning.Theory.byteArray_toList_eq]
  rw [h1, wordBytes, Reasoning.Theory.uInt256OfByteArray_toByteArray]
  exact Nat.mod_eq_of_lt hx

/-- A typed load of a word that holds a scalar's cells. -/
private theorem load_leaf {β : List Nat} {st : H.State} {b o : Nat} {v : AVal} {t : Ty} {x : H.Val}
    (ht : (∃ n, t = .int n) ∨ (∃ s, t = .ptr s) ∨ ∃ s, t = .objRef s) (hl : LeafHolds β st b o v)
    (h : st.load b o t = some x) : AHolds β (leafAt v t) x := by
  obtain ⟨hv, hc, hok, ha⟩ := hl
  unfold State.load at h
  dsimp only at h
  rw [hc] at h
  cases hv with
  | agg _ | cref _ _ _ => simp [leafOk] at hok
  | int bx nx =>
    rw [cells_val st _ rfl, fragsOf_int_cells] at h
    simp only [State.word, Val.word, wordBytes_toNat nx hok] at h
    cases v with
    | top | agg _ => simp [leafAt]
    | ptr _ _ => simp [AHolds] at ha
    | int b' n' =>
      simp only [AHolds] at ha
      obtain ⟨-, rfl⟩ := ha
      rcases ht with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
      · simp only at h
        split at h
        · simp only [Option.some.injEq] at h; subst h; simp [leafAt, AHolds]
        · cases h
      · simp only [Option.some.injEq] at h; subst h; simp [leafAt, AHolds]
      · simp only [Option.some.injEq] at h; subst h; simp [leafAt, AHolds]
  | ptr bp op =>
    rw [cells_val st _ rfl, fragsOf_ptr_cells] at h
    cases v with
    | top | agg _ => simp [leafAt]
    | int _ _ => simp [AHolds] at ha
    | ptr a' o' =>
      have hx : x = .ptr bp op := by
        rcases ht with ⟨n, rfl⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩
        · by_cases h256 : n = 256
          · subst h256
            simp only at h
            split at h
            · simpa using h.symm
            · cases h
          · simp [h256] at h
        · simp only at h
          split at h
          · simpa using h.symm
          · cases h
        · simp only at h
          split at h
          · simpa using h.symm
          · cases h
      subst hx
      simpa [leafAt, AHolds] using ha

private theorem lookup_holds {β : List Nat} {st : H.State} {b : Nat} {ls : List (Nat × AVal)}
    (hl : ∀ l ∈ ls, LeafHolds β st b l.1 l.2) {o : Nat} {t : Ty} {x : H.Val}
    (ht : (∃ n, t = .int n) ∨ (∃ s, t = .ptr s) ∨ ∃ s, t = .objRef s) (h : st.load b o t = some x) :
    AHolds β (leafAt ((ls.lookup o).getD .top) t) x := by
  cases hk : ls.lookup o with
  | none => simp [leafAt]
  | some v => exact load_leaf ht (hl (o, v) (mem_of_lookup hk)) h

private theorem readFold_holds {β : List Nat} {structs : List (String × List Ty)} {st : H.State} {b fuel o : Nat}
    {f : Nat → Ty → Option (AVal × Nat)}
    (ih : ∀ o t v m a e, st.loadTy structs b fuel o t = some (v, m) → f o t = some (a, e) → e = o + m ∧ AHolds β a v) :
    ∀ {tys : List Ty} {vs vs' : List H.Val} {n n' : Nat} {as as0 : List AVal} {e : Nat},
      tys.foldlM (fun (acc : List H.Val × Nat) t => do
        let (v, m) ← st.loadTy structs b fuel (o + acc.2) t
        return (acc.1 ++ [v], acc.2 + m)) (vs, n) = some (vs', n') →
      readFold f tys (o + n) = some (as, e) → as0.length = vs.length → AHoldsAll β as0 vs →
      e = o + n' ∧ AHoldsAll β (as0 ++ as) vs'
  | [], vs, vs', n, n', as, as0, e, h1, h2, hl, ha => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    simp only [readFold, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨rfl, by simpa using ha⟩
  | t :: ts, vs, vs', n, n', as, as0, e, h1, h2, hl, ha => by
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h1
    obtain ⟨_, ⟨⟨v, m⟩, hv, rfl⟩, h1⟩ := h1
    simp only [readFold] at h2
    cases hr : f (o + n) t with
    | none => simp [hr] at h2
    | some p =>
      obtain ⟨a, e1⟩ := p
      simp only [hr, Option.map_eq_some_iff, Prod.mk.injEq] at h2
      obtain ⟨⟨as', e'⟩, hr', rfl, rfl⟩ := h2
      obtain ⟨rfl, hav⟩ := ih _ _ _ _ _ _ hv hr
      have key := readFold_holds ih (as0 := as0 ++ [a]) h1 (by rw [← Nat.add_assoc]; exact hr') (by simp [hl])
        (aHoldsAll_snoc hl ha hav)
      simpa [List.append_assoc] using key
where
  aHoldsAll_snoc {β : List Nat} : ∀ {as : List AVal} {vs : List H.Val} {a : AVal} {v : H.Val}, as.length = vs.length →
      AHoldsAll β as vs → AHolds β a v → AHoldsAll β (as ++ [a]) (vs ++ [v])
    | [], [], _, _, _, _, h => by simpa [AHoldsAll] using h
    | _ :: _, [], _, _, hl, _, _ | [], _ :: _, _, _, hl, _, _ => by simp at hl
    | x :: as, y :: vs, a, v, hl, h, h' => by
      simp only [List.cons_append, AHoldsAll] at h ⊢
      exact ⟨h.1, aHoldsAll_snoc (by simpa using hl) h.2 h'⟩

theorem readObj_holds {β : List Nat} {structs : List (String × List Ty)} {st : H.State} {b : Nat}
    {ls : List (Nat × AVal)} (hl : ∀ l ∈ ls, LeafHolds β st b l.1 l.2) :
    ∀ (fuel o : Nat) (ty : Ty) (v : H.Val) (m : Nat) (a : AVal) (e : Nat),
      st.loadTy structs b fuel o ty = some (v, m) → readObj structs ls fuel o ty = some (a, e) →
      e = o + m ∧ AHolds β a v := by
  intro fuel
  induction fuel with
  | zero =>
    intro o ty v m a e h1 h2
    cases ty with
    | int _ | ptr _ | objRef _ =>
      simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h1
      obtain ⟨x, hx, rfl, rfl⟩ := h1
      simp only [readObj, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨rfl, lookup_holds hl (by simp) hx⟩
    | _ => simp [readObj] at h2
  | succ fuel ih =>
    intro o ty v m a e h1 h2
    cases ty with
    | int _ | ptr _ | objRef _ =>
      simp only [State.loadTy, Option.map_eq_some_iff, Prod.mk.injEq] at h1
      obtain ⟨x, hx, rfl, rfl⟩ := h1
      simp only [readObj, Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨rfl, lookup_holds hl (by simp) hx⟩
    | unit | constRef _ | enum _ => simp [readObj, Ty.fieldTys] at h2
    | struct _ | array _ _ =>
      simp only [State.loadTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        Prod.mk.injEq] at h1
      obtain ⟨tys, htys, ⟨vs, n⟩, hfold, rfl, rfl⟩ := h1
      simp only [readObj, htys, Option.map_eq_some_iff, Prod.mk.injEq] at h2
      obtain ⟨⟨as, e'⟩, hr, rfl, rfl⟩ := h2
      obtain ⟨he, ha⟩ := readFold_holds ih (as0 := []) hfold (by simpa using hr) rfl (by simp)
      exact ⟨by simpa using he, by simpa [AHolds] using ha⟩

/-- The fields of an aggregate fact. -/
def AVal.fields : AVal → List AVal
  | .agg fs => fs
  | _ => []

/-- The words the fields at the types `tys` from offset `o` are stored in, each field's as `f` has them. -/
def writeFold (f : Nat → Ty → AVal → Option (List (Nat × AVal) × Nat)) :
    List Ty → List AVal → Nat → Option (List (Nat × AVal) × Nat)
  | [], _, o => some ([], o)
  | t :: ts, vs, o =>
    match f o t (vs.headD .top) with
    | some (ls, e) => (writeFold f ts vs.tail e).map fun p => (ls ++ p.1, p.2)
    | none => none

/-- The words a value `v` of type `ty` is stored in from offset `o`, and the offset after them. -/
def writeObj (structs : List (String × List Ty)) : Nat → Nat → Ty → AVal → Option (List (Nat × AVal) × Nat)
  | _, o, .int _, v | _, o, .ptr _, v | _, o, .objRef _, v => some ([(o, v)], o + 32)
  | 0, _, _, _ => none
  | f + 1, o, ty, v =>
    match ty.fieldTys structs with
    | some tys => writeFold (writeObj structs f) tys v.fields o
    | none => none

/-- The cells `cs`, laid out from offset `o`, hold at `l.1` the cells of a scalar that is as `l.2` says. -/
private def CellLeaf (β : List Nat) (cs : List MByte) (o : Nat) (l : Nat × AVal) : Prop :=
  o ≤ l.1 ∧ l.1 + 32 ≤ o + cs.length ∧ ∃ h, (cs.drop (l.1 - o)).take 32 = h.cells ∧ leafOk h ∧ AHolds β l.2 h

private theorem CellLeaf.left {β : List Nat} {cs ds : List MByte} {o : Nat} {l : Nat × AVal} (h : CellLeaf β cs o l) :
    CellLeaf β (cs ++ ds) o l := by
  obtain ⟨h1, h2, x, hx, hr⟩ := h
  refine ⟨h1, by rw [List.length_append]; omega, x, ?_, hr⟩
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), hx]

private theorem CellLeaf.right {β : List Nat} {cs ds : List MByte} {o : Nat} {l : Nat × AVal}
    (h : CellLeaf β ds (o + cs.length) l) : CellLeaf β (cs ++ ds) o l := by
  obtain ⟨h1, h2, x, hx, hr⟩ := h
  refine ⟨by omega, by rw [List.length_append]; omega, x, ?_, hr⟩
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, ← hx]
  congr 2
  omega

private theorem writeFold_holds {β : List Nat} {structs : List (String × List Ty)}
    {f : Nat → Ty → AVal → Option (List (Nat × AVal) × Nat)} {p : Ty → Bool}
    (ih : ∀ o t a x ls e, p t = true → x.fitsIn structs t = true → AHolds β a x → f o t a = some (ls, e) →
      e = o + x.cells.length ∧ ∀ l ∈ ls, CellLeaf β x.cells o l) :
    ∀ {tys : List Ty} {as : List AVal} {xs : List H.Val} {o : Nat} {ls : List (Nat × AVal)} {e : Nat},
      tys.all p = true → Val.fitsEach structs xs tys = true → AHoldsAll β as xs → writeFold f tys as o = some (ls, e) →
      e = o + (Val.cellsAll xs).length ∧ ∀ l ∈ ls, CellLeaf β (Val.cellsAll xs) o l
  | [], as, xs, o, ls, e, _, hf, _, h => by
    cases xs with
    | cons _ _ => simp [Val.fitsEach] at hf
    | nil =>
      simp only [writeFold, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [Val.cellsAll]
  | t :: ts, as, xs, o, ls, e, hp, hf, ha, h => by
    cases xs with
    | nil => simp [Val.fitsEach] at hf
    | cons x xs =>
      simp only [Val.fitsEach, Bool.and_eq_true] at hf
      simp only [List.all_cons, Bool.and_eq_true] at hp
      simp only [writeFold] at h
      cases hr : f o t (as.headD .top) with
      | none => simp only [hr, reduceCtorEq] at h
      | some p =>
        obtain ⟨l1, e1⟩ := p
        simp only [hr, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨l2, e2⟩, hr2, rfl, rfl⟩ := h
        obtain ⟨rfl, hl1⟩ := ih _ _ _ _ _ _ hp.1 hf.1 ha.head hr
        obtain ⟨rfl, hl2⟩ := writeFold_holds ih hp.2 hf.2 ha.tail hr2
        simp only [Val.cellsAll, List.length_append]
        refine ⟨by omega, fun l hl => ?_⟩
        rcases List.mem_append.mp hl with hl | hl
        · exact (hl1 l hl).left
        · exact (hl2 l hl).right

private theorem fields_holds {β : List Nat} {a : AVal} {xs : List H.Val} (h : AHolds β a (.agg xs)) :
    AHoldsAll β a.fields xs := by
  cases a with
  | agg fs => simpa [AHolds, AVal.fields] using h
  | _ => simp [AVal.fields]

private theorem scalar_leaf {β : List Nat} {structs : List (String × List Ty)} {t : Ty} {a : AVal} {x : H.Val} {o : Nat}
    (ht : (∃ n, t = .int n ∧ n ≤ 256) ∨ (∃ s, t = .ptr s) ∨ ∃ s, t = .objRef s) (hf : x.fitsIn structs t = true)
    (ha : AHolds β a x) : x.cells.length = 32 ∧ CellLeaf β x.cells o (o, a) := by
  have hok : x.isScalar = true ∧ leafOk x := by
    rcases ht with ⟨n, rfl, hn⟩ | ⟨s, rfl⟩ | ⟨s, rfl⟩ <;>
      cases x <;> simp_all [Val.fitsIn, Val.isScalar, leafOk, Ty.fieldTys]
    exact Nat.lt_of_lt_of_le hf.2 (Nat.pow_le_pow_right (by decide) hn)
  have hlen := cells_length x hok.1
  refine ⟨hlen, Nat.le_refl _, by rw [hlen], x, ?_, hok.2, ha⟩
  simp only [Nat.sub_self, List.drop_zero]
  exact List.take_of_length_le (by omega)

private theorem width_le {n : Nat} (h : widths.contains n = true) : n ≤ 256 := by
  simp [widths] at h
  omega

theorem writeObj_holds {β : List Nat} {structs : List (String × List Ty)} :
    ∀ (fuel o : Nat) (ty : Ty) (a : AVal) (x : H.Val) (ls : List (Nat × AVal)) (e : Nat),
      Ty.hType structs fuel ty = true → x.fitsIn structs ty = true → AHolds β a x →
      writeObj structs fuel o ty a = some (ls, e) →
      e = o + x.cells.length ∧ ∀ l ∈ ls, CellLeaf β x.cells o l := by
  intro fuel
  induction fuel with
  | zero =>
    intro o ty a x ls e hh hf ha h
    cases ty with
    | int _ | ptr _ | objRef _ =>
      simp only [writeObj, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hlen, hl⟩ := scalar_leaf (o := o)
        (by first | exact .inl ⟨_, rfl, width_le (by simpa only [Ty.hType] using hh)⟩ | simp) hf ha
      exact ⟨by rw [hlen], by simpa using hl⟩
    | _ => simp [writeObj] at h
  | succ fuel ih =>
    intro o ty a x ls e hh hf ha h
    cases ty with
    | int _ | ptr _ | objRef _ =>
      simp only [writeObj, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hlen, hl⟩ := scalar_leaf (o := o)
        (by first | exact .inl ⟨_, rfl, width_le (by simpa only [Ty.hType] using hh)⟩ | simp) hf ha
      exact ⟨by rw [hlen], by simpa using hl⟩
    | unit | constRef _ | enum _ => simp [writeObj, Ty.fieldTys] at h
    | struct name =>
      cases x with
      | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
      | agg xs =>
        cases hl : structs.lookup name with
        | none => simp [Ty.hType, hl] at hh
        | some tys =>
          simp only [Ty.hType, hl] at hh
          simp only [Val.fitsIn, Ty.fieldTys, hl] at hf
          simp only [writeObj, Ty.fieldTys, hl] at h
          exact writeFold_holds (p := Ty.hType structs fuel) ih hh hf (fields_holds ha) h
    | array elem len =>
      cases x with
      | int _ _ | ptr _ _ | cref _ _ _ => simp [Val.fitsIn] at hf
      | agg xs =>
        simp only [Ty.hType] at hh
        simp only [Val.fitsIn, Ty.fieldTys] at hf
        simp only [writeObj, Ty.fieldTys] at h
        exact writeFold_holds (p := Ty.hType structs fuel) ih (by simp [List.all_replicate, hh]) hf (fields_holds ha) h

/-! ## Instructions -/

/-- The instructions that leave every block as it is. -/
def keepsMem : HInst → Bool
  | .base (.evm op _) => match op with
    | .mstore | .mstore8 | .mcopy | .calldataCopy | .codeCopy | .extCodeCopy | .returnDataCopy | .call | .staticCall
    | .delegateCall | .callCode => false
    | _ => true
  | .base (.mstore ..) | .base (.memzero ..) | .base (.malloc _) | .base (.alloca _) | .base (.call ..) => false
  | .objAlloc _ | .objStore .. | .objStoreV .. => false
  | _ => true

/-- The result of an overflow-reporting operation on facts. -/
def ovfA (op : OvfOp) (a b : AVal) : AVal :=
  match op with
  | .uaddo | .saddo => binA .add a b
  | .usubo | .ssubo => binA .sub a b
  | _ => match a, b with
    | .int bx x, .int _ y => .int bx (op.eval bx x y).1
    | _, _ => .top

/-- The flag of an overflow-reporting operation on facts. -/
def ovfFlagA (op : OvfOp) (a b : AVal) : AVal :=
  match a, b with
  | .int bx x, .int _ y => .int 1 (if (op.eval bx x y).2 then 1 else 0)
  | _, _ => .top

/-- A comparison on facts. -/
def cmpA (op : CmpOp) (a b : AVal) : AVal :=
  match a, b with
  | .int bx x, .int _ y => .int 1 (if op.eval bx x y then 1 else 0)
  | _, _ => .top

def isZeroA : AVal → AVal
  | .int _ x => .int 1 (if x == 0 then 1 else 0)
  | _ => .top

def selectA (c a b : AVal) : AVal :=
  match c with
  | .int _ x => if x != 0 then a else b
  | _ => .top

/-- A typed load through `p`, on facts. -/
def loadA (structs : List (String × List Ty)) (F : AbsU) (ty : Ty) (p : AVal) : AVal :=
  match p with
  | .ptr a off => match F.blks[a]? with
    | some (.obj _ ls) => match readObj structs ls sizeFuel off ty with
      | some (v, _) => if Ty.hType structs sizeFuel ty && (sizeOf structs sizeFuel ty).any (· != 0) then v else .top
      | none => .top
    | _ => .top
  | _ => .top

/-- The facts of the results of an instruction that writes no memory. -/
def resFacts (structs : List (String × List Ty)) (F : AbsU) : HInst → List AVal
  | .base (.bin op a b) => [binA op (F.op a) (F.op b)]
  | .base (.cmp op a b) => [cmpA op (F.op a) (F.op b)]
  | .base (.isZero a) => [isZeroA (F.op a)]
  | .base (.ovf op a b) => [ovfA op (F.op a) (F.op b), ovfFlagA op (F.op a) (F.op b)]
  | .base (.cast op a ty) => [castA op (F.op a) ty]
  | .base (.select c a b) => [selectA (F.op c) (F.op a) (F.op b)]
  | .base (.blackBox a) => [F.op a]
  | .aggMake _ args => [.agg (args.map fun
    | .op o => F.op o
    | .zero _ => .top)]
  | .extractConst a k => [(F.op a).fields.getD k .top]
  | .objProj baseTy b idxs => [projA structs baseTy (F.op b) (idxs.map F.op)]
  | .objLoad ty o => [loadA structs F ty (F.op o)]
  | _ => []

/-- The facts after a statement.  `none`: an allocation, a call or a raw memory write, or a store to an object the
    facts do not name. -/
def factsStep (structs : List (String × List Ty)) (F : AbsU) (i : HStmt) : Option AbsU :=
  if keepsMem i.inst then some { F with vals := bindFacts i.dsts (resFacts structs F i.inst) F.vals }
  else match i.inst with
    | .objStore ty o v => match F.op o with
      | .ptr a off => match F.blks[a]? with
        | some (.obj n ls) => match writeObj structs sizeFuel off ty (F.op v) with
          | some (l, e) => some { F with
              vals := bindFacts i.dsts [] F.vals
              blks := F.blks.set a (.obj n (l ++ ls.filter fun p => p.1 + 32 ≤ off || e ≤ p.1)) }
          | none => none
        | _ => none
      | _ => none
    | _ => none

/-- The result keeps the blocks. -/
def KeepsBlocks (st : H.State) : IRes → Prop
  | .ok _ st' => st'.blocks = st.blocks
  | _ => True

private theorem liftFe_keeps {α : Type} (I : ExecutionEnv) (st : H.State) (m : FeM α) (k : α → H.State → IRes)
    (hk : ∀ a w, KeepsBlocks st (k a { st with world := w })) : KeepsBlocks st (liftFe I st m k) := by
  unfold liftFe
  split
  · trivial
  · trivial
  · next a w h => exact hk a w

private theorem evmH_keeps (I : ExecutionEnv) (st : H.State) (op : EvmOp) (args : List H.Val) (os : List Operand)
    (hk : keepsMem (.base (.evm op os)) = true) : KeepsBlocks st (evmH I st op args) := by
  unfold evmH
  dsimp only
  repeat' first
    | exact trivial
    | exact (rfl : _ = _)
    | (simp [keepsMem] at hk; done)
    | refine liftFe_keeps _ _ _ _ fun _ _ => ?_
    | split

theorem stepInst_keeps (c : H.Ctx) (I : ExecutionEnv) (env : HEnv) (st : H.State) (i : HInst) (hk : keepsMem i = true) :
    KeepsBlocks st (stepInst c I env st i) := by
  cases i with
  | base i =>
    cases i
    case evm op os =>
      unfold stepInst
      dsimp only
      repeat' first
        | exact trivial
        | exact evmH_keeps I st op _ os hk
        | split
    all_goals first
      | (simp [keepsMem] at hk; done)
      | (unfold stepInst; dsimp only
         repeat' first
          | exact trivial
          | exact (rfl : _ = _)
          | split)
  | _ =>
    first
      | (simp [keepsMem] at hk; done)
      | (unfold stepInst; dsimp only
         repeat' first
          | exact trivial
          | exact (rfl : _ = _)
          | split)

/-! ## Soundness of the instruction facts -/

section Res

variable {β : List Nat} {F : AbsU} {G : W} {env : HEnv} {hs hs' : H.State} {c : H.Ctx} {I : ExecutionEnv}
  {vals : List H.Val}

private theorem res_bin (hf : HFacts β F G env hs) {op : BinOp} {a b : Operand}
    (h : stepInst c I env hs (.base (.bin op a b)) = .ok vals hs') :
    AHoldsAll β [binA op (F.op a) (F.op b)] vals := by
  unfold stepInst at h
  dsimp only at h
  cases ha : H.evalOp env a with
  | none => simp [ha] at h
  | some x =>
    cases hb : H.evalOp env b with
    | none => simp only [ha, hb] at h; split at h <;> cases h
    | some y =>
      simp only [ha, hb] at h
      split at h
      · split at h
        · split at h
          · next v hv =>
            cases h
            simpa [AHoldsAll] using binA_holds (hf.evalOp ha) (hf.evalOp hb) hv
          · cases h
        · cases h
      · cases h

private theorem res_cmp (hf : HFacts β F G env hs) {op : CmpOp} {a b : Operand}
    (h : stepInst c I env hs (.base (.cmp op a b)) = .ok vals hs') :
    AHoldsAll β [cmpA op (F.op a) (F.op b)] vals := by
  unfold cmpA
  split
  · next bx x by' y hea heb =>
    unfold stepInst at h
    dsimp only at h
    cases ha : H.evalOp env a with
    | none => simp [ha] at h
    | some u =>
      cases hb : H.evalOp env b with
      | none => simp only [ha, hb] at h; split at h <;> cases h
      | some v =>
        have h1 := hf.evalOp ha
        have h2 := hf.evalOp hb
        rw [hea] at h1
        rw [heb] at h2
        rw [ha, hb, h1.int_inv, h2.int_inv] at h
        simp only [Val.isScalar, ite_true] at h
        split at h
        · cases h
          simp only [AHoldsAll, and_true]
          exact aHolds_int
        · cases h
  · exact aHoldsAll_top

private theorem res_isZero (hf : HFacts β F G env hs) {a : Operand}
    (h : stepInst c I env hs (.base (.isZero a)) = .ok vals hs') :
    AHoldsAll β [isZeroA (F.op a)] vals := by
  unfold isZeroA
  split
  · next bx x hea =>
    unfold stepInst at h
    dsimp only at h
    cases ha : H.evalOp env a with
    | none => simp [ha] at h
    | some u =>
      have h1 := hf.evalOp ha
      rw [hea] at h1
      rw [ha, h1.int_inv] at h
      simp only [Val.isScalar, ite_true, State.word, Val.word] at h
      cases h
      simp [AHoldsAll, AHolds]
  · exact aHoldsAll_top

private theorem res_ovf (hf : HFacts β F G env hs) {op : OvfOp} {a b : Operand}
    (h : stepInst c I env hs (.base (.ovf op a b)) = .ok vals hs') :
    AHoldsAll β [ovfA op (F.op a) (F.op b), ovfFlagA op (F.op a) (F.op b)] vals := by
  unfold stepInst at h
  dsimp only at h
  cases ha : H.evalOp env a with
  | none => simp [ha] at h
  | some x =>
    cases hb : H.evalOp env b with
    | none => simp only [ha, hb] at h; split at h <;> cases h
    | some y =>
      have h1 := hf.evalOp ha
      have h2 := hf.evalOp hb
      simp only [ha, hb] at h
      split at h
      · split at h
        · split at h
          · split at h
            · next v hv =>
              cases h
              have hflag : AHolds β (ovfFlagA op (F.op a) (F.op b))
                  (.int 1 (if (op.eval x.bits (hs.word x) (hs.word y)).2 then 1 else 0)) := by
                unfold ovfFlagA
                split
                · next hea heb =>
                  rw [hea] at h1
                  rw [heb] at h2
                  rw [h1.int_inv, h2.int_inv]
                  exact aHolds_int
                · exact aHolds_top
              have hval : AHolds β (ovfA op (F.op a) (F.op b)) v := by
                cases op <;> simp only [ovfA] at hv ⊢
                case uaddo | saddo | usubo | ssubo => exact binA_holds h1 h2 hv
                all_goals
                  split
                  · next hea heb =>
                    rw [hea] at h1
                    rw [heb] at h2
                    rw [h1.int_inv, h2.int_inv] at hv
                    simp only [Option.some.injEq] at hv
                    subst hv
                    exact aHolds_int
                  · exact aHolds_top
              simp only [AHoldsAll, and_true]
              exact ⟨hval, hflag⟩
            · cases h
          · cases h
        · cases h
      · cases h

private theorem res_cast (hf : HFacts β F G env hs) {op : CastOp} {a : Operand} {ty : Ty}
    (h : stepInst c I env hs (.base (.cast op a ty)) = .ok vals hs') : AHoldsAll β [castA op (F.op a) ty] vals := by
  unfold stepInst at h
  dsimp only at h
  cases ha : H.evalOp env a with
  | none => simp [ha] at h
  | some x =>
    simp only [ha] at h
    split at h
    · split at h
      · next v hv =>
        cases h
        simpa [AHoldsAll] using castA_holds (hf.evalOp ha) hv
      · cases h
    · cases h

private theorem res_select (hf : HFacts β F G env hs) {k a b : Operand}
    (h : stepInst c I env hs (.base (.select k a b)) = .ok vals hs') :
    AHoldsAll β [selectA (F.op k) (F.op a) (F.op b)] vals := by
  unfold selectA
  split
  · next bx x hek =>
    unfold stepInst at h
    dsimp only at h
    cases hk : H.evalOp env k with
    | none => simp [hk] at h
    | some u =>
      have h0 := hf.evalOp hk
      rw [hek] at h0
      cases ha : H.evalOp env a with
      | none => simp only [hk, ha] at h; split at h <;> cases h
      | some v =>
        cases hb : H.evalOp env b with
        | none =>
          simp only [hk, ha, hb] at h
          split at h
          · split at h <;> cases h
          · cases h
        | some w =>
          simp only [hk, ha, hb, h0.int_inv] at h
          split at h
          · split at h
            · split at h
              · cases h
                have hw : hs.word (.int bx x) = x := rfl
                simp only [AHoldsAll, and_true, hw]
                split
                · exact hf.evalOp ha
                · exact hf.evalOp hb
              · cases h
            · cases h
          · cases h
  · exact aHoldsAll_top

private theorem res_blackBox (hf : HFacts β F G env hs) {a : Operand}
    (h : stepInst c I env hs (.base (.blackBox a)) = .ok vals hs') : AHoldsAll β [F.op a] vals := by
  unfold stepInst at h
  dsimp only at h
  cases ha : H.evalOp env a with
  | none => simp [ha] at h
  | some x =>
    simp only [ha] at h
    split at h
    · cases h
      simpa [AHoldsAll] using hf.evalOp ha
    · cases h

private theorem aggArgs_holds (hf : HFacts β F G env hs) : ∀ {args : List AggArg} {vs : List H.Val},
    args.mapM (evalAggArg c env) = some vs →
    AHoldsAll β (args.map fun
      | .op o => F.op o
      | .zero _ => .top) vs
  | [], vs, _ => by simp
  | x :: args, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    simp only [List.map_cons, AHoldsAll]
    refine ⟨?_, aggArgs_holds hf hvs⟩
    cases x with
    | op o => exact hf.evalOp hv
    | zero _ => simp

private theorem res_aggMake (hf : HFacts β F G env hs) {ty : Ty} {args : List AggArg}
    (h : stepInst c I env hs (.aggMake ty args) = .ok vals hs') :
    AHoldsAll β (resFacts c.structs F (.aggMake ty args)) vals := by
  unfold stepInst at h
  dsimp only at h
  split at h
  · next vs hvs =>
    have hh := aggArgs_holds hf hvs
    split at h
    · cases h
      simpa [resFacts, AHoldsAll, AHolds] using hh
    · split at h
      · cases h
        simpa [resFacts, AHoldsAll, AHolds] using hh
      · cases h
  · cases h

private theorem res_extract (hf : HFacts β F G env hs) {a : Operand} {k : Nat}
    (h : stepInst c I env hs (.extractConst a k) = .ok vals hs') :
    AHoldsAll β [(F.op a).fields.getD k .top] vals := by
  unfold stepInst at h
  dsimp only at h
  split at h
  · next fs hfs =>
    split at h
    · next v hv =>
      cases h
      simpa [AHoldsAll] using (fields_holds (hf.evalOp hfs)).get hv
    · cases h
  · cases h
  · cases h

private theorem res_objProj (hf : HFacts β F G env hs) {ty : Ty} {b : Operand} {idxs : List Operand}
    (h : stepInst c I env hs (.objProj ty b idxs) = .ok vals hs') :
    AHoldsAll β [projA c.structs ty (F.op b) (idxs.map F.op)] vals := by
  unfold projA
  split
  · next a o vs heb hvs =>
    split
    · next off hoff =>
      split
      · next hlt =>
        unfold stepInst at h
        dsimp only at h
        split at h
        · next x is hx his =>
          obtain ⟨rfl, hall⟩ := idxVals_eq hf his hvs
          have h1 := hf.evalOp hx
          rw [heb] at h1
          obtain ⟨blk, hβ, rfl⟩ := h1.ptr_inv
          have hg : gepOffset c.structs hs.word (.ptr ty) (.int 256 0 :: is) = some off := by
            rw [← hoff]
            refine gepOffset_congr _ _ _ fun i hi => ?_
            rcases List.mem_cons.mp hi with rfl | hi
            · rfl
            · obtain ⟨b', x', rfl⟩ := hall i hi
              rfl
          split at h
          · rw [hg] at h
            simp only [Nat.mod_eq_of_lt hlt] at h
            cases h
            simp [AHoldsAll, AHolds, hβ]
          · cases h
        · cases h
      · exact aHoldsAll_top
    · exact aHoldsAll_top
  · exact aHoldsAll_top

private theorem res_objLoad (hf : HFacts β F G env hs) {ty : Ty} {o : Operand}
    (h : stepInst c I env hs (.objLoad ty o) = .ok vals hs') :
    AHoldsAll β [loadA c.structs F ty (F.op o)] vals := by
  unfold loadA
  split
  · next a off hop =>
    split
    · next n ls hB =>
      split
      · next v e hr =>
        split
        · next hc =>
          simp only [Bool.and_eq_true] at hc
          unfold stepInst at h
          dsimp only at h
          cases hx : H.evalOp env o with
          | none => simp [hx] at h
          | some x =>
            have h1 := hf.evalOp hx
            rw [hop] at h1
            obtain ⟨blk, hβ, rfl⟩ := h1.ptr_inv
            obtain ⟨-, hl⟩ := hf.op hB hβ
            simp only [hx, Val.isScalar, hc.1, ite_true] at h
            split at h
            · next m hm =>
              split at h
              · next b' o' hrg =>
                have hbo : b' = blk ∧ o' = off := by
                  unfold State.range at hrg
                  split at hrg
                  · cases hrg
                  · dsimp only at hrg
                    split at hrg
                    · split at hrg
                      · cases hrg; exact ⟨rfl, rfl⟩
                      · cases hrg
                    · cases hrg
                obtain ⟨rfl, rfl⟩ := hbo
                split at h
                · split at h
                  · next w k hw =>
                    cases h
                    simpa [AHoldsAll] using (readObj_holds hl _ _ _ _ _ _ _ hw hr).2
                  · cases h
                · cases h
              · next hrg =>
                have hm0 : m = 0 := by
                  unfold State.range at hrg
                  split at hrg
                  · assumption
                  · dsimp only at hrg
                    split at hrg
                    · split at hrg <;> cases hrg
                    · cases hrg
                simp [hm, hm0] at hc
              · cases h
            · cases h
        · exact aHoldsAll_top
      · exact aHoldsAll_top
    · exact aHoldsAll_top
  · exact aHoldsAll_top

end Res

theorem resFacts_holds {β : List Nat} {F : AbsU} {G : W} {env : HEnv} {hs hs' : H.State} {c : H.Ctx}
    {I : ExecutionEnv} {i : HInst} {vals : List H.Val} (hf : HFacts β F G env hs)
    (h : stepInst c I env hs i = .ok vals hs') : AHoldsAll β (resFacts c.structs F i) vals := by
  cases i with
  | base i =>
    cases i with
    | bin => exact res_bin hf h
    | cmp => exact res_cmp hf h
    | isZero => exact res_isZero hf h
    | ovf => exact res_ovf hf h
    | cast => exact res_cast hf h
    | select => exact res_select hf h
    | blackBox => exact res_blackBox hf h
    | _ => simp [resFacts]
  | aggMake => exact res_aggMake hf h
  | extractConst => exact res_extract hf h
  | objProj => exact res_objProj hf h
  | objLoad => exact res_objLoad hf h
  | _ => simp [resFacts]

/-! ## Writes -/

/-- The cells of a window a write does not touch. -/
theorem cellsAt_write_disjoint (st : H.State) {b o₀ : Nat} (hb : b < st.blocks.size) (cs : List MByte)
    (hsz : o₀ + cs.length ≤ st.blocks[b].bytes.size) {o len : Nat} (hd : o + len ≤ o₀ ∨ o₀ + cs.length ≤ o) :
    (st.write (.at b o₀) cs).cellsAt b o len = st.cellsAt b o len := by
  rw [cellsAt_eq (by rw [write_blocks_size]; exact hb), cellsAt_eq hb]
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [cell_write st b o₀ cs b (o + i) hb hsz]
  split
  · next hc => rw [List.getElem?_eq_none (by omega)]; rfl
  · rfl

/-- The cells of a window inside what a write wrote. -/
theorem cellsAt_write_in (st : H.State) {b o₀ : Nat} (hb : b < st.blocks.size) (cs : List MByte)
    (hsz : o₀ + cs.length ≤ st.blocks[b].bytes.size) {o len : Nat} (h1 : o₀ ≤ o) (h2 : o + len ≤ o₀ + cs.length) :
    (st.write (.at b o₀) cs).cellsAt b o len = (cs.drop (o - o₀)).take len := by
  rw [cellsAt_eq (by rw [write_blocks_size]; exact hb)]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro k h3 h4
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [cell_write st b o₀ cs b (o + k) hb hsz]
    simp only [List.length_map, List.length_range] at h3
    rw [ite_eq_left ⟨rfl, by omega⟩, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    congr 1
    omega

/-- The facts after the facts of one block change, the other blocks being kept; an object's are an object's. -/
theorem HFacts.setBlk {β : List Nat} {F : AbsU} {G G' : W} {env : HEnv} {hs hs' : H.State} (hf : HFacts β F G env hs)
    (hG : G ≤ G') {a b : Nat} {B : ABlk} (hβ : β[a]? = some b) (hsz : hs'.blocks.size = hs.blocks.size)
    (hkeep : ∀ b', b' ≠ b → hs'.blocks[b']? = hs.blocks[b']?) (hB : BlkHolds β G' hs' b B)
    (ho : ∀ n ls, B = .obj n ls → ∃ n' ls', F.blks[a]? = some (.obj n' ls')) :
    HFacts β { F with blks := F.blks.set a B } G' env hs' := by
  refine ⟨by simp [hf.len], fun i j c n ls hi => ?_, fun b' hb' => by rw [hsz]; exact hf.lt b' hb', hf.vals,
    fun i B' hi => ?_⟩
  · simp only [List.getElem?_set] at hi
    split at hi
    · next hai =>
      subst hai
      split at hi
      · obtain ⟨n', ls', h⟩ := ho n ls (Option.some.inj hi)
        exact hf.inj _ j c n' ls' h
      · cases hi
    · exact hf.inj i j c n ls hi
  simp only [List.getElem?_set] at hi
  split at hi
  · next hai =>
    subst hai
    split at hi
    · cases hi
      exact ⟨b, hβ, hB⟩
    · cases hi
  · next hai =>
    obtain ⟨b', hb', h⟩ := hf.blks i B' hi
    refine ⟨b', hb', ?_⟩
    cases B' with
    | heap n wr => exact ⟨h.1.imp fun e he => ⟨hG.2.1 e he.1, he.2⟩, fun r hr o h1 h2 => (h.2 r hr o h1 h2).mono hG⟩
    | obj n ls => exact h.mono hG (hkeep b' fun he => hai (hf.inj i a b n ls hi (he ▸ hb') hβ).symm)

private theorem res_objStore {β : List Nat} {F : AbsU} {G : W} {env : HEnv} {hs hs' : H.State} {c : H.Ctx}
    {I : ExecutionEnv} {ty : Ty} {o v : Operand} {vals : List H.Val} {a off n e : Nat} {ls l : List (Nat × AVal)}
    (hf : HFacts β F G env hs) (hop : F.op o = .ptr a off) (hB : F.blks[a]? = some (.obj n ls))
    (hw : writeObj c.structs sizeFuel off ty (F.op v) = some (l, e))
    (h : stepInst c I env hs (.objStore ty o v) = .ok vals hs') :
    HFacts β { F with blks := F.blks.set a (.obj n (l ++ ls.filter fun p => p.1 + 32 ≤ off || e ≤ p.1)) }
      G env hs' := by
  unfold stepInst at h
  dsimp only at h
  cases hx : H.evalOp env o with
  | none => simp [hx] at h
  | some x =>
    have h1 := hf.evalOp hx
    rw [hop] at h1
    obtain ⟨b, hβ, rfl⟩ := h1.ptr_inv
    obtain ⟨⟨blk, hblk, hk, hs1, hs2, hlt⟩, hl⟩ := hf.op hB hβ
    cases hy : H.evalOp env v with
    | none => simp [hx, hy, Val.isScalar] at h
    | some y =>
      simp only [hx, hy, Val.isScalar, ite_true] at h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        split at h
        · next m hm =>
          split at h
          · next rg hrg =>
            cases h
            obtain ⟨rfl, hwl⟩ := writeObj_holds _ _ _ _ _ _ _ hc.1 hc.2 (hf.evalOp hy) hw
            have hlen : y.cells.length = m := Val.fitsIn_cells_length _ _ _ _ _ hc.1 hm hc.2
            unfold State.range at hrg
            split at hrg
            · next hm0 =>
              cases hrg
              have hnil : y.cells = [] := List.eq_nil_of_length_eq_zero (by omega)
              refine hf.setBlk (W.le_refl G) hβ rfl (fun _ _ => rfl) ⟨⟨blk, hblk, hk, hs1, hs2, hlt⟩, fun p hp => ?_⟩
                (fun _ _ _ => ⟨_, _, hB⟩)
              rcases List.mem_append.mp hp with hp | hp
              · obtain ⟨h1, h2, -⟩ := hwl p hp
                rw [hnil] at h2
                simp at h2
                omega
              · exact hl p (List.mem_of_mem_filter hp)
            · dsimp only at hrg
              rw [hblk] at hrg
              dsimp only at hrg
              split at hrg
              · next hin =>
                cases hrg
                have hb : b < hs.blocks.size := (Array.getElem?_eq_some_iff.mp hblk).1
                have hbe : hs.blocks[b] = blk := (Array.getElem?_eq_some_iff.mp hblk).2
                have hsz : off + y.cells.length ≤ hs.blocks[b].bytes.size := by rw [hbe, hs2, hlen, ← hs1]; exact hin.1
                refine hf.setBlk (W.le_refl G) hβ (write_blocks_size ..) (fun b' hne => ?_) ⟨?_, fun p hp => ?_⟩
                  (fun _ _ _ => ⟨_, _, hB⟩)
                · rw [write_blocks_get?]
                  simp only [hne, ite_false]
                  simp
                · unfold ObjBlock
                  simp only [write_blocks_get?, hblk, ite_true, Option.map_some, Option.some.injEq, exists_eq_left']
                  exact ⟨hk, hs1, (foldl_set_size off y.cells 0 blk.bytes).trans hs2, hlt⟩
                · rcases List.mem_append.mp hp with hp | hp
                  · obtain ⟨h1, h2, z, hz, hzr⟩ := hwl p hp
                    exact ⟨z, by rw [cellsAt_write_in hs hb _ hsz h1 h2]; exact hz, hzr⟩
                  · obtain ⟨hp1, hp2⟩ := List.mem_filter.mp hp
                    obtain ⟨z, hz, hzr⟩ := hl p hp1
                    simp only [Bool.or_eq_true, decide_eq_true_eq] at hp2
                    exact ⟨z, by rw [cellsAt_write_disjoint hs hb _ hsz hp2]; exact hz, hzr⟩
              · cases hrg
          · cases h
        · cases h
      · cases h

/-- **The facts after a statement**, whatever rule relates it to the spec. -/
theorem factsStep_sound {β : List Nat} {F F' : AbsU} {G G' : W} {env env' : HEnv} {hs hs' : H.State} {S : HSection}
    {I : ExecutionEnv} {i : HStmt} (hf : HFacts β F G env hs) (h : InstRun S I env hs i (.cont env' hs'))
    (hG : G ≤ G') (hok : factsStep S.module.structs F i = some F') : HFacts β F' G' env' hs' := by
  unfold factsStep at hok
  split at hok
  · next hk =>
    cases hok
    cases h with
    | step hi hb =>
      have hbl : hs'.blocks = hs.blocks := by
        have := stepInst_keeps S.ctx I env hs i.inst hk
        rw [hi] at this
        exact this
      exact ((hf.bind (resFacts_holds (c := S.ctx) hf hi) hb).mono hG (by rw [hbl]) fun _ _ => by rw [hbl])
    | alloca hi | objAlloc hi | malloc hi => rw [hi] at hk; simp [keepsMem] at hk
  · split at hok
    · next ty o v hinst =>
      split at hok
      · next a off hop =>
        split at hok
        · next n ls hB =>
          split at hok
          · next l e hw =>
            cases hok
            cases h with
            | step hi hb =>
              rw [hinst] at hi
              exact ((res_objStore hf hop hB hw hi).bind (avs := []) (by simp) hb).mono hG (Nat.le_refl _)
                fun _ _ => rfl
            | alloca hi | objAlloc hi | malloc hi => rw [hinst] at hi; simp at hi
          · cases hok
        · cases hok
      · cases hok
    · cases hok

/-! ## New blocks -/

/-- The facts with one block more, of which nothing is said but that it is there. -/
theorem HFacts.push {β : List Nat} {F : AbsU} {G G' : W} {env : HEnv} {hs hs' : H.State} (hf : HFacts β F G env hs)
    (hG : G ≤ G') {B : ABlk} (hsz : hs'.blocks.size = hs.blocks.size + 1)
    (hkeep : ∀ b < hs.blocks.size, hs'.blocks[b]? = hs.blocks[b]?)
    (hB : BlkHolds (β ++ [hs.blocks.size]) G' hs' hs.blocks.size B) :
    HFacts (β ++ [hs.blocks.size]) { F with blks := F.blks ++ [B] } G' env hs' := by
  refine ⟨by simp [hf.len], ?_, fun b hb => ?_, fun k v hk => ?_, fun i B' hi => ?_⟩
  · intro i j b n ls hi h1 h2
    have hin : ∀ {k : Nat}, k < β.length → (β ++ [hs.blocks.size])[k]? = some b → β[k]? = some b := fun hk h => by
      rwa [List.getElem?_append_left hk] at h
    have hout : ∀ {k : Nat}, β.length ≤ k → (β ++ [hs.blocks.size])[k]? = some b → k = β.length ∧ b = hs.blocks.size :=
      fun hk h => by
        rw [List.getElem?_append_right hk] at h
        cases hd : _ - β.length with
        | zero => rw [hd] at h; simp only [List.getElem?_cons_zero, Option.some.injEq] at h; exact ⟨by omega, h.symm⟩
        | succ m => rw [hd] at h; simp at h
    rcases Nat.lt_or_ge i β.length with hil | hil <;> rcases Nat.lt_or_ge j β.length with hjl | hjl
    · rw [List.getElem?_append_left (by rw [← hf.len]; exact hil)] at hi
      exact hf.inj i j b n ls hi (hin hil h1) (hin hjl h2)
    · have := hf.lt b (List.mem_of_getElem? (hin hil h1))
      have := (hout hjl h2).2
      omega
    · have := hf.lt b (List.mem_of_getElem? (hin hjl h2))
      have := (hout hil h1).2
      omega
    · exact (hout hil h1).1.trans (hout hjl h2).1.symm
  · rw [hsz]
    rcases List.mem_append.mp hb with hb | hb
    · exact Nat.lt_succ_of_lt (hf.lt b hb)
    · simp only [List.mem_singleton] at hb; omega
  · obtain ⟨x, hx, ha⟩ := hf.vals k v hk
    exact ⟨x, hx, ha.append _⟩
  · rcases Nat.lt_or_ge i F.blks.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hi
      obtain ⟨b, hb, h⟩ := hf.blks i B' hi
      refine ⟨b, by rw [List.getElem?_append_left (by rw [hf.len]; exact hlt)]; exact hb, ?_⟩
      have h' := h.mono hG (hkeep b (hf.lt b (List.mem_of_getElem? hb)))
      cases B' with
      | heap => exact h'
      | obj n ls => exact ⟨h'.1, fun l hl => let ⟨x, hx, hok, ha⟩ := h'.2 l hl; ⟨x, hx, hok, ha.append _⟩⟩
    · rw [List.getElem?_append_right hge] at hi
      have h0 : i - F.blks.length = 0 := by
        rcases Nat.eq_zero_or_pos (i - F.blks.length) with h | h
        · exact h
        · rw [List.getElem?_eq_none (by simp only [List.length_singleton]; omega)] at hi; cases hi
      rw [h0] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      refine ⟨hs.blocks.size, ?_, hB⟩
      rw [List.getElem?_append_right (by rw [hf.len]; exact hge), hf.len, h0]
      rfl

/-- The facts after `evm_malloc` of `n` bytes, the new block an entry of the ghost heap; `d` holds the pointer. -/
theorem HFacts.malloc {β : List Nat} {F : AbsU} {G G' : W} {env env' : HEnv} {hs : H.State}
    (hf : HFacts β F G env hs) (hG : G ≤ G') {n addr req : Nat} {fresh : List UInt8}
    (he : ∃ e ∈ G'.heap, e.block = hs.blocks.size ∧ e.len = n) {structs : List (String × List Ty)}
    {dsts : List (Nat × Ty)} (hb : bindVals structs env dsts [.ptr hs.blocks.size 0] = some env') :
    HFacts (β ++ [hs.blocks.size])
      { vals := bindFacts dsts [.ptr F.blks.length 0] F.vals, blks := F.blks ++ [.heap n []] } G' env'
      { hs.alloc .malloc n addr fresh with heapReq := req } := by
  have h := hf.push (hs' := { hs.alloc .malloc n addr fresh with heapReq := req }) (B := .heap n []) hG
    (by simp [State.alloc]) (fun b hb => by
      show (hs.alloc .malloc n addr fresh).blocks[b]? = _
      rw [alloc_get?, ite_eq_right (Nat.ne_of_lt hb)]) ⟨he, by simp⟩
  refine h.bind (avs := [.ptr F.blks.length 0]) ?_ hb
  simp [AHoldsAll, AHolds, ← hf.len]

/-- The facts after `obj.alloc` of an object of `n` bytes. -/
theorem HFacts.objAlloc {β : List Nat} {F : AbsU} {G G' : W} {env env' : HEnv} {hs : H.State}
    (hf : HFacts β F G env hs) (hG : G ≤ G') {n addr : Nat} {fresh : List UInt8} (ha : AddrOk addr n)
    (hfr : fresh.length = n) {structs : List (String × List Ty)}
    {dsts : List (Nat × Ty)} (hb : bindVals structs env dsts [.ptr hs.blocks.size 0] = some env') :
    HFacts (β ++ [hs.blocks.size])
      { vals := bindFacts dsts [.ptr F.blks.length 0] F.vals, blks := F.blks ++ [.obj n []] } G' env'
      (hs.allocObj n addr fresh) := by
  have h := hf.push (hs' := hs.allocObj n addr fresh) (B := .obj n []) hG (allocObj_size ..) (fun b hb => by
      rw [allocObj_get?, ite_eq_right (Nat.ne_of_lt hb)])
    ⟨⟨_, by rw [allocObj_get?, ite_eq_left rfl], rfl, rfl, by simp [hfr], by have := ha.2; omega⟩, by simp⟩
  refine h.bind (avs := [.ptr F.blks.length 0]) ?_ hb
  simp [AHoldsAll, AHolds, ← hf.len]

/-! ## Byte ranges -/

/-- The ranges `rs` and the range from `lo` to `hi`, joined where they touch. -/
def addRange (lo hi : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(lo, hi)]
  | r :: rs => if r.1 ≤ hi && lo ≤ r.2 then addRange (min r.1 lo) (max r.2 hi) rs else r :: addRange lo hi rs

/-- One of the ranges holds every byte from `lo` to `hi`. -/
def covers (rs : List (Nat × Nat)) (lo hi : Nat) : Bool := hi ≤ lo || rs.any fun r => r.1 ≤ lo && hi ≤ r.2

theorem addRange_sound {p : Nat → Prop} : ∀ {rs : List (Nat × Nat)} {lo hi : Nat},
    (∀ r ∈ rs, ∀ o, r.1 ≤ o → o < r.2 → p o) → (∀ o, lo ≤ o → o < hi → p o) →
    ∀ r ∈ addRange lo hi rs, ∀ o, r.1 ≤ o → o < r.2 → p o
  | [], _, _, _, h => by simpa [addRange] using h
  | q :: rs, lo, hi, hrs, h => by
    unfold addRange
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine addRange_sound (fun r hr => hrs r (List.mem_cons_of_mem _ hr)) fun o h1 h2 => ?_
      rcases Nat.lt_or_ge o q.2 with h3 | h3
      · rcases Nat.lt_or_ge o q.1 with h4 | h4
        · exact h o (by omega) (by omega)
        · exact hrs q List.mem_cons_self o h4 h3
      · exact h o (by omega) (by omega)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hrs r List.mem_cons_self
      · exact addRange_sound (fun r hr => hrs r (List.mem_cons_of_mem _ hr)) h r hr

theorem covers_sound {p : Nat → Prop} {rs : List (Nat × Nat)} (h : ∀ r ∈ rs, ∀ o, r.1 ≤ o → o < r.2 → p o)
    {lo hi : Nat} (hc : covers rs lo hi = true) : ∀ o, lo ≤ o → o < hi → p o := by
  intro o h1 h2
  simp only [covers, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hc
  rcases hc with hc | ⟨r, hr, h3, h4⟩
  · omega
  · exact h r hr o (by omega) (by omega)

/-- The facts after the bytes from `lo` to `hi` of a heap block are written, the ghost world recording it. -/
theorem HFacts.heapWrite {β : List Nat} {F : AbsU} {G G' : W} {env : HEnv} {hs : H.State} (hf : HFacts β F G env hs)
    (hG : G ≤ G') {a b n o : Nat} {wr : List (Nat × Nat)} {cs : List MByte} (hB : F.blks[a]? = some (.heap n wr))
    (hβ : β[a]? = some b) {lo hi : Nat} (hw : ∀ o, lo ≤ o → o < hi → Written G' b o) :
    HFacts β { F with blks := F.blks.set a (.heap n (addRange lo hi wr)) } G' env (hs.write (.at b o) cs) := by
  obtain ⟨⟨e, he, h1, h2⟩, hr⟩ := hf.op hB hβ
  refine hf.setBlk hG hβ (write_blocks_size ..) (fun b' hne => ?_)
    ⟨⟨e, hG.2.1 e he, h1, h2⟩, addRange_sound (fun r hm o h1 h2 => (hr r hm o h1 h2).mono hG) hw⟩ nofun
  rw [write_blocks_get?]
  simp only [hne, ite_false]
  simp

/-! ## Facts across a call

`γ` sends the abstract blocks of a callee to those of its caller. -/

mutual
/-- The caller's fact `c` gives the fact `v` a callee assumes. -/
def AVal.gives (γ : List Nat) : AVal → AVal → Bool
  | _, .top => true
  | .int b x, .int b' x' => b == b' && x == x'
  | .ptr a o, .ptr a' o' => γ[a']? == some a && o == o'
  | .agg cs, .agg vs => AVal.givesAll γ cs vs
  | _, _ => false

def AVal.givesAll (γ : List Nat) : List AVal → List AVal → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, v :: vs => AVal.gives γ c v && AVal.givesAll γ cs vs
end

mutual
/-- A callee's fact in its caller's blocks; `top` for a block the caller does not have. -/
def AVal.rename (γ : List Nat) : AVal → AVal
  | .top => .top
  | .int b x => .int b x
  | .ptr a o => match γ[a]? with
    | some a' => .ptr a' o
    | none => .top
  | .agg vs => .agg (AVal.renameAll γ vs)

def AVal.renameAll (γ : List Nat) : List AVal → List AVal
  | [] => []
  | v :: vs => AVal.rename γ v :: AVal.renameAll γ vs
end

/-- `β'` has at each abstract block of the callee the block `β` has at the caller's. -/
def Renames (γ β β' : List Nat) : Prop := ∀ (i a : Nat), γ[i]? = some a → ∃ b, β[a]? = some b ∧ β'[i]? = some b

mutual
theorem AVal.gives_sound {γ β β' : List Nat} (hγ : Renames γ β β') : ∀ {c v : AVal} {h : H.Val}, c.gives γ v = true →
    AHolds β c h → AHolds β' v h
  | _, .top, _, _, _ => by simp
  | .int b x, .int b' x', h, hg, ha => by
    simp only [AVal.gives, Bool.and_eq_true, beq_iff_eq] at hg
    rw [← hg.1, ← hg.2, ha.int_inv]
    simp [AHolds]
  | .ptr a o, .ptr a' o', h, hg, ha => by
    simp only [AVal.gives, Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨blk, hβ, rfl⟩ := ha.ptr_inv
    obtain ⟨b, h1, h2⟩ := hγ a' a hg.1
    rw [hβ] at h1
    cases h1
    simp [AHolds, h2, hg.2]
  | .agg cs, .agg vs, h, hg, ha => by
    simp only [AVal.gives] at hg
    obtain ⟨hs, rfl, hall⟩ := ha.agg_inv
    simp only [AHolds]
    exact AVal.givesAll_sound hγ hg hall
  | .top, .int .., _, hg, _ | .top, .ptr .., _, hg, _ | .top, .agg _, _, hg, _ | .int .., .ptr .., _, hg, _
  | .int .., .agg _, _, hg, _ | .ptr .., .int .., _, hg, _ | .ptr .., .agg _, _, hg, _ | .agg _, .int .., _, hg, _
  | .agg _, .ptr .., _, hg, _ => by simp [AVal.gives] at hg

theorem AVal.givesAll_sound {γ β β' : List Nat} (hγ : Renames γ β β') : ∀ {cs vs : List AVal} {hs : List H.Val},
    AVal.givesAll γ cs vs = true → AHoldsAll β cs hs → AHoldsAll β' vs hs
  | _, [], _, _, _ => by simp
  | [], _ :: _, _, hg, _ => by simp [AVal.givesAll] at hg
  | _ :: _, _ :: _, [], _, _ => by simp [AHoldsAll]
  | c :: cs, v :: vs, h :: hs, hg, ha => by
    simp only [AVal.givesAll, Bool.and_eq_true] at hg
    simp only [AHoldsAll] at ha ⊢
    exact ⟨AVal.gives_sound hγ hg.1 ha.1, AVal.givesAll_sound hγ hg.2 ha.2⟩
end

mutual
theorem AVal.rename_sound {γ β β' : List Nat} (hγ : Renames γ β β') : ∀ {v : AVal} {h : H.Val}, AHolds β' v h →
    AHolds β (v.rename γ) h
  | .top, _, _ => by simp [AVal.rename]
  | .int b x, h, ha => by rw [ha.int_inv]; simp [AVal.rename, AHolds]
  | .ptr a o, h, ha => by
    obtain ⟨blk, hβ, rfl⟩ := ha.ptr_inv
    simp only [AVal.rename]
    cases hg : γ[a]? with
    | none => simp
    | some a' =>
      obtain ⟨b, h1, h2⟩ := hγ a a' hg
      rw [hβ] at h2
      cases h2
      simp [AHolds, h1]
  | .agg vs, h, ha => by
    obtain ⟨hs, rfl, hall⟩ := ha.agg_inv
    simp only [AVal.rename, AHolds]
    exact AVal.renameAll_sound hγ hall

theorem AVal.renameAll_sound {γ β β' : List Nat} (hγ : Renames γ β β') : ∀ {vs : List AVal} {hs : List H.Val},
    AHoldsAll β' vs hs → AHoldsAll β (AVal.renameAll γ vs) hs
  | [], _, _ => by simp [AVal.renameAll]
  | _ :: _, [], _ => by simp [AVal.renameAll, AHoldsAll]
  | v :: vs, h :: hs, ha => by
    simp only [AHoldsAll] at ha
    simp only [AVal.renameAll, AHoldsAll]
    exact ⟨AVal.rename_sound hγ ha.1, AVal.renameAll_sound hγ ha.2⟩
end

/-- The caller's facts of a block give those a callee assumes of it. -/
def ABlk.gives (γ : List Nat) : ABlk → ABlk → Bool
  | .heap n wr, .heap n' wr' => n == n' && wr'.all fun r => covers wr r.1 r.2
  | .obj n ls, .obj n' ls' => n == n' && ls'.all fun l => match ls.lookup l.1 with
    | some v => v.gives γ l.2
    | none => false
  | _, _ => false

theorem ABlk.gives_sound {γ β β' : List Nat} (hγ : Renames γ β β') {G : W} {hs : H.State} {b : Nat} {C B : ABlk}
    (hg : C.gives γ B = true) (h : BlkHolds β G hs b C) : BlkHolds β' G hs b B := by
  cases C <;> cases B <;>
    simp only [ABlk.gives, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.false_eq_true] at hg
  case heap.heap =>
    obtain ⟨rfl, hc⟩ := hg
    exact ⟨h.1, fun r hr => covers_sound h.2 (hc r hr)⟩
  case obj.obj =>
    obtain ⟨rfl, hc⟩ := hg
    refine ⟨h.1, fun l hl => ?_⟩
    have := hc l hl
    split at this
    · next v hv =>
      obtain ⟨x, hx, hok, ha⟩ := h.2 _ (mem_of_lookup hv)
      exact ⟨x, hx, hok, AVal.gives_sound hγ this ha⟩
    · cases this

/-- A callee's facts of a block, in its caller's blocks. -/
def ABlk.rename (γ : List Nat) : ABlk → ABlk
  | .heap n wr => .heap n wr
  | .obj n ls => .obj n (ls.map fun l => (l.1, l.2.rename γ))

theorem ABlk.rename_sound {γ β β' : List Nat} (hγ : Renames γ β β') {G : W} {hs : H.State} {b : Nat} {B : ABlk}
    (h : BlkHolds β' G hs b B) : BlkHolds β G hs b (B.rename γ) := by
  cases B with
  | heap => exact h
  | obj n ls =>
    refine ⟨h.1, fun l hl => ?_⟩
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨x, hx, hok, ha⟩ := h.2 l' hl'
    exact ⟨x, hx, hok, AVal.rename_sound hγ ha⟩

end Fe.Link2
