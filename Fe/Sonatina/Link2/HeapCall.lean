import Fe.Sonatina.Link2.HeapObj
import Fe.Sonatina.Link2.Call

/-!
# A call, with the facts

A callee is checked once per variant (`HSpec`), from what the variant assumes of its arguments and of the blocks `pre`
it names.  `AbsU.gives` checks that the caller's facts give that, `γ` naming the caller's block at each of the callee's
places, and `HFacts.sub` is its soundness: the callee's facts at its entry, or, for the caller being the function itself
at a `return`, the facts the variant promises.  `AbsU.callOk` and `HFacts.call` give the caller's facts after the call.

A block the callee does not name keeps its facts if it is a heap block, whose facts only grow.  An object's would not,
so every object the caller knows is named (`AbsU.callOk`).  A block the callee returns is a heap block and may be one
the caller knows under another name.

`SpecHolds` is what a variant says of the runs of its function against the spec's, and `callH_sound` the rule of a call
of one.
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HInst HEnv HSection BOut FOut ExecFunc bindVals evalOp)

/-! ## The callee's facts -/

/-- The facts `F` give the facts `Bs` of the blocks `γ` names, and the facts `cs` of some values the facts `vs`. -/
def AbsU.gives (F : AbsU) (γ : List Nat) (cs vs : List AVal) (Bs : List ABlk) : Bool :=
  γ.length == Bs.length && decide γ.Nodup && AVal.givesAll γ cs vs &&
    (γ.zip Bs).all fun (a, B) => match F.blks[a]? with
      | some C => C.gives γ B
      | none => false

/-- The facts speak of the ghost world's heap and what is written of it only. -/
theorem HFacts.world {β : List Nat} {F : AbsU} {G G' : W} {env : HEnv} {hs : Fe.Sonatina.H.State}
    (hf : HFacts β F G env hs) (hh : G'.heap = G.heap) (hw : G'.written = G.written) : HFacts β F G' env hs :=
  ⟨hf.len, hf.inj, hf.lt, hf.vals, fun i B hi => by
    obtain ⟨b, hb, h⟩ := hf.blks i B hi
    refine ⟨b, hb, ?_⟩
    cases B with
    | heap n wr => exact ⟨hh ▸ h.1, fun r hr o h1 h2 => by simpa only [Written, hw] using h.2 r hr o h1 h2⟩
    | obj n ls => exact h⟩

theorem HFacts.sub {β : List Nat} {F : AbsU} {G : W} {env : HEnv} {hs : Fe.Sonatina.H.State}
    (hf : HFacts β F G env hs) {γ : List Nat} {cs vs : List AVal} {Bs : List ABlk} (hg : F.gives γ cs vs Bs = true)
    {xs : List Fe.Sonatina.H.Val} (hx : AHoldsAll β cs xs) :
    ∃ β', Renames γ β β' ∧ β'.length = γ.length ∧ HFacts β' { blks := Bs } G {} hs ∧ AHoldsAll β' vs xs := by
  simp only [AbsU.gives, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hg
  obtain ⟨⟨⟨hlen, hnd⟩, hvs⟩, hbs⟩ := hg
  have hblk : ∀ (i a : Nat) (B : ABlk), γ[i]? = some a → Bs[i]? = some B →
      ∃ C b, F.blks[a]? = some C ∧ C.gives γ B = true ∧ β[a]? = some b ∧ BlkHolds β G hs b C := by
    intro i a B hi hB
    have h := hbs (a, B) (List.mem_iff_getElem?.mpr ⟨i, by simp [List.getElem?_zip_eq_some, hi, hB]⟩)
    dsimp only at h
    split at h
    · next C hC =>
      obtain ⟨b, hb, hh⟩ := hf.blks a C hC
      exact ⟨C, b, hC, h, hb, hh⟩
    · cases h
  have hB : ∀ {i a : Nat}, γ[i]? = some a → ∃ B, Bs[i]? = some B := fun {i a} hi => by
    have := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hγ : Renames γ β (γ.map (β.getD · 0)) := by
    intro i a hi
    obtain ⟨B, hBi⟩ := hB hi
    obtain ⟨C, b, -, -, hb, -⟩ := hblk i a B hi hBi
    exact ⟨b, hb, by simp [hi, hb]⟩
  refine ⟨γ.map (β.getD · 0), hγ, by simp, ⟨by simpa using hlen, ?_, ?_, ?_, ?_⟩, AVal.givesAll_sound hγ hvs hx⟩
  · intro i j b n ls hi h1 h2
    have hil : i < γ.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    have hjl : j < γ.length := by simpa using (List.getElem?_eq_some_iff.mp h2).1
    have hia := List.getElem?_eq_getElem hil
    have hja := List.getElem?_eq_getElem hjl
    obtain ⟨C, b₁, hC, hg, hb₁, -⟩ := hblk i _ _ hia hi
    obtain ⟨b₂, hb₂, h2'⟩ := hγ j _ hja
    obtain ⟨b₁', hb₁', h1'⟩ := hγ i _ hia
    rw [h1'] at h1; rw [h2'] at h2
    cases h1; cases h2
    cases C with
    | heap => simp [ABlk.gives] at hg
    | obj n' ls' => exact (List.Nodup.getElem_inj_iff hnd).mp (hf.inj _ _ _ _ _ hC hb₁' hb₂)
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ha
    obtain ⟨b, hb, -⟩ := hγ i a hi
    simp only [List.getD_eq_getElem?_getD, hb, Option.getD_some]
    exact hf.lt b (List.mem_of_getElem? hb)
  · intro k v hk
    simp at hk
  · intro i B hi
    have hil : i < γ.length := by rw [hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    have hia := List.getElem?_eq_getElem hil
    obtain ⟨C, b, hC, hg, hb, hh⟩ := hblk i _ _ hia hi
    obtain ⟨b', hb', h1⟩ := hγ i _ hia
    rw [hb] at hb'
    cases hb'
    exact ⟨b, h1, ABlk.gives_sound hγ hg hh⟩

/-! ## The caller's facts after the call -/

def ABlk.isHeap : ABlk → Bool
  | .heap .. => true
  | .obj .. => false

/-- `p` promises something of each block of `γ`, its other blocks are heap blocks, and `γ` names every object. -/
def AbsU.callOk (F : AbsU) (γ : List Nat) (p : HPost) : Bool :=
  decide (γ.length ≤ p.blks.length) && (p.blks.drop γ.length).all ABlk.isHeap &&
    F.blks.zipIdx.all fun (A, a) => A.isHeap || γ.contains a

theorem mergeBlk_holds {β : List Nat} {G : W} {hs : Fe.Sonatina.H.State} {b : Nat} {A B : ABlk}
    (hA : A.isHeap = true → BlkHolds β G hs b A) (hB : BlkHolds β G hs b B) : BlkHolds β G hs b (mergeBlk A B) := by
  cases A <;> cases B <;> try exact hB
  next n wr n' wr' =>
  simp only [mergeBlk]
  refine ⟨hB.1, ?_⟩
  have hA' := (hA rfl).2
  have hB := hB.2
  clear hA
  revert hB
  generalize wr' = rs
  induction wr generalizing rs with
  | nil => intro hB; exact hB
  | cons r wr ih =>
    intro hB
    exact ih (fun q hq => hA' q (List.mem_cons_of_mem _ hq)) _ (addRange_sound hB (hA' r List.mem_cons_self))

theorem isHeap_mergeBlk {A B : ABlk} (h : B.isHeap = true) : (mergeBlk A B).isHeap = true := by
  cases A <;> cases B <;> first | rfl | exact h

theorem isHeap_rename {γ : List Nat} {B : ABlk} : (B.rename γ).isHeap = B.isHeap := by cases B <;> rfl

/-- No block is both an object and an entry of the ghost heap. -/
theorem HeapRel.notObj {G : W} {w : World} {st : Fe.Sonatina.H.State} (h : HeapRel G w st) {b n : Nat}
    (hb : ∃ e ∈ G.heap, e.block = b) (ho : ObjBlock st b n) : False := by
  obtain ⟨e, he, rfl⟩ := hb
  obtain ⟨blk, h1, h2, -⟩ := h.block e he
  obtain ⟨blk', h1', h2', -⟩ := ho
  rw [h1] at h1'
  cases h1'
  rw [h2] at h2'
  cases h2'

theorem HFacts.call {β β' β'' γ : List Nat} {F : AbsU} {G G' : W} {env env' : HEnv} {hs hs' : Fe.Sonatina.H.State}
    {w' : World} {p : HPost} {vals : List Fe.Sonatina.H.Val} {structs : List (String × List Fe.Sonatina.Ty)}
    {dsts : List (Nat × Fe.Sonatina.Ty)}
    (hf : HFacts β F G env hs) (hG : G ≤ G') (hh : HeapRel G' w' hs') (hγ : Renames γ β β')
    (hl : β'.length = γ.length) (hp : β' <+: β'') (hf' : HFacts β'' { blks := p.blks } G' {} hs')
    (hr : AHoldsAll β'' [p.ret] vals) (hok : F.callOk γ p = true) (hb : bindVals structs env dsts vals = some env') :
    ∃ β₂, β <+: β₂ ∧ HFacts β₂ (F.call dsts γ p) G' env' hs' := by
  simp only [AbsU.callOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hle, hnew⟩, hobj⟩ := hok
  obtain ⟨δ, rfl⟩ := hp
  have hlen := hf'.len
  simp only [List.length_append, hl] at hlen
  have hβl := hf.len
  -- the names of the callee's blocks
  have hγ' : Renames (callNames F.blks.length γ p) (β ++ δ) (β' ++ δ) := by
    intro i a hi
    unfold callNames at hi
    rcases Nat.lt_or_ge i γ.length with hil | hil
    · rw [List.getElem?_append_left hil] at hi
      obtain ⟨b, h1, h2⟩ := hγ i a hi
      have := (List.getElem?_eq_some_iff.mp h1).1
      exact ⟨b, by rw [List.getElem?_append_left this]; exact h1,
        by rw [List.getElem?_append_left (by omega)]; exact h2⟩
    · rw [List.getElem?_append_right hil, List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨j, hj, rfl⟩ := hi
      obtain ⟨hj1, hj2⟩ := List.getElem?_eq_some_iff.mp hj
      simp only [List.getElem_range] at hj2
      simp only [List.length_range] at hj1
      have hjd : j < δ.length := by omega
      refine ⟨δ[j], ?_, ?_⟩
      · rw [← hβl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hjd]
      · rw [List.getElem?_append_right (by omega), hl, hj2, List.getElem?_eq_getElem hjd]
  -- the facts of one block after the call
  have hblk : ∀ (i : Nat) (B' : ABlk), (F.call dsts γ p).blks[i]? = some B' →
      ∃ b, (β ++ δ)[i]? = some b ∧ BlkHolds (β ++ δ) G' hs' b B' ∧
        (B'.isHeap = false → i < F.blks.length ∧ ∃ n ls, F.blks[i]? = some (.obj n ls)) := by
    intro i B' hi
    simp only [AbsU.call] at hi
    rcases Nat.lt_or_ge i F.blks.length with hil | hil
    · rw [List.getElem?_append_left (by simpa using hil), List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨⟨A, a⟩, hA, rfl⟩ := hi
      rw [List.getElem?_zipIdx, Option.map_eq_some_iff] at hA
      obtain ⟨A', hA, he⟩ := hA
      simp only [Nat.zero_add, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨b, hbi, hhA⟩ := hf.blks _ _ hA
      have hbi' : (β ++ δ)[i]? = some b := by rw [List.getElem?_append_left (by omega)]; exact hbi
      have hAh : A'.isHeap = true → BlkHolds (β ++ δ) G' hs' b A' := fun h => by
        cases A' with
        | heap n wr =>
          exact ⟨hhA.1.imp fun e he => ⟨hG.2.1 e he.1, he.2⟩, fun r hr o h1 h2 => (hhA.2 r hr o h1 h2).mono hG⟩
        | obj => cases h
      have hmem := hobj (A', i) (List.mem_iff_getElem?.mpr ⟨i, by simp [List.getElem?_zipIdx, hA]⟩)
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hmem
      refine ⟨b, hbi', ?_⟩
      dsimp only
      cases hk : γ.idxOf? i with
      | none =>
        have hni : i ∉ γ := by simpa [List.idxOf?_eq_none_iff] using hk
        have hh := hmem.resolve_right hni
        exact ⟨hAh hh, fun h => by rw [hh] at h; cases h⟩
      | some k =>
        have hgk : γ[k]? = some i := by
          obtain ⟨h1, h2, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
          rw [List.getElem?_eq_getElem h1]
          simpa using h2
        have hkl := (List.getElem?_eq_some_iff.mp hgk).1
        have hBk : p.blks[k]? = some p.blks[k] := List.getElem?_eq_getElem (by omega)
        simp only [hBk]
        obtain ⟨b₁, h1, h2⟩ := hγ k i hgk
        rw [hbi] at h1
        cases h1
        have hhB := hf'.op hBk (b := b) (by rw [List.getElem?_append_left (by omega)]; exact h2)
        refine ⟨mergeBlk_holds hAh (ABlk.rename_sound hγ' hhB), fun h => ⟨hil, ?_⟩⟩
        cases hA' : A' with
        | obj n ls => exact ⟨n, ls, hA' ▸ hA⟩
        | heap n wr =>
          exfalso
          subst hA'
          cases hBB : p.blks[k] with
          | heap n' wr' => rw [hBB, isHeap_mergeBlk (by rw [isHeap_rename]; rfl)] at h; cases h
          | obj n' ls' =>
            rw [hBB] at hhB
            exact hh.notObj ((hAh rfl).1.imp fun e he => ⟨he.1, he.2.1⟩) hhB.1
    · rw [List.getElem?_append_right (by simpa using hil)] at hi
      simp only [List.length_map, List.length_zipIdx, List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨B, hB, rfl⟩ := hi
      have hBh := hnew B (List.mem_of_getElem? hB)
      rw [List.getElem?_drop] at hB
      obtain ⟨b, hb1, hb2⟩ := hf'.blks _ _ hB
      rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left] at hb1
      refine ⟨b, ?_, ABlk.rename_sound hγ' hb2, fun h => ?_⟩
      · rw [List.getElem?_append_right (by omega), hβl]
        exact hb1
      · rw [isHeap_rename, hBh] at h
        cases h
  have hblen : (F.call dsts γ p).blks.length = (β ++ δ).length := by
    simp only [AbsU.call, List.length_append, List.length_map, List.length_zipIdx, List.length_drop]
    omega
  have hltN : ∀ b ∈ β ++ δ, b < hs'.blocks.size := by
    intro b hb
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
    have hil := (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨b', h1, h2, -⟩ := hblk i _ (List.getElem?_eq_getElem (by omega))
    rw [hi] at h1
    cases h1
    revert h2
    cases (F.call dsts γ p).blks[i] with
    | heap =>
      rintro ⟨⟨e, he, rfl, -⟩, -⟩
      obtain ⟨blk, hblk, -⟩ := hh.block e he
      exact (Array.getElem?_eq_some_iff.mp hblk).1
    | obj =>
      rintro ⟨⟨blk, hblk, -⟩, -⟩
      exact (Array.getElem?_eq_some_iff.mp hblk).1
  have h0 : HFacts (β ++ δ) { vals := F.vals, blks := (F.call dsts γ p).blks } G' env hs' := by
    refine ⟨hblen.symm, ?_, hltN, fun k v hk => ?_, fun i B hi => ?_⟩
    · intro i j b n ls hi h1 h2
      obtain ⟨b', hb', hB, hk⟩ := hblk i _ hi
      rw [h1] at hb'
      cases hb'
      obtain ⟨hil, n', ls', hA⟩ := hk rfl
      rcases Nat.lt_or_ge j β.length with hjl | hjl
      · rw [List.getElem?_append_left (by omega)] at h1
        rw [List.getElem?_append_left hjl] at h2
        exact hf.inj i j b n' ls' hA h1 h2
      · exfalso
        have hjl' := (List.getElem?_eq_some_iff.mp h2).1
        obtain ⟨b', hb', hB', hk'⟩ := hblk j _ (List.getElem?_eq_getElem (by omega))
        rw [h2] at hb'
        cases hb'
        generalize (F.call dsts γ p).blks[j] = B' at hB' hk'
        cases B' with
        | heap => exact hh.notObj (hB'.1.imp fun e he => ⟨he.1, he.2.1⟩) hB.1
        | obj => exact absurd (hk' rfl).1 (by omega)
    · obtain ⟨x, hx, ha⟩ := hf.vals k v hk
      exact ⟨x, hx, ha.append _⟩
    · obtain ⟨b, h1, h2, -⟩ := hblk i B hi
      exact ⟨b, h1, h2⟩
  refine ⟨β ++ δ, List.prefix_append _ _, h0.bind (avs := [p.ret.rename (callNames F.blks.length γ p)]) ?_ hb⟩
  simpa [AVal.renameAll] using AVal.renameAll_sound hγ' hr

theorem HFacts.evalOps {β : List Nat} {F : AbsU} {G : W} {env : HEnv} {hs : Fe.Sonatina.H.State}
    (hf : HFacts β F G env hs) : ∀ {ops : List Fe.Sonatina.Operand} {vs : List Fe.Sonatina.H.Val},
      ops.mapM (Fe.Sonatina.H.evalOp env) = some vs → AHoldsAll β (ops.map F.op) vs
  | [], _, _ => by simp
  | o :: ops, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs, hvs, rfl⟩ := h
    simp only [List.map_cons, AHoldsAll]
    exact ⟨hf.evalOp hv, hf.evalOps hvs⟩

/-! ## What a variant says -/

/-- The classes of the objects a variant's arguments reach: those of the parameters that are references. -/
def specTau (r : FnRec) (args : List AVal) : List (Nat × Class) :=
  (r.params.zip args).filterMap fun (p, v) => match p.cls, v with
    | .obj c, .ptr i 0 => some (i, c)
    | _, _ => none

/-- A run of the function of `r`, against the spec's call of it: `FuncPost` within the variant's budget, and at a return
    what the variant promises. -/
def SpecPost (P : Program) (regionLen : Nat) (creations : List (String × ByteArray)) (I : ExecutionEnv) (r : FnRec)
    (fid : FuncId) (sp : HSpec) (args : Array Value) (effects : Array (Nat × Ref)) (rest : List Frame) (G : W)
    (s : InterpState) (w : World) (β : List Nat) : FOut → Prop
  | .ret vals hs' => ∃ G' x s' w', G ≤ G' ∧ G'.spent ≤ G.spent + sp.budget ∧ CellsKeep s.cells.size s s' G G' ∧
      ReturnsTo P (specHost regionLen creations) I fid args effects rest s w x s' w' ∧
      ValRel G' s' r.ret x vals.head? ∧ StRel G' s' w' hs' ∧
      ∃ p β', sp.post = some p ∧ β <+: β' ∧ HFacts β' { blks := p.blks } G' {} hs' ∧ AHoldsAll β' [p.ret] vals
  | .halt out => QuietB rest → ∃ e, ExitsWith P (specHost regionLen creations) I fid args effects rest s w e ∧
      OutMatches out e

/-- **What a variant says**: each run of its function from where its facts hold is the spec's, and gives its facts. -/
def SpecHolds (P : Program) (S : HSection) (fns : List FnRec) (regionLen : Nat)
    (creations : List (String × ByteArray)) (I : ExecutionEnv) (sp : HSpec) : Prop :=
  ∀ r, recOf fns sp.symbol = some r → ∃ fid func owner proj dimpl res body, r.func? = some fid ∧
    P.funcs[fid]? = some func ∧ func.kind = .body owner proj dimpl res body ∧
    ∀ vs hs o G s w args effects rest β, ExecFunc S I sp.symbol vs hs o → ArgsRelB G s r args effects vs →
      ErasedCapsRel P r args → StRel G s w hs → (∀ id ∈ G.frozen, id < s.cells.size) →
      (0 < sp.budget → G.req0 + G.spent + sp.budget < Fe.Sonatina.H.heapBudget) →
      HFacts β { blks := sp.pre } G {} hs → AHoldsAll β sp.args vs → Typed β G (specTau r sp.args) →
      SpecPost P regionLen creations I r fid sp args effects rest G s w β o

/-! ## The rule of a call -/

/-- A call of `g`, by the variant its arguments' facts ask for.  The facts after it are `none` if it does not
    return. -/
def callHOk (P : Program) (fns : List FnRec) (specs : List HSpec) (budget : Nat) (b : Body) (r : FnRec) (a : Abs)
    (F : AbsU) (τ : List (Nat × Class)) (st : Statement) (i : HStmt) : Option (Option (Abs × AbsU)) :=
  match i.inst with
  | .base (.call g ops) =>
    let cs := ops.map F.op
    let (args, pre, γ) := F.callArgs cs
    match findSpec specs g args pre, recOf fns g with
    | some sp, some r' =>
      if sp.symbol = g ∧ F.gives γ cs sp.args sp.pre = true ∧
          ((specTau r' sp.args).all fun (j, c) => match γ[j]? with
            | some k => τ.contains (k, c)
            | none => false) = true then
        match callOkB [(g, sp.budget)] budget P fns b r a st [i] true, sp.post with
        | some a', some p => if F.callOk γ p then some (some (a', F.call i.dsts γ p)) else none
        | some _, none => some none
        | none, _ => none
      else none
    | _, _ => none
  | _ => none

theorem findSpec_mem {specs : List HSpec} {g : String} {args : List AVal} {pre : List ABlk} {s : HSpec}
    (h : findSpec specs g args pre = some s) : s ∈ specs := List.mem_of_find?_eq_some h

section Call

variable {P : Program} {regionLen : Nat} {creations : List (String × ByteArray)} {I : ExecutionEnv} {S : HSection}
  {base : Nat} {b : Body} {r : FnRec} {rest : List Frame} {G : W} {s : InterpState} {w : World} {fr : Frame}
  {env : HEnv} {hs : Fe.Sonatina.H.State} {β : List Nat} {F : AbsU} {a : Abs} {blk : Block} {st : Statement}
  {τ : List (Nat × Class)} {fns : List FnRec} {specs : List HSpec} {budget : Nat} {i : HStmt} {g : String}
  {ops : List Fe.Sonatina.Operand} {vs : List Fe.Sonatina.H.Val} {res : Option (Abs × AbsU)}

theorem budgetOf_one {g : String} {n : Nat} : budgetOf [(g, n)] g = n := by simp [budgetOf]

/-- What the checks of a call give: the variant's function, the facts it starts from, and the checks of the call. -/
theorem callHOk_inv (hok : callHOk P fns specs budget b r a F τ st i = some res)
    (hspecs : ∀ sp ∈ specs, SpecHolds P S fns regionLen creations I sp) (hf : HFacts β F G env hs) (hτ : Typed β G τ)
    (hi : i.inst = .base (.call g ops)) (ha : ops.mapM (evalOp env) = some vs) :
    ∃ sp r' γ β' a', SpecHolds P S fns regionLen creations I sp ∧ sp.symbol = g ∧ recOf fns g = some r' ∧
      Renames γ β β' ∧ β'.length = γ.length ∧ HFacts β' { blks := sp.pre } G {} hs ∧ AHoldsAll β' sp.args vs ∧
      Typed β' G (specTau r' sp.args) ∧
      callOkB [(g, sp.budget)] budget P fns b r a st [i] true = some a' ∧
      ((sp.post = none ∧ res = none) ∨
        ∃ p, sp.post = some p ∧ F.callOk γ p = true ∧ res = some (a', F.call i.dsts γ p)) := by
  unfold callHOk at hok
  rw [hi] at hok
  dsimp only at hok
  split at hok
  swap; · cases hok
  next sp r' hsp hr' =>
  simp only [Option.ite_none_right_eq_some] at hok
  obtain ⟨⟨hsym, hg, hcls⟩, hok⟩ := hok
  obtain ⟨β', hγ, hl, hf', hvs⟩ := hf.sub hg (hf.evalOps ha)
  refine ⟨sp, r', (F.callArgs (ops.map F.op)).2.2, β', ?_⟩
  have hτ' : Typed β' G (specTau r' sp.args) := by
    intro j c hm
    have h := List.all_eq_true.mp hcls (j, c) hm
    dsimp only at h
    split at h
    · next k hk =>
      obtain ⟨e, he, hb, hc⟩ := hτ k c (by simpa using h)
      obtain ⟨b', h1, h2⟩ := hγ j k hk
      rw [hb] at h1
      cases h1
      exact ⟨e, he, h2, hc⟩
    · cases h
  split at hok
  · next a' p hc hp =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hok
    exact ⟨a', hspecs sp (findSpec_mem hsp), hsym, hr', hγ, hl, hf', hvs, hτ', hc, .inr ⟨p, hp, hok.1, hok.2.symm⟩⟩
  · next a' hc hp =>
    simp only [Option.some.injEq] at hok
    exact ⟨a', hspecs sp (findSpec_mem hsp), hsym, hr', hγ, hl, hf', hvs, hτ', hc, .inl ⟨hp, hok.symm⟩⟩
  · cases hok

theorem callH_budget {sp : HSpec} {a' : Abs} (hc : callOkB [(g, sp.budget)] budget P fns b r a st [i] true = some a')
    (hi : i.inst = .base (.call g ops)) (hs : G.spent ≤ a.spent)
    (hbd : 0 < budget → G.req0 + budget < Fe.Sonatina.H.heapBudget) :
    0 < sp.budget → G.req0 + G.spent + sp.budget < Fe.Sonatina.H.heapBudget := by
  intro h0
  have h1 := (callOkB_spec hc hi).1
  rw [budgetOf_one] at h1
  have := hbd (by omega)
  omega

/-- **A call that returns**: the caller goes on, with the facts the variant gives. -/
theorem callH_ret {env' : HEnv} {vals : List Fe.Sonatina.H.Val} {hs' : Fe.Sonatina.H.State}
    (hok : callHOk P fns specs budget b r a F τ st i = some res)
    (hspecs : ∀ sp ∈ specs, SpecHolds P S fns regionLen creations I sp) (hinv : Inv G s base P b r fr env a)
    (hf : HFacts β F G env hs) (hτ : Typed β G τ) (hat : AtStmt fr blk st) (hrel : StRel G s w hs)
    (hfz : ∀ id ∈ G.frozen, id < s.cells.size)
    (hbd : 0 < budget → G.req0 + budget < Fe.Sonatina.H.heapBudget) (hi : i.inst = .base (.call g ops))
    (ha : ops.mapM (evalOp env) = some vs) (hrun : ExecFunc S I g vs hs (.ret vals hs'))
    (hb : bindVals S.module.structs env i.dsts vals = some env') :
    ∃ a' F', res = some (a', F') ∧
      SimH P (specHost regionLen creations) I base b r rest G s w fr a' 1 β F' (.cont env' hs') := by
  obtain ⟨sp, r', γ, β', a', hsp, hsym, hr', hγ, hl, hf', hvs, hτ', hc, hres⟩ := callHOk_inv hok hspecs hf hτ hi ha
  subst hsym
  obtain ⟨fid, func, owner, proj, dimpl, ty, body, h1, h2, h3, hcall⟩ := hsp r' hr'
  -- what the callee leaves
  let Q : W → Prop := fun G' => ∃ p β'', sp.post = some p ∧ β' <+: β'' ∧ HFacts β'' { blks := p.blks } G' {} hs' ∧
    AHoldsAll β'' [p.ret] vals
  obtain ⟨G', s', w', fr', hG, hk, hst, hb1, hb2, hinv', hrel', p, β'', hp, hβ, hf'', hv⟩ :=
    call_soundQ (Q := Q) (rest := rest) (S := S) hc hinv hat hi ha (fun r'' hr'' => by
      rw [hr'] at hr''
      cases hr''
      refine ⟨fid, func, owner, proj, dimpl, ty, body, h1, h2, h3, fun argv effects rest' hargs hec => ?_⟩
      obtain ⟨G', x, s', w', h4, h5, h6, h7, h8, h9, h10⟩ := hcall vs hs _ G s w argv effects rest' β' hrun hargs
        (hec rfl) hrel hfz (callH_budget hc hi hinv.spent hbd) hf' hvs hτ'
      exact ⟨G', x, s', w', h4, by rw [budgetOf_one]; exact h5, h6, h7, h8, h9, h10⟩) hb
  rcases hres with ⟨hn, -⟩ | ⟨p', hp', hcok, rfl⟩
  · rw [hn] at hp; cases hp
  rw [hp'] at hp
  cases hp
  obtain ⟨β₂, hβ₂, hf₂⟩ := hf.call hG hrel'.heap hγ hl hβ hf'' hv hcok hb
  exact ⟨a', _, rfl, G', s', w', fr', β₂, hG, hk, hst, hb1, hb2, hinv', hrel', hβ₂, hf₂⟩

/-- **A call that halts.** -/
theorem callH_halt {out : Fe.Sonatina.H.Outcome}
    (hok : callHOk P fns specs budget b r a F τ st i = some res)
    (hspecs : ∀ sp ∈ specs, SpecHolds P S fns regionLen creations I sp) (hinv : Inv G s base P b r fr env a)
    (hf : HFacts β F G env hs) (hτ : Typed β G τ) (hat : AtStmt fr blk st) (hrel : StRel G s w hs)
    (hfz : ∀ id ∈ G.frozen, id < s.cells.size)
    (hbd : 0 < budget → G.req0 + budget < Fe.Sonatina.H.heapBudget) (hi : i.inst = .base (.call g ops))
    (ha : ops.mapM (evalOp env) = some vs) (hrun : ExecFunc S I g vs hs (.halt out)) (hq : QuietB rest) :
    ∃ e, (∃ m s' w', Steps P (specHost regionLen creations) I ⟨fr :: rest⟩ s w m s' w' ∧
      StepExits P (specHost regionLen creations) I m s' w' e) ∧ OutMatches out e := by
  obtain ⟨sp, r', γ, β', a', hsp, hsym, hr', hγ, hl, hf', hvs, hτ', hc, -⟩ := callHOk_inv hok hspecs hf hτ hi ha
  subst hsym
  obtain ⟨fid, func, owner, proj, dimpl, ty, body, h1, h2, h3, hcall⟩ := hsp r' hr'
  exact callHalt_soundB (rest := rest) (regionLen := regionLen) (creations := creations) hc hinv hat hi ha
    (fun r'' hr'' => by
      rw [hr'] at hr''
      cases hr''
      exact ⟨fid, func, owner, proj, dimpl, ty, body, h1, h2, h3, fun argv effects rest' hargs hec hq =>
        hcall vs hs _ G s w argv effects rest' β' hrun hargs (hec rfl) hrel hfz (callH_budget hc hi hinv.spent hbd) hf'
          hvs hτ' hq⟩) hq

end Call

end Fe.Link2
