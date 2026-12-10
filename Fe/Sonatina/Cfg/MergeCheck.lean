import Fe.Sonatina.Cfg.TunnelCheck

/-!
# Block merging and the removal of forwarding blocks, once for both stages (`s3/merge`)

`CfgCleanup` (`optim/cfg_cleanup.rs`) does three edits of the control-flow graph at `-O0` that
`Cfg/Tunnel.lean` does not cover: it merges a block into its single predecessor
(`merge_linear_successor`: the predecessor's `jump` is dropped and the statements and the terminator
of the successor follow), it removes a forwarding block with phis (`forward_bridge_block`: the phis of
the removed block are composed into the phis of the block it jumps to), and it does both to chains of
blocks in any order.  The check, written over a syntax `Y` as `Tunnel`'s is: the output's blocks
are blocks of the input with the same id, and each stands for a *run* of input blocks.

**The check.**  `X.chain` follows a block's `jump` into the blocks the output lacks that have no phi
(`chain_spec`): the output block's statements are those of the run, concatenated, its phis the first
block's, its terminator (slot by slot, `Syn.termRel`) the last block's.  `X.chase q d`, as in `Tunnel`,
follows the target `d` of a slot of the last block through the blocks the output lacks that have no
statement and end in a `jump`, but those may have phis (`hops`: each such block and the block the input
enters it from).  It ends at the first block `t` the output has, entered from `last`.  The edge is
accepted (`edgeOk`) if the phis of `t` agree on it (`phisAgreeR`): the output's operand from the output
block `q` is the input's operand from `last`, with the phis of the removed blocks substituted away
(`resolveOp`: an operand that is a phi of a removed block is its operand from the block before); and
each phi of a removed block is the operand, at its type, of a phi further on the path: of the next block
on the edge, or of a later block, through removed blocks with no phi of that destination (`hopsOk`: so
the output evaluates it too).  The function must also keep the removed blocks' phi destinations distinct
and out of the output (`removedFresh`: no parameter, phi or statement of the output defines them), so
that the output's environment never binds what the input's run does.  A pair is accepted if it has the
same name, parameters and entry block and every block of the output is accepted.

**What it covers.**  Everything `Tunnel` does; a block merged into its sole predecessor, in any chain,
with the empty ones forwarded or merged; a removed block with phis (also a chain of them, several
predecessors); a block of the input that no block of the output reaches (the unreachable blocks, whose
phi operands the output drops).  **What it rejects**: a merged block with a phi (the compiler
substitutes a trivial one first: never at `-O0`), a `br` or `br_table` that became a `jump` (the
collapse), a changed statement or operand, a different entry, a removed block with a statement that is
the target of a slot of a kept block and does not follow a `jump`, a phi of a removed block that no later
block of the path uses (or only at another type, or after a removed block that redefines it), a removed
phi destination that the output defines, and a chain or a path that does not end.
-/

namespace Fe.Sonatina.Cfg

open Fe.Sonatina

variable {F B S T : Type}

/-! ## Resolving operands through removed blocks -/

/-- An operand of the block entered from `r`, where `r` has the phis `ps` and is entered from `p`:
    a phi of `r` stands for its operand from `p`, anything else for itself. -/
def substPhis (p : Nat) (ps : List Phi) : Operand → Option Operand
  | .var v => match ps.find? (·.dst == v) with
    | some φ => Steps.inc φ p
    | none => some (.var v)
  | .imm b n => some (.imm b n)

/-- An operand read at the end of a path of removed blocks (each with the label the input enters it
    from, in the order the input visits them), as an operand read at its start. -/
def resolveOp (Y : Syn F B S T) : List (B × Nat) → Operand → Option Operand
  | [], x => some x
  | (rb, p) :: hs, x => (resolveOp Y hs x).bind (substPhis p (Y.phis rb))

/-- Phi by phi, the output's operand from `q` is the input's from `last`, resolved through `hops`. -/
def phisAgreeR (Y : Syn F B S T) (hops : List (B × Nat)) (q last : Nat) :
    List Phi → List Phi → Bool
  | [], [] => true
  | p' :: ps', p :: ps =>
    decide ((Steps.inc p last).bind (resolveOp Y hops) = Steps.inc p' q) &&
      phisAgreeR Y hops q last ps' ps
  | _, _ => false

/-- The variable `x` of type `ty`, at the end of the removed block `prev`, is consumed by the rest `hs` of
    the path: it is an operand, at its type, of a phi of the next block on the edge from `prev`; or the
    next block is a removed one that has no phi of that destination and it is consumed after it.  `tin`
    are the phis of the block the path ends at. -/
def consumedAt (Y : Syn F B S T) (tin : List Phi) (x : Nat) (ty : Ty) : B → List (B × Nat) → Bool
  | prev, [] => tin.any fun ψ => decide (Steps.inc ψ (Y.bid prev) = some (.var x)) && decide (ψ.ty = ty)
  | prev, (rb, _) :: hs =>
    (Y.phis rb).any (fun χ => decide (Steps.inc χ (Y.bid prev) = some (.var x)) && decide (χ.ty = ty)) ||
      (!(Y.phis rb).any (·.dst == x) && consumedAt Y tin x ty rb hs)

/-- The phis of every removed block of a path are consumed further on: `tin` are the phis of the block
    the path ends at. -/
def hopsOk (Y : Syn F B S T) (tin : List Phi) : List (B × Nat) → Bool
  | [] => true
  | (rb, _) :: hs => (Y.phis rb).all (fun φ => consumedAt Y tin φ.dst φ.ty rb hs) && hopsOk Y tin hs

/-- The function `f'` defines `k`: as a parameter, a phi or a statement's destination. -/
def defsB (Y : Syn F B S T) (f' : F) (k : Nat) : Bool :=
  (Y.params f').any (·.1 == k) || (Y.blocks f').any fun b =>
    (Y.phis b).any (·.dst == k) || (Y.body b).any fun s => (Y.dsts s).any (·.1 == k)

/-- The set of variable ids defined in `f'`, indexed in a `NatMap` for `O(log |defs|)` membership
    (`defsMap_find?_isSome`). -/
def defsMap (Y : Syn F B S T) (f' : F) : Steps.NatMap Unit :=
  let m := (Y.params f').foldl (fun m p => m.insert p.1 ()) .empty
  (Y.blocks f').foldl (fun m b =>
    let m := (Y.phis b).foldl (fun m φ => m.insert φ.dst ()) m
    (Y.body b).foldl (fun m s => (Y.dsts s).foldl (fun m d => m.insert d.1 ()) m) m) m

private theorem foldl_insert_isSome {α : Type} (key : α → Nat) :
    ∀ (l : List α) (m : Steps.NatMap Unit) (k : Nat),
      ((l.foldl (fun m a => m.insert (key a) ()) m).find? k).isSome =
        ((m.find? k).isSome || l.any (fun a => key a == k))
  | [], m, k => by simp
  | a :: l, m, k => by
    simp only [List.foldl_cons, List.any_cons, foldl_insert_isSome key l, Steps.NatMap.find?_insert]
    by_cases hk : k = key a
    · subst hk; simp
    · have hne : (key a == k) = false := beq_false_of_ne (Ne.symm hk)
      simp [hk, hne]

private theorem foldl_dsts_isSome (Y : Syn F B S T) :
    ∀ (ss : List S) (m : Steps.NatMap Unit) (k : Nat),
      ((ss.foldl (fun m s => (Y.dsts s).foldl (fun m d => m.insert d.1 ()) m) m).find? k).isSome =
        ((m.find? k).isSome || ss.any fun s => (Y.dsts s).any (·.1 == k))
  | [], m, k => by simp
  | s :: ss, m, k => by
    simp only [List.foldl_cons, List.any_cons, foldl_dsts_isSome Y ss, foldl_insert_isSome Prod.fst]
    cases (m.find? k).isSome <;> cases (Y.dsts s).any (·.1 == k) <;> rfl

private theorem foldl_blocks_isSome (Y : Syn F B S T) :
    ∀ (bs : List B) (m : Steps.NatMap Unit) (k : Nat),
      ((bs.foldl (fun m b =>
          let m := (Y.phis b).foldl (fun m φ => m.insert φ.dst ()) m
          (Y.body b).foldl (fun m s => (Y.dsts s).foldl (fun m d => m.insert d.1 ()) m) m) m).find? k).isSome =
        ((m.find? k).isSome || bs.any fun b => (Y.phis b).any (·.dst == k) || (Y.body b).any fun s => (Y.dsts s).any (·.1 == k))
  | [], m, k => by simp
  | b :: bs, m, k => by
    simp only [List.foldl_cons, List.any_cons, foldl_blocks_isSome Y bs, foldl_dsts_isSome Y,
      foldl_insert_isSome Phi.dst]
    cases (m.find? k).isSome <;> cases (Y.phis b).any (·.dst == k) <;>
      cases (Y.body b).any (fun s => (Y.dsts s).any (·.1 == k)) <;> rfl

theorem defsMap_find?_isSome (Y : Syn F B S T) (f' : F) (k : Nat) :
    ((defsMap Y f').find? k).isSome = defsB Y f' k := by
  simp only [defsMap, defsB, foldl_blocks_isSome, foldl_insert_isSome Prod.fst, Steps.NatMap.find?_empty,
    Option.isSome_none, Bool.false_or]

/-! ## The context and the check -/

/-- What the check reads of a pair of functions: the input's and the output's blocks by id, and the
    fuel for following jumps (the number of input blocks). -/
structure MCtx (Blk : Type) where
  B : Steps.NatMap Blk
  B' : Steps.NatMap Blk
  fuel : Nat

def MCtx.of (Y : Syn F B S T) (f f' : F) : MCtx B :=
  ⟨.ofListBy Y.bid (Y.blocks f), .ofListBy Y.bid (Y.blocks f'), (Y.blocks f).length⟩

namespace MCtx

variable (Y : Syn F B S T) (X : MCtx B)

/-- The output has a block of this id. -/
def kept (n : Nat) : Bool := (X.B'.find? n).isSome

/-- `d` is a block of the input that the output lacks, with no statement, that jumps to `d₂`: the
    block and `d₂`.  It may have phis. -/
def hop (d : Nat) : Option (B × Nat) :=
  if X.kept d then none
  else match X.B.find? d with
    | some rb =>
      if (Y.body rb).isEmpty then
        match Y.succs (Y.term rb) with
        | [d₂] => if Y.jumpTo (Y.term rb) (· == d₂) then some (rb, d₂) else none
        | _ => none
      else none
    | none => none

/-- From the block `q`, the target `d` of one of its slots in the input, through the removed
    forwarding blocks, to the first block the output has, `t`, the block the input enters it from, and
    the removed blocks, each with the block the input enters it from. -/
def chase : Nat → Nat → Nat → Option (Nat × Nat × List (B × Nat))
  | 0, _, _ => none
  | n + 1, q, d =>
    if X.kept d then some (d, q, [])
    else (X.hop Y d).bind fun (rb, d₂) =>
      (chase n d d₂).map fun (t, last, hs) => (t, last, (rb, q) :: hs)

/-- The run of blocks the output block stands for, from its first block `b`: the statements of all of
    them, and the last block.  The run goes on along a `jump` into a block the output lacks that has no
    phi. -/
def chain : Nat → B → List S × B
  | 0, b => (Y.body b, b)
  | n + 1, b =>
    match Y.succs (Y.term b) with
    | [m] =>
      if Y.jumpTo (Y.term b) (· == m) && !X.kept m then
        match X.B.find? m with
        | some mb =>
          if (Y.phis mb).isEmpty then
            match chain n mb with
            | (ss, l) => (Y.body b ++ ss, l)
          else (Y.body b, b)
        | none => (Y.body b, b)
      else (Y.body b, b)
    | _ => (Y.body b, b)

/-- The edge from the output block `q` into `t`, which the input enters from `last` through `hops`:
    `t`'s phis have the same destinations and types, the operands agree, and the removed blocks'
    phis are used. -/
def edgeOk (q last t : Nat) (hops : List (B × Nat)) : Bool :=
  match X.B'.find? t, X.B.find? t with
  | some tb', some tb =>
    phisAligned (Y.phis tb') (Y.phis tb) && phisAgreeR Y hops q last (Y.phis tb') (Y.phis tb) &&
      hopsOk Y (Y.phis tb) hops
  | _, _ => false

/-- An output slot of the block `q` targeting `d'` where the input's last block `l` targets `d`. -/
def tgt (q l d' d : Nat) : Bool :=
  match X.chase Y X.fuel l d with
  | some (t, last, hops) => t == d' && X.edgeOk Y q last t hops
  | none => false

/-- An output block: an input block's, the run it begins, its statements those of the run, its phis'
    destinations and types the first block's, its terminator the last block's slot by slot. -/
def blockOk [DecidableEq S] (b' : B) : Bool :=
  match X.B.find? (Y.bid b') with
  | some b =>
    match X.chain Y X.fuel b with
    | (ss, l) =>
      decide (Y.body b' = ss) && phisAligned (Y.phis b') (Y.phis b) &&
        Y.termRel (X.tgt Y (Y.bid b') (Y.bid l)) (Y.term b') (Y.term l)
  | none => false

end MCtx

/-- The phis of a removed block of `f` are distinct and defined nowhere in `f'`. -/
def removedFresh (Y : Syn F B S T) (X : MCtx B) (f' : F) (rb : B) : Bool :=
  X.kept (Y.bid rb) || ((Y.phis rb).isEmpty ||
    (decide (((Y.phis rb).map (·.dst)).Nodup) && (Y.phis rb).all fun φ => !defsB Y f' φ.dst))

/-- `removedFresh` using a precomputed `defsMap` for `f'` (`removedFreshM_eq`). -/
def removedFreshM (Y : Syn F B S T) (X : MCtx B) (D : Steps.NatMap Unit) (rb : B) : Bool :=
  X.kept (Y.bid rb) || ((Y.phis rb).isEmpty ||
    (decide (((Y.phis rb).map (·.dst)).Nodup) && (Y.phis rb).all fun φ => (D.find? φ.dst).isNone))

theorem removedFreshM_eq (Y : Syn F B S T) (X : MCtx B) (f' : F) (rb : B) :
    removedFreshM Y X (defsMap Y f') rb = removedFresh Y X f' rb := by
  simp only [removedFreshM, removedFresh, Option.isNone_iff_eq_none]
  congr 2
  congr 1
  congr 1
  funext φ
  rw [← defsMap_find?_isSome Y f' φ.dst]
  cases (defsMap Y f').find? φ.dst <;> rfl

/-- Check `removedFresh` for every block of `f`, skipping building `defsMap` when no removed block has phis
    (`removedFreshAll_eq`). -/
def removedFreshAll (Y : Syn F B S T) (X : MCtx B) (f f' : F) : Bool :=
  if (Y.blocks f).any (fun rb => !X.kept (Y.bid rb) && !(Y.phis rb).isEmpty) then
    let D := defsMap Y f'
    (Y.blocks f).all (removedFreshM Y X D)
  else true

theorem removedFreshAll_eq (Y : Syn F B S T) (X : MCtx B) (f f' : F) :
    removedFreshAll Y X f f' = (Y.blocks f).all (removedFresh Y X f') := by
  unfold removedFreshAll
  split
  · dsimp only; congr 1; funext rb; exact removedFreshM_eq Y X f' rb
  · rename_i h
    symm
    refine List.all_eq_true.mpr fun rb hrb => ?_
    have hnone : (!X.kept (Y.bid rb) && !(Y.phis rb).isEmpty) = false := by
      have ha : ((Y.blocks f).any (fun rb => !X.kept (Y.bid rb) && !(Y.phis rb).isEmpty)) = false :=
        Bool.eq_false_iff.mpr h
      exact Bool.eq_false_iff.mpr (List.any_eq_false.mp ha rb hrb)
    unfold removedFresh
    cases hk : X.kept (Y.bid rb) <;> cases hp : (Y.phis rb).isEmpty <;> simp_all

/-- The check of the merging and removal of blocks from `f` to `f'`. -/
def checkMerge (Y : Syn F B S T) [DecidableEq S] (f f' : F) : Bool :=
  let X := MCtx.of Y f f'
  Y.name f' == Y.name f && decide (Y.params f' = Y.params f) &&
    (match (Y.blocks f).head?, (Y.blocks f').head? with
      | some e, some e' => Y.bid e == Y.bid e'
      | _, _ => false) &&
    removedFreshAll Y X f f' && (Y.blocks f').all (X.blockOk Y)

/-! ## What the check says -/

section spec

variable {Y : Syn F B S T} {X : MCtx B}

/-- A path from `d`, the target of a slot of the block `q`, to the block `t` the output has: the removed
    blocks (each with the label the input enters it from) and the label the input enters `t` from. -/
inductive PathOK (X : MCtx B) : Nat → Nat → List (B × Nat) → Nat → Nat → Prop
  | nil {q d : Nat} : X.kept d = true → PathOK X q d [] q d
  | cons {q d d₂ : Nat} {rb : B} {hops : List (B × Nat)} {last t : Nat} :
      X.hop Y d = some (rb, d₂) → PathOK X d d₂ hops last t → PathOK X q d ((rb, q) :: hops) last t

theorem MCtx.chase_spec : ∀ {n q d t last : Nat} {hops : List (B × Nat)},
    X.chase Y n q d = some (t, last, hops) → PathOK (Y := Y) X q d hops last t
  | 0, _, _, _, _, _, h => by cases h
  | n + 1, q, d, t, last, hops, h => by
    unfold MCtx.chase at h
    by_cases hk : X.kept d = true
    · simp only [hk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .nil hk
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      rcases hh : X.hop Y d with _ | ⟨rb, d₂⟩
      · rw [hh] at h; simp at h
      · rw [hh] at h
        simp only [Option.bind_some] at h
        rcases hc : X.chase Y n d d₂ with _ | ⟨t₂, last₂, hs⟩
        · rw [hc] at h; simp at h
        · rw [hc] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .cons hh (MCtx.chase_spec hc)

/-- A run of blocks the output block stands for: the first block, the statements of all of them, the
    last.  Each block goes on by a `jump` into a block of the input that the output lacks and that has no
    phi. -/
inductive ChainOK (X : MCtx B) : B → List S → B → Prop
  | stop {b : B} : ChainOK X b (Y.body b) b
  | step {b mb : B} {m : Nat} {ss : List S} {l : B} :
      Y.succs (Y.term b) = [m] → Y.jumpTo (Y.term b) (· == m) = true → X.kept m = false →
      X.B.find? m = some mb → Y.phis mb = [] → ChainOK X mb ss l → ChainOK X b (Y.body b ++ ss) l

theorem MCtx.chain_spec : ∀ {n : Nat} {b : B} {ss : List S} {l : B},
    X.chain Y n b = (ss, l) → ChainOK (Y := Y) X b ss l
  | 0, b, ss, l, h => by
    unfold MCtx.chain at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .stop
  | n + 1, b, ss, l, h => by
    unfold MCtx.chain at h
    rcases hs : Y.succs (Y.term b) with _ | ⟨m, _ | ⟨_, _⟩⟩
    all_goals rw [hs] at h
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .stop
    · simp only at h
      by_cases hc : (Y.jumpTo (Y.term b) (· == m) && !X.kept m) = true
      · simp only [hc, ↓reduceIte] at h
        rcases hf : X.B.find? m with _ | mb
        · rw [hf] at h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .stop
        · rw [hf] at h
          simp only at h
          by_cases hp : (Y.phis mb).isEmpty = true
          · simp only [hp, ↓reduceIte] at h
            rcases hc₂ : X.chain Y n mb with ⟨ss₂, l₂⟩
            rw [hc₂] at h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            exact .step hs hc.1 hc.2 hf (List.isEmpty_iff.1 hp) (MCtx.chain_spec hc₂)
          · have hp' := Bool.eq_false_iff.2 hp
            simp only [hp', Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; exact .stop
      · have hc' := Bool.eq_false_iff.2 hc
        simp only [hc', Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact .stop
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .stop

theorem PathOK.kept_end {q d : Nat} {hops : List (B × Nat)} {last t : Nat}
    (h : PathOK (Y := Y) X q d hops last t) : X.kept t = true := by
  induction h with
  | nil hk => exact hk
  | cons _ _ ih => exact ih

theorem MCtx.hop_spec {d d₂ : Nat} {rb : B} (h : X.hop Y d = some (rb, d₂)) :
    X.kept d = false ∧ X.B.find? d = some rb ∧ Y.body rb = [] ∧
      Y.jumpTo (Y.term rb) (· == d₂) = true := by
  unfold MCtx.hop at h
  by_cases hk : X.kept d = true
  · simp only [hk, ↓reduceIte] at h; cases h
  simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
  refine ⟨by simpa using hk, ?_⟩
  rcases hf : X.B.find? d with _ | rb₀
  · rw [hf] at h; cases h
  rw [hf] at h
  simp only at h
  by_cases he : (Y.body rb₀).isEmpty = true
  · simp only [he, ↓reduceIte] at h
    rcases hs : Y.succs (Y.term rb₀) with _ | ⟨d₃, _ | ⟨_, _⟩⟩
    all_goals rw [hs] at h
    · cases h
    · simp only at h
      by_cases hj : Y.jumpTo (Y.term rb₀) (· == d₃) = true
      · simp only [hj, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, by simpa using he, hj⟩
      · simp only [hj] at h; cases h
    · cases h
  · simp only [he] at h; cases h

theorem MCtx.tgt_spec {q l d' d : Nat} (h : X.tgt Y q l d' d = true) :
    ∃ last hops, X.chase Y X.fuel l d = some (d', last, hops) ∧ X.edgeOk Y q last d' hops = true := by
  unfold MCtx.tgt at h
  rcases hc : X.chase Y X.fuel l d with _ | ⟨t, last, hops⟩
  · rw [hc] at h; cases h
  · rw [hc] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, he⟩ := h
    exact ⟨last, hops, rfl, he⟩

theorem MCtx.edgeOk_spec {q last t : Nat} {hops : List (B × Nat)} (h : X.edgeOk Y q last t hops = true) :
    ∃ tb' tb, X.B'.find? t = some tb' ∧ X.B.find? t = some tb ∧
      phisAligned (Y.phis tb') (Y.phis tb) = true ∧
      phisAgreeR Y hops q last (Y.phis tb') (Y.phis tb) = true ∧
      hopsOk Y (Y.phis tb) hops = true := by
  unfold MCtx.edgeOk at h
  rcases hf' : X.B'.find? t with _ | tb'
  · rw [hf'] at h; cases h
  rcases hf : X.B.find? t with _ | tb
  · rw [hf', hf] at h; cases h
  rw [hf', hf] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨tb', tb, rfl, rfl, h.1.1, h.1.2, h.2⟩

theorem MCtx.blockOk_spec [DecidableEq S] {b' : B} (h : X.blockOk Y b' = true) :
    ∃ b ss l, X.B.find? (Y.bid b') = some b ∧ X.chain Y X.fuel b = (ss, l) ∧ Y.body b' = ss ∧
      phisAligned (Y.phis b') (Y.phis b) = true ∧
      Y.termRel (X.tgt Y (Y.bid b') (Y.bid l)) (Y.term b') (Y.term l) = true := by
  unfold MCtx.blockOk at h
  rcases hf : X.B.find? (Y.bid b') with _ | b
  · rw [hf] at h; cases h
  · rw [hf] at h
    simp only at h
    rcases hc : X.chain Y X.fuel b with ⟨ss, l⟩
    rw [hc] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨b, ss, l, rfl, hc, h.1.1, h.1.2, h.2⟩

end spec

/-- H's merging and removal of blocks: the generic check at H's syntax. -/
def checkMergeH (f f' : H.HFunc) : Bool := checkMerge hSyn f f'

end Fe.Sonatina.Cfg
