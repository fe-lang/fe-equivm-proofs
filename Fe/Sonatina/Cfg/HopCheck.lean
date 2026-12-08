import Fe.Sonatina.Cfg.HopRel

/-!
# The check of a block duplication (`s4/passes/DESIGN-CFG.md` §2, tip T2)

`jump_thread` copies a block's statements into a predecessor and decides its branch there; `loop_rotate` copies a loop
header into its preheader and latch.  In both the uses of the copied values are rewritten, through new phis where paths meet.
`checkFunc kb f f'` compares the function `f'` after such a step with the function `f` before it, as a block simulation:

- **Live blocks.**  Only the blocks of `f'` a run can reach are checked, a `br` or `br_table` on an immediate taking only the
  slot it selects (`liveIdx`).  The witness lists them (`Entry`); the check verifies that the entry block is listed and that
  every slot a listed block can take leads to a listed block.
- **Each listed block `b'` stands for an input block `β`** (`Entry.beta`): its own id, or for a new block (the preheader and
  the split latch of `loop_rotate`) the input target of the slot that enters it.  A block that stands for itself has `β`'s
  statements first, the same names, each operand an image of the input's (`walkSame`); a new block has none.  Then come the
  **copies** (`pool`): fresh names (not names of `f`), instructions that give values and keep the state (`pureCopy`), each name
  defined once, and no copy reads a name a later copy (or itself) defines (`poolOk`).
- **Hops.**  The input runs blocks the output has copied: a new block's `β` itself, the block a `jump` of `β` enters when the
  output ends `b'` in that block's terminator instead (a *merged* hop: `loop_rotate`), and the blocks a slot of the output
  jumps over (a *threaded* slot: `jump_thread`).  A hop's phis take their entries' images (`Corr.enter` with no output phi),
  each of its statements is computed by copies (`hopStmt`: the copies whose instruction is the statement's with operands among
  the images; they become the images of its values), and a threaded hop's branch is decided (`decideTerm`: from a fact the
  knowledge `kb` gives about an image of its condition).
- **Terminators.**  The output's terminator is the input's (or the merged hop's) slot by slot (`termSlots`): the condition an
  image, the case keys the same immediates; a terminator with no slot is the input's with operands among the images.
- **Edges.**  Each live slot leads, in the input, from its last block to the block its target stands for; entering both gives a
  correspondence that includes the witness's at the target (`edgeOk`, `corrLe`), the input's phis there having entries that fit
  their types (`phisTyped`).

The witness is untrusted: `infer` computes it by a fixpoint over the live blocks (the correspondence at a block is the
intersection of those its live edges give), and `checkPair` verifies it.  `kb` gives the facts a threaded hop's branch may be
decided by, from the output function and the block (`KB`); `immKb` knows immediates only (`Cfg/HopSim.lean` proves the
simulation for any sound `kb`).  `whyFunc` is the diagnostic: the first block, edge or condition the check refuses.
-/

namespace Fe.Sonatina.Cfg.Hop

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
open Fe.Sonatina.Steps (NatMap)

/-! ## What the check reads of a pair -/

/-- The input's and the output's blocks by id, the input's names and declarations, and the fuel of a hop path: 32 blocks
    (the corpus' longest path has 6, `s4/passes/DESIGN-CFG.md` §1.2; a path that revisits a block would loop). -/
structure Ctx where
  B : NatMap HBlock
  B' : NatMap HBlock
  ids : NatMap Unit
  decl : NatMap Ty
  fuel : Nat

def Ctx.of (f f' : HFunc) : Ctx :=
  ⟨.ofListBy (·.id) f.blocks, .ofListBy (·.id) f'.blocks, .ofList (f.ids.map (·, ())), .ofList f.decls,
    32⟩

/-- `k` is a name of the input. -/
def Ctx.isId (X : Ctx) (k : Nat) : Bool := (X.ids.find? k).isSome

/-! ## Facts that decide a branch -/

/-- What is known of an output operand's value at the end of a block, on the slot its terminator takes: a scalar of this
    word, or a scalar whose word is not zero. -/
inductive Fact where
  | word (n : Nat)
  | nonzero
  deriving Repr, DecidableEq

/-- What is known at the end of one output block: given its copies, its terminator and the index of the slot taken, a fact
    about an output operand. -/
abbrev BlockKb := List HStmt → HTerm → Nat → Operand → Option Fact

/-- The knowledge a threaded hop's branch is decided by: given the output function and the id of the output block, what is
    known at the block's end.  `Cfg/HopSim.lean` states what makes it sound (`KbOk`). -/
abbrev KB := HFunc → Nat → BlockKb

/-- Immediates only. -/
def immKb : KB := fun _ _ _ _ _ o => match o with
  | .imm _ n => some (.word n)
  | .var _ => none

/-! ## Images being computed -/

/-- Images being computed, and the names whose images may not be their own (`View.Ok`: any other name is its own image). -/
structure View where
  im : Img
  keys : List Nat

/-- The images a list gives, looked up in a map. -/
def View.ofCorr (c : Corr) : View := ⟨Img.ofMap (NatMap.ofList c), c.map (·.1)⟩

/-- The input alone binds `k`, whose images are `l`. -/
def View.set (v : View) (k : Nat) (l : List Operand) : View := ⟨v.im.set k l, k :: v.keys⟩

/-- The input alone enters a block, binding its phis `ins`: each takes its entry's images. -/
def View.enterIn (v : View) (ins : List (Nat × Operand)) : View := ⟨v.im.enter ins [], v.keys ++ ins.map (·.1)⟩

/-- The names entering a block may change the images of: those listed, the phis of both and the output phis' entries. -/
def enterKeys (keys : List Nat) (ins outs : List (Nat × Operand)) : List Nat :=
  keys ++ ins.map (·.1) ++ outs.map (·.1) ++ outs.filterMap fun p => match p.2 with
    | .var m => some m
    | .imm _ _ => none

/-- Both enter a block. -/
def View.enter (v : View) (ins outs : List (Nat × Operand)) : View :=
  ⟨v.im.enter ins outs, enterKeys v.keys ins outs⟩

/-- The names a map holds. -/
def inSet (m : NatMap Unit) (k : Nat) : Bool := (m.find? k).isSome

/-- The map of a list of names. -/
def setOf (ks : List Nat) : NatMap Unit := NatMap.ofList (ks.map (·, ()))

/-! ## Statements and terminators through images -/

/-- The operand map that pairs each variable of `os` with the operand of `os'` at its first place. -/
def pairMap (os os' : List Operand) : Operand → Operand
  | .var k => (((os.zip os').find? fun p => decide (p.1 = .var k)).map (·.2)).getD (.var k)
  | o => o

/-- The output instruction is the input's with each operand an image. -/
def matchInst (im : Img) (i i' : HInst) : Bool :=
  let g := pairMap i.ops i'.ops
  decide (i' = i.mapOps g) && i.ops.all fun o => opIn (g o) (im.op o)

/-- The output terminator (with no slot) is the input's with each operand an image. -/
def matchTerm (im : Img) (t t' : HTerm) : Bool :=
  let g := pairMap t.ops t'.ops
  decide (t' = t.mapOps g) && t.ops.all fun o => opIn (g o) (im.op o)

/-- The statements both run, from the images `im` with the names `seen` bound by both so far: the same names, the output's
    operands images of the input's (when `strict`).  The names bound by both at the end. -/
def walkSame (strict : Bool) (im : Img) : NatMap Unit → List HStmt → List HStmt → Except String (NatMap Unit)
  | seen, [], _ => .ok seen
  | seen, s :: ss, s' :: ss' =>
    if strict && !(decide (s'.dsts = s.dsts) && matchInst (im.same (inSet seen)) s.inst s'.inst) then
      .error s!"statement {s.dsts.map (·.1)} differs"
    else walkSame strict im (s.dsts.foldl (fun m d => m.insert d.1 ()) seen) ss ss'
  | _, _ :: _, [] => .error "fewer statements"

/-- The names the copies define. -/
def poolDsts (pool : List HStmt) : List Nat := pool.flatMap fun s => s.dsts.map (·.1)

/-- No copy reads a name it or a later copy defines. -/
def stable : List HStmt → Bool
  | [] => true
  | s :: rest => s.inst.ops.all (fun o => match o with
      | .var m => !(poolDsts (s :: rest)).contains m
      | .imm _ _ => true) && stable rest

/-- The copies: instructions that give values in the same state, each name defined once, and stable. -/
def poolOk (pool : List HStmt) : Bool :=
  pool.all (fun s => pureCopy s.inst) && decide (poolDsts pool).Nodup && stable pool

/-- For the `j`th value of a statement, the `j`th value of each copy that computes it. -/
def hitImgs (hs : List (List Nat)) (j : Nat) : List Operand := hs.map fun ys => .var (ys.getD j 0)

/-- The copies that compute the input statement `s`: the same types, the instruction with operands among the images.  `s`'s
    values get the copies' as images; `none` if no copy computes it. -/
def hopStmt (v : View) (pool : List HStmt) (s : HStmt) : Option View :=
  match pool.filterMap fun s' =>
      if decide (s'.dsts.map (·.2) = s.dsts.map (·.2)) && matchInst v.im s.inst s'.inst then some (s'.dsts.map (·.1))
      else none with
  | [] => none
  | hs => some (((s.dsts.map (·.1)).zip ((List.range s.dsts.length).map (hitImgs hs))).foldl
      (fun v p => v.set p.1 p.2) v)

/-- The statements of a hop, each computed by copies. -/
def hopBody (pool : List HStmt) : View → List HStmt → Except String View
  | v, [] => .ok v
  | v, s :: ss => match hopStmt v pool s with
    | some v' => hopBody pool v' ss
    | none => .error s!"no copy computes {s.dsts.map (·.1)}"

/-- An immediate of `b` bits with value `n` fits the type `ty` (`Val.fitsIn`, whatever the struct types). -/
def immFits (b n : Nat) : Ty → Bool
  | .int m => b == m && decide (n < 2 ^ m)
  | .ptr _ | .objRef _ => b == 256 && decide (n < 2 ^ 256)
  | _ => false

/-- Each phi of the input block has an entry from `p` that fits its type: an immediate that fits, or a name the input declares
    at the phi's type; and the phis define distinct names. -/
def phisTyped (X : Ctx) (phis : List Phi) (p : Nat) : Bool :=
  decide (phis.map (·.dst)).Nodup && phis.all fun φ => match Steps.inc φ p with
    | some (.imm b n) => immFits b n φ.ty
    | some (.var v) => decide (X.decl.find? v = some φ.ty)
    | none => false

/-! ## Branches -/

/-- Every key of a `br_table`'s cases is an immediate. -/
def allImm (cs : List (Operand × Nat)) : Bool := cs.all fun p => p.1 matches .imm ..

/-- The cases of a `br_table` whose keys are immediates, as words and targets. -/
def immCases (cs : List (Operand × Nat)) : List (Nat × Nat) :=
  cs.filterMap fun p => match p.1 with
    | .imm _ k => some (k, p.2)
    | .var _ => none

/-- The target a `br_table` on the word `n` takes, if all its keys are immediates: the first case of key `n`, else the default. -/
def tableDest (n : Nat) (d : Option Nat) (cs : List (Operand × Nat)) : Option Nat :=
  if allImm cs then
    (((immCases cs).find? (·.1 == n)).map (·.2)) <|> d
  else none

/-- A fact about an image of the operand. -/
def factOf (im : Img) (kn : Operand → Option Fact) (o : Operand) : Option Fact := (im.op o).findSome? kn

/-- Where a hop's terminator goes, decided by a fact about an image of its condition. -/
def decideTerm (im : Img) (kn : Operand → Option Fact) : HTerm → Option Nat
  | .base (.jump d) => some d
  | .base (.br a nz z) => match factOf im kn a with
    | some (.word n) => some (if n != 0 then nz else z)
    | some .nonzero => some nz
    | none => none
  | .base (.brTable s d cs) => match factOf im kn s with
    | some (.word n) => tableDest n d cs
    | _ => none
  | _ => none

/-- The slots of the output terminator `t'` against the input's `t`, each (output target, input target): a `jump`, a `br` on an
    image of the condition, a `br_table` on an image of the scrutinee with the same immediate keys; any other terminator has no
    slot and is the input's through images.  Operands are compared only when `strict`. -/
def termSlots (strict : Bool) (im : Img) (t t' : HTerm) : Option (List (Nat × Nat)) :=
  match t, t' with
  | .base (.jump d), .base (.jump d') => some [(d', d)]
  | .base (.br a nz z), .base (.br a' nz' z') =>
    if !strict || opIn a' (im.op a) then some [(nz', nz), (z', z)] else none
  | .base (.brTable s d cs), .base (.brTable s' d' cs') =>
    if (!strict || opIn s' (im.op s)) && decide (cs'.map (·.1) = cs.map (·.1)) && d.isSome == d'.isSome &&
        allImm cs then
      some (d'.toList.zip d.toList ++ (cs'.map (·.2)).zip (cs.map (·.2)))
    else none
  | t, t' =>
    if t.succs.isEmpty && (!strict || matchTerm im t t') then some [] else none

/-- The slots the output's terminator can take, by index (`termSlots`' order): a `br` or `br_table` on an immediate only the one
    it selects; any other terminator all `n`. -/
def liveIdx (t' : HTerm) (n : Nat) : List Nat :=
  match t' with
  | .base (.br (.imm _ k) _ _) => [if k != 0 then 0 else 1]
  | .base (.brTable (.imm _ k) d cs) =>
    if allImm cs then
      match ((immCases cs).map (·.1)).findIdx? (· == k) with
      | some j => [d.toList.length + j]
      | none => if d.isSome then [0] else []
    else List.range n
  | _ => List.range n

/-! ## A block of the output -/

/-- An edge the check leaves: the output's target, the input block it stands for, the input block the input enters it from,
    and the images at the end of the edge. -/
structure Edge where
  dst : Nat
  beta : Nat
  pred : Nat
  view : View

/-- What the witness says of a live output block: the input block it stands for and the images at its entry. -/
structure Entry where
  beta : Nat
  corr : Corr
  deriving Repr, DecidableEq

abbrev Witness := List (Nat × Entry)

/-- The input block the output block `d'` stands for: the witness's, or the block of its id if the input has one, or the input
    target `t` of the slot that enters it. -/
def betaOf (X : Ctx) (W : NatMap Entry) (d' t : Nat) : Nat :=
  match W.find? d' with
  | some e => e.beta
  | none => if (X.B.find? d').isSome then d' else t

/-- A threaded slot: from the input block `h`, entered from `prev`, the input runs hops until it goes to `target`; the last hop
    and the images at its end. -/
def hopRun (X : Ctx) (pool : List HStmt) (kn : Operand → Option Fact) (target : Nat) :
    Nat → Nat → Nat → View → Except String (Nat × View)
  | 0, _, _, _ => .error "the hops do not end"
  | fuel + 1, prev, h, v =>
    match X.B.find? h with
    | none => .error s!"block{h} is not a block of the input"
    | some hb =>
      if !phisTyped X hb.phis prev then .error s!"the phis of block{h} are not typed on the edge from block{prev}"
      else match hopBody pool (v.enterIn (phiIns hb.phis prev)) hb.body with
        | .error e => .error s!"block{h}: {e}"
        | .ok v' => match decideTerm v'.im kn hb.term with
          | none => .error s!"the branch of block{h} is not decided"
          | some next => if next == target then .ok (h, v') else hopRun X pool kn target fuel h next v'

/-- The input's terminator the output's is compared with: `β`'s, or, when `β` jumps to `h` and the output's terminator is not a
    `jump`, `h`'s after the merged hop (its phis from `β`, its statements computed by copies); with the input block it ends and
    the images there. -/
def mergeHop (X : Ctx) (pool : List HStmt) (beta : Nat) (t t' : HTerm) (v : View) :
    Except String (HTerm × Nat × View) :=
  match t, t' with
  | .base (.jump _), .base (.jump _) => .ok (t, beta, v)
  | .base (.jump h), _ => match X.B.find? h with
    | none => .error s!"block{h} is not a block of the input"
    | some hb =>
      if !phisTyped X hb.phis beta then .error s!"the phis of block{h} are not typed on the edge from block{beta}"
      else match hopBody pool (v.enterIn (phiIns hb.phis beta)) hb.body with
        | .error e => .error s!"merged block{h}: {e}"
        | .ok v' => .ok (hb.term, h, v')
  | _, _ => .ok (t, beta, v)

/-- The edges of the live slots: a slot whose input target is the block its output target stands for is direct; another is
    threaded through hops decided by `kb`. -/
def slotEdges (X : Ctx) (kb : BlockKb) (W : NatMap Entry) (pool : List HStmt) (t' : HTerm) (fpred : Nat) (v : View)
    (slots : List (Nat × Nat)) : List Nat → Except String (List Edge)
  | [] => .ok []
  | i :: is => match slots[i]? with
    | none => .error s!"slot {i} is missing"
    | some (d', t) =>
      let bd := betaOf X W d' t
      let rest := slotEdges X kb W pool t' fpred v slots is
      if bd == t then (rest.map fun es => ⟨d', bd, fpred, v⟩ :: es)
      else match hopRun X pool (kb pool t' i) bd X.fuel fpred t v with
        | .error e => .error s!"slot {i} to block{d'}: {e}"
        | .ok (last, v') => rest.map fun es => ⟨d', bd, last, v'⟩ :: es

/-- The live output block `b'`, standing for the input block `beta`, entered with the images `c`: its edges, or why it is
    refused.  `strict` compares operands (the check); the inference does not. -/
def runBlock (X : Ctx) (kb : BlockKb) (strict : Bool) (W : NatMap Entry) (b' : HBlock) (beta : Nat) (c : Corr) :
    Except String (List Edge) :=
  match X.B.find? beta with
  | none => .error s!"block{beta} is not a block of the input"
  | some blk =>
    let v₀ := View.ofCorr c
    let same := b'.id == beta
    let pre := if same then blk.body.length else 0
    let pool := b'.body.drop pre
    match (if same then walkSame strict v₀.im .empty blk.body (b'.body.take pre) else .ok .empty) with
    | .error e => .error e
    | .ok seen =>
      if strict && !poolOk pool then .error "the copies are not pure and stable"
      else
        let ps := setOf (poolDsts pool)
        let v₂ : View := ⟨(v₀.im.same (inSet seen)).drop (inSet ps), v₀.keys ++ poolDsts pool⟩
        match (if same then .ok v₂ else hopBody pool v₂ blk.body) with
        | .error e => .error e
        | .ok v₃ =>
          match mergeHop X pool beta blk.term b'.term v₃ with
          | .error e => .error e
          | .ok (t, fpred, v₄) =>
            match termSlots strict v₄.im t b'.term with
            | none => .error "the terminators differ"
            | some slots => slotEdges X kb W pool b'.term fpred v₄ slots (liveIdx b'.term slots.length)

/-! ## Edges -/

/-- The images entering the target of the edge `e` from the output block `src` gives. -/
def edgeView (X : Ctx) (src : Nat) (e : Edge) : View :=
  match X.B'.find? e.dst, X.B.find? e.beta with
  | some tb', some tb => e.view.enter (phiIns tb.phis e.pred) (phiIns tb'.phis src)
  | _, _ => e.view

/-- Each image of the witness's entry `c` of each input name is one of `v`'s. -/
def corrLe (X : Ctx) (c : Corr) (v : View) : Bool :=
  let im := Img.ofMap (NatMap.ofList c)
  (c.map (·.1) ++ v.keys).all fun k => !X.isId k || (im k).all fun y => opIn y (v.im k)

/-- The edge from the output block `src` is checked: its target is a live block of the witness standing for the edge's input
    block, the input's phis there are typed on the edge, the output's define distinct names, and entering both includes the
    witness's images there. -/
def edgeOk (X : Ctx) (W : NatMap Entry) (src : Nat) (e : Edge) : Bool :=
  match W.find? e.dst, X.B'.find? e.dst, X.B.find? e.beta with
  | some ent, some tb', some tb =>
    ent.beta == e.beta && phisTyped X tb.phis e.pred && decide (tb'.phis.map (·.dst)).Nodup &&
      corrLe X ent.corr (e.view.enter (phiIns tb.phis e.pred) (phiIns tb'.phis src))
  | _, _, _ => false

/-- The witness, checked: the same name, parameters and entry block (an input entry with no phi), `hPre f`, the entry block
    listed standing for itself with no image changed, and every listed block's run and edges checked. -/
def checkPair (kb : KB) (f f' : HFunc) (W : Witness) : Bool :=
  let X := Ctx.of f f'
  let Wm := NatMap.ofList W
  f'.name == f.name && decide (f'.params = f.params) &&
    (match f.blocks.head?, f'.blocks.head? with
      | some e, some e' => e.id == e'.id && e.phis.isEmpty && decide (W.lookup e'.id = some ⟨e.id, []⟩)
      | _, _ => false) &&
    hPre f &&
    W.all fun (b', ent) => match X.B'.find? b' with
      | some blk' => match runBlock X (kb f' b') true Wm blk' ent.beta ent.corr with
        | .ok es => es.all (edgeOk X Wm b')
        | .error _ => false
      | none => false

/-! ## The inference (untrusted) -/

/-- The list of a view's images of the input's names, those that are their own dropped. -/
def View.toCorr (X : Ctx) (v : View) : Corr :=
  (Corr.ofImg (v.keys.filter X.isId) v.im).filter fun p => !decide (p.2 = [.var p.1])

/-- The images both have, for each name either lists. -/
def Corr.meet (X : Ctx) (a b : Corr) : Corr :=
  let ia := Img.ofMap (NatMap.ofList a)
  let ib := Img.ofMap (NatMap.ofList b)
  View.toCorr X ⟨fun k => (ia k).filter fun y => opIn y (ib k), a.map (·.1) ++ b.map (·.1)⟩

/-- The entries of a map, by increasing key bits from the least significant (a canonical order). -/
def mapEntries {α : Type} : NatMap α → List (Nat × α)
  | .empty => []
  | .node h z o =>
    (h.toList.map (0, ·)) ++ ((mapEntries z).filterMap fun (k, a) => if k = 0 then none else some (2 * k, a)) ++
      (mapEntries o).map fun (k, a) => (2 * k + 1, a)

/-- The list in a canonical order, each name once: rounds of the inference that give the same images give the same list. -/
def Corr.canon (c : Corr) : Corr := mapEntries (NatMap.ofList c)

/-- The output's predecessors of each block, by its terminators. -/
def predsOf (f' : HFunc) : NatMap (List Nat) :=
  f'.blocks.foldl (fun m b => b.term.succs.foldl (fun m d => m.insert d (b.id :: (m.find? d).getD [])) m) .empty

/-- The state of the inference: the witness's entry of each block reached, and the edges of each block's last run. -/
abbrev IState := NatMap Entry × NatMap (List Edge)

/-- One round, in the order of `f'`'s blocks: a block's entry is the entry block's identity, or, from the last edges of its
    predecessors into it, the first edge's input block and the intersection of their images; a block with an entry is run (not
    strictly) for its edges.  Whether an entry changed. -/
def round (X : Ctx) (kb : KB) (f' : HFunc) (preds : NatMap (List Nat)) (entry : Nat) (S : IState) : IState × Bool :=
  f'.blocks.foldl (fun ((st, out), changed) blk' =>
    let ins : List (Nat × Edge) := (dedup ((preds.find? blk'.id).getD [])).flatMap fun p =>
      (((out.find? p).getD []).filter (·.dst == blk'.id)).map (p, ·)
    let ent? : Option Entry :=
      if blk'.id == entry then some ⟨entry, []⟩
      else match ins with
        | [] => none
        | (src, e) :: rest =>
          some ⟨e.beta, Corr.canon (rest.foldl (fun (acc : Corr) (p : Nat × Edge) =>
            Corr.meet X acc ((edgeView X p.1 p.2).toCorr X)) ((edgeView X src e).toCorr X))⟩
    match ent? with
    | none => ((st, out), changed)
    | some ent =>
      let es := match runBlock X (kb f' blk'.id) false st blk' ent.beta ent.corr with
        | .ok es => es
        | .error _ => []
      ((st.insert blk'.id ent, out.insert blk'.id es), changed || !decide (st.find? blk'.id = some ent))) (S, false)

/-- The images the state lists, over the blocks of `f'`: the work of a round. -/
def IState.size (f' : HFunc) (S : IState) : Nat :=
  f'.blocks.foldl (fun n b => n + ((S.1.find? b.id).map (·.corr.length)).getD 0) 0

/-- The bounds of the inference: at most `inferRounds` rounds, and at most `inferWork` images listed, summed over the rounds
    (each round's cost grows with them).  The corpus' largest converging step needs 12 rounds and ... images (`scripts/HopCount.lean`). -/
def inferRounds : Nat := 64
def inferWork : Nat := 2000000

/-- Rounds until no entry changes: the state and the rounds and work it took, or `none` if it did not converge within the
    bounds. -/
def iterate (X : Ctx) (kb : KB) (f' : HFunc) (preds : NatMap (List Nat)) (entry : Nat) :
    Nat → Nat → Nat → IState → Option (IState × Nat × Nat)
  | 0, _, _, _ => none
  | n + 1, r, work, S =>
    let (S', changed) := round X kb f' preds entry S
    let w := work + S'.size f'
    if !changed then some (S', r + 1, w)
    else if w > inferWork then none
    else iterate X kb f' preds entry n (r + 1) w S'

/-- The witness, with the rounds and work it took: from the entry, rounds until no entry changes, the blocks reached in the order
    of `f'`; `none` if it does not converge within the bounds. -/
def inferStats (kb : KB) (f f' : HFunc) : Option (Witness × Nat × Nat) :=
  match f'.blocks.head? with
  | none => some ([], 0, 0)
  | some e' =>
    let X := Ctx.of f f'
    (iterate X kb f' (predsOf f') e'.id inferRounds 0 0 (.empty, .empty)).map fun ((st, _), r, w) =>
      (f'.blocks.filterMap fun b => (st.find? b.id).map (b.id, ·), r, w)

/-- The witness, if the inference converges within its bounds. -/
def infer (kb : KB) (f f' : HFunc) : Option Witness := (inferStats kb f f').map (·.1)

/-- The check of a function pair: the witness inferred, then checked; refused if the inference does not converge within its
    bounds. -/
def checkFunc (kb : KB) (f f' : HFunc) : Bool :=
  match infer kb f f' with
  | some W => checkPair kb f f' W
  | none => false

/-! ## Why a pair is refused (a diagnostic) -/

/-- Why `checkPair` refuses: the first reason, with the block or edge. -/
def whyPair (kb : KB) (f f' : HFunc) (W : Witness) : Option String :=
  let X := Ctx.of f f'
  let Wm := NatMap.ofList W
  if f'.name != f.name then some "the names differ"
  else if !decide (f'.params = f.params) then some "the parameters differ"
  else match f.blocks.head?, f'.blocks.head? with
    | some e, some e' =>
      if e.id != e'.id then some s!"the entry blocks differ: block{e.id}, block{e'.id}"
      else if !e.phis.isEmpty then some "the input's entry block has phis"
      else if !decide (W.lookup e'.id = some ⟨e.id, []⟩) then some "the witness's entry is not the identity"
      else if !hPre f then some s!"hPre: {(hWhy f).map (·.1)}"
      else W.findSome? fun (b', ent) => match X.B'.find? b' with
        | none => some s!"block{b'} is not a block of the output"
        | some blk' => match runBlock X (kb f' b') true Wm blk' ent.beta ent.corr with
          | .error r => some s!"block{b'} (for block{ent.beta}): {r}"
          | .ok es => (es.find? fun e => !edgeOk X Wm b' e).map fun e =>
            match Wm.find? e.dst with
            | none => s!"edge block{b'} -> block{e.dst}: the target is not live in the witness"
            | some _ =>
              s!"edge block{b'} -> block{e.dst} (input block{e.pred} -> block{e.beta}): the images do not include the target's"
    | _, _ => some "no blocks"

/-- Why `checkFunc` refuses. -/
def whyFunc (kb : KB) (f f' : HFunc) : Option String :=
  match infer kb f f' with
  | some W => whyPair kb f f' W
  | none => some s!"the inference did not converge within {inferRounds} rounds and {inferWork} images listed"

end Fe.Sonatina.Cfg.Hop
