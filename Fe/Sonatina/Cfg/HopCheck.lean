import Fe.Sonatina.Cfg.HopData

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

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg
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

/-- Same as `checkPair`, taking a precomputed per-function knowledge callback `kbF : Nat → BlockKb`. -/
def checkPairWith (kbF : Nat → BlockKb) (f f' : HFunc) (W : Witness) : Bool :=
  let X := Ctx.of f f'
  let Wm := NatMap.ofList W
  f'.name == f.name && decide (f'.params = f.params) &&
    (match f.blocks.head?, f'.blocks.head? with
      | some e, some e' => e.id == e'.id && e.phis.isEmpty && decide (W.lookup e'.id = some ⟨e.id, []⟩)
      | _, _ => false) &&
    hPre f &&
    W.all fun (b', ent) => match X.B'.find? b' with
      | some blk' => match runBlock X (kbF b') true Wm blk' ent.beta ent.corr with
        | .ok es => es.all (edgeOk X Wm b')
        | .error _ => false
      | none => false

theorem checkPairWith_eq (kb : KB) (f f' : HFunc) (W : Witness) :
    checkPairWith (kb f') f f' W = checkPair kb f f' W := rfl

/-- Same as `checkPair`, verifying an explicit dominator tree `T` via `hPreWith f.skel T`
    instead of computing `f.dom` in the kernel. -/
def checkPairWithDom (kb : KB) (T : Steps.DomTree) (f f' : HFunc) (W : Witness) : Bool :=
  let X := Ctx.of f f'
  let Wm := NatMap.ofList W
  f'.name == f.name && decide (f'.params = f.params) &&
    (match f.blocks.head?, f'.blocks.head? with
      | some e, some e' => e.id == e'.id && e.phis.isEmpty && decide (W.lookup e'.id = some ⟨e.id, []⟩)
      | _, _ => false) &&
    hPreWith f.skel T &&
    W.all fun (b', ent) => match X.B'.find? b' with
      | some blk' => match runBlock X (kb f' b') true Wm blk' ent.beta ent.corr with
        | .ok es => es.all (edgeOk X Wm b')
        | .error _ => false
      | none => false

/-- Same as `checkPairWithDom`, taking a precomputed per-function knowledge callback `kbF`. -/
def checkPairWithDomF (kbF : Nat → BlockKb) (T : Steps.DomTree) (f f' : HFunc) (W : Witness) : Bool :=
  let X := Ctx.of f f'
  let Wm := NatMap.ofList W
  f'.name == f.name && decide (f'.params = f.params) &&
    (match f.blocks.head?, f'.blocks.head? with
      | some e, some e' => e.id == e'.id && e.phis.isEmpty && decide (W.lookup e'.id = some ⟨e.id, []⟩)
      | _, _ => false) &&
    hPreWith f.skel T &&
    W.all fun (b', ent) => match X.B'.find? b' with
      | some blk' => match runBlock X (kbF b') true Wm blk' ent.beta ent.corr with
        | .ok es => es.all (edgeOk X Wm b')
        | .error _ => false
      | none => false

/-- `checkPairWithDomF` agrees with `checkPairWithDom` when `kbF = kb f'`. -/
theorem checkPairWithDomF_eq (kb : KB) (T : Steps.DomTree) (f f' : HFunc) (W : Witness) :
    checkPairWithDomF (kb f') T f f' W = checkPairWithDom kb T f f' W := rfl

/-! ## The inference (untrusted) -/

/-- The list of a view's images of the input's names, those that are their own dropped. -/
def View.toCorr (X : Ctx) (v : View) : Corr :=
  (Corr.ofImg (v.keys.filter X.isId) v.im).filter fun p => !decide (p.2 = [.var p.1])

/-- The images both have, for each name either lists. -/
def Corr.meet (X : Ctx) (a b : Corr) : Corr :=
  let ia := Img.ofMap (NatMap.ofList a)
  let ib := Img.ofMap (NatMap.ofList b)
  View.toCorr X ⟨fun k => (ia k).filter fun y => opIn y (ib k), a.map (·.1) ++ b.map (·.1)⟩

/-- Linear-time accumulator for `mapEntries`, collecting `(base, a)` entries in increasing bit order. -/
private def mapEntriesAux {α : Type} (bit base : Nat) (inZero : Bool) : NatMap α → List (Nat × α) → List (Nat × α)
  | .empty, acc => acc
  | .node h c0 c1 c2 c3, acc =>
    let bit' := bit * 4
    let acc := mapEntriesAux bit' (base + bit * 3) false c3 acc
    let acc := mapEntriesAux bit' (base + bit * 2) false c2 acc
    let acc := mapEntriesAux bit' (base + bit) false c1 acc
    let acc := mapEntriesAux bit' base true c0 acc
    match h with
    | some a => if inZero && base == 0 then acc else (base, a) :: acc
    | none => acc

/-- The entries of a map, by increasing key bits from the least significant (a canonical order). -/
def mapEntries {α : Type} (m : NatMap α) : List (Nat × α) := mapEntriesAux 1 0 false m []

/-- The list in a canonical order, each name once: rounds of the inference that give the same images give the same list. -/
def Corr.canon (c : Corr) : Corr := mapEntries (NatMap.ofList c)

/-- The output's predecessors of each block, by its terminators. -/
def predsOf (f' : HFunc) : NatMap (List Nat) :=
  f'.blocks.foldl (fun m b => b.term.succs.foldl (fun m d =>
    let ps := (m.find? d).getD []
    if ps.head? == some b.id then m else m.insert d (b.id :: ps)) m) .empty

/-- Iterative reverse postorder of reachable blocks of `f'` from its entry block. -/
private def rpoOrder (f' : HFunc) (B' : NatMap HBlock) : List Nat :=
  let rec go : Nat → List (Nat × List Nat) → NatMap Unit → List Nat → List Nat
    | 0, _, _, post => post
    | _, [], _, post => post
    | fuel + 1, (b, []) :: stk, vis, post => go fuel stk vis (b :: post)
    | fuel + 1, (b, s :: ss) :: stk, vis, post =>
      if (vis.find? s).isSome then go fuel ((b, ss) :: stk) vis post
      else
        let succs := match B'.find? s with | some blk => blk.term.succs | none => []
        go fuel ((s, succs) :: (b, ss) :: stk) (vis.insert s ()) post
  match f'.blocks.head? with
  | none => []
  | some e =>
    let n := f'.blocks.length
    let fuel := n * 8 + f'.blocks.foldl (fun a b => a + b.term.succs.length) 0 + 4
    go fuel [(e.id, e.term.succs)] (NatMap.empty.insert e.id ()) []

/-- The state of the inference: the witness's entry of each block reached, and the edges of each block's last run. -/
abbrev IState := NatMap Entry × NatMap (List Edge)

/-- One round, in the order of `f'`'s blocks: a block's entry is the entry block's identity, or, from the last edges of its
    predecessors into it, the first edge's input block and the intersection of their images; a block with an entry is run (not
    strictly) for its edges.  Whether an entry changed. -/
def round (X : Ctx) (kb : KB) (f' : HFunc) (preds : NatMap (List Nat)) (entry : Nat) (S : IState) : IState × Bool :=
  let kbF := kb f'
  f'.blocks.foldl (fun ((st, out), changed) blk' =>
    let ins : List (Nat × Edge) := ((preds.find? blk'.id).getD []).flatMap fun p =>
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
      let es := match runBlock X (kbF blk'.id) false st blk' ent.beta ent.corr with
        | .ok es => es
        | .error _ => []
      ((st.insert blk'.id ent, out.insert blk'.id es), changed || !decide (st.find? blk'.id = some ent))) (S, false)

/-- Canonical `NatMap` constructor that collapses empty subtrees to `.empty`. -/
private def mkNode {α : Type} : Option α → NatMap α → NatMap α → NatMap α → NatMap α → NatMap α
  | none, .empty, .empty, .empty, .empty => .empty
  | h, c0, c1, c2, c3 => .node h c0 c1 c2 c3

/-- Erase key `k` from a `NatMap`, collapsing empty subtrees so equal maps are structurally equal. -/
private def mEraseAux {α : Type} : Nat → NatMap α → Nat → NatMap α
  | _, .empty, _ => .empty
  | _, .node _ c0 c1 c2 c3, 0 => mkNode none c0 c1 c2 c3
  | 0, t, _ + 1 => t
  | fuel + 1, .node h c0 c1 c2 c3, k@(_ + 1) =>
    match Nat.mod k 4 with
    | 0 => mkNode h (mEraseAux fuel c0 (Nat.div k 4)) c1 c2 c3
    | 1 => mkNode h c0 (mEraseAux fuel c1 (Nat.div k 4)) c2 c3
    | 2 => mkNode h c0 c1 (mEraseAux fuel c2 (Nat.div k 4)) c3
    | _ => mkNode h c0 c1 c2 (mEraseAux fuel c3 (Nat.div k 4))

/-- Erase key `k` from a `NatMap`. -/
private def mErase {α : Type} (t : NatMap α) (k : Nat) : NatMap α := mEraseAux k t k

/-- Finite map representation of a correspondence during untrusted witness inference:
    absent keys map to `[.var k]`; stored entries satisfy `X.isId k` and `l ≠ [.var k]`. -/
private abbrev MCorr := NatMap (List Operand)

/-- Structural equality of canonical `MCorr` maps. -/
private def mBeq : MCorr → MCorr → Bool
  | .empty, .empty => true
  | .node ha a0 a1 a2 a3, .node hb b0 b1 b2 b3 =>
    decide (ha = hb) && mBeq a0 b0 && mBeq a1 b1 && mBeq a2 b2 && mBeq a3 b3
  | _, _ => false

/-- Number of non-identity entries in `m`. -/
private def mSize : MCorr → Nat
  | .empty => 0
  | .node h c0 c1 c2 c3 => (if h.isSome then 1 else 0) + mSize c0 + mSize c1 + mSize c2 + mSize c3

/-- Set `k ↦ l` in `m`, maintaining the canonical non-identity invariant. -/
private def mSet (X : Ctx) (m : MCorr) (k : Nat) (l : List Operand) : MCorr :=
  if !X.isId k then m
  else if decide (l = [.var k]) then mErase m k
  else m.insert k l

/-- Filter-map all entries of `m` with their decoded keys in a single O(|m|) pass. -/
private def mFilterMap (f : Nat → List Operand → Option (List Operand)) (bit base : Nat) : MCorr → MCorr
  | .empty => .empty
  | .node h c0 c1 c2 c3 =>
    let bit' := bit * 4
    mkNode (h.bind (f base))
      (mFilterMap f bit' base c0)
      (mFilterMap f bit' (base + bit) c1)
      (mFilterMap f bit' (base + bit * 2) c2)
      (mFilterMap f bit' (base + bit * 3) c3)

/-- Meet a single `MCorr` against the identity map (empty `MCorr`). -/
private def mMeetEmpty (bit base : Nat) : MCorr → MCorr
  | .empty => .empty
  | .node h c0 c1 c2 c3 =>
    let h' := match h with
      | none => none
      | some [] => some []
      | some [.var v] => if v == base then none else some []
      | some l => if opIn (.var base) l then none else some []
    let bit' := bit * 4
    mkNode h'
      (mMeetEmpty bit' base c0)
      (mMeetEmpty bit' (base + bit) c1)
      (mMeetEmpty bit' (base + bit * 2) c2)
      (mMeetEmpty bit' (base + bit * 3) c3)

/-- Direct O(|a| + |b|) intersection of two canonical `MCorr` maps. -/
private def mMeetAux (bit base : Nat) : MCorr → MCorr → MCorr
  | .empty, b => mMeetEmpty bit base b
  | a, .empty => mMeetEmpty bit base a
  | .node ha a0 a1 a2 a3, .node hb b0 b1 b2 b3 =>
    let h' := match ha, hb with
      | none, none => none
      | some [], _ | _, some [] => some []
      | some [a], some [b] =>
        if a == b then (if decide (a = .var base) then none else some [a]) else some []
      | some la, some lb =>
        let lc := la.filter fun y => opIn y lb
        if decide (lc = [.var base]) then none else some lc
      | some [.var v], none | none, some [.var v] =>
        if v == base then none else some []
      | some la, none => if opIn (.var base) la then none else some []
      | none, some lb => if opIn (.var base) lb then none else some []
    let bit' := bit * 4
    mkNode h'
      (mMeetAux bit' base a0 b0)
      (mMeetAux bit' (base + bit) a1 b1)
      (mMeetAux bit' (base + bit * 2) a2 b2)
      (mMeetAux bit' (base + bit * 3) a3 b3)

/-- Direct `MCorr` intersection without list round-tripping or canonicalization. -/
private def mMeet (a b : MCorr) : MCorr := mMeetAux 1 0 a b

/-- Filter an image list `l` removing variables matching `drop`, with fast paths for `[]` and `[x]`. -/
private def keepByFast (drop : Nat → Bool) (k : Nat) : List Operand → Option (List Operand)
  | [] => some []
  | [.var v] => if drop v then some [] else if v == k then none else some [.var v]
  | [.imm b n] => some [.imm b n]
  | l =>
    let l' := keepBy drop l
    if decide (l' = [.var k]) then none else some l'

/-- Fused `mDrop X ps pds (mSame seen m)` in a single O(|m|) traversal of `m`. -/
private def mSameDrop (X : Ctx) (seen : NatMap Unit) (ps : NatMap Unit) (pds : List Nat) (m : MCorr) : MCorr :=
  let hasSeen := match seen with | .empty => false | _ => true
  let hasPool := !pds.isEmpty
  if !hasSeen && !hasPool then m
  else
    let m1 :=
      if hasSeen && hasPool then
        mFilterMap (fun k l =>
          if inSet seen k then none
          else keepByFast (fun v => inSet seen v || inSet ps v) k l) 1 0 m
      else if hasSeen then
        mFilterMap (fun k l =>
          if inSet seen k then none
          else keepByFast (inSet seen) k l) 1 0 m
      else
        mFilterMap (fun k l => keepByFast (inSet ps) k l) 1 0 m
    if !hasPool then m1
    else pds.foldl (fun acc p => if X.isId p && (m1.find? p).isNone then acc.insert p [] else acc) m1

/-- Apply `Img.enter ins outs` directly to a canonical `MCorr` (O(1) no-op when both are empty),
    indexing `outs` by incoming variable so `enterL` is O(|base|) instead of O(|base| × |outs|). -/
private def mEnter (X : Ctx) (ins outs : List (Nat × Operand)) (m : MCorr) : MCorr :=
  if ins.isEmpty && outs.isEmpty then m
  else
    let outSet := setOf (outs.map (·.1))
    let inSet' := setOf (ins.map (·.1))
    let (outsByVar, outsByImm) := outs.foldr (fun (d, o) (vm, im) =>
      match o with
      | .var v => (vm.insert v (d :: (vm.find? v).getD []), im)
      | .imm .. => (vm, (d, o) :: im)) ((.empty : NatMap (List Nat)), ([] : List (Nat × Operand)))
    let enterL (base : List Operand) : List Operand :=
      if outs.isEmpty then base
      else
        let kept := keepBy (inSet outSet) base
        let fromVars := base.flatMap fun o => match o with
          | .var v => ((outsByVar.find? v).getD []).map Operand.var
          | .imm .. => []
        let fromImms := if outsByImm.isEmpty then [] else
          (outsByImm.filter fun p => opIn p.2 base).map fun p => .var p.1
        kept ++ fromVars ++ fromImms
    let m1 := if outs.isEmpty then m else mFilterMap (fun k l =>
      if inSet inSet' k then none
      else
        let l' := enterL l
        if decide (l' = [.var k]) then none else some l') 1 0 m
    let m2 := outs.foldl (fun acc (d, o) =>
      let acc := if !inSet inSet' d && (m.find? d).isNone then mSet X acc d (enterL [.var d]) else acc
      match o with
      | .var v => if !inSet inSet' v && (m.find? v).isNone then mSet X acc v (enterL [.var v]) else acc
      | .imm _ _ => acc) m1
    let im0 := Img.ofMap m
    ins.foldr (fun (k, o) acc => mSet X acc k (enterL (im0.op o))) m2

/-- Inference-only entry storing `beta`, a canonical `MCorr`, and its cached entry count `sz`. -/
private structure MEntry where
  beta : Nat
  corr : MCorr
  sz : Nat

/-- Structural equality of `MEntry`. -/
private def MEntry.beq (a b : MEntry) : Bool := a.beta == b.beta && a.sz == b.sz && mBeq a.corr b.corr

/-- Inference-only edge carrying a canonical `MCorr` instead of a closure-based `View`. -/
private structure MEdge where
  dst : Nat
  beta : Nat
  pred : Nat
  corr : MCorr

/-- Inference-only `betaOf` reading from `NatMap MEntry`. -/
private def betaOfM (X : Ctx) (W : NatMap MEntry) (d' t : Nat) : Nat :=
  match W.find? d' with
  | some e => e.beta
  | none => if (X.B.find? d').isSome then d' else t

/-- Inference-only `hopStmt` updating `MCorr` directly. -/
private def hopStmtM (X : Ctx) (m : MCorr) (pool : List HStmt) (s : HStmt) : Option MCorr :=
  let im := Img.ofMap m
  match pool.filterMap fun s' =>
      if decide (s'.dsts.map (·.2) = s.dsts.map (·.2)) && matchInst im s.inst s'.inst then some (s'.dsts.map (·.1))
      else none with
  | [] => none
  | hs => some (((s.dsts.map (·.1)).zip ((List.range s.dsts.length).map (hitImgs hs))).foldl
      (fun m p => mSet X m p.1 p.2) m)

/-- Inference-only `hopBody` updating `MCorr` directly. -/
private def hopBodyM (X : Ctx) (pool : List HStmt) : MCorr → List HStmt → Except String MCorr
  | m, [] => .ok m
  | m, s :: ss => match hopStmtM X m pool s with
    | some m' => hopBodyM X pool m' ss
    | none => .error s!"no copy computes {s.dsts.map (·.1)}"

/-- Inference-only `hopRun` threading `MCorr` directly. -/
private def hopRunM (X : Ctx) (pool : List HStmt) (kn : Operand → Option Fact) (target : Nat) :
    Nat → Nat → Nat → MCorr → Except String (Nat × MCorr)
  | 0, _, _, _ => .error "the hops do not end"
  | fuel + 1, prev, h, m =>
    match X.B.find? h with
    | none => .error s!"block{h} is not a block of the input"
    | some hb =>
      if !phisTyped X hb.phis prev then .error s!"the phis of block{h} are not typed on the edge from block{prev}"
      else match hopBodyM X pool (mEnter X (phiIns hb.phis prev) [] m) hb.body with
        | .error e => .error s!"block{h}: {e}"
        | .ok m' => match decideTerm (Img.ofMap m') kn hb.term with
          | none => .error s!"the branch of block{h} is not decided"
          | some next => if next == target then .ok (h, m') else hopRunM X pool kn target fuel h next m'

/-- Inference-only `mergeHop` threading `MCorr` directly. -/
private def mergeHopM (X : Ctx) (pool : List HStmt) (beta : Nat) (t t' : HTerm) (m : MCorr) :
    Except String (HTerm × Nat × MCorr) :=
  match t, t' with
  | .base (.jump _), .base (.jump _) => .ok (t, beta, m)
  | .base (.jump h), _ => match X.B.find? h with
    | none => .error s!"block{h} is not a block of the input"
    | some hb =>
      if !phisTyped X hb.phis beta then .error s!"the phis of block{h} are not typed on the edge from block{beta}"
      else match hopBodyM X pool (mEnter X (phiIns hb.phis beta) [] m) hb.body with
        | .error e => .error s!"merged block{h}: {e}"
        | .ok m' => .ok (hb.term, h, m')
  | _, _ => .ok (t, beta, m)

/-- Inference-only `slotEdges` threading `MCorr` directly. -/
private def slotEdgesM (X : Ctx) (kb : BlockKb) (W : NatMap MEntry) (pool : List HStmt) (t' : HTerm) (fpred : Nat)
    (m : MCorr) (slots : List (Nat × Nat)) : List Nat → Except String (List MEdge)
  | [] => .ok []
  | i :: is => match slots[i]? with
    | none => .error s!"slot {i} is missing"
    | some (d', t) =>
      let bd := betaOfM X W d' t
      let rest := slotEdgesM X kb W pool t' fpred m slots is
      if bd == t then (rest.map fun es => ⟨d', bd, fpred, m⟩ :: es)
      else match hopRunM X pool (kb pool t' i) bd X.fuel fpred t m with
        | .error e => .error s!"slot {i} to block{d'}: {e}"
        | .ok (last, m') => rest.map fun es => ⟨d', bd, last, m'⟩ :: es

/-- Inference-only `runBlock` (non-strict) threading `MCorr` directly. -/
private def runBlockM (X : Ctx) (kb : BlockKb) (W : NatMap MEntry) (b' : HBlock) (beta : Nat) (m₀ : MCorr) :
    Except String (List MEdge) :=
  match X.B.find? beta with
  | none => .error s!"block{beta} is not a block of the input"
  | some blk =>
    let same := b'.id == beta
    let pre := if same then blk.body.length else 0
    let pool := b'.body.drop pre
    match (if same then walkSame false (Img.ofMap m₀) .empty blk.body (b'.body.take pre) else .ok .empty) with
    | .error e => .error e
    | .ok seen =>
      let pds := poolDsts pool
      let ps := if pds.isEmpty then .empty else setOf pds
      let m₂ := mSameDrop X seen ps pds m₀
      match (if same then .ok m₂ else hopBodyM X pool m₂ blk.body) with
      | .error e => .error e
      | .ok m₃ =>
        match mergeHopM X pool beta blk.term b'.term m₃ with
        | .error e => .error e
        | .ok (t, fpred, m₄) =>
          match termSlots false (Img.ofMap m₄) t b'.term with
          | none => .error "the terminators differ"
          | some slots => slotEdgesM X kb W pool b'.term fpred m₄ slots (liveIdx b'.term slots.length)

/-- Inference-only `edgeView` applying `mEnter` directly to `MEdge.corr`. -/
private def edgeCorrM (X : Ctx) (src : Nat) (e : MEdge) : MCorr :=
  match X.B'.find? e.dst, X.B.find? e.beta with
  | some tb', some tb => mEnter X (phiIns tb.phis e.pred) (phiIns tb'.phis src) e.corr
  | _, _ => e.corr

/-- Inference state using `MEntry` and `MEdge` (canonical `MCorr` maps throughout). -/
private abbrev MState := NatMap MEntry × NatMap (List MEdge)

/-- The bounds of the inference: at most `inferRounds` rounds, and at most `inferWork` images listed, summed over the rounds
    (each round's cost grows with them).  The corpus' largest converging step needs 12 rounds and ... images (`scripts/HopCount.lean`). -/
def inferRounds : Nat := 64
def inferWork : Nat := 2000000

/-- Total non-identity correspondence entries across all live blocks of `f'`. -/
private def MState.size (f' : HFunc) (S : MState) : Nat :=
  f'.blocks.foldl (fun n b => n + ((S.1.find? b.id).map (·.sz)).getD 0) 0

/-- One dirty-filtered RPO round over canonical `MCorr` maps reusing `kbF`, separating forward
    successors (`curDirty`) from back-edge successors (`nextDirty`) via `seen`.  When `allOld`
    holds (no cloned blocks in `f'`, so `betaOfM` does not depend on `st`), a failing live block
    cannot recover under monotone intersection and aborts immediately with `.error (some st', msg)`.
    Also tracks `finSize` (finalized entries in this round) to abort immediately once
    `changed && hasNext && work + finSize > inferWork`. -/
private def roundDirtyM (X : Ctx) (kbF : Nat → BlockKb) (allOld : Bool) (order : List Nat)
    (preds : NatMap (List Nat)) (entry : Nat) (work : Nat) (dirty : NatMap Unit) (S : MState) :
    Except (Option (NatMap MEntry) × String) (MState × NatMap Unit × Bool × Bool × Nat) :=
  let rec go : List Nat → MState → NatMap Unit → NatMap Unit → NatMap Unit → Bool → Bool → Nat →
      Except (Option (NatMap MEntry) × String) (MState × NatMap Unit × Bool × Bool × Nat)
    | [], S, _, nd, _, ch, hn, finSize => .ok (S, nd, ch, hn, finSize)
    | bid :: rest, (st, out), curDirty, nextDirty, seen, changed, hasNext, finSize =>
      let seen' := seen.insert bid ()
      if (curDirty.find? bid).isNone then
        let finSize' := finSize + ((st.find? bid).map (·.sz)).getD 0
        if changed && hasNext && work + finSize' > inferWork then
          .error (none, s!"the inference did not converge within {inferRounds} rounds and {inferWork} images listed")
        else
          go rest (st, out) curDirty nextDirty seen' changed hasNext finSize'
      else match X.B'.find? bid with
        | none => go rest (st, out) curDirty nextDirty seen' changed hasNext finSize
        | some blk' =>
          let ins : List (Nat × MEdge) := ((preds.find? bid).getD []).flatMap fun p =>
            (((out.find? p).getD []).filter (·.dst == bid)).map (p, ·)
          let ent? : Option MEntry :=
            if bid == entry then some ⟨entry, .empty, 0⟩
            else match ins with
              | [] => none
              | (src, e) :: r =>
                let c := r.foldl (fun (acc : MCorr) (p : Nat × MEdge) =>
                  mMeet acc (edgeCorrM X p.1 p.2)) (edgeCorrM X src e)
                some ⟨e.beta, c, mSize c⟩
          match ent? with
          | none => go rest (st, out) curDirty nextDirty seen' changed hasNext finSize
          | some ent =>
            let prev := st.find? bid
            let entChanged := match prev with
              | some pe => !MEntry.beq pe ent
              | none => true
            let finSize' := finSize + ent.sz
            if !entChanged && (dirty.find? bid).isNone then
              if changed && hasNext && work + finSize' > inferWork then
                .error (none, s!"the inference did not converge within {inferRounds} rounds and {inferWork} images listed")
              else
                go rest (st, out) curDirty nextDirty seen' changed hasNext finSize'
            else
              let ch' := changed || entChanged
              match runBlockM X (kbF bid) st blk' ent.beta ent.corr with
              | .error e =>
                if allOld then .error (some (st.insert bid ent), s!"block{bid} (for block{ent.beta}): {e}")
                else
                  let addDirty (cd nd : NatMap Unit) (hn : Bool) (s : Nat) :=
                    if (seen'.find? s).isSome then (cd, nd.insert s (), true)
                    else (cd.insert s (), nd, hn)
                  let (cd, nd, hn) := if entChanged then
                    let (cd1, nd1, hn1) := blk'.term.succs.foldl (fun (cd, nd, hn) s => addDirty cd nd hn s) (curDirty, nextDirty, hasNext)
                    if prev.isNone && ent.beta != bid then
                      ((preds.find? bid).getD []).foldl (fun (cd, nd, hn) p => addDirty cd nd hn p) (cd1, nd1, hn1)
                    else (cd1, nd1, hn1)
                  else (curDirty, nextDirty, hasNext)
                  if ch' && hn && work + finSize' > inferWork then
                    .error (none, s!"the inference did not converge within {inferRounds} rounds and {inferWork} images listed")
                  else
                    go rest (st.insert bid ent, out.insert bid []) cd nd seen' ch' hn finSize'
              | .ok es =>
                let addDirty (cd nd : NatMap Unit) (hn : Bool) (s : Nat) :=
                  if (seen'.find? s).isSome then (cd, nd.insert s (), true)
                  else (cd.insert s (), nd, hn)
                let (cd, nd, hn) := if entChanged then
                  let (cd1, nd1, hn1) := blk'.term.succs.foldl (fun (cd, nd, hn) s => addDirty cd nd hn s) (curDirty, nextDirty, hasNext)
                  let (cd2, nd2, hn2) := es.foldl (fun (cd, nd, hn) e => addDirty cd nd hn e.dst) (cd1, nd1, hn1)
                  if prev.isNone && ent.beta != bid then
                    ((preds.find? bid).getD []).foldl (fun (cd, nd, hn) p => addDirty cd nd hn p) (cd2, nd2, hn2)
                  else (cd2, nd2, hn2)
                else (curDirty, nextDirty, hasNext)
                if ch' && hn && work + finSize' > inferWork then
                  .error (none, s!"the inference did not converge within {inferRounds} rounds and {inferWork} images listed")
                else
                  go rest (st.insert bid ent, out.insert bid es) cd nd seen' ch' hn finSize'
  go order S dirty .empty .empty false false 0

/-- The images the state lists, over the blocks of `f'`: the work of a round. -/
def IState.size (f' : HFunc) (S : IState) : Nat :=
  f'.blocks.foldl (fun n b => n + ((S.1.find? b.id).map (·.corr.length)).getD 0) 0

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

/-- Dirty-filtered RPO iteration over canonical `MCorr` maps reusing `kbF`. -/
private def iterateDirtyM (X : Ctx) (kbF : Nat → BlockKb) (allOld : Bool) (f' : HFunc) (order : List Nat)
    (preds : NatMap (List Nat)) (entry : Nat) :
    Nat → Nat → Nat → NatMap Unit → MState → Except (Option (NatMap MEntry) × String) (MState × Nat × Nat)
  | 0, _, _, _, _ => .error (none, s!"the inference did not converge within {inferRounds} rounds and {inferWork} images listed")
  | n + 1, r, work, dirty, S =>
    match roundDirtyM X kbF allOld order preds entry work dirty S with
    | .error err => .error err
    | .ok (S', nextDirty, changed, hasNext, finSize) =>
      let w := work + finSize
      if !changed || !hasNext then .ok (S', r + 1, w)
      else if w > inferWork then .error (none, s!"the inference did not converge within {inferRounds} rounds and {inferWork} images listed")
      else iterateDirtyM X kbF allOld f' order preds entry n (r + 1) w nextDirty S'

/-- Convert an inference state map to a `Witness` in the order of `f'.blocks`. -/
private def stateToWitness (f' : HFunc) (st : NatMap MEntry) : Witness :=
  f'.blocks.filterMap fun b => (st.find? b.id).map fun ent => (b.id, ⟨ent.beta, mapEntries ent.corr⟩)

/-- Witness inference reusing precomputed `kbF : Nat → BlockKb` and canonical `MCorr` maps, returning
    the witness and stats or an optional partial witness and refusal reason. -/
private def inferReasonWith (kbF : Nat → BlockKb) (f f' : HFunc) :
    Except (Option Witness × String) (Witness × Nat × Nat) :=
  match f'.blocks.head? with
  | none => .ok ([], 0, 0)
  | some e' =>
    let X := Ctx.of f f'
    let allOld := f'.blocks.all fun b => (X.B.find? b.id).isSome
    let order := rpoOrder f' X.B'
    let dirty0 := NatMap.empty.insert e'.id ()
    match iterateDirtyM X kbF allOld f' order (predsOf f') e'.id inferRounds 0 0 dirty0 (.empty, .empty) with
    | .ok ((st, _), r, w) => .ok (stateToWitness f' st, r, w)
    | .error (st?, e) => .error (st?.map (stateToWitness f'), e)

/-- Witness inference reusing precomputed `kbF : Nat → BlockKb` and canonical `MCorr` maps. -/
def inferStatsWith (kbF : Nat → BlockKb) (f f' : HFunc) : Option (Witness × Nat × Nat) :=
  (inferReasonWith kbF f f').toOption

/-- The witness, with the rounds and work it took: from the entry, rounds until no entry changes, the blocks reached in the order
    of `f'`; `none` if it does not converge within the bounds. -/
def inferStats (kb : KB) (f f' : HFunc) : Option (Witness × Nat × Nat) := inferStatsWith (kb f') f f'

/-- The witness, if the inference converges within its bounds. -/
def infer (kb : KB) (f f' : HFunc) : Option Witness := (inferStats kb f f').map (·.1)

/-- The check of a function pair: the witness inferred, then checked; refused if the inference does not converge within its
    bounds. -/
def checkFunc (kb : KB) (f f' : HFunc) : Bool :=
  match infer kb f f' with
  | some W => checkPair kb f f' W
  | none => false

/-- Same as `checkFunc`, reusing precomputed `kbF : Nat → BlockKb`. -/
def checkFuncWith (kbF : Nat → BlockKb) (f f' : HFunc) : Bool :=
  match (inferStatsWith kbF f f').map (·.1) with
  | some W => checkPairWith kbF f f' W
  | none => false

theorem checkFuncWith_eq (kb : KB) (f f' : HFunc) : checkFuncWith (kb f') f f' = checkFunc kb f f' := rfl

/-! ## Why a pair is refused (a diagnostic) -/

/-- Same as `whyPair`, reusing precomputed `kbF : Nat → BlockKb`. -/
def whyPairWith (kbF : Nat → BlockKb) (f f' : HFunc) (W : Witness) : Option String :=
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
        | some blk' => match runBlock X (kbF b') true Wm blk' ent.beta ent.corr with
          | .error r => some s!"block{b'} (for block{ent.beta}): {r}"
          | .ok es => (es.find? fun e => !edgeOk X Wm b' e).map fun e =>
            match Wm.find? e.dst with
            | none => s!"edge block{b'} -> block{e.dst}: the target is not live in the witness"
            | some _ =>
              s!"edge block{b'} -> block{e.dst} (input block{e.pred} -> block{e.beta}): the images do not include the target's"
    | _, _ => some "no blocks"

/-- Why `checkPair` refuses: the first reason, with the block or edge. -/
def whyPair (kb : KB) (f f' : HFunc) (W : Witness) : Option String := whyPairWith (kb f') f f' W

/-- Same as `whyFunc`, reusing precomputed `kbF : Nat → BlockKb`. -/
def whyFuncWith (kbF : Nat → BlockKb) (f f' : HFunc) : Option String :=
  match inferReasonWith kbF f f' with
  | .ok (W, _, _) => whyPairWith kbF f f' W
  | .error (some W, e) =>
    let X := Ctx.of f f'
    let Wm := NatMap.ofList W
    let strictErr := W.findSome? fun (b', ent) => match X.B'.find? b' with
      | none => none
      | some blk' => match runBlock X (kbF b') true Wm blk' ent.beta ent.corr with
        | .error r => some s!"block{b'} (for block{ent.beta}): {r}"
        | .ok _ => none
    some (strictErr.getD e)
  | .error (none, e) => some e

/-- Why `checkFunc` refuses. -/
def whyFunc (kb : KB) (f f' : HFunc) : Option String := whyFuncWith (kb f') f f'

end Fe.Sonatina.Cfg.Hop
