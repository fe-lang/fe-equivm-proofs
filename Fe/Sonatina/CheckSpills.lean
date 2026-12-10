import Fe.Sonatina.Check

/-!
# Lightweight spill-plan walker and `Check.checkSpills`

Pure executable definitions moved out of `Spill.lean` and `FrameSafe.lean` (`Sidecar.secNoSpills`,
`Sidecar.noSpills`, `WalkBlock`, `walkBlock`, `blockUses`, `irLiveIn`, `walkFunc`,
`CodeSection.spillPlan`, `Sidecar.spillPlan`, `Sidecar.plans`, `Check.checkSpills`, `Check.check`)
so that kernel-checked sidecar modules can import only `Fe.Sonatina.CheckSpills` without loading
`Mathlib`, `EVMLean`, or `H.Sem`.
-/

namespace Fe.Sonatina

open Ethereum Ethereum.EVM Check

/-- No memory spills in any function of section `name`. -/
def Sidecar.secNoSpills (s : Sidecar) (name : String) : Bool :=
  ((s.section? name).bind (·.lowering)).all (·.funcs.all (·.spills.isEmpty))

/-- No memory spills in any function of the sections the checker checks. -/
def Sidecar.noSpills (s : Sidecar) : Bool :=
  (Check.entries s).all fun (name, _) => s.secNoSpills name

/-! ## The walk -/

/-- What the walk knows of a block: the checker's context, the block's hints and places, its
    id, and the number of its statements. -/
structure WalkBlock where
  c : Check.Ctx
  hints : List BlockHint
  place : Nat → Option Nat
  b : Nat
  len : Nat

/-- The position of the IR's next event or call in the block, or the terminator's. -/
def WalkBlock.gap (k : WalkBlock) (p : Path) : Nat :=
  match p.events, p.calls with
  | ev :: _, _ => ev.pos
  | [], cs :: _ => cs.pos
  | [], [] => k.len

/-- Walk the bytes of a block from `p` for at most `fuel` steps, as `Check.run` does, but on
    every path and to the end of what matches: each reload found, its value and point, added to
    `acc`.  `slots` holds the words the path knows, each with its expression and the spilled
    value it holds, if known. -/
def walkBlock (code : ByteArray) (tree : PcTree (Operation × Option Nat × Nat))
    (k : WalkBlock) :
    Nat → Path → List (Nat × Expr × Option Nat) → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, acc => acc
  | fuel + 1, p, slots, acc =>
    if p.events.isEmpty && p.calls.isEmpty && (p.exit.selected.bind k.place) == some p.pc then acc
    else
    match opAt code tree p.pc with
    | none => acc
    | some (op, arg, next) =>
      let go (stack : List Expr) (events : List Event) (slots' := slots) (acc' := acc) :=
        walkBlock code tree k fuel { p with pc := next, stack, events } slots' acc'
      if op == .JUMPDEST then go p.stack p.events
      else if let some v := arg then go (.const v :: p.stack) p.events
      else if op == .PUSH0 then go (.const 0 :: p.stack) p.events
      else if op == .POP then
        match p.stack with
        | _ :: rest => go rest p.events
        | [] => acc
      else if let some n := dupN op then
        match p.stack[n - 1]? with
        | some e => go (e :: p.stack) p.events
        | none => acc
      else if let some n := swapN op then
        match p.stack[0]?, p.stack[n]? with
        | some a, some e => go ((p.stack.set 0 e).set n a) p.events
        | _, _ => acc
      else if pureOps.contains op then
        match δ op with
        | some n =>
          match mkOp op (p.stack.take n) with
          | some e =>
            if p.stack.length < n then acc else go (k.c.canon.intern e :: p.stack.drop n) p.events
          | none => acc
        | none => acc
      else if op == .MLOAD && (match p.stack with
          | .const w :: _ =>
            !(p.events.head?.any fun ev => ev.op == .MLOAD && ev.args == [.const w]) &&
              (slots.find? (·.1 == w)).isSome
          | _ => false) then
        -- A reload: the word's expression, and the value it holds at this point.
        match p.stack, p.stack.head?.bind fun e => match e with
            | .const w => slots.find? (·.1 == w)
            | _ => none with
        | _ :: rest, some (_, e, v) =>
          go (e :: rest) p.events slots (match v with
            | some v => (v, k.gap p) :: acc
            | none => acc)
        | _, _ => acc
      else if readOps.contains op || writeOps.contains op then
        match δ op, p.events with
        | some n, ev :: events =>
          if ev.op == op && p.stack.length ≥ n && p.stack.take n == ev.args then
            match ev.result, readOps.contains op with
            | some id, true => go (.atom id :: p.stack.drop n) events
            | none, false => go (p.stack.drop n) events (match op, ev.args with
              | .MSTORE, [.const w, e] => (w, e, ev.stores) :: slots
              | _, _ => slots)
            | _, _ => acc
          else acc
        | _, _ => acc
      else if haltOps.contains op then acc
      else if op == .JUMP then
        match p.stack with
        | .const t :: rest =>
          if !validJump code tree t then acc else
          match p.events, p.calls with
          | [], cs :: more =>
            match k.c.frame.callee cs.callee with
            | some ce =>
              if ce.offset == t && ce.returns && cs.args.length ≤ rest.length then
                match rest.drop cs.args.length with
                | .const r :: rest' =>
                  walkBlock code tree k fuel
                    ⟨r, cs.dsts.map .atom ++ rest', cs.events, p.exit, more, []⟩ slots acc
                | _ => acc
              else acc
            | none => acc
          | _, _ =>
            if p.events.isEmpty && p.calls.isEmpty && (p.exit.selected.bind k.place) == some t
            then acc
            else if k.hints.any (k.place ·.block == some t) then acc
            else walkBlock code tree k fuel { p with pc := t, stack := rest } slots acc
        | _ => acc
      else if op == .JUMPI then
        match p.stack with
        | .const _ :: cond :: rest =>
          match p.exit.way cond false with
          | some (.succ s) =>
            walkBlock code tree k fuel { p with pc := next, stack := rest, exit := .goto s }
              slots acc
          | some (.exit e) =>
            walkBlock code tree k fuel { p with pc := next, stack := rest, exit := e }
              slots acc
          | _ => acc
        | _ => acc
      else acc

/-- Values a block reads before it defines them, and those it defines, its phis among them. -/
def blockUses (b : Block) : List Nat × Steps.NatMap Unit :=
  let initD := b.phis.foldl (fun m φ => m.insert φ.dst ()) .empty
  let (u, d) := b.body.foldl (init := (([] : List Nat), initD)) fun (u, d) s =>
    let u' := s.inst.operands.foldl (fun acc o => match o.var? with
      | some v => if (d.find? v).isNone then v :: acc else acc
      | none => acc) u
    let d' := s.dsts.foldl (fun m x => m.insert x.1 ()) d
    (u', d')
  let u' := b.term.operands.foldl (fun acc o => match o.var? with
    | some v => if (d.find? v).isNone then v :: acc else acc
    | none => acc) u
  (u', d)

/-- The values live at the entry of each block of the machine IR, by rounds. -/
def irLiveIn (f : Func) : List (Nat × List Nat) :=
  let bmap : Steps.NatMap Block := .ofList (f.blocks.map fun b => (b.id, b))
  let revInfo := (f.blocks.map fun b => (b, blockUses b)).reverse
  let keys := f.blocks.map (·.id)
  let step := fun (L : Steps.NatMap (List Nat)) =>
    revInfo.foldl (fun (acc : Steps.NatMap (List Nat) × Bool) (b, (uses, defs)) =>
      let out := b.term.succs.flatMap fun s => match bmap.find? s with
        | some sb => ((acc.1.find? s).getD []).filter (fun v => !(sb.phis.any (·.dst == v))) ++
            sb.phis.filterMap fun phi => (phi.incoming.find? (·.2 == b.id)).bind (·.1.var?)
        | none => []
      let nxt := normSet (uses ++ out.filter fun v => (defs.find? v).isNone)
      if nxt == (acc.1.find? b.id).getD [] then acc else (acc.1.insert b.id nxt, true)) (L, false)
  let finalM := go step (f.blocks.length + 1) .empty
  keys.map fun k => (k, (finalM.find? k).getD [])
where
  go (step : Steps.NatMap (List Nat) → Steps.NatMap (List Nat) × Bool) :
      Nat → Steps.NatMap (List Nat) → Steps.NatMap (List Nat)
    | 0, L => L
    | n + 1, L => let (L', chg) := step L; if !chg then L else go step n L'

/-- The reloads the bytes make in function `hint` of the section, found by walking each block
    of its instrumented machine IR: each value and point. -/
def walkFunc (code : CodeSection) (tree : PcTree (Operation × Option Nat × Nat)) (low : Lowering) (entry : String) (hint : FuncHint)
    (words : List (Nat × Nat)) : List (Nat × Nat × Nat) := Id.run do
  let some f := low.machine.func? hint.name | return []
  let fi := f.instrument words
  let fr := frameOf low entry fi
  let pm := placeMapOf low hint.name
  let place := fun b => pm.find? b
  let live := irLiveIn fi
  let isRoot := hint.name == entry
  let entryId := (fi.blocks.head?.map (·.id)).getD 0
  fi.blocks.flatMap fun b =>
    let c := Ctx.ofBlock fi b code.symbols fr ⟨words, [], fun _ => [], entryId⟩
    match hint.blocks.find? (·.block == b.id), place b.id with
    | some h, some pc =>
      match c.entryStack h, c.segments [] 0 b.body, c.exitOf b.term with
      | some stack, some (events, calls), some exit =>
        let events := match low.entryFreePtr, isRoot && b.id == entryId with
          | some ptr, true =>
            { op := .MSTORE, args := [.const 0x40, .const ptr], result := none } :: events
          | _, _ => events
        let wb : WalkBlock := ⟨c, hint.blocks, place, b.id, b.body.length⟩
        let liveIn := ((live.lookup b.id).getD []).filter (words.lookup · |>.isSome)
        let slots := (liveIn ++ b.phis.map (·.dst)).filterMap fun v =>
          (words.lookup v).bind fun w => (c.expand v).map fun e => (w, e, some v)
        (walkBlock code.bytecode tree wb (2 * low.codeSize + 2)
          ⟨pc, stack, events, exit, calls, []⟩ slots []).map fun (v, k) => (v, b.id, k)
      | _, _, _ => []
    | _, _ => []

/-- The spill plan of a section, found by walking its bytes against its entry `entry`: for each
    function with memory spills, each spilled value, its word, and the points it is reloaded
    at. -/
def CodeSection.spillPlan (code : CodeSection) (entry : String) : SpillPlan :=
  match code.lowering with
  | none => []
  | some low =>
    let tree := codeTree code.bytecode
    low.funcs.filterMap fun hint =>
      if hint.spillWords.isEmpty then none else
        let reloads := walkFunc code tree low entry hint hint.spillWords
        some (hint.name, hint.spillWords.map fun (v, w) =>
          ⟨v, w, normPoints (reloads.filterMap fun (v', b, k) =>
            if v' == v then some (b, k) else none)⟩)
where
  normPoints (ps : List (Nat × Nat)) : List (Nat × Nat) := ps.eraseDups

/-- The spill plan of section `name` of the sidecar (`CodeSection.spillPlan`), empty if the
    sidecar's object has no such section. -/
def Sidecar.spillPlan (s : Sidecar) (name : String) : SpillPlan :=
  match s.section? name, (entries s).lookup name with
  | some code, some entry => code.spillPlan entry
  | _, _ => []

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by cases h
  | (x, y) :: l, h => by
    by_cases hx : a = x
    · subst hx
      simp only [List.lookup, BEq.rfl, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have : (a == x) = false := by simpa using hx
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- The plan of a section without memory spills is empty. -/
theorem spillPlan_eq_nil_of_sec {s : Sidecar} {name : String} (h : s.secNoSpills name = true) :
    s.spillPlan name = [] := by
  unfold Sidecar.spillPlan
  split
  · next code entry hcode hentry =>
    unfold CodeSection.spillPlan
    split
    · rfl
    · next low hlow =>
      simp only [Sidecar.secNoSpills, hcode, hlow, Option.bind_some, Option.all_some,
        List.all_eq_true, List.isEmpty_iff] at h
      apply List.filterMap_eq_nil_iff.mpr
      intro hint hmem
      simp [FuncHint.spillWords, h hint hmem]
  · rfl

/-- The plan of a sidecar without memory spills is empty. -/
theorem spillPlan_eq_nil {s : Sidecar} (h : s.noSpills = true) (name : String) :
    s.spillPlan name = [] := by
  unfold Sidecar.spillPlan
  split
  · next code entry hcode hentry =>
    have h' := spillPlan_eq_nil_of_sec (s := s) (name := name)
      (List.all_eq_true.mp h (name, entry) (mem_of_lookup hentry))
    unfold Sidecar.spillPlan at h'
    rw [hcode, hentry] at h'
    exact h'
  · rfl

/-! ## The checkers -/

/-- The spill plan of each section of the sidecar, computed once: a list the checker looks up, so
    that the kernel evaluates each walk once however often a plan is asked for. -/
def Sidecar.plans (s : Sidecar) : List (String × SpillPlan) :=
  (entries s).map fun p =>
    (p.1, match s.section? p.1 with
      | some code => code.spillPlan p.2
      | none => [])

theorem lookup_map_pair {α β γ : Type} [BEq α] [LawfulBEq α] (f : α → β → γ) (n : α) :
    ∀ l : List (α × β), (l.map fun p => (p.1, f p.1 p.2)).lookup n = (l.lookup n).map (f n)
  | [] => rfl
  | (a, b) :: l => by
    simp only [List.map_cons, List.lookup]
    by_cases h : n = a
    · subst h; simp
    · have h' : (n == a) = false := by simpa using h
      simp only [h']
      exact lookup_map_pair f n l

/-- The plan the checker reads is the sidecar's `spillPlan`. -/
theorem Sidecar.plans_lookup (s : Sidecar) (name : String) :
    (s.plans.lookup name).getD [] = s.spillPlan name := by
  unfold Sidecar.plans Sidecar.spillPlan
  have key := lookup_map_pair (α := String) (β := String) (γ := SpillPlan)
    (fun n e => match s.section? n with
      | some code => code.spillPlan e
      | none => []) name (entries s)
  rw [key]
  cases hl : (entries s).lookup name <;> cases hs : s.section? name <;> simp

/-- The spill-aware checker: each section of the sidecar checked against its machine IR with
    the stores of its spill plan (`Sidecar.spillPlan`), under the guard the instrumented model
    runs it under.  A sidecar without memory spills is checked under the empty plan, which reads
    no walk. -/
def Check.checkSpills (s : Sidecar) : Bool :=
  if s.noSpills then Check.checkWith (fun _ => []) s
  else
    let ps := s.plans
    Check.checkWith (fun name => (ps.lookup name).getD []) s

/-- The plans `checkSpills` reads are the sidecar's. -/
theorem Check.checkSpills_checkWith {s : Sidecar} (h : Check.checkSpills s = true) :
    Check.checkWith s.spillPlan s = true := by
  unfold Check.checkSpills at h
  split at h
  · next hn => rwa [show s.spillPlan = fun _ => [] from funext (spillPlan_eq_nil hn)]
  · rwa [show s.spillPlan = fun name => (s.plans.lookup name).getD [] from
      funext fun name => (Sidecar.plans_lookup s name).symm]

/-- The checker of sidecars without memory spills, whose spill plans are empty; it reads no
    plan, so the kernel never runs the walk. -/
def Check.check (s : Sidecar) : Bool := Check.checkWith (fun _ => []) s && s.noSpills

/-- `check` is `checkSpills` of a sidecar without memory spills. -/
theorem Check.check_eq (s : Sidecar) : Check.check s = (Check.checkSpills s && s.noSpills) := by
  unfold Check.check Check.checkSpills
  cases hn : s.noSpills <;> simp

/-- A sidecar `check` accepts, `checkSpills` does. -/
theorem Check.checkSpills_of_check {s : Sidecar} (h : Check.check s = true) :
    Check.checkSpills s = true := by
  rw [Check.check_eq] at h
  exact ((Bool.and_eq_true _ _).mp h).1

end Fe.Sonatina
