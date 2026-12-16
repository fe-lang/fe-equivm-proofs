import Fe.Sonatina.Term.Find

/-!
# Gas bounds of compiled code

`lake lean scripts/TermBound.lean -- --run scripts/TermBound.lean table CALLDATA CODEMAX FILE…`: for each file of
hexadecimal code one line `file<TAB>ok<TAB>gas<TAB>nodes<TAB>words`, or `file<TAB>REASON<TAB>offset<TAB>opcode` when
`Fe.Sonatina.Term.find` has no certificate for calls with at most `CALLDATA` bytes of calldata whose code has at most
`CODEMAX` bytes.  `CODEMAX` 0 is the file's own size.

`… cert NAME CALLDATA CODEMAX FILE`: the certificate as two Lean definitions, `NAMELimits` and `NAMENodes`.

`… bytes NAME FILE`: the code as a Lean definition.

`… ends PREFIX NAMESPACE DIR`: for the end-to-end instance in `DIR` (`scripts/GenInstance.lean e2e`), whose modules are
`PREFIX.*` and whose theorems are in `NAMESPACE`, writes `DIR/Ends.lean`: `RefinesFe`'s two theorems without the excuse
for running out of gas or of stack, from `runGas` and from `initGas` gas on.  If the runtime or the creation code has no
certificate it says why, writes nothing and ends with code 3.  It reads the code from `DIR/Bin.lean` and the model from
`DIR/RefinesFe.lean` as text; the kernel checks what it writes.  The last line it prints is the module's entry for
`DIR/manifest.json`, which it leaves alone.
-/

open Fe.Sonatina.Term

def unhex (s : String) : ByteArray :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: r, acc => go r (acc.push (UInt8.ofNat (d a * 16 + d b)))
    | _, acc => acc
  go (s.trimAscii.toString.toList) .empty

def reason : Reason → String
  | .offCode => "offCode"
  | .opcode b => s!"opcode {b}"
  | .underflow => "underflow"
  | .overflow => "overflow"
  | .jump => "jump"
  | .memory => "memory"
  | .node => "node"
  | .fuel => "fuel"

def row (code : ByteArray) (cd cs : Nat) : String :=
  match find code cd (if cs == 0 then code.size else cs) with
  | .ok (lim, nodes, g) => s!"ok\t{g}\t{nodes.length}\t{lim.words}"
  | .error (.at pc op r) => s!"{reason r}\t{pc}\t{op}"
  | .error .loop => "loop\t\t"
  | .error .tooMany => "tooMany\t\t"

def showIv (v : Iv) : String :=
  if v.lo == 0 && v.hi == Ethereum.UInt256.size - 1 then ".top"
  else if v.lo == v.hi then s!".const {v.lo}" else s!"⟨{v.lo}, {v.hi}⟩"

def showNode (n : Node) : String :=
  let mem := n.st.mem.map fun (p, v) => s!"({p}, {showIv v})"
  s!"⟨⟨{n.st.pc}, [{", ".intercalate (n.st.stack.map showIv)}], [{", ".intercalate mem}]⟩, {n.gas}, {n.next}⟩"

/-- `words` after one another in lines of at most 120 columns. -/
def wrap (words : List String) : String :=
  let (done, line) := words.foldl (init := ("", " ")) fun (done, line) w =>
    if line.length + 1 + w.length > 119 then (done ++ line ++ "\n", "  " ++ w) else (done, line ++ " " ++ w)
  done ++ line

def cert (name : String) (lim : Limits) (nodes : List Node) : String :=
  s!"def {name}Limits : Limits := ⟨{lim.calldata}, {lim.code}, {lim.codeLo}, {lim.words}⟩\n\n" ++
    s!"def {name}Nodes : List Node := [\n{",\n".intercalate (nodes.map fun n => "  " ++ showNode n)}]\n"

/-! ## `ends` -/

/-- The most gas a transaction may have, 2 ^ 24 (EIP-7825).  A larger bound would say nothing of a real call. -/
def maxGas : Nat := 2 ^ 24

/-- What follows `key` in `s`, if it is there once. -/
def after (what key s : String) : IO String :=
  match s.splitOn key with
  | [_, rest] => return rest
  | _ => throw <| IO.userError s!"{what}: no single `{key}`"

/-- The bytes of the constant `name` of an instance's `Bin.lean`: the numbers of its body, in order.
    Handles both direct definitions and chunked `{name}_l0`, `{name}_l1`, … definitions emitted by
    `GenInstance.lean` for byte arrays longer than 1024 bytes. -/
def binOf (bin name : String) : IO ByteArray := do
  let parseNums (body : String) : List Nat :=
    (body.splitToList fun c => !c.isDigit).filter (!·.isEmpty) |>.map String.toNat!
  let nums ←
    if (bin.splitOn s!"def {name}_l0 : List UInt8 :=").length == 2 then
      let mut acc : List Nat := []
      let mut k := 0
      while true do
        match bin.splitOn s!"def {name}_l{k} : List UInt8 :=" with
        | [_, rest] =>
          let body := ((rest.splitOn "\nprivate noncomputable").head!.splitOn "\nnoncomputable").head!
          acc := acc ++ parseNums body
          k := k + 1
        | _ => break
      pure acc
    else
      let rest ← after "Bin.lean" s!"def {name} : ByteArray :=" bin
      let body := ((rest.splitOn "\nnoncomputable").head!.splitOn "\nend ").head!
      pure (parseNums body)
  if nums.isEmpty || nums.any (· > 255) then throw <| IO.userError s!"Bin.lean: cannot read `{name}`"
  return ⟨(nums.map UInt8.ofNat).toArray⟩

/-- The text up to the parenthesis that closes the one `s` starts with. -/
def parens (s : String) : String :=
  let rec go : Nat → List Char → List Char → String
    | _, [], acc => String.ofList acc.reverse
    | d, c :: cs, acc =>
      let d := if c == '(' then d + 1 else if c == ')' then d - 1 else d
      if d == 0 then String.ofList (c :: acc).reverse else go d cs (c :: acc)
  go 0 s.toList []

/-- The first code size of `sizes` with a certificate that a transaction can pay for, or the last one's refusal. -/
def findAt (code : ByteArray) : List Nat → Except String (Limits × List Node × Nat)
  | [] => .error "no code size"
  | cs :: rest =>
    let r : Except String (Limits × List Node × Nat) := match find code (2 ^ 64) cs with
      | .ok (lim, nodes, g) => if g ≤ maxGas then .ok (lim, nodes, g) else .error s!"gas {g}"
      | .error (.at pc op r) => .error s!"{reason r}, at offset {pc}, opcode {op}"
      | .error .loop => .error "loop"
      | .error .tooMany => .error "tooMany"
    match r, rest with
    | .ok c, _ => .ok c
    | .error e, [] => .error e
    | .error _, _ => findAt code rest

def endsFile (pfx ns model : String) (run init : Limits × List Node × Nat) : String :=
  let (rl, rn, rg) := run
  let (il, inn, ig) := init
  let narrow := il.code != 2 ^ 64
  let (admits, proof, doc) :=
    if narrow then
      (s!"fun I => CalldataFits I ∧ I.code.size ≤ {il.code}",
        s!"fun _ h => ⟨⟨h.1, Nat.lt_of_le_of_lt h.2 (by decide)⟩, Nat.le_of_lt h.1, h.2⟩",
        "This is a statement of its own, about fewer deployments than `deploy_refines_fe`, which keeps its\n" ++
        s!"    premise: that asks for `CodeFits`, this for creation code and arguments of {il.code} bytes at\n" ++
        "    most together, the EVM's own limit (EIP-3860).  The code copies its arguments to memory, so with\n" ++
        "    `CodeFits` alone no gas that a block has would do.")
    else ("fun I => CalldataFits I ∧ CodeFits I",
        "fun _ h => ⟨h, Nat.le_of_lt h.1, Nat.le_of_lt h.2⟩",
        "It speaks of the deployments `deploy_refines_fe` speaks of.")
  s!"import Fe.Sonatina.Term.Refine\nimport {pfx}.RefinesFe\n\n" ++
  "/-!\nThe instance's end-to-end theorems without the excuse for running out of gas or of stack.  Written by\n" ++
  "`scripts/TermBound.lean ends`.\n-/\n\nset_option maxRecDepth 100000\n\n" ++
  s!"namespace {ns}\n\nopen Fe Fe.EVM Fe.Sonatina.Term\n\n" ++
  cert "gasRun" rl rn ++ "\n" ++ cert "gasInit" il inn ++ "\n" ++
  s!"theorem gasRun_check :\n" ++
  s!"    Fe.Sonatina.Term.check gasRunLimits runtimeBin gasRunNodes = some {rg} := by decide +kernel\n\n" ++
  s!"theorem gasInit_check :\n" ++
  s!"    Fe.Sonatina.Term.check gasInitLimits initBin gasInitNodes = some {ig} := by decide +kernel\n\n" ++
  s!"/-- Every call of `runtimeBin` with at least {rg} gas ends as the program `P` means, and not for\n" ++
  "    want of gas or of stack.  The gas is what the code itself has, after what the transaction or the\n" ++
  "    caller pays for the call. -/\n" ++
  s!"theorem runtime_ends_fe :\n    EndsOn .P1 runtimeBin {model} CalldataFits {rg} :=\n" ++
  "  (check_sound gasRun_check).refines runtime_refines_fe (fun _ h => ⟨h, Nat.le_of_lt h⟩)\n" ++
  "    (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq link2_immutables) _) (by decide +kernel))\n\n" ++
  s!"/-- Every deployment by `initBin` with at least {ig} gas ends as the program `P` means, and not for\n" ++
  s!"    want of gas or of stack.  The EVM charges 200 gas more for each byte deployed.\n\n    {doc} -/\n" ++
  s!"theorem deploy_ends_fe :\n    EndsDeployOn .P1 initBin runtimeBin {model}\n" ++
  s!"      (fun _ => True) ({admits}) {ig} :=\n" ++
  s!"  (check_sound gasInit_check).refinesDeploy deploy_refines_fe {proof}\n\nend {ns}\n"

def ends (pfx ns : String) (dir : System.FilePath) : IO Unit := do
  let bin ← IO.FS.readFile (dir / "Bin.lean")
  let refines ← IO.FS.readFile (dir / "RefinesFe.lean")
  unless (refines.splitOn s!"namespace {ns}\n").length == 2 do
    throw <| IO.userError s!"RefinesFe.lean: not in the namespace {ns}"
  let stmt ← after "RefinesFe.lean" "theorem runtime_refines_fe" refines
  let model := parens ("(Fe.Link2.feModel" ++ ((stmt.splitOn "(Fe.Link2.feModel")[1]?).getD "")
  let runtime ← binOf bin "runtimeBin"
  let creation ← binOf bin "initBin"
  let run := findAt runtime [2 ^ 64]
  let init := findAt creation [2 ^ 64, 49152]
  match run, init with
  | .ok r, .ok i =>
    IO.FS.writeFile (dir / "Ends.lean") (endsFile pfx ns model r i)
    IO.println s!"{dir / "Ends.lean"}: runtime from {r.2.2} gas, deployment from {i.2.2} gas with code of at most {
      i.1.code} bytes"
    IO.println r#"{"module": "Ends", "layer": "3", "tier": "light", "deps": ["RefinesFe"]}"#
  | _, _ =>
    for (what, r) in [("runtime", run), ("creation", init)] do
      if let .error e := r then IO.println s!"refused: {what}: {e}"
    IO.Process.exit 3

def main : List String → IO Unit
  | "table" :: cd :: cs :: files => do
    for f in files do
      IO.println s!"{f}\t{row (unhex (← IO.FS.readFile f)) cd.toNat! cs.toNat!}"
      (← IO.getStdout).flush
  | ["cert", name, cd, cs, file] => do
    match find (unhex (← IO.FS.readFile file)) cd.toNat! cs.toNat! with
    | .ok (lim, nodes, g) =>
      IO.println (cert name lim nodes)
      IO.eprintln s!"gas {g}"
    | .error e => throw <| IO.userError (reprStr e)
  | ["bytes", name, file] => do
    let bs := (unhex (← IO.FS.readFile file)).toList.map toString
    let n := bs.length
    IO.println s!"noncomputable def {name} : ByteArray :=\n  ⟨#["
    IO.println (wrap (bs.zipIdx.map fun (b, i) => if i + 1 == n then b ++ "]⟩" else b ++ ","))
  | ["ends", pfx, ns, dir] => ends pfx ns dir
  | _ => throw <| IO.userError "see the head of the script"
