import Fe.Sonatina.Term.Find

/-!
# Gas bounds of compiled code

`lake lean scripts/TermBound.lean -- --run scripts/TermBound.lean table CALLDATA CODEMAX FILE…`: for each file of
hexadecimal code one line `file<TAB>ok<TAB>gas<TAB>nodes<TAB>words`, or `file<TAB>REASON<TAB>offset<TAB>opcode` when
`Fe.Sonatina.Term.find` has no certificate for calls with at most `CALLDATA` bytes of calldata whose code has at most
`CODEMAX` bytes.  `CODEMAX` 0 is the file's own size.

`… cert NAME CALLDATA CODEMAX FILE`: the certificate as two Lean definitions, `NAMELimits` and `NAMENodes`.

`… bytes NAME FILE`: the code as a Lean definition.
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

def main : List String → IO Unit
  | "table" :: cd :: cs :: files => do
    for f in files do
      IO.println s!"{f}\t{row (unhex (← IO.FS.readFile f)) cd.toNat! cs.toNat!}"
      (← IO.getStdout).flush
  | ["cert", name, cd, cs, file] => do
    match find (unhex (← IO.FS.readFile file)) cd.toNat! cs.toNat! with
    | .ok (lim, nodes, g) =>
      IO.println s!"def {name}Limits : Limits := ⟨{lim.calldata}, {lim.code}, {lim.codeLo}, {lim.words}⟩\n"
      IO.println s!"def {name}Nodes : List Node := [\n{",\n".intercalate (nodes.map fun n => "  " ++ showNode n)}]"
      IO.eprintln s!"gas {g}"
    | .error e => throw <| IO.userError (reprStr e)
  | ["bytes", name, file] => do
    let bs := (unhex (← IO.FS.readFile file)).toList.map toString
    let n := bs.length
    IO.println s!"noncomputable def {name} : ByteArray :=\n  ⟨#["
    IO.println (wrap (bs.zipIdx.map fun (b, i) => if i + 1 == n then b ++ "]⟩" else b ++ ","))
  | _ => throw <| IO.userError "see the head of the script"
