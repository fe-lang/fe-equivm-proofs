import Fe.Sonatina.Sidecar
import Fe.Sonatina.H.Syntax

/-!
# Lightweight deployment tail check (`Place.DeployCheck`)

The pure executable check definitions of `Place/DeployAppend.lean` and `Place/Deploy.lean`
(`knownOf`, `knownOk`, `HBlock.appends`, `Sidecar.runtimeSym`, `Sidecar.runtimeAt`,
`Sidecar.embedsRuntime`, `Term.noStop`, `HBlock.returnsSym`, `HBlock.tailOf`,
`HSection.deployTail`, `Sidecar.deployTail`), importing only `Sidecar` and `H.Syntax`
(no `H.Sem`, `EVMLean`, or `Mathlib`).
-/

namespace Fe.Sonatina.Stage3.Place

open Fe.Sonatina Fe.Sonatina.H

/-- The value an instruction gives from the section's symbol table `syms` and the known values `ks`: `sym_addr s` and
    `sym_size s` the symbol's place and size, `add y K` (`y` known, `K` an immediate word) the sum, when it does not
    wrap; `none` for any other instruction. -/
def knownOf (syms : List (String × Nat × Nat)) (ks : List (Nat × Nat)) : HInst → Option Nat
  | .base (.symAddr s) => (syms.lookup s).map (·.1)
  | .base (.symSize s) => (syms.lookup s).map (·.2)
  | .base (.bin .add (.var y) (.imm 256 k)) =>
    (ks.lookup y).bind fun m => if m + k < 2 ^ 256 then some (m + k) else none
  | _ => none

/-- Each variable `x` of `ks`, of value `v`, is no parameter and no phi of `f`, and every statement of `f` that declares
    `x` declares it alone, by an instruction of value `v` (`knownOf`). -/
def knownOk (syms : List (String × Nat × Nat)) (f : HFunc) (ks : List (Nat × Nat)) : Bool :=
  ks.all fun (x, v) => !(f.params.any (·.1 == x)) && f.blocks.all fun b =>
    !(b.phis.any (·.dst == x)) && b.body.all fun s =>
      !(s.dsts.any (·.1 == x)) || (s.dsts.length == 1 && knownOf syms ks s.inst == some v)

/-- The block ends `q = evm_malloc n; p = ptr_to_int q i256; evm_code_copy p a l; p' = add p l;
    evm_mcopy p' src K; evm_return p n` with `p' ≠ p` (`K` an immediate word): its variables `a`, `l`, `n` and `K`. -/
def _root_.Fe.Sonatina.H.HBlock.appends (b : HBlock) : Option (Nat × Nat × Nat × Nat) :=
  match b.term, b.body.reverse with
  | .base (.evmReturn (.var p) (.var n)),
      ⟨[], .base (.evm .mcopy [.var p₂, _, .imm 256 k])⟩ ::
      ⟨[(p₂', _)], .base (.bin .add (.var p₁) (.var l))⟩ ::
      ⟨[], .base (.evm .codeCopy [.var p₀, .var a, .var l'])⟩ ::
      ⟨[(p', _)], .base (.cast .ptrToInt (.var q) (.int 256))⟩ ::
      ⟨[(q', _)], .base (.malloc (.var n'))⟩ :: _ =>
    if p₂ == p₂' && p₁ == p && p₀ == p && p' == p && q' == q && l' == l && n' == n && p₂ != p then
      some (a, l, n, k)
    else none
  | _, _ => none

/-- The symbol under which the init section of the sidecar's object embeds its runtime section
    (`embed .runtime as &sym`). -/
def _root_.Fe.Sonatina.Sidecar.runtimeSym (s : Sidecar) : Option String :=
  ((s.objects.find? (·.name == s.object)).bind (·.sections.find? (·.name == "init"))).bind
    fun sec => (sec.embeds.find? (·.2 == "runtime")).map (·.1)

/-- The place and size of the runtime section's symbol in the init section's symbol table. -/
def _root_.Fe.Sonatina.Sidecar.runtimeAt (s : Sidecar) : Option (Nat × Nat) :=
  s.runtimeSym.bind fun sym => (((s.section? "init").map (·.symbols)).getD []).lookup sym

/-- The init bytes hold the runtime bytes at the runtime section's symbol.  The bytes are
    compared as lists, which the kernel evaluates (it does not get through `ByteArray.extract`
    in reasonable time). -/
def _root_.Fe.Sonatina.Sidecar.embedsRuntime (s : Sidecar) : Bool :=
  match s.runtimeAt with
  | some (off, size) => decide (off + size ≤ (s.code "init").size) &&
      ((s.code "init").data.toList.drop off).take size == (s.code "runtime").data.toList
  | none => false

/-- A terminator other than `evm_return`, `evm_stop` and `evm_self_destruct`. -/
def _root_.Fe.Sonatina.Term.noStop : Term → Bool
  | .evmReturn .. | .evmStop | .evmSelfDestruct _ => false
  | _ => true

/-- The block ends `v = sym_addr sym; v' = sym_size sym; evm_return_code v v'`. -/
def _root_.Fe.Sonatina.H.HBlock.returnsSym (b : HBlock) (sym : String) : Bool :=
  match b.term, b.body.reverse with
  | .returnCode (.var a) (.var l),
      ⟨[(l', _)], .base (.symSize s₂)⟩ :: ⟨[(a', _)], .base (.symAddr s₁)⟩ :: _ =>
    a == a' && l == l' && a != l && s₁ == sym && s₂ == sym
  | _, _ => false

/-- How the block ends the run, as the deployment check reads it: `some none` for a block that never returns (a
    jump, a branch, a return to the caller, a revert), `some (some K)` for one that returns the code at `sym` followed
    by `K` bytes (`evm_return_code` of the symbol, `returnsSym`: `K = 0`; the append `appends`, its variables known in
    `f` as the symbol's place, size and size plus `K`: `K`), `none` for one the check refuses. -/
def _root_.Fe.Sonatina.H.HBlock.tailOf (b : HBlock) (syms : List (String × Nat × Nat)) (sym : String) (f : HFunc) :
    Option (Option Nat) :=
  match b.term with
  | .base (.evmReturn ..) => match b.appends, syms.lookup sym with
    | some (a, l, n, k), some (off, size) =>
      if size + k < 2 ^ 256 && knownOk syms f [(a, off), (l, size), (n, size + k)] then some (some k) else none
    | _, _ => none
  | .base t => if t.noStop then some none else none
  | .returnCode .. => if b.returnsSym sym then some (some 0) else none
  | .revertWord .. | .revertBareWord .. => some none
  | .returnWord .. => none

/-- The number of bytes every returning block of the section appends to the code at `sym`, when the check accepts each
    block (`HBlock.tailOf`) and they agree: `some 0` when none returns. -/
def _root_.Fe.Sonatina.H.HSection.deployTail (hs : HSection) (sym : String) : Option Nat :=
  let ts := hs.module.funcs.flatMap fun f => f.blocks.map (·.tailOf hs.symbols sym f)
  if ts.all (·.isSome) then
    match ts.filterMap id |>.filterMap id with
    | [] => some 0
    | k :: rest => if rest.all (· == k) then some k else none
  else none

/-- The init bytes embed the runtime bytes at the runtime section's symbol (`embedsRuntime`), H's init section returns
    the code there followed by `K` bytes (`HSection.deployTail`), and the runtime bytes and `K` bytes are fewer than
    `2 ^ 256`: `some K`. -/
def _root_.Fe.Sonatina.Sidecar.deployTail (s : Sidecar) (h : H.Object) : Option Nat :=
  if s.embedsRuntime then
    (s.runtimeSym.bind h.init.deployTail).filter fun K => decide ((s.code "runtime").size + K < 2 ^ 256)
  else none

end Fe.Sonatina.Stage3.Place
