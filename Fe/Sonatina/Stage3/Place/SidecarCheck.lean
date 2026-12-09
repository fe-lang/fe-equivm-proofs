import Fe.Sonatina.Stage3.Place.Check
import Fe.Sonatina.Sidecar
import Fe.Sonatina.Global

/-!
# Lightweight Slice 1 sidecar check (`Place.SidecarCheck`)

The pure executable check definitions of `Place/Sidecar.lean` (`placeSec`, `embedsGlobals`,
`spillLinkSecWith`, `Sidecar.placeCheckWith`), importing only `Place.Check`, `Sidecar`, and
`Global` (no `H.Sem`, `EVMLean`, or `Mathlib`).  `Place/Sidecar.lean` imports this module and
proves soundness.
-/

namespace Fe.Sonatina.Stage3.Place

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Steps

/-- Section `name` of sidecar `t` against H's section `hs`, under the placement record `rec`:
    S14, the symbols and the entry, and that `hs`'s module declares an empty fixed memory region
    (`HModule.fixedLimit`), the one H is the semantics of. -/
def placeSec (t : Sidecar) (hs : HSection) (name : String) (rec : Record) : Bool :=
  match t.objects.find? (·.name == t.object) with
  | none => false
  | some obj => match obj.sections.find? (·.name == name) with
    | none => false
    | some sec => match t.section? name with
      | none => false
      | some code => match code.lowering with
        | none => false
        | some l => check hs l.machine l.entryFreePtr rec && hs.symbols == code.symbols &&
            hs.entry == sec.entry && hs.module.fixedLimit == some 0

/-- The code's bytes at `[off, off + size)` are the encoding of the global's initializer, `size`
    is its length, and the range starts at `codeSize` (the lowering record's code size, a sanity
    check that mirrors Sonatina's own and bounds nothing the proofs use, see the header) or after,
    and ends inside the code.  The bytes are compared as lists, which the kernel evaluates (it does
    not get through `ByteArray.extract` in reasonable time). -/
def _root_.Fe.Sonatina.H.HGlobal.embedded (g : HGlobal) (structs : List (String × List Ty))
    (code : ByteArray) (codeSize off size : Nat) : Bool :=
  match encodeGlobal structs g.ty g.init with
  | some bs => bs.size == size && decide (codeSize ≤ off) && decide (off + size ≤ code.size) &&
      ((code.data.toList.drop off).take size == bs.data.toList)
  | none => false

/-- Each `$` symbol of the section's table is a global its module declares, and the code embeds each
    declared global at each entry of the table for it (`HGlobal.embedded`), with `codeSize` the
    size of the section's code proper as the lowering record gives it: that number is the record's,
    a sanity check mirroring Sonatina's `check_record`; nothing in the byte checker bounds function
    code by it, and `GlobalsRead` does not depend on it. -/
def _root_.Fe.Sonatina.H.HSection.embedsGlobals (hs : HSection) (code : ByteArray)
    (codeSize : Nat) : Bool :=
  hs.symbols.all (fun (sym, _) => !sym.startsWith "$" || hs.module.globals.any (·.name == sym)) &&
    hs.module.globals.all fun g => hs.symbols.all fun (sym, off, size) =>
      sym != g.name || g.embedded hs.module.structs code codeSize off size

/-- Section `name` of the sidecar against H's section `hs`: its bytes and its lowering's code
    size (`Lowering.codeSize`, the record's number: see `HSection.embedsGlobals`).  A section with
    no lowering has no code size, and is not accepted. -/
def _root_.Fe.Sonatina.Sidecar.embedsGlobalsAt (s : Sidecar) (name : String) (hs : HSection) :
    Bool :=
  match (s.section? name).bind (·.lowering) with
  | some l => hs.embedsGlobals (s.code name) l.codeSize
  | none => false

/-- Both sections of the handover object embed their globals in the sidecar's bytes. -/
def _root_.Fe.Sonatina.Sidecar.embedsGlobals (s : Sidecar) (h : H.Object) : Bool :=
  s.embedsGlobalsAt "runtime" h.runtime && s.embedsGlobalsAt "init" h.init

/-- The link between an explicit witness spill plan `plan` for section `name` and its placement
    record `rec` against `hs`: an empty plan needs no link; otherwise `fpClosed` and `spillPlanOk`
    check `plan` directly without running `Sidecar.plans` (`walkBlock`) inside the kernel. -/
def spillLinkSecWith (plan : SpillPlan) (s : Sidecar) (hs : HSection) (name : String) (rec : Record) : Bool :=
  plan.isEmpty ||
    (fpClosed (s.machineOf name) (resTable hs rec) (slotTable hs rec) (fpTable hs rec) &&
      spillPlanOk plan (s.machineOf name) (resTable hs rec) (slotTable hs rec) (fpTable hs rec))

/-- Slice 1's check with an explicit witness spill plan `plan` (skips `Sidecar.plans` in kernel). -/
def _root_.Fe.Sonatina.Sidecar.placeCheckWith (plan : String → SpillPlan) (s : Sidecar)
    (h : H.Object) (rr ri : Record) : Bool :=
  (placeSec s.asLowered h.runtime "runtime" rr && placeSec s.asLowered h.init "init" ri) &&
    (spillLinkSecWith (plan "runtime") s h.runtime "runtime" rr &&
      spillLinkSecWith (plan "init") s h.init "init" ri && s.embedsGlobals h)

end Fe.Sonatina.Stage3.Place
