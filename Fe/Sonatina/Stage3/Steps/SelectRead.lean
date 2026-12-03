import Fe.Sonatina.H.Parse

/-!
# Reading the handover module `ir` (`s3/select`)

`moduleOf` reads the module a sidecar compiles: the field `ir` (the text `ModuleWriter` prints: the module's types,
globals and functions, and its `object` declaration) and the entry of each section of the object the sidecar names.
The module is read by the code that reads every section's `source_ir` (`H.Parse.parseSectionModule`: one
`parseDecls`, the same function parser, the same checks of what a text names), and the object declarations by the one
`H.Parse.objectOfSidecar` reads the entries with.

Nothing H cannot read yet is dropped: an unsupported instruction (`enum.*`, `const.*`) and a function, struct or global that
names an enum are errors of `parseSectionModule`, and **an enum type declaration is an error here** (`parseSectionModule` reads
it for its form and keeps no trace of it, and `HModule` has no field for it: the H agent's enum table replaces this check).
A section the object does not declare, an entry that is not a function of the module, and an `embed` symbol that is not a
symbol of the section's table in the sidecar are errors; two functions of one name are an error of the one parser.
-/

namespace Fe.Sonatina.Stage3.Place.Select

open Lean Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Parse

/-- The module a sidecar compiles and the entries of its object's two sections. -/
structure Handover where
  module : HModule
  initEntry : String
  runtimeEntry : String
  deriving Repr

/-- The module `ir` of the sidecar text, and the entries of the sections `init` and `runtime` of the object it names. -/
def moduleOf (text : String) : P Handover := do
  let json ← Json.parse text
  let (_, sections) ← sidecarSections json
  let objectName ← json.getObjValAs? String "object"
  let (objectLines, rest) := splitObjects (lines (← json.getObjValAs? String "ir"))
  let (_, objects) ← Fe.Sonatina.Parse.parseLines objectLines
  let some obj := objects.find? (·.name == objectName) | throw s!"no object {objectName}"
  let moduleText := "\n".intercalate rest
  let module ← (H.Parse.parseSectionModule moduleText).mapError ("ir: " ++ ·)
  let (_, names) ← (H.Parse.parseDecls (lines moduleText)).mapError ("ir: " ++ ·)
  if let some e := names.enums.head? then
    throw s!"ir: the module declares the enum type {e}: H reads no enums yet"
  let entryOf (name : String) : P String := do
    let some sec := obj.sections.find? (·.name == name) | throw s!"no section {name}"
    unless (module.func? sec.entry).isSome do
      throw s!"the entry {sec.entry} of section {name} is not a function of the module"
    let some s := sections.find? (·.getObjValAs? String "name" == .ok name)
      | throw s!"no compiled section {name}"
    let symbols ← parseSymbols s
    for (sym, _) in sec.embeds do
      unless symbols.any (·.1 == sym) do
        throw s!"the embed {sym} of section {name} is not a symbol of the section"
    return sec.entry
  return ⟨module, ← entryOf "init", ← entryOf "runtime"⟩

end Fe.Sonatina.Stage3.Place.Select
