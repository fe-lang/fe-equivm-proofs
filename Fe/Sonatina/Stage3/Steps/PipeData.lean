import Fe.Sonatina.Global
import Fe.Sonatina.H.Layout
import Fe.Sonatina.Stage3.Steps.OptFacts
import Fe.Sonatina.Stage3.Steps.UpdateF

/-!
# Pipeline step records and pure `before` reconstructions

Pure data structures and `before` reconstructions for the Stage 3 pipeline steps (`Pre`,
`Prune`, `Clone`, `Group`, `Mem`, `Early`, `Early.Head`, `Early.Front`), split from their
soundness modules so generated `slice3f` data and leaf checker modules do not import
`Slice3f` / `H.Sem` / `Mathlib`.
-/

namespace Fe.Sonatina.H

/-- Replacing no function changes nothing. -/
@[simp] theorem HModule.update_nil (M : HModule) : M.update [] = M := by
  simp [HModule.update]

@[simp] theorem HSection.update_nil (S : HSection) : S.update [] = S := by
  simp [HSection.update]

end Fe.Sonatina.H

namespace Fe.Sonatina.Stage3.Place.Pre

open Fe.Sonatina Fe.Sonatina.H

/-- What one pass changed: the functions it lists in the constructor section and in the runtime
    section, each as it stood before the pass.  The pass left every other function as it was. -/
structure Changed where
  init : List HFunc
  runtime : List HFunc
  deriving Repr, DecidableEq

/-- The pass changed no function. -/
def Changed.isEmpty (c : Changed) : Bool := c.init.isEmpty && c.runtime.isEmpty

/-- The object before the pass, from the object `h` after it: the changed functions as they stood
    (`HSection.updateF`: `update` with the names compared by size first, for the kernel). -/
def Changed.before (c : Changed) (h : H.Object) : H.Object :=
  ⟨h.init.updateF c.init, h.runtime.updateF c.runtime⟩

theorem Changed.before_eq (c : Changed) (h : H.Object) :
    c.before h = ⟨h.init.update c.init, h.runtime.update c.runtime⟩ := by
  simp only [Changed.before, HSection.updateF_eq]

/-- The four passes before the edge split, in the order the compiler runs them. -/
structure Rec where
  foldFresh : Changed
  keccakWords : Changed
  promoteMallocs : Changed
  unitErasure : Changed
  deriving Repr, DecidableEq

/-- No pass changed a function. -/
def Rec.isEmpty (r : Rec) : Bool :=
  r.foldFresh.isEmpty && r.keccakWords.isEmpty && r.promoteMallocs.isEmpty && r.unitErasure.isEmpty

/-- The object before `fold_fresh`, from the object `h` before the edge split. -/
def Rec.before (r : Rec) (h : H.Object) : H.Object :=
  r.foldFresh.before (r.keccakWords.before (r.promoteMallocs.before (r.unitErasure.before h)))

end Fe.Sonatina.Stage3.Place.Pre

namespace Fe.Sonatina.Stage3.Place.Prune

open Fe.Sonatina Fe.Sonatina.H

/-- The functions a pruning pass dropped in the constructor section and in the runtime section, each as
    it stood before the pass. -/
structure Dropped where
  init : List HFunc
  runtime : List HFunc
  deriving Repr, DecidableEq

/-- The pass dropped no function. -/
def Dropped.isEmpty (d : Dropped) : Bool := d.init.isEmpty && d.runtime.isEmpty

/-- The section with the functions `fs` added after its own. -/
def addFuncs (S : HSection) (fs : List HFunc) : HSection :=
  { S with module := { S.module with funcs := S.module.funcs ++ fs } }

@[simp] theorem addFuncs_nil (S : HSection) : addFuncs S [] = S := by
  simp [addFuncs]

/-- The object before the pass, from the object `h` after it: the dropped functions added. -/
def Dropped.before (d : Dropped) (h : H.Object) : H.Object :=
  ⟨addFuncs h.init d.init, addFuncs h.runtime d.runtime⟩

/-- No dropped function has the name of a function the section still has. -/
def secCheck (S' : HSection) (fs : List HFunc) : Bool :=
  fs.all fun f => (S'.module.func? f.name).isNone

/-- Both sections of `h` (the object after the pass) are checked by `secCheck`. -/
def checkUpdate (h : H.Object) (d : Dropped) : Bool :=
  secCheck h.init d.init && secCheck h.runtime d.runtime

/-- A pass that dropped nothing leaves the object as it was. -/
theorem Dropped.before_of_isEmpty {d : Dropped} (hd : d.isEmpty = true) (h : H.Object) :
    d.before h = h := by
  simp only [Dropped.isEmpty, Bool.and_eq_true, List.isEmpty_iff] at hd
  obtain ⟨h₁, h₂⟩ := hd
  simp [Dropped.before, h₁, h₂]

/-- The first dropped function that has a namesake in `S'`. -/
def whySec (S' : HSection) (fs : List HFunc) : Option String :=
  fs.findSome? fun f =>
    if (S'.module.func? f.name).isSome then some s!"{f.name}: still in the object after the pass"
    else none

/-- Why `checkUpdate h d` fails: the section and the function. -/
def whyUpdate (h : H.Object) (d : Dropped) : Option (String × String) :=
  ((whySec h.init d.init).map fun r => ("init", r)) <|>
    ((whySec h.runtime d.runtime).map fun r => ("runtime", r))

end Fe.Sonatina.Stage3.Place.Prune

namespace Fe.Sonatina.Stage3.Place.Clone

open Fe.Sonatina Fe.Sonatina.H

/-- A function a pass added: the clone `name` of the function `orig`, fixing its parameter number `arg`. -/
structure Fn where
  name : String
  orig : String
  arg : Nat
  deriving Repr, DecidableEq

/-- The functions a pass added in the constructor section and in the runtime. -/
structure Added where
  init : List Fn
  runtime : List Fn
  deriving Repr, DecidableEq

/-- The pass added no function. -/
def Added.isEmpty (a : Added) : Bool := a.init.isEmpty && a.runtime.isEmpty

/-- The section without the functions named in `cs`. -/
def removeFuncs (S : HSection) (cs : List Fn) : HSection :=
  { S with module := { S.module with funcs := S.module.funcs.filter fun f => !cs.any (·.name == f.name) } }

@[simp] theorem removeFuncs_nil (S : HSection) : removeFuncs S [] = S := by
  have h : List.filter (fun _ : HFunc => true) S.module.funcs = S.module.funcs := by
    induction S.module.funcs with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simp [removeFuncs, h]

/-- The object before the pass, from the object `h` after it: the added functions removed. -/
def Added.before (a : Added) (h : H.Object) : H.Object :=
  ⟨removeFuncs h.init a.init, removeFuncs h.runtime a.runtime⟩

/-- A pass that added nothing leaves the object as it was. -/
theorem Added.before_of_isEmpty {a : Added} (ha : a.isEmpty = true) (h : H.Object) : a.before h = h := by
  simp only [Added.isEmpty, Bool.and_eq_true, List.isEmpty_iff] at ha
  obtain ⟨h₁, h₂⟩ := ha
  simp [Added.before, h₁, h₂]

/-- The name `<orig>__constref_a<arg>_g<global>` of a clone, read: the original and the index.  An error says what the
    name is not. -/
def parseFn (name : String) : Except String Fn :=
  match name.splitOn "__constref_a" with
  | [orig, rest] =>
    match rest.splitOn "_g" with
    | [k, g] =>
      match k.toNat?, g.toNat? with
      | some arg, some _ => .ok ⟨name, orig, arg⟩
      | _, _ => .error s!"{name}: not a constref clone name"
    | _ => .error s!"{name}: not a constref clone name"
  | _ => .error s!"{name}: not a constref clone name"

end Fe.Sonatina.Stage3.Place.Clone

namespace Fe.Sonatina.Stage3.Place.Early.Head

open Fe.Sonatina Fe.Sonatina.H

/-- A step of a pass: what the reader read, or why it could not make an object of it. -/
inductive Slot (α : Type) where
  | step (a : α)
  | unread (reason : String)
  deriving Repr, DecidableEq

/-- The object before a step, from the object after it: the step's `before`, or the object itself if the step
    is unread (every checker refuses an unread step, so the object is then not claimed to be anything). -/
def Slot.apply {α : Type} (b : α → H.Object → H.Object) : Slot α → H.Object → H.Object
  | .step a, h => b a h
  | .unread _, h => h

/-- The declarations of a section's module besides its functions: what a pass that changes the declarations
    changes (`decls` of the record).  The section's entry and symbols are its own. -/
structure Decls where
  structs : List (String × List Ty)
  fixedLimit : Option Nat
  globals : List HGlobal
  deriving Repr, DecidableEq

/-- The declarations of a module. -/
def Decls.ofModule (M : HModule) : Decls := ⟨M.structs, M.fixedLimit, M.globals⟩

/-- The section with the declarations `d` in place of its own, if there are some. -/
def withDecls (S : HSection) : Option Decls → HSection
  | none => S
  | some d => { S with module := { S.module with structs := d.structs, fixedLimit := d.fixedLimit, globals := d.globals } }

@[simp] theorem withDecls_none (S : HSection) : withDecls S none = S := rfl

@[simp] theorem withDecls_entry (S : HSection) (d : Option Decls) : (withDecls S d).entry = S.entry := by
  cases d <;> rfl

@[simp] theorem withDecls_funcs (S : HSection) (d : Option Decls) :
    (withDecls S d).module.funcs = S.module.funcs := by
  cases d <;> rfl

/-- The functions a pass lists in each section, as before it, and the declarations before it in a section whose
    `decls` the pass changed. -/
structure DChanged where
  changed : Pre.Changed
  declsInit : Option Decls
  declsRuntime : Option Decls
  deriving Repr

/-- The object before the pass, from the object `h` after it: the listed functions put back (by name), and the
    declarations before the pass where it changed them. -/
def DChanged.before (c : DChanged) (h : H.Object) : H.Object :=
  ⟨withDecls (h.init.updateF c.changed.init) c.declsInit, withDecls (h.runtime.updateF c.changed.runtime) c.declsRuntime⟩

theorem DChanged.before_eq (c : DChanged) (h : H.Object) :
    c.before h = ⟨withDecls (h.init.update c.changed.init) c.declsInit,
      withDecls (h.runtime.update c.changed.runtime) c.declsRuntime⟩ := by
  simp only [DChanged.before, HSection.updateF_eq]

/-- The declarations `d` before a pass agree with the section `S` after it on the globals the section emits (`S.symbols`
    has the global's name): each such global before is one the section has (a pass may add globals: `const_data`),
    and encodes to the same bytes under the struct table before as under the one after (a global whose type names a
    widened struct would not).  Nothing is asked of a pass that changed no declarations, nor of a declared global with
    no symbol: `HSection.GlobalsRead` quantifies over the globals that have one, and `sym_addr` and `sym_size` of a name
    with none are stuck in H.  Such a global is a dead declaration (`const_data` leaves its `$const_region_K` behind: no
    symbol, no bytes, no reference after it; 22 `-O0` sidecars first refused at `evm_legalize` for one whose struct type
    is widened). -/
def globalsAgree (S : HSection) : Option Decls → Bool
  | none => true
  | some d => d.globals.all fun g => (S.symbols.lookup g.name).isNone ||
      (decide (g ∈ S.module.globals) &&
        decide (g.init.encode d.structs g.ty = g.init.encode S.module.structs g.ty))

/-- Both sections of `h` agree with the declarations before the pass on their globals. -/
def DChanged.globalsOk (c : DChanged) (h : H.Object) : Bool :=
  globalsAgree h.init c.declsInit && globalsAgree h.runtime c.declsRuntime

theorem globalsAgree_update (S : HSection) (fs : List HFunc) (d : Option Decls) :
    globalsAgree (S.update fs) d = globalsAgree S d := by
  cases d <;> rfl

/-- Passes 9 to 11, in the order the compiler runs them: what each changed, as it stood before the pass
    (`prune_funcs`: what it dropped), or why the reader could not say. -/
structure Rec where
  expandAbi : Slot Pre.Changed
  pruneFuncs : Slot Prune.Dropped
  evmLegalize : Slot DChanged
  deriving Repr

/-- The object just before `expand_abi`, from the object `h` just after `evm_legalize`. -/
def Rec.before (d : Rec) (h : H.Object) : H.Object :=
  d.expandAbi.apply Pre.Changed.before (d.pruneFuncs.apply Prune.Dropped.before (d.evmLegalize.apply DChanged.before h))

end Fe.Sonatina.Stage3.Place.Early.Head

namespace Fe.Sonatina.Stage3.Place.Group

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Early.Head

/-- One step of a pass: its kind (`adce`, `cfg_cleanup`, `sccp_fold`, `licm`, ..., or the pass's own), the functions it
    lists, in the constructor section and in the runtime, each as it stood before the step, and the compiler's facts about
    each function step (`OptFacts.SubFacts`: empty where the record has none; used by no checker yet). -/
structure Sub where
  kind : String
  changed : Pre.Changed
  facts : OptFacts.SubFacts := {}
  deriving Repr, DecidableEq

/-- What one pass of a group changed in an object: its steps, first step first, the functions it dropped
    (`prune_funcs`), each as it stood before it, and the functions it added (`constref_specialize`: the clones). -/
structure Changed where
  steps : List Sub
  dropped : Prune.Dropped
  added : Clone.Added
  deriving Repr, DecidableEq

/-- The object before the first of the steps, from the object `h` after the last: a function a later step lists again is
    put back first, so the object after a step is the object before the next. -/
def subsBefore : List Sub → H.Object → H.Object
  | [], h => h
  | s :: ss, h => s.changed.before (subsBefore ss h)

/-- No step lists a function and the pass dropped and added none. -/
def Changed.isEmpty (c : Changed) : Bool := c.steps.all (·.changed.isEmpty) && c.dropped.isEmpty && c.added.isEmpty

/-- The object before the pass, from the object `h` after it: the dropped functions added, the steps undone last first,
    the added functions removed. -/
def Changed.before (c : Changed) (h : H.Object) : H.Object := c.added.before (subsBefore c.steps (c.dropped.before h))

/-- The step of a pass of a group. -/
abbrev Step := Early.Head.Slot Changed

/-- A step that lists no function and drops none. -/
def emptyStep : Step → Bool
  | .step c => c.isEmpty
  | .unread _ => false

/-- The object before the first pass of a group, from the object `h` after the last: the steps are in the order the
    compiler runs them, and the object after a pass is the object before the next. -/
def before : List Step → H.Object → H.Object
  | [], h => h
  | c :: cs, h => c.apply Changed.before (before cs h)

/-- Every step lists no function and drops none. -/
def allEmpty (cs : List Step) : Bool := cs.all emptyStep

end Fe.Sonatina.Stage3.Place.Group

namespace Fe.Sonatina.Stage3.Place.Mem

open Fe.Sonatina Fe.Sonatina.H

/-- The steps of the memory legalization and the raw memory cleanup after it, in the order the compiler runs them: what
    each changed, as it stood before the step; the cleanup is the twenty-two passes of `Group.rawPasses` (places 44 to
    65), one step each (`Group.Step`). -/
structure Rec where
  legalizeEdgeSplit : Pre.Changed
  memLegalize : Pre.Changed
  memCfgCleanup : Pre.Changed
  rawMemoryCleanup : List Group.Step
  deriving Repr, DecidableEq

/-- No step changed a function. -/
def Rec.isEmpty (m : Rec) : Bool :=
  m.legalizeEdgeSplit.isEmpty && m.memLegalize.isEmpty && m.memCfgCleanup.isEmpty &&
    Group.allEmpty m.rawMemoryCleanup

/-- The object before the memory legalization, from the object `h₀` before `fold_fresh`. -/
def Rec.before (m : Rec) (h₀ : H.Object) : H.Object :=
  m.legalizeEdgeSplit.before (m.memLegalize.before (m.memCfgCleanup.before (Group.before m.rawMemoryCleanup h₀)))

end Fe.Sonatina.Stage3.Place.Mem

namespace Fe.Sonatina.Stage3.Place.Early

open Fe.Sonatina Fe.Sonatina.H

/-- The passes after `evm_legalize`, in the order the compiler runs them: what each changed, as it
    stood before the pass (`post_validate_prune`: what it dropped).  The dead code elimination has a step per round, the
    aggregate cleanup one per pass of `Group.aggregatePasses`. -/
structure Rec where
  evmLegalizeAdce : List Pre.Changed
  evmLegalizeCfgCleanup : Pre.Changed
  postEvmLegalizeCfgCleanup : Pre.Changed
  aggregateCleanup : List Group.Step
  postValidatePrune : Prune.Dropped
  deriving Repr, DecidableEq

/-- The object before the first round of the dead code elimination, from the object `h` after the last. -/
def roundsBefore : List Pre.Changed → H.Object → H.Object
  | [], h => h
  | c :: cs, h => c.before (roundsBefore cs h)

/-- No pass changed or dropped a function. -/
def Rec.isEmpty (e : Rec) : Bool :=
  e.evmLegalizeAdce.all Pre.Changed.isEmpty && e.evmLegalizeCfgCleanup.isEmpty &&
    e.postEvmLegalizeCfgCleanup.isEmpty && Group.allEmpty e.aggregateCleanup && e.postValidatePrune.isEmpty

/-- The object just after `evm_legalize`, from the object `h₀` before the memory legalization. -/
def Rec.before (e : Rec) (h₀ : H.Object) : H.Object :=
  roundsBefore e.evmLegalizeAdce (e.evmLegalizeCfgCleanup.before (e.postEvmLegalizeCfgCleanup.before
    (Group.before e.aggregateCleanup (e.postValidatePrune.before h₀))))

end Fe.Sonatina.Stage3.Place.Early

namespace Fe.Sonatina.Stage3.Place.Early.Front

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place.Early.Head

/-- Passes 1 to 13, in the order the compiler runs them: what each changed, as it stood before the pass, or why the
    reader could not say.  The first six are the constref group (`Group.constrefPasses`), one step each. -/
structure Rec where
  constref : List Group.Step
  constData : Head.Slot DChanged
  objectCombine : Head.Slot Pre.Changed
  objOutParam : Head.Slot Pre.Changed
  objByvalAbi : Head.Slot Pre.Changed
  objAbiElide : Head.Slot Pre.Changed
  objLoadStore : Head.Slot Pre.Changed
  objLower : Head.Slot DChanged
  deriving Repr

/-- The object just before the first pass, from the object `h` just before `expand_abi`. -/
def Rec.before (f : Rec) (h : H.Object) : H.Object :=
  Group.before f.constref (f.constData.apply DChanged.before (f.objectCombine.apply Pre.Changed.before (f.objOutParam.apply Pre.Changed.before (f.objByvalAbi.apply Pre.Changed.before (f.objAbiElide.apply Pre.Changed.before (f.objLoadStore.apply Pre.Changed.before (f.objLower.apply DChanged.before h)))))))

/-- A step that lists no function. -/
def emptyP : Head.Slot Pre.Changed → Bool
  | .step c => c.isEmpty
  | .unread _ => false

/-- A step that lists no function and changes no declarations. -/
def emptyD : Head.Slot DChanged → Bool
  | .step c => c.changed.isEmpty && c.declsInit.isNone && c.declsRuntime.isNone
  | .unread _ => false

end Fe.Sonatina.Stage3.Place.Early.Front

namespace Fe.Sonatina.Stage3.Place.PairStep

open Fe.Sonatina Fe.Sonatina.H

/-- Each function of `pre` is the function of its name in `S'`, or `chk` accepts the pair. -/
def secCheckUpdateWith (chk : HSection → HFunc → HFunc → Bool) (S' : HSection) (pre : List HFunc) :
    Bool :=
  pre.all fun f => match S'.module.func? f.name with
    | none => false
    | some f' => decide (f' = f) || chk S' f f'

/-- Both sections of `h'`, with the functions `init` and `runtime` put back, are checked. -/
def checkUpdateWith (chk : HSection → HFunc → HFunc → Bool) (h' : H.Object) (init runtime : List HFunc) :
    Bool :=
  secCheckUpdateWith chk h'.init init && secCheckUpdateWith chk h'.runtime runtime

end Fe.Sonatina.Stage3.Place.PairStep

namespace Fe.Sonatina.Stage3.Place.Select

open Fe.Sonatina.H

/-- The module a sidecar compiles and the entries of its object's two sections. -/
structure Handover where
  module : HModule
  initEntry : String
  runtimeEntry : String
  deriving Repr

end Fe.Sonatina.Stage3.Place.Select
