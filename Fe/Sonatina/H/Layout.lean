import Fe.Sonatina.H.Skel

/-!
# Lightweight H values, type layout, constant data paths, RPO, and static ref inference

Pure executable definitions extracted from `H/Value.lean`, `H/Memory.lean`, `H/Inst.lean`,
`Cfg/RangeHint.lean`, and `Cfg/StaticRef.lean` with no dependency on `Interp`, `EVMLean`, or
`Mathlib`.
-/

namespace Fe.Sonatina.H

open Fe.Sonatina

deriving instance DecidableEq for HInst
deriving instance DecidableEq for HTerm
deriving instance DecidableEq for HStmt
deriving instance DecidableEq for HBlock
deriving instance DecidableEq for HFunc
deriving instance DecidableEq for HModule
deriving instance DecidableEq for HSection
deriving instance DecidableEq for Object

/-- A request rounded up to whole words, in the naturals. -/
def align32 (n : Nat) : Nat := (n + 31) / 32 * 32

/-- A value of H (§3.2). -/
inductive Val where
  | int (bits value : Nat)
  | ptr (b off : Nat)
  | agg (fields : List Val)
  | cref (ty : Ty) (global : String) (path : List Nat)
  deriving Repr, Inhabited

mutual
def Val.decEq : (a b : Val) → Decidable (a = b)
  | .int b₁ v₁, .int b₂ v₂ =>
    if h : b₁ = b₂ ∧ v₁ = v₂ then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl⟩))
  | .ptr b₁ o₁, .ptr b₂ o₂ =>
    if h : b₁ = b₂ ∧ o₁ = o₂ then isTrue (by obtain ⟨rfl, rfl⟩ := h; rfl)
    else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl⟩))
  | .agg as, .agg bs =>
    match Val.decEqList as bs with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (fun e => h (Val.agg.inj e))
  | .cref t₁ g₁ p₁, .cref t₂ g₂ p₂ =>
    if h : t₁ = t₂ ∧ g₁ = g₂ ∧ p₁ = p₂ then isTrue (by obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
    else isFalse (fun e => h (by cases e; exact ⟨rfl, rfl, rfl⟩))
  | .int .., .ptr .. | .int .., .agg _ | .ptr .., .int .. | .ptr .., .agg _
  | .agg _, .int .. | .agg _, .ptr .. | .int .., .cref .. | .ptr .., .cref ..
  | .agg _, .cref .. | .cref .., .int .. | .cref .., .ptr .. | .cref .., .agg _ =>
    isFalse (fun e => Val.noConfusion e)

def Val.decEqList : (as bs : List Val) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | a :: as, b :: bs =>
    match Val.decEq a b with
    | isTrue h =>
      match Val.decEqList as bs with
      | isTrue h' => isTrue (h ▸ h' ▸ rfl)
      | isFalse h' => isFalse (fun e => h' (List.cons.inj e).2)
    | isFalse h => isFalse (fun e => h (List.cons.inj e).1)
end

instance : DecidableEq Val := Val.decEq

def Val.isScalar : Val → Bool
  | .agg _ | .cref .. => false
  | _ => true

def Val.isPtr : Val → Bool
  | .ptr _ _ => true
  | _ => false

def Val.word (addr : Nat → Nat) : Val → Nat
  | .int _ v => v
  | .ptr b o => (addr b + o) % 2 ^ 256
  | .agg _ | .cref .. => 0

def Val.bits : Val → Nat
  | .int bits _ => bits
  | .ptr _ _ => 256
  | .agg _ | .cref .. => 0

def widths : List Nat := [1, 8, 16, 32, 64, 128, 256]

def Ty.value : Ty → Bool
  | .int n => widths.contains n
  | .ptr _ => true
  | _ => false

def Ty.isObjRef : Ty → Bool
  | .objRef _ => true
  | _ => false

def Val.fits : Val → Ty → Bool
  | .int bits v, .int n => bits == n && decide (v < 2 ^ n)
  | .int bits v, .ptr _ | .int bits v, .objRef _ => bits == 256 && decide (v < 2 ^ 256)
  | .ptr _ o, .int n => n == 256 && decide (o < 2 ^ 256)
  | .ptr _ o, .ptr _ | .ptr _ o, .objRef _ => decide (o < 2 ^ 256)
  | _, _ => false

def variantName (name : String) (i : Nat) : String := s!"{name}#{i}"

def tagBits (n : Nat) : Nat :=
  if n ≤ 2 then 1 else if n ≤ 2 ^ 8 then 8 else if n ≤ 2 ^ 16 then 16 else if n ≤ 2 ^ 32 then 32
  else if n ≤ 2 ^ 64 then 64 else 256

def namesEntry (name : String) : String := s!"{name}#names"

def enumDecl (name : String) (vs : List (String × List Ty)) : List (String × List Ty) :=
  (name, .int (tagBits vs.length) :: (List.range vs.length).map fun i => .struct (variantName name i)) ::
    (namesEntry name, vs.map fun (v, _) => .struct v) ::
    vs.zipIdx.map fun ((_, tys), i) => (variantName name i, tys)

def enumEntry (structs : List (String × List Ty)) (name : String) : Option (Nat × List Ty) :=
  match structs.lookup name with
  | some (.int tb :: vs) =>
    if !vs.isEmpty && tb == tagBits vs.length &&
        vs == (List.range vs.length).map (fun i => Ty.struct (variantName name i)) &&
        (List.range vs.length).all (fun i => (structs.lookup (variantName name i)).isSome) &&
        ((structs.lookup (namesEntry name)).map (·.length)) == some vs.length
    then some (tb, vs) else none
  | _ => none

def enumVariants (structs : List (String × List Ty)) (name : String) : Option (List (List Ty)) :=
  (enumEntry structs name).bind fun (_, vs) => vs.mapM fun
    | .struct v => structs.lookup v
    | _ => none

def enumTagBits (structs : List (String × List Ty)) (name : String) : Option Nat :=
  (enumEntry structs name).map (·.1)

def enumVariantNames (structs : List (String × List Ty)) (name : String) : Option (List String) :=
  (enumEntry structs name).bind fun _ => (structs.lookup (namesEntry name)).bind (·.mapM fun
    | .struct v => some v
    | _ => none)

def enumVariantIndex (structs : List (String × List Ty)) (name v : String) : Option Nat :=
  (enumVariantNames structs name).bind (·.idxOf? v)

def allVariantNames (structs : List (String × List Ty)) : List String :=
  (structs.filterMap fun (n, _) => enumVariantNames structs n).flatten.eraseDups

def enumFieldOffset (structs : List (String × List Ty)) (sz : Ty → Option Nat) (name : String)
    (variant idx : Nat) : Option Nat := do
  let (_, vs) ← enumEntry structs name
  if variant < vs.length then
    let tys ← structs.lookup (variantName name variant)
    let _ ← tys[idx]?
    let sizes ← (tys.take idx).mapM sz
    return 32 + sizes.foldl (· + ·) 0
  else none

def Val.enumParts : Val → Option (Nat × Nat × List Val)
  | .agg [.int bits t, .agg fs] => some (bits, t, fs)
  | _ => none

def enumShape (structs : List (String × List Ty)) (ty : Ty) (fs : List Val) : Option (List Ty) :=
  match ty, fs with
  | .enum name, .int _ t :: _ => match enumEntry structs name with
    | some (tb, vs) => if t < vs.length then some [.int tb, vs[t]!] else none
    | none => none
  | _, _ => none

def _root_.Fe.Sonatina.Ty.fieldTys (structs : List (String × List Ty)) : Ty → Option (List Ty)
  | .struct name => structs.lookup name
  | .array elem len => some (List.replicate len elem)
  | _ => none

mutual
def Val.fitsIn (structs : List (String × List Ty)) : Val → Ty → Bool
  | .int bits v, .int n => bits == n && decide (v < 2 ^ n)
  | .int bits v, .ptr _ | .int bits v, .objRef _ => bits == 256 && decide (v < 2 ^ 256)
  | .ptr _ o, .int n => n == 256 && decide (o < 2 ^ 256)
  | .ptr _ o, .ptr _ | .ptr _ o, .objRef _ => decide (o < 2 ^ 256)
  | .agg fs, .enum name => match enumShape structs (.enum name) fs with
    | some tys => Val.fitsEach structs fs tys
    | none => false
  | .agg fs, ty => match ty.fieldTys structs with
    | some tys => Val.fitsEach structs fs tys
    | none => false
  | .cref ty _ _, .constRef ty' => ty == ty'
  | _, _ => false

def Val.fitsEach (structs : List (String × List Ty)) : List Val → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => v.fitsIn structs t && Val.fitsEach structs vs ts
  | _, _ => false
end

theorem Val.fitsIn_agg_of_ne_enum {structs : List (String × List Ty)} {fs : List Val} {ty : Ty}
    (h : ∀ n, ty ≠ .enum n) : (Val.agg fs).fitsIn structs ty =
      match ty.fieldTys structs with
      | some tys => Val.fitsEach structs fs tys
      | none => false := by
  cases ty <;> first | exact absurd rfl (h _) | simp [Val.fitsIn]

theorem Val.fitsIn_agg_of_fieldTys {structs : List (String × List Ty)} {fs : List Val} {ty : Ty}
    {tys : List Ty} (hf : ty.fieldTys structs = some tys) :
    (Val.agg fs).fitsIn structs ty = Val.fitsEach structs fs tys := by
  rw [Val.fitsIn_agg_of_ne_enum fun n he => by subst he; simp [Ty.fieldTys] at hf, hf]

theorem Ty.ne_enum_of_fieldTys {structs : List (String × List Ty)} {ty : Ty} {tys : List Ty}
    (h : ty.fieldTys structs = some tys) : ∀ n, ty ≠ .enum n := by
  intro n he; subst he; simp [Ty.fieldTys] at h

theorem Val.fitsIn_of_fits {structs : List (String × List Ty)} {v : Val} {ty : Ty}
    (h : v.fits ty = true) : v.fitsIn structs ty = true := by
  cases v <;> cases ty <;> simp_all [Val.fits, Val.fitsIn]

theorem Val.fitsIn_eq_fits_of_scalar {structs : List (String × List Ty)} {v : Val}
    (h : v.isScalar = true) (ty : Ty) : v.fitsIn structs ty = v.fits ty := by
  cases v <;> cases ty <;> simp_all [Val.fits, Val.fitsIn, Val.isScalar]

theorem Val.fitsIn_eq_fits_of_value {structs : List (String × List Ty)} {ty : Ty}
    (h : Ty.value ty = true) (v : Val) : v.fitsIn structs ty = v.fits ty := by
  cases v <;> cases ty <;> simp_all [Val.fits, Val.fitsIn, Ty.value, Ty.fieldTys]

theorem Val.isScalar_of_fits {v : Val} {ty : Ty} (h : v.fits ty = true) : v.isScalar = true := by
  cases v <;> simp_all [Val.fits, Val.isScalar]

def Ty.hType (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int n => widths.contains n
  | _, .ptr _ | _, .objRef _ => true
  | 0, _ => false
  | fuel + 1, .struct name => match structs.lookup name with
    | some tys => tys.all fun t => Ty.hType structs fuel t
    | none => false
  | fuel + 1, .array elem _ => Ty.hType structs fuel elem
  | _ + 1, _ => false

def Ty.constData (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int n => widths.contains n
  | 0, _ => false
  | fuel + 1, .struct name => match structs.lookup name with
    | some tys => tys.all fun t => Ty.constData structs fuel t
    | none => false
  | fuel + 1, .array elem _ => Ty.constData structs fuel elem
  | _ + 1, _ => false

def Ty.vType (structs : List (String × List Ty)) : Nat → Ty → Bool
  | _, .int n => widths.contains n
  | _, .ptr _ | _, .objRef _ => true
  | 0, _ => false
  | fuel + 1, .struct name => match structs.lookup name with
    | some tys => tys.all fun t => Ty.vType structs fuel t
    | none => false
  | fuel + 1, .array elem _ => Ty.vType structs fuel elem
  | fuel + 1, .enum name => match enumEntry structs name with
    | some (_, vs) => vs.all fun t => Ty.vType structs fuel t
    | none => false
  | _ + 1, _ => false

theorem Ty.vType_of_hType (structs : List (String × List Ty)) :
    ∀ (fuel : Nat) (ty : Ty), Ty.hType structs fuel ty = true → Ty.vType structs fuel ty = true
  | 0, ty, h => by cases ty <;> simp_all [Ty.hType, Ty.vType]
  | fuel + 1, ty, h => by
    cases ty with
    | int _ => simpa [Ty.hType, Ty.vType] using h
    | ptr _ | objRef _ => simp [Ty.vType]
    | struct name =>
      simp only [Ty.hType, Ty.vType] at h ⊢
      cases hl : structs.lookup name with
      | none => simp [hl] at h
      | some tys =>
        simp only [hl, List.all_eq_true] at h ⊢
        exact fun t ht => Ty.vType_of_hType structs fuel t (h t ht)
    | array e n =>
      simp only [Ty.hType, Ty.vType] at h ⊢
      exact Ty.vType_of_hType structs fuel e h
    | _ => simp [Ty.hType] at h

def Val.zeroOf (structs : List (String × List Ty)) : Nat → Ty → Option Val
  | _, .int n => if widths.contains n then some (.int n 0) else none
  | _, .ptr _ | _, .objRef _ => some (.int 256 0)
  | 0, _ => none
  | fuel + 1, .struct name => do
    let tys ← structs.lookup name
    return .agg (← tys.mapM fun t => Val.zeroOf structs fuel t)
  | fuel + 1, .array elem len => do
    let z ← Val.zeroOf structs fuel elem
    return .agg (List.replicate len z)
  | _ + 1, _ => none

/-! ## EVM memory layout (`sizeOf`, `gepOffset`) and constant-data paths -/

def sizeOf (structs : List (String × List Ty)) : Nat → Ty → Option Nat
  | _, .int _ | _, .ptr _ | _, .objRef _ => some 32
  | _, .unit => some 0
  | _, .constRef _ => none
  | 0, _ => none
  | fuel + 1, .array elem len => (sizeOf structs fuel elem).map (len * ·)
  | fuel + 1, .enum name => do
    let (_, vs) ← enumEntry structs name
    let sizes ← vs.mapM fun t => sizeOf structs fuel t
    return 32 + sizes.foldl max 0
  | fuel + 1, .struct name => do
    let fields ← structs.lookup name
    fields.foldlM (fun acc t => (acc + ·) <$> sizeOf structs fuel t) 0

def sizeFuel : Nat := 64

def gepOffset (structs : List (String × List Ty)) (word : Val → Nat) : Ty → List Val → Option Nat
  | _, [] => some 0
  | .ptr elem, i :: rest | .array elem _, i :: rest => do
    let size ← sizeOf structs sizeFuel elem
    let off ← gepOffset structs word elem rest
    return word i * size + off
  | .struct name, i :: rest => do
    let fields ← structs.lookup name
    let k := word i
    let field ← fields[k]?
    let before ← (fields.take k).foldlM (fun acc t => (acc + ·) <$> sizeOf structs sizeFuel t) 0
    let off ← gepOffset structs word field rest
    return before + off
  | _, _ :: _ => none

def Val.nonnegIdx : Val → Option Nat
  | .int bits n => if n < 2 ^ (bits - 1) then some n else none
  | _ => none

inductive CPathRes where
  | ok (ty : Ty) (init : GInit)
  | oob
  | invalid
  deriving Repr, DecidableEq

def evalConstPath (structs : List (String × List Ty)) : Ty → GInit → List Nat → CPathRes
  | ty, init, [] => .ok ty init
  | .struct name, .struct fields, k :: rest =>
    match structs.lookup name with
    | some ftys =>
      match ftys[k]?, fields[k]? with
      | some fty, some finit => evalConstPath structs fty finit rest
      | _, _ => .invalid
    | none => .invalid
  | .array elem len, .array items, k :: rest =>
    if items.length != len then .invalid
    else if h : k < items.length then evalConstPath structs elem items[k] rest
    else .oob
  | _, _, _ :: _ => .invalid

def ginitToVal (structs : List (String × List Ty)) : Nat → Ty → GInit → Option Val
  | _, .int bits, .int n =>
    if widths.contains bits && intFits bits n then some (.int bits (wrap bits n)) else none
  | 0, _, _ => none
  | fuel + 1, .array elem len, .array items =>
    if items.length == len then .agg <$> items.mapM (ginitToVal structs fuel elem) else none
  | fuel + 1, .struct name, .struct fields => do
    let ftys ← structs.lookup name
    if ftys.length == fields.length then
      .agg <$> (ftys.zip fields).mapM fun (t, g) => ginitToVal structs fuel t g
    else none
  | _ + 1, _, _ => none

def constProjTy (structs : List (String × List Ty)) : Ty → List Nat → Option Ty
  | ty, [] => some ty
  | .struct name, k :: rest => do
    let ftys ← structs.lookup name
    let fty ← ftys[k]?
    constProjTy structs fty rest
  | _, _ :: _ => none

def _root_.Fe.Sonatina.BinOp.generic : BinOp → Bool
  | .udiv | .sdiv | .umod | .smod => true
  | _ => false

def _root_.Fe.Sonatina.EvmOp.arity : EvmOp → Option (Nat × Nat)
  | .address | .origin | .caller | .callValue | .calldataSize | .codeSize | .gasPrice
  | .returnDataSize | .coinbase | .timestamp | .number | .prevRandao | .gasLimit | .chainId
  | .selfBalance | .baseFee | .blobBaseFee | .gas => some (0, 1)
  | .balance | .calldataLoad | .extCodeSize | .extCodeHash | .blockHash | .blobHash | .codeLoad
  | .mload | .sload | .tload => some (1, 1)
  | .keccak256 => some (2, 1)
  | .mstore | .sstore | .tstore | .mstore8 => some (2, 0)
  | .calldataCopy | .codeCopy | .returnDataCopy | .mcopy => some (3, 0)
  | .extCodeCopy => some (4, 0)
  | .create | .addMod | .mulMod => some (3, 1)
  | .create2 => some (4, 1)
  | .call | .callCode => some (7, 1)
  | .staticCall | .delegateCall => some (6, 1)
  | .log k => if k ≤ 4 then some (k + 2, 0) else none
  | .msize => none

def HModule.update (M : HModule) (fs : List HFunc) : HModule :=
  { M with funcs := M.funcs.map fun g => (fs.find? (·.name == g.name)).getD g }

theorem HModule.update_func? (M : HModule) (fs : List HFunc) (name : String) :
    (M.update fs).func? name =
      (M.func? name).map fun g => (fs.find? (·.name == g.name)).getD g := by
  unfold HModule.update HModule.func?
  rw [List.find?_map]
  congr 2
  funext g
  simp only [Function.comp]
  cases h : fs.find? (·.name == g.name) with
  | none => rfl
  | some r =>
    have := List.find?_some h
    simp only [beq_iff_eq] at this
    simp [this]

@[simp] theorem HModule.update_structs (M : HModule) (fs : List HFunc) :
    (M.update fs).structs = M.structs := rfl

@[simp] theorem HModule.update_fixedLimit (M : HModule) (fs : List HFunc) :
    (M.update fs).fixedLimit = M.fixedLimit := rfl

@[simp] theorem HModule.update_globals (M : HModule) (fs : List HFunc) :
    (M.update fs).globals = M.globals := rfl

def HSection.update (S : HSection) (fs : List HFunc) : HSection :=
  { S with module := S.module.update fs }

@[simp] theorem HSection.update_entry (S : HSection) (fs : List HFunc) :
    (S.update fs).entry = S.entry := rfl

@[simp] theorem HSection.update_symbols (S : HSection) (fs : List HFunc) :
    (S.update fs).symbols = S.symbols := rfl

def _root_.Fe.Sonatina.EvmOp.memFree : EvmOp → Bool
  | .mload | .mstore | .mstore8 | .keccak256 | .mcopy | .log _ | .calldataCopy | .codeCopy
  | .extCodeCopy | .returnDataCopy | .create | .create2 | .call | .staticCall | .delegateCall
  | .callCode | .msize => false
  | _ => true

def HTerm.relabel (g : Nat → Nat) : HTerm → HTerm
  | .base (.jump d) => .base (.jump (g d))
  | .base (.br c nz z) => .base (.br c (g nz) (g z))
  | .base (.brTable s d cs) => .base (.brTable s (d.map g) (cs.map fun c => (c.1, g c.2)))
  | t => t

end Fe.Sonatina.H

namespace Fe.Sonatina.Cfg

open Fe.Sonatina Fe.Sonatina.Steps

def hWhy (f : H.HFunc) : Option (String × String) :=
  let F := f.skel
  if !F.cfgOk then some ("cfg", f.name)
  else
    let T := domTree F
    if !T.valid F then some ("dom", f.name)
    else if !distinct ((defList F).map (·.1)) then some ("duplicateDef", f.name)
    else
      let D := defsOf F
      let useWhy (b k : Nat) : Operand → Option String
        | .var v => if useOk D T b k (.var v) then none else match D.find? v with
          | none => some "undeclared"
          | some (.stmt d _) => some (if d == b then "useBeforeDef" else "notDominated")
          | _ => some "notDominated"
        | _ => none
      F.blocks.findSome? fun blk =>
        if (T.reach.find? blk.id).isNone then none else
          (blk.phis.findSome? fun φ => φ.incoming.findSome? fun op =>
            if (T.reach.find? op.2).isNone || phiUseOk D T op.2 op.1 then none
            else some ("phiOperand", s!"{f.name} block{blk.id} phi v{φ.dst} from block{op.2}"))
          <|> (blk.body.zipIdx.findSome? fun (s, k) => s.inst.args.findSome? fun o =>
            (useWhy blk.id k o).map fun r => (r, s!"{f.name} block{blk.id} statement {k}"))
          <|> (blk.term.args.findSome? fun o =>
            (useWhy blk.id blk.body.length o).map fun r =>
              (r, s!"{f.name} block{blk.id} terminator"))

end Fe.Sonatina.Cfg

namespace Fe.Sonatina.Cfg.RangeH

open Fe.Sonatina Fe.Sonatina.H

/-- The blocks that end in an edge to `b`. -/
def predsOf (f : HFunc) (b : Nat) : List HBlock := f.blocks.filter fun p => b ∈ p.term.succs

/-- Depth first search: the finish order consed, so that it is the reverse postorder. -/
def dfs (succ : Nat → List Nat) : Nat → List (Nat × Bool) → Steps.NatMap Unit → List Nat → List Nat
  | 0, _, _, post => post
  | _, [], _, post => post
  | fuel + 1, (b, true) :: st, vis, post => dfs succ fuel st vis (b :: post)
  | fuel + 1, (b, false) :: st, vis, post =>
    if (vis.find? b).isSome then dfs succ fuel st vis post
    else dfs succ fuel ((succ b).map (·, false) ++ (b, true) :: st) (vis.insert b ()) post

/-- The blocks of `f` by id: for an id, its first block, the one `HFunc.block?` finds. -/
def blockMap (f : HFunc) : Steps.NatMap HBlock := .ofListBy (·.id) f.blocks

/-- The blocks reachable from the entry, in reverse postorder, with the blocks by id `B`. -/
def rpoOf (f : HFunc) (B : Steps.NatMap HBlock) : List Nat :=
  match f.blocks.head? with
  | none => []
  | some e =>
    let n := f.blocks.length + 1
    dfs (fun b => ((B.find? b).map (·.term.succs)).getD []) (4 * n * n) [(e.id, false)] .empty []

/-- The blocks reachable from the entry, in reverse postorder. -/
def rpo (f : HFunc) : List Nat := rpoOf f (blockMap f)

end Fe.Sonatina.Cfg.RangeH

namespace Fe.Sonatina.Stage3.Place.FoldRules

open Fe.Sonatina Fe.Sonatina.H

structure SRef where
  ty : Ty
  g : String
  path : List Nat
  deriving Repr, DecidableEq

structure SEntry where
  x : Nat
  r : SRef
  s : HStmt
  deriving Repr, DecidableEq

def immIdx : Operand → Option Nat
  | .imm b n => H.Val.nonnegIdx (.int b n)
  | _ => none

def staticOf (structs : List (String × List Ty)) (S : List SEntry) (s : HStmt) : Option SRef :=
  match s.dsts, s.inst with
  | [_], .constRef ty g => some ⟨ty, g, []⟩
  | [_], .constProj bty (.var b) idxs =>
    match S.find? (·.x == b), idxs.mapM immIdx with
    | some q, some ks =>
      if q.r.ty = bty ∧ ks ≠ [] then (constProjTy structs bty ks).map fun fty => ⟨fty, q.r.g, q.r.path ++ ks⟩ else none
    | _, _ => none
  | [_], .constIndex bty (.var b) (.imm _ n) =>
    match S.find? (·.x == b) with
    | some q =>
      if q.r.ty = bty then
        match bty with
        | .array elem _ => some ⟨elem, q.r.g, q.r.path ++ [n]⟩
        | _ => none
      else none
    | none => none
  | _, _ => none

def OnlyDefS (f : HFunc) (x : Nat) (s : HStmt) : Prop :=
  (∀ d ∈ f.params, d.1 ≠ x) ∧ ∀ b ∈ f.blocks, (∀ φ ∈ b.phis, φ.dst ≠ x) ∧ ∀ s' ∈ b.body, (∀ d ∈ s'.dsts, d.1 ≠ x) ∨ s' = s

instance (f : HFunc) (x : Nat) (s : HStmt) : Decidable (OnlyDefS f x s) := by
  unfold OnlyDefS; infer_instance

def StaticWf (f : HFunc) (structs : List (String × List Ty)) (S : List SEntry) : Prop :=
  ∀ q ∈ S, OnlyDefS f q.x q.s ∧ (∃ b ∈ f.blocks, q.s ∈ b.body) ∧ (∃ w, q.s.dsts = [(q.x, w)]) ∧
    staticOf structs S q.s = some q.r

def staticWfB (f : HFunc) (structs : List (String × List Ty)) (S : List SEntry) : Bool :=
  S.all fun q => decide (OnlyDefS f q.x q.s) && f.blocks.any (fun b => b.body.any fun s' => decide (s' = q.s)) &&
    (match q.s.dsts with | [(y, _)] => y == q.x | _ => false) && decide (staticOf structs S q.s = some q.r)

theorem staticWf_of {f : HFunc} {structs : List (String × List Ty)} {S : List SEntry} (h : staticWfB f structs S = true) :
    StaticWf f structs S := by
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
  obtain ⟨⟨⟨hod, b, hb, s', hs', hse⟩, hd⟩, hst⟩ := h1
  refine ⟨hod, ⟨b, hb, by rw [← hse]; exact hs'⟩, ?_, hst⟩
  rcases hds : q.s.dsts with _ | ⟨⟨y, w⟩, _ | ⟨_, _⟩⟩ <;> simp only [hds] at hd
  · cases hd
  · simp only [beq_iff_eq] at hd
    exact ⟨w, by rw [hd]⟩
  · cases hd

def inferRefs (structs : List (String × List Ty)) (f : HFunc) : List SEntry :=
  f.blocks.foldl (fun acc b => b.body.foldl (fun acc s =>
    match s.dsts with
    | [(x, _)] =>
      match staticOf structs acc s with
      | some r => if decide (OnlyDefS f x s) then acc ++ [⟨x, r, s⟩] else acc
      | none => acc
    | _ => acc) acc) []

end Fe.Sonatina.Stage3.Place.FoldRules

namespace Fe.Sonatina.Stage3.Place.SccpLoad

open Fe.Sonatina Fe.Sonatina.H
open Fe.Sonatina.Stage3.Place.FoldRules (SEntry StaticWf inferRefs staticWfB)

def refsOf (structs : List (String × List Ty)) (f : HFunc) : List SEntry :=
  let S := inferRefs structs f
  if staticWfB f structs S then S else []

theorem refsOf_wf (structs : List (String × List Ty)) (f : HFunc) : StaticWf f structs (refsOf structs f) := by
  unfold refsOf
  simp only
  split
  · next h => exact FoldRules.staticWf_of h
  · intro q hq
    cases hq

end Fe.Sonatina.Stage3.Place.SccpLoad
