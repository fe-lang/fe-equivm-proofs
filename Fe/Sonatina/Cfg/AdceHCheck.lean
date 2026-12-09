import Fe.Sonatina.H.Layout

/-!
# Lightweight H ADCE checker definitions

Pure executable definitions for `AdceH.mergeOk`, `AdceH.rmInstS`, `AdceH.checkFuncS`, and
`AdceH.checkFunc`, with no dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg.AdceH

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Stage3.Place

inductive Merge {α : Type} (rm : α → Prop) : List α → List α → Prop
  | last {ds : List α} : (∀ d ∈ ds, rm d) → Merge rm [] ds
  | cons {ds : List α} {a : α} {out inp : List α} :
      (∀ d ∈ ds, rm d) → Merge rm out inp → Merge rm (a :: out) (ds ++ a :: inp)

def mergeOk {α : Type} [DecidableEq α] (rm : α → Bool) : List α → List α → Bool
  | [], [] => true
  | [], _ :: _ => false
  | a :: inp, [] => rm a && mergeOk rm inp []
  | a :: inp, o :: out =>
    if a = o then mergeOk rm inp out else rm a && mergeOk rm inp (o :: out)

theorem mergeOk_spec {α : Type} [DecidableEq α] {rm : α → Bool} :
    ∀ {inp out : List α}, mergeOk rm inp out = true → Merge (fun a => rm a = true) out inp
  | [], [], _ => .last (ds := []) (fun _ h => nomatch h)
  | [], _ :: _, h => by simp [mergeOk] at h
  | a :: inp, [], h => by
    simp only [mergeOk, Bool.and_eq_true] at h
    cases mergeOk_spec h.2 with
    | last hds =>
      exact .last (fun d hd => by
        rcases List.mem_cons.mp hd with rfl | hd
        · exact h.1
        · exact hds d hd)
  | a :: inp, o :: out, h => by
    simp only [mergeOk] at h
    split at h
    · next hao =>
      subst hao
      exact .cons (ds := []) (fun _ h => nomatch h) (mergeOk_spec h)
    · simp only [Bool.and_eq_true] at h
      cases mergeOk_spec h.2 with
      | cons hds hm =>
        exact .cons (fun d hd => by
          rcases List.mem_cons.mp hd with rfl | hd
          · exact h.1
          · exact hds d hd) hm

def mergeWhy {α : Type} [DecidableEq α] (rm : α → Bool) (why : α → String) :
    List α → List α → Option String
  | [], [] => none
  | [], _ :: _ => some "the output has an element the input lacks, or in another order"
  | a :: inp, [] => if rm a then mergeWhy rm why inp [] else some (why a)
  | a :: inp, o :: out =>
    if a = o then mergeWhy rm why inp out
    else if rm a then mergeWhy rm why inp (o :: out) else some (why a)

def opTy (decls : List (Nat × Ty)) : Operand → Option Ty
  | .var x => decls.lookup x
  | .imm bits _ => some (.int bits)

def scalarOp (decls : List (Nat × Ty)) (o : Operand) : Bool := (opTy decls o).any Ty.value

def argOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) : AggArg → Bool
  | .op (.var x) => decide (decls.lookup x = some τ)
  | .op (.imm b v) => (H.Val.int b v).fitsIn structs τ
  | .zero t => decide (t = τ) && !Ty.value t && !Ty.isObjRef t && (H.Val.zeroOf structs sizeFuel t).isSome

def gepDst (τ : Ty) : Bool := match τ with
  | .ptr _ => true
  | .int n => n == 256
  | _ => false

def aggMakeOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ ty : Ty)
    (args : List AggArg) : Bool :=
  match ty.fieldTys structs with
  | some tys => decide (τ = ty) && (Ty.hType structs sizeFuel ty || Ty.vType structs sizeFuel ty) &&
      args.length == tys.length &&
      (args.zip tys).all fun p => argOk structs decls p.2 p.1
  | none => false

def extractOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty)
    (a : Operand) (k : Nat) : Bool :=
  match (opTy decls a).bind (·.fieldTys structs) with
  | some tys => decide (tys[k]? = some τ)
  | none => false

def mloadOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ ty : Ty)
    (a : Operand) : Bool :=
  scalarOp decls a && decide (τ = ty) && Ty.hType structs sizeFuel ty

def immOk : Operand → Bool
  | .imm b v => decide (v < 2 ^ b)
  | .var _ => true

def valOp (decls : List (Nat × Ty)) (o : Operand) : Bool := (opTy decls o).any Ty.value && immOk o

def opBits (decls : List (Nat × Ty)) (o : Operand) : Option Nat := (opTy decls o).map Ty.bits

def gepPathOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) :
    Ty → List Operand → Bool
  | _, [] => true
  | .ptr elem, i :: rest | .array elem _, i :: rest =>
    valOp decls i && (H.sizeOf structs H.sizeFuel elem).isSome && gepPathOk structs decls elem rest
  | .struct name, .imm _ k :: rest =>
    match structs.lookup name with
    | some fields =>
      match fields[k]? with
      | some field =>
        ((fields.take k).foldlM (fun acc t => (acc + ·) <$> H.sizeOf structs H.sizeFuel t) 0).isSome &&
          gepPathOk structs decls field rest
      | none => false
    | none => false
  | _, _ => false

def gepOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ pt : Ty)
    (base : Operand) (idxs : List Operand) : Bool :=
  scalarOp decls base && gepDst τ && gepPathOk structs decls (.ptr pt) idxs

def dstInt (τ : Ty) (n : Nat) : Bool :=
  decide (τ = .int n) || (n == 256 && match τ with | .ptr _ => true | _ => false)

def wideOp : BinOp → Bool
  | .evmExp | .evmByte | .evmSignExtend => true
  | _ => false

def binOk (decls : List (Nat × Ty)) (τ : Ty) (op : BinOp) (a b : Operand) : Bool :=
  !op.generic && valOp decls a && valOp decls b && opBits decls a == opBits decls b &&
    match opBits decls a with
    | some n => dstInt τ n && (n == 256 || !wideOp op)
    | none => false

def cmpOk (decls : List (Nat × Ty)) (τ : Ty) (a b : Operand) : Bool :=
  valOp decls a && valOp decls b && opBits decls a == opBits decls b && decide (τ = .int 1)

def isZeroOk (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) : Bool :=
  valOp decls a && decide (τ = .int 1)

def unOk (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) : Bool :=
  valOp decls a && match opBits decls a with
    | some n => dstInt τ n
    | none => false

def castOk (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) (ty : Ty) : Bool :=
  valOp decls a && Ty.value ty && decide (τ = ty)

def truncOk (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) (ty : Ty) : Bool :=
  valOp decls a && Ty.value ty && decide (τ = ty) && (ty matches .int _)

def selectOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty)
    (c a b : Operand) : Bool :=
  valOp decls c && Ty.value τ && argOk structs decls τ (.op a) && argOk structs decls τ (.op b)

def blackBoxOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty)
    (a : Operand) : Bool :=
  Ty.value τ && argOk structs decls τ (.op a)

def ovfOk (decls : List (Nat × Ty)) (τ₁ τ₂ : Ty) (a b : Operand) : Bool :=
  valOp decls a && valOp decls b && opBits decls a == opBits decls b && decide (τ₂ = .int 1) &&
    match opBits decls a with
    | some n => decide (τ₁ = .int n)
    | none => false

def evmReadOp : EvmOp → Bool
  | .address | .origin | .caller | .callValue | .calldataSize | .codeSize | .gasPrice
  | .returnDataSize | .coinbase | .timestamp | .number | .prevRandao | .gasLimit | .chainId
  | .selfBalance | .baseFee | .blobBaseFee | .balance | .calldataLoad | .extCodeSize | .extCodeHash
  | .blockHash | .blobHash | .codeLoad | .sload | .tload | .addMod | .mulMod => true
  | _ => false

def evmOk (decls : List (Nat × Ty)) (τ : Ty) (eop : EvmOp) (args : List Operand) : Bool :=
  (evmReadOp eop || decide (eop = .mload) || decide (eop = .keccak256)) &&
    eop.arity.map (·.1) == some args.length && args.all (valOp decls) && dstInt τ 256

def keccakWordsOk (decls : List (Nat × Ty)) (τ : Ty) (ws : List Operand) : Bool :=
  ws.all (valOp decls) && dstInt τ 256

def constRefOk (structs : List (String × List Ty)) (globals : List HGlobal) (τ ty : Ty) (g : String) :
    Bool :=
  decide (τ = .constRef ty) && (globals.find? (·.name == g)).any (·.ty == ty) &&
    Ty.constData structs sizeFuel ty

def projIdx : Operand → Option Nat
  | .imm b v => if v < 2 ^ (b - 1) then some v else none
  | .var _ => none

def constProjOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ baseTy : Ty)
    (base : Operand) (idxs : List Operand) : Bool :=
  decide (opTy decls base = some (.constRef baseTy)) &&
    match idxs.mapM projIdx with
    | some ks => !ks.isEmpty && match constProjTy structs baseTy ks with
      | some fty => decide (τ = .constRef fty)
      | none => false
    | none => false

def constIndexOk (decls : List (Nat × Ty)) (τ baseTy : Ty) (base idx : Operand) : Bool :=
  decide (opTy decls base = some (.constRef baseTy)) && valOp decls idx &&
    match baseTy with
    | .array elem _ => decide (τ = .constRef elem)
    | _ => false

def constLoadOk (structs : List (String × List Ty)) (globals : List HGlobal) (S : List FoldRules.SEntry) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, τ)], .constLoad ty (.var x) =>
    decide (τ = ty) && Ty.constData structs sizeFuel ty && match S.find? (·.x == x) with
    | some q => decide (q.r.ty = ty) && match globals.find? (·.name == q.r.g) with
      | some gl => match H.evalConstPath structs gl.ty gl.init q.r.path with
        | .ok leafTy init => decide (leafTy = ty) && (H.ginitToVal structs sizeFuel ty init).isSome
        | .oob => true
        | .invalid => false
      | none => false
    | none => false
  | _, _ => false

def refDst (τ : Ty) : Bool :=
  match τ with
  | .ptr _ | .objRef _ => true
  | .int n => n == 256
  | _ => false

def objOp (decls : List (Nat × Ty)) (o : Operand) : Bool :=
  (opTy decls o).any fun t => Ty.value t || Ty.isObjRef t

def objProjOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ baseTy : Ty) (base : Operand)
    (idxs : List Operand) : Bool :=
  objOp decls base && refDst τ && gepPathOk structs decls (.ptr baseTy) (.imm 256 0 :: idxs)

def objIndexOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ baseTy : Ty) (base idx : Operand) :
    Bool :=
  objOp decls base && refDst τ && (baseTy matches .array _ _) &&
    gepPathOk structs decls (.ptr baseTy) [.imm 256 0, idx]

def objLoadOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ ty : Ty) (obj : Operand) : Bool :=
  objOp decls obj && decide (τ = ty) &&
    (Ty.hType structs sizeFuel ty || Ty.vType structs sizeFuel ty && (H.sizeOf structs sizeFuel ty).any (· != 0))

def enumMakeOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (name : String) (variant : Nat)
    (args : List AggArg) : Bool :=
  decide (τ = .enum name) && match enumEntry structs name, structs.lookup (variantName name variant) with
    | some (tb, vs), some tys => decide (variant < vs.length) && decide (variant < 2 ^ tb) &&
        args.length == tys.length && (args.zip tys).all fun p => argOk structs decls p.2 p.1
    | _, _ => false

def enumTagOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) : Bool :=
  match opTy decls a with
  | some (.enum name) => (enumEntry structs name).any fun e => decide (τ = .int e.1)
  | _ => false

def enumIsVariantOk (decls : List (Nat × Ty)) (τ : Ty) (a : Operand) : Bool :=
  match opTy decls a with
  | some (.enum _) => decide (τ = .int 1)
  | _ => false

def enumExtractOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (a : Operand)
    (variant k : Nat) : Bool :=
  match opTy decls a with
  | some (.enum name) => match structs.lookup (variantName name variant) with
    | some tys => decide (tys[k]? = some τ)
    | none => false
  | _ => false

def enumProjOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (name : String) (obj : Operand)
    (variant k : Nat) : Bool :=
  objOp decls obj && refDst τ && (enumFieldOffset structs (H.sizeOf structs H.sizeFuel) name variant k).isSome

def enumAssertRefOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (name : String)
    (obj : Operand) : Bool :=
  (opTy decls obj).any refDst && immOk obj && refDst τ && (enumEntry structs name).isSome

def enumGetTagOk (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (τ : Ty) (name : String)
    (obj : Operand) : Bool :=
  objOp decls obj && (enumEntry structs name).any fun e => decide (τ = .int e.1)

def rmInstS (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (decls : List (Nat × Ty)) (s : HStmt) : Bool :=
  match s.dsts, s.inst with
  | [(_, τ)], .aggMake ty args => aggMakeOk structs decls τ ty args
  | [(_, τ)], .extractConst a k => extractOk structs decls τ a k
  | [(_, τ)], .base (.mload a ty) => mloadOk structs decls τ ty a
  | [(_, τ)], .gep (.ptr pt) base idxs => gepOk structs decls τ pt base idxs
  | [(_, τ)], .truncNuw a ty => truncOk decls τ a ty
  | [(_, τ)], .base (.bin op a b) => binOk decls τ op a b
  | [(_, τ)], .base (.cmp _ a b) => cmpOk decls τ a b
  | [(_, τ)], .base (.isZero a) => isZeroOk decls τ a
  | [(_, τ)], .base (.not a) | [(_, τ)], .base (.neg a) => unOk decls τ a
  | [(_, τ)], .base (.cast _ a ty) => castOk decls τ a ty
  | [(_, τ)], .base (.select c a b) => selectOk structs decls τ c a b
  | [(_, τ)], .base (.blackBox a) => blackBoxOk structs decls τ a
  | [(_, τ₁), (_, τ₂)], .base (.ovf _ a b) => ovfOk decls τ₁ τ₂ a b
  | [(_, τ₁), (_, τ₂)], .divOvf _ a b => ovfOk decls τ₁ τ₂ a b
  | [(_, τ)], .base (.evm eop args) => evmOk decls τ eop args
  | [(_, τ)], .base (.keccakWords ws) => keccakWordsOk decls τ ws
  | [(_, τ)], .constRef ty g => constRefOk structs globals τ ty g
  | [(_, τ)], .constProj baseTy base idxs => constProjOk structs decls τ baseTy base idxs
  | [(_, τ)], .constIndex baseTy base idx => constIndexOk decls τ baseTy base idx
  | [(_, τ)], .base (.symAddr n) => decide (τ = .int 256) && syms.contains n
  | [(_, τ)], .objProj baseTy base idxs => objProjOk structs decls τ baseTy base idxs
  | [(_, τ)], .objIndex baseTy base idx => objIndexOk structs decls τ baseTy base idx
  | [(_, τ)], .objLoad ty obj => objLoadOk structs decls τ ty obj
  | [(_, τ)], .enumMake name variant args => enumMakeOk structs decls τ name variant args
  | [(_, τ)], .enumTag a => enumTagOk structs decls τ a
  | [(_, τ)], .enumIsVariant a _ => enumIsVariantOk decls τ a
  | [(_, τ)], .enumExtract a variant k => enumExtractOk structs decls τ a variant k
  | [(_, τ)], .enumProj name obj variant k => enumProjOk structs decls τ name obj variant k
  | [(_, τ)], .enumAssertVariantRef name obj _ => enumAssertRefOk structs decls τ name obj
  | [(_, τ)], .enumGetTag name obj => enumGetTagOk structs decls τ name obj
  | [(_, τ)], .bswap a => unOk decls τ a
  | _, _ => false

def rmInst (structs : List (String × List Ty)) (globals : List HGlobal) (decls : List (Nat × Ty))
    (s : HStmt) : Bool :=
  rmInstS structs globals [] decls s

theorem rmInst_eq {structs : List (String × List Ty)} {globals : List HGlobal}
    {decls : List (Nat × Ty)} {s : HStmt} :
    rmInst structs globals decls s = rmInstS structs globals [] decls s := rfl

def _root_.Fe.Sonatina.H.HSection.declared (S : HSection) : List String :=
  (S.symbols.map (·.1)).filter fun n => (S.symbols.lookup n).any fun p => decide (p.1 < 2 ^ 256)

def rmPhi (structs : List (String × List Ty)) (decls : List (Nat × Ty)) (φ : Phi) : Bool :=
  φ.incoming.all fun q => argOk structs decls φ.ty (.op q.1)

def blockOk (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String) (S : List FoldRules.SEntry)
    (decls : List (Nat × Ty)) (fresh : Nat → Bool) (b b' : HBlock) : Bool :=
  b'.id == b.id && decide (b'.term = b.term) &&
    mergeOk (fun φ => rmPhi structs decls φ && fresh φ.dst) b.phis b'.phis &&
    mergeOk (fun s => (rmInstS structs globals syms decls s || constLoadOk structs globals S s) && s.dsts.all fun d => fresh d.1)
      b.body b'.body

def checkFuncS (structs : List (String × List Ty)) (globals : List HGlobal) (syms : List String)
    (f f' : HFunc) : Bool :=
  if f'.name != f.name || f'.blocks.length != f.blocks.length then false else
  let decls := f.decls
  let hasCL := f.blocks.any fun b => b.body.any fun s => match s.inst with | .constLoad _ _ => true | _ => false
  let S := if hasCL then SccpLoad.refsOf structs f else []
  let ids := f'.idSet
  hPre f && decide (f'.params = f.params) && decide (f'.rets = f.rets) &&
    (f'.blocks.zip f.blocks).all fun p =>
      blockOk structs globals syms S decls (fun x => (ids.find? x).isNone) p.2 p.1

def checkFunc (structs : List (String × List Ty)) (globals : List HGlobal) (f f' : HFunc) : Bool :=
  checkFuncS structs globals [] f f'

end Fe.Sonatina.Cfg.AdceH
