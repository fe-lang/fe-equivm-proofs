import Fe.Sonatina.Cfg.AddFreshCheck
import Fe.Sonatina.Cfg.RangeCheck
import Fe.Sonatina.Stage3.Steps.ImmFoldCheck

/-!
# Lightweight `Cae` checker definitions

Pure executable definitions for `Cae.checkWitness` and its supporting guard, flag, and `zext`/`clz`
helpers, with no dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.Cae

open Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.RangeH
open Fe.Sonatina.Steps (DomTree Def)

/-! ## Guards (`CaeGuard`) -/

/-- The guard of block `u` (`guardOf`) whose two values are in scope at `u`'s entry. -/
def scopedGuard (f : HFunc) (RW : Hint) (u : HBlock) : Option (Nat × Nat) :=
  (guardOf f RW u).bind fun (x, y) =>
    let D := Steps.defsOf f.skel
    if Steps.useOk D f.dom u.id 0 (.var x) && Steps.useOk D f.dom u.id 0 (.var y) then some (x, y) else none

/-- The blocks on the dominator chain of `b`, `b` first, at most `n` steps up. -/
def domChain (T : DomTree) : Nat → Nat → List Nat
  | 0, b => [b]
  | n + 1, b => b :: match T.idom.find? b with
    | some p => domChain T n p
    | none => []

/-- A block on the dominator chain of `blk` whose scoped guard is `(a, b)`. -/
def guardDom (f : HFunc) (RW : Hint) (blk : HBlock) (a b : Nat) : Bool :=
  (domChain f.dom f.dom.size blk.id).any fun u => match f.block? u with
    | some ublk => scopedGuard f RW ublk == some (a, b)
    | none => false

/-- `scopedGuard` using precomputed definition map and dominator tree. -/
def scopedGuardM (f : HFunc) (D : Steps.NatMap Def) (T : DomTree) (RW : Hint) (u : HBlock) : Option (Nat × Nat) :=
  (guardOf f RW u).bind fun (x, y) =>
    if Steps.useOk D T u.id 0 (.var x) && Steps.useOk D T u.id 0 (.var y) then some (x, y) else none

/-- `guardDom` using precomputed block map, definition map and dominator tree. -/
def guardDomM (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Def) (T : DomTree) (RW : Hint)
    (blk : HBlock) (a b : Nat) : Bool :=
  (domChain T T.size blk.id).any fun u => match bm.find? u with
    | some ublk => scopedGuardM f D T RW ublk == some (a, b)
    | none => false

/-! ## Flags (`CaeFlag`) -/

/-- The plain instruction of a checked one, on the same operands (`checked_arith_elim.rs`).  `smulo`'s first result is the
    product of the signed values, which this checker does not read as `mul`'s: it has none. -/
def plainOf : HInst → Option HInst
  | .base (.ovf .uaddo a b) | .base (.ovf .saddo a b) => some (.base (.bin .add a b))
  | .base (.ovf .usubo a b) | .base (.ovf .ssubo a b) => some (.base (.bin .sub a b))
  | .base (.ovf .umulo a b) => some (.base (.bin .mul a b))
  | .divOvf .udivo a b => some (.base (.bin .evmUdiv a b))
  | .divOvf .sdivo a b => some (.base (.bin .evmSdiv a b))
  | _ => none

/-- The operands of a checked instruction. -/
def opsOf : HInst → Option (Operand × Operand)
  | .base (.ovf _ a b) | .divOvf _ a b => some (a, b)
  | _ => none

/-- The flag of the checked instruction `i` at width `n` is false for operands whose words are in `ia` and `ib`. -/
def ovfSafe : HInst → Nat → Iv → Iv → Bool
  | .base (.ovf .uaddo _ _), n, ia, ib => ia.hi + ib.hi < 2 ^ n
  | .base (.ovf .usubo _ _), _, ia, ib => ib.hi ≤ ia.lo
  | .base (.ovf .umulo _ _), n, ia, ib => ia.hi * ib.hi < 2 ^ n
  | .base (.ovf .saddo _ _), n, ia, ib => ia.hi + ib.hi < 2 ^ (n - 1)
  | .divOvf .udivo _ _, _, _, ib => 0 < ib.lo
  | .divOvf .sdivo _ _, n, ia, ib => 0 < ib.lo && (ib.hi < 2 ^ n - 1 || ia.hi < 2 ^ (n - 1))
  | _, _, _, _ => false

/-- The width of a value of the type: an integer's, 256 for a pointer or an object reference. -/
def tyWidth : Ty → Option Nat
  | .int m => some m
  | .ptr _ | .objRef _ => some 256
  | _ => none

/-- The meet of two optional intervals: one where only one is given. -/
def meetOpt : Option Iv → Option Iv → Option Iv
  | some a, some b => some (a.meet b)
  | some a, none => some a
  | none, b => b

/-- The binary operations `bnd` reads. -/
def bndOp : BinOp → Bool
  | .add | .sub | .mul | .and | .shr | .evmUdiv => true
  | _ => false

/-- The interval of the word of the value a definition `s` gives, from intervals of its operands (`rec`): `zext x` and `trunc x`
    keep `x`'s where it is below the target width; `add`, `sub`, `mul`, `and`, `shr`, `evm_udiv` at the declared width `m ≤ 256`
    of the result, where `binIv`'s interval and the operands' end below `2 ^ m`. -/
def defIv (rec : Operand → Option Iv) (s : HStmt) : Option Iv :=
  match s.dsts, s.inst with
  | [(_, .int m)], .base (.bin op a b) =>
    if bndOp op ∧ m ≤ 256 then
      match rec a, rec b with
      | some ia, some ib =>
        (binIv op ia ib).bind fun r => if r.hi < 2 ^ m ∧ ia.hi < 2 ^ m ∧ ib.hi < 2 ^ m then some r else none
      | _, _ => none
    else none
  | [_], .base (.cast op a (.int m')) =>
    if (op matches .zext | .trunc) then (rec a).bind fun i => if i.hi < 2 ^ m' then some i else none else none
  | _, _ => none

/-- The levels `bnd` follows. -/
def bndDepth : Nat := 8

/-- Precomputed-map versions of `opWidth`, `tyIv`, `bnd`, `sbnd`, `saddoSafe`, `ivAt`, `guardOk`, `flagFalse`. -/
def opWidthM (tys : Steps.NatMap Ty) : Operand → Option Nat
  | .imm w _ => some w
  | .var x => (tys.find? x).bind tyWidth

def tyIvM (tys : Steps.NatMap Ty) (x : Nat) : Option Iv := ((tys.find? x).bind tyWidth).map fun m => ⟨0, 2 ^ m - 1⟩

def bndM (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) : Nat → Operand → Option Iv
  | _, .imm _ v => some ⟨v, v⟩
  | 0, .var x => tyIvM tys x
  | n + 1, .var x =>
    match dm.find? x with
    | some (_, _, s) => meetOpt (tyIvM tys x) (defIv (bndM tys dm n) s)
    | none => tyIvM tys x

def sbndM (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) (n : Nat) : Nat → Operand → Option (Int × Int)
  | _, .imm _ v => some (signed n v, signed n v)
  | 0, .var _ => none
  | d + 1, .var x =>
    match dm.find? x with
    | some (_, _, s) =>
      match s.dsts, s.inst with
      | [_], .base (.cast .sext (.var y) (.int m)) =>
        match opWidthM tys (.var y) with
        | some k => if m = n ∧ 1 ≤ k ∧ k ≤ n then some (-2 ^ (k - 1), 2 ^ (k - 1) - 1) else none
        | none => none
      | [_], .base (.bin .add a b) =>
        match sbndM tys dm n d a, sbndM tys dm n d b with
        | some (la, ha), some (lb, hb) =>
          if opWidthM tys a = some n ∧ 1 ≤ n ∧ fitsSigned n (la + lb) ∧ fitsSigned n (ha + hb) then some (la + lb, ha + hb)
          else none
        | _, _ => none
      | _, _ => none
    | none => none

def saddoSafeM (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) : HInst → Bool
  | .base (.ovf .saddo a b) =>
    match opWidthM tys a with
    | some n =>
      match sbndM tys dm n bndDepth a, sbndM tys dm n bndDepth b with
      | some (la, ha), some (lb, hb) => fitsSigned n (la + lb) && fitsSigned n (ha + hb)
      | _, _ => false
    | none => false
  | _ => false

def ivAtM (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) (T : Transfer) (R RW : Hint) (TZ : Transfer)
    (RZ : Hint) (blk : HBlock) (k : Nat) (o : Operand) : Option Iv :=
  meetOpt (meetOpt (meetOpt (bndM tys dm bndDepth o) ((factsTakeT T R blk k).opIv o)) ((factsTakeW RW blk k).opIv o))
    ((factsTakeT TZ RZ blk k).opIv o)

def guardOkM (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (RW : Hint)
    (blk : HBlock) (s : HStmt) : Bool :=
  match s.inst with
  | .base (.ovf .usubo (.var a) (.var b)) => guardDomM f bm D T RW blk a b
  | _ => false

def flagFalseM (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (TD : Steps.DomTree) (tys : Steps.NatMap Ty)
    (dm : Steps.NatMap (Nat × Nat × HStmt)) (T : Transfer) (R RW : Hint) (TZ : Transfer) (RZ : Hint) (blk : HBlock)
    (k : Nat) (s : HStmt) : Bool :=
  guardOkM f bm D TD RW blk s || saddoSafeM tys dm s.inst ||
    match opsOf s.inst with
    | some (a, b) =>
      match opWidthM tys a, ivAtM tys dm T R RW TZ RZ blk k a, ivAtM tys dm T R RW TZ RZ blk k b with
      | some n, some ia, some ib => ovfSafe s.inst n ia ib
      | _, _, _ => false
    | none => false

/-- `ivAtM` reading intervals from already-stepped map-backed `FactsM` (`ivAtFM_eq`). -/
def ivAtFM (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt))
    (FM FWM FZM : RangeH.FactsM) (o : Operand) : Option Iv :=
  meetOpt (meetOpt (meetOpt (bndM tys dm bndDepth o) (FM.opIv o)) (FWM.opIv o)) (FZM.opIv o)

/-- `flagFalseM` reading intervals from already-stepped map-backed `FactsM` (`flagFalseFM_eq`). -/
def flagFalseFM (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (TD : Steps.DomTree)
    (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) (RW : Hint)
    (FM FWM FZM : RangeH.FactsM) (blk : HBlock) (s : HStmt) : Bool :=
  guardOkM f bm D TD RW blk s || saddoSafeM tys dm s.inst ||
    match opsOf s.inst with
    | some (a, b) =>
      match opWidthM tys a, ivAtFM tys dm FM FWM FZM a, ivAtFM tys dm FM FWM FZM b with
      | some n, some ia, some ib => ovfSafe s.inst n ia ib
      | _, _, _ => false
    | none => false

/-! ## `zext` and `clz` transfer (`CaeZext`) -/

/-- The declared types of `f` by id, in a map built once (`tysOf` by lookup, `tyMap_find`). -/
def tyMap (f : HFunc) : Steps.NatMap Ty := .ofList (Cfg.declsOf f)

/-- `v = zext x i256`, one result declared `i256`, of a variable `x` declared `iM` with `M < 256` (by the types `tys`): `(v, M)`. -/
def zextOfTy (tys : Steps.NatMap Ty) (s : HStmt) : Option (Nat × Nat) :=
  match s.dsts, s.inst with
  | [(v, ty)], .base (.cast .zext (.var x) tgt) =>
    match tys.find? x with
    | some (.int m) => if ty = .int 256 ∧ tgt = .int 256 ∧ m < 256 then some (v, m) else none
    | _ => none
  | _, _ => none

/-- `v = clz a` or `v = ctz a`, one result declared `i256`: `v`.  Its value is at most the width of `a`, 256 at that type (H exits
    before Osaka, so a run that goes on has the value). -/
def clzOf (s : HStmt) : Option Nat :=
  match s.dsts, s.inst with
  | [(v, ty)], .base (.clz _) | [(v, ty)], .base (.ctz _) => if ty = .int 256 then some v else none
  | _, _ => none

/-- `stepFacts`, and the rule. -/
def zextStep (tys : Steps.NatMap Ty) (F : RangeH.Facts) (s : HStmt) : RangeH.Facts :=
  match zextOfTy tys s with
  | some (v, m) => (F.erase [v]).setIv (.var v) ⟨0, 2 ^ m - 1⟩
  | none =>
    match clzOf s with
    | some v => (F.erase [v]).setIv (.var v) ⟨0, 256⟩
    | none => stepFacts F s

/-- The integer claims of `f` with the rule; the entry block claims nothing. -/
def zextT (f : HFunc) : Transfer :=
  let tys := tyMap f
  ⟨zextStep tys, fun _ => []⟩

/-- `wstep`, and the rule. -/
def wzStep (tys : Steps.NatMap Ty) (F : RangeH.Facts) (s : HStmt) : RangeH.Facts :=
  match zextOfTy tys s with
  | some (v, m) => (F.erase [v]).setIv (.var v) ⟨0, 2 ^ m - 1⟩
  | none =>
    match clzOf s with
    | some v => (F.erase [v]).setIv (.var v) ⟨0, 256⟩
    | none => wstep F s

/-- The claims about the words of `f` with the rule; the entry block claims the whole word of the 256-bit parameters (`wentry`). -/
def wordZT (f : HFunc) : Transfer :=
  let tys := tyMap f
  ⟨wzStep tys, wentry⟩

/-- Map-backed `zextStep` (`zextStepM_sound`). -/
def zextStepM (tys : Steps.NatMap Ty) (target : Option Nat) (M : FactsM) (s : HStmt) : FactsM :=
  match zextOfTy tys s with
  | some (v, m) => (M.erase [v]).setIv (.var v) ⟨0, 2 ^ m - 1⟩
  | none =>
    match clzOf s with
    | some v => (M.erase [v]).setIv (.var v) ⟨0, 256⟩
    | none => stepFactsM target M s

/-- Map-backed `wzStep` (`wzStepM_sound`). -/
def wzStepM (tys : Steps.NatMap Ty) (target : Option Nat) (M : FactsM) (s : HStmt) : FactsM :=
  match zextOfTy tys s with
  | some (v, m) => (M.erase [v]).setIv (.var v) ⟨0, 2 ^ m - 1⟩
  | none =>
    match clzOf s with
    | some v => (M.erase [v]).setIv (.var v) ⟨0, 256⟩
    | none => wstepM target M s

/-! ## Twin checks, flag checks, and witness checker (`Cae`) -/

/-- The checked statement `s` after `s'`: `s` defines `v` first and has a plain operation, which `s'` is, defining `t`. -/
def twinOk (s s' : HStmt) (v : Nat) (t : Operand) : Bool :=
  match s.dsts with
  | [(v₀, _), _] =>
    match plainOf s.inst with
    | some p =>
      match s'.dsts with
      | [(v', _)] => v₀ == v && t == .var v' && decide (s'.inst = p)
      | _ => false
    | none => false
  | _ => false

/-- `TwinAt` of each entry, using precomputed `blockMap` and `defMap`. -/
def twinsBM (bm : Steps.NatMap HBlock) (dm : Steps.NatMap (Nat × Nat × HStmt)) (L : List (Nat × Operand)) : Bool :=
  L.all fun q => match dm.find? q.1 with
    | some (bId, k + 1, s) => match bm.find? bId with
      | some blk => match blk.body[k]? with
        | some s' => twinOk s s' q.1 q.2
        | none => false
      | none => false
    | _ => false

/-- Single-pass per-block walker for `flagsFast`, stepping map-backed `(FM, FWM, FZM)` once per statement
    up to `maxK`. -/
def flagsWalk (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (TD : Steps.DomTree)
    (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) (RW : Hint) (blk : HBlock)
    (atK : Steps.NatMap (List (Nat × Operand))) (maxK : Nat) :
    Nat → List HStmt → RangeH.FactsM → RangeH.FactsM → RangeH.FactsM → Bool
  | _, [], _, _, _ => true
  | k, s :: ss, FM, FWM, FZM =>
    if maxK < k then true
    else
      let okHere := match atK.find? k with
        | none => true
        | some qs => qs.all fun q =>
            q.2 == .imm 1 0 &&
            (match s.dsts with
              | [_, (o, .int 1)] => o == q.1
              | _ => false) && (plainOf s.inst).isSome &&
            flagFalseFM f bm D TD tys dm RW FM FWM FZM blk s
      okHere && flagsWalk f bm D TD tys dm RW blk atK maxK (k + 1) ss
        (zextStepM tys none FM s) (wstepM none FWM s) (wzStepM tys none FZM s)

/-- Insert a flag entry `(bId, k, q)` into the per-block grouping map `(blkIds, map of bId ↦ (maxK, k ↦ qs))`. -/
def groupFlags (dm : Steps.NatMap (Nat × Nat × HStmt)) (L : List (Nat × Operand)) :
    Option (List Nat × Steps.NatMap (Nat × Steps.NatMap (List (Nat × Operand)))) :=
  L.foldlM (fun (bIds, acc) q =>
    match dm.find? q.1 with
    | none => none
    | some (bId, k, _) =>
      match acc.find? bId with
      | none =>
        some (bId :: bIds, acc.insert bId (k, (Steps.NatMap.empty).insert k [q]))
      | some (mx, atK) =>
        let qs := (atK.find? k).getD []
        some (bIds, acc.insert bId (max mx k, atK.insert k (q :: qs)))
  ) ([], .empty)

/-- Single-pass per-block `flagsBM`: groups entries of `L` by block and walks each block once up to its last
    flag using map-backed `FactsM` (`flagsBM_of_flagsFast`). -/
def flagsFast (f : HFunc) (bm : Steps.NatMap HBlock) (D : Steps.NatMap Steps.Def) (TD : Steps.DomTree)
    (tys : Steps.NatMap Ty) (dm : Steps.NatMap (Nat × Nat × HStmt)) (R RW RZ : Hint)
    (L : List (Nat × Operand)) : Bool :=
  match groupFlags dm L with
  | none => false
  | some (bIds, byBlk) =>
    let RM := Steps.NatMap.ofList R
    let RWM := Steps.NatMap.ofList RW
    let RZM := Steps.NatMap.ofList RZ
    bIds.all fun bId =>
      match byBlk.find? bId, bm.find? bId with
      | some (maxK, atK), some blk =>
        flagsWalk f bm D TD tys dm RW blk atK maxK 0 blk.body
          (RangeH.FactsM.ofList ((RM.find? bId).getD []))
          (RangeH.FactsM.ofList ((RWM.find? bId).getD []))
          (RangeH.FactsM.ofList ((RZM.find? bId).getD []))
      | _, _ => false

/-- Witness-passing `Cae.checkFunc`: verifies explicit `(mid, vals, flags, R, RW, RZ)` without
    running `Cae.plan` or hint derivation inside the kernel (`checkWitness_sound`). -/
def checkWitness (structs : List (String × List Ty)) (globals : List HGlobal) (f f' mid : HFunc)
    (vals flags : List (Nat × Operand)) (R RW RZ : Hint) : Bool :=
  let f₂ := ImmFold.mapFuncM vals mid
  AddFresh.addOkWithB AddFresh.arithInst f mid &&
    (if vals.isEmpty then true else twinsBM mid.blockMap mid.defMap vals) &&
    let S₁ := DomScope.of mid
    hPreWith S₁.skel S₁.dom &&
      AdceH.checkFuncNoPre structs globals (ImmFold.mapFuncM flags f₂) f' &&
      let S₂ := DomScope.ofWithDom f₂ S₁.dom
      let tys := f₂.tyMap
      let preds := predMap f₂
      hintOkWithM (zextStepM tys) ⟨zextStep tys, fun _ => []⟩ f₂ S₂.dom.reach preds R &&
        hintOkWithM wstepM .word f₂ S₂.dom.reach preds RW &&
          hintOkWithM (wzStepM tys) ⟨wzStep tys, wentry⟩ f₂ S₂.dom.reach preds RZ &&
            flagsFast f₂ f₂.blockMap S₂.defs S₂.dom tys f₂.defMap R RW RZ flags

/-- Same as `checkWitness`, verifying an explicit dominator tree `TD` for `mid` instead of computing `mid.dom`. -/
def checkWitnessWithDom (structs : List (String × List Ty)) (globals : List HGlobal) (TD : Steps.DomTree)
    (f f' mid : HFunc) (vals flags : List (Nat × Operand)) (R RW RZ : Hint) : Bool :=
  let f₂ := ImmFold.mapFuncM vals mid
  AddFresh.addOkWithB AddFresh.arithInst f mid &&
    (if vals.isEmpty then true else twinsBM mid.blockMap mid.defMap vals) &&
    let S₁ := DomScope.ofWithDom mid TD
    hPreWith S₁.skel S₁.dom &&
      AdceH.checkFuncNoPre structs globals (ImmFold.mapFuncM flags f₂) f' &&
      let S₂ := DomScope.ofWithDom f₂ S₁.dom
      let tys := f₂.tyMap
      let preds := predMap f₂
      hintOkWithM (zextStepM tys) ⟨zextStep tys, fun _ => []⟩ f₂ S₂.dom.reach preds R &&
        hintOkWithM wstepM .word f₂ S₂.dom.reach preds RW &&
          hintOkWithM (wzStepM tys) ⟨wzStep tys, wentry⟩ f₂ S₂.dom.reach preds RZ &&
            flagsFast f₂ f₂.blockMap S₂.defs S₂.dom tys f₂.defMap R RW RZ flags

end Fe.Sonatina.Stage3.Place.Cae
