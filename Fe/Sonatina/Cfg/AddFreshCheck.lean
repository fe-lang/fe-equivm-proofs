import Fe.Sonatina.Cfg.AdceHCheck

/-!
# Lightweight `AddFresh` checker definitions

Pure executable definitions for `AddFresh.freshInst`, `AddFresh.addOkWithB`, and `AddFresh.addOkB`,
with no dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg.AddFresh

open Fe.Sonatina Fe.Sonatina.H

/-- The instructions the checker accepts as added: `agg.make` and `extract_value`. -/
def freshInst : HInst → Bool
  | .aggMake _ _ => true
  | .extractConst _ _ => true
  | _ => false

def freshPhiB (ids : Steps.NatMap Unit) (φ : Phi) : Bool := (ids.find? φ.dst).isNone

/-- An added statement of the class `cls` that defines no id of `f`. -/
def freshStmtWithB (cls : HInst → Bool) (ids : Steps.NatMap Unit) (s : HStmt) : Bool :=
  cls s.inst && s.dsts.all fun d => (ids.find? d.1).isNone

def blockAddWithB (cls : HInst → Bool) (ids : Steps.NatMap Unit) (bf bg : HBlock) : Bool :=
  bg.id == bf.id && decide (bg.term = bf.term) && AdceH.mergeOk (freshPhiB ids) bg.phis bf.phis &&
    AdceH.mergeOk (freshStmtWithB cls ids) bg.body bf.body

/-- `g` is `f` with fresh phis and statements of the class `cls` added, decided. -/
def addOkWithB (cls : HInst → Bool) (f g : HFunc) : Bool :=
  let ids := f.idSet
  decide (g.params = f.params) && f.blocks.length == g.blocks.length &&
    (f.blocks.zip g.blocks).all fun p => blockAddWithB cls ids p.1 p.2

def freshStmtB (ids : Steps.NatMap Unit) (s : HStmt) : Bool := freshStmtWithB freshInst ids s

def blockAddB (ids : Steps.NatMap Unit) (bf bg : HBlock) : Bool := blockAddWithB freshInst ids bf bg

/-- The instructions `loop_strength_reduce` adds: a binary operation or a cast. -/
def arithInst : HInst → Bool
  | .base (.bin ..) => true
  | .base (.cast ..) => true
  | _ => false

/-- `g` is `f` with fresh phis and statements added, decided. -/
def addOkB (f g : HFunc) : Bool := addOkWithB freshInst f g

end Fe.Sonatina.Cfg.AddFresh
