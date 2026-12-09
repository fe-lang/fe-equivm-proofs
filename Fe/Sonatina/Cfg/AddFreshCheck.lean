import Fe.Sonatina.Cfg.AdceHCheck

/-!
# Lightweight `AddFresh` checker definitions

Pure executable definitions for `AddFresh.freshInst`, `AddFresh.addOkWithB`, and `AddFresh.addOkB`,
with no dependency on `H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Cfg.AddFresh

open Fe.Sonatina Fe.Sonatina.H

def freshInst : HInst → Bool
  | .aggMake _ _ => true
  | .extractConst _ _ => true
  | _ => false

def freshPhiB (ids : Steps.NatMap Unit) (φ : Phi) : Bool := (ids.find? φ.dst).isNone

def freshStmtWithB (cls : HInst → Bool) (ids : Steps.NatMap Unit) (s : HStmt) : Bool :=
  cls s.inst && s.dsts.all fun d => (ids.find? d.1).isNone

def blockAddWithB (cls : HInst → Bool) (ids : Steps.NatMap Unit) (bf bg : HBlock) : Bool :=
  bg.id == bf.id && decide (bg.term = bf.term) && AdceH.mergeOk (freshPhiB ids) bg.phis bf.phis &&
    AdceH.mergeOk (freshStmtWithB cls ids) bg.body bf.body

def addOkWithB (cls : HInst → Bool) (f g : HFunc) : Bool :=
  let ids := f.idSet
  decide (g.params = f.params) && f.blocks.length == g.blocks.length &&
    (f.blocks.zip g.blocks).all fun p => blockAddWithB cls ids p.1 p.2

def freshStmtB (ids : Steps.NatMap Unit) (s : HStmt) : Bool := freshStmtWithB freshInst ids s

def blockAddB (ids : Steps.NatMap Unit) (bf bg : HBlock) : Bool := blockAddWithB freshInst ids bf bg

def addOkB (f g : HFunc) : Bool := addOkWithB freshInst f g

end Fe.Sonatina.Cfg.AddFresh
