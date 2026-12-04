import Fe.Sonatina.Stage3.Steps.ObjLowerRefWins
import Fe.Sonatina.Stage3.Steps.ObjLowerSim
import Fe.Sonatina.Stage3.Steps.ObjLowerMake
import Fe.Sonatina.Stage3.Steps.ObjLowerFoldWin

/-!
# The window lemmas, assembled (`s3/enumtier`, step 3)

`winSim_all` is `WinSim`: for a window `Win cx fresh s out rest` that is no call, the lemma of the statement's kind.
`winFacts` is `WinFacts`: that and the fold (`foldSim`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjLower

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

/-- The window lemmas for every function, once and for all: what `ObjLowerWins` proves from the per-window lemmas. -/
def WinFacts : Prop :=
  ∀ (tb : Tab) (S : HSection) (c' c : H.Ctx) (I : ExecutionEnv) (f f' : HFunc)
    (C' : CallRel (HLang c' I)) (C : CallRel (HLang c I)),
    WinSim tb S c' c I f f' C' C ∧ FoldSim tb S c' c I f f' C' C

section windows

variable {tb : Tab} {S : HSection} {c' c : H.Ctx} {I : ExecutionEnv} {f f' : HFunc}
    {C' : CallRel (HLang c' I)} {C : CallRel (HLang c I)}

/-- The window of an unfolded `enum.make`. -/
def MakeSim (tb : Tab) (S : HSection) (c' c : H.Ctx) (I : ExecutionEnv) (f f' : HFunc)
    (C' : CallRel (HLang c' I)) (C : CallRel (HLang c I)) : Prop :=
  Setup tb S c' c I f f' C' C →
    ∀ {b k : Nat} {blk : HBlock} {dsts : List (Nat × Ty)} {E : String} {V : Nat} {args : List AggArg}
      {out rest : List HStmt} {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO},
      f.block? b = some blk → (f.dom.reach.find? b).isSome = true →
      blk.body[k]? = some ⟨dsts, .enumMake E V args⟩ →
      Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .enumMake E V args⟩ out rest →
      (mkCx tb f f').noFold (HInst.enumMake E V args).ops = true →
      EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env → EnvFit env' →
      PointInv f c.structs b k env → StP st' st → st'.FragFit →
      ExecBodyO (HLang c' I) C' env' out st' bo →
      WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .enumMake E V args⟩] rest env st bo

theorem winSim_enumMake : MakeSim tb S c' c I f f' C' C := by
  intro T b k blk dsts E V args out rest env' env st' st bo hb hr hs hw hnf hE hEF hpi hS hff hrun
  cases hw with
  | enumMake hv ha hg => exact win_enumMake T hb hr hs hv ha hg hnf hE hEF hpi hff hS hrun
  | plain hn _ _ _ => simp [HInst.isObj] at hn

theorem winSim_enumTag (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock} {dsts : List (Nat × Ty)}
    {a : Operand} {out rest : List HStmt} {env' env : HEnv} {st' st : H.State} {bo : (HLang c' I).BO}
    (hb : f.block? b = some blk) (hr : (f.dom.reach.find? b).isSome = true)
    (hs : blk.body[k]? = some ⟨dsts, .enumTag a⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .enumTag a⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.enumTag a).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .enumTag a⟩] rest env st bo := by
  cases hw with
  | enumTag ha hl hg => exact win_enumTag T hb hr hs ha hl hg hnf hE hEF hpi hff hS hrun
  | plain hn _ _ _ => simp [HInst.isObj] at hn

theorem winSim_enumIsVariant (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock}
    {dsts : List (Nat × Ty)} {a : Operand} {V : Nat} {out rest : List HStmt} {env' env : HEnv}
    {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some ⟨dsts, .enumIsVariant a V⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .enumIsVariant a V⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.enumIsVariant a V).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .enumIsVariant a V⟩] rest env st bo := by
  cases hw with
  | enumIsVariant ha hvs hV hl hg => exact win_enumIsVariant T hb hr hs ha hl hg hnf hE hEF hpi hff hS hrun
  | plain hn _ _ _ => simp [HInst.isObj] at hn

theorem winSim_enumAssertVariant (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock}
    {dsts : List (Nat × Ty)} {a : Operand} {V : Nat} {out rest : List HStmt} {env' env : HEnv}
    {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some ⟨dsts, .enumAssertVariant a V⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .enumAssertVariant a V⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.enumAssertVariant a V).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .enumAssertVariant a V⟩] rest env st bo := by
  cases hw with
  | enumAssertVariant ha hvs hV hl => exact win_enumAssertVariant T hb hr hs ha hnf hE hEF hpi hff hS hrun
  | plain hn _ _ _ => simp [HInst.isObj] at hn

theorem winSim_enumExtract (T : Setup tb S c' c I f f' C' C) {b k : Nat} {blk : HBlock}
    {dsts : List (Nat × Ty)} {a : Operand} {V kk : Nat} {out rest : List HStmt} {env' env : HEnv}
    {st' st : H.State} {bo : (HLang c' I).BO} (hb : f.block? b = some blk)
    (hr : (f.dom.reach.find? b).isSome = true) (hs : blk.body[k]? = some ⟨dsts, .enumExtract a V kk⟩)
    (hw : Win (mkCx tb f f') (mkCx tb f f').FreshP ⟨dsts, .enumExtract a V kk⟩ out rest)
    (hnf : (mkCx tb f f').noFold (HInst.enumExtract a V kk).ops = true)
    (hE : EnvT c' c tb.em tb.les f (mkCx tb f f').ren b k env' env) (hEF : EnvFit env')
    (hpi : PointInv f c.structs b k env) (hff : st'.FragFit) (hS : StP st' st)
    (hrun : ExecBodyO (HLang c' I) C' env' out st' bo) :
    WinRes c' c I C' C tb.em tb.les f (mkCx tb f f').ren b k [⟨dsts, .enumExtract a V kk⟩] rest env st bo := by
  cases hw with
  | enumExtract ha hv hk hw' hg => exact win_enumExtract T hb hr hs ha hv hk hw' hg hnf hE hEF hpi hff hS hrun
  | plain hn _ _ _ => simp [HInst.isObj] at hn

/-- Every window that is no call. -/
theorem winSim_all : WinSim tb S c' c I f f' C' C := by
  intro T b k blk s out rest env' env st' st bo hb hr hs hw hnc hnf hE hEF hpi hS hff hrun
  obtain ⟨dsts, inst⟩ := s
  cases inst with
  | objAlloc T0 => exact winSim_alloc T hb hr hE hEF hpi hff hS hrun hs hw hnf
  | objProj baseTy base idxs => exact winSim_proj T hb hr hE hEF hpi hff hS hrun hs hw hnf
  | objIndex baseTy base idx =>
    cases baseTy with
    | array e len => exact winSim_index T hb hr hE hEF hpi hff hS hrun hs hw hnf
    | _ => cases hw with | plain hn _ _ _ => simp [HInst.isObj] at hn
  | objLoad ty obj => exact winSim_load T hb hr hE hEF hpi hff hS hrun hs hw hnf
  | objStore ty obj val => exact winSim_store T hb hr hE hEF hpi hff hS hrun hs hw hnf
  | objStoreV ty obj val => exact winSim_storeV T hb hr hE hEF hpi hff hS hrun hs hw hnf
  | objMaterializeStack ty o => exact winSim_mat T hb hr hE hEF hpi hff hS hrun hs hw hnf
  | enumMake E V args => exact winSim_enumMake T hb hr hs hw hnf hE hEF hpi hS hff hrun
  | enumTag a => exact winSim_enumTag T hb hr hs hw hnf hE hEF hpi hff hS hrun
  | enumIsVariant a V => exact winSim_enumIsVariant T hb hr hs hw hnf hE hEF hpi hff hS hrun
  | enumAssertVariant a V => exact winSim_enumAssertVariant T hb hr hs hw hnf hE hEF hpi hff hS hrun
  | enumExtract a V kk => exact winSim_enumExtract T hb hr hs hw hnf hE hEF hpi hff hS hrun
  | enumGetTag E o =>
    cases hw with
    | enumGetTag hl ho hg hsz hlv => exact win_enumGetTag T hb hr hs ho hl hg hnf hE hEF hpi hff hS hrun
    | plain hn _ _ _ => simp [HInst.isObj] at hn
  | enumAssertVariantRef E o V =>
    cases o with
    | var vO =>
      cases hw with
      | enumAssertVariantRef hvs hV hl hd hr' hch hsz hlv =>
        exact win_enumAssertVariantRef T hb hr hs hvs hd hr' hnf hE hEF hpi hff hS hrun
      | plain hn _ _ _ => simp [HInst.isObj] at hn
    | imm w n => cases hw with | plain hn _ _ _ => simp [HInst.isObj] at hn
  | enumProj E o V kk =>
    cases hw with
    | enumProj ho hv hk hw' hg hsz hlv => exact win_enumProj T hb hr hs ho hv hk hw' hg hlv hnf hE hEF hpi hff hS hrun
    | plain hn _ _ _ => simp [HInst.isObj] at hn
  | _ =>
    cases hw with
    | plain hn hinv hlive hgep => exact winSim_plain T hb hr hs hn hnc hinv hlive hgep hnf hE hEF hpi hff hS hrun

end windows

/-- The window lemmas for every function. -/
theorem winFacts : WinFacts :=
  fun _ _ _ _ _ _ _ _ _ => ⟨winSim_all, foldSim⟩

end Fe.Sonatina.Stage3.Place.ObjLower
