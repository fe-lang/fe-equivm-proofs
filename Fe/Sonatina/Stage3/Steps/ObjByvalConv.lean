import Fe.Sonatina.Stage3.Steps.ObjByval
import Fe.Sonatina.Cfg.ConvInjWBefore
import Fe.Sonatina.Cfg.AggFactsV

/-!
# The convention of a function with a plan (`s3/s4b`)

`byvalConv c I plan` is the calling convention `Conv.id`'s counterpart for a function whose signature
`obj_byval_abi` changes (review 82 §2.2), over `Rel2.injW`.  The output's arguments are the blocks of
the hidden outputs (fresh objects above the world's watermark, unmapped and not frozen), then the
rest: a parameter passed as it is is related to the input's, one passed by value is a pointer to a block
that holds a copy of the input's aggregate.  The results: a direct result is related, a hidden output is
a block `obj.load` reads, as a value related to the input's result.
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- A block is a fresh object of type `T`: its size, address, kind, and every cell unwritten. -/
def FreshBlk (structs : List (String × List Ty)) (T : Ty) (blk : H.MemBlock) : Prop :=
  ∃ n, H.sizeOf structs sizeFuel T = some n ∧ blk.size = n ∧ blk.bytes.size = n ∧ blk.kind = .obj ∧
    AddrOk blk.addr n ∧ ∀ i (h : i < blk.bytes.size), ∃ x, blk.bytes[i] = .unw x

/-- A block is an object of type `T` that holds the cells (`Val.cellsOf`) of a value that fits `T` and is
    related to `a`. -/
def HoldsBlk (structs : List (String × List Ty)) (inj : Inj) (T : Ty) (a : H.Val) (blk : H.MemBlock) :
    Prop :=
  ∃ n a' cs, H.sizeOf structs sizeFuel T = some n ∧ Ty.vType structs sizeFuel T = true ∧ blk.size = n ∧
    blk.bytes.size = n ∧ blk.kind = .obj ∧ AddrOk blk.addr n ∧ a'.fitsIn structs T = true ∧
    ValRel inj a' a ∧ Val.cellsOf structs sizeFuel T a' = some cs ∧
    ∀ i, i < n → blk.bytes.getD i (.byte 0) = cs.getD i (.byte 0)

/-- `obj.load` of block `b'` at type `T` succeeds in `st'`, with a value related to `v`. -/
def ObjLoadable (structs : List (String × List Ty)) (inj : Inj) (st' : H.State) (b' : Nat) (T : Ty)
    (v : H.Val) : Prop :=
  ∃ n blk v', H.sizeOf structs sizeFuel T = some n ∧ 0 < n ∧ Ty.vType structs sizeFuel T = true ∧
    st'.blocks[b']? = some blk ∧ n ≤ blk.size ∧ n < 2 ^ 256 ∧
    st'.loadV structs b' sizeFuel 0 T = some (v', n) ∧ ValRel inj v' v

/-- The parameters a call passes after the hidden outputs, against the plan: a direct one related, a
    by-value one a pointer to a block (recorded) that holds a related copy. -/
inductive ArgsRel (structs : List (String × List Ty)) (ρ : InjW) (st' : H.State) :
    List ArgMode → List H.Val → List H.Val → List Nat → Prop
  | nil : ArgsRel structs ρ st' [] [] [] []
  | direct {T : Ty} {ms : List ArgMode} {a' a : H.Val} {as' as : List H.Val} {bs : List Nat} :
      ValRel ρ.inj a' a → ArgsRel structs ρ st' ms as' as bs →
      ArgsRel structs ρ st' (.direct T :: ms) (a' :: as') (a :: as) bs
  | byval {T : Ty} {ms : List ArgMode} {b' : Nat} {a : H.Val} {as' as : List H.Val} {bs : List Nat}
      {blk : H.MemBlock} :
      ρ.nL ≤ b' → ρ.inj.map b' = none → ρ.priv b' = none → st'.blocks[b']? = some blk →
      HoldsBlk structs ρ.inj T a blk → ArgsRel structs ρ st' ms as' as bs →
      ArgsRel structs ρ st' (.byval T :: ms) (.ptr b' 0 :: as') (a :: as) (b' :: bs)

/-- The results of a call, against the plan: a direct one related, a hidden output the value `obj.load`
    reads from its block. -/
inductive RetsRel (structs : List (String × List Ty)) (ρ : Inj) (st' : H.State) :
    List RetMode → List Nat → List H.Val → List H.Val → Prop
  | nil : RetsRel structs ρ st' [] [] [] []
  | direct {T : Ty} {ms : List RetMode} {bs : List Nat} {v' v : H.Val} {vs' vs : List H.Val} :
      ValRel ρ v' v → RetsRel structs ρ st' ms bs vs' vs →
      RetsRel structs ρ st' (.direct T :: ms) bs (v' :: vs') (v :: vs)
  | out {T : Ty} {ms : List RetMode} {b : Nat} {bs : List Nat} {v : H.Val} {vs' vs : List H.Val} :
      ObjLoadable structs ρ st' b T v → RetsRel structs ρ st' ms bs vs' vs →
      RetsRel structs ρ st' (.out T :: ms) (b :: bs) vs' (v :: vs)

/-- The calling convention of a function with a plan. -/
def byvalConv (c : H.Ctx) (I : ExecutionEnv) (plan : SigPlan) : Conv (Rel2.injW c c I) where
  pre ρ cl := StRelW ρ cl.st' cl.st ∧
    ∃ (outBs : List Nat) (rest' : List H.Val) (byvalBs : List Nat),
      cl.args' = outBs.map (fun b => H.Val.ptr b 0) ++ rest' ∧
      List.Forall₂ (fun b T => ρ.nL ≤ b ∧ ρ.inj.map b = none ∧ ρ.priv b = none ∧
        ∃ blk, cl.st'.blocks[b]? = some blk ∧ FreshBlk c.structs T blk) outBs plan.outTys ∧
      ArgsRel c.structs ρ cl.st' plan.args rest' cl.args byvalBs ∧ (outBs ++ byvalBs).Nodup
  rv _ ρ₁ cl r := ∃ (outBs : List Nat) (rest' : List H.Val),
      cl.args' = outBs.map (fun b => H.Val.ptr b 0) ++ rest' ∧ outBs.length = plan.outTys.length ∧
      RetsRel c.structs ρ₁.inj r.st' plan.rets outBs r.vals' r.vals

end Fe.Sonatina.Stage3.Place.ObjByval
