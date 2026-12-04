import Fe.Sonatina.Cfg.PtrAgree
import Fe.Sonatina.H.Run

/-!
# Tests of pointer validity

`Val.validB`, `MByte.validB`, `State.memValidB` are the Boolean forms of `Val.Valid`, `MByte.Valid` and
`MemValid` (`validB_iff`, `memValidB_iff`), so that a run of the executable reference (`runFunc`) can
be checked: the values a function returns and the state it leaves are valid, through an allocation,
a store and a load of a pointer, and a call; an integer made of a pointer's bytes stays an integer; a
pointer to a block that does not exist, in a value or in a cell, is not valid.
-/

namespace Fe.Sonatina.H

open Ethereum Fe Fe.EVM Fe.Sonatina

mutual
def Val.validB (n : Nat) : Val → Bool
  | .int .. => true
  | .ptr b _ => decide (b < n)
  | .agg fs => Val.validAllB n fs
  | .cref .. => true

def Val.validAllB (n : Nat) : List Val → Bool
  | [] => true
  | v :: vs => v.validB n && Val.validAllB n vs
end

mutual
theorem Val.validB_iff (n : Nat) : ∀ v : Val, v.validB n = true ↔ v.Valid n
  | .int .. => by simp [Val.validB, Val.Valid]
  | .ptr b _ => by simp [Val.validB, Val.Valid]
  | .agg fs => by simp only [Val.validB, Val.Valid]; exact Val.validAllB_iff n fs
  | .cref .. => by simp [Val.validB, Val.Valid]

theorem Val.validAllB_iff (n : Nat) : ∀ vs : List Val, Val.validAllB n vs = true ↔ Val.ValidAll n vs
  | [] => by simp [Val.validAllB, Val.ValidAll]
  | v :: vs => by
    simp only [Val.validAllB, Val.ValidAll, Bool.and_eq_true]
    exact and_congr (Val.validB_iff n v) (Val.validAllB_iff n vs)
end

def MByte.validB (n : Nat) : MByte → Bool
  | .frag b _ _ => decide (b < n)
  | _ => true

theorem MByte.validB_iff (n : Nat) (c : MByte) : c.validB n = true ↔ c.Valid n := by
  cases c <;> simp [MByte.validB, MByte.Valid]

def State.memValidB (st : State) : Bool :=
  st.blocks.all fun blk => blk.bytes.all (MByte.validB st.blocks.size)

theorem memValidB_iff (st : State) : st.memValidB = true ↔ MemValid st := by
  simp only [State.memValidB, Array.all_eq_true_iff_forall_mem, MemValid, MByte.validB_iff]
  constructor
  · intro h b blk hb c hc
    exact h blk (Array.mem_of_getElem? hb) c hc
  · intro h blk hblk c hc
    obtain ⟨b, hb⟩ := Array.mem_iff_getElem?.mp hblk
    exact h b blk hb c hc

namespace PtrValidTests

def apart : Oracle := { addr := fun i => 2 ^ 200 * (i.id + 1), fresh := fun _ _ => 0xab }

def world : World := World.init ((∅ : AccountMap).insert (default : ExecutionEnv).codeOwner default) default

/-- Run `%f` of the module text, with the arguments, in the empty state: what it returns and the state
    it leaves. -/
def runF (text : String) (args : List Val := []) : Option (List Val × State) :=
  match Parse.parseModule text with
  | .ok m =>
    let s : HSection := ⟨m, "f", [(".", 0, 0)]⟩
    match runFunc s apart { (default : ExecutionEnv) with perm := true } 10000 "f" args (State.init world) with
    | .ok r => some r
    | _ => none
  | .error _ => none

/-- The run returns, and what it returns and the memory it leaves are valid. -/
def validRun (text : String) : Bool :=
  match runF text with
  | some (vals, st) => vals.all (·.validB st.blocks.size) && st.memValidB
  | none => false

def hdr : String := "target = \"evm-ethereum-osaka\"\n"

-- A pointer survives an allocation, a store of it in memory and a load of it back.
def survive : String := hdr ++ "
func private %f() -> *i256 {
    block0:
        v1.*i256 = alloca i256;
        v2.**i256 = alloca *i256;
        mstore v2 v1 *i256;
        v3.*i256 = alloca i256;
        v4.*i256 = mload v2 *i256;
        return v4;
}
"
#guard validRun survive
#guard (runF survive).any fun (vals, st) => st.blocks.size == 3 && vals.length == 1 &&
  (match vals with | [.ptr b _] => b == 0 | _ => false)

-- A pointer is passed to a function and returned by it, which allocates in between.
def viaCall : String := hdr ++ "
func private %g(v0.*i256) -> *i256 {
    block0:
        v1.*i256 = alloca i256;
        return v0;
}

func private %f() -> *i256 {
    block0:
        v1.*i256 = alloca i256;
        v2.*i256 = call %g v1;
        return v2;
}
"
#guard validRun viaCall
#guard (runF viaCall).any fun (vals, st) => st.blocks.size == 2 && (match vals with | [.ptr b _] => b == 0 | _ => false)

-- An integer made of a pointer's word is an integer, and stays one through `int_to_ptr`: no pointer is
-- made of anything but a pointer.
def laundered : String := hdr ++ "
func private %f() -> *i256 {
    block0:
        v1.*i256 = alloca i256;
        v2.i256 = ptr_to_int v1 i256;
        evm_sstore 0.i256 v2;
        v3.i256 = evm_sload 0.i256;
        v4.*i256 = int_to_ptr v3 *i256;
        return v4;
}
"
#guard validRun laundered
#guard (runF laundered).any fun (vals, _) => (match vals with | [.int _ _] => true | _ => false)

-- What is not valid: a pointer to the block an allocation is about to make, one past it, in a value
-- or an aggregate or a memory cell.
#guard !(Val.ptr 3 0).validB 3
#guard (Val.ptr 2 0).validB 3
#guard (Val.ptr 3 0).validB 4
#guard !(Val.agg [.int 8 1, .ptr 5 0]).validB 3
#guard (Val.agg [.int 8 1, .agg [.ptr 2 0]]).validB 3
def dangling : State :=
  { world := world, blocks := #[⟨32, (List.finRange 32).toArray.map (MByte.frag 5 0), 1, .alloca⟩] }
#guard !dangling.memValidB
#guard ({ dangling with blocks := #[⟨32, (List.finRange 32).toArray.map (MByte.frag 0 0), 1, .alloca⟩] }).memValidB

-- A pure instruction gives the same result at a later state of a run, on operands that were valid at
-- the earlier one (`stepInst_pure_agree`); on a pointer to a block the earlier state does not have, it
-- does not.
def mem (addr : Nat) : MemBlock := ⟨32, Array.replicate 32 (.byte 0), addr, .alloca⟩
def st0 : State := { world := world, blocks := #[mem 100] }
def st1 : State := { world := world, blocks := #[mem 100, mem 200] }
def ctx0 : Ctx := ⟨fun _ => none, [], []⟩
def env0 : HEnv := (((({} : HEnv).insert 0 (.ptr 0 4)).insert 1 (.int 256 7)).insert 2 (.ptr 1 0))

/-- The results are the same, but for the state they carry. -/
def sameRes : IRes → IRes → Bool
  | .ok v₁ _, .ok v₂ _ => (repr v₁).pretty == (repr v₂).pretty
  | .ub, .ub => true
  | .stuck _, .stuck _ => true
  | _, _ => false

def agreeAt (i : HInst) : Bool :=
  sameRes (stepInst ctx0 default env0 st1 i) (stepInst ctx0 default env0 st0 i)

-- Operands valid at `st0` (`v0` is a pointer into block 0): the same.
#guard agreeAt (.base (.bin .add (.var 0) (.var 1)))
#guard agreeAt (.base (.cmp .eq (.var 0) (.imm 256 100)))
#guard agreeAt (.base (.cast .ptrToInt (.var 0) (.int 256)))
#guard agreeAt (.base (.select (.var 1) (.var 0) (.var 1)))
-- `v2` is a pointer to block 1, which `st0` does not have: its word differs between the states.
#guard !agreeAt (.base (.cmp .eq (.var 2) (.imm 256 200)))

end PtrValidTests

end Fe.Sonatina.H
