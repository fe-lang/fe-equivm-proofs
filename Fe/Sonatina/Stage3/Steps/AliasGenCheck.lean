import Fe.Sonatina.H.Layout
import Fe.Sonatina.H.Skel

/-!
# Entry-alias checks (`AliasGen.lean` split)

Pure executable definitions for `enterOps`, `sameOpB`, `atEnterB`, `phiMap`, `sameOpBM`, and
`atEnterBM`, split out from `AliasGen.lean` so `TrivPhiCheck` and `GroupCheck` do not import
`H.Sem`, `EVMLean`, or `Mathlib`.
-/

namespace Fe.Sonatina.Stage3.Place.AliasGen

open Fe.Sonatina Fe.Sonatina.H

/-- The operands the alias `o` takes on entering `b` from `p` (`EnterOp`): the operands from `p` of the phis of `b` that define it,
    or `o` itself when no phi of `b` does. -/
def enterOps (b : HBlock) (p : Nat) (o : Operand) : List Operand :=
  match o with
  | .var x =>
    if b.phis.any (·.dst == x) then
      b.phis.flatMap fun ψ => if ψ.dst == x then (ψ.incoming.filter (·.2 == p)).map (·.1) else []
    else [o]
  | .imm _ _ => [o]

/-- `a` is `t`, or a value `L` aliases to `t`. -/
def sameOpB (L : List (Nat × Operand)) (a t : Operand) : Bool :=
  a == t || match a with
    | .var y => L.lookup y == some t
    | .imm _ _ => false

/-- `v ↦ o` is located at the entry of a block as `AtEnter` asks, as a check. -/
def atEnterB (f : HFunc) (D : Steps.NatMap Steps.Def) (T : Steps.DomTree) (L : List (Nat × Operand)) (v : Nat) (o : Operand) : Bool :=
  f.blocks.any fun b => b.phis.any fun φ => φ.dst == v &&
    (match o with
     | .var x => Steps.useOk D T b.id 0 (.var x)
     | .imm _ _ => true) &&
    f.blocks.all fun pb => !pb.term.succs.contains b.id ||
      φ.incoming.all fun q => q.2 != pb.id || (enterOps b pb.id o).all (sameOpB L q.1)

/-- Map each phi destination of `f` to its enclosing block and phi (`phiMap_mem`). -/
def phiMap (f : HFunc) : Steps.NatMap (HBlock × Phi) :=
  f.blocks.foldr (fun b m => b.phis.foldr (fun φ m => m.insert φ.dst (b, φ)) m) .empty

theorem phiMap_mem_phis {b : HBlock} {v : Nat} {b' : HBlock} {φ' : Phi} :
    ∀ (ps : List Phi) (m : Steps.NatMap (HBlock × Phi)),
      (ps.foldr (fun φ acc => acc.insert φ.dst (b, φ)) m).find? v = some (b', φ') →
      (b' = b ∧ φ' ∈ ps ∧ φ'.dst = v) ∨ m.find? v = some (b', φ')
  | [], _, h => .inr h
  | φ :: ps, m, h => by
    simp only [List.foldr_cons, Steps.NatMap.find?_insert] at h
    split at h
    · rename_i heq
      cases h
      exact .inl ⟨rfl, by simp, heq.symm⟩
    · rcases phiMap_mem_phis ps m h with ⟨rfl, hm, hd⟩ | hm
      · exact .inl ⟨rfl, List.mem_cons_of_mem _ hm, hd⟩
      · exact .inr hm

theorem phiMap_mem_blocks {v : Nat} {b' : HBlock} {φ' : Phi} :
    ∀ (bs : List HBlock),
      (bs.foldr (fun (b : HBlock) (m : Steps.NatMap (HBlock × Phi)) =>
        b.phis.foldr (fun φ acc => acc.insert φ.dst (b, φ)) m) .empty).find? v = some (b', φ') →
      b' ∈ bs ∧ φ' ∈ b'.phis ∧ φ'.dst = v
  | [], h => by cases h
  | b :: bs, h => by
    simp only [List.foldr_cons] at h
    rcases phiMap_mem_phis b.phis _ h with ⟨rfl, hφ, hd⟩ | hm
    · exact ⟨by simp, hφ, hd⟩
    · obtain ⟨hb, hφ, hd⟩ := phiMap_mem_blocks bs hm
      exact ⟨List.mem_cons_of_mem _ hb, hφ, hd⟩

theorem phiMap_mem {f : HFunc} {v : Nat} {b : HBlock} {φ : Phi} (h : (phiMap f).find? v = some (b, φ)) :
    b ∈ f.blocks ∧ φ ∈ b.phis ∧ φ.dst = v :=
  phiMap_mem_blocks f.blocks h

/-- `sameOpB` looking up aliases in a `NatMap` (`sameOpBM_eq`). -/
def sameOpBM (LM : Steps.NatMap Operand) (a t : Operand) : Bool :=
  a == t || match a with
    | .var y => LM.find? y == some t
    | .imm _ _ => false

theorem sameOpBM_eq (L : List (Nat × Operand)) (a t : Operand) :
    sameOpBM (Steps.NatMap.ofList L) a t = sameOpB L a t := by
  cases a <;> simp [sameOpBM, sameOpB, Steps.NatMap.find?_ofList]

/-- `atEnterB` using precomputed `blockMap`, `phiMap`, and `NatMap` of `L` (`atEnter_of_BM`). -/
def atEnterBM (bm : Steps.NatMap HBlock) (pm : Steps.NatMap (HBlock × Phi)) (D : Steps.NatMap Steps.Def)
    (T : Steps.DomTree) (LM : Steps.NatMap Operand) (v : Nat) (o : Operand) : Bool :=
  match pm.find? v with
  | some (b, φ) =>
    φ.dst == v &&
      (match o with
       | .var x => Steps.useOk D T b.id 0 (.var x)
       | .imm _ _ => true) &&
      φ.incoming.all fun q =>
        !(match bm.find? q.2 with | some pb => pb.term.succs.contains b.id | none => false) ||
          (enterOps b q.2 o).all (sameOpBM LM q.1)
  | none => false

end Fe.Sonatina.Stage3.Place.AliasGen
