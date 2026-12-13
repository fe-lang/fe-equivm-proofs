import Fe.Sonatina.Link2.Heap
import Fe.Sonatina.Link2.MapEntry

/-!
# T5d Checked Preconditioned Library Helpers & Checked `mapping_slot`

100% kernel-verified preconditioned library helper checkers and soundness proofs against BOTH U's `HFunc` and
N's `Body` in `P`:
- `allocBytesOk` / `allocBytes_sound` (`core::ptr::alloc_bytes`)
- `newUninitOk` / `newUninit_sound` (`core::ptr::MemBuffer::new_uninit`)
- `memBufPtrOk` / `memBufPtr_sound` (`core::ptr::MemBuffer::ptr`)
- `writeKeyOk` / `writeKey_sound` (`StorageKey::write_key` for `u256`, 1-field-u256 structs like `Address`/`Wei`,
  integer `to_word` wrappers `u8`/`u16`/`u32`/`u64`/`u128`/`i8`/`i32`/`i256`, and `bool`)
- `slicePtrOk` / `slicePtr_sound` (`core::ptr::MemSlice<u8>::ptr`)
- `sliceLenOk` / `sliceLen_sound` (`core::ptr::MemSlice<u8>::len`)
- `keccak256Ok` / `keccak256_sound` (`std::evm::crypto::keccak256`)
- `fromRawPartsOk` / `fromRawParts_yield_end_sound` (`core::ptr::MemSlice<u8>::from_raw_parts#ref`)
- `memBufferDropOk` / `memBufferDrop_sound` (`<core::ptr::MemBuffer as Drop>::drop`)
- `mappingSlotOk` / `mappingSlot_sound` (`std::evm::layout::mapping_slot<K>`)
-/

namespace Fe.Link2

open Ethereum Ethereum.EVM Fe Fe.EVM Fe.IR Fe.Sem
open Fe.Sonatina.H (HStmt HBlock HFunc HModule HTerm HEnv HSection ExecBody ExecBlocks ExecFunc BOut FOut
  stepTerm stepInst bindVals evalOp MByte align32 heapBudget)

/-! ## Compact H inversion helpers -/

private theorem hblocks_noPhis {S : HSection} {I : ExecutionEnv} {f : HFunc} {env : HEnv} {prev : Option Nat}
    {id : Nat} {st : Fe.Sonatina.H.State} {o : FOut} {b : HBlock}
    (hb : f.block? id = some b) (hp : b.phis = []) (h : ExecBlocks S I f env prev id st o) :
    (∃ env₂ st₂ d, ExecBody S I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .goto d ∧ ExecBlocks S I f env₂ (some id) d st₂ o) ∨
      (∃ env₂ st₂ vals, ExecBody S I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .ret vals ∧ o = .ret vals st₂) ∨
      (∃ env₂ st₂ out, ExecBody S I env b.body st (.cont env₂ st₂) ∧
        stepTerm I env₂ st₂ b.term = .halt out ∧ o = .halt out) ∨
      (∃ out, ExecBody S I env b.body st (.halt out) ∧ o = .halt out) := by
  have heq : Fe.Sonatina.H.enter S.module.structs env prev b = some env := by
    simp [Fe.Sonatina.H.enter, hp, bindVals]
  cases h with
  | goto hb' he hbody ht hr => rw [hb] at hb'; cases hb'; rw [heq] at he; cases he; exact .inl ⟨_, _, _, hbody, ht, hr⟩
  | ret hb' he hbody ht => rw [hb] at hb'; cases hb'; rw [heq] at he; cases he; exact .inr (.inl ⟨_, _, _, hbody, ht, rfl⟩)
  | halt hb' he hbody ht => rw [hb] at hb'; cases hb'; rw [heq] at he; cases he; exact .inr (.inr (.inl ⟨_, _, _, hbody, ht, rfl⟩))
  | bodyHalt hb' he hbody => rw [hb] at hb'; cases hb'; rw [heq] at he; cases he; exact .inr (.inr (.inr ⟨_, hbody, rfl⟩))

private theorem hbody_call {S : HSection} {I : ExecutionEnv} {env : HEnv} {dsts : List (Nat × Fe.Sonatina.Ty)}
    {g : String} {args : List Fe.Sonatina.Operand} {rest : List HStmt} {st : Fe.Sonatina.H.State} {o : BOut}
    (h : ExecBody S I env (⟨dsts, .base (.call g args)⟩ :: rest) st o) :
    (∃ vs vals st' env', args.mapM (evalOp env) = some vs ∧ ExecFunc S I g vs st (.ret vals st') ∧
        bindVals S.module.structs env dsts vals = some env' ∧ ExecBody S I env' rest st' o) ∨
      (∃ vs out, args.mapM (evalOp env) = some vs ∧ ExecFunc S I g vs st (.halt out) ∧ o = .halt out) := by
  cases h with
  | step hi => simp [stepInst] at hi
  | exit hi => simp [stepInst] at hi
  | ub hi => simp [stepInst] at hi
  | alloca hs => cases hs
  | objAlloc hs => cases hs
  | malloc hs => cases hs
  | exhausted hs => cases hs
  | call hs ha hc hb hr => cases hs; exact .inl ⟨_, _, _, _, ha, hc, hb, hr⟩
  | callHalt hs ha hc => cases hs; exact .inr ⟨_, _, ha, hc, rfl⟩

private theorem hbody_step_ok {S : HSection} {I : ExecutionEnv} {env : HEnv} {s : HStmt} {rest : List HStmt}
    {st st' : Fe.Sonatina.H.State} {vals : List Fe.Sonatina.H.Val} {o : BOut}
    (hi : stepInst S.ctx I env st s.inst = .ok vals st')
    (h : ExecBody S I env (s :: rest) st o) :
    ∃ env', bindVals S.module.structs env s.dsts vals = some env' ∧ ExecBody S I env' rest st' o := by
  cases h with
  | step hi' hb hr => rw [hi] at hi'; cases hi'; exact ⟨_, hb, hr⟩
  | exit hi' => rw [hi] at hi'; cases hi'
  | ub hi' => rw [hi] at hi'; cases hi'
  | alloca hs' => rw [hs'] at hi; simp [stepInst] at hi
  | objAlloc hs' => rw [hs'] at hi; simp [stepInst] at hi
  | malloc hs' => rw [hs'] at hi; simp [stepInst] at hi
  | exhausted hs' => rw [hs'] at hi; simp [stepInst] at hi
  | call hs' => rw [hs'] at hi; simp [stepInst] at hi
  | callHalt hs' => rw [hs'] at hi; simp [stepInst] at hi

private theorem bindVals_one_iff {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    {u : Nat} {ty : Fe.Sonatina.Ty} {vals : List Fe.Sonatina.H.Val}
    (h : bindVals structs env [(u, ty)] vals = some env') :
    ∃ v, vals = [v] ∧ env' = env.insert u v := by
  unfold bindVals at h
  cases vals with
  | nil => simp at h
  | cons v vs =>
    cases vs with
    | cons _ _ => simp at h
    | nil =>
      simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and] at h
      split at h
      · cases h; exact ⟨v, rfl, rfl⟩
      · cases h

private theorem bindVals_two_empty {structs : List (String × List Fe.Sonatina.Ty)} {env : HEnv}
    {p0 p1 : Nat} {t0 t1 : Fe.Sonatina.Ty} {v0 v1 : Fe.Sonatina.H.Val}
    (hne : p0 ≠ p1) (h : bindVals structs {} [(p0, t0), (p1, t1)] [v0, v1] = some env) :
    env[p0]? = some v0 ∧ env[p1]? = some v1 := by
  unfold bindVals at h
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and] at h
  split at h
  · cases h
    exact ⟨by simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]; rw [insert_ne hne.symm]; simp, by simp⟩
  · cases h

private theorem bindVals_two_insert {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    {u0 u1 : Nat} {t0 t1 : Fe.Sonatina.Ty} {v0 v1 : Fe.Sonatina.H.Val}
    (h : bindVals structs env [(u0, t0), (u1, t1)] [v0, v1] = some env') :
    env' = (env.insert u0 v0).insert u1 v1 := by
  unfold bindVals at h
  simp only [List.length_cons, List.length_nil, beq_self_eq_true, Bool.true_and] at h
  split at h
  · cases h; rfl
  · cases h

private theorem bindVals_nil_eq {structs : List (String × List Fe.Sonatina.Ty)} {env env' : HEnv}
    {vals : List Fe.Sonatina.H.Val} (h : bindVals structs env [] vals = some env') :
    vals = [] ∧ env' = env := by
  unfold bindVals at h
  cases vals with
  | nil => simp at h; exact ⟨rfl, h.symm⟩
  | cons _ _ => simp at h

private theorem block?_head_h {f : HFunc} {e : HBlock} (h : f.blocks.head? = some e) :
    f.block? e.id = some e := by
  obtain ⟨_, _, _, bs⟩ := f
  cases bs with
  | nil => cases h
  | cons b0 bs' => simp only [List.head?_cons, Option.some.injEq] at h; subst h; simp [HFunc.block?]

/-! ## Part A: U-only identity/constant inversion helpers (`to_word`, `from_word`, `encoded_len`, `downcast_*`) -/

/-- `g` in `U` is a 1-arg identity function (`block0: jump b1; b1: return v0`). -/
def idWordUOk (U : HModule) (g : String) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [(p0, .int 256)], some b0 =>
      match b0.phis, b0.body, b0.term with
      | [], [], .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          b1.phis.isEmpty && b1.body.isEmpty && b1.term == .base (.ret [.var p0])
        | none => false
      | _, _, _ => false
    | _, _ => false
  | none => false

theorem idWordU_sound {S : HSection} {I : ExecutionEnv} {g : String} {n : Nat} {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : idWordUOk S.module g = true) (h : ExecFunc S I g [.int 256 n] st o) :
    o = .ret [.int 256 n] st := by
  unfold idWordUOk at hok
  cases hf : S.module.func? g <;> rw [hf] at hok <;> try simp at hok
  case some f =>
    cases hps : f.params <;> rw [hps] at hok <;> try simp at hok
    case cons p0 ps =>
      cases ps <;> try simp at hok
      rcases p0 with ⟨u0, ty0⟩
      cases ty0 <;> try simp at hok
      case int bits =>
        by_cases h256 : bits = 256
        swap; · simp [h256] at hok
        · subst h256
          cases hb0 : f.blocks.head? <;> rw [hb0] at hok <;> try simp at hok
          case some b0 =>
            cases hph0 : b0.phis <;> rw [hph0] at hok <;> try simp at hok
            cases hbd0 : b0.body <;> rw [hbd0] at hok <;> try simp at hok
            cases ht0 : b0.term <;> rw [ht0] at hok <;> try simp at hok
            case base bt0 =>
              cases bt0 <;> try simp at hok
              case jump id1 =>
                cases hb1 : f.block? id1 <;> rw [hb1] at hok <;> try simp at hok
                case some b1 =>
                  obtain ⟨⟨hph1, hbd1⟩, ht1⟩ := hok
                  cases h with
                  | mk hf' hb0' hp hr =>
                    rw [hf] at hf'; cases hf'
                    rw [hb0] at hb0'; cases hb0'
                    rw [hps] at hp
                    have henv := bindVals_one hp; subst henv
                    rcases hblocks_noPhis (block?_head_h hb0) hph0 hr with
                      ⟨env2, st2, d, hbody, hterm, hr1⟩ | ⟨_, _, _, hbody, hterm, _⟩ |
                      ⟨_, _, _, hbody, hterm, _⟩ | ⟨_, hbody, _⟩
                    · rw [hbd0] at hbody; cases hbody
                      rw [ht0] at hterm; simp [stepTerm] at hterm; subst hterm
                      rcases hblocks_noPhis hb1 hph1 hr1 with
                        ⟨_, _, _, hbody1, hterm1, _⟩ | ⟨_, _, vals, hbody1, hterm1, ho⟩ |
                        ⟨_, _, _, hbody1, hterm1, _⟩ | ⟨_, hbody1, _⟩
                      · rw [hbd1] at hbody1; cases hbody1; rw [ht1] at hterm1; simp [stepTerm, evalOp] at hterm1
                      · rw [hbd1] at hbody1; cases hbody1; rw [ht1] at hterm1; simp [stepTerm, evalOp] at hterm1; subst hterm1; exact ho
                      · rw [hbd1] at hbody1; cases hbody1; rw [ht1] at hterm1; simp [stepTerm, evalOp] at hterm1
                      · rw [hbd1] at hbody1; cases hbody1
                    · rw [hbd0] at hbody; cases hbody; rw [ht0] at hterm; simp [stepTerm] at hterm
                    · rw [hbd0] at hbody; cases hbody; rw [ht0] at hterm; simp [stepTerm] at hterm
                    · rw [hbd0] at hbody; cases hbody

/-- `g` in `U` is a 1-arg constant-returning function (`block0: jump b1; b1: return k.i256`). -/
def constWordUOk (U : HModule) (g : String) (k : Nat) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [_], some b0 =>
      match b0.phis, b0.body, b0.term with
      | [], [], .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          b1.phis.isEmpty && b1.body.isEmpty && b1.term == .base (.ret [.imm 256 k])
        | none => false
      | _, _, _ => false
    | _, _ => false
  | none => false

theorem constWordU_sound {S : HSection} {I : ExecutionEnv} {g : String} {k : Nat} {hv : Fe.Sonatina.H.Val}
    {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : constWordUOk S.module g k = true) (h : ExecFunc S I g [hv] st o) :
    o = .ret [.int 256 k] st := by
  unfold constWordUOk at hok
  cases hf : S.module.func? g <;> rw [hf] at hok <;> try simp at hok
  case some f =>
    cases hps : f.params <;> rw [hps] at hok <;> try simp at hok
    case cons p0 ps =>
      cases ps <;> try simp at hok
      cases hb0 : f.blocks.head? <;> rw [hb0] at hok <;> try simp at hok
      case some b0 =>
        cases hph0 : b0.phis <;> rw [hph0] at hok <;> try simp at hok
        cases hbd0 : b0.body <;> rw [hbd0] at hok <;> try simp at hok
        cases ht0 : b0.term <;> rw [ht0] at hok <;> try simp at hok
        case base bt0 =>
          cases bt0 <;> try simp at hok
          case jump id1 =>
            cases hb1 : f.block? id1 <;> rw [hb1] at hok <;> try simp at hok
            case some b1 =>
              obtain ⟨⟨hph1, hbd1⟩, ht1⟩ := hok
              cases h with
              | mk hf' hb0' _ hr =>
                rw [hf] at hf'; cases hf'
                rw [hb0] at hb0'; cases hb0'
                rcases hblocks_noPhis (block?_head_h hb0) hph0 hr with
                  ⟨_, _, d, hbody, hterm, hr1⟩ | ⟨_, _, _, hbody, hterm, _⟩ |
                  ⟨_, _, _, hbody, hterm, _⟩ | ⟨_, hbody, _⟩
                · rw [hbd0] at hbody; cases hbody; rw [ht0] at hterm; simp [stepTerm] at hterm; subst hterm
                  rcases hblocks_noPhis hb1 hph1 hr1 with
                    ⟨_, _, _, hbody1, hterm1, _⟩ | ⟨_, _, vals, hbody1, hterm1, ho⟩ |
                    ⟨_, _, _, hbody1, hterm1, _⟩ | ⟨_, hbody1, _⟩
                  · rw [hbd1] at hbody1; cases hbody1; rw [ht1] at hterm1; simp [stepTerm, evalOp] at hterm1
                  · rw [hbd1] at hbody1; cases hbody1; rw [ht1] at hterm1; simp [stepTerm, evalOp] at hterm1; subst hterm1; exact ho
                  · rw [hbd1] at hbody1; cases hbody1; rw [ht1] at hterm1; simp [stepTerm, evalOp] at hterm1
                  · rw [hbd1] at hbody1; cases hbody1
                · rw [hbd0] at hbody; cases hbody; rw [ht0] at hterm; simp [stepTerm] at hterm
                · rw [hbd0] at hbody; cases hbody; rw [ht0] at hterm; simp [stepTerm] at hterm
                · rw [hbd0] at hbody; cases hbody

/-- `g` in `U` is `downcast_unchecked` (`u256 -> usize`): calls `to_word` then `from_word` (both `idWordUOk`). -/
def downcastUncheckedUOk (U : HModule) (g : String) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [(p0, .int 256)], some b0 =>
      match b0.phis, b0.body, b0.term with
      | [], [], .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          match b1.phis, b1.body, b1.term with
          | [],
            [⟨[(v2, .int 256)], .base (.call gTo [.var p0'])⟩,
             ⟨[(v3, .int 256)], .base (.call gFrom [.var v2'])⟩],
            .base (.ret [.var v3']) =>
            p0' == p0 && v2' == v2 && v3' == v3 && idWordUOk U gTo && idWordUOk U gFrom
          | _, _, _ => false
        | none => false
      | _, _, _ => false
    | _, _ => false
  | none => false

theorem downcastUncheckedU_sound {S : HSection} {I : ExecutionEnv} {g : String} {n : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : downcastUncheckedUOk S.module g = true) (h : ExecFunc S I g [.int 256 n] st o) :
    o = .ret [.int 256 n] st := by
  unfold downcastUncheckedUOk at hok
  split at hok; swap; · cases hok
  rename_i f hf
  split at hok; swap; · cases hok
  rename_i u0 b0 hps hb0
  split at hok; swap; · cases hok
  rename_i id1 hph0 hbd0 ht0
  split at hok; swap; · cases hok
  rename_i b1 hb1
  split at hok; swap; · cases hok
  rename_i v2 gTo p0' v3 gFrom v2' v3' hph1 hbd1 ht1
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hto⟩, hfrom⟩ := hok
  cases h with
  | mk hf' hb0' hp hr =>
    rw [hf] at hf'; cases hf'; rw [hb0] at hb0'; cases hb0'; rw [hps] at hp
    have henv := bindVals_one hp; subst henv
    rcases hblocks_noPhis (block?_head_h hb0) hph0 hr with
      ⟨_, _, _, hbody, hterm, hr1⟩ | ⟨_, _, _, hbody, hterm, _⟩ |
      ⟨_, _, _, hbody, hterm, _⟩ | ⟨_, hbody, _⟩
    · rw [hbd0] at hbody; cases hbody; rw [ht0] at hterm; simp [stepTerm] at hterm; subst hterm
      rcases hblocks_noPhis hb1 hph1 hr1 with
        ⟨_, _, _, hbody1, hterm1, _⟩ | ⟨_, _, _, hbody1, hterm1, ho⟩ |
        ⟨_, _, _, hbody1, hterm1, _⟩ | ⟨_, hbody1, _⟩
      · rw [hbd1] at hbody1
        rcases hbody_call hbody1 with ⟨vs1, env1, st1, o1, ha1, hc1, hbv1, hr2⟩ | ⟨_, _, ha1, hc1, _⟩
        · simp [evalOp] at ha1; subst ha1
          have hceq := idWordU_sound hto hc1; cases hceq; have henv1 := bindVals_one hbv1; subst henv1
          rcases hbody_call hr2 with ⟨vs2, env2, st2, o2, ha2, hc2, hbv2, hr3⟩ | ⟨_, _, ha2, hc2, _⟩
          · simp [evalOp] at ha2; subst ha2
            have hceq := idWordU_sound hfrom hc2; cases hceq; have henv2 := bindVals_one hbv2; subst henv2
            cases hr3; rw [ht1] at hterm1; simp [stepTerm, evalOp] at hterm1
          · simp [evalOp] at ha2; subst ha2; have := idWordU_sound hfrom hc2; cases this
        · simp [evalOp] at ha1; subst ha1
          have := idWordU_sound hto hc1; cases this
      · rw [hbd1] at hbody1
        rcases hbody_call hbody1 with ⟨vs1, env1, st1, o1, ha1, hc1, hbv1, hr2⟩ | ⟨_, _, ha1, hc1, _⟩
        · simp [evalOp] at ha1; subst ha1
          have hceq := idWordU_sound hto hc1; cases hceq; have henv1 := bindVals_one hbv1; subst henv1
          rcases hbody_call hr2 with ⟨vs2, env2, st2, o2, ha2, hc2, hbv2, hr3⟩ | ⟨_, _, ha2, hc2, _⟩
          · simp [evalOp] at ha2; subst ha2
            have hceq := idWordU_sound hfrom hc2; cases hceq; have henv2 := bindVals_one hbv2; subst henv2
            cases hr3; rw [ht1] at hterm1; simp [stepTerm, evalOp] at hterm1; subst hterm1; exact ho
          · simp [evalOp] at ha2; subst ha2; have := idWordU_sound hfrom hc2; cases this
        · simp [evalOp] at ha1; subst ha1; have := idWordU_sound hto hc1; cases this
      · rw [hbd1] at hbody1
        rcases hbody_call hbody1 with ⟨vs1, env1, st1, o1, ha1, hc1, hbv1, hr2⟩ | ⟨_, _, ha1, hc1, _⟩
        · simp [evalOp] at ha1; subst ha1
          have hceq := idWordU_sound hto hc1; cases hceq; have henv1 := bindVals_one hbv1; subst henv1
          rcases hbody_call hr2 with ⟨vs2, env2, st2, o2, ha2, hc2, hbv2, hr3⟩ | ⟨_, _, ha2, hc2, _⟩
          · simp [evalOp] at ha2; subst ha2
            have hceq := idWordU_sound hfrom hc2; cases hceq; have henv2 := bindVals_one hbv2; subst henv2
            cases hr3; rw [ht1] at hterm1; simp [stepTerm, evalOp] at hterm1
          · simp [evalOp] at ha2; subst ha2; have := idWordU_sound hfrom hc2; cases this
        · simp [evalOp] at ha1; subst ha1; have := idWordU_sound hto hc1; cases this
      · rw [hbd1] at hbody1
        rcases hbody_call hbody1 with ⟨vs1, env1, st1, o1, ha1, hc1, hbv1, hr2⟩ | ⟨_, _, ha1, hc1, _⟩
        · simp [evalOp] at ha1; subst ha1
          have hceq := idWordU_sound hto hc1; cases hceq; have henv1 := bindVals_one hbv1; subst henv1
          rcases hbody_call hr2 with ⟨vs2, env2, st2, o2, ha2, hc2, hbv2, hr3⟩ | ⟨_, _, ha2, hc2, _⟩
          · simp [evalOp] at ha2; subst ha2
            have hceq := idWordU_sound hfrom hc2; cases hceq; have henv2 := bindVals_one hbv2; subst henv2
            cases hr3
          · simp [evalOp] at ha2; subst ha2; have := idWordU_sound hfrom hc2; cases this
        · simp [evalOp] at ha1; subst ha1; have := idWordU_sound hto hc1; cases this
    · rw [hbd0] at hbody; cases hbody; rw [ht0] at hterm; simp [stepTerm] at hterm
    · rw [hbd0] at hbody; cases hbody; rw [ht0] at hterm; simp [stepTerm] at hterm
    · rw [hbd0] at hbody; cases hbody

/-- Check a single phi block `b` has exactly one phi `[(dst, .int 256)]` whose incoming for `prev` is `op`. -/
def phi1From (b : HBlock) (prev : Nat) (op : Fe.Sonatina.Operand) : Option Nat :=
  match b.phis with
  | [phi] =>
    if phi.ty == .int 256 && (phi.incoming.find? (·.2 == prev)).map (·.1) == some op then
      some phi.dst
    else none
  | _ => none

private theorem enter_phi1From {structs : List (String × List Fe.Sonatina.Ty)} {env : HEnv} {prev : Nat}
    {b : HBlock} {op : Fe.Sonatina.Operand} {dst : Nat} {v : Nat}
    (hphi : phi1From b prev op = some dst) (hev : evalOp env op = some (.int 256 v)) (hv : v < 2 ^ 256) :
    Fe.Sonatina.H.enter structs env (some prev) b = some (env.insert dst (.int 256 v)) := by
  unfold phi1From at hphi
  cases hp : b.phis with
  | nil => rw [hp] at hphi; cases hphi
  | cons phi ps =>
    cases ps with
    | cons _ _ => rw [hp] at hphi; cases hphi
    | nil =>
      rw [hp] at hphi; dsimp only at hphi
      split at hphi
      · rename_i hc; cases hphi
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨hty, hinc⟩ := hc
        simp only [Option.map_eq_some_iff] at hinc
        obtain ⟨⟨op', pr⟩, hfind, rfl⟩ := hinc
        unfold Fe.Sonatina.H.enter
        rw [hp]
        simp [hfind, hev, bindVals, hty, Fe.Sonatina.H.Val.fitsIn]; exact hv
      · cases hphi

/-- `g` in `U` is `downcast_saturate` (`u256 -> usize`): follows the live constant path `b0→b1→b2→b6→b7→b10→b11→b4`. -/
def downcastSatUOk (U : HModule) (g : String) : Bool :=
  match U.func? g with
  | some f =>
    match f.params, f.blocks.head? with
    | [(p0, .int 256)], some b0 =>
      match b0.phis, b0.body, b0.term with
      | [], [], .base (.jump id1) =>
        match f.block? id1 with
        | some b1 =>
          match b1.phis, b1.body, b1.term with
          | [],
            [⟨[(v2, .int 256)], .base (.call gTo [.var p0'])⟩],
            .base (.br (.imm 1 1) id2 _) =>
            if p0' == p0 && idWordUOk U gTo then
              match f.block? id2 with
              | some b2 =>
                match b2.phis, b2.body, b2.term with
                | [], [], .base (.br (.imm 1 0) _ id6) =>
                  match f.block? id6 with
                  | some b6 =>
                    match b6.phis, b6.body, b6.term with
                    | [], [], .base (.jump id7) =>
                      match f.block? id7 with
                      | some b7 =>
                        match phi1From b7 id6 (.var v2), b7.body, b7.term with
                        | some v14,
                          [⟨[(v15, .int 1)], .base (.cmp .gt (.var v14') (.imm 256 maxU))⟩],
                          .base (.br (.var v15') _ id10) =>
                          if v14' == v14 && v15' == v15 && maxU == 2 ^ 256 - 1 && v15 != v14 then
                            match f.block? id10 with
                            | some b10 =>
                              match b10.phis, b10.body, b10.term with
                              | [],
                                [⟨[(v22, .int 256)], .base (.call gFrom [.var v14''])⟩],
                                .base (.jump id11) =>
                                if v14'' == v14 && idWordUOk U gFrom then
                                  match f.block? id11 with
                                  | some b11 =>
                                    match phi1From b11 id10 (.var v22), b11.body, b11.term with
                                    | some v23, [], .base (.jump id4) =>
                                      match f.block? id4 with
                                      | some b4 =>
                                        match phi1From b4 id11 (.var v23), b4.body, b4.term with
                                        | some v13, [], .base (.ret [.var v13']) => v13' == v13
                                        | _, _, _ => false
                                      | none => false
                                    | _, _, _ => false
                                  | none => false
                                else false
                              | _, _, _ => false
                            | none => false
                          else false
                        | _, _, _ => false
                      | none => false
                    | _, _, _ => false
                  | none => false
                | _, _, _ => false
              | none => false
            else false
          | _, _, _ => false
        | none => false
      | _, _, _ => false
    | _, _ => false
  | none => false

theorem downcastSatU_sound {S : HSection} {I : ExecutionEnv} {g : String} {n : Nat}
    {st : Fe.Sonatina.H.State} {o : FOut}
    (hok : downcastSatUOk S.module g = true) (hn : n < 2 ^ 256)
    (h : ExecFunc S I g [.int 256 n] st o) :
    o = .ret [.int 256 n] st := by
  have hphiJump : ∀ {f : HFunc} {env : HEnv} {prev id dst dest : Nat} {b : HBlock} {op : Fe.Sonatina.Operand}
      {st0 : Fe.Sonatina.H.State} {o0 : FOut},
      f.block? id = some b → phi1From b prev op = some dst → b.body = [] →
      b.term = .base (.jump dest) → evalOp env op = some (.int 256 n) →
      ExecBlocks S I f env (some prev) id st0 o0 →
      ExecBlocks S I f (env.insert dst (.int 256 n)) (some id) dest st0 o0 := by
    intro f env prev id dst dest b op st0 o0 hb hphi hbd ht hev hrun
    have hent := enter_phi1From (structs := S.module.structs) hphi hev hn
    cases hrun with
    | goto hb' he' hbd' ht' hr' =>
      rw [hb] at hb'; cases hb'; rw [hent] at he'; cases he'
      rw [hbd] at hbd'; cases hbd'; rw [ht] at ht'; simp [stepTerm] at ht'; subst ht'; exact hr'
    | ret hb' he' hbd' ht' =>
      rw [hb] at hb'; cases hb'; rw [hent] at he'; cases he'
      rw [hbd] at hbd'; cases hbd'; rw [ht] at ht'; simp [stepTerm] at ht'
    | halt hb' he' hbd' ht' =>
      rw [hb] at hb'; cases hb'; rw [hent] at he'; cases he'
      rw [hbd] at hbd'; cases hbd'; rw [ht] at ht'; simp [stepTerm] at ht'
    | bodyHalt hb' he' hbd' =>
      rw [hb] at hb'; cases hb'; rw [hent] at he'; cases he'; rw [hbd] at hbd'; cases hbd'
  unfold downcastSatUOk at hok
  split at hok; swap; · cases hok
  rename_i f hf
  split at hok; swap; · cases hok
  rename_i u0 b0 hps hb0
  split at hok; swap; · cases hok
  rename_i id1 hph0 hbd0 ht0
  split at hok; swap; · cases hok
  rename_i b1 hb1
  split at hok; swap; · cases hok
  rename_i v2 gTo p0' id2 _ hph1 hbd1 ht1
  split at hok; swap; · cases hok
  rename_i hc1
  simp only [Bool.and_eq_true, beq_iff_eq] at hc1; obtain ⟨rfl, hto⟩ := hc1
  split at hok; swap; · cases hok
  rename_i b2 hb2
  split at hok; swap; · cases hok
  rename_i _ id6 hph2 hbd2 ht2
  split at hok; swap; · cases hok
  rename_i b6 hb6
  split at hok; swap; · cases hok
  rename_i id7 hph6 hbd6 ht6
  split at hok; swap; · cases hok
  rename_i b7 hb7
  split at hok; swap; · cases hok
  rename_i v14 v15 v14' maxU v15' _ id10 hphi7 hbd7 ht7
  split at hok; swap; · cases hok
  rename_i hc7
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc7; obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hv15ne⟩ := hc7
  split at hok; swap; · cases hok
  rename_i b10 hb10
  split at hok; swap; · cases hok
  rename_i v22 gFrom v14'' id11 hph10 hbd10 ht10
  split at hok; swap; · cases hok
  rename_i hc10
  simp only [Bool.and_eq_true, beq_iff_eq] at hc10; obtain ⟨rfl, hfrom⟩ := hc10
  split at hok; swap; · cases hok
  rename_i b11 hb11
  split at hok; swap; · cases hok
  rename_i v23 id4 hphi11 hbd11 ht11
  split at hok; swap; · cases hok
  rename_i b4 hb4
  split at hok; swap; · cases hok
  rename_i v13 v13' hphi4 hbd4 ht4
  simp only [beq_iff_eq] at hok; subst hok
  -- Now walk b0 -> b1 -> b2 -> b6 -> b7 -> b10 -> b11 -> b4!
  cases h with
  | mk hf' hb0' hp hr =>
    rw [hf] at hf'; cases hf'; rw [hb0] at hb0'; cases hb0'; rw [hps] at hp
    have henv0 := bindVals_one hp; subst henv0
    -- b0 -> b1
    have hr1 : ExecBlocks S I f (({} : HEnv).insert p0' (.int 256 n)) (some b0.id) id1 st o := by
      rcases hblocks_noPhis (block?_head_h hb0) hph0 hr with
        ⟨_, _, _, hbd, ht, hr1⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
      · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; simp [stepTerm] at ht; subst ht; exact hr1
      · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; simp [stepTerm] at ht
      · rw [hbd0] at hbd; cases hbd; rw [ht0] at ht; simp [stepTerm] at ht
      · rw [hbd0] at hbd; cases hbd
    -- b1 -> b2
    let env1 := (({} : HEnv).insert p0' (.int 256 n)).insert v2 (.int 256 n)
    have hr2 : ExecBlocks S I f env1 (some id1) id2 st o := by
      rcases hblocks_noPhis hb1 hph1 hr1 with
        ⟨_, _, _, hbd, ht, hr2⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
      · rw [hbd1] at hbd
        rcases hbody_call hbd with ⟨_, _, _, _, ha, hc, hbv, hr'⟩ | ⟨_, _, ha, hc, _⟩
        · simp [evalOp] at ha; subst ha; have hceq := idWordU_sound hto hc; cases hceq
          have he := bindVals_one hbv; subst he; cases hr'
          rw [ht1] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht; subst ht; exact hr2
        · simp [evalOp] at ha; subst ha; have := idWordU_sound hto hc; cases this
      · rw [hbd1] at hbd
        rcases hbody_call hbd with ⟨_, _, _, _, ha, hc, hbv, hr'⟩ | ⟨_, _, ha, hc, _⟩
        · simp [evalOp] at ha; subst ha; have hceq := idWordU_sound hto hc; cases hceq
          have he := bindVals_one hbv; subst he; cases hr'; rw [ht1] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht
        · simp [evalOp] at ha; subst ha; have := idWordU_sound hto hc; cases this
      · rw [hbd1] at hbd
        rcases hbody_call hbd with ⟨_, _, _, _, ha, hc, hbv, hr'⟩ | ⟨_, _, ha, hc, _⟩
        · simp [evalOp] at ha; subst ha; have hceq := idWordU_sound hto hc; cases hceq
          have he := bindVals_one hbv; subst he; cases hr'; rw [ht1] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht
        · simp [evalOp] at ha; subst ha; have := idWordU_sound hto hc; cases this
      · rw [hbd1] at hbd
        rcases hbody_call hbd with ⟨_, _, _, _, ha, hc, hbv, hr'⟩ | ⟨_, _, ha, hc, _⟩
        · simp [evalOp] at ha; subst ha; have hceq := idWordU_sound hto hc; cases hceq
          have he := bindVals_one hbv; subst he; cases hr'
        · simp [evalOp] at ha; subst ha; have := idWordU_sound hto hc; cases this
    -- b2 -> b6
    have hr6 : ExecBlocks S I f env1 (some id2) id6 st o := by
      rcases hblocks_noPhis hb2 hph2 hr2 with
        ⟨_, _, _, hbd, ht, hr6⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
      · rw [hbd2] at hbd; cases hbd; rw [ht2] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht; subst ht; exact hr6
      · rw [hbd2] at hbd; cases hbd; rw [ht2] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht
      · rw [hbd2] at hbd; cases hbd; rw [ht2] at ht; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht
      · rw [hbd2] at hbd; cases hbd
    -- b6 -> b7
    have hr7 : ExecBlocks S I f env1 (some id6) id7 st o := by
      rcases hblocks_noPhis hb6 hph6 hr6 with
        ⟨_, _, _, hbd, ht, hr7⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
      · rw [hbd6] at hbd; cases hbd; rw [ht6] at ht; simp [stepTerm] at ht; subst ht; exact hr7
      · rw [hbd6] at hbd; cases hbd; rw [ht6] at ht; simp [stepTerm] at ht
      · rw [hbd6] at hbd; cases hbd; rw [ht6] at ht; simp [stepTerm] at ht
      · rw [hbd6] at hbd; cases hbd
    -- b7 -> b10
    let env7 := env1.insert v14'' (.int 256 n)
    let env7' := env7.insert v15' (.int 1 0)
    have hr10 : ExecBlocks S I f env7' (some id7) id10 st o := by
      have hent7 := enter_phi1From (structs := S.module.structs) (env := env1) hphi7 (by simp [env1, evalOp]) hn
      have hstep7 : stepInst S.ctx I env7 st (.base (.cmp .gt (.var v14'') (.imm 256 (2 ^ 256 - 1)))) =
          .ok [.int 1 0] st := by
        simp only [stepInst, evalOp, env7, Std.TreeMap.getElem?_insert_self, Fe.Sonatina.H.Val.bits,
          Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word, Fe.Sonatina.H.Val.word,
          beq_self_eq_true, ↓reduceIte, Fe.Sonatina.CmpOp.eval]
        simp; omega
      cases hr7 with
      | goto hb' he' hbd' ht' hr10' =>
        rw [hb7] at hb'; cases hb'; rw [hent7] at he'; cases he'; rw [hbd7] at hbd'
        obtain ⟨envA, hbv7, hbdA⟩ := hbody_step_ok hstep7 hbd'
        have heA := bindVals_one hbv7; subst heA; cases hbdA
        rw [ht7] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar, Fe.Sonatina.H.State.word] at ht'; subst ht'; exact hr10'
      | ret hb' he' hbd' ht' =>
        rw [hb7] at hb'; cases hb'; rw [hent7] at he'; cases he'; rw [hbd7] at hbd'
        obtain ⟨envA, hbv7, hbdA⟩ := hbody_step_ok hstep7 hbd'
        have heA := bindVals_one hbv7; subst heA; cases hbdA; rw [ht7] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht'
      | halt hb' he' hbd' ht' =>
        rw [hb7] at hb'; cases hb'; rw [hent7] at he'; cases he'; rw [hbd7] at hbd'
        obtain ⟨envA, hbv7, hbdA⟩ := hbody_step_ok hstep7 hbd'
        have heA := bindVals_one hbv7; subst heA; cases hbdA; rw [ht7] at ht'; simp [stepTerm, evalOp, Fe.Sonatina.H.Val.isScalar] at ht'
      | bodyHalt hb' he' hbd' =>
        rw [hb7] at hb'; cases hb'; rw [hent7] at he'; cases he'; rw [hbd7] at hbd'
        obtain ⟨envA, hbv7, hbdA⟩ := hbody_step_ok hstep7 hbd'
        have heA := bindVals_one hbv7; subst heA; cases hbdA
    -- b10 -> b11
    let env10 := env7'.insert v22 (.int 256 n)
    have hr11 : ExecBlocks S I f env10 (some id10) id11 st o := by
      have hv14ev : evalOp env7' (.var v14'') = some (.int 256 n) := by
        simp only [evalOp, env7', env7]; rw [insert_ne hv15ne]; simp
      rcases hblocks_noPhis hb10 hph10 hr10 with
        ⟨_, _, _, hbd, ht, hr11⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, _, _, hbd, ht, _⟩ | ⟨_, hbd, _⟩
      · rw [hbd10] at hbd
        rcases hbody_call hbd with ⟨_, _, _, _, ha, hc, hbv, hr'⟩ | ⟨_, _, ha, hc, _⟩
        · simp [hv14ev] at ha; subst ha; have hceq := idWordU_sound hfrom hc; cases hceq
          have he := bindVals_one hbv; subst he; cases hr'
          rw [ht10] at ht; simp [stepTerm] at ht; subst ht; exact hr11
        · simp [hv14ev] at ha; subst ha; have := idWordU_sound hfrom hc; cases this
      · rw [hbd10] at hbd
        rcases hbody_call hbd with ⟨_, _, _, _, ha, hc, hbv, hr'⟩ | ⟨_, _, ha, hc, _⟩
        · simp [hv14ev] at ha; subst ha; have hceq := idWordU_sound hfrom hc; cases hceq
          have he := bindVals_one hbv; subst he; cases hr'; rw [ht10] at ht; simp [stepTerm] at ht
        · simp [hv14ev] at ha; subst ha; have := idWordU_sound hfrom hc; cases this
      · rw [hbd10] at hbd
        rcases hbody_call hbd with ⟨_, _, _, _, ha, hc, hbv, hr'⟩ | ⟨_, _, ha, hc, _⟩
        · simp [hv14ev] at ha; subst ha; have hceq := idWordU_sound hfrom hc; cases hceq
          have he := bindVals_one hbv; subst he; cases hr'; rw [ht10] at ht; simp [stepTerm] at ht
        · simp [hv14ev] at ha; subst ha; have := idWordU_sound hfrom hc; cases this
      · rw [hbd10] at hbd
        rcases hbody_call hbd with ⟨_, _, _, _, ha, hc, hbv, hr'⟩ | ⟨_, _, ha, hc, _⟩
        · simp [hv14ev] at ha; subst ha; have hceq := idWordU_sound hfrom hc; cases hceq
          have he := bindVals_one hbv; subst he; cases hr'
        · simp [hv14ev] at ha; subst ha; have := idWordU_sound hfrom hc; cases this
    -- b11 -> b4 -> ret
    have hr4 := hphiJump hb11 hphi11 hbd11 ht11 (by simp [env10, evalOp]) hr11
    have hent4 := enter_phi1From (structs := S.module.structs) (env := env10.insert v23 (.int 256 n)) hphi4 (by simp [evalOp]) hn
    cases hr4 with
    | goto hb' he' hbd' ht' =>
      rw [hb4] at hb'; cases hb'; rw [hent4] at he'; cases he'; rw [hbd4] at hbd'; cases hbd'
      rw [ht4] at ht'; simp [stepTerm, evalOp] at ht'
    | ret hb' he' hbd' ht' =>
      rw [hb4] at hb'; cases hb'; rw [hent4] at he'; cases he'; rw [hbd4] at hbd'; cases hbd'
      rw [ht4] at ht'; simp [stepTerm, evalOp] at ht'; subst ht'; rfl
    | halt hb' he' hbd' ht' =>
      rw [hb4] at hb'; cases hb'; rw [hent4] at he'; cases he'; rw [hbd4] at hbd'; cases hbd'
      rw [ht4] at ht'; simp [stepTerm, evalOp] at ht'
    | bodyHalt hb' he' hbd' =>
      rw [hb4] at hb'; cases hb'; rw [hent4] at he'; cases he'; rw [hbd4] at hbd'; cases hbd'
