import Fe.Sonatina.Steps.SpillStepSound
import Fe.Sonatina.Steps.CfgCleanupSound

/-!
# `cfg_cleanup` on `ExecSp`

The simulation (`CR`, `CfgCleanupSound.lean`): the output at block `b` entered from output block
`p'` against the input at `b` entered from the last block `q` of the input's path.  One output
block runs its chain's statements against the input's blocks of the chain (`stmts_sp`, each
statement through `σ` reading the input's values, `hat_congr`); between two blocks of the chain the
output's derivation is split (`ExecSpBody.split`) and the input steps alone through the link's
terminator, its tunnel blocks (`walk_sp`, bodies empty, so no havoc is needed) and the next
block's phis.  A block cut after a call the table claims does not return: the output's call
returns, so the input's does or panics (`CallLift`), and it does not return (`NoRetSp`).
-/

namespace Fe.Sonatina.Steps

open Ethereum Fe Fe.EVM

section cc

variable {O : Option (List Summary)} {f f' : Func}

/-- The input steps alone through a tunnel block: empty, a jump. -/
theorem tunnel_sp {E : SpEnv} {Cl : SpCallRel} {inh : List Nat} {env : Env} {r t t₂ : Nat}
    {tb : Block} (htb : f.block? t = some tb) (hbody : tb.body = []) (hterm : tb.term = .jump t₂)
    {e₂ : Env} (he : enterOpt env (some r) tb = some e₂) (w : World) :
    Reach E Cl f inh (env, some r, t) w (e₂, some t, t₂) w :=
  .step ⟨tb, e₂, htb, by rw [enter_eq, he]; simp only [lift, Fe.M.exec_pure], w, Havoc.refl _ _ _,
    .ok (e₂, w), by rw [hbody]; exact .nil,
    TermSp.of_run (by rw [hterm]; simp only [runTerm, Fe.M.exec_pure])⟩ (.refl _ _)

/-- From a slot target, the input runs through the tunnel blocks the check walked, to the state
    entering the output's target, keeping the invariants; the operands there read as `θ'` says at
    the slot's block's end. -/
theorem walk_sp {sig : Sigs} {syms : List String} (hwf : f.wf sig syms = true)
    (F : CCFacts O f f') {E : SpEnv} {Cl : SpCallRel} {inh : List Nat} {d' : Nat} {e' e₀ : Env}
    (hds : DomSub f' e') :
    ∀ (n : Nat) (θ : Operand → Operand) (r t : Nat) (env : Env) (q : Nat)
      (θ' : Operand → Operand), (CCtx.of O f f').walk d' n θ r t = some (q, θ') →
      BlockInv f (domTree f) (env, some r, t) → PointTPI (CCtx.of O f f') f env r →
      (CCtx.of O f f').live r = true → (CCtx.of O f f').cutAt r = false → EnvSub e' env →
      (∀ a, opVal env a = opVal e₀ (θ a)) →
      ∃ env₁, (∀ w, Reach E Cl f inh (env, some r, t) w (env₁, some q, d') w) ∧
        BlockInv f (domTree f) (env₁, some q, d') ∧ PointTPI (CCtx.of O f f') f env₁ q ∧
        (CCtx.of O f f').live q = true ∧ (CCtx.of O f f').cutAt q = false ∧ EnvSub e' env₁ ∧
        ∀ a, opVal env₁ a = opVal e₀ (θ' a)
  | 0, _, _, _, _, _, _, hw, _, _, _, _, _, _ => by simp [CCtx.walk] at hw
  | n + 1, θ, r, t, env, q, θ', hw, hi, ht, hl, hc, hes, hθ => by
    unfold CCtx.walk at hw
    split at hw
    · next htd =>
      simp only [beq_iff_eq] at htd
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      subst htd
      exact ⟨env, fun _ => .refl _ _, hi, ht, hl, hc, hes, hθ⟩
    · cases htn : (CCtx.of O f f').tunnel t with
      | none => rw [htn] at hw; cases hw
      | some p =>
      rcases p with ⟨tb, t₂⟩
      rw [htn] at hw
      obtain ⟨htb, hbody, hno, hlt, hterm⟩ := tunnel_spec htn
      have hmem := List.mem_of_find?_eq_some htb
      obtain ⟨e₂, he₂⟩ := enter_total hwf F.ssa hi htb
      have hpz : PointInv f (domTree f) t 0 e₂ := returns_lift_some
        (by rw [← he₂, ← enter_eq]; exact point_zero hwf F.valid hi htb)
      have hbi : BlockInv f (domTree f) (e₂, some t, t₂) :=
        blockInv_of_point F.valid htb hi.2.2.1 (by rw [hbody]; exact hpz)
          (by rw [hterm]; exact List.mem_singleton_self _)
      have htp := tpi_enter hwf F hi ht hl hc htb he₂
      have hct : (CCtx.of O f f').cutAt t = false := by
        simp only [CCtx.cutAt, CCtx.find_B, htb, Option.any_some, cut, trimIdx, hbody,
          List.findIdx?_nil, Option.isSome_none]
      have hes₂ := envSub_enter_gone F hes hds htb hlt hno he₂
      have hθ₂ : ∀ a, opVal e₂ a = opVal e₀ (CCtx.through θ tb r a) := by
        obtain ⟨vals, hF2, hlen, rfl⟩ := enterOpt_spec he₂
        have hU := UniqueDefs.of_ssa F.ssa
        intro a
        cases a with
        | var w =>
          simp only [CCtx.through]
          cases hfd : tb.phis.find? (·.dst == w) with
          | none =>
            show (List.foldl bindStep env _)[w]? = _
            rw [fold_get_not _ _ _ (by
              rw [enter_keys hlen]
              intro hm
              obtain ⟨φ, hφ, e⟩ := List.mem_map.mp hm
              have := List.find?_eq_none.mp hfd φ hφ
              simp [e] at this)]
            exact hθ (.var w)
          | some φ =>
            have hφ := List.mem_of_find?_eq_some hfd
            have hφd : φ.dst = w := by simpa using List.find?_some hfd
            obtain ⟨ao, val, hinc, hov, hget⟩ := enter_val hF2 hlen (hU.phis hmem) hφ
            simp only [hinc]
            show (List.foldl bindStep env _)[w]? = _
            rw [← hφd, hget, ← hθ ao, hov,
              ((Func.wf_words hwf).2 tb hmem).1 φ hφ, phi_val_word hwf hmem hφ (inc_mem hinc)
                hi.1 hov]
        | imm bits v => exact hθ (.imm bits v)
      obtain ⟨env₁, hpre, hrest⟩ :=
        walk_sp hwf F hds n _ t t₂ e₂ q θ' hw hbi htp hlt hct hes₂ hθ₂
      exact ⟨env₁, fun w => (tunnel_sp htb hbody hterm he₂ w).trans (hpre w), hrest⟩

/-- Statements of an input block against the same statements through `σ` in the output. -/
theorem stmts_sp {sig : Sigs} {syms : List String} (hwf : f.wf sig syms = true)
    (F : CCFacts O f f') {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl) {fn : String}
    {inh : List Nat} {b : Nat} {blk : Block} (hb : f.block? b = some blk) {ob : Block}
    (hob : ob ∈ f'.blocks) :
    ∀ n k e' e (sl : Bool), k + n ≤ blk.body.length →
      (∀ s ∈ (blk.body.drop k).take n, s.mapOps (CCtx.of O f f').hat ∈ ob.body) →
      Mid O f f' e' e b k → ∀ w' w, WRel w' w → ∀ out',
      ExecSpBody E Cl' fn inh sl e'
        (((blk.body.drop k).take n).map (Stmt.mapOps (CCtx.of O f f').hat)) w' out' →
      ∃ out, ExecSpBody E Cl fn inh sl e ((blk.body.drop k).take n) w out ∧
        SpResV (fun e₂' e₂ => Mid O f f' e₂' e₂ b (k + n)) out' out
  | 0, k, e', e, _, _, _, hm, w', w, hw, out', D => by
    simp only [List.take_zero, List.map_nil] at D ⊢
    obtain ⟨w1, hv, rfl⟩ := ExecSpBody.nil_inv D
    obtain ⟨w1i, hvi, hw1⟩ := WRel.havoc hw hv
    exact ⟨_, .havoc hvi .nil, Or.inr ⟨hm, hw1⟩⟩
  | n + 1, k, e', e, sl, hk, hin, hm, w', w, hw, out', D => by
    have hmem := List.mem_of_find?_eq_some hb
    have hid : blk.id = b := by simpa using List.find?_some hb
    have hlt : k < blk.body.length := by omega
    have hs : blk.body[k]? = some blk.body[k] := List.getElem?_eq_getElem hlt
    have hdt : (blk.body.drop k).take (n + 1) = blk.body[k] :: (blk.body.drop (k + 1)).take n := by
      rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons]
    rw [hdt] at hin D ⊢
    rw [show k + (n + 1) = k + 1 + n by omega]
    generalize blk.body[k] = s at hs hin D ⊢
    obtain ⟨hes, hds, hpi, htp, hr⟩ := hm
    have hsob : s.mapOps (CCtx.of O f f').hat ∈ ob.body := hin s (List.mem_cons_self ..)
    have hmach : (s.mapOps (CCtx.of O f f').hat).inst.machine = true :=
      Func.machine_of_mem F.machine' hob _ hsob
    have hsm : s.inst.machine = true :=
      Func.machine_block (Func.wf_machine hwf) hb s (List.mem_of_getElem? hs)
    have hcong : ∀ a ∈ s.inst.args, opVal e ((CCtx.of O f f').hat a) = opVal e a := fun a ha =>
      hat_congrE hwf F htp (hid ▸ (ssa_block F.ssa hmem (hid ▸ hr)).2.1 k s hs a ha)
    simp only [List.map_cons] at D
    refine ExecSpBody.step_map hcall (fun _ _ => rfl) hes hpi.1.int hsm hmach hcong
      (fun vals w₂' w₂ out'' hiv hl _ _ hw₂ D'' => ?_) hw D
    refine stmts_sp hwf F hcall hb hob n (k + 1) _ _ _ (by omega)
      (fun s' hs' => hin s' (List.mem_cons_of_mem _ hs')) ⟨EnvSub.fold hes _, fun k' hk' => ?_,
        point_succ' hwf hb hs hpi hiv hl,
        tpi_stmt hwf F hb hr hs htp _ fun y hy => (List.of_mem_zip hy).1, hr⟩ w₂' w₂ hw₂ out'' D''
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk'
    rcases fold_get_cases _ _ _ _ hv with ⟨x, hx, rfl, _⟩ | ⟨he, _⟩
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hsob
      exact defsOf_isSome (stmt_def hob hj (List.of_mem_zip hx).1)
    · exact hds k' (by rw [he]; rfl)

/-- The input's run from inside block `b` (`cb`), entered with `e`, its slot havoc at its start
    done, at `w`. -/
def InFrom (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) (b : Nat) (cb : Block)
    (e : Env) (w : World) (out : Except (Exit World) (List Val × World)) : Prop :=
  ∃ ob, ExecSpBody E Cl f.name inh true e cb.body w ob ∧ AfterBody E Cl f inh b cb ob out

/-- The states the input reaches from inside block `b` (`cb`), entered with `e`, its slot havoc at
    its start done, at `w`. -/
def InReach (E : SpEnv) (Cl : SpCallRel) (f : Func) (inh : List Nat) (b : Nat) (cb : Block)
    (e : Env) (w : World) (t : BState) (w₁ : World) : Prop :=
  ∃ ob, ExecSpBody E Cl f.name inh true e cb.body w ob ∧ AfterBodyR E Cl f inh b cb ob t w₁

/-- The last block's terminator against the output's: each slot through its tunnel blocks to
    a state related to the output's target. -/
theorem term_sp {sig : Sigs} {syms : List String} (hwf : f.wf sig syms = true)
    (F : CCFacts O f f') {E : SpEnv} {Cl : SpCallRel} {inh : List Nat} {ob : Block} {cm : Nat}
    {cmb : Block} (hcm : f.block? cm = some cmb) (hlive : (CCtx.of O f f').live cm = true)
    (htrim : trimIdx O cmb = none)
    (ht : termRel (fun d' d => (CCtx.of O f f').slotOk ob.id cmb.id cmb.body.length d' d) ob.term
      (cmb.term.mapOps (CCtx.of O f f').hat) = true)
    {e' e : Env} (hm : Mid O f f' e' e cm cmb.body.length) {w' w : World} (hw : WRel w' w)
    {r' : Except (Exit World) (Next × World)} (hr' : (runTerm e' ob.term).exec E.I w' = some r') :
    SimOut (CR O f f') ob.id (AfterTerm E Cl f inh cm cmb e w)
      (AfterTermR E Cl f inh cm cmb e w) r' := by
  obtain ⟨hes, hds, hpi, htp, hr⟩ := hm
  have hmem := List.mem_of_find?_eq_some hcm
  have hid : cmb.id = cm := by simpa using List.find?_some hcm
  have hcong : ∀ a ∈ cmb.term.args, opVal e ((CCtx.of O f f').hat a) = opVal e a := fun a ha =>
    hat_congrE hwf F htp (hid ▸ (ssa_block F.ssa hmem (hid ▸ hr)).2.2 a ha)
  have hdef : ∀ op ∈ (cmb.term.mapOps (CCtx.of O f f').hat).args, ∃ v, intVal e op = some v := by
    rw [Term.args_mapOps]
    intro op hop
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hop
    obtain ⟨n, hn⟩ := term_defined hwf F.ssa hcm hr hpi a ha
    exact ⟨_, by unfold intVal at hn ⊢; rw [hcong a ha]; exact hn⟩
  have happ := approx_runTerm _ hes ob.term _ ht hdef
  rw [runTerm_mapOps _ hcong] at happ
  refine SimOut.of_term hw happ hpi.1.int (S := fun _ => True) (fun _ _ _ _ _ => trivial) (fun d' d hslot _ hd w₃ => ?_) hr'
  unfold CCtx.slotOk at hslot
  rcases hwk : (CCtx.of O f f').walk d' (CCtx.of O f f').fuel id cmb.id d with _ | ⟨q, θ⟩
  · rw [hwk] at hslot; cases hslot
  rw [hwk] at hslot
  dsimp only at hslot
  rw [hid] at hwk
  have hbi := blockInv_of_point F.valid hcm hr hpi hd
  have hcc : (CCtx.of O f f').cutAt cm = false := by
    simp only [CCtx.cutAt, CCtx.find_B, hcm, Option.any_some, cut]
    show (trimIdx O cmb).isSome = false
    rw [htrim]; rfl
  obtain ⟨env₁, hpre, hbi₁, htp₁, hl₁, hc₁, hes₁, hθ⟩ :=
    walk_sp (E := E) (Cl := Cl) (inh := inh) hwf F hds _ id cm d e q θ hwk hbi htp hlive hcc hes
      fun _ => rfl
  obtain ⟨_, _, hall⟩ := arrive_spec hslot
  refine ⟨(env₁, some q, d'), hpre w₃, rfl, hes₁, hds, hbi₁,
    Or.inr ⟨ob.id, q, rfl, rfl, hl₁, hc₁, htp₁, ?_⟩⟩
  intro ob₂ hob₂ φ' hφ' val hval
  obtain ⟨ib, hib, hph⟩ := hall ob₂ (by rw [CCtx.find_B']; exact hob₂)
  obtain ⟨o', ho', hov'⟩ := Option.bind_eq_some_iff.mp hval
  obtain ⟨φ, hφ, hdst, hty, a, ha, rfl, huse⟩ := hph φ' hφ' o' ho'
  refine ⟨ib, φ, by rw [← CCtx.find_B O f f']; exact hib, hφ, hdst, hty, ?_⟩
  rw [ha, Option.bind_some, hθ a, ← hat_congr hwf F htp (hid ▸ huse)]
  exact hes.opVal hov'

/-- An output block's chain against the input's run from inside its first block. -/
theorem chain_sp {sig : Sigs} {syms : List String} (hwf : f.wf sig syms = true)
    (F : CCFacts O f f') {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl)
    (hnr : NoRetSp O Cl) {inh : List Nat} {ob : Block} (hob : ob ∈ f'.blocks) :
    ∀ (ch : List Nat) (cid : Nat) (cb : Block), f.block? cid = some cb →
      (CCtx.of O f f').linksOk (cid :: ch) = true → ∀ cmb : Block,
      ((cid :: ch).getLast? >>= (CCtx.of O f f').B.find?) = some cmb →
      (CCtx.of O f f').termOk ob cmb = true →
      (∀ s ∈ (CCtx.of O f f').chainBody (cid :: ch), s.mapOps (CCtx.of O f f').hat ∈ ob.body) →
      ∀ e' e (sl : Bool), Mid O f f' e' e cid 0 → ∀ w' w, WRel w' w → ∀ out',
      ExecSpBody E Cl' f.name inh sl e'
        (((CCtx.of O f f').chainBody (cid :: ch)).map (Stmt.mapOps (CCtx.of O f f').hat)) w' out' →
      ∀ r', TermOut E f.name inh ob out' r' →
      SimOut (CR O f f') ob.id (InFrom E Cl f inh cid cb e w) (InReach E Cl f inh cid cb e w) r' := by
  intro ch
  induction ch with
  | nil =>
    intro cid cb hcb hlinks cmb hlast hterm hin e' e sl hm w' w hw out' D r' hout'
    simp only [List.getLast?_singleton, Option.bind_eq_bind, Option.bind_some, CCtx.find_B, hcb,
      Option.some.injEq] at hlast
    subst hlast
    have hcbody : (CCtx.of O f f').chainBody [cid] = (CCtx.of O f f').lastBody cb := by
      simp only [CCtx.chainBody, CCtx.find_B, hcb, Option.map_some, Option.getD_some]
    rw [hcbody] at hin D
    unfold CCtx.lastBody at hin D
    unfold CCtx.termOk at hterm
    cases htr : trimIdx (CCtx.of O f f').O cb with
    | some k =>
      simp only [htr] at hin D
      obtain ⟨hk, hck, _⟩ := List.findIdx?_eq_some_iff_getElem.mp htr
      obtain ⟨out, hout, hres⟩ := stmts_sp hwf F hcall hcb hob (k + 1) 0 e' e sl (by omega)
        (by simpa using hin) hm w' w hw out' (by simpa using D)
      simp only [List.drop_zero] at hout
      replace hout := hout.sl_mono (sl₂ := true) fun _ => rfl
      have hmk : cb.body[k] ∈ cb.body.take (k + 1) := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      -- the input over the rest of the block, from an exit of its first statements
      have hP : ∀ x, out = .error x → InFrom E Cl f inh cid cb e w (.error x) := fun x hx => by
        have := ExecSpBody.append_err hout x (cb.body.drop (k + 1)) hx
        rw [List.take_append_drop] at this
        exact ⟨_, this, rfl⟩
      rcases hres with rfl | hres
      · exact Or.inl (hP _ rfl)
      rcases out' with x' | ⟨env₂', w₂'⟩ <;> rcases out with x | ⟨env₂, w₂⟩
      · simp only [TermOut] at hout' hres
        subst hout'
        exact Or.inr ⟨x, hP x rfl, hres⟩
      · exact hres.elim
      · exact hres.elim
      · -- the call claimed not to return returned in the input: it does not
        exact (ExecSpBody.noRet hnr hout ⟨_, hmk, hck⟩ _ _ rfl).elim
    | none =>
      simp only [htr] at hin D hterm
      obtain ⟨out, hout, hres⟩ := stmts_sp hwf F hcall hcb hob cb.body.length 0 e' e sl (by omega)
        (by simpa using hin) hm w' w hw out' (by simpa using D)
      simp only [List.drop_zero, List.take_length, Nat.zero_add] at hout hres
      replace hout := hout.sl_mono (sl₂ := true) fun _ => rfl
      have hsf : cb.slotFree = false → ob.slotFree = false := fun h => by
        unfold Block.slotFree at h ⊢
        rw [termRel_memFree hterm, Term.memFree_mapOps]
        cases hi : cb.body.any Stmt.slotWrite
        · rw [hi] at h; simp only [Bool.not_false, Bool.true_and] at h; simp [h]
        · obtain ⟨s, hs, hsw⟩ := List.any_eq_true.mp hi
          have := hin s (by simpa using hs)
          simp [List.any_eq_true.mpr ⟨_, this, Stmt.slotWrite_mapOps (fun _ _ => rfl) hsw⟩]
      exact SimOut.of_body (fun ob out hb ha => ⟨ob, hb, ha⟩) (fun ob t w₁ hb ha => ⟨ob, hb, ha⟩)
        hout hres hsf hout' fun e₂' e₂ w₂' w₂ r' hm₂ hw₂ hr' =>
          term_sp hwf F hcb (linksOk_live hlinks) (htr : trimIdx O cb = none) hterm hm₂ hw₂ hr'
  | cons n ch ih =>
    intro cid cb hcb hlinks cmb hlast hterm hin e' e sl hm w' w hw out' D r' hout'
    have hlinks' := hlinks
    simp only [CCtx.linksOk, Bool.and_eq_true] at hlinks'
    obtain ⟨hlink, hrest⟩ := hlinks'
    obtain ⟨hlc, ⟨cb', hcb', hcut, hrel⟩, hno⟩ := linkOk_spec hlink
    rw [CCtx.find_B, hcb] at hcb'
    cases hcb'
    rw [CCtx.find_B'] at hno
    obtain ⟨nb, hnb⟩ := linksOk_block hlinks hlast
    rw [CCtx.find_B] at hnb
    have hcbody : (CCtx.of O f f').chainBody (cid :: n :: ch) =
        cb.body ++ (CCtx.of O f f').chainBody (n :: ch) := by
      simp only [CCtx.chainBody, CCtx.find_B, hcb, Option.map_some, Option.getD_some]
    rw [hcbody] at hin D
    rw [List.map_append] at D
    obtain ⟨mid, D1, D2⟩ := ExecSpBody.split D
    obtain ⟨out, hout, hres⟩ := stmts_sp hwf F hcall hcb hob cb.body.length 0 e' e sl (by omega)
      (by simpa using fun s hs => hin s (List.mem_append_left _ hs)) hm w' w hw mid
      (by simpa using D1)
    simp only [List.drop_zero, List.take_length, Nat.zero_add] at hout hres
    replace hout := hout.sl_mono (sl₂ := true) fun _ => rfl
    rcases hres with rfl | hres
    · exact Or.inl ⟨_, hout, rfl⟩
    rcases mid with x' | ⟨e₁', w₁'⟩ <;> rcases out with x | ⟨e₁, w₁⟩
    · simp only at D2 hres
      subst D2
      simp only [TermOut] at hout'
      subst hout'
      exact Or.inr ⟨x, ⟨_, hout, rfl⟩, hres⟩
    · exact hres.elim
    · exact hres.elim
    simp only at D2 hres
    obtain ⟨⟨hes₁, hds₁, hpi₁, htp₁, hr₁⟩, hw₁⟩ := hres
    -- the link's terminator: the input goes to a target from which its tunnels reach `n`
    have hdef : ∀ op ∈ cb.term.args, ∃ v, intVal e₁ op = some v := fun op hop => by
      obtain ⟨k, hk⟩ := term_defined hwf F.ssa hcb hr₁ hpi₁ op hop
      exact ⟨_, hk⟩
    have happ := (Approx.strengthen (Approx.pure_left
      (approx_runTerm _ (EnvSub.refl e₁) (.jump n) cb.term hrel hdef))
      (returns_runTerm hpi₁.1.int cb.term)) E.I w₁ w₁ (WRel.refl w₁)
    simp only [Fe.M.exec_pure] at happ
    rcases hx : (runTerm e₁ cb.term).exec E.I w₁ with _ | (ey | ⟨n0, w₃⟩) <;> rw [hx] at happ
    · exact happ.elim
    · exact happ.elim
    obtain ⟨⟨⟨hn, -⟩, hok⟩, -⟩ := happ
    rcases n0 with ⟨eb, d⟩ | v <;> simp only [NextTgt] at hn
    obtain ⟨⟨_, heb⟩, hld⟩ := hn
    subst eb
    obtain ⟨_, hd⟩ := hok
    rw [(runTerm_okQ e₁ cb.term E.I w₁ _ w₃ hx).1] at hx
    unfold CCtx.linkTo at hld
    rcases hwk : (CCtx.of O f f').walk n (CCtx.of O f f').fuel id cid d with _ | ⟨q, θ⟩
    · rw [hwk] at hld; cases hld
    rw [hwk] at hld
    simp only [Option.any_some, Bool.and_eq_true, Bool.not_eq_true'] at hld
    have hbi := blockInv_of_point F.valid hcb hr₁ hpi₁ hd
    have hcc : (CCtx.of O f f').cutAt cid = false := by
      simp only [CCtx.cutAt, CCtx.find_B, hcb, Option.any_some]; exact hcut
    obtain ⟨env₂, hpre, hbi₂, htp₂, hl₂, hc₂, hes₂, _⟩ :=
      walk_sp (E := E) (Cl := Cl) (inh := inh) hwf F hds₁ _ id cid d e₁ q θ hwk hbi htp₁ hlc hcc
        hes₁ fun _ => rfl
    obtain ⟨e₃, he₃⟩ := enter_total hwf F.ssa hbi₂ hnb
    have hpz : PointInv f (domTree f) n 0 e₃ := returns_lift_some
      (by rw [← he₃, ← enter_eq]; exact point_zero hwf F.valid hbi₂ hnb)
    have hih := ih n nb hnb hrest cmb (by simpa using hlast) hterm
      (fun s hs => hin s (List.mem_append_right _ hs)) e₁' e₃ _
      ⟨envSub_enter_gone F hes₂ hds₁ hnb (linksOk_live hrest) hno he₃, hds₁, hpz,
        tpi_enter hwf F hbi₂ htp₂ hl₂ hc₂ hnb he₃, hbi₂.2.2.1⟩ w₁' w₁ hw₁ out' D2 r' hout'
    have hen : (enter env₂ (some q) nb).exec E.I w₁ = some (.ok (e₃, w₁)) := by
      rw [enter_eq, he₃]; simp only [lift, Fe.M.exec_pure]
    exact hih.mono (fun out ⟨ob0, hb0, ha⟩ =>
        ⟨_, hout, w₁, Havoc.refl _ _ _, fun _ => rfl, _, hx,
          (hpre w₁).spFrom (spFrom_of_body hnb hen (Havoc.refl _ _ _) hb0 ha)⟩)
      fun t w₂ ⟨ob0, hb0, ha⟩ => ⟨_, hout, w₁, Havoc.refl _ _ _, fun _ => rfl, _, _, _, hx,
        (hpre w₁).trans (reach_of_body hnb hen (Havoc.refl _ _ _) hb0 ha)⟩

/-- `CR` is a simulation of the input by the output of a `cfg_cleanup` check. -/
theorem cc_sim_sp {sig : Sigs} {syms : List String} (hwf : f.wf sig syms = true)
    (F : CCFacts O f f') {E : SpEnv} {Cl' Cl : SpCallRel} (hcall : CallLift Cl' Cl)
    (hnr : NoRetSp O Cl) (hname : f'.name = f.name) :
    SimSpR E Cl' Cl f' f (CR O f f') := by
  rintro ⟨env', prev', b⟩ ⟨env, prev, b'⟩ hR inh w' w hw r'
    ⟨ob, env₁', hob, he', w₀', hs₀', out', hbody', hterm'⟩
  obtain ⟨hbb, hes, hds, hbi, hprev⟩ := hR
  simp only at hbb hes hds hbi hprev hob he' ⊢
  subst hbb
  have hobm := List.mem_of_find?_eq_some hob
  have hobid : ob.id = b := by simpa using List.find?_some hob
  obtain ⟨c0, rest, cmb, hc0, hlinks, hlast, _, hbody, hterm⟩ := blockOk_spec (F.blocks ob hobm)
  rw [CCtx.find_B, hobid] at hc0
  rw [hobid] at hlinks hlast hbody
  obtain ⟨e₁, hex, hm⟩ := enter_of_approx
    (enter_rel hwf F hob hc0 (linksOk_live hlinks) hes hds hbi hprev) hw he'
  rw [hbody] at hbody'
  rw [hname] at hs₀'
  obtain ⟨w₀, hs₀, hw₀⟩ := WRel.havoc hw hs₀'
  have := chain_sp hwf F hcall hnr hobm rest b c0 hc0 hlinks cmb hlast hterm
    (fun s hs => by rw [hbody]; exact List.mem_map_of_mem hs) env₁' e₁ true hm w₀' w₀ hw₀ out'
    (ExecSpBody.rename (congrArg E.Res hname) (congrArg E.Slots hname) hbody') r'
    (by rcases out' with _ | ⟨_, _⟩ <;> exact hname ▸ hterm')
  rw [hobid] at this
  exact this.mono (fun out ⟨ob0, hb0, ha⟩ => spFrom_of_body hc0 hex hs₀ hb0 ha)
    fun t w₁ ⟨ob0, hb0, ha⟩ => reach_of_body hc0 hex hs₀ hb0 ha

/-- A function a `cfg_cleanup` check accepts is simulated by the input, for calls of which the
    table holds. -/
theorem cc_funcSim {sig : Sigs} {syms : List String} (hwf : f.wf sig syms = true)
    (F : CCFacts O f f') (E : SpEnv) (hname : f'.name = f.name) :
    ∃ R, ∀ Cl' Cl, CallLift Cl' Cl → NoRetSp O Cl → FuncSimSpR E Cl' Cl f' f R := by
  obtain ⟨e, e', he, he', hid⟩ := F.head
  refine ⟨CR O f f', fun Cl' Cl hcall hnr => ⟨F.params, cc_sim_sp hwf F hcall hnr hname,
    fun entry' hent' => ?_⟩⟩
  rw [he'] at hent'
  cases hent'
  refine ⟨e, he, fun args hargs I w w₁ env hb => ?_⟩
  have hbi := (entry_inv hwf F.valid he hargs) I w env w₁ hb
  have hfold := (returns_bind {} f.params args) I w env w₁ hb
  rw [hid]
  refine ⟨rfl, EnvSub.refl _, fun k hk => ?_, hbi, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hk
  rw [hfold.2] at hv
  rcases fold_get_cases _ _ _ _ hv with ⟨x, hx, rfl, _⟩ | ⟨he₀, _⟩
  · exact defsOf_isSome (param_def (F.params ▸ (List.of_mem_zip hx).1))
  · simp at he₀

end cc

theorem cfgCleanup_stepSp : StepSp .cfgCleanup :=
  StepSp.of_func fun _ _ _ E f _ s _ _ hw h hname => by
    simp only [checkFunc, Bool.and_eq_true] at h
    obtain ⟨R, hR⟩ := cc_funcSim hw (checkCfgCleanup_facts h.2) E hname
    exact ⟨R, fun Cl' Cl hcl hnr => (hR Cl' Cl hcl hnr).funcSimSp⟩

theorem cfgCleanup_stepSound : StepSound .cfgCleanup := stepSound_of_stepSp cfgCleanup_stepSp

end Fe.Sonatina.Steps
