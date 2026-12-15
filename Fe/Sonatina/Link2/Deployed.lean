import Fe.EVM.CreateFits
import Fe.EVM.RefineInvariant
import Fe.Sonatina.Link2.Statement

/-!
# One statement for a deployed contract

`RefinesDeployFutOn` (`Link2/Statement.lean`) speaks of a deployment's frame and `RefinesOnFut` of a call's, each for
itself.  This file ties them: what a deployment that succeeds leaves behind, and what every later call of it does, against
one model `m`.

- `ContractModel.Constructs m runtime args I w₀ tail w`: the model's constructor, run on `args` from the world `w₀`, ends a
  deployment in the world `w` with the code `runtime ++ tail`: it returns `tail`, the bytes of the immutable fields, or a
  callee ends the deployment itself by returning those bytes (`Exit.stop`, a Fe program may call `return_data` in `init`).
- `RefinesDeployed p creation runtime m validArgs admitsD admitsR`: **the statement**.  When a deployment by
  `creation ++ args` succeeds, the code it returns is `runtime ++ tail` with `tail` of `m.immutables` bytes, the model's
  constructor under the deployment's real feed constructs exactly that code with exactly the accounts and (at `P1`) logs
  the deployment leaves, and every call of any account that runs that code refines the model's runtime entry.
- `RefinesDeployed.of`: it follows from the two separate theorems and one fact of the bytes, `DeploysCode`: the code a
  deployment returns is the runtime code followed by `K` bytes.  The model alone does not give this fact, since its constructor
  may stop with any return data; the chain's check of the init bytes (`Sidecar.deployTail`) does, up to an excuse that
  link 2 refutes (`HRefinesDeployFe.deploysCode`).
- `RefinesDeployed.create`: the statement at a creation as the EVM makes it (`Lambda`): the account that is at the new
  address afterwards and its code, the whole account map, and the calls of that code.
- `RefinesDeployed.keeps`: an invariant of the contract's account, shown of the model alone, its constructor and its
  runtime entry, holds of the account the creation leaves and is kept by every message call and creation at every depth
  (`Fe/EVM/RefineInvariant.lean`).  It may depend on the immutable fields' bytes `tail`.
-/

namespace Fe.EVM

open Ethereum Ethereum.EVM Ethereum.EVM.Invariant

/-- The model's constructor, run on `args` from the world `w₀`, ends a deployment in the world `w` with the code
    `runtime ++ tail`: it returns `tail`, the bytes of the immutable fields, or a callee ends the deployment with those
    bytes as its return data. -/
def ContractModel.Constructs (m : ContractModel) (runtime args : ByteArray) (I : ExecutionEnv) (w₀ : World)
    (tail : ByteArray) (w : World) : Prop :=
  (m.init args).exec I w₀ = some (.ok (tail, w)) ∨
    (m.init args).exec I w₀ = some (.error (.stop (runtime ++ tail) w))

/-- `Constructs` is the success of the run a deployment is compared with, the constructor's result put after `runtime`. -/
theorem ContractModel.constructs_iff {m : ContractModel} {runtime args : ByteArray} {I : ExecutionEnv} {w₀ : World}
    {tail : ByteArray} {w : World} : m.Constructs runtime args I w₀ tail w ↔
      Succeeds ((m.init args >>= fun tail => pure (runtime ++ tail)).exec I w₀) (runtime ++ tail) w := by
  unfold ContractModel.Constructs Succeeds
  rw [Fe.M.exec_bind]
  cases (m.init args).exec I w₀ with
  | none => simp
  | some r =>
    cases r with
    | error f => simp
    | ok x =>
      obtain ⟨t, w'⟩ := x
      simp only [Fe.M.exec_pure, Option.some.injEq, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq, or_false]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨h, rfl⟩
        exact ⟨ByteArray.append_right_inj runtime |>.mp h, rfl⟩

/-- Every deployment by `creation ++ args` that succeeds, at an account that exists, not in a static frame, that `admits`
    holds of, returns the code `runtime` followed by `K` bytes. -/
def DeploysCode (creation runtime : ByteArray) (K : Nat) (validArgs : ByteArray → Prop)
    (admits : ExecutionEnv → Prop) : Prop :=
  ∀ σ σ₀ g A I args, validArgs args → I.code = creation ++ args → OwnerExists σ I → I.perm = true → admits I →
    ∀ accounts g' A' code, Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code) →
      ∃ tail, code = runtime ++ tail ∧ tail.size = K

/-- **The deployed contract.**  When a deployment by `creation ++ args` (`validArgs args`), at an account that exists, not in
    a static frame, that `admitsD` holds of, succeeds with the accounts `accounts`, the substate `A'` and the code `code`:

    - `code` is the runtime code followed by `m.immutables` bytes, `tail`;
    - the model's constructor, under the deployment's real feed, constructs `runtime ++ tail` and ends with the accounts
      `accounts` and, at `P1`, the logs of `A'`;
    - every call that runs `code`, at any account that exists, that `admitsR` holds of, runs out of gas or of stack or ends as
      the model's runtime entry does under that call's real feed. -/
def RefinesDeployed (p : Profile) (creation runtime : ByteArray) (m : ContractModel) (validArgs : ByteArray → Prop)
    (admitsD admitsR : ExecutionEnv → Prop) : Prop :=
  ∀ σ σ₀ g A I args, validArgs args → I.code = creation ++ args → OwnerExists σ I → I.perm = true → admitsD I →
    ∀ accounts g' A' code, Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code) →
      ∃ tail, code = runtime ++ tail ∧ tail.size = m.immutables ∧
        (∃ feed w, RealFeed σ σ₀ g A I feed ∧ m.Constructs runtime args I (World.init σ A feed) tail w ∧
          w.accounts = accounts ∧ (p = .P1 → w.logs = A'.logSeries)) ∧
        ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = code → OwnerExists σ₁ I₁ → admitsR I₁ → RefinesForFut p m σ₁ σ₁₀ g₁ A₁ I₁

/-- A model run that agrees with a success of the bytes is a success with the same return data, accounts and logs. -/
theorem Agrees.succeeds {p : Profile} {accounts : AccountMap} {g' : UInt256} {A' : Substate} {code : ByteArray}
    {r : Option (Except (Exit World) (ByteArray × World))}
    (h : Agrees p (.ok (.success (accounts, g', A') code)) r) :
    ∃ w, Succeeds r code w ∧ w.accounts = accounts ∧ (p = .P1 → w.logs = A'.logSeries) := by
  cases r with
  | none => exact h.elim
  | some r =>
    cases r with
    | ok x =>
      obtain ⟨out, w⟩ := x
      obtain ⟨_, _, h, hl⟩ := h
      cases h
      exact ⟨w, .inl rfl, rfl, fun hp => (hl hp).symm⟩
    | error f =>
      cases f with
      | stop out w =>
        obtain ⟨_, _, h, hl⟩ := h
        cases h
        exact ⟨w, .inr rfl, rfl, fun hp => (hl hp).symm⟩
      | revert data => obtain ⟨_, _, h, _⟩ := h; cases h
      | panic code => obtain ⟨_, _, h, _⟩ := h; cases h
      | static => cases h
      | trap => cases h
      | oob => cases h

/-- The deployed contract from the refinements of its two codes and the shape of the code the creation bytes return. -/
theorem RefinesDeployed.of {p : Profile} {creation runtime : ByteArray} {m : ContractModel}
    {validArgs : ByteArray → Prop} {admitsD admitsR : ExecutionEnv → Prop}
    (hd : RefinesDeployFutOn p creation runtime m validArgs admitsD) (hr : RefinesOnFut p runtime m admitsR)
    (hc : DeploysCode creation runtime m.immutables validArgs admitsD) :
    RefinesDeployed p creation runtime m validArgs admitsD admitsR := by
  intro σ σ₀ g A I args hv hI ho hp ha accounts g' A' code hx
  obtain ⟨tail, rfl, ht⟩ := hc σ σ₀ g A I args hv hI ho hp ha accounts g' A' code hx
  refine ⟨tail, rfl, ht, ?_, fun σ₁ σ₁₀ g₁ A₁ I₁ hI₁ ho₁ ha₁ => hr σ₁ σ₁₀ g₁ A₁ I₁ tail hI₁ ht ho₁ ha₁⟩
  rcases hd σ σ₀ g A I args hv hI ho hp ha with (hex | hex) | ⟨feed, hreal, hag⟩
  · rw [hx] at hex; cases hex
  · rw [hx] at hex; cases hex
  · rw [hx] at hag
    obtain ⟨w, hw, hacc, hlog⟩ := hag.succeeds
    exact ⟨feed, w, hreal, ContractModel.constructs_iff.mpr hw, hacc, hlog⟩

/-! ## At a creation -/

/-- `lambda_success` with the substate: a creation that succeeds ends with the substate its init code ended with. -/
theorem lambda_success_substate {L : LambdaCall} (hz : L.run.2.2.2.2.1 = true) :
    L.frame.2.2.code = L.i ∧ (L.frame.1.getD L.addr default).storage = default ∧
      ∃ σSS gSS ASS o, Ξ L.frame.1 L.σ₀ L.g L.frame.2.1 L.frame.2.2 = .ok (.success (σSS, gSS, ASS) o) ∧
        L.run.2.1 = σSS.insert L.addr {σSS.getD L.addr default with code := o} ∧ L.run.2.2.2.1 = ASS := by
  obtain ⟨hcode, hstor, σSS, gSS, ASS, o, hXi, hrun⟩ := lambda_success hz
  refine ⟨hcode, hstor, σSS, gSS, ASS, o, hXi, hrun, ?_⟩
  generalize hr : L.run = r at hz ⊢
  unfold LambdaCall.run Lambda at hr
  simp only at hr
  split at hr
  · subst hr
    simp at hz
  · subst hr
    simp at hz
  · rename_i σSS' gSS' ASS' out hXi'
    subst hr
    cases hXi.symm.trans hXi'
    simp only at hz
    show (if _ then _ else ASS) = _
    rw [ite_eq_right (by intro hc; rw [hc] at hz; simp at hz)]

/-- **The deployed contract at a creation.**  A creation `L` by an account that exists, not in a static frame, whose init
    code is `creation ++ args` and that succeeds leaves at the address it reports, `L.addr`, an account with the code
    `runtime ++ tail`, `tail` of `m.immutables` bytes.  Under the init frame's real feed the model's constructor constructs
    that code, and the creation's account map is the one the constructor ends with, the code put at `L.addr`; at `P1` the
    logs are the constructor's.  Every call that runs the code, at any account that exists, that `admitsR` holds of, refines
    the model's runtime entry. -/
theorem RefinesDeployed.create {p : Profile} {creation runtime : ByteArray} {m : ContractModel}
    {validArgs : ByteArray → Prop} {admitsD admitsR : ExecutionEnv → Prop}
    (h : RefinesDeployed p creation runtime m validArgs admitsD admitsR) {L : LambdaCall} {args : ByteArray}
    (hv : validArgs args) (hi : L.i = creation ++ args) (hs : ∃ acc, L.σ[L.s]? = some acc) (hw : L.w = true)
    (ha : admitsD L.frame.2.2) (hz : L.run.2.2.2.2.1 = true) :
    L.run.1 = L.addr ∧ ∃ tail, tail.size = m.immutables ∧
      (∃ acc, L.run.2.1[L.addr]? = some acc ∧ acc.code = runtime ++ tail) ∧
      (∃ feed w, RealFeed L.frame.1 L.σ₀ L.g L.frame.2.1 L.frame.2.2 feed ∧
        m.Constructs runtime args L.frame.2.2 (World.init L.frame.1 L.frame.2.1 feed) tail w ∧
        L.run.2.1 = w.accounts.insert L.addr {w.accounts.getD L.addr default with code := runtime ++ tail} ∧
        (p = .P1 → w.logs = L.run.2.2.2.1.logSeries)) ∧
      ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = runtime ++ tail → OwnerExists σ₁ I₁ → admitsR I₁ →
        RefinesForFut p m σ₁ σ₁₀ g₁ A₁ I₁ := by
  obtain ⟨hcode, -, σSS, gSS, ASS, o, hXi, hrun, hsub⟩ := lambda_success_substate hz
  obtain ⟨tail, rfl, ht, ⟨feed, w, hreal, hcon, hacc, hlog⟩, hcalls⟩ :=
    h L.frame.1 L.σ₀ L.g L.frame.2.1 L.frame.2.2 args hv (hcode.trans hi) (L.frame_owner hs) hw ha _ _ _ _ hXi
  subst hacc
  refine ⟨lambda_addr L, tail, ht, ⟨_, by rw [hrun, Std.ExtTreeMap.getElem?_insert_self], rfl⟩,
    ⟨feed, w, hreal, hcon, hrun, ?_⟩, hcalls⟩
  rw [hsub]
  exact hlog

/-- **A deployed contract keeps its invariant.**  Let `P tail` be a property of the contract's account, for each value `tail`
    of the immutable fields' bytes, that is admissible for the code `runtime ++ tail` (`Admissible`), and suppose of the model
    alone that

    - its constructor, run at the new address from an account map where that address has empty storage, leaves there an account
      that satisfies `P tail` with the code it constructs (`hinit`);
    - its runtime entry keeps `P tail` on every admitted call when the admitted calls below it do (`ModelKeeps`).

    Then, for the `tail` the creation `L` (as in `RefinesDeployed.create`) deploys, the account it leaves satisfies `P tail`,
    and every message call and creation, at every depth, that starts where `P tail` holds of it and in whose execution every
    successful frame at it is admitted ends where it holds (`ThetaGood`, `LambdaGood`). -/
theorem RefinesDeployed.keeps {p : Profile} {creation runtime : ByteArray} {m : ContractModel}
    {validArgs : ByteArray → Prop} {admitsD admitsR : ExecutionEnv → Prop}
    (h : RefinesDeployed p creation runtime m validArgs admitsD admitsR) {L : LambdaCall} {args : ByteArray}
    (hv : validArgs args) (hi : L.i = creation ++ args) (hs : ∃ acc, L.σ[L.s]? = some acc) (hw : L.w = true)
    (ha : admitsD L.frame.2.2) (hz : L.run.2.2.2.2.1 = true) {P : ByteArray → Account → Prop}
    {Enters : AccountMap → ExecutionEnv → UInt256 → Prop} {admits : AccountMap → ExecutionEnv → Prop}
    {callsAt : CallsAt}
    (hadm : ∀ tail, tail.size = m.immutables → Admissible (P tail) (· = runtime ++ tail))
    (hent : FromOthers L.addr Enters)
    (hadmits : ∀ σ (I : ExecutionEnv), I.calldata.size < UInt256.size → admits σ I → admitsR I)
    (hinit : ∀ (I : ExecutionEnv) σ A feed tail w, I.codeOwner = L.addr → I.source = L.s → I.perm = true →
      (σ.getD L.addr default).storage = default → tail.size = m.immutables →
      m.Constructs runtime args I (World.init σ A feed) tail w →
      P tail {w.accounts.getD L.addr default with code := runtime ++ tail})
    (hkeeps : ∀ tail, tail.size = m.immutables →
      ModelKeeps L.addr (P tail) (· = runtime ++ tail) Enters admits callsAt m) :
    ∃ tail, tail.size = m.immutables ∧ Holds L.addr (P tail) L.run.2.1 ∧
      ∀ e, ThetaGood L.addr (P tail) (· = runtime ++ tail) Enters admits callsAt e ∧
        LambdaGood L.addr (P tail) admits callsAt e := by
  obtain ⟨-, tail, ht, -, ⟨feed, w, -, hcon, hrun, -⟩, hcalls⟩ := h.create hv hi hs hw ha hz
  refine ⟨tail, ht, ?_, fun e => ?_⟩
  · rw [hrun]
    exact Holds.insert_self (hinit _ _ _ feed tail w rfl rfl hw (lambda_success hz).2.1 ht hcon)
  · -- The deployed code as the whole bytecode: the certificate of the calls that run exactly it.
    have hcert : RefinesOn p (runtime ++ tail) { m with immutables := 0 } admitsR :=
      RefinesOn.of_code rfl fun σ σ₀ g A I hc ho hadm' => (hcalls σ σ₀ g A I hc ho hadm').toRefinesFor
    exact refinesOn_keeps hcert (hadm tail ht) hent
      (fun code hc => ⟨.empty, by rw [hc, ByteArray.append_empty], rfl⟩) hadmits (hkeeps tail ht) e

/-- The deployments the chain admits are creations whose init code has at most 49152 bytes (EIP-3860, which EVMLean's
    `CREATE` and `CREATE2` check, and a valid creation transaction satisfies). -/
theorem LambdaCall.frame_fits {L : LambdaCall} (h : L.i.size ≤ 49152) :
    CalldataFits L.frame.2.2 ∧ CodeFits L.frame.2.2 :=
  ⟨L.frame_calldataFits, LambdaCall.frame_codeFits h⟩

end Fe.EVM

namespace Fe.Sonatina.H

open Ethereum Ethereum.EVM Fe Fe.EVM

/-- The shape of the deployed code against link 2: the chain says a deployment that succeeds returns `runtime` followed by
    `K` bytes unless the handover object's init section has a run that is `ub` or `exhausted` under the real feed
    (`slice3g_deploy_code`), and link 2 says it has none (`HRefinesDeployFe`). -/
theorem HRefinesDeployFe.deploysCode {h : Object} {m : ContractModel} {creation runtime rc : ByteArray} {K : Nat}
    {validArgs : ByteArray → Prop} {admits : ExecutionEnv → Prop}
    (hl : Fe.Link2.HRefinesDeployFe h m creation rc validArgs admits)
    (hc : ∀ σ σ₀ g A I args, validArgs args → I.code = creation ++ args → OwnerExists σ I → I.perm = true → admits I →
      ∀ accounts g' A' code, Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code) →
        (∃ tail, code = runtime ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
          (h.Deploy args I (World.init σ A feed) .ub ∨ h.Deploy args I (World.init σ A feed) .exhausted)) :
    DeploysCode creation runtime K validArgs admits := by
  intro σ σ₀ g A I args hv hI ho hp ha accounts g' A' code hx
  rcases hc σ σ₀ g A I args hv hI ho hp ha accounts g' A' code hx with hcode | ⟨feed, -, hx' | hx'⟩
  · exact hcode
  · obtain ⟨_, h, _⟩ := hl I σ A feed args _ hv hI ho hp ha hx'; cases h
  · obtain ⟨_, h, _⟩ := hl I σ A feed args _ hv hI ho hp ha hx'; cases h

/-- **The deployed contract against the Fe program.**  If the bytes refine the handover object `h` (`slice3g_sound`), every
    run of `h` ends as the model `m` does (link 2's checker), and a deployment returns the runtime code followed by the model's
    `m.immutables` bytes unless `h` is excused (`slice3g_deploy_code`), then the creation and runtime codes together refine
    `m` as a deployed contract. -/
theorem deployed_refines_fe {p : Profile} {creation runtime : ByteArray} {h : Object} {m : ContractModel}
    {validArgs : ByteArray → Prop} {admitsD admitsR : ExecutionEnv → Prop}
    (hD : RefinesDeployH p creation h validArgs admitsD)
    (hlD : Fe.Link2.HRefinesDeployFe h m creation runtime validArgs admitsD)
    (hR : RefinesOnH p runtime h admitsR) (hlR : Fe.Link2.HRefinesFe h m admitsR)
    (hs : runtime.size + m.immutables < 2 ^ 256)
    (hc : ∀ σ σ₀ g A I args, validArgs args → I.code = creation ++ args → OwnerExists σ I → I.perm = true → admitsD I →
      ∀ accounts g' A' code, Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code) →
        (∃ tail, code = runtime ++ tail ∧ tail.size = m.immutables) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
          (h.Deploy args I (World.init σ A feed) .ub ∨ h.Deploy args I (World.init σ A feed) .exhausted)) :
    RefinesDeployed p creation runtime m validArgs admitsD admitsR :=
  .of (hD.toFe hlD) (hR.toFe hlR rfl hs) (HRefinesDeployFe.deploysCode hlD hc)

end Fe.Sonatina.H
