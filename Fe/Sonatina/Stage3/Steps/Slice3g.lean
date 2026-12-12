import Fe.Sonatina.Stage3.Steps.ModOpt
import Fe.Sonatina.Stage3.Steps.Slice3f

/-!
# Slice 3g: the module Fe hands over, `ir_unoptimized` (`s4/modsteps`)

`slice3f_sound` takes the bytes to the object the optimizer's module `M` (the sidecar's `ir`) denotes.  The module
optimizer's record `mo` takes Fe's module `U` (`ir_unoptimized`) to `M` (`ModOpt.check`), and then the bytes refine the
object `U` denotes, under the same symbol tables (those of the object `B` just after the section selection).  The statement
does not change when a pass gets a checker: that is an entry of `ModOpt.table`.  At `-O0`, where the two texts are equal,
the record in which no pass changed anything is accepted (`ModOpt.check_of_unoptimized`).  `slice3g_deployed` is the
deployed contract at this top: `slice3f_deployed`'s statement for the object `U` denotes (`deployed_of`).
-/

namespace Fe.Sonatina.Stage3.Place

open Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Ethereum Ethereum.EVM

/-- Slice 3g: the bytes refine the object Fe's handover module `U` (`ir_unoptimized`) denotes, when `slice3f_sound`'s
    hypotheses hold for the optimizer's module `M` (`ir`) and the module optimizer's record `mo` takes `U` to `M`. -/
theorem slice3g_sound {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record} {U M : Select.Handover} {mo : ModOpt.Rec}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M.module M.initEntry M.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true)
    (hmo : ModOpt.check U M mo
      (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
      (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols = true) :
    RefinesOnH .P1 (s.code "runtime")
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init")
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
        (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice3f_sound hv hc hp he hpre hmem hearly hhead hfront hsel
  have hq := ModOpt.check_sound (s.code "runtime") (s.code "init") hmo
  exact ⟨hR.of_frame hq, hD.of_frame hq⟩

/-- `slice3g_sound`'s runtime half on an account whose code is exactly the runtime bytes, with no hypothesis on its size:
    the byte checker bounds the runtime bytes below `2 ^ 256` bytes (`Check.checkSpills_code_lt`, `RefinesOnH.exact`). -/
theorem slice3g_runtime_exact {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record} {U M : Select.Handover} {mo : ModOpt.Rec}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M.module M.initEntry M.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true)
    (hmo : ModOpt.check U M mo
      (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
      (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols = true) :
    ∀ σ σ₀ g A I, I.code = s.code "runtime" → OwnerExists σ I → CalldataFits I →
      RefinesForH .P1
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols) σ σ₀ g A I :=
  (slice3g_sound hv hc hp he hpre hmem hearly hhead hfront hsel hmo).1.exact (Fe.Sonatina.Check.checkSpills_code_lt hc).1

/-- `slice3f_deploy_code` for the object `U` denotes: a deployment by the init bytes that succeeds returns the runtime
    bytes followed by `K` bytes as the code, unless, under the call's real feed, that object's init section has a run that is `ub` or
    `exhausted`. -/
theorem slice3g_deploy_code {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record} {U M : Select.Handover} {mo : ModOpt.Rec}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
    (he : S13.check h h' = true) (hpre : Pre.check r h = true)
    (hmem : Mem.check m (r.before h) = true) (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M.module M.initEntry M.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true)
    (hmo : ModOpt.check U M mo
      (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
      (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols = true)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I
          (World.init σ A feed) .ub ∨
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I
          (World.init σ A feed) .exhausted) := by
  rcases slice3f_deploy_code hv hc hp hd he hpre hmem hearly hhead hfront hsel hI ho hperm hcf hcs hx with
    hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · exact .inr ⟨feed, hreal,
      (ModOpt.check_sound (s.code "runtime") (s.code "init") hmo).deploy_excuse hI hcf hcs hex ho⟩

/-- **The deployed contract** at the top of the chain: `slice3f_deployed` for the object Fe's handover module `U` denotes,
    under `slice3g_sound`'s hypotheses and the deployment check (`Sidecar.deployTail`, `K` the bytes of the immutable
    fields the constructor appends): when a deployment by the init bytes succeeds with the code `code`, then under the
    call's real feed the constructor of that object has a run that is `ub` or `exhausted`, or one that ends as the bytes
    do, `code` is the runtime bytes followed by `K` bytes, and every call of an account whose code is `code` runs out of
    gas or stack or is matched by a run of the same object's runtime section, whose code reads see those `K` bytes. -/
theorem slice3g_deployed {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record} {U M : Select.Handover} {mo : ModOpt.Rec}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkSpills s = true)
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M.module M.initEntry M.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true)
    (hmo : ModOpt.check U M mo
      (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
      (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols = true)
    {K : Nat} (hd : s.deployTail h' = some K)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out,
      (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I (World.init σ A feed) out ∧
      (out = .ub ∨ out = .exhausted ∨
        (∃ r, out = .ends r ∧ Agrees .P1 (Ξ σ σ₀ g A I) (some r)) ∧
        (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∧
        ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = code → OwnerExists σ₁ I₁ → CalldataFits I₁ →
          RefinesForH .P1
            (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
            σ₁ σ₁₀ g₁ A₁ I₁) :=
  deployed_of (slice3g_sound hv hc hp he hpre hmem hearly hhead hfront hsel hmo).1
    (slice3g_sound hv hc hp he hpre hmem hearly hhead hfront hsel hmo).2 (Sidecar.deployTail_size hd) hI ho hperm hcf hcs
    hx (slice3g_deploy_code hv hc hp hd he hpre hmem hearly hhead hfront hsel hmo hI ho hperm hcf hcs hx)

/-- The code reads each global of `h'`'s sections at its symbol, so it does those of the object `U` denotes: through
    `slice3f_globalsRead`, then `ModOpt.check_globalsRead`. -/
theorem slice3g_globalsRead {s : Sidecar} {h h' : H.Object} {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec}
    {d : Early.Head.Rec} {f : Early.Front.Rec} {rr ri : Record} {U M : Select.Handover} {mo : ModOpt.Rec}
    (hp : s.placeCheck h' rr ri = true) (he : S13.check h h' = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M.module M.initEntry M.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true)
    (hmo : ModOpt.check U M mo
      (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
      (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols = true) :
    (Object.ofModule U.module U.initEntry U.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).runtime.GlobalsRead
        (s.code "runtime") ∧
      (Object.ofModule U.module U.initEntry U.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).init.GlobalsRead
        (s.code "init") :=
  ModOpt.check_globalsRead hmo (slice3f_globalsRead hp he hhead hfront hsel)

/-! ## Compositional `slice3g` bridges from `slice3f_sound_with` + `ObjRefinesQ` -/

/-- Slice 3g from `slice3f_sound_with` (witness `SpillPlan`) and any direct proof `hq` that `U` is refined by `M`
    under the frame conditions, avoiding monolithic `ModOpt.check` in generated kernel instances. -/
theorem slice3g_sound_of_refines {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {U M : Select.Handover}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M.module M.initEntry M.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true)
    (hq : ObjRefinesQ (s.code "runtime") (s.code "init")
      (Object.ofModule U.module U.initEntry U.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
      (Object.ofModule M.module M.initEntry M.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)) :
    RefinesOnH .P1 (s.code "runtime")
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init")
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
        (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice3f_sound_with hv hc hp he hpre hmem hearly hhead hfront hsel
  exact ⟨hR.of_frame hq, hD.of_frame hq⟩

/-- `slice3g_deploy_code` from `slice3f_deploy_code_with` and a direct `ObjRefinesQ` proof `hq`. -/
theorem slice3g_deploy_code_of_refines {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {U M : Select.Handover}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
    (he : S13.check h h' = true) (hpre : Pre.check r h = true)
    (hmem : Mem.check m (r.before h) = true) (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M.module M.initEntry M.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true)
    (hq : ObjRefinesQ (s.code "runtime") (s.code "init")
      (Object.ofModule U.module U.initEntry U.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
      (Object.ofModule M.module M.initEntry M.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols))
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I
          (World.init σ A feed) .ub ∨
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I
          (World.init σ A feed) .exhausted) := by
  rcases slice3f_deploy_code_with hv hc hp hd he hpre hmem hearly hhead hfront hsel hI ho hperm hcf hcs hx with
    hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · exact .inr ⟨feed, hreal, hq.deploy_excuse hI hcf hcs hex ho⟩

/-- `slice3g_deployed` from `slice3f_sound_with` and a direct `ObjRefinesQ` proof `hq`. -/
theorem slice3g_deployed_of_refines {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {U M : Select.Handover}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true) (hmem : Mem.check m (r.before h) = true)
    (hearly : Early.check e (m.before (r.before h)) = true)
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M.module M.initEntry M.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true)
    (hq : ObjRefinesQ (s.code "runtime") (s.code "init")
      (Object.ofModule U.module U.initEntry U.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
      (Object.ofModule M.module M.initEntry M.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols))
    {K : Nat} (hd : s.deployTail h' = some K)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out,
      (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I (World.init σ A feed) out ∧
      (out = .ub ∨ out = .exhausted ∨
        (∃ r, out = .ends r ∧ Agrees .P1 (Ξ σ σ₀ g A I) (some r)) ∧
        (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∧
        ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = code → OwnerExists σ₁ I₁ → CalldataFits I₁ →
          RefinesForH .P1
            (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
            σ₁ σ₁₀ g₁ A₁ I₁) := by
  have hs := slice3g_sound_of_refines hv hc hp he hpre hmem hearly hhead hfront hsel hq
  exact deployed_of hs.1 hs.2 (Sidecar.deployTail_size hd) hI ho hperm hcf hcs hx
    (slice3g_deploy_code_of_refines hv hc hp hd he hpre hmem hearly hhead hfront hsel hq hI ho hperm hcf hcs hx)

/-- Slice 3g from `slice3f_sound_with_refines` (taking explicit `ObjRefinesQ` proofs for `Mem` and `Early`)
    and a direct `ObjRefinesQ` proof `hq` that `U` is refined by `M`. -/
theorem slice3g_sound_of_refines_full {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {U M : Select.Handover}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true)
    (hmem : ObjRefinesQ (s.code "runtime") (s.code "init") (m.before (r.before h)) (r.before h))
    (hearly : ObjRefinesQ (s.code "runtime") (s.code "init")
      (e.before (m.before (r.before h))) (m.before (r.before h)))
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M.module M.initEntry M.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true)
    (hq : ObjRefinesQ (s.code "runtime") (s.code "init")
      (Object.ofModule U.module U.initEntry U.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
      (Object.ofModule M.module M.initEntry M.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)) :
    RefinesOnH .P1 (s.code "runtime")
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols) CalldataFits ∧
      RefinesDeployH .P1 (s.code "init")
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
        (fun _ => True) (fun I => CalldataFits I ∧ CodeFits I) := by
  obtain ⟨hR, hD⟩ := slice3f_sound_with_refines hv hc hp he hpre hmem hearly hhead hfront hsel
  exact ⟨hR.of_frame hq, hD.of_frame hq⟩

/-- `slice3g_deploy_code` from `slice3f_deploy_code_with_refines` and a direct `ObjRefinesQ` proof `hq`. -/
theorem slice3g_deploy_code_of_refines_full {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {U M : Select.Handover}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) {K : Nat} (hd : s.deployTail h' = some K)
    (he : S13.check h h' = true) (hpre : Pre.check r h = true)
    (hmem : ObjRefinesQ (s.code "runtime") (s.code "init") (m.before (r.before h)) (r.before h))
    (hearly : ObjRefinesQ (s.code "runtime") (s.code "init")
      (e.before (m.before (r.before h))) (m.before (r.before h)))
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M.module M.initEntry M.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true)
    (hq : ObjRefinesQ (s.code "runtime") (s.code "init")
      (Object.ofModule U.module U.initEntry U.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
      (Object.ofModule M.module M.initEntry M.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols))
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∨ ∃ feed, RealFeed σ σ₀ g A I feed ∧
      ((Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I
          (World.init σ A feed) .ub ∨
        (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I
          (World.init σ A feed) .exhausted) := by
  rcases slice3f_deploy_code_with_refines hv hc hp hd he hpre hmem hearly hhead hfront hsel hI ho hperm hcf hcs hx with
    hcode | ⟨feed, hreal, hex⟩
  · exact .inl hcode
  · exact .inr ⟨feed, hreal, hq.deploy_excuse hI hcf hcs hex ho⟩

/-- `slice3g_deployed` from `slice3f_sound_with_refines` and a direct `ObjRefinesQ` proof `hq`. -/
theorem slice3g_deployed_of_refines_full {plan : String → SpillPlan} {s : Sidecar} {h h' : H.Object}
    {r : Pre.Rec} {m : Mem.Rec} {e : Early.Rec} {d : Early.Head.Rec} {f : Early.Front.Rec}
    {rr ri : Record} {U M : Select.Handover}
    (hv : s.validate = true) (hc : Fe.Sonatina.Check.checkWith plan s = true)
    (hp : s.placeCheckWith plan h' rr ri = true) (he : S13.check h h' = true)
    (hpre : Pre.check r h = true)
    (hmem : ObjRefinesQ (s.code "runtime") (s.code "init") (m.before (r.before h)) (r.before h))
    (hearly : ObjRefinesQ (s.code "runtime") (s.code "init")
      (e.before (m.before (r.before h))) (m.before (r.before h)))
    (hhead : Early.Head.check d (e.before (m.before (r.before h))) = true)
    (hfront : Early.Front.check f (d.before (e.before (m.before (r.before h)))) = true)
    (hsel : Select.check M.module M.initEntry M.runtimeEntry
      (f.before (d.before (e.before (m.before (r.before h))))) = true)
    (hq : ObjRefinesQ (s.code "runtime") (s.code "init")
      (Object.ofModule U.module U.initEntry U.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
      (Object.ofModule M.module M.initEntry M.runtimeEntry
        (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
        (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols))
    {K : Nat} (hd : s.deployTail h' = some K)
    {σ σ₀ : AccountMap} {g : UInt256} {A : Substate} {I : ExecutionEnv} {args : ByteArray}
    (hI : I.code = s.code "init" ++ args) (ho : OwnerExists σ I) (hperm : I.perm = true)
    (hcf : CalldataFits I) (hcs : CodeFits I) {accounts : AccountMap} {g' : UInt256} {A' : Substate}
    {code : ByteArray} (hx : Ξ σ σ₀ g A I = .ok (.success (accounts, g', A') code)) :
    ∃ feed, RealFeed σ σ₀ g A I feed ∧ ∃ out,
      (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols).Deploy args I (World.init σ A feed) out ∧
      (out = .ub ∨ out = .exhausted ∨
        (∃ r, out = .ends r ∧ Agrees .P1 (Ξ σ σ₀ g A I) (some r)) ∧
        (∃ tail, code = s.code "runtime" ++ tail ∧ tail.size = K) ∧
        ∀ σ₁ σ₁₀ g₁ A₁ I₁, I₁.code = code → OwnerExists σ₁ I₁ → CalldataFits I₁ →
          RefinesForH .P1
            (Object.ofModule U.module U.initEntry U.runtimeEntry
          (f.before (d.before (e.before (m.before (r.before h))))).init.symbols
          (f.before (d.before (e.before (m.before (r.before h))))).runtime.symbols)
            σ₁ σ₁₀ g₁ A₁ I₁) := by
  have hs := slice3g_sound_of_refines_full hv hc hp he hpre hmem hearly hhead hfront hsel hq
  exact deployed_of hs.1 hs.2 (Sidecar.deployTail_size hd) hI ho hperm hcf hcs hx
    (slice3g_deploy_code_of_refines_full hv hc hp hd he hpre hmem hearly hhead hfront hsel hq hI ho hperm hcf hcs hx)

/-- `GlobalsReadBoth` transfers from `M` to `U` whenever `U` and `M` share the same structs and globals. -/
theorem globalsRead_of_module_eq {U M : Select.Handover} {si sr : List (String × Nat × Nat)} {rc ic : ByteArray}
    (hs : U.module.structs = M.module.structs) (hg : U.module.globals = M.module.globals)
    (hM : (Object.ofModule M.module M.initEntry M.runtimeEntry si sr).runtime.GlobalsRead rc ∧
          (Object.ofModule M.module M.initEntry M.runtimeEntry si sr).init.GlobalsRead ic) :
    (Object.ofModule U.module U.initEntry U.runtimeEntry si sr).runtime.GlobalsRead rc ∧
      (Object.ofModule U.module U.initEntry U.runtimeEntry si sr).init.GlobalsRead ic := by
  rcases hM with ⟨hR, hI⟩
  simp only [Object.ofModule, HSection.GlobalsRead] at hR hI ⊢
  rw [hs, hg]
  exact ⟨hR, hI⟩

end Fe.Sonatina.Stage3.Place
