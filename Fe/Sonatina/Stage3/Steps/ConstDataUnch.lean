import Fe.Sonatina.Stage3.Steps.ConstDataFund

/-!
# A function the pass leaves alone (`s3/constdata`, stage 3)

The output's function is the input's.  Its statements are no constant-reference statement and read no symbol of a blob, so they run the
same in both contexts (`hstep_ctx_eq`), and `funcSimConv_reflOn` applies to the identity convention, which the conventions of the
callees (a callee with no `constref` parameter) and of the function itself are.
-/

namespace Fe.Sonatina.Stage3.Place.ConstData

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-- The statements that run the same in the output's context as in the input's. -/
def GoodStmt (c' c : H.Ctx) (s : HStmt) : Prop :=
  s.inst.isConst = false ∧ ∀ n, (s.inst = .base (.symAddr n) ∨ s.inst = .base (.symSize n)) → c'.symbol n = c.symbol n

theorem sres_ctx {c' c : H.Ctx} {I : ExecutionEnv} {ρ : InjW} {r' r : SRes H.Val H.State H.Outcome} :
    (Rel2.injW c c I).sres ρ r' r → (Rel2.injW c' c I).sres ρ r' r := by
  cases r' <;> cases r <;> exact id

theorem tres_ctx {c' c : H.Ctx} {I : ExecutionEnv} {ρ : InjW} {r' r : TRes H.Val H.State H.Outcome} :
    (Rel2.injW c c I).tres ρ r' r → (Rel2.injW c' c I).tres ρ r' r := by
  cases r' <;> cases r <;> exact id

theorem fundOn_injW {c' c : H.Ctx} (I : ExecutionEnv) (hs : c'.structs = c.structs) :
    FundOn (GoodStmt c' c) (Rel2.injW c' c I) where
  env_mono hle he := (fundInjW2 c I).env_mono hle he
  env_empty ρ := (fundInjW2 c I).env_empty ρ
  evalOp he h := (fundInjW2 c I).evalOp he h
  bindV he hv h := by
    change H.bindVals c'.structs _ _ _ = _ at h
    rw [hs] at h
    exact (fundInjW2 c I).bindV he hv h
  stmt hgood he hst h := by
    obtain ⟨r, hr, hres⟩ := (fundInjW2 c I).stmt he hst (hstep_ctx_eq hs hgood.1 hgood.2 h)
    exact ⟨r, hr, sres_ctx hres⟩
  term he hst h := by
    obtain ⟨r, hr, hres⟩ := (fundInjW2 c I).term he hst h
    exact ⟨r, hr, tres_ctx hres⟩

theorem kOf_id {c' c : H.Ctx} {I : ExecutionEnv} {cp : String → Option (List Ty)} {g : String}
    (h : ∀ ps, cp g = some ps → ps.any hasRef = false) : kOf c' c I cp g = Conv.id _ := by
  unfold kOf
  cases hg : cp g with
  | none => rfl
  | some ps => simp [h ps hg]

theorem funcSim_unchanged {S' : HSection} {c : H.Ctx} {I : ExecutionEnv} {cp : String → Option (List Ty)} {blobs : List String}
    {f : HFunc} {g : String} (hs : S'.ctx.structs = c.structs) (hsym : ∀ n, n ∉ blobs → S'.ctx.symbol n = c.symbol n)
    (hconst : ∀ blk ∈ f.blocks, ∀ s ∈ blk.body, s.inst.isConst = false)
    (hblob : ∀ blk ∈ f.blocks, ∀ s ∈ blk.body, ∀ n, (s.inst = .base (.symAddr n) ∨ s.inst = .base (.symSize n)) → n ∉ blobs)
    (hcalls : ∀ blk ∈ f.blocks, ∀ s ∈ blk.body, ∀ g' as, s.inst = .base (.call g' as) → ∀ ps, cp g' = some ps → ps.any hasRef = false)
    (hown : ∀ ps, cp g = some ps → ps.any hasRef = false) (C : CallRel (HLang c I)) :
    FuncSimConv (kOf S'.ctx c I cp) g C f f := by
  refine funcSimConv_reflOn (good := GoodStmt S'.ctx c) (fundOn_injW I hs) (G := fun g' => ∀ ps, cp g' = some ps → ps.any hasRef = false)
    (by rw [kOf_id hown]; exact Conv.Serves.refl _) (fun g' hg' => by rw [kOf_id hg']; exact Conv.Serves.refl _) ?_ ?_
  · intro blk hb s hs' g' as hcall
    exact hcalls blk hb s hs' g' as (by
      change (match s.inst with | .base (.call g as) => some (g, as) | _ => none) = some (g', as) at hcall
      split at hcall
      · next g'' as'' heq =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hcall
        obtain ⟨rfl, rfl⟩ := hcall
        exact heq
      · cases hcall)
  · intro blk hb s hs'
    exact ⟨hconst blk hb s hs', fun n hn => hsym n (hblob blk hb s hs' n hn)⟩

end Fe.Sonatina.Stage3.Place.ConstData
