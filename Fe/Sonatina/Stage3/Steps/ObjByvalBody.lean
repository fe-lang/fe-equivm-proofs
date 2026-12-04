import Fe.Sonatina.Stage3.Steps.ObjByvalWin
import Fe.Sonatina.Stage3.Steps.ObjByvalInv

/-!
# The pieces of a block of a function with a plan (`s3/s4b`)

What the simulation of a block needs besides the windows: operands renamed through the aliases
(`EnvB.eval_op`), the environments after a statement the pass keeps (`EnvB.bind`) and after a call
(`EnvB.call`), the loads at the start of the entry block (`exec_loads`), and the stores at a `return`
(`exec_stores`).
-/

namespace Fe.Sonatina.Stage3.Place.ObjByval

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg Fe.Sonatina.Cfg.DefinedH

variable {f : HFunc} {gone : List Nat} {ren : List (Nat × Nat)} {act : Nat → Nat} {entry : Nat}

/-! ## Environments -/

/-- An operand the input evaluates is evaluated, renamed, by the output, to a related value. -/
theorem EnvB.eval_op {w : InjW} {b k : Nat} {env' env : HEnv} (hE : EnvB f gone ren act entry w b k env' env)
    (hnd : (ren.map (·.1)).Nodup) {o : Operand} (hdecl : ∀ x, o = .var x → (∃ T, f.Decl x T) ∨ x ∈ ren.map (·.1))
    (hgone : ∀ x, o = .var x → x ∈ gone → x ∈ ren.map (·.1))
    (hact : ∀ x, o = .var x → ∀ p ∈ ren, p.1 = x → (b = entry → act p.1 ≤ k)) {v : H.Val}
    (hv : H.evalOp env o = some v) :
    ∃ v', H.evalOp env' (renOp (rnId ren) o) = some v' ∧ ValRel w.inj v' v := by
  cases o with
  | imm n x =>
    simp only [H.evalOp, renOp] at hv ⊢
    exact ⟨v, hv, by rw [← Option.some.inj hv]; exact .int⟩
  | var x =>
    by_cases hx : ∃ p ∈ ren, p.1 = x
    · obtain ⟨p, hp, hpx⟩ := hx
      rw [show renOp (rnId ren) (.var x) = .var p.2 by simp [renOp, rnId_some hnd hp hpx]]
      obtain ⟨v', h1, h2⟩ := hE.e2 p hp (hact x rfl p hp hpx) v (by rw [hpx]; exact hv)
      exact ⟨v', h1, h2⟩
    · have hnone : rnId ren x = x := rnId_none (fun p hp hpx => hx ⟨p, hp, hpx⟩)
      rw [show renOp (rnId ren) (.var x) = .var x by simp [renOp, hnone]]
      have hD : ∃ T, f.Decl x T := (hdecl x rfl).resolve_right fun hm => hx (by
        obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hm
        exact ⟨p, hp, hpx⟩)
      have hg : x ∉ gone := fun hgx => hx (by
        obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (hgone x rfl hgx)
        exact ⟨p, hp, hpx⟩)
      obtain ⟨v', h1, h2⟩ := hE.e1 x v hD hg hv
      exact ⟨v', h1, h2⟩

/-- Binding the same ids on both sides to related values. -/
theorem EnvB.foldInsert {w : InjW} {b k : Nat} {vs' vs : List H.Val}
    (hv : List.Forall₂ (ValRel w.inj) vs' vs) :
    ∀ (ds : List (Nat × Ty)) {env' env : HEnv}, EnvB f gone ren act entry w b k env' env →
      (∀ d ∈ ds, ∀ p ∈ ren, d.1 ≠ p.1 ∧ d.1 ≠ p.2) →
      EnvB f gone ren act entry w b k ((ds.zip vs').foldl (fun e x => e.insert x.1.1 x.2) env')
        ((ds.zip vs).foldl (fun e x => e.insert x.1.1 x.2) env) := by
  induction hv with
  | nil => intro ds env' env hE _; cases ds <;> exact hE
  | cons h _ ih =>
    intro ds env' env hE hd
    cases ds with
    | nil => exact hE
    | cons d ds =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      exact ih ds (hE.insert h (hd d (List.mem_cons_self ..))) (fun d' hd' => hd d' (List.mem_cons_of_mem _ hd'))

/-- A statement the pass keeps: the output binds the same ids to related values. -/
theorem EnvB.bind {w : InjW} {b k : Nat} {env' env : HEnv} (hE : EnvB f gone ren act entry w b k env' env)
    {structs : List (String × List Ty)} {ds : List (Nat × Ty)} {vs' vs : List H.Val}
    (hv : List.Forall₂ (ValRel w.inj) vs' vs) (hd : ∀ d ∈ ds, ∀ p ∈ ren, d.1 ≠ p.1 ∧ d.1 ≠ p.2)
    {env₁' env₁ : HEnv} (h' : H.bindVals structs env' ds vs' = some env₁')
    (h : H.bindVals structs env ds vs = some env₁) : EnvB f gone ren act entry w b k env₁' env₁ := by
  obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp h'
  obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp h
  exact EnvB.foldInsert hv ds hE hd

theorem lookup_of_forall₂ {E : HEnv} :
    ∀ {ds : List (Nat × Ty)} {rs : List H.Val}, List.Forall₂ (fun d v => E[d.1]? = some v) ds rs →
      (ds.map (·.1)).Nodup → ∀ d ∈ ds.map (·.1), ∀ v, E[d]? = some v →
        ((ds.map (·.1)).zip rs).lookup d = some v
  | _, _, .nil, _ => by simp
  | d₀ :: ds, v₀ :: rs, .cons h hs, hnd => by
    intro d hd v hv
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.zip_cons_cons, List.lookup]
    by_cases hdd : d = d₀.1
    · subst hdd
      rw [beq_self_eq_true]
      simp only [↓reduceIte]
      rw [h] at hv
      exact congrArg some (Option.some.inj hv)
    · rw [beq_eq_false_iff_ne.mpr hdd]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact lookup_of_forall₂ hs hnd.2 d (by simp only [List.map_cons, List.mem_cons] at hd; exact hd.resolve_left hdd) v hv

theorem lookup_of_mem {ren : List (Nat × Nat)} (hnd : (ren.map (·.1)).Nodup) {q : Nat × Nat} (hq : q ∈ ren) :
    ren.lookup q.1 = some q.2 := by
  induction ren with
  | nil => simp at hq
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.lookup]
    by_cases hp : q.1 = p.1
    · have : (q.1 == p.1) = true := beq_iff_eq.mpr hp
      rw [this]
      rcases List.mem_cons.mp hq with rfl | hm
      · rfl
      · exact absurd (List.mem_map.mpr ⟨q, hm, hp⟩) hnd.1
    · have : (q.1 == p.1) = false := beq_eq_false_iff_ne.mpr hp
      rw [this]
      rcases List.mem_cons.mp hq with rfl | hm
      · exact absurd rfl hp
      · exact ih hnd.2 hm

/-- What the checker says of the aliases of a rewritten call. -/
structure PCallFacts (cx : Cx) (ren : List (Nat × Nat)) (s : HStmt) (h : CallHint) (us : List Nat)
    (al : List (Nat × Nat)) : Prop where
  pairs : cx.ren = ren
  domNd : (ren.map (·.1)).Nodup
  imgNd : (ren.map (·.2)).Nodup
  lookupAl : ∀ p ∈ al, cx.ren.lookup p.1 = some p.2
  cover : ∀ d ∈ s.dsts.map (·.1), d ∈ al.map (·.1) ∨ d ∈ us
  unusedNone : ∀ d ∈ us, cx.ren.lookup d = none
  imgs : ∀ x ∈ h.ds' ++ h.ls, x ∈ al.map (·.2)
  domIn : ∀ p ∈ al, p.1 ∈ s.dsts.map (·.1)
  i2 : ∀ x ∈ h.os ++ h.cs, ∀ p ∈ cx.ren, p.2 ≠ x

/-- After a call of a planned function: the input binds the results, the output has its window's values. -/
theorem EnvB.call {structs : List (String × List Ty)} {w w₁ : InjW} {b k : Nat} {env' env env₃ env₁ : HEnv}
    {cx : Cx} {s : HStmt} {h : CallHint} {us : List Nat} {al : List (Nat × Nat)} {rs : List H.Val}
    (hE : EnvB f gone ren act entry w b k env' env) (hle : InjW.le w w₁) (hF : PCallFacts cx ren s h us al)
    (hdsn : (s.dsts.map (·.1)).Nodup) (hdg : ∀ d ∈ s.dsts.map (·.1), d ∈ gone)
    (hz : ∀ z ∈ h.os ++ h.cs ++ h.ds' ++ h.ls, ∀ T, ¬ f.Decl z T)
    (hbind : H.bindVals structs env s.dsts rs = some env₁)
    (henv : ∀ x, x ∉ h.os ++ h.cs ++ h.ds' ++ h.ls → env₃[x]? = env'[x]?)
    (halias : ∀ p ∈ al, ∀ v, ((s.dsts.map (·.1)).zip rs).lookup p.1 = some v →
      ∃ v', env₃[p.2]? = some v' ∧ ValRel w₁.inj v' v) :
    EnvB f gone ren act entry w₁ b k env₃ env₁ := by
  have hE₁ := hE.mono hle
  obtain ⟨hlen, -, hbenv⟩ := Cfg.AdceH.bindVals_iff.mp hbind
  obtain ⟨f1, f2⟩ := foldl_insert_spec s.dsts rs env hlen.symm hdsn
  rw [← hbenv] at f1 f2
  refine ⟨fun x v hdx hx hv => ?_, fun q hq hg v hv => ?_⟩
  · have hxd : x ∉ s.dsts.map (·.1) := fun hm => hx (hdg x hm)
    rw [f1 x hxd] at hv
    have hxz : x ∉ h.os ++ h.cs ++ h.ds' ++ h.ls := by
      intro hm
      obtain ⟨T, hT⟩ := hdx
      exact hz x hm T hT
    obtain ⟨v', h1, h2⟩ := hE₁.e1 x v hdx hx hv
    exact ⟨v', by rw [henv x hxz]; exact h1, h2⟩
  · have hqm : q ∈ cx.ren := by rw [hF.pairs]; exact hq
    by_cases hq1 : q.1 ∈ s.dsts.map (·.1)
    · rcases hF.cover q.1 hq1 with hal | hus
      · obtain ⟨p, hp, hpq⟩ := List.mem_map.mp hal
        have h1 := hF.lookupAl p hp
        rw [hpq, hF.pairs, lookup_of_mem hF.domNd hq] at h1
        have h2 : q.2 = p.2 := Option.some.inj h1
        have hl := lookup_of_forall₂ f2 hdsn q.1 hq1 v hv
        obtain ⟨v', h3, h4⟩ := halias p hp v (by rw [hpq]; exact hl)
        exact ⟨v', by rw [h2]; exact h3, h4⟩
      · have := hF.unusedNone q.1 hus
        rw [hF.pairs, lookup_of_mem hF.domNd hq] at this
        cases this
    · rw [f1 q.1 hq1] at hv
      obtain ⟨v', h1, h2⟩ := hE₁.e2 q hq hg v hv
      refine ⟨v', ?_, h2⟩
      rw [henv q.2 ?_]
      · exact h1
      have himg : q.2 ∈ h.ds' ++ h.ls → False := by
        intro hm
        obtain ⟨p, hp, hpq⟩ := List.mem_map.mp (hF.imgs q.2 hm)
        have h1 := hF.lookupAl p hp
        rw [hF.pairs] at h1
        have hpm : p ∈ ren := Steps.mem_of_lookup h1
        have hrq : p = q := by
          have := List.inj_on_of_nodup_map hF.imgNd hpm hq (by rw [hpq])
          exact this
        exact hq1 (hrq ▸ hF.domIn p hp)
      intro hm
      simp only [List.mem_append] at hm
      rcases hm with ((hm | hm) | hm) | hm
      · exact hF.i2 q.2 (List.mem_append.mpr (Or.inl hm)) q hqm rfl
      · exact hF.i2 q.2 (List.mem_append.mpr (Or.inr hm)) q hqm rfl
      · exact himg (List.mem_append.mpr (Or.inl hm))
      · exact himg (List.mem_append.mpr (Or.inr hm))

/-! ## The entry loads and the return stores -/

/-- The loads at the start of the entry block: each by-value parameter is read from its block. -/
theorem exec_loads {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c I)} {env : HEnv} {w : InjW} :
    ∀ (ls : List (Nat × Nat × Nat × Ty)) (rest : List HStmt) (env' : HEnv) (st' : H.State)
      (bo : (HLang c I).BO),
      (ls.map (·.2.2.1)).Nodup → (∀ l ∈ ls, ∀ l' ∈ ls, l.2.2.1 ≠ l'.2.1) →
      (∀ l ∈ ls, ∃ b blk a, env'[l.2.1]? = some (H.Val.ptr b 0) ∧ st'.blocks[b]? = some blk ∧
        HoldsBlk c.structs w.inj l.2.2.2 a blk ∧ env[l.1]? = some a ∧
        ∀ n, H.sizeOf c.structs sizeFuel l.2.2.2 = some n → 0 < n) →
      ExecBodyO (HLang c I) C' env' (ls.map (fun l => loadStmt l.2.2.1 l.2.2.2 l.2.1) ++ rest) st' bo →
      ∃ env₁' : HEnv, ExecBodyO (HLang c I) C' env₁' rest st' bo ∧
        (∀ x, x ∉ ls.map (·.2.2.1) → env₁'[x]? = env'[x]?) ∧
        ∀ l ∈ ls, ∀ a, env[l.1]? = some a → ∃ v', env₁'[l.2.2.1]? = some v' ∧ ValRel w.inj v' a
  | [], rest, env', st', bo, _, _, _, h => ⟨env', by simpa using h, fun _ _ => rfl, by simp⟩
  | l :: ls, rest, env', st', bo, hnd, hdis, hld, h => by
    obtain ⟨p, q, v, T⟩ := l
    simp only [List.map_cons, List.cons_append] at h
    rcases exec_cons_nocall (loadStmt_nocall v T q) h with ⟨vs₂, st₂, env₂, hst, hbind, hrest⟩ | ⟨x, hst, rfl⟩
    · obtain ⟨b, blk, a, hq, hblk, hHold, hp, hn0⟩ := hld (p, q, v, T) (List.mem_cons_self ..)
      obtain ⟨v', hv', he⟩ := hstep_load hq (objLoadable_of_holds hblk hHold hn0) hst
      simp only [SRes.ok.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbind
      simp only [loadStmt, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil] at hrest
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hvq : ∀ l' ∈ ls, v ≠ l'.2.1 := fun l' hl' => hdis (p, q, v, T) (List.mem_cons_self ..) l'
        (List.mem_cons_of_mem _ hl')
      obtain ⟨env₃, hexec, henv, halias⟩ := exec_loads ls rest (env'.insert v v') _ bo hnd.2
        (fun l₁ h₁ l₂ h₂ => hdis l₁ (List.mem_cons_of_mem _ h₁) l₂ (List.mem_cons_of_mem _ h₂))
        (fun l₁ h₁ => by
          obtain ⟨b₁, blk₁, a₁, hq₁, hb₁, hh₁, hp₁, hn₁⟩ := hld l₁ (List.mem_cons_of_mem _ h₁)
          exact ⟨b₁, blk₁, a₁, by rw [insert_get, if_neg (hvq l₁ h₁)]; exact hq₁, hb₁, hh₁, hp₁, hn₁⟩)
        hrest
      refine ⟨env₃, hexec, fun x hx => ?_, fun l hl a ha => ?_⟩
      · simp only [List.map_cons, List.mem_cons, not_or] at hx
        rw [henv x hx.2, insert_get, if_neg (fun e => hx.1 e.symm)]
      · rcases List.mem_cons.mp hl with rfl | hl
        · refine ⟨v', ?_, ?_⟩
          · rw [henv _ hnd.1, insert_get, if_pos rfl]
          · rw [hp] at ha
            obtain rfl := Option.some.inj ha
            exact hv'
        · exact halias l hl a ha
    · exfalso
      obtain ⟨b, blk, a, hq, hblk, hHold, hp, hn0⟩ := hld (p, q, v, T) (List.mem_cons_self ..)
      obtain ⟨v', -, he⟩ := hstep_load hq (objLoadable_of_holds hblk hHold hn0) hst
      cases he


/-- The output values of the direct results, among all the results' values. -/
def directsOf : List RetMode → List H.Val → List H.Val
  | .direct _ :: ms, v :: vs => v :: directsOf ms vs
  | .out _ :: ms, _ :: vs => directsOf ms vs
  | _, _ => []

/-- A hidden output is the one a return fold names. -/
def Cx.isRf (cx : Cx) (h : Nat) : Bool := (cx.hints.rfolds.find? (·.h == h)).isSome

/-- The blocks of the stored hidden outputs hold the values the input returns. -/
def OutsHoldS (structs : List (String × List Ty)) (inj : Inj) (st₁' : H.State) (rf : Nat → Bool) :
    List RetMode → List Nat → List Nat → List H.Val → Prop
  | [], _, _, _ => True
  | .direct _ :: ms, hs, bs, _ :: vs => OutsHoldS structs inj st₁' rf ms hs bs vs
  | .out T :: ms, h :: hs, b :: bs, v :: vs =>
    (rf h = false → ∃ blk, st₁'.blocks[b]? = some blk ∧ HoldsBlk structs inj T v blk) ∧
      OutsHoldS structs inj st₁' rf ms hs bs vs
  | _, _, _, _ => False

/-- The blocks of the folded hidden outputs can be loaded, as the values the input returns. -/
def OutsLoad (structs : List (String × List Ty)) (inj : Inj) (st₁' : H.State) (rf : Nat → Bool) :
    List RetMode → List Nat → List Nat → List H.Val → Prop
  | [], _, _, _ => True
  | .direct _ :: ms, hs, bs, _ :: vs => OutsLoad structs inj st₁' rf ms hs bs vs
  | .out T :: ms, h :: hs, b :: bs, v :: vs =>
    (rf h = true → ObjLoadable structs inj st₁' b T v) ∧ OutsLoad structs inj st₁' rf ms hs bs vs
  | _, _, _, _ => False

/-- How many results go through a hidden output. -/
def outCount : List RetMode → Nat
  | [] => 0
  | .out _ :: ms => outCount ms + 1
  | .direct _ :: ms => outCount ms

theorem retsRel_of_outs {structs : List (String × List Ty)} {inj : Inj} {st₁' : H.State} {rf : Nat → Bool}
    {vs' vs : List H.Val} (hv : List.Forall₂ (ValRel inj) vs' vs) :
    ∀ {ms : List RetMode} {hs bs : List Nat},
      (∀ T, RetMode.out T ∈ ms → ∃ n, H.sizeOf structs sizeFuel T = some n ∧ 0 < n) →
      OutsHoldS structs inj st₁' rf ms hs bs vs → OutsLoad structs inj st₁' rf ms hs bs vs →
      bs.length = outCount ms → ms.length = vs.length →
      RetsRel structs inj st₁' ms bs (directsOf ms vs') vs := by
  induction hv with
  | nil =>
    intro ms hs bs hn ho hl hbl hml
    cases ms with
    | nil =>
      have : bs = [] := List.length_eq_zero_iff.mp (by simpa [outCount] using hbl)
      subst this
      exact .nil
    | cons m ms => simp at hml
  | @cons v' v vs' vs hvv hvs ih =>
    intro ms hs bs hn ho hl hbl hml
    cases ms with
    | nil => simp at hml
    | cons m ms =>
      cases m with
      | direct T =>
        simp only [OutsHoldS, OutsLoad] at ho hl
        simp only [directsOf]
        exact .direct hvv (ih (fun T hT => hn T (List.mem_cons_of_mem _ hT)) ho hl (by simpa [outCount] using hbl)
          (by simpa using hml))
      | out T =>
        cases hs with
        | nil => simp [OutsHoldS] at ho
        | cons h hs₀ =>
        cases bs with
        | nil => simp [outCount] at hbl
        | cons b bs =>
          simp only [OutsHoldS, OutsLoad] at ho hl
          obtain ⟨ho1, ho'⟩ := ho
          obtain ⟨hl1, hl'⟩ := hl
          simp only [directsOf]
          obtain ⟨n, hn1, hn2⟩ := hn T (List.mem_cons_self ..)
          refine .out ?_ (ih (fun T' hT' => hn T' (List.mem_cons_of_mem _ hT')) ho' hl'
            (by simpa [outCount] using hbl) (by simpa using hml))
          by_cases hrf : rf h = true
          · exact hl1 hrf
          · obtain ⟨blk, hb, hh⟩ := ho1 (by simpa using hrf)
            exact objLoadable_of_holds hb hh (fun n' hn' => by rw [hn1] at hn'; cases hn'; exact hn2)

/-- The types of the hidden outputs among the results' modes. -/
def outTysOf : List RetMode → List Ty
  | [] => []
  | .out T :: ms => T :: outTysOf ms
  | .direct _ :: ms => outTysOf ms

/-- The stores of a return's hidden outputs that are stored (a return fold's hidden output is not). -/
theorem exec_stores {c : H.Ctx} {I : ExecutionEnv} {C' : CallRel (HLang c I)} (cx : Cx)
    (hcs : cx.structs = c.structs) (w : InjW) (st : H.State) :
    ∀ (l : List (RetMode × Operand)) (hs : List Nat) (stores loads : List HStmt) (ds : List Operand)
      (outBs : List Nat) (vs' vs : List H.Val) (rest : List HStmt) (env' : HEnv) (st' : H.State)
      (bo : (HLang c I).BO),
      cx.retSplit l hs = .ok (stores, loads, ds) → outBs.Nodup →
      List.Forall₂ (fun mo v' => H.evalOp env' (cx.rn mo.2) = some v') l vs' →
      List.Forall₂ (ValRel w.inj) vs' vs →
      List.Forall₂ (fun h b => env'[h]? = some (H.Val.ptr b 0)) hs outBs →
      List.Forall₂ (fun (hb : Nat × Nat) T => cx.isRf hb.1 = false →
        ∃ blk, st'.blocks[hb.2]? = some blk ∧ FreshBlk c.structs T blk) (hs.zip outBs)
        (outTysOf (l.map (·.1))) →
      (∀ T, RetMode.out T ∈ l.map (·.1) → ∃ n, H.sizeOf c.structs sizeFuel T = some n ∧ 0 < n ∧
        Ty.vType c.structs sizeFuel T = true) →
      StRelW w st' st →
      List.Forall₂ (fun h b => cx.isRf h = false → w.inj.map b = none ∧ w.priv b = none) hs outBs →
      ExecBodyO (HLang c I) C' env' (stores ++ rest) st' bo →
      ∃ st₁' : H.State, StRelW w st₁' st ∧
        (∀ b, b ∉ outBs → st₁'.blocks[b]? = st'.blocks[b]?) ∧
        OutsHoldS c.structs w.inj st₁' cx.isRf (l.map (·.1)) hs outBs vs ∧
        ds.mapM (H.evalOp env') = some (directsOf (l.map (·.1)) vs') ∧
        ExecBodyO (HLang c I) C' env' rest st₁' bo
  | [], hs, stores, loads, ds, outBs, vs', vs, rest, env', st', bo, hsp, hnd, hv', hrel, hh, hb, hpos, hs0, hbl, hrun => by
    simp only [Cx.retSplit, Except.ok.injEq, Prod.mk.injEq] at hsp
    obtain ⟨rfl, rfl, rfl⟩ := hsp
    cases hv'
    refine ⟨st', hs0, fun _ _ => rfl, by simp [OutsHoldS], by simp [directsOf], by simpa using hrun⟩
  | (.direct T, o) :: l, hs, stores, loads, ds, outBs, vs', vs, rest, env', st', bo, hsp, hnd, hv', hrel, hh, hb, hpos, hs0, hbl, hrun => by
    simp only [Cx.retSplit] at hsp
    cases hrs : cx.retSplit l hs with
    | error e => rw [hrs] at hsp; cases hsp
    | ok r =>
      obtain ⟨st₀, ld₀, ds₀⟩ := r
      rw [hrs] at hsp
      simp only [Except.ok.injEq, Prod.mk.injEq] at hsp
      obtain ⟨rfl, rfl, rfl⟩ := hsp
      cases vs' with
      | nil => cases hv'
      | cons y vs'' =>
      cases vs with
      | nil => cases hrel
      | cons v vs₀ =>
      obtain ⟨hy, hv''⟩ := List.forall₂_cons.mp hv'
      obtain ⟨hyv, hrel'⟩ := List.forall₂_cons.mp hrel
      obtain ⟨st₁, h1, h2, h3, h4, h5⟩ := exec_stores cx hcs w st l hs st₀ ld₀ ds₀ outBs vs'' vs₀ rest env' st' bo hrs hnd
        hv'' hrel' hh (by simpa [outTysOf] using hb) (fun T' hT' => hpos T' (by simp [hT'])) hs0 hbl hrun
      refine ⟨st₁, h1, h2, ?_, ?_, h5⟩
      · simpa [OutsHoldS] using h3
      · simp only [List.mapM_cons, h4, List.map_cons, directsOf]
        simp only [List.map_cons] at hy
        rw [hy]
        rfl
  | (.out T, o) :: l, hs, stores, loads, ds, outBs, vs', vs, rest, env', st', bo, hsp, hnd, hv', hrel, hh, hb, hpos, hs0, hbl, hrun => by
    cases hs with
    | nil => simp [Cx.retSplit] at hsp
    | cons h hs₀ =>
    simp only [Cx.retSplit] at hsp
    cases hrs : cx.retSplit l hs₀ with
    | error e => rw [hrs] at hsp; cases hsp
    | ok r =>
      obtain ⟨st₀, ld₀, ds₀⟩ := r
      rw [hrs] at hsp
      cases vs' with
      | nil => cases hv'
      | cons y vs'' =>
      cases vs with
      | nil => cases hrel
      | cons v vs₀ =>
      obtain ⟨hy, hv''⟩ := List.forall₂_cons.mp hv'
      obtain ⟨hyv, hrel'⟩ := List.forall₂_cons.mp hrel
      cases outBs with
      | nil => cases hh
      | cons b outBs₀ =>
      obtain ⟨hhb, hh₀⟩ := List.forall₂_cons.mp hh
      simp only [List.map_cons, outTysOf, List.zip_cons_cons] at hb
      obtain ⟨hF, hb₀⟩ := List.forall₂_cons.mp hb
      obtain ⟨hbl₁, hbl₀⟩ := List.forall₂_cons.mp hbl
      have hnd' : outBs₀.Nodup := (List.nodup_cons.mp hnd).2
      have hbne : b ∉ outBs₀ := (List.nodup_cons.mp hnd).1
      cases hrfs : cx.hints.rfolds.find? (·.h == h) with
      | some R =>
        -- a folded hidden output: nothing is stored
        simp only [hrfs] at hsp
        cases o with
        | imm n x => cases hsp
        | var v₁ =>
          simp only at hsp
          split at hsp
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hsp
            obtain ⟨rfl, -, rfl⟩ := hsp
            obtain ⟨st₁, h1, h2, h3, h4, h5⟩ := exec_stores cx hcs w st l hs₀ _ _ _ outBs₀ vs'' vs₀ rest env' st' bo hrs
              hnd' hv'' hrel' hh₀ hb₀ (fun T' hT' => hpos T' (by simp [hT'])) hs0 hbl₀ hrun
            refine ⟨st₁, h1, fun b' hb' => h2 b' (fun hm => hb' (List.mem_cons_of_mem _ hm)), ?_, ?_, h5⟩
            · refine ⟨fun hrf => ?_, ?_⟩
              · simp [Cx.isRf, hrfs] at hrf
              · simpa [OutsHoldS] using h3
            · simpa [directsOf] using h4
          · cases hsp
      | none =>
        simp only [hrfs, Except.ok.injEq, Prod.mk.injEq] at hsp
        obtain ⟨rfl, rfl, rfl⟩ := hsp
        have hrf : cx.isRf h = false := by simp [Cx.isRf, hrfs]
        obtain ⟨blk, hblk, hF'⟩ := hF hrf
        obtain ⟨n, hn, hsz, hbs, hk, hA, hunw⟩ := hF'
        obtain ⟨n', hn', hpos', hvt⟩ := hpos T (by simp)
        rw [hn] at hn'
        obtain rfl := Option.some.inj hn'
        simp only [List.cons_append] at hrun
        rw [hcs] at hrun
        rcases exec_cons_nocall (storeStmt_nocall c.structs h T (cx.rn o)) hrun with
          ⟨vsS, st₂, env₂, hstS, hbindS, hrestS⟩ | ⟨x, hstS, rfl⟩
        · obtain ⟨hfit, cs, hcsY, hSt⟩ := hstep_store (b := b) (blk := blk) hhb hy hn (by omega) hblk
            (by omega) (by have := hA.2; omega) hvt hstS
          simp only [SRes.ok.injEq] at hSt
          obtain ⟨rfl, rfl⟩ := hSt
          obtain ⟨-, -, rfl⟩ := Cfg.AdceH.bindVals_iff.mp hbindS
          try simp only [storeStmt, List.zip_nil_left, List.foldl_nil] at hrestS
          obtain ⟨hmap, hpriv⟩ := hbl₁ hrf
          have hs₂ := hs0.write_unmapped_left (b' := b) hmap hpriv 0 cs
          obtain ⟨blk₁, hblk₁, hHold⟩ := holds_of_write (inj := w.inj) (v := v) hblk
            ⟨n, hn, hsz, hbs, hk, hA, hunw⟩ hvt hfit hcsY hyv
          have hneq : ∀ b' ∈ outBs₀, b' ≠ b := fun b' hb' e => hbne (e ▸ hb')
          obtain ⟨st₁, h1, h2, h3, h4, h5⟩ := exec_stores cx hcs w st l hs₀ st₀ ld₀ ds₀ outBs₀ vs'' vs₀ rest _
            (st'.write (.at b 0) cs) bo hrs hnd' hv'' hrel' hh₀
            (by
              have hz : List.Forall₂ (fun (hb' : Nat × Nat) T' => cx.isRf hb'.1 = false →
                  ∃ blk', st'.blocks[hb'.2]? = some blk' ∧ FreshBlk c.structs T' blk') (hs₀.zip outBs₀)
                  (outTysOf (l.map (·.1))) := hb₀
              exact forall₂_imp_mem hz fun hb' hmem T' hT' hrf' => by
                obtain ⟨blk', hblk', hF''⟩ := hT' hrf'
                have hbm : hb'.2 ∈ outBs₀ := (List.of_mem_zip hmem).2
                exact ⟨blk', by rw [H.write_blocks_get?_ne _ _ (fun e => hbne (by rw [← e]; exact hbm))]; exact hblk',
                  hF''⟩)
            (fun T' hT' => hpos T' (by simp [hT'])) hs₂ hbl₀ (by simpa using hrestS)
          refine ⟨st₁, h1, fun b' hb' => ?_, ?_, ?_, h5⟩
          · simp only [List.mem_cons, not_or] at hb'
            rw [h2 b' hb'.2, H.write_blocks_get?_ne _ _ hb'.1]
          · refine ⟨fun _ => ⟨blk₁, by rw [h2 b hbne]; exact hblk₁, hHold⟩, ?_⟩
            simpa [OutsHoldS] using h3
          · simpa [directsOf] using h4
        · exfalso
          obtain ⟨-, cs, -, hh⟩ := hstep_store (b := b) (blk := blk) hhb hy hn (by omega) hblk
            (by omega) (by have := hA.2; omega) hvt hstS
          cases hh

end Fe.Sonatina.Stage3.Place.ObjByval
