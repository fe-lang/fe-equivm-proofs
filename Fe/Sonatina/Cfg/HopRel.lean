import Fe.Sonatina.Cfg.AddFresh
import Fe.Sonatina.Cfg.DefinedH

/-!
# The image relation of a block duplication (`s4/passes/DESIGN-CFG.md`, tip T1)

`jump_thread` and `loop_rotate` copy statements of one block into others and rewrite the uses of the values they copied, through
new phis where paths meet.  The checker of both (`Cfg/HopCheck.lean`) compares each block of the output with the block of the
input it stands for, and the names of the two functions correspond per point through *images*: an input name `k` has a list of
output operands that hold its value there (`Img`, a function; `Corr` is its finite form, a list of names and their images, a name
not listed being its own image).  A name with no image is *stale*: no output operand holds it there.

`ImgRel ids im env' env`: for every input name `k` (`ids k`) and every image `y` of `k`, if the output's environment gives `y` a
value, the input's gives `k` that value.  The relation is one-way, as Rename's `EnvM`, with a list of images per name: a name
that is not live, or that the output does not hold, is simply not related.

What this file proves, each against the update of the images that the check makes:
- `hstep_img`, `stepTerm_img`, `evalOp_img`: an output statement or terminator whose operands are images of the input's
  (`HStmt.mapOps g`, `g o` among the images of `o`) runs as the input's does (the output's environment, read through `g`,
  pulled back to the input's names (`pullOps`), binds less than the input's);
- `ImgRel.same`: a statement both run binds the same names to the same values (`Img.same`: those names become their own images,
  and no other name keeps them as images);
- `ImgRel.drop`: the output alone binds names (`Img.drop`: no name keeps them as images);
- `ImgRel.setMany`: the input alone binds names whose values output operands hold (`Img.set`);
- `ImgRel.enter`: both enter a block, each with its own phis (`Img.enter`): an input phi's images are those of its entry that
  the output does not rebind, and the output phis whose entries are such images; any other name keeps the images the output does
  not rebind and gains the output phis whose entries are its images;
- `ImgRel.mono`: fewer images is a weaker relation;
- `pure_of_pureCopy`: the instructions a copy may be (`pureCopy`) are `AddFresh.Pure`: no call, and every step gives values and
  keeps the state.  `evm_udiv`, `evm_umod` and `evm_signextend` are binary operations of H (`BinOp`, `H.binVal`), never an
  exit; `HInst.base (.evm …)` (the EVM operations that read or change the world) is not a copy.
-/

namespace Fe.Sonatina.Cfg.Hop

open Ethereum Fe Fe.EVM Fe.Sonatina Fe.Sonatina.H Fe.Sonatina.Cfg

/-! ## Images -/

/-- The images of each input name. -/
abbrev Img := Nat → List Operand

/-- The images of an input operand: an immediate is its own. -/
def Img.op (im : Img) : Operand → List Operand
  | .var k => im k
  | o => [o]

/-- `o` is among `l`, decided by `DecidableEq`. -/
def opIn (o : Operand) (l : List Operand) : Bool := l.any fun y => decide (y = o)

theorem opIn_iff {o : Operand} {l : List Operand} : opIn o l = true ↔ o ∈ l := by
  simp [opIn, List.any_eq_true]

/-- For every input name `k` and image `y` of it, a value the output's environment gives `y` is the one the input's gives `k`. -/
def ImgRel (ids : Nat → Prop) (im : Img) (env' env : HEnv) : Prop :=
  ∀ k, ids k → ∀ y ∈ im k, ∀ v, H.evalOp env' y = some v → env[k]? = some v

/-- An image of an operand whose variable is an input name reads the operand's value. -/
theorem evalOp_img {ids : Nat → Prop} {im : Img} {env' env : HEnv} (h : ImgRel ids im env' env) {o y : Operand}
    (ho : ∀ x ∈ o.ids, ids x) (hy : y ∈ im.op o) {v : H.Val} (hv : H.evalOp env' y = some v) :
    H.evalOp env o = some v := by
  cases o with
  | var k => exact h k (ho k (by simp [Operand.ids])) y hy v hv
  | imm b n =>
    simp only [Img.op, List.mem_singleton] at hy
    subst hy
    exact hv

/-- Fewer images: each image of `a` is one of `b`. -/
def Img.Le (ids : Nat → Prop) (a b : Img) : Prop := ∀ k, ids k → ∀ y ∈ a k, y ∈ b k

theorem ImgRel.mono {ids : Nat → Prop} {a b : Img} {env' env : HEnv} (h : ImgRel ids b env' env)
    (hle : Img.Le ids a b) : ImgRel ids a env' env :=
  fun k hk y hy v hv => h k hk y (hle k hk y hy) v hv

/-! ## Statements and terminators read through images -/

/-- The output's values of `g o`, for the variables `o` among `os`, as an environment of the input's names. -/
def pullOps (g : Operand → Operand) (env' : HEnv) (os : List Operand) (acc : HEnv) : HEnv :=
  os.foldl (fun acc o => match o with
    | .var k => match H.evalOp env' (g o) with
      | some v => acc.insert k v
      | none => acc
    | .imm _ _ => acc) acc

theorem pullOps_get (g : Operand → Operand) (env' : HEnv) :
    ∀ (os : List Operand) (acc : HEnv) (k : Nat),
      (pullOps g env' os acc)[k]? = ((if Operand.var k ∈ os then H.evalOp env' (g (.var k)) else none).or acc[k]?)
  | [], acc, k => by simp [pullOps]
  | o :: os, acc, k => by
    have ih := pullOps_get g env' os
    show (pullOps g env' os _)[k]? = _
    rw [ih]
    cases o with
    | imm b n =>
      have : Operand.var k ∈ Operand.imm b n :: os ↔ Operand.var k ∈ os := by simp
      simp only [this]
    | var j =>
      by_cases hjk : j = k
      · subst hjk
        cases hv : H.evalOp env' (g (.var j)) with
        | none => by_cases hm : Operand.var j ∈ os <;> simp [hm, hv]
        | some v => by_cases hm : Operand.var j ∈ os <;> simp [hm, hv]
      · have hm : Operand.var k ∈ Operand.var j :: os ↔ Operand.var k ∈ os := by simp [Ne.symm hjk]
        simp only [hm]
        cases hv : H.evalOp env' (g (.var j)) with
        | none => rfl
        | some v => simp [insert_get, hjk]

/-- On the operands `os`, the pulled-back environment reads what the output reads through `g`. -/
theorem evalOp_pullOps {g : Operand → Operand} {env' : HEnv} {os : List Operand} {im : Img}
    (hg : ∀ o ∈ os, g o ∈ im.op o) {o : Operand} (ho : o ∈ os) :
    H.evalOp env' (g o) = H.evalOp (pullOps g env' os {}) o := by
  cases o with
  | var k =>
    show _ = (pullOps g env' os {})[k]?
    rw [pullOps_get]
    simp [ho]
  | imm b n =>
    have := hg _ ho
    simp only [Img.op, List.mem_singleton] at this
    rw [this]
    rfl

/-- The pulled-back environment binds less than the input's. -/
theorem pullOps_le {ids : Nat → Prop} {im : Img} {env' env : HEnv} (h : ImgRel ids im env' env)
    {g : Operand → Operand} {os : List Operand} (hg : ∀ o ∈ os, g o ∈ im.op o)
    (hids : ∀ o ∈ os, ∀ x ∈ o.ids, ids x) :
    ∀ (k : Nat) (v : H.Val), (pullOps g env' os {})[k]? = some v → env[k]? = some v := by
  intro k v hk
  rw [pullOps_get] at hk
  by_cases hm : Operand.var k ∈ os
  · simp only [hm, ↓reduceIte] at hk
    cases hv : H.evalOp env' (g (.var k)) with
    | none => simp [hv] at hk
    | some w =>
      rw [hv] at hk
      simp only [Option.some_or, Option.some.injEq] at hk
      subst hk
      exact evalOp_img h (hids _ hm) (hg _ hm) hv
  · simp [hm] at hk

/-- An output statement whose operands are images of the input statement's steps as the input statement. -/
theorem hstep_img {ids : Nat → Prop} {im : Img} {env' env : HEnv} (h : ImgRel ids im env' env)
    {cx : H.Ctx} {I : ExecutionEnv} {st : H.State} {s : HStmt} {g : Operand → Operand}
    (hg : ∀ o ∈ s.inst.ops, g o ∈ im.op o) (hids : ∀ o ∈ s.inst.ops, ∀ x ∈ o.ids, ids x)
    {r : SRes H.Val H.State H.Outcome} (hs : HStep cx I env' st (s.mapOps g) r) : HStep cx I env st s r :=
  hstep_mono (pullOps_le h hg hids) (hstep_mapOps (fun _ ho => evalOp_pullOps hg ho) hs)

/-- An output terminator whose operands are images of the input terminator's ends as the input terminator. -/
theorem stepTerm_img {ids : Nat → Prop} {im : Img} {env' env : HEnv} (h : ImgRel ids im env' env)
    {I : ExecutionEnv} {st : H.State} {t : HTerm} {g : Operand → Operand}
    (hg : ∀ o ∈ t.ops, g o ∈ im.op o) (hids : ∀ o ∈ t.ops, ∀ x ∈ o.ids, ids x)
    (hd : stuckT (H.stepTerm I env' st (t.mapOps g)) = false) :
    H.stepTerm I env st t = H.stepTerm I env' st (t.mapOps g) := by
  have he := stepTerm_mapOps I st g (e₁ := env') (e₂ := pullOps g env' t.ops {}) t
    (fun _ ho => evalOp_pullOps hg ho)
  rw [he] at hd ⊢
  exact stepTerm_mono (pullOps_le h hg hids) I st t hd

/-! ## Updates of the images -/

/-- Images that survive the output rebinding the names `rb` holds. -/
def keepBy (rb : Nat → Bool) (l : List Operand) : List Operand := l.filter fun y => match y with
  | .var m => !rb m
  | .imm _ _ => true

theorem mem_keepBy {rb : Nat → Bool} {l : List Operand} {y : Operand} :
    y ∈ keepBy rb l ↔ y ∈ l ∧ ∀ m, y = .var m → rb m = false := by
  cases y <;> simp [keepBy]

/-- Both functions bind the names `rb` holds, to the same values: each is its own image, and no other name keeps it as one. -/
def Img.same (im : Img) (rb : Nat → Bool) : Img := fun k => if rb k then [.var k] else keepBy rb (im k)

/-- The output alone binds the names `rb` holds: no name keeps them as images. -/
def Img.drop (im : Img) (rb : Nat → Bool) : Img := fun k => keepBy rb (im k)

/-- `k`'s images are `l`. -/
def Img.set (im : Img) (k : Nat) (l : List Operand) : Img := fun j => if j = k then l else im j

/-- Each name of a list with its images, set in order. -/
def Img.setMany (im : Img) : List (Nat × List Operand) → Img
  | [] => im
  | (k, l) :: rest => (im.set k l).setMany rest

/-- Images that survive keep their values. -/
theorem evalOp_keepBy {rb : Nat → Bool} {env' env₁' : HEnv} (hk : ∀ m, rb m = false → env₁'[m]? = env'[m]?)
    {y : Operand} (hy : ∀ m, y = .var m → rb m = false) : H.evalOp env₁' y = H.evalOp env' y := by
  cases y with
  | var m => exact hk m (hy m rfl)
  | imm => rfl

/-- Both bind the names `rb` holds, to the same values. -/
theorem ImgRel.same {ids : Nat → Prop} {im : Img} {env' env env₁' env₁ : HEnv} (h : ImgRel ids im env' env)
    {rb : Nat → Bool} (hsame : ∀ k, rb k = true → env₁'[k]? = env₁[k]?)
    (hout : ∀ m, rb m = false → env₁'[m]? = env'[m]?) (hin : ∀ m, rb m = false → env₁[m]? = env[m]?) :
    ImgRel ids (im.same rb) env₁' env₁ := by
  intro k hk y hy v hv
  simp only [Img.same] at hy
  by_cases hkd : rb k = true
  · simp only [hkd, ↓reduceIte, List.mem_singleton] at hy
    subst hy
    rw [← hsame k hkd]
    exact hv
  · simp only [hkd, Bool.false_eq_true, ↓reduceIte, mem_keepBy] at hy
    rw [hin k (by simpa using hkd)]
    rw [evalOp_keepBy hout hy.2] at hv
    exact h k hk y hy.1 v hv

/-- The output alone binds the names `rb` holds. -/
theorem ImgRel.drop {ids : Nat → Prop} {im : Img} {env' env env₁' : HEnv} (h : ImgRel ids im env' env)
    {rb : Nat → Bool} (hout : ∀ m, rb m = false → env₁'[m]? = env'[m]?) :
    ImgRel ids (im.drop rb) env₁' env := by
  intro k hk y hy v hv
  simp only [Img.drop, mem_keepBy] at hy
  rw [evalOp_keepBy hout hy.2] at hv
  exact h k hk y hy.1 v hv

/-- The input alone binds `k` to `v`, which each of `l` holds in the output. -/
theorem ImgRel.set {ids : Nat → Prop} {im : Img} {env' env : HEnv} (h : ImgRel ids im env' env) {k : Nat}
    {l : List Operand} {v : H.Val} (hl : ∀ y ∈ l, ∀ w, H.evalOp env' y = some w → w = v) :
    ImgRel ids (im.set k l) env' (env.insert k v) := by
  intro j hj y hy w hw
  simp only [Img.set] at hy
  rw [insert_get]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte] at hy ⊢
    rw [hl y hy w hw]
  · simp only [hjk, ↓reduceIte] at hy
    rw [ite_eq_right (Ne.symm hjk)]
    exact h j hj y hy w hw

/-- The input alone binds the names of `ps` to their values (in order, a later binding of a name winning), where the images of
    each name hold its value in the output. -/
theorem ImgRel.setMany {ids : Nat → Prop} {env' : HEnv} :
    ∀ {im : Img} {env : HEnv} (ps : List ((Nat × List Operand) × H.Val)), ImgRel ids im env' env →
      (∀ p ∈ ps, ∀ y ∈ p.1.2, ∀ w, H.evalOp env' y = some w → w = p.2) →
      ImgRel ids (im.setMany (ps.map (·.1))) env' (ps.foldl (fun e p => e.insert p.1.1 p.2) env)
  | _, _, [], h, _ => h
  | _, _, ((_, _), _) :: ps, h, hps =>
    ImgRel.setMany ps (h.set (hps _ (List.mem_cons_self ..)))
      (fun p hp => hps p (List.mem_cons_of_mem _ hp))

/-! ## Entering a block -/

/-- The images, on entering a block, of a name whose images before were `base`: those the output does not rebind, and the output
    phis (`outs`: each phi's value and its entry) whose entries are among `base`. -/
def enterImgs (outs : List (Nat × Operand)) (base : List Operand) : List Operand :=
  keepBy (fun m => (outs.map (·.1)).contains m) base ++
    (outs.filter fun p => opIn p.2 base).map fun p => .var p.1

/-- The images after entering a block: an input phi's (`ins`: each phi's value and entry) are its entry's, another name's its
    own, each through `enterImgs`. -/
def Img.enter (im : Img) (ins outs : List (Nat × Operand)) : Img := fun k =>
  enterImgs outs (match ins.lookup k with
    | some o => im.op o
    | none => im k)

theorem lookup_none_of_not_mem {β : Type} :
    ∀ (l : List (Nat × β)) (k : Nat), (∀ p ∈ l, p.1 ≠ k) → l.lookup k = none
  | [], _, _ => rfl
  | (j, b) :: l, k, h => by
    have hj : (k == j) = false := by simpa using (h (j, b) (List.mem_cons_self ..)).symm
    simp only [List.lookup_cons, hj]
    exact lookup_none_of_not_mem l k fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem lookup_of_mem_nodup {β : Type} :
    ∀ {l : List (Nat × β)} {a : Nat} {b : β}, (l.map (·.1)).Nodup → (a, b) ∈ l → l.lookup a = some b
  | [], _, _, _, h => by cases h
  | (j, c) :: l, a, b, hnd, h => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h with he | hm
    · cases he; simp
    · have hja : (a == j) = false := by
        simp only [beq_eq_false_iff_ne]
        intro haj
        exact hnd.1 ⟨(a, b), hm, haj⟩
      simp only [List.lookup_cons, hja]
      exact lookup_of_mem_nodup hnd.2 hm

theorem mem_of_lookup {β : Type} :
    ∀ {l : List (Nat × β)} {a : Nat} {b : β}, l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (j, c) :: l, a, b, h => by
    simp only [List.lookup_cons] at h
    by_cases haj : a = j
    · subst haj
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · have hb : (a == j) = false := by simpa using haj
      simp only [hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- Both enter a block: the input binds its phis `ins` (each phi's value and its entry), each to its entry's value in `env`;
    the output binds its phis `outs`, each to its entry's value in `env'` (`hin`, `hout`: what entering gives, each phi's value
    named once).  The images after are `Img.enter`'s. -/
theorem ImgRel.enter {ids : Nat → Prop} {im : Img} {env' env env₁' env₁ : HEnv} (h : ImgRel ids im env' env)
    {ins outs : List (Nat × Operand)} (hins : ∀ p ∈ ins, ∀ x ∈ p.2.ids, ids x) (hond : (outs.map (·.1)).Nodup)
    (hin : ∀ k, env₁[k]? = match ins.lookup k with
      | some o => H.evalOp env o
      | none => env[k]?)
    (hout : ∀ k, env₁'[k]? = match outs.lookup k with
      | some o => H.evalOp env' o
      | none => env'[k]?) :
    ImgRel ids (im.enter ins outs) env₁' env₁ := by
  intro k hk y hy v hv
  simp only [Img.enter] at hy
  have hbase : ∀ y ∈ (match ins.lookup k with
      | some o => im.op o
      | none => im k), ∀ w, H.evalOp env' y = some w → env₁[k]? = some w := by
    intro y hy w hw
    rw [hin k]
    cases hl : ins.lookup k with
    | some o =>
      rw [hl] at hy
      exact evalOp_img h (hins _ (mem_of_lookup hl)) hy hw
    | none =>
      rw [hl] at hy
      exact h k hk y hy w hw
  simp only [enterImgs, List.mem_append, mem_keepBy, List.mem_map, List.mem_filter, opIn_iff] at hy
  rcases hy with ⟨hy, hr⟩ | ⟨q, ⟨hq, hqb⟩, rfl⟩
  · have hv' : H.evalOp env' y = some v := by
      rw [← evalOp_keepBy (rb := fun m => (outs.map (·.1)).contains m) (fun m hm => by
        have hm' : m ∉ outs.map (·.1) := by simpa using hm
        rw [hout m, lookup_none_of_not_mem outs m (fun p hp hpm => hm' (List.mem_map.mpr ⟨p, hp, hpm⟩))]) hr]
      exact hv
    exact hbase y hy v hv'
  · have hv' : H.evalOp env' q.2 = some v := by
      have : H.evalOp env₁' (.var q.1) = env₁'[q.1]? := rfl
      rw [this, hout q.1, lookup_of_mem_nodup hond hq] at hv
      exact hv
    exact hbase q.2 hqb v hv'

/-! ## The finite forms: a list, a map -/

/-- The images of the names a list holds; another name is its own image. -/
abbrev Corr := List (Nat × List Operand)

def Corr.img (c : Corr) : Img := fun k => (c.lookup k).getD [.var k]

/-- The images of the names a map holds; another name is its own image. -/
def Img.ofMap (m : Steps.NatMap (List Operand)) : Img := fun k => (m.find? k).getD [.var k]

theorem Img.ofMap_ofList (c : Corr) : Img.ofMap (Steps.NatMap.ofList c) = c.img := by
  funext k
  simp [Img.ofMap, Corr.img, Steps.NatMap.find?_ofList]

/-- The names of a list, each once (the first time), by a map of those seen. -/
def dedupAux : Steps.NatMap Unit → List Nat → List Nat
  | _, [] => []
  | seen, k :: ks => if (seen.find? k).isSome then dedupAux seen ks else k :: dedupAux (seen.insert k ()) ks

def dedup (ks : List Nat) : List Nat := dedupAux .empty ks

theorem mem_dedupAux : ∀ (seen : Steps.NatMap Unit) (ks : List Nat) (k : Nat),
    k ∈ dedupAux seen ks ↔ k ∈ ks ∧ (seen.find? k).isSome = false
  | _, [], _ => by simp [dedupAux]
  | seen, j :: ks, k => by
    unfold dedupAux
    by_cases hj : (seen.find? j).isSome = true
    · simp only [hj, ↓reduceIte, mem_dedupAux seen ks k, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · rw [hj] at h2; cases h2
        · exact ⟨h1, h2⟩
    · simp only [hj, Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedupAux _ ks k,
        Steps.NatMap.find?_insert]
      by_cases hkj : k = j
      · subst hkj; simp_all
      · simp [hkj]

theorem mem_dedup {ks : List Nat} {k : Nat} : k ∈ dedup ks ↔ k ∈ ks := by
  simp [dedup, mem_dedupAux, Steps.NatMap.find?]

/-- The list of the images of the names `ks` (each once). -/
def Corr.ofImg (ks : List Nat) (im : Img) : Corr := (dedup ks).map fun k => (k, im k)

theorem lookup_map_keys {β : Type} (F : Nat → β) :
    ∀ (ks : List Nat) (k : Nat), (ks.map fun j => (j, F j)).lookup k = if k ∈ ks then some (F k) else none
  | [], _ => rfl
  | j :: ks, k => by
    simp only [List.map_cons, List.lookup_cons, List.mem_cons]
    by_cases hjk : k = j
    · subst hjk; simp
    · have : (k == j) = false := by simpa using hjk
      simp only [this, hjk, false_or]
      exact lookup_map_keys F ks k

/-- Listing the names `ks` keeps the images of each name an image function gives itself unless it is among `ks`. -/
theorem Corr.img_ofImg {ks : List Nat} {im : Img} (hdef : ∀ k, k ∉ ks → im k = [.var k]) (k : Nat) :
    (Corr.ofImg ks im).img k = im k := by
  unfold Corr.ofImg Corr.img
  rw [lookup_map_keys]
  by_cases hk : k ∈ ks
  · simp [mem_dedup.mpr hk]
  · simp [mt mem_dedup.mp hk, hdef k hk]

/-! ## Entering a block of H -/

/-- A block's phis, each with its entry from `p`. -/
def phiIns (phis : List Phi) (p : Nat) : List (Nat × Operand) :=
  phis.filterMap fun φ => (Steps.inc φ p).map fun o => (φ.dst, o)

theorem foldl_insert_lookup :
    ∀ (l : List (Nat × H.Val)) (e : HEnv) (k : Nat), (l.map (·.1)).Nodup →
      (l.foldl (fun e p => e.insert p.1 p.2) e)[k]? = (l.lookup k).or e[k]?
  | [], _, _, _ => by simp
  | (j, v) :: l, e, k, hnd => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.foldl_cons]
    rw [foldl_insert_lookup l _ k hnd.2, insert_get, List.lookup_cons]
    by_cases hjk : j = k
    · subst hjk
      have : l.lookup j = none := lookup_none_of_not_mem l j fun p hp hpj => hnd.1 ⟨p, hp, hpj⟩
      simp [this]
    · have hb : (k == j) = false := by simpa using Ne.symm hjk
      simp [hb, hjk]

/-- What entering a block from `p` binds: each phi's value (named once) is its entry's from `p`, read in the environment
    before; every other name keeps its value. -/
theorem enter_get {cx : H.Ctx} {I : ExecutionEnv} {env env₁ : HEnv} {p : Nat} {b : HBlock}
    (he : (HLang cx I).enter env (some p) b = some env₁) (hnd : (b.phis.map (·.dst)).Nodup) (k : Nat) :
    env₁[k]? = match (phiIns b.phis p).lookup k with
      | some o => H.evalOp env o
      | none => env[k]? := by
  rw [← enter_eq, enter_phiVals] at he
  cases hv : phiVals env (some p) b.phis with
  | none => rw [hv] at he; cases he
  | some vals =>
    rw [hv] at he
    simp only [Option.bind_some] at he
    unfold H.bindVals at he
    split at he
    · next hc =>
      cases he
      simp only [Bool.and_eq_true, beq_iff_eq, List.length_map] at hc
      -- the bindings as a list of names and values
      have key : ∀ (phis : List Phi) (vals : List H.Val), phiVals env (some p) phis = some vals →
          (phis.map (·.dst)).Nodup → ∀ (e : HEnv),
          ((phis.map fun phi => (phi.dst, phi.ty)).zip vals).foldl (fun env (d, v) => env.insert d.1 v) e =
            ((phis.map (·.dst)).zip vals).foldl (fun e p => e.insert p.1 p.2) e ∧
          (((phis.map (·.dst)).zip vals).map (·.1)).Nodup ∧
          (∀ k, (((phis.map (·.dst)).zip vals).lookup k) = ((phiIns phis p).lookup k).bind (H.evalOp env)) ∧
          ∀ k o, (phiIns phis p).lookup k = some o → (H.evalOp env o).isSome := by
        intro phis
        induction phis with
        | nil => intro vals hv _ e; simp [phiVals] at hv; subst hv; simp [phiIns]
        | cons φ phis ih =>
          intro vals hv hnd e
          simp only [phiVals, List.mapM_cons] at hv
          cases h1 : phiVal env (some p) φ with
          | none => rw [h1] at hv; simp at hv
          | some v =>
            cases h2 : phis.mapM (phiVal env (some p)) with
            | none => rw [h1, h2] at hv; simp at hv
            | some vs =>
              rw [h1, h2] at hv
              simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hv
              subst hv
              simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
              have ih' := ih vs h2 hnd.2
              refine ⟨?_, ?_, fun k => ?_, fun k o' hk => ?_⟩
              · simp only [List.map_cons, List.zip_cons_cons, List.foldl_cons]
                exact (ih' _).1
              · simp only [List.map_cons, List.zip_cons_cons, List.nodup_cons, List.mem_map]
                refine ⟨fun ⟨q, hq, hqe⟩ => hnd.1 ?_, (ih' e).2.1⟩
                have := (List.of_mem_zip hq).1
                rw [hqe] at this
                obtain ⟨ψ, hψ, hψe⟩ := List.mem_map.mp this
                exact ⟨ψ, hψ, hψe⟩
              · obtain ⟨o, ho, hov⟩ : ∃ o, Steps.inc φ p = some o ∧ H.evalOp env o = some v := by
                  simp only [phiVal, Option.bind_eq_bind, Option.bind_some] at h1
                  cases hf : φ.incoming.find? (·.2 == p) with
                  | none => rw [hf] at h1; simp at h1
                  | some q =>
                    rw [hf] at h1
                    exact ⟨q.1, by simp [Steps.inc, hf], h1⟩
                simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, phiIns, List.filterMap_cons, ho,
                  Option.map_some]
                by_cases hk : k = φ.dst
                · subst hk; simp [hov]
                · have hb : (k == φ.dst) = false := by simpa using hk
                  simp only [hb]
                  exact (ih' e).2.2.1 k
              · obtain ⟨o, ho, hov⟩ : ∃ o, Steps.inc φ p = some o ∧ H.evalOp env o = some v := by
                  simp only [phiVal, Option.bind_eq_bind, Option.bind_some] at h1
                  cases hf : φ.incoming.find? (·.2 == p) with
                  | none => rw [hf] at h1; simp at h1
                  | some q =>
                    rw [hf] at h1
                    exact ⟨q.1, by simp [Steps.inc, hf], h1⟩
                simp only [phiIns, List.filterMap_cons, ho, Option.map_some, List.lookup_cons] at hk
                by_cases hkd : k = φ.dst
                · subst hkd
                  simp only [beq_self_eq_true, Option.some.injEq] at hk
                  subst hk
                  simp [hov]
                · have hb : (k == φ.dst) = false := by simpa using hkd
                  simp only [hb] at hk
                  exact (ih' e).2.2.2 k o' hk
      obtain ⟨hfold, hnd', hlook, hsome⟩ := key b.phis vals hv hnd env
      rw [hfold, foldl_insert_lookup _ env k hnd', hlook k]
      cases hl : (phiIns b.phis p).lookup k with
      | none => rfl
      | some o =>
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsome k o hl)
        simp [hw]
    · cases he

/-! ## The instructions a copy may be -/

/-- The instructions a copy may be: the integer operations (`evm_udiv`, `evm_umod`, `evm_signextend` among the binary ones),
    comparisons, `is_zero`, `not`, `neg`, the overflow-reporting operations, casts, the hash of words, aggregates' `agg.make`
    and constant-index `extract_value`, enums' `enum.tag` and `enum.is_variant`, objects' `obj.proj` and `obj.index`, and
    `const.ref`.  Each gives values in the same state or is stuck (`stepInst_pureCopy`). -/
def pureCopy : HInst → Bool
  | .base (.bin ..) | .base (.cmp ..) | .base (.isZero _) | .base (.not _) | .base (.neg _) | .base (.ovf ..)
  | .base (.cast ..) | .base (.keccakWords _) => true
  | .aggMake .. | .extractConst .. | .enumTag _ | .enumIsVariant .. | .objProj .. | .objIndex .. | .constRef .. => true
  | _ => false

theorem stepInst_pureCopy {cx : H.Ctx} {I : ExecutionEnv} {e : HEnv} {st : H.State} {i : HInst}
    (h : pureCopy i = true) : (∃ vs, H.stepInst cx I e st i = .ok vs st) ∨ ∃ w, H.stepInst cx I e st i = .stuck w := by
  cases i with
  | base i =>
    cases i <;> simp only [pureCopy, Bool.false_eq_true] at h <;> simp only [H.stepInst] <;>
      (repeat' split) <;> simp
  | _ =>
    simp only [pureCopy, Bool.false_eq_true] at h
    all_goals (simp only [H.stepInst]; (repeat' split) <;> simp)

/-- A copy is `AddFresh.Pure`: no call, and every step of it gives values and keeps the state. -/
theorem pure_of_pureCopy {cx : H.Ctx} {I : ExecutionEnv} {s : HStmt} (h : pureCopy s.inst = true) :
    AddFresh.Pure cx I s := by
  refine ⟨fun g as hc => by rw [hc] at h; simp [pureCopy] at h, ?_⟩
  intro e st r hs
  cases hs with
  | ok hi =>
    rcases stepInst_pureCopy (cx := cx) (I := I) (e := e) (st := st) h with ⟨vs, hv⟩ | ⟨w, hw⟩
    · rw [hv] at hi; cases hi; exact ⟨_, rfl⟩
    · rw [hw] at hi; cases hi
  | exit hi =>
    rcases stepInst_pureCopy (cx := cx) (I := I) (e := e) (st := st) h with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> rw [hv] at hi <;>
      cases hi
  | ub hi =>
    rcases stepInst_pureCopy (cx := cx) (I := I) (e := e) (st := st) h with ⟨vs, hv⟩ | ⟨w, hv⟩ <;> rw [hv] at hi <;>
      cases hi
  | alloca hs' => rw [hs'] at h; simp [pureCopy] at h
  | objAlloc hs' => rw [hs'] at h; simp [pureCopy] at h
  | malloc hs' => rw [hs'] at h; simp [pureCopy] at h
  | exhausted hs' => rw [hs'] at h; simp [pureCopy] at h

end Fe.Sonatina.Cfg.Hop
