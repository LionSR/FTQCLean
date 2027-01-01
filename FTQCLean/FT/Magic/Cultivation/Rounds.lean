/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.NoisyInput

/-!
# Checks whose cat is verified in rounds

A check of `FTQCLean.FT.Magic.Cultivation.Circuit` measures the parities of pairs of cat qubits.
Here the parities come in rounds, each the edges of a graph that is connected on the qubits of the
measured operator, for example a path. If a check has more rounds than faults, some round has no
fault. That round leaves values of the cat qubits that are equal on all of the support, whatever the
earlier faults did to the cat, and the faults after it are charged to qubits. So every slice of the
data stays of the form `O ψ` with `O` supported on the charged qubits.

This is the checked cat measurement of Lemma 23 of arXiv:2611.24852 (Shor's method), in the
circuit model of `FT/Gadget/Cat/VerifiedCat`: every location of the check, each gate and each
measurement, may suffer an arbitrary operator on its qubits. The paper asks for `θ` rounds when at
most `θ` faults occur in the gadget; here more rounds than faults are asked, and the graph of a
round need only be connected.

With `d` rounds in every check, a sequence of checks keeps the full distance `d` of any
stabilizer code (`VerifiedCat.rounds_distance`). Unlike `VerifiedCat.full_distance`, this needs no
hypothesis on the number of logical qubits and no parities between all pairs of qubits in a
generator: a path through the support, `|supp| - 1` parities per round, is enough.

## Main definitions

* `VerifiedCat.RunW`: a run whose faults are counted and charged to qubits.
* `VerifiedCat.Check.HasRounds`: the main part of a check is rounds of parities and then the
  coupling.

## Main statements

* `VerifiedCat.Check.slice_mem_reach_rounds`: one check with more rounds than faults.
* `VerifiedCat.rounds_distance`: a sequence of such checks keeps the distance.
-/

open Matrix

namespace VerifiedCat

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]

/-! ### Runs with counted and charged faults -/

/-- `RunW c W l s K`: the run `K` of the locations `l` has `s` faults, all charged to `W`. -/
inductive RunW (c : Check ι E) (W : Finset ι) :
    List (Loc ι E) → ℕ → Matrix (Site ι E → F2) (Site ι E → F2) ℂ → Prop
  | nil : RunW c W [] 0 1
  | ok {l s K} (ℓ : Loc ι E) : RunW c W l s K → RunW c W (ℓ :: l) s (K * c.op ℓ)
  | fault {l s K} (ℓ : Loc ι E) (A : Matrix (Site ι E → F2) (Site ι E → F2) ℂ) :
      charge c ℓ ∈ W → A.IsSupportedOn (X := fun _ : Site ι E => F2) (c.support ℓ) →
        RunW c W l s K → RunW c W (ℓ :: l) (s + 1) (K * A)

variable {c : Check ι E} {W : Finset ι}

theorem RunW.mono {W' : Finset ι} (hW : W ⊆ W') {l : List (Loc ι E)} {s : ℕ}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (h : RunW c W l s K) : RunW c W' l s K := by
  induction h with
  | nil => exact .nil
  | ok ℓ _ ih => exact .ok ℓ ih
  | fault ℓ A hℓ hA _ ih => exact .fault ℓ A (hW hℓ) hA ih

theorem RunW.toRunOn {l : List (Loc ι E)} {s : ℕ}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (h : RunW c W l s K) : RunOn c W l K := by
  induction h with
  | nil => exact .nil
  | ok ℓ _ ih => exact .ok ℓ ih
  | fault ℓ A hℓ hA _ ih => exact .fault ℓ A hℓ hA ih

/-- The faults of a run are charged to at most as many qubits as there are faults. -/
theorem Check.Run.exists_runW {l : List (Loc ι E)} {s : ℕ}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (h : c.Run l s K) :
    ∃ W : Finset ι, W.card ≤ s ∧ RunW c W l s K := by
  induction h with
  | nil => exact ⟨∅, le_rfl, .nil⟩
  | ok ℓ _ ih =>
    obtain ⟨W, hW, hl⟩ := ih
    exact ⟨W, hW, .ok ℓ hl⟩
  | fault ℓ A hA _ ih =>
    obtain ⟨W, hW, hl⟩ := ih
    exact ⟨insert (charge c ℓ) W, (Finset.card_insert_le _ _).trans (by omega),
      .fault ℓ A (Finset.mem_insert_self _ _) hA (hl.mono (Finset.subset_insert _ _))⟩

theorem RunW.exists_append {l l' : List (Loc ι E)} {s : ℕ}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (h : RunW c W (l ++ l') s K) :
    ∃ s₁ s₂ K₁ K₂, RunW c W l s₁ K₁ ∧ RunW c W l' s₂ K₂ ∧ s = s₁ + s₂ ∧ K = K₂ * K₁ := by
  induction l generalizing s K with
  | nil => exact ⟨0, s, 1, K, .nil, h, (zero_add s).symm, (Matrix.mul_one K).symm⟩
  | cons ℓ l ih =>
    cases h with
    | ok _ h =>
      obtain ⟨s₁, s₂, K₁, K₂, h1, h2, rfl, rfl⟩ := ih h
      exact ⟨s₁, s₂, _, _, .ok ℓ h1, h2, rfl, Matrix.mul_assoc _ _ _⟩
    | fault _ A hℓ hA h =>
      obtain ⟨s₁, s₂, K₁, K₂, h1, h2, rfl, rfl⟩ := ih h
      exact ⟨s₁ + 1, s₂, _, _, .fault ℓ A hℓ hA h1, h2, by omega, Matrix.mul_assoc _ _ _⟩

theorem RunW.eq_ideal {l : List (Loc ι E)} {s : ℕ}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (h : RunW c W l s K) (hs : s = 0) :
    K = c.ideal l := by
  induction h with
  | nil => rfl
  | ok ℓ _ ih => rw [ih hs, Check.ideal]
  | fault => exact absurd hs (Nat.succ_ne_zero _)

theorem RunOn.ideal (l : List (Loc ι E)) : RunOn c W l (c.ideal l) := by
  induction l with
  | nil => exact .nil
  | cons ℓ l ih => exact .ok ℓ ih

/-- Locations off the ancilla `e` keep it in `|0⟩`. -/
theorem RunW.anc_eq_zero {l : List (Loc ι E)} {s : ℕ}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (hK : RunW c W l s K) {e : E}
    (hl : ∀ ℓ ∈ l, anc e ∉ c.support ℓ) {Φ : (Site ι E → F2) → ℂ}
    (h : ∀ m, slice Φ m ≠ 0 → m (Sum.inr e) = 0) :
    ∀ m, slice (K *ᵥ Φ) m ≠ 0 → m (Sum.inr e) = 0 := by
  have key : ∀ {T : Finset (Site ι E)} {A : Matrix (Site ι E → F2) (Site ι E → F2) ℂ}
      {Φ : (Site ι E → F2) → ℂ}, anc e ∉ T →
      A.IsSupportedOn (X := fun _ : Site ι E => F2) T →
      (∀ m, slice Φ m ≠ 0 → m (Sum.inr e) = 0) →
      ∀ m, slice (A *ᵥ Φ) m ≠ 0 → m (Sum.inr e) = 0 := by
    intro T A Φ hT hA hΦ m hm
    by_contra hne
    refine hm ?_
    rw [slice_mulVec]
    refine Finset.sum_eq_zero fun m' _ => ?_
    by_cases hm' : slice Φ m' = 0
    · rw [hm', Matrix.mulVec_zero]
    · rw [block_eq_zero hA hT (fun h => hne (h.trans (hΦ m' hm'))), Matrix.zero_mulVec]
  induction hK generalizing Φ with
  | nil => rwa [Matrix.one_mulVec]
  | ok ℓ _ ih =>
    rw [← Matrix.mulVec_mulVec]
    exact ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h'))
      (key (hl ℓ List.mem_cons_self) (c.isSupportedOn_op ℓ) h)
  | fault ℓ A _ hA _ ih =>
    rw [← Matrix.mulVec_mulVec]
    exact ih (fun ℓ' h' => hl ℓ' (List.mem_cons_of_mem _ h')) (key (hl ℓ List.mem_cons_self) hA h)

/-! ### A round without faults -/

/-- A parity without faults: the ancilla is prepared, receives the two values and is kept with
outcome `0`. -/
theorem slice_ideal_verifyLocs (e : E) (Φ : (Site ι E → F2) → ℂ) (m : ι ⊕ E → F2) :
    slice (c.ideal (verifyLocs e) *ᵥ Φ) m = if m (Sum.inr e) = 0 then
      slice Φ (Function.update m (Sum.inr e)
        (m (Sum.inl (c.ends e).2) + m (Sum.inl (c.ends e).1))) else 0 := by
  have hver : ∀ (Ψ : (Site ι E → F2) → ℂ) (m : ι ⊕ E → F2),
      slice (c.op (.verify e) *ᵥ Ψ) m = if m (Sum.inr e) = 0 then slice Ψ m else 0 := by
    intro Ψ m
    rw [Check.op, slice_single_other, Finset.sum_eq_single 0]
    · by_cases hm : m (Sum.inr e) = 0
      · have : Function.update m (Sum.inr e) 0 = m := by
          rw [← hm, Function.update_eq_self]
        simp [projZero, hm, this]
      · simp [projZero, hm]
    · intro b _ hb
      simp [projZero, hb]
    · simp
  have hcopy : ∀ (b : Bool) (Ψ : (Site ι E → F2) → ℂ) (m : ι ⊕ E → F2),
      slice (c.op (.copy e b) *ᵥ Ψ) m = slice Ψ (Function.update m (Sum.inr e)
        (m (Sum.inr e) + m (Sum.inl (c.endpt e b)))) :=
    fun b Ψ m => slice_cnot_other _ _ Ψ m
  have hidle : c.op (.idle (anc e)) = 1 := rfl
  simp only [verifyLocs, Check.ideal, Matrix.one_mul, ← Matrix.mulVec_mulVec, hidle,
    Matrix.one_mulVec]
  rw [hver]
  by_cases h0 : m (Sum.inr e) = 0
  · simp only [h0, ↓reduceIte]
    rw [hcopy, hcopy]
    congr 1
    funext j
    by_cases hj : j = Sum.inr e
    · subst hj
      simp [h0, Check.endpt]
    · simp [Function.update_of_ne hj]
  · simp only [h0, ↓reduceIte]

/-- **A round without faults.** If the ancillas of the parities `es` are in `|0⟩`, the round keeps
only values of the cat qubits that are equal on every parity, and changes nothing but these
ancillas. -/
theorem slice_ideal_round (es : List E) (hes : es.Nodup) {Φ : (Site ι E → F2) → ℂ}
    (h0 : ∀ m, slice Φ m ≠ 0 → ∀ e ∈ es, m (Sum.inr e) = 0) :
    ∀ m, slice (c.ideal (es.flatMap verifyLocs) *ᵥ Φ) m ≠ 0 →
      (∀ e ∈ es, m (Sum.inl (c.ends e).1) = m (Sum.inl (c.ends e).2)) ∧
        ∃ m', slice Φ m' ≠ 0 ∧ ∀ j, (∀ e ∈ es, j ≠ Sum.inr e) → m' j = m j := by
  induction es generalizing Φ with
  | nil =>
    intro m hm
    simp only [List.flatMap_nil, Check.ideal, Matrix.one_mulVec] at hm
    exact ⟨by simp, m, hm, fun _ _ => rfl⟩
  | cons e es ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.1 hes
    intro m hm
    rw [List.flatMap_cons, Check.ideal_append, ← Matrix.mulVec_mulVec] at hm
    set Φ₁ := c.ideal (verifyLocs e) *ᵥ Φ
    have hΦ₁ : ∀ m, slice Φ₁ m ≠ 0 → m (Sum.inr e) = 0 ∧
        slice Φ (Function.update m (Sum.inr e)
          (m (Sum.inl (c.ends e).2) + m (Sum.inl (c.ends e).1))) ≠ 0 := by
      intro m hm
      rw [slice_ideal_verifyLocs] at hm
      by_cases h : m (Sum.inr e) = 0
      · exact ⟨h, by simpa [h] using hm⟩
      · simp [h] at hm
    have h0' : ∀ m, slice Φ₁ m ≠ 0 → ∀ e' ∈ es, m (Sum.inr e') = 0 := by
      intro m hm e' he'
      have := h0 _ (hΦ₁ m hm).2 e' (List.mem_cons_of_mem _ he')
      rwa [Function.update_of_ne (fun h => hne (by rw [Sum.inr.inj h] at he'; exact he'))] at this
    obtain ⟨heq, m₁, hm₁, hagree⟩ := ih hnd h0' m hm
    obtain ⟨he0, hΦ⟩ := hΦ₁ m₁ hm₁
    have h2 := h0 _ hΦ e List.mem_cons_self
    rw [Function.update_self] at h2
    have hu : m₁ (Sum.inl (c.ends e).1) = m (Sum.inl (c.ends e).1) :=
      hagree _ fun _ _ => Sum.inl_ne_inr
    have hv : m₁ (Sum.inl (c.ends e).2) = m (Sum.inl (c.ends e).2) :=
      hagree _ fun _ _ => Sum.inl_ne_inr
    refine ⟨fun e' he' => ?_, _, hΦ, fun j hj => ?_⟩
    · rcases List.mem_cons.1 he' with rfl | he'
      · rw [← hu, ← hv]
        exact (CharTwo.add_eq_zero.1 h2).symm
      · exact heq e' he'
    · rw [Function.update_of_ne (hj e List.mem_cons_self)]
      exact hagree j fun e' he' => hj e' (List.mem_cons_of_mem _ he')

/-! ### Checks with rounds -/

/-- The locations of a round of parities. -/
def roundLocs (es : List E) : List (Loc ι E) := es.flatMap verifyLocs

/-- The main part of the check `c` is the rounds `rs` of parities and then the coupling `cpl`. Each
round is connected on the support of the measured operator, and the growth does not touch the
ancillas. -/
structure Check.HasRounds (c : Check ι E) (rs : List (List E)) (cpl : List (Loc ι E)) : Prop where
  main_eq : c.main = (rs.map roundLocs).flatten ++ cpl
  nodup : rs.flatten.Nodup
  cpl_mem : ∀ ℓ ∈ cpl, ∃ q, ℓ = .opening q ∨ ℓ = .couple q ∨ ℓ = .closing q
  prep_anc : ∀ ℓ ∈ c.prep, ∀ e, anc e ∉ c.support ℓ
  conn : ∀ r ∈ rs, ∀ x : ι → F2, (∀ e ∈ r, x (c.ends e).1 = x (c.ends e).2) →
    ∃ β, ∀ q ∈ c.supp, x q = β

omit [Fintype ι] [Fintype E] [DecidableEq E] in
theorem filter_onData_roundLocs (q : ι) (es : List E) :
    (roundLocs es : List (Loc ι E)).filter (Loc.onData q) = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [roundLocs, List.flatMap_cons, List.filter_append, ← roundLocs, ih]
    simp [verifyLocs, Loc.onData]

omit [Fintype ι] [Fintype E] [DecidableEq E] in
theorem filter_onData_rounds (q : ι) (rs : List (List E)) :
    ((rs.map roundLocs).flatten : List (Loc ι E)).filter (Loc.onData q) = [] := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons, List.flatten_cons, List.filter_append, ih,
      filter_onData_roundLocs]; rfl

omit [Fintype ι] [Fintype E] [DecidableEq ι] [DecidableEq E] in
theorem isMain_of_mem_roundLocs {es : List E} {ℓ : Loc ι E} (h : ℓ ∈ roundLocs es) : IsMain ℓ := by
  obtain ⟨e, -, h⟩ := List.mem_flatMap.1 h
  simp only [verifyLocs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inl ⟨e, false, rfl⟩)
  · exact Or.inr (Or.inl ⟨e, true, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e, rfl⟩))

omit [Fintype ι] [Fintype E] in
theorem noData_of_mem_roundLocs {es : List E} {ℓ : Loc ι E} (h : ℓ ∈ roundLocs es) :
    (∃ r, ℓ = .idle r) ∨ ∀ q, data q ∉ c.support ℓ := by
  obtain ⟨e, -, h⟩ := List.mem_flatMap.1 h
  simp only [verifyLocs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨_, rfl⟩
  all_goals exact Or.inr fun q => by simp [Check.support, Check.endpt]

omit [Fintype ι] [Fintype E] in
theorem anc_notMem_roundLocs {es : List E} {e : E} (he : e ∉ es) {ℓ : Loc ι E}
    (h : ℓ ∈ roundLocs es) : anc e ∉ c.support ℓ := by
  obtain ⟨e', he', h⟩ := List.mem_flatMap.1 h
  have hne : e ≠ e' := fun h => he (h ▸ he')
  simp only [verifyLocs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> simp [Check.support, hne]

/-- The data vector stays in the form `O ψ` after the coupling, when the cat qubits have values
`x₀` constant on the support and the faults are charged to `W`. -/
theorem reach_after {C : Finset ι} (hCW : Disjoint C W) {l : List (Loc ι E)} {s : ℕ}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (hK : RunW c W l s K)
    (hl : ∀ ℓ ∈ l, IsMain ℓ)
    (hdata : ∀ q, l.filter (Loc.onData q) =
      if q ∈ c.supp then [.opening q, .couple q, .closing q] else [])
    {ψ : (ι → F2) → ℂ} {z : ℂ} (hψ : c.measured *ᵥ ψ = z • ψ) {Φ : (Site ι E → F2) → ℂ}
    (hΦ : ∀ m, slice Φ m ∈ reach Cᶜ ψ)
    (hconst : ∀ m, slice Φ m ≠ 0 → ∃ β, ∀ q ∈ c.supp, m (Sum.inl q) = β) :
    ∀ m, slice (K *ᵥ Φ) m ∈ reach Cᶜ ψ := by
  -- decompose according to the values of the other qubits
  let R : (ι ⊕ E → F2) → (Site ι E → F2) → ℂ := fun m₀ σ =>
    if (fun j => σ (Sum.inr j)) = m₀ then Φ σ else 0
  have hR : ∀ m₀ m, slice (R m₀) m = if m = m₀ then slice Φ m else 0 := by
    intro m₀ m
    funext d
    by_cases h : m = m₀
    · subst h
      simp [slice, R]
    · simp [slice, R, h]
  have hsum : Φ = ∑ m₀, R m₀ := by
    funext σ
    rw [Finset.sum_apply]
    simp [R]
  intro m
  rw [hsum, Matrix.mulVec_sum]
  have hslice : slice (∑ m₀, K *ᵥ R m₀) m = ∑ m₀, slice (K *ᵥ R m₀) m := by
    funext d
    simp [slice, Finset.sum_apply]
  rw [hslice]
  refine Submodule.sum_mem _ fun m₀ _ => ?_
  by_cases h0 : slice Φ m₀ = 0
  · have : R m₀ = 0 := by
      funext σ
      simp only [R, Pi.zero_apply]
      split_ifs with h
      · have := congrFun h0 (fun q => σ (Sum.inl q))
        simp only [slice, Pi.zero_apply] at this
        rw [← this]
        congr 1
        funext j
        rcases j with q | j
        · rfl
        · exact (congrFun h j)
      · rfl
    rw [this, Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  obtain ⟨β, hβ⟩ := hconst m₀ h0
  set x₀ : ι → F2 := fun q => m₀ (Sum.inl q)
  have hinv : Inv C W c.ends x₀ ψ (fun _ => 1) (fun e => some (m₀ (Sum.inr e))) (R m₀) := by
    have hne : ∀ m, slice (R m₀) m ≠ 0 → m = m₀ := by
      intro m hm
      rw [hR] at hm
      by_contra h
      simp [h] at hm
    refine ⟨fun m => ?_, fun m hm q _ => by rw [hne m hm], fun m hm e _ _ => by rw [hne m hm]⟩
    have : prodOn C (fun _ => (1 : Matrix F2 F2 ℂ)) = 1 := by
      simp only [prodOn, ite_self]
      exact piKron_one
    rw [this, Matrix.one_mulVec, hR]
    split_ifs
    · exact hΦ m
    · exact Submodule.zero_mem _
  have hfin := hK.toRunOn.inv c hCW hl hinv
  have hg : ∀ q, l.foldl (siteStep c x₀ q) 1 =
      if q ∈ c.supp then c.U q * xpow (x₀ q) * (c.U q)ᴴ else 1 := by
    intro q
    rw [foldl_filter_of_forall _ _ ?_ l, hdata q]
    · split_ifs
      · simp [siteStep, Matrix.mul_assoc]
      · rfl
    · intro M ℓ hℓ
      cases ℓ <;> simp_all [siteStep, Loc.onData]
  simp only [hg] at hfin
  have hmem := hfin.mem m
  have hprod : prodOn C (fun q => if q ∈ c.supp then c.U q * xpow (x₀ q) * (c.U q)ᴴ else 1) =
      prodOn C (fun q => if β = 1 then c.factor q else 1) := by
    rw [prodOn, prodOn]
    congr 1
    funext q
    by_cases hq : q ∈ C
    · rw [ite_eq_left hq, ite_eq_left hq, Check.factor]
      by_cases hs : q ∈ c.supp
      · rw [ite_eq_left hs, ite_eq_left hs]
        change c.U q * xpow (m₀ (Sum.inl q)) * (c.U q)ᴴ = _
        rw [hβ q hs]
        rcases F2.eq_zero_or_eq_one β with rfl | rfl
        · simp [xpow_zero, c.unitary q]
        · simp
      · simp [hs]
    · simp [hq]
  rw [hprod] at hmem
  obtain ⟨O, hO, hOv⟩ := hmem
  rw [hOv]
  refine mulVec_mem_reach hO ?_
  rcases F2.eq_zero_or_eq_one β with rfl | rfl
  · have : prodOn C (fun q => if (0 : F2) = 1 then c.factor q else 1) = 1 := by
      simp only [prodOn, zero_ne_one, ↓reduceIte, ite_self]
      exact piKron_one
    rw [this, Matrix.one_mulVec]
    exact self_mem_reach _ _
  · have : prodOn C (fun q => if (1 : F2) = 1 then c.factor q else 1) =
        prodOn Cᶜ c.factor * c.measured := by
      rw [prodOn, prodOn, Check.measured, piKron_mul]
      congr 1
      funext q
      by_cases hq : q ∈ C
      · simp [hq]
      · simp [hq, c.factor_mul_self q]
    rw [this, ← Matrix.mulVec_mulVec, hψ, Matrix.mulVec_smul]
    exact Submodule.smul_mem _ _ (mulVec_mem_reach
      (Matrix.isSupportedOn_piKron_ite (X := fun _ : ι => F2) Cᶜ c.factor) (self_mem_reach _ _))

/-- **Some round has no fault.** The rounds `rs` and then the coupling `cpl`, with fewer faults than
rounds, keep the data in the form `O ψ` with `O` on `Cᶜ`, if the ancillas of the rounds start in
`|0⟩`. -/
theorem reach_rounds {C : Finset ι} (hCW : Disjoint C W) {cpl : List (Loc ι E)}
    (hcpl : ∀ ℓ ∈ cpl, IsMain ℓ)
    (hdata : ∀ q, cpl.filter (Loc.onData q) =
      if q ∈ c.supp then [.opening q, .couple q, .closing q] else [])
    {ψ : (ι → F2) → ℂ} {z : ℂ} (hψ : c.measured *ᵥ ψ = z • ψ) :
    ∀ rs : List (List E), rs.flatten.Nodup → (∀ r ∈ rs, ∀ x : ι → F2,
      (∀ e ∈ r, x (c.ends e).1 = x (c.ends e).2) → ∃ β, ∀ q ∈ c.supp, x q = β) →
    ∀ {s : ℕ} {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} {Φ : (Site ι E → F2) → ℂ},
      RunW c W ((rs.map roundLocs).flatten ++ cpl) s K → s < rs.length →
      (∀ m, slice Φ m ∈ reach Cᶜ ψ) →
      (∀ m, slice Φ m ≠ 0 → ∀ e ∈ rs.flatten, m (Sum.inr e) = 0) →
      ∀ m, slice (K *ᵥ Φ) m ∈ reach Cᶜ ψ
  | [], _, _, _, _, _, _, hs, _, _ => absurd hs (Nat.not_lt_zero _)
  | r :: rs, hnd, hconn, s, K, Φ, hK, hs, hΦ, h0 => by
    rw [List.map_cons, List.flatten_cons, List.append_assoc] at hK
    obtain ⟨s₁, s₂, K₁, K₂, h1, h2, rfl, rfl⟩ := hK.exists_append
    rw [List.flatten_cons] at hnd h0
    have hnd' := (List.nodup_append.1 hnd)
    have hpost_main : ∀ ℓ ∈ (rs.map roundLocs).flatten ++ cpl, IsMain ℓ := by
      intro ℓ hℓ
      rcases List.mem_append.1 hℓ with hℓ | hℓ
      · obtain ⟨l, hl, hℓ⟩ := List.mem_flatten.1 hℓ
        obtain ⟨r', -, rfl⟩ := List.mem_map.1 hl
        exact isMain_of_mem_roundLocs hℓ
      · exact hcpl ℓ hℓ
    -- the data after the first round
    have hΦ₁ : ∀ m, slice (K₁ *ᵥ Φ) m ∈ reach Cᶜ ψ :=
      RunOn.slice_mem_reach c hCW h1.toRunOn (fun ℓ hℓ => noData_of_mem_roundLocs hℓ) hΦ
    rw [← Matrix.mulVec_mulVec]
    by_cases hs₁ : s₁ = 0
    · -- the first round has no fault
      have hK₁ := h1.eq_ideal hs₁
      subst hK₁
      have hround := slice_ideal_round (c := c) r hnd'.1
        (fun m hm e he => h0 m hm e (List.mem_append_left _ he))
      refine reach_after hCW h2 hpost_main (fun q => ?_) hψ hΦ₁ fun m hm => ?_
      · rw [List.filter_append, filter_onData_rounds, hdata q, List.nil_append]
      · exact hconn r List.mem_cons_self _ (hround m hm).1
    · -- some later round has no fault
      have hrest : ∀ m, slice (c.ideal [] *ᵥ (K₁ *ᵥ Φ)) m ≠ 0 →
          ∀ e ∈ rs.flatten, m (Sum.inr e) = 0 := by
        intro m hm e he
        rw [Check.ideal, Matrix.one_mulVec] at hm
        exact h1.anc_eq_zero (fun ℓ hℓ => anc_notMem_roundLocs (fun her =>
          hnd'.2.2 e her e he rfl) hℓ) (fun m hm => h0 m hm e
            (List.mem_append_right _ he)) m hm
      have := reach_rounds hCW hcpl hdata hψ rs hnd'.2.1
        (fun r' hr' => hconn r' (List.mem_cons_of_mem _ hr')) h2 (by
          simp only [List.length_cons] at hs
          omega) hΦ₁ (fun m hm => hrest m (by rwa [Check.ideal, Matrix.one_mulVec]))
      exact this

omit [Fintype ι] [Fintype E] in
theorem Check.HasRounds.isMain_cpl {rs : List (List E)} {cpl : List (Loc ι E)}
    (hc : c.HasRounds rs cpl) : ∀ ℓ ∈ cpl, IsMain ℓ := by
  intro ℓ hℓ
  obtain ⟨q, rfl | rfl | rfl⟩ := hc.cpl_mem ℓ hℓ
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, rfl⟩))))

/-- **One check with more rounds than faults.** Let the faults of a check be charged to `W`, with
fewer faults than rounds, and let `C` be disjoint from `W`. If `ψ` is an eigenvector of the measured
operator and the data enter the check as an operator on `Cᶜ` applied to `ψ`, they leave it in this
form, for all outcomes. -/
theorem Check.slice_mem_reach_rounds {rs : List (List E)} {cpl : List (Loc ι E)}
    (hc : c.HasRounds rs cpl) {C : Finset ι} (hCW : Disjoint C W) {s : ℕ}
    {K : Matrix (Site ι E → F2) (Site ι E → F2) ℂ} (hK : RunW c W c.circuit s K)
    (hs : s < rs.length) {ψ : (ι → F2) → ℂ} {z : ℂ} (hψ : c.measured *ᵥ ψ = z • ψ)
    {v : (ι → F2) → ℂ} (hv : v ∈ reach Cᶜ ψ) : ∀ m, slice (K *ᵥ input v) m ∈ reach Cᶜ ψ := by
  classical
  obtain ⟨s₁₂, s₃, K₁₂, K₃, hK₁₂, hK₃, rfl, rfl⟩ := RunW.exists_append (l := c.prep ++ c.main) hK
  obtain ⟨s₁, s₂, K₁, K₂, hK₁, hK₂, rfl, rfl⟩ := hK₁₂.exists_append
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  -- the readout
  refine RunOn.slice_mem_reach c hCW hK₃.toRunOn (fun ℓ hℓ => ?_) ?_
  · rcases c.readout_mem ℓ hℓ with h | ⟨q, rfl⟩
    · exact Or.inl h
    · exact Or.inr (by simp [Check.support])
  -- the growth
  have hin : ∀ m : ι ⊕ E → F2, slice (input v) m ∈ reach Cᶜ ψ := fun m => by
    rw [slice_input]
    split_ifs
    · exact hv
    · exact Submodule.zero_mem _
  have h1 := hK₁.toRunOn.slice_mem_reach c hCW (fun ℓ hℓ => by
    rcases c.prep_mem ℓ hℓ with h | ⟨q, rfl⟩ | ⟨p, q, rfl⟩
    · exact Or.inl h
    · exact Or.inr (by simp [Check.support])
    · exact Or.inr (by simp [Check.support])) hin
  have h2 : ∀ m, slice (K₁ *ᵥ input v) m ≠ 0 → ∀ e ∈ rs.flatten, m (Sum.inr e) = 0 :=
    fun m hm e _ => hK₁.anc_eq_zero (fun ℓ hℓ => hc.prep_anc ℓ hℓ e) (fun m hm => by
      rw [slice_input] at hm
      by_cases h : m = 0
      · rw [h]; rfl
      · simp [h] at hm) m hm
  -- the rounds and the coupling
  rw [hc.main_eq] at hK₂
  have hdata : ∀ q, cpl.filter (Loc.onData q) =
      if q ∈ c.supp then [.opening q, .couple q, .closing q] else [] := by
    intro q
    rw [← c.data_order q, hc.main_eq, List.filter_append, filter_onData_rounds, List.nil_append]
  exact reach_rounds hCW hc.isMain_cpl hdata hψ rs hc.nodup hc.conn hK₂ (by omega) h1 h2

/-- A check with at least `R` rounds of parities. -/
def AnyCheck.HasRoundsAtLeast {ι : Type} [DecidableEq ι] (c : AnyCheck ι) (R : ℕ) : Prop :=
  ∃ (rs : List (List c.E)) (cpl : List (Loc ι c.E)), c.check.HasRounds rs cpl ∧ R ≤ rs.length

/-- **Checks with `d` rounds keep the full distance.** Let `S` be any stabilizer code of distance at
least `d` and `ψ` a code state that is an eigenvector of the measured operators. A sequence of
checks, each with at least `d` rounds of parities connected on its support, run on `ψ` with fewer
than `d` faulty locations in all, leaves for every outcome a data state whose projection onto the
code is a multiple of `ψ`. -/
theorem rounds_distance {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {d : ℕ}
    (hd : S.DistGE d) {cs : List (AnyCheck ι)} (hcs : ∀ c ∈ cs, c.HasRoundsAtLeast d)
    {ψ w : (ι → F2) → ℂ} (hψ : ψ ∈ S.codeSpace)
    (heig : ∀ c ∈ cs, ∃ z : ℂ, c.check.measured *ᵥ ψ = z • ψ) {s : ℕ} (hs : s < d)
    (hrun : Rounds cs s ψ w) :
    ∃ z : ℂ, ∀ φ ∈ S.codeSpace, star φ ⬝ᵥ w = z * (star φ ⬝ᵥ ψ) := by
  have hW : ∀ {cs : List (AnyCheck ι)} {s : ℕ} {v w : (ι → F2) → ℂ}, Rounds cs s v w → s < d →
      (∀ c ∈ cs, c.HasRoundsAtLeast d) → (∀ c ∈ cs, ∃ z : ℂ, c.check.measured *ᵥ ψ = z • ψ) →
      ∃ W : Finset ι, W.card ≤ s ∧ ∀ W', W ⊆ W' → ∀ C : Finset ι, Disjoint C W' →
        v ∈ reach Cᶜ ψ → w ∈ reach Cᶜ ψ := by
    intro cs s v w hrun
    induction hrun with
    | nil v => exact fun _ _ _ => ⟨∅, le_rfl, fun _ _ _ _ h => h⟩
    | @cons c cs s s' K v w m hK _ ih =>
      intro hs hrd heig
      obtain ⟨W₁, hW₁, hK₁⟩ := hK.exists_runW
      obtain ⟨W₂, hW₂, h₂⟩ := ih (by omega) (fun c' h => hrd c' (List.mem_cons_of_mem _ h))
        fun c' h => heig c' (List.mem_cons_of_mem _ h)
      obtain ⟨z, hz⟩ := heig c List.mem_cons_self
      obtain ⟨rs, cpl, hc, hR⟩ := hrd c List.mem_cons_self
      refine ⟨W₁ ∪ W₂, (Finset.card_union_le _ _).trans (by omega), fun W' hW' C hCW hv => ?_⟩
      refine h₂ W' (Finset.union_subset_right hW') C hCW ?_
      exact c.check.slice_mem_reach_rounds hc hCW (hK₁.mono (Finset.union_subset_left hW'))
        (by omega) hz hv m
  obtain ⟨W, hWs, hW⟩ := hW hrun hs hcs heig
  have hw := hW W subset_rfl Wᶜ disjoint_compl_left (by
    rw [compl_compl]; exact self_mem_reach _ _)
  rw [compl_compl] at hw
  obtain ⟨O, hO, rfl⟩ := hw
  have hCe := StabCode.correctsErasure_of_card_lt hd (hWs.trans_lt hs)
  have hdet : QCode.Detects S.codeSpace (supportedOperators (fun _ : ι => F2) W) :=
    StabCode.detects_supportedOperators_codeSpace fun v hv hvD =>
      StabCode.correctsErasure_iff_symp.1 hCe
        ⟨hvD, Symp.mem_supported_iff.2 (Finset.coe_subset.2 hv)⟩
  obtain ⟨z, hz⟩ := hdet hO
  exact ⟨z, fun φ hφ => hz φ hφ ψ hψ⟩

end VerifiedCat
