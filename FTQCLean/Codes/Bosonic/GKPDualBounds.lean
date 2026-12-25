/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPSingleMode
import FTQCLean.Codes.Bosonic.GKPTensor

/-!
# Lower bounds on the distance of GKP codes from short lattice vectors

Conrad, Eisert and Arzani (arXiv:2109.14645v3) bound the distance `Δ` of a GKP code from below by
short vectors of its stabilizer lattice. The successive minimum `λ_m(L)` is the least `r` such that
`L` contains `m` linearly independent vectors of length at most `r`. We state each bound for every
such `r`.

* Theorem 3, eq. (68): `Δ ≥ λ₁(L^⊥) ≥ 1/λ_{2n}(L)` (`GKP.one_le_mul_pnorm`,
  `GKP.distGE_of_linearIndependent`).
* Theorem 6, first lower bound: `Δ_⊗ ≥ Δ₁/λ_n(L₂)` for a tensor product of a code with at least two
  levels on one mode and a Euclidean lattice (`GKP.distGE_tensorLattice_left`).
* The second lower bound of Theorem 6 is false (`GKP.TensorExample.tensor_lower_bound_false`). The
  corrected bound is `Δ_⊗ ≥ λ₁(L₂*)/λ₂(L₁)` (`GKP.distGE_tensorLattice_right`). Here
  `λ₁(L₂*) = min(Δ₂, λ₁(L₂))` if `L₂` is integral and not its own dual.
-/

open Matrix

namespace GKP

variable {κ : Type*} [Fintype κ]

/-- A vector orthogonal to a basis is zero. -/
theorem eq_zero_of_dotProduct_eq_zero {m : Type*} [Fintype m] {v : m → m → ℝ}
    (hv : LinearIndependent ℝ v) {u : m → ℝ} (h : ∀ i, v i ⬝ᵥ u = 0) : u = 0 := by
  classical
  have hdet : (Matrix.of v).det ≠ 0 := by
    have : IsUnit (Matrix.of v) := Matrix.linearIndependent_row_iff_isUnit.1 hv
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet (funext h)

/-- The Cauchy–Schwarz inequality for the symplectic form. -/
theorem abs_form_le (x y : Symp κ ℝ) : |Symp.form x y| ≤ pnorm x * pnorm y := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (pnorm_nonneg _) (pnorm_nonneg _))
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (Symp.mk (Symp.z x) (-Symp.x x) : Symp κ ℝ) y
  have h1 : ∑ i, (Symp.mk (Symp.z x) (-Symp.x x) : Symp κ ℝ) i * y i = Symp.form x y := by
    rw [Symp.form_apply, Fintype.sum_sum_type]
    simp [dotProduct, sub_eq_add_neg, Finset.sum_neg_distrib]
  have h2 : ∑ i, (Symp.mk (Symp.z x) (-Symp.x x) : Symp κ ℝ) i ^ 2 = ∑ i, x i ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [add_comm]
  rwa [h1, h2, ← pnorm_sq, ← pnorm_sq, ← mul_pow] at h

/-- **Lower bound on the dual lattice** (arXiv:2109.14645v3, Theorem 3, eq. (68)):
`λ₁(L^⊥) ≥ 1/λ_{2n}(L)`. If `L` contains a basis of phase space of vectors of length at most `r`,
then every nonzero vector of `L^⊥` has length at least `1/r`. -/
theorem one_le_mul_pnorm {L : Submodule ℤ (Symp κ ℝ)} {v : κ ⊕ κ → Symp κ ℝ}
    (hv : LinearIndependent ℝ v) (hL : ∀ i, v i ∈ L) {r : ℝ} (hr : ∀ i, pnorm (v i) ≤ r)
    {y : Symp κ ℝ} (hy : y ∈ symplecticDual L) (h0 : y ≠ 0) : 1 ≤ r * pnorm y := by
  obtain ⟨i, hi⟩ : ∃ i, Symp.form (v i) y ≠ 0 := by
    by_contra! h
    have : (Symp.mk (-Symp.z y) (Symp.x y) : Symp κ ℝ) = 0 :=
      eq_zero_of_dotProduct_eq_zero hv fun i => by
        rw [← h i, Symp.form_apply, dotProduct, Fintype.sum_sum_type]
        simp [dotProduct, sub_eq_add_neg, Finset.sum_neg_distrib, add_comm]
    refine h0 (funext fun j => ?_)
    rcases j with j | j
    · simpa using congrFun this (Sum.inr j)
    · simpa using congrFun this (Sum.inl j)
  obtain ⟨k, hk⟩ := hy _ (hL i)
  have hk0 : k ≠ 0 := by rintro rfl; exact hi (by rw [hk, Int.cast_zero])
  have h1 : (1 : ℝ) ≤ |Symp.form (v i) y| := by
    rw [hk]; exact_mod_cast Int.one_le_abs hk0
  exact h1.trans ((abs_form_le _ _).trans (mul_le_mul_of_nonneg_right (hr i) (pnorm_nonneg _)))

/-- **Distance bound** (arXiv:2109.14645v3, Theorem 3, eq. (68)): `Δ ≥ 1/λ_{2n}(L)`. -/
theorem distGE_of_linearIndependent {L : Submodule ℤ (Symp κ ℝ)} {v : κ ⊕ κ → Symp κ ℝ}
    (hv : LinearIndependent ℝ v) (hL : ∀ i, v i ∈ L) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ i, pnorm (v i) ≤ r) : DistGE L (1 / r) := fun y hy hyL => by
  rw [div_le_iff₀' hr0]
  exact one_le_mul_pnorm hv hL hr hy fun h => hyL (h ▸ L.zero_mem)

/-! ### Contractions of a vector of the product -/

/-- The contraction of `ψ` with a vector of the second factor. -/
def contractRight (ψ : Symp κ ℝ) (d : κ → ℝ) : Symp Unit ℝ :=
  Symp.mk (fun _ => d ⬝ᵥ Symp.x ψ) (fun _ => d ⬝ᵥ Symp.z ψ)

/-- The contraction of `ψ` with a vector of the first factor, in the symplectic form. -/
def contractLeft (c : Symp Unit ℝ) (ψ : Symp κ ℝ) : κ → ℝ :=
  c (Sum.inr ()) • Symp.x ψ - c (Sum.inl ()) • Symp.z ψ

theorem form_contractRight (c : Symp Unit ℝ) (ψ : Symp κ ℝ) (d : κ → ℝ) :
    Symp.form c (contractRight ψ d) = Symp.form (tensor c d) ψ := by
  rw [Symp.form_apply, Symp.form_apply]
  simp [contractRight, tensor, dotProduct, Finset.mul_sum, mul_assoc]

theorem dotProduct_contractLeft (c : Symp Unit ℝ) (ψ : Symp κ ℝ) (d : κ → ℝ) :
    d ⬝ᵥ contractLeft c ψ = Symp.form (tensor c d) ψ := by
  rw [Symp.form_apply, contractLeft, dotProduct_sub, dotProduct_smul, dotProduct_smul]
  simp [tensor]

theorem pnorm_contractRight_sq_le (ψ : Symp κ ℝ) (d : κ → ℝ) :
    pnorm (contractRight ψ d) ^ 2 ≤ (d ⬝ᵥ d) * pnorm ψ ^ 2 := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (Symp.x ψ)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (Symp.z ψ)
  have h : pnorm (contractRight ψ d) ^ 2 = (d ⬝ᵥ Symp.x ψ) ^ 2 + (d ⬝ᵥ Symp.z ψ) ^ 2 := by
    rw [pnorm_sq]; simp [Fintype.sum_sum_type, contractRight]
  have hd : d ⬝ᵥ d = ∑ i, d i ^ 2 := by simp [dotProduct, sq]
  rw [h, hd, pnorm_sq, Fintype.sum_sum_type, mul_add]
  exact add_le_add h1 h2

theorem contractLeft_sq_le (c : Symp Unit ℝ) (ψ : Symp κ ℝ) :
    contractLeft c ψ ⬝ᵥ contractLeft c ψ ≤ pnorm c ^ 2 * pnorm ψ ^ 2 := by
  have h : pnorm c ^ 2 = c (Sum.inl ()) ^ 2 + c (Sum.inr ()) ^ 2 := by
    rw [pnorm_sq]; simp [Fintype.sum_sum_type]
  rw [h, pnorm_sq, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum, dotProduct]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [contractLeft, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Symp.x_apply, Symp.z_apply]
  nlinarith [sq_nonneg (c (Sum.inl ()) * ψ (Sum.inl j) + c (Sum.inr ()) * ψ (Sum.inr j))]

/-! ### Codes on one mode -/

theorem pnorm_smul (a : ℝ) (y : Symp κ ℝ) : pnorm (a • y) = |a| * pnorm y := by
  rw [pnorm, pnorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem pnorm_inv_pow_smul_le {a : ℝ} (ha : 1 ≤ |a|) (n : ℕ) (y : Symp κ ℝ) :
    pnorm (a⁻¹ ^ n • y) ≤ pnorm y := by
  rw [pnorm_smul, abs_pow, abs_inv]
  exact mul_le_of_le_one_left (pnorm_nonneg _)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha))

/-- For a code with at least two levels on one mode, the shortest nonzero vector of the dual
lattice is a nontrivial logical vector: `λ₁(L^⊥) = Δ`. -/
theorem le_pnorm_of_distGE (C : Code Unit) (hC : 2 ≤ C.numLevels) {δ : ℝ}
    (hδ : DistGE C.carrier δ) {y : Symp Unit ℝ} (hy : y ∈ symplecticDual C.carrier)
    (h0 : y ≠ 0) : δ ≤ pnorm y := by
  by_contra! hlt
  have hΔ := C.delta_ne_zero
  have hΔ1 : 1 ≤ |C.delta| := by
    rw [C.abs_delta]; exact_mod_cast (by omega : 1 ≤ C.numLevels)
  -- all quotients by powers of `delta` stay in the lattice
  have key : ∀ n : ℕ, (C.delta⁻¹ ^ n) • y ∈ C.carrier := by
    intro n
    have hdual : (C.delta⁻¹ ^ n) • y ∈ symplecticDual C.carrier := by
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [C.mem_symplecticDual_iff, smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hΔ,
          one_mul]
        by_contra hn
        refine absurd (hδ _ ih hn) (not_le.2 (lt_of_le_of_lt ?_ hlt))
        exact pnorm_inv_pow_smul_le hΔ1 n y
    by_contra hn
    refine absurd (hδ _ hdual hn) (not_le.2 (lt_of_le_of_lt ?_ hlt))
    exact pnorm_inv_pow_smul_le hΔ1 n y
  obtain ⟨j, hj⟩ : ∃ j, Symp.form (C.gen j) y ≠ 0 := by
    by_contra! h
    refine h0 ?_
    rw [C.toLattice.eq_sum_form_smul_dualGen y]
    exact Finset.sum_eq_zero fun j _ => by rw [h j, zero_smul]
  have hgen : C.gen j ∈ C.carrier := Submodule.subset_span ⟨j, rfl⟩
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ n ≤ |Symp.form (C.gen j) y| := by
    intro n
    obtain ⟨k, hk⟩ := C.form_mem_int hgen (key n)
    have hpn : C.delta⁻¹ ^ n ≠ 0 := pow_ne_zero _ (inv_ne_zero hΔ)
    have hk' : C.delta⁻¹ ^ n * Symp.form (C.gen j) y = k := by rw [← hk, map_smul, smul_eq_mul]
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [Int.cast_zero] at hk'
      exact (mul_ne_zero hpn hj) hk'
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h2 : Symp.form (C.gen j) y = C.delta ^ n * k := by
      rw [← hk', ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hΔ, one_pow, one_mul]
    have h3 : (2 : ℝ) ≤ |C.delta| := by rw [C.abs_delta]; exact_mod_cast hC
    rw [h2, abs_mul, abs_pow]
    calc (2 : ℝ) ^ n ≤ |C.delta| ^ n := pow_le_pow_left₀ (by norm_num) h3 n
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |Symp.form (C.gen j) y| (one_lt_two (α := ℝ))
  exact absurd (hpow n) (not_le.2 hn)

/-! ### Tensor products -/

theorem contractRight_mem {L₁ : Submodule ℤ (Symp Unit ℝ)} {L₂ : Submodule ℤ (κ → ℝ)}
    {ψ : Symp κ ℝ} (hψ : ψ ∈ symplecticDual (tensorLattice L₁ L₂)) {d : κ → ℝ} (hd : d ∈ L₂) :
    contractRight ψ d ∈ symplecticDual L₁ := fun c hc => by
  rw [form_contractRight]
  exact hψ _ (Submodule.subset_span ⟨c, hc, d, hd, rfl⟩)

theorem contractLeft_mem {L₁ : Submodule ℤ (Symp Unit ℝ)} {L₂ : Submodule ℤ (κ → ℝ)}
    {ψ : Symp κ ℝ} (hψ : ψ ∈ symplecticDual (tensorLattice L₁ L₂)) {c : Symp Unit ℝ}
    (hc : c ∈ L₁) : contractLeft c ψ ∈ euclideanDual L₂ := fun d hd => by
  rw [dotProduct_contractLeft]
  exact hψ _ (Submodule.subset_span ⟨c, hc, d, hd, rfl⟩)

/-- **First lower bound for tensor product codes** (arXiv:2109.14645v3, Theorem 6):
`Δ_⊗ ≥ Δ₁/λ_n(L₂)`, for a code `L₁` on one mode with at least two levels. The lattice `L₂` need
not be integral. The proof of the source takes the contraction of a logical vector with a short
vector of `L₂` for a nontrivial logical vector of `L₁`. It can lie in `L₁`; then `λ₁(L₁^⊥) = Δ₁`
gives the bound (`GKP.le_pnorm_of_distGE`). -/
theorem distGE_tensorLattice_left (C : Code Unit) (hC : 2 ≤ C.numLevels) {δ : ℝ}
    (hδ : DistGE C.carrier δ) {L₂ : Submodule ℤ (κ → ℝ)} {v : κ → κ → ℝ}
    (hv : LinearIndependent ℝ v) (hL : ∀ i, v i ∈ L₂) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ i, v i ⬝ᵥ v i ≤ r ^ 2) : DistGE (tensorLattice C.carrier L₂) (δ / r) := by
  intro ψ hψ hψL
  obtain ⟨i, hi⟩ : ∃ i, contractRight ψ (v i) ≠ 0 := by
    by_contra! h
    have hx := eq_zero_of_dotProduct_eq_zero hv (u := Symp.x ψ) fun i => by
      simpa [contractRight] using congrFun (h i) (Sum.inl ())
    have hz := eq_zero_of_dotProduct_eq_zero hv (u := Symp.z ψ) fun i => by
      simpa [contractRight] using congrFun (h i) (Sum.inr ())
    have h0 : ψ = 0 := by
      funext j
      rcases j with j | j
      · exact congrFun hx j
      · exact congrFun hz j
    exact hψL (h0 ▸ Submodule.zero_mem _)
  have h1 := le_pnorm_of_distGE C hC hδ (contractRight_mem hψ (hL i)) hi
  have h2 : pnorm (contractRight ψ (v i)) ≤ r * pnorm ψ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg hr0.le (pnorm_nonneg _))
    rw [mul_pow]
    exact (pnorm_contractRight_sq_le ψ (v i)).trans
      (mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _))
  rw [div_le_iff₀' hr0]
  exact h1.trans h2

/-- **Second lower bound for tensor product codes, corrected** (arXiv:2109.14645v3, Theorem 6):
`Δ_⊗ ≥ λ₁(L₂*)/λ₂(L₁)`. The source has `Δ₂`, the length of the shortest vector of `L₂* \ L₂`, in
place of `λ₁(L₂*)`, which is false (`GKP.TensorExample.tensor_lower_bound_false`). -/
theorem distGE_tensorLattice_right {L₁ : Submodule ℤ (Symp Unit ℝ)} {L₂ : Submodule ℤ (κ → ℝ)}
    {m : ℝ} (hm : ∀ y ∈ euclideanDual L₂, y ≠ 0 → m ^ 2 ≤ y ⬝ᵥ y)
    {v : Unit ⊕ Unit → Symp Unit ℝ} (hv : LinearIndependent ℝ v) (hL : ∀ i, v i ∈ L₁) {r : ℝ}
    (hr0 : 0 < r) (hr : ∀ i, pnorm (v i) ≤ r) : DistGE (tensorLattice L₁ L₂) (m / r) := by
  intro ψ hψ hψL
  obtain ⟨i, hi⟩ : ∃ i, contractLeft (v i) ψ ≠ 0 := by
    by_contra! h
    have h0 : ∀ j, (Sum.elim (fun _ => -ψ (Sum.inr j)) fun _ => ψ (Sum.inl j) :
        Unit ⊕ Unit → ℝ) = 0 := fun j => eq_zero_of_dotProduct_eq_zero hv fun i => by
      have := congrFun (h i) j
      simp only [contractLeft, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Symp.x_apply,
        Symp.z_apply, Pi.zero_apply] at this
      rw [dotProduct, Fintype.sum_sum_type]
      simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, Sum.elim_inl,
        Sum.elim_inr]
      linarith
    refine hψL ?_
    have : ψ = 0 := by
      funext j
      rcases j with j | j
      · simpa using congrFun (h0 j) (Sum.inr ())
      · simpa using congrFun (h0 j) (Sum.inl ())
    exact this ▸ Submodule.zero_mem _
  rw [div_le_iff₀' hr0]
  refine le_of_sq_le_sq ?_ (mul_nonneg hr0.le (pnorm_nonneg _))
  rw [mul_pow]
  refine (hm _ (contractLeft_mem hψ (hL i)) hi).trans ((contractLeft_sq_le _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pnorm_nonneg _) (hr i) 2) (sq_nonneg _)

end GKP
