/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LaplacianSpectrum

/-!
# The Laplacian of the complement and the bound `μ₀ ≤ n`

Let `L_G` be the Laplacian of a simple graph `G` on `n` vertices.

* `form_add_compl`: `⟪L_G x, x⟫ + ⟪L_{Gᶜ} x, x⟫ = n ‖x‖² - (∑ᵢ xᵢ)²`; that is,
  `L_G + L_{Gᶜ} = n I - J` is the Laplacian of the complete graph.
* `form_le_card`: `⟪L_G x, x⟫ ≤ n ‖x‖² - (∑ᵢ xᵢ)² ≤ n ‖x‖²`.
* `eigenvalue_top_le_card`: the largest Laplacian eigenvalue satisfies `μ₀ ≤ n`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer (2012), §1.3.
-/

open RCLike Module Finset CourantFischer Matrix LaplacianSpectrum

namespace LaplacianComplement

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {n : ℕ} (hn : finrank ℝ (EuclideanSpace ℝ V) = n)
  (hL : (G.lapMatrix ℝ).toEuclideanLin.IsSymmetric)

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- `∑ᵢ ∑ⱼ (xᵢ - xⱼ)² = 2 (|V| ∑ xᵢ² - (∑ xᵢ)²)`. -/
lemma sum_sum_sq (x : V → ℝ) :
    ∑ i, ∑ j, (x i - x j) ^ 2 = 2 * (Fintype.card V * ∑ i, x i ^ 2 - (∑ i, x i) ^ 2) := by
  have h : ∀ i, ∑ j, (x i - x j) ^ 2 =
      Fintype.card V * x i ^ 2 - 2 * x i * ∑ j, x j + ∑ j, x j ^ 2 := fun i => by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
      mul_sum]
  simp only [h, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum,
    ← sum_mul]
  ring

/-- **Complement identity**: `⟪L_G x, x⟫ + ⟪L_{Gᶜ} x, x⟫ = |V| ‖x‖² - (∑ xᵢ)²`. -/
theorem form_add_compl (x : EuclideanSpace ℝ V) :
    inner ℝ ((G.lapMatrix ℝ).toEuclideanLin x) x +
        inner ℝ ((Gᶜ.lapMatrix ℝ).toEuclideanLin x) x =
      Fintype.card V * ‖x‖ ^ 2 - (∑ i, x i) ^ 2 := by
  rw [inner_eq, inner_eq, ← add_div, ← sum_add_distrib, LaplacianSpectrum.norm_sq]
  have h : ∀ i, (∑ j, if G.Adj i j then (x i - x j) ^ 2 else 0) +
      (∑ j, if Gᶜ.Adj i j then (x i - x j) ^ 2 else 0) = ∑ j, (x i - x j) ^ 2 := fun i => by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · by_cases ha : G.Adj i j <;> simp [ha, hij]
  simp only [h]
  rw [sum_sum_sq]
  ring

/-- `⟪L_G x, x⟫ ≤ |V| ‖x‖² - (∑ xᵢ)²`. -/
theorem form_le_card (x : EuclideanSpace ℝ V) :
    inner ℝ ((G.lapMatrix ℝ).toEuclideanLin x) x ≤
      Fintype.card V * ‖x‖ ^ 2 - (∑ i, x i) ^ 2 := by
  have h := form_add_compl G x
  have h0 : 0 ≤ inner ℝ ((Gᶜ.lapMatrix ℝ).toEuclideanLin x) x := by
    rw [inner_eq]
    refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_) (by norm_num)
    split_ifs <;> positivity
  linarith

include hL in
/-- **`μ₀ ≤ n`**: the largest Laplacian eigenvalue is at most the number of vertices. -/
theorem eigenvalue_top_le_card (hpos : 0 < n) : hL.eigenvalues hn ⟨0, hpos⟩ ≤ n := by
  have hcard : Fintype.card V = n := by rw [← hn, finrank_euclideanSpace]
  set u := hL.eigenvectorBasis hn ⟨0, hpos⟩
  have hu : ‖u‖ = 1 := (hL.eigenvectorBasis hn).orthonormal.1 _
  have h1 : inner ℝ ((G.lapMatrix ℝ).toEuclideanLin u) u = hL.eigenvalues hn ⟨0, hpos⟩ := by
    rw [hL.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    simp
  have h2 := form_le_card G u
  rw [h1, hu, hcard] at h2
  nlinarith [sq_nonneg (∑ i, u i)]

end LaplacianComplement
