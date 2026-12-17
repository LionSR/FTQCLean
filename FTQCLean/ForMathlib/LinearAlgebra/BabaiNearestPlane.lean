/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LLLBasis
import Mathlib.Algebra.Order.Round

/-!
# Babai's nearest-plane algorithm

Let `b₀, …, b_{n-1}` have Gram–Schmidt vectors `b*ⱼ`. For a target `t = ∑ τⱼ b*ⱼ` in their span,
Babai's nearest-plane algorithm processes `j = n-1, …, 0`, rounding the current `b*ⱼ`-coordinate
to the nearest integer `cⱼ` and subtracting `cⱼ bⱼ`; subtracting `bⱼ` does not disturb the
coordinates along `b*ₖ`, `k > j`.

* `norm_sq_sum_gs` : `‖∑ aⱼ b*ⱼ‖² = ∑ aⱼ² ‖b*ⱼ‖²`;
* `nearest_plane` : there are integers `cᵢ` with `t - ∑ cᵢ bᵢ = ∑ eⱼ b*ⱼ` and all `|eⱼ| ≤ 1/2`;
* `nearest_plane_dist` : hence some lattice vector `v` has `‖t - v‖² ≤ (1/4) ∑ⱼ ‖b*ⱼ‖²`.

## References

* L. Babai, *On Lovász' lattice reduction and the nearest lattice point problem*,
  Combinatorica 6 (1986).
-/

open InnerProductSpace Finset RealInnerProductSpace

namespace LLLReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℕ → E)

/-- `‖∑ aⱼ b*ⱼ‖² = ∑ aⱼ² ‖b*ⱼ‖²` by orthogonality. -/
theorem norm_sq_sum_gs (s : Finset ℕ) (a : ℕ → ℝ) :
    ‖∑ j ∈ s, a j • gs b j‖ ^ 2 = ∑ j ∈ s, a j ^ 2 * ‖gs b j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq]; ring
  · intro k _ hkj; rw [gramSchmidt_orthogonal ℝ b hkj, mul_zero]
  · intro h; exact absurd hj h

/-- **Babai's nearest plane**: a lattice vector whose difference with `t` has all
Gram–Schmidt coordinates in `[-1/2, 1/2]`. -/
theorem nearest_plane : ∀ (n : ℕ) (τ : ℕ → ℝ), ∃ (c : ℕ → ℤ) (e : ℕ → ℝ),
    (∀ j, |e j| ≤ 1 / 2) ∧
      ∑ j ∈ range n, τ j • gs b j - ∑ i ∈ range n, (c i : ℝ) • b i =
        ∑ j ∈ range n, e j • gs b j
  | 0, _ => ⟨0, 0, fun _ => by simp, by simp⟩
  | n + 1, τ => by
    set k : ℤ := round (τ n)
    obtain ⟨c', e', he', hrec⟩ := nearest_plane n (fun j => τ j - k * μ b n j)
    refine ⟨fun i => if i = n then k else c' i, fun j => if j = n then τ n - k else e' j,
      fun j => ?_, ?_⟩
    · by_cases hj : j = n
      · simp only [hj, ite_true]; exact abs_sub_round (τ n)
      · simp only [hj, ite_false]; exact he' j
    · have hbn : b n = gs b n + ∑ j ∈ range n, μ b n j • gs b j := by
        rw [b_eq b n, show (Iio n : Finset ℕ) = range n by ext; simp]
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      simp only [ite_true]
      have hc : ∑ i ∈ range n, ((if i = n then k else c' i : ℤ) : ℝ) • b i =
          ∑ i ∈ range n, (c' i : ℝ) • b i :=
        sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_lt (mem_range.1 hi))]
      have he : ∑ j ∈ range n, (if j = n then τ n - k else e' j) • gs b j =
          ∑ j ∈ range n, e' j • gs b j :=
        sum_congr rfl fun j hj => by rw [ite_eq_right (ne_of_lt (mem_range.1 hj))]
      rw [hc, he, ← hrec, hbn]
      simp only [sub_smul, sum_sub_distrib, smul_add, smul_sum, mul_smul]
      abel

/-- Every target in the span is within `(1/4) ∑ ‖b*ⱼ‖²` (squared) of the lattice. -/
theorem nearest_plane_dist (n : ℕ) (τ : ℕ → ℝ) : ∃ c : ℕ → ℤ,
    ‖∑ j ∈ range n, τ j • gs b j - ∑ i ∈ range n, (c i : ℝ) • b i‖ ^ 2 ≤
      1 / 4 * ∑ j ∈ range n, ‖gs b j‖ ^ 2 := by
  obtain ⟨c, e, he, h⟩ := nearest_plane b n τ
  refine ⟨c, ?_⟩
  rw [h, norm_sq_sum_gs, mul_sum]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have := sq_le_sq' (abs_le.1 (he j)).1 (abs_le.1 (he j)).2
  linarith

end LLLReduction
