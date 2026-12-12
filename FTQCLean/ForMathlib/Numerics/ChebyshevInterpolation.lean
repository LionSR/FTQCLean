/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.InterpolationError
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Interpolation at Chebyshev nodes

The Chebyshev nodes of order `m` are `xₖ = cos((2k+1)π / (2m))`, `k < m`, the roots of the
Chebyshev polynomial `Tₘ`.

* `T_eq_prod`: `Tₘ = 2^{m-1} ∏ₖ (X - xₖ)` for `m ≥ 1`;
* `abs_prod_le`: on `[-1, 1]`, the nodal polynomial satisfies `|∏ₖ (x - xₖ)| ≤ 2^{1-m}`;
* `chebyshev_interpolation_error`: if `f` is `C^{n+1}` with `|f^{(n+1)}| ≤ M` on `[-1, 1]`
  and `p` interpolates `f` at the `n + 1` Chebyshev nodes, then
  `|f(x) - p(x)| ≤ M / ((n+1)! 2ⁿ)` on `[-1, 1]`.

Mathlib's `sumNodes_le_sumNodes_T` and related lemmas show that `2^{1-m} Tₘ` has the least
sup-norm among monic polynomials, so these nodes minimise the worst-case nodal factor.
-/

open Set Finset Polynomial Polynomial.Chebyshev Real

namespace ChebyshevInterpolation

/-- The Chebyshev nodes of order `m`. -/
noncomputable def nodes (m : ℕ) : Finset ℝ :=
  (range m).image fun k : ℕ => cos ((2 * k + 1) * π / (2 * m))

lemma roots_T (m : ℕ) : (T ℝ m).roots = (nodes m).val := roots_T_real m

lemma card_nodes (m : ℕ) : (nodes m).card = m := by
  rw [nodes, Finset.card_image_of_injOn ((range m).nodup_map_iff_injOn.mp (roots_T_real_nodup m)),
    card_range]

lemma nodes_mem (m : ℕ) {z : ℝ} (hz : z ∈ nodes m) : z ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨k, -, rfl⟩ := mem_image.1 hz
  exact ⟨neg_one_le_cos _, cos_le_one _⟩

/-- `Tₘ = 2^{m-1} ∏ (X - xₖ)`. -/
theorem T_eq_prod (m : ℕ) :
    T ℝ m = C (2 ^ (m - 1) : ℝ) * ∏ z ∈ nodes m, (X - C z) := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := T ℝ m)
    (by rw [roots_T, Finset.card_val, card_nodes, natDegree_T, Int.natAbs_natCast])
  rw [leadingCoeff_T, roots_T, Int.natAbs_natCast] at h
  rw [Finset.prod_eq_multiset_prod]
  exact h.symm

/-- The nodal polynomial at the Chebyshev nodes is small on `[-1, 1]`. -/
theorem abs_prod_le {m : ℕ} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |∏ z ∈ nodes m, (x - z)| ≤ 1 / 2 ^ (m - 1) := by
  have h := congrArg (eval x) (T_eq_prod m)
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X] at h
  have hT := abs_eval_T_real_le_one (m : ℤ) (abs_le.2 ⟨hx.1, hx.2⟩)
  rw [h, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (m - 1))] at hT
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Chebyshev interpolation error.** -/
theorem chebyshev_interpolation_error {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) {M : ℝ}
    (hM : ∀ ξ ∈ Icc (-1 : ℝ) 1, |iteratedDeriv (n + 1) f ξ| ≤ M) {x : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    |f x - (Lagrange.interpolate (nodes (n + 1)) id f).eval x| ≤
      M / ((n + 1).factorial * 2 ^ n) := by
  have h := InterpolationError.abs_interpolation_error_le hf (nodes (n + 1)) (card_nodes _)
    (fun z hz => nodes_mem _ hz) hM hx
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
  have hp := abs_prod_le (m := n + 1) hx
  rw [abs_prod] at hp
  simp only [Nat.add_sub_cancel] at hp
  calc |f x - (Lagrange.interpolate (nodes (n + 1)) id f).eval x|
      ≤ M / (n + 1).factorial * ∏ z ∈ nodes (n + 1), |x - z| := h
    _ ≤ M / (n + 1).factorial * (1 / 2 ^ n) :=
        mul_le_mul_of_nonneg_left hp (by positivity)
    _ = M / ((n + 1).factorial * 2 ^ n) := by field_simp

end ChebyshevInterpolation
