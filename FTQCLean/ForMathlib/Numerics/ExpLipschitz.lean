/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.TrotterError

/-!
# Lipschitz bound for the exponential in a Banach algebra

Let `𝔸` be a complete normed `ℝ`-algebra.

* `norm_exp_sub_exp_le`: if `‖x‖, ‖y‖ ≤ M` then `‖exp x - exp y‖ ≤ e^M ‖x - y‖`.
* `norm_exp_sub_one_le`: `‖exp x - 1‖ ≤ e^{‖x‖} - 1`.

No commutativity is assumed. The proof sums the telescoping bound
`‖xⁿ - yⁿ‖ ≤ n M^{n-1} ‖x - y‖` (`TrotterError.norm_pow_sub_pow_le`) against the exponential
series; `∑ n M^{n-1}/n! = e^M`. For Hamiltonian simulation this is the statement that a
perturbation `δH` of a generator moves `exp (-i t H)` by at most `t ‖δH‖` times a growth factor.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997), §IX.3.
-/

open NormedSpace Finset

namespace ExpLipschitz

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- **Lipschitz bound**: `‖exp x - exp y‖ ≤ e^M ‖x - y‖` when `‖x‖, ‖y‖ ≤ M`. -/
theorem norm_exp_sub_exp_le {x y : 𝔸} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖exp x - exp y‖ ≤ Real.exp M * ‖x - y‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hx
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℝ) x).sub (exp_series_hasSum_exp' (𝕂 := ℝ) y)
  have h2 := (hasSum_nat_add_iff' 1).2 h1
  simp only [sum_range_one, pow_zero, sub_self, sub_zero] at h2
  have h3 := (TrotterError.hasSum_real M).mul_right ‖x - y‖
  refine h2.norm_le_of_bounded h3 fun m => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul]
  have ht := TrotterError.norm_pow_sub_pow_le hx hy m
  have hf : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [hf]
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  calc ((m + 1 : ℝ) * m.factorial)⁻¹ * ‖x ^ (m + 1) - y ^ (m + 1)‖
      ≤ ((m + 1 : ℝ) * m.factorial)⁻¹ * ((m + 1) * M ^ m * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = ((m.factorial : ℝ)⁻¹ • M ^ m) * ‖x - y‖ := by
        rw [smul_eq_mul]; field_simp

/-- `‖exp x - 1‖ ≤ e^{‖x‖} - 1`. -/
theorem norm_exp_sub_one_le (x : 𝔸) : ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  have h1 := (hasSum_nat_add_iff' 1).2 (exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have h2 := (hasSum_nat_add_iff' 1).2 (TrotterError.hasSum_real ‖x‖)
  simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul] at h1 h2
  exact h1.norm_le_of_bounded h2 fun n => TrotterError.norm_term_le x (n + 1)

end ExpLipschitz
