/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.TrotterError

/-!
# Taylor truncation and scaling-and-squaring for the exponential

Let `𝔸` be a complete normed `ℝ`-algebra and `T_m(x) = ∑_{k ≤ m} xᵏ / k!` the degree-`m` Taylor
polynomial of `exp`.

* `norm_exp_sub_taylor_le`: `‖exp x - T_m(x)‖ ≤ ‖x‖^{m+1} / (m+1)! · e^{‖x‖}`.
* `norm_taylor_le`: `‖T_m(x)‖ ≤ e^{‖x‖}`.
* `scaling_squaring`: for `N > 0`,
  `‖exp x - T_m(x/N)^N‖ ≤ ‖x‖^{m+1} e^{‖x‖} / ((m+1)! N^m)`.

So scaling by `N` and squaring back gains a factor `N^m` over the plain Taylor error.
This is the error analysis behind the scaling-and-squaring method for matrix exponentials
(with `N = 2^s`).

## References

* C. Moler and C. Van Loan, *Nineteen dubious ways to compute the exponential of a matrix,
  twenty-five years later*, SIAM Rev. 45 (2003).
* N. J. Higham, *Functions of Matrices*, SIAM (2008), §10.3.
-/

open NormedSpace Finset Nat

namespace ScalingSquaring

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- The degree-`m` Taylor polynomial of `exp`. -/
noncomputable def taylor (m : ℕ) (x : 𝔸) : 𝔸 := ∑ k ∈ range (m + 1), ((k ! : ℝ)⁻¹) • x ^ k

/-- Factorial comparison for the tail terms. -/
lemma tail_term_le {r : ℝ} (hr : 0 ≤ r) (m j : ℕ) :
    (((j + (m + 1)) ! : ℝ)⁻¹) • r ^ (j + (m + 1)) ≤
      r ^ (m + 1) / (m + 1) ! * (((j ! : ℝ)⁻¹) • r ^ j) := by
  have hd := Nat.le_of_dvd (factorial_pos _) (factorial_mul_factorial_dvd_factorial_add (m + 1) j)
  rw [add_comm (m + 1) j] at hd
  have hd' : ((m + 1) ! : ℝ) * j ! ≤ (j + (m + 1)) ! := by exact_mod_cast hd
  have h1 : (0 : ℝ) < (m + 1) ! := by exact_mod_cast factorial_pos _
  have h2 : (0 : ℝ) < j ! := by exact_mod_cast factorial_pos _
  rw [smul_eq_mul, smul_eq_mul, pow_add]
  rw [show r ^ (m + 1) / (m + 1) ! * ((j ! : ℝ)⁻¹ * r ^ j) =
    ((m + 1) ! * j ! : ℝ)⁻¹ * (r ^ j * r ^ (m + 1)) by field_simp]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hd') (by positivity)

/-- **Taylor truncation error**: `‖exp x - T_m(x)‖ ≤ ‖x‖^{m+1}/(m+1)! · e^{‖x‖}`. -/
theorem norm_exp_sub_taylor_le (m : ℕ) (x : 𝔸) :
    ‖exp x - taylor m x‖ ≤ ‖x‖ ^ (m + 1) / (m + 1) ! * Real.exp ‖x‖ := by
  have h1 := (hasSum_nat_add_iff' (m + 1)).2 (exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have h2 := (TrotterError.hasSum_real ‖x‖).mul_left (‖x‖ ^ (m + 1) / (m + 1) !)
  exact h1.norm_le_of_bounded h2 fun j =>
    (TrotterError.norm_term_le x _).trans (tail_term_le (norm_nonneg x) m j)

omit [CompleteSpace 𝔸] in
/-- `‖T_m(x)‖ ≤ e^{‖x‖}`. -/
theorem norm_taylor_le (m : ℕ) (x : 𝔸) : ‖taylor m x‖ ≤ Real.exp ‖x‖ := by
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun k _ => TrotterError.norm_term_le x k).trans ?_
  refine le_of_eq_of_le (sum_congr rfl fun k _ => ?_) (Real.sum_le_exp_of_nonneg (norm_nonneg x)
    (m + 1))
  rw [smul_eq_mul, div_eq_inv_mul]

/-- **Scaling and squaring**: `‖exp x - T_m(x/N)^N‖ ≤ ‖x‖^{m+1} e^{‖x‖} / ((m+1)! N^m)`. -/
theorem scaling_squaring (m : ℕ) (x : 𝔸) {N : ℕ} (hN : 0 < N) :
    ‖exp x - taylor m ((N : ℝ)⁻¹ • x) ^ N‖ ≤
      ‖x‖ ^ (m + 1) * Real.exp ‖x‖ / ((m + 1) ! * (N : ℝ) ^ m) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set y := (N : ℝ)⁻¹ • x
  have hy : ‖y‖ = ‖x‖ / N := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN')]; ring
  have hX : exp x = exp y ^ N := by
    let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← exp_nsmul]; congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN'.ne', one_smul]
  rw [hX]
  set M := Real.exp ‖y‖
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have htel := TrotterError.norm_pow_sub_pow_le (TrotterError.norm_exp_le y) (norm_taylor_le m y) k
  have hloc := norm_exp_sub_taylor_le m y
  have hMk : M ^ k * M = Real.exp ‖x‖ := by
    rw [← pow_succ, ← Real.exp_natCast_mul, hy]; congr 1; field_simp
  have hf : (0 : ℝ) < (m + 1) ! := by exact_mod_cast factorial_pos _
  calc ‖exp y ^ (k + 1) - taylor m y ^ (k + 1)‖
      ≤ (k + 1) * M ^ k * ‖exp y - taylor m y‖ := htel
    _ ≤ (k + 1) * M ^ k * (‖y‖ ^ (m + 1) / (m + 1) ! * M) := by gcongr
    _ = ((k + 1) * (‖x‖ / (k + 1 : ℕ)) ^ (m + 1)) / (m + 1) ! * (M ^ k * M) := by
        rw [hy]; ring
    _ = ‖x‖ ^ (m + 1) * Real.exp ‖x‖ / ((m + 1) ! * ((k + 1 : ℕ) : ℝ) ^ m) := by
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have e : ((k : ℝ) + 1) * (‖x‖ / ((k + 1 : ℕ) : ℝ)) ^ (m + 1) =
            ‖x‖ ^ (m + 1) / ((k : ℝ) + 1) ^ m := by
          push_cast; rw [div_pow, pow_succ ((k : ℝ) + 1) m]; field_simp
        rw [hMk, e]; push_cast; field_simp

end ScalingSquaring
