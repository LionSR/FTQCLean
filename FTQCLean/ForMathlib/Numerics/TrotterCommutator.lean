/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.StrangSplitting

/-!
# Commutator scaling of the first-order Trotter error

Let `𝔸` be a complete normed `ℝ`-algebra and `A, B ∈ 𝔸` with `S = ‖A‖ + ‖B‖`.

* `local_eq`: `eᵃ eᵇ - e^{a+b} = ½ [a, b] + R` where `R` is a sum of third-order terms.
* `local_error`: for `s = ‖a‖ + ‖b‖ ≤ 1`,
  `‖eᵃ eᵇ - e^{a+b}‖ ≤ ½ ‖[a, b]‖ + 2 s³`.
* `trotter_error`: for `n ≥ S`, `n > 0`,
  `‖e^{A+B} - (e^{A/n} e^{B/n})ⁿ‖ ≤ e^S (‖[A, B]‖ / (2n) + 2 S³ / n²)`.

So the `1/n` part of the error is proportional to the commutator `[A, B] = AB - BA`; for
commuting (or nearly commuting) terms the error is `O(1/n²)`. This is the mechanism behind the
commutator-scaling bounds used to cost product-formula simulation of local Hamiltonians.

## References

* A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator
  scaling*, Phys. Rev. X 11 (2021).
-/

open NormedSpace StrangSplitting

namespace TrotterCommutator

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
lemma H_key (a b : 𝔸) : H a + H b - H (a + b) + a * b = (2 : ℝ)⁻¹ • (a * b - b * a) := by
  simp only [H, add_mul, mul_add, smul_add, smul_sub]
  match_scalars <;> norm_num

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- The exact second-order expansion of the two-term product formula. -/
lemma local_eq (a b : 𝔸) :
    exp a * exp b - exp (a + b) = (2 : ℝ)⁻¹ • (a * b - b * a) +
      ((exp a - 1 - a - H a) + (exp b - 1 - b - H b) - (exp (a + b) - 1 - (a + b) - H (a + b)) +
        (exp a - 1 - a) * (exp b - 1) + a * (exp b - 1 - b)) := by
  rw [← H_key]
  noncomm_ring

/-- **Local error with commutator**: `‖eᵃ eᵇ - e^{a+b}‖ ≤ ½ ‖[a, b]‖ + 2 s³` for
`s = ‖a‖ + ‖b‖ ≤ 1`. -/
theorem local_error {a b : 𝔸} (hs : ‖a‖ + ‖b‖ ≤ 1) :
    ‖exp a * exp b - exp (a + b)‖ ≤ ‖a * b - b * a‖ / 2 + 2 * (‖a‖ + ‖b‖) ^ 3 := by
  rw [local_eq]
  set ra := ‖a‖
  set rb := ‖b‖
  have ha0 : 0 ≤ ra := norm_nonneg a
  have hb0 : 0 ≤ rb := norm_nonneg b
  have ha1 : ra ≤ 1 := by linarith
  have hb1 : rb ≤ 1 := by linarith
  have hc : ‖a + b‖ ≤ ra + rb := norm_add_le a b
  have hc1 : ‖a + b‖ ≤ 1 := hc.trans hs
  have Va := norm_V_le ha1
  have Vb := norm_V_le hb1
  have Vc := norm_V_le hc1
  have Wa := TrotterError.norm_exp_sub_one_sub_le_sq ha1
  have Wb := TrotterError.norm_exp_sub_one_sub_le_sq hb1
  have Zb := norm_Z_le hb1
  have t1 : ‖(exp a - 1 - a) * (exp b - 1)‖ ≤ ra ^ 2 * (2 * rb) :=
    (norm_mul_le _ _).trans (mul_le_mul Wa Zb (norm_nonneg _) (by positivity))
  have t2 : ‖a * (exp b - 1 - b)‖ ≤ ra * rb ^ 2 :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left Wb ha0)
  have hcom : ‖(2 : ℝ)⁻¹ • (a * b - b * a)‖ = ‖a * b - b * a‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; ring
  have hcs : ‖a + b‖ ^ 3 ≤ (ra + rb) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hc 3
  have n0 := norm_add_le ((2 : ℝ)⁻¹ • (a * b - b * a))
    ((exp a - 1 - a - H a) + (exp b - 1 - b - H b) - (exp (a + b) - 1 - (a + b) - H (a + b)) +
      (exp a - 1 - a) * (exp b - 1) + a * (exp b - 1 - b))
  have n1 := norm_add_le ((exp a - 1 - a - H a) + (exp b - 1 - b - H b) -
      (exp (a + b) - 1 - (a + b) - H (a + b)) + (exp a - 1 - a) * (exp b - 1))
    (a * (exp b - 1 - b))
  have n2 := norm_add_le ((exp a - 1 - a - H a) + (exp b - 1 - b - H b) -
      (exp (a + b) - 1 - (a + b) - H (a + b))) ((exp a - 1 - a) * (exp b - 1))
  have n3 := norm_sub_le ((exp a - 1 - a - H a) + (exp b - 1 - b - H b))
    (exp (a + b) - 1 - (a + b) - H (a + b))
  have n4 := norm_add_le (exp a - 1 - a - H a) (exp b - 1 - b - H b)
  rw [hcom] at n0
  nlinarith [mul_nonneg ha0 hb0, mul_nonneg (mul_nonneg ha0 hb0) ha0,
    mul_nonneg (mul_nonneg ha0 hb0) hb0]

/-- **Commutator-scaling Trotter error**: for `n ≥ S = ‖A‖ + ‖B‖`, `n > 0`,
`‖e^{A+B} - (e^{A/n} e^{B/n})ⁿ‖ ≤ e^S (‖[A, B]‖ / (2n) + 2 S³ / n²)`. -/
theorem trotter_error (A B : 𝔸) {n : ℕ} (hn : 0 < n) (hS : ‖A‖ + ‖B‖ ≤ n) :
    ‖exp (A + B) - (exp ((n : ℝ)⁻¹ • A) * exp ((n : ℝ)⁻¹ • B)) ^ n‖ ≤
      Real.exp (‖A‖ + ‖B‖) *
        (‖A * B - B * A‖ / (2 * n) + 2 * (‖A‖ + ‖B‖) ^ 3 / (n : ℝ) ^ 2) := by
  set S := ‖A‖ + ‖B‖
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set a := (n : ℝ)⁻¹ • A
  set b := (n : ℝ)⁻¹ • B
  have hna : ‖a‖ = ‖A‖ / n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn')]; ring
  have hnb : ‖b‖ = ‖B‖ / n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn')]; ring
  have hs : ‖a‖ + ‖b‖ = S / n := by rw [hna, hnb]; ring
  have hs1 : ‖a‖ + ‖b‖ ≤ 1 := by rw [hs, div_le_one hn']; exact hS
  have hcomm : ‖a * b - b * a‖ = ‖A * B - B * A‖ / (n : ℝ) ^ 2 := by
    simp only [a, b, smul_mul_smul_comm, ← smul_sub]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hX : exp (A + B) = exp (a + b) ^ n := by
    let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← exp_nsmul]; congr 1
    rw [← smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul]
  rw [hX]
  set M := Real.exp (S / n)
  have hXM : ‖exp (a + b)‖ ≤ M :=
    (TrotterError.norm_exp_le _).trans (Real.exp_le_exp.2 ((norm_add_le a b).trans hs.le))
  have hYM : ‖exp a * exp b‖ ≤ M := by
    refine (norm_mul_le _ _).trans ?_
    rw [show M = Real.exp ‖a‖ * Real.exp ‖b‖ by rw [← Real.exp_add, hs]]
    exact mul_le_mul (TrotterError.norm_exp_le a) (TrotterError.norm_exp_le b) (norm_nonneg _)
      (Real.exp_pos _).le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have htel := TrotterError.norm_pow_sub_pow_le hXM hYM m
  rw [norm_sub_rev (exp (a + b))] at htel
  have hloc := local_error hs1
  rw [hcomm, hs] at hloc
  have hS0 : 0 ≤ S := by positivity
  have hMm : M ^ m ≤ Real.exp S := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    rw [mul_div_assoc']
    refine div_le_of_le_mul₀ hn'.le hS0 ?_
    push_cast
    nlinarith
  calc ‖exp (a + b) ^ (m + 1) - (exp a * exp b) ^ (m + 1)‖
      ≤ (m + 1) * M ^ m * ‖exp a * exp b - exp (a + b)‖ := htel
    _ ≤ (m + 1) * Real.exp S * (‖A * B - B * A‖ / ((m + 1 : ℕ) : ℝ) ^ 2 / 2 +
          2 * (S / (m + 1 : ℕ)) ^ 3) := by gcongr
    _ = Real.exp S * (‖A * B - B * A‖ / (2 * ((m + 1 : ℕ) : ℝ)) +
          2 * S ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
        push_cast; field_simp

end TrotterCommutator
