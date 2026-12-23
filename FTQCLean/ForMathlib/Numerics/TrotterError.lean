/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Error bound for the Lie–Trotter product formula

Let `𝔸` be a complete normed `ℝ`-algebra (e.g. matrices, or bounded operators, with the operator
norm), and `A, B ∈ 𝔸` with `S = ‖A‖ + ‖B‖`.

* `norm_pow_sub_pow_le` (telescoping): if `‖X‖, ‖Y‖ ≤ M` then
  `‖Xⁿ - Yⁿ‖ ≤ n M^{n-1} ‖X - Y‖`.
* `norm_exp_sub_one_sub_le`: `‖exp x - 1 - x‖ ≤ e^{‖x‖} - 1 - ‖x‖`, hence `≤ ‖x‖²` for `‖x‖ ≤ 1`.
* `norm_exp_le`: `‖exp x‖ ≤ e^{‖x‖}`.
* `local_error`: for `‖a‖ + ‖b‖ ≤ 1`, `‖exp a exp b - exp (a + b)‖ ≤ 7 (‖a‖ + ‖b‖)²`.
* `trotter_error`: for `n ≥ S`, `n > 0`,
  `‖exp (A + B) - (exp (A/n) exp (B/n))ⁿ‖ ≤ 7 S² e^S / n`.

So the first-order Trotter formula converges at rate `O(1/n)`; this is the error estimate behind
first-order product-formula Hamiltonian simulation.

## References

* H. F. Trotter, *On the product of semi-groups of operators*, Proc. Amer. Math. Soc. 10 (1959).
* A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator
  scaling*, Phys. Rev. X 11 (2021).
-/

open NormedSpace Finset

namespace TrotterError

/-- **Telescoping**: `‖Xⁿ - Yⁿ‖ ≤ n M^{n-1} ‖X - Y‖` for `‖X‖, ‖Y‖ ≤ M`. -/
theorem norm_pow_sub_pow_le {R : Type*} [NormedRing R] [NormOneClass R] {X Y : R} {M : ℝ}
    (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) (n : ℕ) :
    ‖X ^ (n + 1) - Y ^ (n + 1)‖ ≤ (n + 1) * M ^ n * ‖X - Y‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hX
  induction n with
  | zero => simp
  | succ n ih =>
    have e : X ^ (n + 2) - Y ^ (n + 2) =
        X * (X ^ (n + 1) - Y ^ (n + 1)) + (X - Y) * Y ^ (n + 1) := by
      rw [pow_succ' X (n + 1), pow_succ' Y (n + 1)]
      simp only [mul_sub, sub_mul]; abel
    rw [e]
    have hYn : ‖Y ^ (n + 1)‖ ≤ M ^ (n + 1) :=
      (norm_pow_le Y (n + 1)).trans (pow_le_pow_left₀ (norm_nonneg _) hY _)
    calc ‖X * (X ^ (n + 1) - Y ^ (n + 1)) + (X - Y) * Y ^ (n + 1)‖
        ≤ ‖X‖ * ‖X ^ (n + 1) - Y ^ (n + 1)‖ + ‖X - Y‖ * ‖Y ^ (n + 1)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ M * ((n + 1) * M ^ n * ‖X - Y‖) + ‖X - Y‖ * M ^ (n + 1) :=
          add_le_add (mul_le_mul hX ih (norm_nonneg _) hM)
            (mul_le_mul_of_nonneg_left hYn (norm_nonneg _))
      _ = ((n + 1 : ℕ) + 1) * M ^ (n + 1) * ‖X - Y‖ := by push_cast; ring

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

omit [CompleteSpace 𝔸] in
lemma norm_term_le (x : 𝔸) (n : ℕ) :
    ‖((n.factorial : ℝ)⁻¹) • x ^ n‖ ≤ ((n.factorial : ℝ)⁻¹) • ‖x‖ ^ n := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

lemma hasSum_real (r : ℝ) :
    HasSum (fun n => ((n.factorial : ℝ)⁻¹) • r ^ n) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact exp_series_hasSum_exp' (𝕂 := ℝ) r

/-- `‖exp x‖ ≤ e^{‖x‖}`. -/
theorem norm_exp_le (x : 𝔸) : ‖exp x‖ ≤ Real.exp ‖x‖ :=
  (exp_series_hasSum_exp' (𝕂 := ℝ) x).norm_le_of_bounded (hasSum_real ‖x‖) (norm_term_le x)

/-- `‖exp x - 1 - x‖ ≤ e^{‖x‖} - 1 - ‖x‖`. -/
theorem norm_exp_sub_one_sub_le (x : 𝔸) : ‖exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ := by
  have h1 := (hasSum_nat_add_iff' 2).2 (exp_series_hasSum_exp' (𝕂 := ℝ) x)
  have h2 := (hasSum_nat_add_iff' 2).2 (hasSum_real ‖x‖)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one, inv_one, pow_zero,
    one_smul, zero_add, pow_one, Nat.succ_eq_add_one, Nat.mul_one] at h1 h2
  have e1 : exp x - (1 + x) = exp x - 1 - x := by abel
  have e2 : Real.exp ‖x‖ - (1 + ‖x‖) = Real.exp ‖x‖ - 1 - ‖x‖ := by ring
  rw [e1] at h1
  rw [e2] at h2
  exact h1.norm_le_of_bounded h2 fun n => norm_term_le x (n + 2)

/-- `‖exp x - 1 - x‖ ≤ ‖x‖²` for `‖x‖ ≤ 1`. -/
theorem norm_exp_sub_one_sub_le_sq {x : 𝔸} (hx : ‖x‖ ≤ 1) : ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 := by
  refine (norm_exp_sub_one_sub_le x).trans ?_
  have h := Real.abs_exp_sub_one_sub_id_le (x := ‖x‖) (by rwa [abs_norm])
  exact (le_abs_self _).trans h

/-- **Local Trotter error**: `‖exp a exp b - exp (a + b)‖ ≤ 7 (‖a‖ + ‖b‖)²` for
`‖a‖ + ‖b‖ ≤ 1`. -/
theorem local_error {a b : 𝔸} (h : ‖a‖ + ‖b‖ ≤ 1) :
    ‖exp a * exp b - exp (a + b)‖ ≤ 7 * (‖a‖ + ‖b‖) ^ 2 := by
  set s := ‖a‖ + ‖b‖
  have ha : ‖a‖ ≤ 1 := by linarith [norm_nonneg b]
  have hb : ‖b‖ ≤ 1 := by linarith [norm_nonneg a]
  have hab : ‖a + b‖ ≤ 1 := (norm_add_le a b).trans h
  have e : exp a * exp b - exp (a + b) = (exp a - 1 - a) * exp b + (1 + a) * (exp b - 1 - b) +
      a * b - (exp (a + b) - 1 - (a + b)) := by noncomm_ring
  rw [e]
  have hRa := norm_exp_sub_one_sub_le_sq ha
  have hRb := norm_exp_sub_one_sub_le_sq hb
  have hRab := norm_exp_sub_one_sub_le_sq hab
  have heb : ‖exp b‖ ≤ 3 :=
    (norm_exp_le b).trans ((Real.exp_le_exp.2 hb).trans Real.exp_one_lt_three.le)
  have h1a : ‖1 + a‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hab' : ‖a + b‖ ^ 2 ≤ s ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have hs0 : 0 ≤ s := by positivity
  calc ‖(exp a - 1 - a) * exp b + (1 + a) * (exp b - 1 - b) + a * b -
        (exp (a + b) - 1 - (a + b))‖
      ≤ ‖exp a - 1 - a‖ * ‖exp b‖ + ‖1 + a‖ * ‖exp b - 1 - b‖ + ‖a‖ * ‖b‖ +
          ‖exp (a + b) - 1 - (a + b)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _))
    _ ≤ 7 * s ^ 2 := by
        have t1 : ‖exp a - 1 - a‖ * ‖exp b‖ ≤ ‖a‖ ^ 2 * 3 :=
          mul_le_mul hRa heb (norm_nonneg _) (by positivity)
        have t2 : ‖1 + a‖ * ‖exp b - 1 - b‖ ≤ 2 * ‖b‖ ^ 2 :=
          mul_le_mul h1a hRb (norm_nonneg _) (by norm_num)
        have t3 := hRab.trans hab'
        simp only [s] at t3 ⊢
        nlinarith [norm_nonneg a, norm_nonneg b, mul_nonneg (norm_nonneg a) (norm_nonneg b)]

/-- **Trotter error bound**: for `n ≥ ‖A‖ + ‖B‖`, `n > 0`,
`‖exp (A + B) - (exp (A/n) exp (B/n))ⁿ‖ ≤ 7 (‖A‖ + ‖B‖)² e^{‖A‖ + ‖B‖} / n`. -/
theorem trotter_error (A B : 𝔸) {n : ℕ} (hn : 0 < n) (hS : ‖A‖ + ‖B‖ ≤ n) :
    ‖exp (A + B) - (exp ((n : ℝ)⁻¹ • A) * exp ((n : ℝ)⁻¹ • B)) ^ n‖ ≤
      7 * (‖A‖ + ‖B‖) ^ 2 * Real.exp (‖A‖ + ‖B‖) / n := by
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
  have hX : exp (A + B) = exp (a + b) ^ n := by
    let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← exp_nsmul]; congr 1
    rw [← smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul]
  rw [hX]
  set M := Real.exp (S / n)
  have hXM : ‖exp (a + b)‖ ≤ M :=
    (norm_exp_le _).trans (Real.exp_le_exp.2 ((norm_add_le a b).trans hs.le))
  have hYM : ‖exp a * exp b‖ ≤ M := by
    refine (norm_mul_le _ _).trans ?_
    rw [show M = Real.exp ‖a‖ * Real.exp ‖b‖ by rw [← Real.exp_add, hs]]
    exact mul_le_mul (norm_exp_le a) (norm_exp_le b) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have htel := norm_pow_sub_pow_le hXM hYM m
  rw [norm_sub_rev (exp (a + b)) (exp a * exp b)] at htel
  have hloc := local_error hs1
  have hMm : M ^ m ≤ Real.exp S := by
    rw [← Real.exp_natCast_mul]
    have hS0 : 0 ≤ S := by positivity
    refine Real.exp_le_exp.2 ?_
    rw [mul_div_assoc']
    refine div_le_of_le_mul₀ hn'.le hS0 ?_
    push_cast
    nlinarith
  calc ‖exp (a + b) ^ (m + 1) - (exp a * exp b) ^ (m + 1)‖
      ≤ (m + 1) * M ^ m * ‖exp a * exp b - exp (a + b)‖ := htel
    _ ≤ (m + 1) * Real.exp S * (7 * (S / (m + 1 : ℕ)) ^ 2) := by
        rw [← hs]; gcongr
    _ = 7 * S ^ 2 * Real.exp S / (m + 1 : ℕ) := by
        push_cast; field_simp

end TrotterError
