/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Numerics.ScalingSquaring

/-!
# Error bound for Strang (symmetric, second-order) splitting

Let `𝔸` be a complete normed `ℝ`-algebra and `A, B ∈ 𝔸` with `S = ‖A‖ + ‖B‖`.

* `local_error`: for `s = 2‖u‖ + ‖b‖ ≤ 1`,
  `‖exp u exp b exp u - exp (u + u + b)‖ ≤ 20 s³`.
* `strang_error`: for `n ≥ S`, `n > 0`,
  `‖exp (A + B) - (exp (A/2n) exp (B/n) exp (A/2n))ⁿ‖ ≤ 20 S³ e^S / n²`.

So symmetric splitting converges at rate `O(1/n²)`, against `O(1/n)` for the first-order
formula (`TrotterError.trotter_error`).

**Proof of the local bound.** With `Z(x) = eˣ - 1`, `W(x) = eˣ - 1 - x` and
`V(x) = eˣ - 1 - x - x²/2`, expand `(1 + Z_u)(1 + Z_b)(1 + Z_u) - 1`, replace each
`Z_x Z_y` by `x y + W_x Z_y + x W_y` and each `Z_x` by `x + x²/2 + V_x`. The second-order terms
`u²/2 + b²/2 + u²/2 + u b + u u + b u` are exactly `(u + u + b)²/2`, and what is left is a sum
of eleven products each of total order three:
`‖V‖ ≤ r³/2`, `‖W‖ ≤ r²` and `‖Z‖ ≤ 2r` for `r ≤ 1`.

## References

* G. Strang, *On the construction and comparison of difference schemes*, SIAM J. Numer. Anal.
  5 (1968).
* A. M. Childs, Y. Su, M. C. Tran, N. Wiebe and S. Zhu, *Theory of Trotter error with commutator
  scaling*, Phys. Rev. X 11 (2021).
-/

open NormedSpace Finset

namespace StrangSplitting

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- Half the square. -/
noncomputable def H (x : 𝔸) : 𝔸 := (2 : ℝ)⁻¹ • (x * x)

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
lemma H_key (u b : 𝔸) : H u + H b + H u - H (u + u + b) + u * b + u * u + b * u = 0 := by
  simp only [H, add_mul, mul_add, smul_add]
  match_scalars <;> norm_num

omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
lemma taylor_two (x : 𝔸) : ScalingSquaring.taylor 2 x = 1 + x + H x := by
  simp [ScalingSquaring.taylor, sum_range_succ, H, sq]

/-- `‖eˣ - 1 - x - x²/2‖ ≤ ‖x‖³/2` for `‖x‖ ≤ 1`. -/
lemma norm_V_le {x : 𝔸} (hx : ‖x‖ ≤ 1) : ‖exp x - 1 - x - H x‖ ≤ ‖x‖ ^ 3 / 2 := by
  have h := ScalingSquaring.norm_exp_sub_taylor_le 2 x
  rw [taylor_two, show exp x - (1 + x + H x) = exp x - 1 - x - H x by abel] at h
  refine h.trans ?_
  have he : Real.exp ‖x‖ ≤ 3 :=
    (Real.exp_le_exp.2 hx).trans Real.exp_one_lt_three.le
  have h6 : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6]
  have := pow_nonneg (norm_nonneg x) 3
  nlinarith

/-- `‖eˣ - 1‖ ≤ 2 ‖x‖` for `‖x‖ ≤ 1`. -/
lemma norm_Z_le {x : 𝔸} (hx : ‖x‖ ≤ 1) : ‖exp x - 1‖ ≤ 2 * ‖x‖ := by
  have h := TrotterError.norm_exp_sub_one_sub_le_sq hx
  have e : exp x - 1 = (exp x - 1 - x) + x := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  nlinarith [norm_nonneg x]

omit [NormedAlgebra ℝ 𝔸] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
lemma norm_mul3_le (x y z : 𝔸) : ‖x * y * z‖ ≤ ‖x‖ * ‖y‖ * ‖z‖ :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

/-- **Local error of Strang splitting**: `‖eᵘ eᵇ eᵘ - e^{u+u+b}‖ ≤ 20 s³` with
`s = 2‖u‖ + ‖b‖ ≤ 1`. -/
theorem local_error {u b : 𝔸} (hs : 2 * ‖u‖ + ‖b‖ ≤ 1) :
    ‖exp u * exp b * exp u - exp (u + u + b)‖ ≤ 20 * (2 * ‖u‖ + ‖b‖) ^ 3 := by
  set p := exp u
  set q := exp b
  set c := exp (u + u + b)
  set ru := ‖u‖
  set rb := ‖b‖
  set s := 2 * ru + rb
  have hu0 : 0 ≤ ru := norm_nonneg u
  have hb0 : 0 ≤ rb := norm_nonneg b
  have hu1 : ru ≤ 1 := by linarith
  have hb1 : rb ≤ 1 := by linarith
  have hc : ‖u + u + b‖ ≤ s := (norm_add_le _ _).trans (by
    have := norm_add_le u u; simp only [s, ru, rb]; linarith)
  have hc1 : ‖u + u + b‖ ≤ 1 := hc.trans hs
  have e : p * q * p - c = (p - 1 - u - H u) + (q - 1 - b - H b) + (p - 1 - u - H u) -
      (c - 1 - (u + u + b) - H (u + u + b)) + (p - 1 - u) * (q - 1) + u * (q - 1 - b) +
      (p - 1 - u) * (p - 1) + u * (p - 1 - u) + (q - 1 - b) * (p - 1) + b * (p - 1 - u) +
      (p - 1) * (q - 1) * (p - 1) := by
    have h := H_key u b
    have h2 : p * q * p - c - ((p - 1 - u - H u) + (q - 1 - b - H b) + (p - 1 - u - H u) -
        (c - 1 - (u + u + b) - H (u + u + b)) + (p - 1 - u) * (q - 1) + u * (q - 1 - b) +
        (p - 1 - u) * (p - 1) + u * (p - 1 - u) + (q - 1 - b) * (p - 1) + b * (p - 1 - u) +
        (p - 1) * (q - 1) * (p - 1)) =
        H u + H b + H u - H (u + u + b) + u * b + u * u + b * u := by noncomm_ring
    rw [h] at h2
    exact sub_eq_zero.1 h2
  rw [e]
  have Vu := norm_V_le hu1
  have Vb := norm_V_le hb1
  have Vc := norm_V_le hc1
  have Wu := TrotterError.norm_exp_sub_one_sub_le_sq hu1
  have Wb := TrotterError.norm_exp_sub_one_sub_le_sq hb1
  have Zu := norm_Z_le hu1
  have Zb := norm_Z_le hb1
  have t1 : ‖(p - 1 - u) * (q - 1)‖ ≤ ru ^ 2 * (2 * rb) :=
    (norm_mul_le _ _).trans (mul_le_mul Wu Zb (norm_nonneg _) (by positivity))
  have t2 : ‖u * (q - 1 - b)‖ ≤ ru * rb ^ 2 :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left Wb hu0)
  have t3 : ‖(p - 1 - u) * (p - 1)‖ ≤ ru ^ 2 * (2 * ru) :=
    (norm_mul_le _ _).trans (mul_le_mul Wu Zu (norm_nonneg _) (by positivity))
  have t4 : ‖u * (p - 1 - u)‖ ≤ ru * ru ^ 2 :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left Wu hu0)
  have t5 : ‖(q - 1 - b) * (p - 1)‖ ≤ rb ^ 2 * (2 * ru) :=
    (norm_mul_le _ _).trans (mul_le_mul Wb Zu (norm_nonneg _) (by positivity))
  have t6 : ‖b * (p - 1 - u)‖ ≤ rb * ru ^ 2 :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left Wu hb0)
  have t7 : ‖(p - 1) * (q - 1) * (p - 1)‖ ≤ (2 * ru) * (2 * rb) * (2 * ru) :=
    (norm_mul3_le _ _ _).trans (mul_le_mul (mul_le_mul Zu Zb (norm_nonneg _) (by positivity)) Zu
      (norm_nonneg _) (by positivity))
  have hcs : ‖u + u + b‖ ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hc 3
  -- triangle inequality over the eleven terms
  have n1 := norm_sub_le ((p - 1 - u - H u) + (q - 1 - b - H b) + (p - 1 - u - H u))
    (c - 1 - (u + u + b) - H (u + u + b))
  have n2 := norm_add_le ((p - 1 - u - H u) + (q - 1 - b - H b)) (p - 1 - u - H u)
  have n3 := norm_add_le (p - 1 - u - H u) (q - 1 - b - H b)
  set X0 := (p - 1 - u - H u) + (q - 1 - b - H b) + (p - 1 - u - H u) -
    (c - 1 - (u + u + b) - H (u + u + b))
  have m1 := norm_add_le X0 ((p - 1 - u) * (q - 1))
  have m2 := norm_add_le (X0 + (p - 1 - u) * (q - 1)) (u * (q - 1 - b))
  have m3 := norm_add_le (X0 + (p - 1 - u) * (q - 1) + u * (q - 1 - b)) ((p - 1 - u) * (p - 1))
  have m4 := norm_add_le (X0 + (p - 1 - u) * (q - 1) + u * (q - 1 - b) + (p - 1 - u) * (p - 1))
    (u * (p - 1 - u))
  have m5 := norm_add_le (X0 + (p - 1 - u) * (q - 1) + u * (q - 1 - b) + (p - 1 - u) * (p - 1) +
    u * (p - 1 - u)) ((q - 1 - b) * (p - 1))
  have m6 := norm_add_le (X0 + (p - 1 - u) * (q - 1) + u * (q - 1 - b) + (p - 1 - u) * (p - 1) +
    u * (p - 1 - u) + (q - 1 - b) * (p - 1)) (b * (p - 1 - u))
  have m7 := norm_add_le (X0 + (p - 1 - u) * (q - 1) + u * (q - 1 - b) + (p - 1 - u) * (p - 1) +
    u * (p - 1 - u) + (q - 1 - b) * (p - 1) + b * (p - 1 - u)) ((p - 1) * (q - 1) * (p - 1))
  have hus : ru ≤ s := by simp only [s]; linarith
  have hbs : rb ≤ s := by simp only [s]; linarith
  have hs0 : 0 ≤ s := by positivity
  have k1 : ru ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hu0 hus 3
  have k2 : rb ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hb0 hbs 3
  have k3 : ru ^ 2 * rb ≤ s ^ 3 := by
    calc ru ^ 2 * rb ≤ s ^ 2 * s :=
          mul_le_mul (pow_le_pow_left₀ hu0 hus 2) hbs hb0 (by positivity)
      _ = s ^ 3 := by ring
  have k4 : ru * rb ^ 2 ≤ s ^ 3 := by
    calc ru * rb ^ 2 ≤ s * s ^ 2 :=
          mul_le_mul hus (pow_le_pow_left₀ hb0 hbs 2) (by positivity) hs0
      _ = s ^ 3 := by ring
  nlinarith

/-- **Strang splitting error**: for `n ≥ S = ‖A‖ + ‖B‖`, `n > 0`,
`‖exp (A + B) - (exp (A/2n) exp (B/n) exp (A/2n))ⁿ‖ ≤ 20 S³ e^S / n²`. -/
theorem strang_error (A B : 𝔸) {n : ℕ} (hn : 0 < n) (hS : ‖A‖ + ‖B‖ ≤ n) :
    ‖exp (A + B) - (exp ((2 * (n : ℝ))⁻¹ • A) * exp ((n : ℝ)⁻¹ • B) *
        exp ((2 * (n : ℝ))⁻¹ • A)) ^ n‖ ≤
      20 * (‖A‖ + ‖B‖) ^ 3 * Real.exp (‖A‖ + ‖B‖) / (n : ℝ) ^ 2 := by
  set S := ‖A‖ + ‖B‖
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set u := (2 * (n : ℝ))⁻¹ • A
  set b := (n : ℝ)⁻¹ • B
  have hu : ‖u‖ = ‖A‖ / (2 * n) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; ring
  have hb : ‖b‖ = ‖B‖ / n := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn')]; ring
  have hs : 2 * ‖u‖ + ‖b‖ = S / n := by rw [hu, hb]; field_simp; ring
  have hs1 : 2 * ‖u‖ + ‖b‖ ≤ 1 := by rw [hs, div_le_one hn']; exact hS
  have hsum : u + u + b = (n : ℝ)⁻¹ • (A + B) := by
    have h2 : (2 * (n : ℝ))⁻¹ + (2 * (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by field_simp; norm_num
    simp only [u, b]
    rw [← add_smul, h2, smul_add]
  have hX : exp (A + B) = exp (u + u + b) ^ n := by
    let : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [hsum, ← exp_nsmul]; congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hn'.ne', one_smul]
  rw [hX]
  set M := Real.exp (S / n)
  have hXM : ‖exp (u + u + b)‖ ≤ M := by
    refine (TrotterError.norm_exp_le _).trans (Real.exp_le_exp.2 ?_)
    rw [← hs]
    refine (norm_add_le _ _).trans ?_
    have := norm_add_le u u
    linarith
  have hYM : ‖exp u * exp b * exp u‖ ≤ M := by
    refine (norm_mul3_le _ _ _).trans ?_
    rw [show M = Real.exp ‖u‖ * Real.exp ‖b‖ * Real.exp ‖u‖ by
      simp only [M]; rw [← Real.exp_add, ← Real.exp_add, ← hs]; congr 1; ring]
    exact mul_le_mul (mul_le_mul (TrotterError.norm_exp_le u) (TrotterError.norm_exp_le b)
      (norm_nonneg _) (Real.exp_pos _).le) (TrotterError.norm_exp_le u) (norm_nonneg _)
      (by positivity)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have htel := TrotterError.norm_pow_sub_pow_le hXM hYM m
  rw [norm_sub_rev (exp (u + u + b))] at htel
  have hloc := local_error hs1
  have hS0 : 0 ≤ S := by positivity
  have hMm : M ^ m ≤ Real.exp S := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    rw [mul_div_assoc']
    refine div_le_of_le_mul₀ hn'.le hS0 ?_
    push_cast
    nlinarith
  calc ‖exp (u + u + b) ^ (m + 1) - (exp u * exp b * exp u) ^ (m + 1)‖
      ≤ (m + 1) * M ^ m * ‖exp u * exp b * exp u - exp (u + u + b)‖ := htel
    _ ≤ (m + 1) * Real.exp S * (20 * (S / (m + 1 : ℕ)) ^ 3) := by
        rw [← hs]; gcongr
    _ = 20 * S ^ 3 * Real.exp S / ((m + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; field_simp

end StrangSplitting
