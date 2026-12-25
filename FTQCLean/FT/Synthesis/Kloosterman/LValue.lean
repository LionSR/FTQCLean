/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Kloosterman.SplittingLaw
import FTQCLean.ForMathlib.NumberTheory.HyperbolaSum

/-!
# The value `L(1, χ)` for the character of `ℤ[ω]` over `ℤ[√2]`

The partial sums `S(t) = ∑_{N𝔡 ≤ t} χ(𝔡)/N𝔡` over the nonzero ideals of `ℤ[√2]` converge to
`L = L(1, χ₋₈) L(1, χ₋₄) ≥ 1/2`, with `|S(t) - L| ≤ 14/√t`
(`abs_sum_idealsLE_chi_div_sub_le`, `one_half_le_lValue`). The rate comes from the splitting
law `χ₄(n) ν(n) = (χ₈' ⋆ χ₄)(n)` and the hyperbola method; positivity from grouping the
alternating series `1 - 1/3 + 1/5 - ⋯` and `1 + 1/3 - 1/5 - 1/7 + ⋯` in blocks of positive sum.
-/

namespace CliffordTExact.NormSum

open Finset HyperbolaSum

/-- `χ₄` as a real sequence. -/
noncomputable def a4 (n : ℕ) : ℝ := (ZMod.χ₄ n : ℤ)

/-- `χ₈' = χ₋₈` as a real sequence. -/
noncomputable def a8 (n : ℕ) : ℝ := (ZMod.χ₈' n : ℤ)

theorem a4_eq (n : ℕ) : a4 n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  rw [a4, ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

theorem a8_eq (n : ℕ) :
    a8 n = if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1 := by
  rw [a8, ZMod.χ₈'_nat_eq_if_mod_eight]
  split_ifs <;> norm_num

theorem abs_a4_le (n : ℕ) : |a4 n| ≤ 1 := by
  rw [a4_eq]
  split_ifs <;> norm_num

theorem abs_a8_le (n : ℕ) : |a8 n| ≤ 1 := by
  rw [a8_eq]
  split_ifs <;> norm_num

theorem psum_a4 (x : ℕ) : psum a4 x = if x % 4 = 1 ∨ x % 4 = 2 then 1 else 0 := by
  induction x with
  | zero => simp [psum_zero]
  | succ x ih =>
    rw [psum_succ, ih, a4_eq]
    split_ifs <;> norm_num <;> omega

theorem psum_a8 (x : ℕ) :
    psum a8 x = if x % 8 = 3 ∨ x % 8 = 4 then 2 else if x % 8 = 0 ∨ x % 8 = 7 then 0 else 1 := by
  induction x with
  | zero => simp [psum_zero]
  | succ x ih =>
    rw [psum_succ, ih, a8_eq]
    split_ifs <;> norm_num <;> omega

theorem abs_psum_a4_le (x : ℕ) : |psum a4 x| ≤ 1 := by
  rw [psum_a4]
  split_ifs <;> norm_num

theorem abs_psum_a8_le (x : ℕ) : |psum a8 x| ≤ 2 := by
  rw [psum_a8]
  split_ifs <;> norm_num

/-- `L(1, χ₋₄) = 1 - 1/3 + 1/5 - ⋯`. -/
noncomputable def L4 : ℝ := Classical.choose (exists_abs_psum_div_sub_le abs_psum_a4_le)

/-- `L(1, χ₋₈) = 1 + 1/3 - 1/5 - 1/7 + ⋯`. -/
noncomputable def L8 : ℝ := Classical.choose (exists_abs_psum_div_sub_le abs_psum_a8_le)

theorem abs_psum_a4_sub_le (x : ℕ) : |psum (fun n => a4 n / n) x - L4| ≤ 2 / (x + 1) := by
  exact (Classical.choose_spec (exists_abs_psum_div_sub_le abs_psum_a4_le) x).trans_eq
    (by rw [mul_one])

theorem abs_psum_a8_sub_le (x : ℕ) : |psum (fun n => a8 n / n) x - L8| ≤ 4 / (x + 1) := by
  exact (Classical.choose_spec (exists_abs_psum_div_sub_le abs_psum_a8_le) x).trans_eq
    (by norm_num)

theorem two_thirds_le_psum_a4 (k : ℕ) : 2 / 3 ≤ psum (fun n => a4 n / n) (4 * (k + 1)) := by
  induction k with
  | zero =>
    norm_num [psum, sum_Icc_succ_top, a4_eq]
  | succ k ih =>
    have hstep : psum (fun n => a4 n / n) (4 * (k + 1 + 1)) =
        psum (fun n => a4 n / n) (4 * (k + 1)) + (1 / (4 * k + 5) - 1 / (4 * k + 7)) := by
      rw [show 4 * (k + 1 + 1) = 4 * (k + 1) + 1 + 1 + 1 + 1 by ring, psum_succ, psum_succ,
        psum_succ, psum_succ]
      simp only [a4_eq]
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      push_cast
      ring
    rw [hstep]
    have : 1 / ((4 : ℝ) * k + 7) ≤ 1 / (4 * k + 5) := by gcongr; linarith
    linarith

theorem a8_of_mod_one {n : ℕ} (h : n % 8 = 1 ∨ n % 8 = 3) : a8 n = 1 := by
  rw [a8_eq, ite_eq_right (by omega), ite_eq_left h]

theorem a8_of_mod_five {n : ℕ} (h : n % 8 = 5 ∨ n % 8 = 7) : a8 n = -1 := by
  rw [a8_eq, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem a8_of_even {n : ℕ} (h : n % 2 = 0) : a8 n = 0 := by
  rw [a8_eq, ite_eq_left h]

theorem le_psum_a8 (k : ℕ) : 104 / 105 ≤ psum (fun n => a8 n / n) (8 * (k + 1)) := by
  induction k with
  | zero =>
    norm_num [psum, sum_Icc_succ_top, a8_eq]
  | succ k ih =>
    have hstep : psum (fun n => a8 n / n) (8 * (k + 1 + 1)) =
        psum (fun n => a8 n / n) (8 * (k + 1)) + ((1 / (8 * k + 9) - 1 / (8 * k + 13)) +
          (1 / (8 * k + 11) - 1 / (8 * k + 15))) := by
      rw [show 8 * (k + 1 + 1) = 8 * (k + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
      simp only [psum_succ]
      simp (disch := omega) only [a8_of_mod_one, a8_of_mod_five, a8_of_even]
      push_cast
      ring
    rw [hstep]
    have h1 : 1 / ((8 : ℝ) * k + 13) ≤ 1 / (8 * k + 9) := by gcongr; linarith
    have h2 : 1 / ((8 : ℝ) * k + 15) ≤ 1 / (8 * k + 11) := by gcongr; linarith
    linarith

theorem L4_ge : 3 / 5 ≤ L4 := by
  have h1 := two_thirds_le_psum_a4 99
  have h2 := abs_psum_a4_sub_le (4 * (99 + 1))
  rw [abs_le] at h2
  norm_num at h1 h2
  linarith

theorem L8_ge : 9 / 10 ≤ L8 := by
  have h1 := le_psum_a8 99
  have h2 := abs_psum_a8_sub_le (8 * (99 + 1))
  rw [abs_le] at h2
  norm_num at h1 h2
  linarith

/-- `L = L(1, χ₋₈) L(1, χ₋₄)`, the value at `1` of the L-series of `χ` over the ideals of
`ℤ[√2]`. -/
noncomputable def lValue : ℝ := L8 * L4

theorem one_half_le_lValue : 1 / 2 ≤ lValue := by
  have h1 := L4_ge
  have h2 := L8_ge
  rw [lValue]
  nlinarith

/-- **Rate of convergence of `∑ χ(𝔡)/N𝔡`.** The sum over the nonzero ideals of `ℤ[√2]` of norm
at most `t ≥ 1` is within `14/√t` of `L`. -/
theorem abs_sum_idealsLE_chi_div_sub_le {t : ℕ} (ht : 1 ≤ t) :
    |∑ 𝔡 ∈ idealsLE t, (chi 𝔡 : ℝ) / Ideal.absNorm 𝔡 - lValue| ≤ 14 / Real.sqrt t := by
  have hsum : ∑ 𝔡 ∈ idealsLE t, (chi 𝔡 : ℝ) / Ideal.absNorm 𝔡 =
      ∑ n ∈ Icc 1 t, (∑ x ∈ n.divisorsAntidiagonal, a8 x.1 * a4 x.2) / n := by
    simp only [div_eq_mul_one_div (chi _ : ℝ)]
    rw [sum_idealsLE_chi_mul t (fun n => 1 / (n : ℝ))]
    refine sum_congr rfl fun n _ => ?_
    rw [chi4_mul_idealCount]
    simp only [a8, a4]
    push_cast
    ring
  rw [hsum, lValue]
  have := abs_sum_convolution_div_sub_le abs_a8_le abs_a4_le (by norm_num) (by norm_num)
    abs_psum_a8_sub_le abs_psum_a4_sub_le ht
  exact this.trans_eq (by norm_num)

end CliffordTExact.NormSum
