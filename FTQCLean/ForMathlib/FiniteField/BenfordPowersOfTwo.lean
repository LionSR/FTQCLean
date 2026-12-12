/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.FiniteField.EquidistributedSets
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Benford's law for powers of two

`log₁₀ 2` is irrational, so `n log₁₀ 2` is equidistributed mod 1. The leading decimal
digit of `2ⁿ` is `d` iff `{n log₁₀ 2} ∈ [log₁₀ d, log₁₀ (d + 1))`. So the proportion of
`n < N` for which `2ⁿ` has leading digit `d` tends to `log₁₀ (1 + 1/d)`.

## Main results

* `Benford.irrational_logb_two`: `log₁₀ 2 ∉ ℚ`.
* `Benford.leading_iff`: the leading-digit condition via fractional parts of `log₁₀`.
* `Benford.tendsto_card_leading_digit`: Benford's law for `2ⁿ`.
-/

open Filter Topology Finset

namespace Benford

open WeylCriterion

local notation "𝕋" => AddCircle (1 : ℝ)

/-- `log₁₀ 2` is irrational. -/
lemma irrational_logb_two : Irrational (Real.logb 10 2) := by
  rintro ⟨r, hr⟩
  have h10 : (10 : ℝ) ^ (r : ℝ) = 2 := by rw [hr, Real.rpow_logb (by norm_num) (by norm_num)
    (by norm_num)]
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have h2 : (2 : ℝ) ^ r.den = (10 : ℝ) ^ (r.num : ℝ) := by
    rw [← h10, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    exact_mod_cast Rat.mul_den_eq_num r
  have hpos : 0 < r.num := by
    by_contra hle
    push Not at hle
    have h1 : (10 : ℝ) ^ (r.num : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by exact_mod_cast hle)
    have h3 : (1 : ℝ) < 2 ^ r.den := one_lt_pow₀ (by norm_num) r.pos.ne'
    linarith
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos.le
  rw [hm, Int.cast_natCast, Real.rpow_natCast] at h2
  have h3 : 2 ^ r.den = 10 ^ m := by exact_mod_cast h2
  have hm0 : m ≠ 0 := by omega
  have h5 : 5 ∣ 2 ^ r.den := by
    rw [h3]
    exact dvd_pow (by norm_num) hm0
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_five h5
  omega

lemma logb_mul_pow (d : ℝ) (hd : 0 < d) (k : ℕ) :
    Real.logb 10 (d * 10 ^ k) = Real.logb 10 d + k := by
  rw [Real.logb_mul hd.ne' (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one]

/-- The leading-digit condition in terms of the fractional part of `log₁₀ y`. -/
lemma leading_iff {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) {y : ℝ} (hy : 1 ≤ y) :
    (∃ k : ℕ, d * 10 ^ k ≤ y ∧ y < (d + 1) * 10 ^ k) ↔
      Int.fract (Real.logb 10 y) ∈ Set.Ico (Real.logb 10 d) (Real.logb 10 (d + 1)) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd' : (d : ℝ) + 1 ≤ 10 := by
    have : (d : ℝ) ≤ 9 := by exact_mod_cast hd9
    linarith
  have hy0 : 0 < y := by linarith
  have ha : 0 ≤ Real.logb 10 d := Real.logb_nonneg (by norm_num) hd
  have hb : Real.logb 10 (d + 1) ≤ 1 :=
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) hd').trans_eq
      (Real.logb_self_eq_one (by norm_num))
  have key : ∀ k : ℕ, (d * 10 ^ k ≤ y ∧ y < (d + 1) * 10 ^ k) ↔
      (Real.logb 10 d + k ≤ Real.logb 10 y ∧ Real.logb 10 y < Real.logb 10 (d + 1) + k) := by
    intro k
    rw [← logb_mul_pow _ (by positivity), ← logb_mul_pow _ (by positivity),
      Real.logb_le_logb (by norm_num) (by positivity) hy0,
      Real.logb_lt_logb_iff (by norm_num) hy0 (by positivity)]
  simp_rw [key]
  constructor
  · rintro ⟨k, h1, h2⟩
    have hfl : ⌊Real.logb 10 y⌋ = k := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [Int.fract, hfl]
    push_cast
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hL : 0 ≤ Real.logb 10 y := Real.logb_nonneg (by norm_num) hy
    refine ⟨(⌊Real.logb 10 y⌋).toNat, ?_, ?_⟩
    · rw [Int.fract] at h1
      have : (((⌊Real.logb 10 y⌋).toNat : ℕ) : ℝ) = ⌊Real.logb 10 y⌋ := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 hL)
      rw [this]
      linarith
    · rw [Int.fract] at h2
      have : (((⌊Real.logb 10 y⌋).toNat : ℕ) : ℝ) = ⌊Real.logb 10 y⌋ := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 hL)
      rw [this]
      linarith

open Classical in
/-- **Benford's law for powers of two**: the proportion of `n < N` for which `2ⁿ` has
leading decimal digit `d` tends to `log₁₀ (1 + 1/d)`. -/
theorem tendsto_card_leading_digit {d : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) :
    Tendsto (fun N : ℕ => (#{n ∈ range N |
      ∃ k : ℕ, (d : ℝ) * 10 ^ k ≤ 2 ^ n ∧ (2 : ℝ) ^ n < (d + 1) * 10 ^ k} : ℝ) / N) atTop
      (𝓝 (Real.logb 10 (1 + 1 / d))) := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd' : (d : ℝ) + 1 ≤ 10 := by
    have : (d : ℝ) ≤ 9 := by exact_mod_cast hd9
    linarith
  have hlin := equidistributed_linear irrational_logb_two (0 : 𝕋)
  have hy : Equidistributed fun n : ℕ => (((n : ℝ) * Real.logb 10 2 : ℝ) : 𝕋) := by
    have e : (fun n : ℕ => n • ((Real.logb 10 2 : ℝ) : 𝕋) + 0) =
        fun n : ℕ => (((n : ℝ) * Real.logb 10 2 : ℝ) : 𝕋) := by
      funext n
      rw [add_zero, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    rwa [e] at hlin
  have ha : 0 ≤ Real.logb 10 d := Real.logb_nonneg (by norm_num) hd
  have hab : Real.logb 10 d ≤ Real.logb 10 (d + 1) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
  have hb : Real.logb 10 (d + 1) ≤ 1 :=
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) hd').trans_eq
      (Real.logb_self_eq_one (by norm_num))
  have h := hy.tendsto_card_fract_div ha hab hb
  have e : Real.logb 10 (d + 1) - Real.logb 10 d = Real.logb 10 (1 + 1 / d) := by
    rw [← Real.logb_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [e] at h
  refine h.congr fun N => ?_
  congr 3
  refine Finset.filter_congr fun n _ => ?_
  rw [leading_iff hd1 hd9 (one_le_pow₀ (by norm_num)), Real.logb_pow]

end Benford
