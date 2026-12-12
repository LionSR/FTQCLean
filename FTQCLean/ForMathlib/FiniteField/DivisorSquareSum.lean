/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The mean square of the divisor function

`∑_{n ≤ N} d(n)² ≤ N (1 + log N)³` (the true order is `N log³ N / π²`, Ramanujan).

## Proof

`d(n)²` counts pairs `(a, b)` of divisors of `n`, i.e. pairs with `lcm(a, b) ∣ n`, so
`∑_{n ≤ N} d(n)² = ∑_{a, b ≤ N} ⌊N / lcm(a, b)⌋ ≤ N ∑_{a, b ≤ N} 1/lcm(a, b)`. Writing
`g = gcd(a, b)`, `lcm(a, b) = g · (a/g) · (b/g)`, and `(a, b) ↦ (g, a/g, b/g)` is injective into
`[1, N]³`, so the last sum is at most `H_N³ ≤ (1 + log N)³`.

## Main results

* `DivisorSquareSum.sum_card_divisors_sq`: `∑_{n ≤ N} d(n)² = ∑_{a, b ≤ N} ⌊N / lcm(a, b)⌋`.
* `DivisorSquareSum.sum_inv_lcm_le`: `∑_{a, b ≤ N} 1/lcm(a, b) ≤ H_N³`.
* `DivisorSquareSum.sum_card_divisors_sq_le`: `∑_{n ≤ N} d(n)² ≤ N (1 + log N)³`.
-/

open Finset

namespace DivisorSquareSum

/-- `∑_{n ≤ N} d(n)² = ∑_{a, b ≤ N} ⌊N / lcm(a, b)⌋`. -/
theorem sum_card_divisors_sq (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (#n.divisors) ^ 2 =
      ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, N / Nat.lcm a b := by
  have h : ∀ n ∈ Ioc 0 N, n.divisors = {d ∈ Ioc 0 N | d ∣ n} := by
    intro n hn
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc] at hn ⊢
    constructor
    · rintro ⟨hd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn.1, (Nat.le_of_dvd hn.1 hd).trans hn.2⟩, hd⟩
    · rintro ⟨-, hd⟩
      exact ⟨hd, by omega⟩
  calc ∑ n ∈ Ioc 0 N, (#n.divisors) ^ 2
      = ∑ n ∈ Ioc 0 N, ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
          if Nat.lcm a b ∣ n then 1 else 0 := by
        refine sum_congr rfl fun n hn => ?_
        rw [h n hn, sq, card_eq_sum_ones, sum_mul_sum, sum_filter]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_filter]
        by_cases ha : a ∣ n
        · simp only [ha, ↓reduceIte, mul_one, Nat.lcm_dvd_iff, true_and]
        · simp [ha, Nat.lcm_dvd_iff]
    _ = ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, N / Nat.lcm a b := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun b _ => ?_
        rw [← card_filter, Nat.Ioc_filter_dvd_card_eq_div]

/-- `∑_{a, b ≤ N} 1/lcm(a, b) ≤ H_N³`, via `(a, b) ↦ (gcd, a/gcd, b/gcd)`. -/
theorem sum_inv_lcm_le (N : ℕ) :
    ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, 1 / (Nat.lcm a b : ℝ) ≤
      (∑ a ∈ Ioc 0 N, 1 / (a : ℝ)) ^ 3 := by
  set T := Ioc 0 N ×ˢ Ioc 0 N ×ˢ Ioc 0 N
  set φ : ℕ × ℕ → ℕ × ℕ × ℕ := fun x => (Nat.gcd x.1 x.2, x.1 / Nat.gcd x.1 x.2,
    x.2 / Nat.gcd x.1 x.2)
  set F : ℕ × ℕ × ℕ → ℝ := fun y => 1 / ((y.1 : ℝ) * y.2.1 * y.2.2)
  have hlcm : ∀ a b : ℕ, 0 < a → 0 < b →
      (Nat.lcm a b : ℝ) = Nat.gcd a b * (a / Nat.gcd a b : ℕ) * (b / Nat.gcd a b : ℕ) := by
    intro a b ha hb
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha
    have h1 := Nat.gcd_mul_lcm a b
    have e : (Nat.gcd a b : ℝ) * Nat.lcm a b = a * b := by exact_mod_cast h1
    rw [Nat.cast_div (Nat.gcd_dvd_left a b) (by positivity),
      Nat.cast_div (Nat.gcd_dvd_right a b) (by positivity)]
    have hg' : (Nat.gcd a b : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  have hinj : Set.InjOn φ ↑(Ioc 0 N ×ˢ Ioc 0 N) := by
    rintro ⟨a, b⟩ - ⟨c, d⟩ - h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨hg, ha, hb⟩ := h
    refine Prod.ext ?_ ?_
    · rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left a b), ← Nat.div_mul_cancel (Nat.gcd_dvd_left c d),
        ha, hg]
    · rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right a b),
        ← Nat.div_mul_cancel (Nat.gcd_dvd_right c d), hb, hg]
  have hsub : (Ioc 0 N ×ˢ Ioc 0 N).image φ ⊆ T := by
    intro y hy
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 hy
    simp only [mem_product, mem_Ioc] at hab
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ hab.1.1
    simp only [T, φ, mem_product, mem_Ioc]
    refine ⟨⟨hg, (Nat.gcd_le_left _ hab.1.1).trans hab.1.2⟩,
      ⟨Nat.div_pos (Nat.gcd_le_left _ hab.1.1) hg, (Nat.div_le_self _ _).trans hab.1.2⟩,
      Nat.div_pos (Nat.gcd_le_right _ hab.2.1) hg, (Nat.div_le_self _ _).trans hab.2.2⟩
  calc ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, 1 / (Nat.lcm a b : ℝ)
      = ∑ x ∈ Ioc 0 N ×ˢ Ioc 0 N, F (φ x) := by
        rw [sum_product]
        refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
        simp only [F, φ]
        rw [hlcm a b (mem_Ioc.1 ha).1 (mem_Ioc.1 hb).1]
    _ = ∑ y ∈ (Ioc 0 N ×ˢ Ioc 0 N).image φ, F y := (sum_image hinj).symm
    _ ≤ ∑ y ∈ T, F y := sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => by
        simp only [F]
        positivity
    _ = (∑ a ∈ Ioc 0 N, 1 / (a : ℝ)) ^ 3 := by
        simp only [T, F, sum_product, pow_succ, pow_zero, one_mul, sum_mul, mul_sum]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
        rw [one_div_mul_one_div, one_div_mul_one_div]
        ring

/-- **Mean square of the divisor function (upper bound)**:
`∑_{n ≤ N} d(n)² ≤ N (1 + log N)³`. -/
theorem sum_card_divisors_sq_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((#n.divisors : ℕ) : ℝ) ^ 2 ≤ N * (1 + Real.log N) ^ 3 := by
  have h := congrArg (fun m : ℕ => (m : ℝ)) (sum_card_divisors_sq N)
  push_cast at h
  rw [h]
  have hH : ∑ a ∈ Ioc 0 N, 1 / (a : ℝ) ≤ 1 + Real.log N := by
    have := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    have e : Ioc 0 N = Icc 1 N := by ext; simp; omega
    simpa [one_div, e] using this
  calc ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, ((N / Nat.lcm a b : ℕ) : ℝ)
      ≤ ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, (N : ℝ) * (1 / (Nat.lcm a b : ℝ)) :=
        sum_le_sum fun a _ => sum_le_sum fun b _ => by
          rw [← div_eq_mul_one_div]
          exact Nat.cast_div_le
    _ = N * ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, 1 / (Nat.lcm a b : ℝ) := by
        simp only [mul_sum]
    _ ≤ N * (∑ a ∈ Ioc 0 N, 1 / (a : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left (sum_inv_lcm_le N) (Nat.cast_nonneg _)
    _ ≤ N * (1 + Real.log N) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hH 3)
          (Nat.cast_nonneg _)

end DivisorSquareSum
