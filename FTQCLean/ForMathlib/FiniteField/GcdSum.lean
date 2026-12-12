/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Cesàro's gcd sum

Writing `gcd(a, b) = ∑_{d ∣ gcd(a, b)} φ(d)` and swapping sums,

`∑_{a, b ≤ N} gcd(a, b) = ∑_{d ≤ N} φ(d) ⌊N/d⌋² ≤ N² ∑_{d ≤ N} 1/d ≤ N² (1 + log N)`.

(The true order is `(6/π²) N² log N`, Cesàro 1885.)

## Main results

* `GcdSum.sum_gcd_eq`: `∑_{a, b ≤ N} gcd(a, b) = ∑_{d ≤ N} φ(d) ⌊N/d⌋²`.
* `GcdSum.sum_gcd_le`: `∑_{a, b ≤ N} gcd(a, b) ≤ N² (1 + log N)`.
-/

open Finset

namespace GcdSum

theorem gcd_eq {N a : ℕ} (ha : a ∈ Ioc 0 N) (b : ℕ) :
    Nat.gcd a b = ∑ d ∈ Ioc 0 N, if d ∣ a ∧ d ∣ b then d.totient else 0 := by
  obtain ⟨ha0, haN⟩ := mem_Ioc.1 ha
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ ha0
  rw [← sum_filter, ← Nat.sum_totient (Nat.gcd a b)]
  congr 1
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_Ioc, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨hd, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos hd.1 ha0, (Nat.le_of_dvd ha0 hd.1).trans haN⟩, hd⟩
  · rintro ⟨-, hd⟩
    exact ⟨hd, hg.ne'⟩

/-- `∑_{a, b ≤ N} gcd(a, b) = ∑_{d ≤ N} φ(d) ⌊N/d⌋²`. -/
theorem sum_gcd_eq (N : ℕ) :
    ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, Nat.gcd a b =
      ∑ d ∈ Ioc 0 N, d.totient * (N / d) ^ 2 := by
  calc ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, Nat.gcd a b
      = ∑ a ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
          if d ∣ a ∧ d ∣ b then d.totient else 0 :=
        sum_congr rfl fun a ha => by
          rw [sum_congr rfl fun b _ => gcd_eq ha b, sum_comm]
    _ = ∑ d ∈ Ioc 0 N, ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
          if d ∣ a ∧ d ∣ b then d.totient else 0 := sum_comm
    _ = ∑ d ∈ Ioc 0 N, d.totient * (N / d) ^ 2 := by
        refine sum_congr rfl fun d _ => ?_
        have : ∀ a, (∑ b ∈ Ioc 0 N, if d ∣ a ∧ d ∣ b then d.totient else 0) =
            if d ∣ a then d.totient * (N / d) else 0 := by
          intro a
          by_cases ha : d ∣ a
          · simp only [ha, true_and, ↓reduceIte]
            rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, smul_eq_mul, mul_comm]
          · simp [ha]
        rw [sum_congr rfl fun a _ => this a, ← sum_filter, sum_const,
          Nat.Ioc_filter_dvd_card_eq_div, smul_eq_mul]
        ring

/-- **Cesàro's gcd sum (upper bound)**: `∑_{a, b ≤ N} gcd(a, b) ≤ N² (1 + log N)`. -/
theorem sum_gcd_le (N : ℕ) :
    ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, (Nat.gcd a b : ℝ) ≤ (N : ℝ) ^ 2 * (1 + Real.log N) := by
  have h := congrArg (fun m : ℕ => (m : ℝ)) (sum_gcd_eq N)
  push_cast at h
  rw [h]
  have hH : ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) ≤ 1 + Real.log N := by
    have := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    have e : Ioc 0 N = Icc 1 N := by ext; simp; omega
    simpa [one_div, e] using this
  calc ∑ d ∈ Ioc 0 N, (d.totient : ℝ) * ((N / d : ℕ) : ℝ) ^ 2
      ≤ ∑ d ∈ Ioc 0 N, (N : ℝ) ^ 2 * (1 / (d : ℝ)) := by
        refine sum_le_sum fun d hd => ?_
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Ioc.1 hd).1
        have h1 : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
        have h2 : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
        have h3 : (0 : ℝ) ≤ ((N / d : ℕ) : ℝ) := Nat.cast_nonneg _
        calc (d.totient : ℝ) * ((N / d : ℕ) : ℝ) ^ 2 ≤ d * ((N : ℝ) / d) ^ 2 := by gcongr
          _ = (N : ℝ) ^ 2 * (1 / (d : ℝ)) := by field_simp
    _ = (N : ℝ) ^ 2 * ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) := by rw [mul_sum]
    _ ≤ (N : ℝ) ^ 2 * (1 + Real.log N) := mul_le_mul_of_nonneg_left hH (by positivity)

end GcdSum
