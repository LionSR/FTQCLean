/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ZetaValues

/-!
# The density of abundant numbers is at most `π²/6 - 1`

`n` is abundant when `σ(n) > 2n`, i.e. when the abundancy `σ(n)/n = ∑_{d ∣ n} 1/d` exceeds `2`.
Swapping sums gives

`∑_{n ≤ N} σ(n)/n = ∑_{d ≤ N} ⌊N/d⌋/d ≤ N ζ(2) = π² N / 6`.

Every `n` contributes at least `1`, and every abundant `n` at least `2`, so

`#{n ≤ N : n abundant} ≤ (π²/6 - 1) N < 0.645 N`.

## Main results

* `AbundantDensity.sum_abundancy_le`: `∑_{n ≤ N} σ(n)/n ≤ π² N / 6`.
* `AbundantDensity.card_abundant_le`: the abundant numbers up to `N` number at most `(π²/6 - 1) N`.
* `AbundantDensity.card_not_abundant_ge`: so at least `(2 - π²/6) N` numbers up to `N` are
  not abundant (deficient or perfect).
-/

open Finset

namespace AbundantDensity

/-- `σ(n)/n = ∑_{d ∣ n} 1/d`. -/
theorem sum_divisors_div (n : ℕ) :
    (∑ d ∈ n.divisors, (d : ℝ)) / n = ∑ d ∈ n.divisors, 1 / (d : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [← Nat.sum_div_divisors n (fun d => (d : ℝ)), sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hdn := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    positivity
  rw [Nat.cast_div hdn hd0]
  field_simp

theorem sum_sum_inv_divisors (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, 1 / (d : ℝ) =
      ∑ d ∈ Ioc 0 N, ((N / d : ℕ) : ℝ) / d := by
  have h : ∀ n ∈ Ioc 0 N, n.divisors = {d ∈ Ioc 0 N | d ∣ n} := by
    intro n hn
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc] at hn ⊢
    constructor
    · rintro ⟨hd, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn.1, (Nat.le_of_dvd hn.1 hd).trans hn.2⟩, hd⟩
    · rintro ⟨-, hd⟩
      exact ⟨hd, by omega⟩
  rw [sum_congr rfl fun n hn => by rw [h n hn, sum_filter], sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
  ring

theorem sum_inv_sq_le (N : ℕ) : ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) ^ 2 ≤ Real.pi ^ 2 / 6 :=
  sum_le_hasSum _ (fun _ _ => by positivity) hasSum_zeta_two

theorem sum_abundancy_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, 1 / (d : ℝ) ≤ Real.pi ^ 2 / 6 * N := by
  rw [sum_sum_inv_divisors]
  calc ∑ d ∈ Ioc 0 N, ((N / d : ℕ) : ℝ) / d ≤ ∑ d ∈ Ioc 0 N, (N : ℝ) * (1 / (d : ℝ) ^ 2) := by
        refine sum_le_sum fun d _ => ?_
        calc ((N / d : ℕ) : ℝ) / d ≤ ((N : ℝ) / d) / d :=
              div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg _)
          _ = (N : ℝ) * (1 / (d : ℝ) ^ 2) := by ring
    _ = N * ∑ d ∈ Ioc 0 N, 1 / (d : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ N * (Real.pi ^ 2 / 6) := mul_le_mul_of_nonneg_left (sum_inv_sq_le N) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem one_add_ind_le (n : ℕ) (hn : 0 < n) :
    1 + (if n.Abundant then 1 else 0 : ℝ) ≤ ∑ d ∈ n.divisors, 1 / (d : ℝ) := by
  have h1 : (1 : ℝ) ≤ ∑ d ∈ n.divisors, 1 / (d : ℝ) := by
    have := single_le_sum (f := fun d : ℕ => 1 / (d : ℝ)) (fun d _ => by positivity)
      (Nat.one_mem_divisors.2 hn.ne')
    simpa using this
  split_ifs with h
  · rw [Nat.abundant_iff_sum_divisors] at h
    rw [← sum_divisors_div]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    have := (Nat.cast_lt (α := ℝ)).2 h
    push_cast at this
    linarith
  · linarith

/-- **Abundant numbers have upper density at most `π²/6 - 1 < 0.65`**:
`#{n ≤ N : n abundant} ≤ (π²/6 - 1) N`. -/
theorem card_abundant_le (N : ℕ) :
    (#{n ∈ Ioc 0 N | n.Abundant} : ℝ) ≤ (Real.pi ^ 2 / 6 - 1) * N := by
  have h := sum_le_sum fun n (hn : n ∈ Ioc 0 N) => one_add_ind_le n (mem_Ioc.1 hn).1
  rw [sum_add_distrib, sum_const, ← sum_filter, sum_const, Nat.card_Ioc] at h
  simp only [nsmul_eq_mul, mul_one, Nat.sub_zero] at h
  have := sum_abundancy_le N
  linarith

/-- **Deficient numbers have lower density at least `2 - π²/6 > 0.35`**:
`#{n ≤ N : n deficient or perfect} ≥ (2 - π²/6) N`. -/
theorem card_not_abundant_ge (N : ℕ) :
    (2 - Real.pi ^ 2 / 6) * N ≤ (#{n ∈ Ioc 0 N | ¬n.Abundant} : ℝ) := by
  have h := card_filter_add_card_filter_not (s := Ioc 0 N) (fun n => n.Abundant)
  rw [Nat.card_Ioc, Nat.sub_zero] at h
  have h' : (#{n ∈ Ioc 0 N | n.Abundant} : ℝ) + #{n ∈ Ioc 0 N | ¬n.Abundant} = N := by
    exact_mod_cast h
  have := card_abundant_le N
  linarith

end AbundantDensity
