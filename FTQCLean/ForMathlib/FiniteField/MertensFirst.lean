/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Mertens' first theorem

We prove, with explicit constants, that for every `N ≥ 1`
`log N - 3 ≤ ∑_{p ≤ N} log p / p ≤ log N + log 4`,
hence `|∑_{p ≤ N} log p / p - log N| ≤ 3`.

The proof compares two expressions for `log N!`:

* Legendre: `log N! = ∑_{p ≤ N} v_p(N!) log p` (`log_factorial_eq`) with
  `N/p - 1 ≤ v_p(N!) ≤ N/(p-1) = N/p + N/(p(p-1))`;
* Stirling-type bounds `N log N - N ≤ log N! ≤ N log N` (from mathlib);
* Chebyshev's bound `θ(N) ≤ N log 4` (from mathlib);
* the elementary telescoping estimate `∑_{2 ≤ n ≤ N} log n / (n (n-1)) ≤ 2`
  (`sum_Icc_le`), using `f(m) = (log m + 2)/m`.

## Main results

* `Mertens.sum_log_div_le`: `∑_{p ≤ N} log p / p ≤ log N + log 4`.
* `Mertens.le_sum_log_div`: `log N - 3 ≤ ∑_{p ≤ N} log p / p`.
* `Mertens.abs_sum_log_div_sub_log_le`: `|∑_{p ≤ N} log p / p - log N| ≤ 3`.
-/

open Finset Real Nat

namespace Mertens

/-- `log N! = ∑_{p ≤ N} v_p(N!) log p`. -/
theorem log_factorial_eq (N : ℕ) :
    Real.log (N ! : ℕ) = ∑ p ∈ primesLE N, ((N !).factorization p : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun _ _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  rw [mem_primesLE]
  exact ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩

lemma factorization_ge {N p : ℕ} (hp : p.Prime) (hpN : p ≤ N) :
    N / p ≤ (N !).factorization p := by
  rw [factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    rw [mem_Ico]
    exact ⟨le_rfl, Nat.succ_le_succ (Nat.log_pos hp.one_lt hpN)⟩
  have := single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

lemma real_factorization_ge {N p : ℕ} (hp : p.Prime) (hpN : p ≤ N) :
    (N : ℝ) / p - 1 ≤ (N !).factorization p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h := factorization_ge hp hpN
  have h2 : N < N / p * p + p := Nat.lt_div_mul_add hp.pos
  have h3 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h2
  have h4 : ((N / p : ℕ) : ℝ) ≤ (N !).factorization p := by exact_mod_cast h
  rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
  nlinarith

lemma real_factorization_le {N p : ℕ} (hp : p.Prime) :
    ((N !).factorization p : ℝ) ≤ N / p + N / (p * (p - 1)) := by
  have h := factorization_factorial_le_div_pred hp N
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hc : (((p - 1 : ℕ)) : ℝ) = p - 1 := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have h2 : ((N !).factorization p : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) :=
    (by exact_mod_cast h : ((N !).factorization p : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ)).trans
      (Nat.cast_div_le)
  rw [hc] at h2
  have e : (N : ℝ) / (p - 1) = N / p + N / (p * (p - 1)) := by
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    have : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- The telescoping bound behind `∑ log n / (n (n-1)) ≤ 2`. -/
lemma step {m : ℝ} (hm : 1 ≤ m) :
    Real.log (m + 1) / ((m + 1) * m) ≤
      (Real.log m + 2) / m - (Real.log (m + 1) + 2) / (m + 1) := by
  have hm0 : 0 < m := by linarith
  have hl : Real.log (m + 1) - Real.log m ≤ 1 / m := by
    rw [← Real.log_div (by linarith) hm0.ne']
    have := Real.log_le_sub_one_of_pos (x := (m + 1) / m) (by positivity)
    have e : (m + 1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  have hk : (m + 1) * (Real.log (m + 1) - Real.log m) ≤ 2 := by
    have : (m + 1) * (1 / m) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hm0]; linarith
    nlinarith
  have e : (Real.log m + 2) / m - (Real.log (m + 1) + 2) / (m + 1) =
      ((m + 1) * (Real.log m + 2) - m * (Real.log (m + 1) + 2)) / ((m + 1) * m) := by
    field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  nlinarith

lemma sum_Icc_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 2 N, Real.log n / (n * (n - 1)) ≤ 2 - (Real.log N + 2) / N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), sum_insert (by simp)]
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have := step hN'
    push_cast
    have e : ((N : ℝ) + 1) * ((N : ℝ) + 1 - 1) = ((N : ℝ) + 1) * N := by ring
    rw [e]
    linarith

lemma sum_primes_le_two (N : ℕ) :
    ∑ p ∈ primesLE N, Real.log p / (p * (p - 1)) ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [primesLE_zero]
  have hsub : primesLE N ⊆ Icc 2 N := by
    intro p hp
    rw [mem_primesLE] at hp
    rw [mem_Icc]
    exact ⟨hp.2.two_le, hp.1⟩
  have hnn : ∀ n ∈ Icc 2 N, n ∉ primesLE N → 0 ≤ Real.log n / (n * (n - 1)) := by
    intro n hn _
    rw [mem_Icc] at hn
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    have : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
    have : 0 ≤ (n : ℝ) * (n - 1) := by nlinarith
    positivity
  refine (sum_le_sum_of_subset_of_nonneg hsub hnn).trans ?_
  refine (sum_Icc_le N hN).trans ?_
  have : 0 ≤ (Real.log N + 2) / N := by
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    positivity
  linarith

lemma log_factorial_le (N : ℕ) (hN : 1 ≤ N) : Real.log (N ! : ℕ) ≤ N * Real.log N := by
  have h := Real.sum_log_le' (x := N) (by exact_mod_cast hN)
  rw [Nat.floor_natCast, Real.sum_log_eq_log_factorial] at h
  exact h

lemma le_log_factorial (N : ℕ) : N * Real.log N - N ≤ Real.log (N ! : ℕ) := by
  have h := Real.le_sum_log_nat N
  rw [Real.sum_log_eq_log_factorial] at h
  exact h

/-- **Mertens' first theorem**, upper half: `∑_{p ≤ N} log p / p ≤ log N + log 4`. -/
theorem sum_log_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hθ := Chebyshev.theta_le_log4_mul_x (x := N) hN0.le
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hθ
  have h1 : ∑ p ∈ primesLE N, ((N : ℝ) / p - 1) * Real.log p ≤ Real.log (N ! : ℕ) := by
    rw [log_factorial_eq]
    refine sum_le_sum fun p hp => ?_
    rw [mem_primesLE] at hp
    have := real_factorization_ge hp.2 hp.1
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    nlinarith
  have e : ∑ p ∈ primesLE N, ((N : ℝ) / p - 1) * Real.log p =
      N * ∑ p ∈ primesLE N, Real.log p / p - ∑ p ∈ primesLE N, Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    ring
  rw [e] at h1
  have h2 := log_factorial_le N hN
  have h3 : (N : ℝ) * ∑ p ∈ primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left h3 hN0

/-- **Mertens' first theorem**, lower half: `log N - 3 ≤ ∑_{p ≤ N} log p / p`. -/
theorem le_sum_log_div (N : ℕ) (hN : 1 ≤ N) :
    Real.log N - 3 ≤ ∑ p ∈ primesLE N, Real.log p / p := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : Real.log (N ! : ℕ) ≤ ∑ p ∈ primesLE N, ((N : ℝ) / p + N / (p * (p - 1))) *
      Real.log p := by
    rw [log_factorial_eq]
    refine sum_le_sum fun p hp => ?_
    rw [mem_primesLE] at hp
    have := real_factorization_le (N := N) hp.2
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    nlinarith
  have e : ∑ p ∈ primesLE N, ((N : ℝ) / p + N / (p * (p - 1))) * Real.log p =
      N * ∑ p ∈ primesLE N, Real.log p / p +
        N * ∑ p ∈ primesLE N, Real.log p / (p * (p - 1)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    ring
  rw [e] at h1
  have h2 := le_log_factorial N
  have h3 := sum_primes_le_two N
  have h4 : (N : ℝ) * (Real.log N - 3) ≤ N * ∑ p ∈ primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left h4 hN0

/-- **Mertens' first theorem**: `|∑_{p ≤ N} log p / p - log N| ≤ 3`. -/
theorem abs_sum_log_div_sub_log_le (N : ℕ) (hN : 1 ≤ N) :
    |∑ p ∈ primesLE N, Real.log p / p - Real.log N| ≤ 3 := by
  have h1 := sum_log_div_le N hN
  have h2 := le_sum_log_div N hN
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (x := 4) (by norm_num)
    linarith
  rw [abs_le]
  constructor <;> linarith

end Mertens
