/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Cast.Order.Field

/-!
# `Ω(n) - ω(n)` is bounded on average

`Ω(n)` counts prime factors with multiplicity and `ω(n)` without. Their difference counts the
prime powers `pⁱ ∣ n` with `i ≥ 2`, so

`∑_{n ≤ N} (Ω(n) - ω(n)) = ∑_{p ≤ N} ∑_{i ≥ 2} ⌊N/pⁱ⌋ ≤ N ∑_p 1/(p(p-1)) ≤ N`.

Combined with `∑_{n ≤ N} ω(n) = N log log N + O(N)` (`HardyRamanujan`), the same holds for `Ω`.

## Main results

* `OmegaExcess.cardFactors_eq`: `Ω(n) = ω(n) + #{(p, i) : i ≥ 2, pⁱ ∣ n}` for `n ≤ N`.
* `OmegaExcess.sum_excess`: the excess summed over `n ≤ N` is `∑_{p ≤ N} ∑_{i ≥ 2} ⌊N/pⁱ⌋`.
* `OmegaExcess.sum_cardFactors_le`: `∑_{n ≤ N} Ω(n) ≤ ∑_{n ≤ N} ω(n) + N`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.omega ArithmeticFunction.Omega

namespace OmegaExcess

theorem cardFactors_eq_sum (n : ℕ) : Ω n = ∑ p ∈ n.primeFactors, n.factorization p := by
  rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

theorem cardDistinctFactors_eq_card (n : ℕ) : ω n = #n.primeFactors := by
  rw [cardDistinctFactors_apply, ← List.card_toFinset]
  rfl

/-- The higher prime powers dividing `n`: `#{(p, i) : p ≤ N prime, 2 ≤ i ≤ N, pⁱ ∣ n}`. -/
def excess (N n : ℕ) : ℕ := ∑ p ∈ Nat.primesLE N, #{i ∈ Ico 2 (N + 1) | p ^ i ∣ n}

theorem factorization_eq {N n p : ℕ} (hn : n ∈ Ioc 0 N) (hp : p.Prime) (hpn : p ∣ n) :
    n.factorization p = 1 + #{i ∈ Ico 2 (N + 1) | p ^ i ∣ n} := by
  obtain ⟨h0, hN⟩ := mem_Ioc.1 hn
  have hlt : n < p ^ (N + 1) := by
    calc n ≤ N := hN
      _ < 2 ^ (N + 1) := by
          have := Nat.lt_two_pow_self (n := N)
          rw [pow_succ]
          omega
      _ ≤ p ^ (N + 1) := Nat.pow_le_pow_left hp.two_le _
  rw [Nat.factorization_eq_card_pow_dvd_of_lt hp h0 hlt]
  have e : Ico 1 (N + 1) = insert 1 (Ico 2 (N + 1)) := by
    ext i
    simp only [mem_Ico, mem_insert]
    omega
  rw [e, filter_insert, ite_eq_left_of_eq_true _ _ (eq_true (by simpa using hpn)),
    card_insert_of_notMem (by simp)]
  ring

theorem cardFactors_eq {N n : ℕ} (hn : n ∈ Ioc 0 N) : Ω n = ω n + excess N n := by
  obtain ⟨h0, hN⟩ := mem_Ioc.1 hn
  rw [cardFactors_eq_sum, cardDistinctFactors_eq_card, card_eq_sum_ones, excess]
  have hsub : n.primeFactors ⊆ Nat.primesLE N := fun p hp => by
    rw [Nat.mem_primeFactors] at hp
    exact Nat.mem_primesLE.2 ⟨(Nat.le_of_dvd h0 hp.2.1).trans hN, hp.1⟩
  rw [← sum_subset hsub fun p _ hp => ?_, ← sum_add_distrib]
  · refine sum_congr rfl fun p hp => ?_
    rw [Nat.mem_primeFactors] at hp
    exact factorization_eq hn hp.1 hp.2.1
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun i hi hpi => hp ?_)
    have hi2 : 2 ≤ i := (mem_Ico.1 hi).1
    have hpr := (Nat.mem_primesLE.1 ‹p ∈ Nat.primesLE N›).2
    exact Nat.mem_primeFactors.2 ⟨hpr, (dvd_pow_self p (by omega)).trans hpi, by omega⟩

theorem sum_excess (N : ℕ) :
    ∑ n ∈ Ioc 0 N, excess N n =
      ∑ p ∈ Nat.primesLE N, ∑ i ∈ Ico 2 (N + 1), N / p ^ i := by
  unfold excess
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, ← card_eq_sum_ones, Nat.Ioc_filter_dvd_card_eq_div]

theorem sum_inv_mul_pred (N : ℕ) :
    ∑ m ∈ Ico 2 (N + 2), 1 / ((m : ℝ) * (m - 1)) = 1 - 1 / (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Ico_succ_top (by omega), ih]
    push_cast
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h3 : (N : ℝ) + 2 ≠ 0 := by positivity
    have h4 : (N : ℝ) + 2 - 1 = N + 1 := by ring
    rw [h4]
    field_simp
    ring

theorem geom_le {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ i ∈ Ico 2 K, 1 / (p : ℝ) ^ i ≤ 1 / ((p : ℝ) * (p - 1)) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hx0 : 0 ≤ 1 / (p : ℝ) := by positivity
  have hx1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have := geom_sum_Ico_le_of_lt_one hx0 hx1 (m := 2) (n := K)
  simp only [one_div_pow] at this
  calc ∑ i ∈ Ico 2 K, 1 / (p : ℝ) ^ i ≤ 1 / (p : ℝ) ^ 2 / (1 - 1 / p) := by
        simpa [one_div] using this
    _ = 1 / ((p : ℝ) * (p - 1)) := by
        have : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp

/-- **`Ω` exceeds `ω` by at most `1` on average**: `∑_{n ≤ N} Ω(n) ≤ ∑_{n ≤ N} ω(n) + N`. -/
theorem sum_cardFactors_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (Ω n : ℝ) ≤ ∑ n ∈ Ioc 0 N, (ω n : ℝ) + N := by
  rw [sum_congr rfl fun n hn => by rw [cardFactors_eq hn]]
  simp only [Nat.cast_add, sum_add_distrib]
  gcongr
  rw [← Nat.cast_sum, sum_excess]
  push_cast
  calc ∑ p ∈ Nat.primesLE N, ∑ i ∈ Ico 2 (N + 1), ((N / p ^ i : ℕ) : ℝ)
      ≤ ∑ p ∈ Nat.primesLE N, (N : ℝ) * (1 / ((p : ℝ) * (p - 1))) := by
        refine sum_le_sum fun p hp => ?_
        have hp2 := (Nat.mem_primesLE.1 hp).2.two_le
        calc ∑ i ∈ Ico 2 (N + 1), ((N / p ^ i : ℕ) : ℝ)
            ≤ ∑ i ∈ Ico 2 (N + 1), (N : ℝ) * (1 / (p : ℝ) ^ i) :=
              sum_le_sum fun i _ => by
                rw [← div_eq_mul_one_div]
                exact_mod_cast Nat.cast_div_le
          _ ≤ (N : ℝ) * (1 / ((p : ℝ) * (p - 1))) := by
              rw [← mul_sum]
              exact mul_le_mul_of_nonneg_left (geom_le hp2 _) (Nat.cast_nonneg _)
    _ ≤ ∑ m ∈ Ico 2 (N + 2), (N : ℝ) * (1 / ((m : ℝ) * (m - 1))) := by
        refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun m hm _ => ?_
        · have := Nat.mem_primesLE.1 hp
          exact mem_Ico.2 ⟨this.2.two_le, by omega⟩
        · have : (2 : ℝ) ≤ m := by exact_mod_cast (mem_Ico.1 hm).1
          have : (0 : ℝ) ≤ m - 1 := by linarith
          positivity
    _ = N * (1 - 1 / (N + 1)) := by rw [← mul_sum, sum_inv_mul_pred]
    _ ≤ N := by
        have : (0 : ℝ) ≤ 1 / (N + 1) := by positivity
        nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

end OmegaExcess
