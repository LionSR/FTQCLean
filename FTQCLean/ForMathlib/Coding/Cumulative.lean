/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.BallGrowth

/-!
# Moment comparison from cumulative Hamming bounds

A decreasing exponential on a finite list of costs is a nonnegative
combination of lower-threshold tests. Consequently it is enough to
bound all cumulative masses by the Hamming-ball profile. The costs
may have arbitrary multiplicities and need not themselves be weights.
-/

open Finset

private theorem threshold_sum {N a : ℕ} (h : a ≤ N) (x : ℝ) :
    (∑ j ∈ range N, if a ≤ j then x ^ j - x ^ (j + 1) else 0) + x ^ N = x ^ a := by
  induction N with
  | zero => simp [show a = 0 by omega]
  | succ n ih =>
    rcases (Nat.le_succ_iff.mp h) with h | rfl
    · rw [sum_range_succ, ite_eq_left h, add_assoc, sub_add_cancel]
      exact ih h
    rw [sum_eq_zero, zero_add]
    exact fun j hj => ite_eq_right (by have := mem_range.mp hj; omega)

private theorem weighted_sum_eq {ι : Type*} (S : Finset ι) (a : ι → ℕ) (f : ι → ℝ)
    {N : ℕ} (ha : ∀ i ∈ S, a i ≤ N) (x : ℝ) :
    ∑ i ∈ S, x ^ a i * f i =
      (∑ j ∈ range N, (x ^ j - x ^ (j + 1)) * ∑ i ∈ S with a i ≤ j, f i) +
        x ^ N * ∑ i ∈ S with a i ≤ N, f i := by
  simp only [sum_filter, Finset.mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [ite_eq_left (ha i hi), ← threshold_sum (ha i hi) x, add_mul, sum_mul]
  simp only [ite_mul, mul_ite, mul_zero, zero_mul]

/-- Cumulative domination controls any decreasing exponential moment.
Normalization and independence are unnecessary. -/
theorem Finset.sum_pow_mul_le_of_cumulative {ι κ : Type*} {S : Finset ι} {T : Finset κ}
    {a : ι → ℕ} {b : κ → ℕ} {f : ι → ℝ} {g : κ → ℝ}
    (h : ∀ j, ∑ i ∈ S with a i ≤ j, f i ≤ ∑ k ∈ T with b k ≤ j, g k)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∑ i ∈ S, x ^ a i * f i ≤ ∑ k ∈ T, x ^ b k * g k := by
  let N := max (S.sup a) (T.sup b)
  have ha (i) (hi : i ∈ S) : a i ≤ N := (le_sup hi).trans (le_max_left ..)
  have hb (k) (hk : k ∈ T) : b k ≤ N := (le_sup hk).trans (le_max_right ..)
  rw [weighted_sum_eq S a f ha x, weighted_sum_eq T b g hb x]
  refine add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) ?_)
    (mul_le_mul_of_nonneg_left (h N) (by positivity))
  exact sub_nonneg.mpr (pow_le_pow_of_le_one hx hx' (Nat.le_succ _))

/-- If the mass below every radius is bounded by the volume on
`n` coordinates times `Z`, then the generating function is bounded
by the full Hamming enumerator times the same `Z`. -/
theorem sum_pow_mul_le_of_hammingBallCard {ι : Type*} (S : Finset ι)
    (a : ι → ℕ) (f : ι → ℝ) (q n : ℕ) {Z x : ℝ}
    (h : ∀ j, ∑ i ∈ S with a i ≤ j, f i ≤ (hammingBallCard q n j : ℝ) * Z)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∑ i ∈ S, x ^ a i * f i ≤ (1 + ((q - 1 : ℕ) : ℝ) * x) ^ n * Z := by
  let w (k : ℕ) := ((q - 1 : ℕ) : ℝ) ^ k * (n.choose k : ℝ)
  have hh (j : ℕ) :
      ∑ i ∈ S with a i ≤ j, f i ≤ ∑ k ∈ range (n + 1) with k ≤ j, w k * Z := by
    refine (h j).trans_eq ?_
    rw [hammingBallCard, Nat.cast_sum, sum_mul]
    simp only [Nat.cast_mul, Nat.cast_pow]
    refine (sum_subset (s₁ := (range (n + 1)).filter (· ≤ j))
      (s₂ := range (j + 1)) (fun k hk => mem_range.mpr (Nat.lt_succ_of_le
        (mem_filter.mp hk).2)) ?_).symm
    intro k hk hne
    have ht := mem_range.mp hk
    have hk' : n < k := by
      simp only [mem_filter, mem_range] at hne
      omega
    simp [Nat.choose_eq_zero_of_lt hk']
  refine (sum_pow_mul_le_of_cumulative (b := id) hh hx hx').trans_eq ?_
  rw [add_comm (1 : ℝ), add_pow, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  simp only [w, id, one_pow, mul_one, mul_pow]
  ring
