/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.DominatingSet
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field

/-!
# Sets with distinct subset sums

A family `a : ι → ℕ` of `k` numbers has *distinct subset sums* if `S ↦ ∑_{i ∈ S} a i` is
injective on subsets of `ι`.

**Theorem** (`DistinctSums.three_mul_two_pow_le`; Erdős and Moser, see Alon–Spencer §4.1). If `k`
numbers at most `n` have distinct subset sums, then `3 · 2^k ≤ 8 n √k + 4`; so `n ≥ c 2^k / √k`.

**Proof** (the second moment method). Let `σ(S) = ∑_{i ∈ S} a i` for a uniformly random `S` and
`μ = ∑ a / 2`. Writing `σ(S) - μ = ∑ a i (1_S(i) - 1/2)`, the cross terms have mean zero and
`(1_S(i) - 1/2)² = 1/4`, so `E (σ - μ)² = ∑ a i² / 4 ≤ k n² / 4`
(`DistinctSums.sum_weight_mul_sq`). By Chebyshev's inequality at least `3/4` of the `2^k` sums
lie within `n √k` of `μ`; being distinct natural numbers, they are at most `2 n √k + 1` in number.

The expectation is the average with the weights of `DominatingSet.weight` at `p = 1/2`.

## References

* P. Erdős, *Problems and results in additive number theory*, Colloque sur la Théorie des Nombres
  (1955).
* N. Alon and J. H. Spencer, *The Probabilistic Method*, §4.1.
-/

open Finset DominatingSet

namespace DistinctSums

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two distinct elements both lie in `X` with probability `p²`. -/
theorem sum_weight_mem_mem (p : ℝ) {i j : ι} (hij : i ≠ j) :
    ∑ X : Finset ι, (if i ∈ X ∧ j ∈ X then weight p X else 0) = p ^ 2 := by
  have h : ∀ X : Finset ι, (if i ∈ X ∧ j ∈ X then weight p X else 0) =
      weight p X - (if Disjoint X {i} then weight p X else 0) -
        (if Disjoint X {j} then weight p X else 0) +
          (if Disjoint X {i, j} then weight p X else 0) := fun X => by
    by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [hi, hj]
  rw [sum_congr rfl fun X _ => h X, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_weight,
    sum_weight_disjoint, sum_weight_disjoint, sum_weight_disjoint]
  simp only [card_singleton, card_pair hij]
  ring

/-- The centred indicator `1_X(i) - 1/2`. -/
noncomputable def e (i : ι) (X : Finset ι) : ℝ := (if i ∈ X then 1 else 0) - 1 / 2

theorem sum_weight_e_mul_e (i j : ι) :
    ∑ X : Finset ι, weight (1 / 2) X * (e i X * e j X) = if i = j then 1 / 4 else 0 := by
  by_cases hij : i = j
  · subst hij
    have : ∀ X : Finset ι, weight (1 / 2) X * (e i X * e i X) = weight (1 / 2) X / 4 := fun X => by
      unfold e; split_ifs <;> ring
    rw [sum_congr rfl fun X _ => this X, ← sum_div, sum_weight]
    simp
  · have : ∀ X : Finset ι, weight (1 / 2) X * (e i X * e j X) =
        (if i ∈ X ∧ j ∈ X then weight (1 / 2) X else 0) -
          (if i ∈ X then weight (1 / 2) X else 0) / 2 -
            (if j ∈ X then weight (1 / 2) X else 0) / 2 + weight (1 / 2) X / 4 := fun X => by
      unfold e; by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp [hi, hj] <;> ring
    rw [sum_congr rfl fun X _ => this X, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
      ← sum_div, ← sum_div, ← sum_div, sum_weight_mem_mem _ hij, sum_weight_mem, sum_weight_mem,
      sum_weight]
    simp only [hij, ↓reduceIte]
    ring

omit [DecidableEq ι] in
/-- **Second moment.** `E (σ - μ)² = ∑ a i² / 4`. -/
theorem sum_weight_mul_sq (a : ι → ℝ) :
    ∑ X : Finset ι, weight (1 / 2) X * (∑ i ∈ X, a i - (∑ i, a i) / 2) ^ 2 =
      (∑ i, a i ^ 2) / 4 := by
  classical
  have hx : ∀ X : Finset ι, ∑ i ∈ X, a i - (∑ i, a i) / 2 = ∑ i, a i * e i X := fun X => by
    simp only [e, mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_div]
    simp only [mul_one_div]
  have : ∀ X : Finset ι, weight (1 / 2) X * (∑ i ∈ X, a i - (∑ i, a i) / 2) ^ 2 =
      ∑ i, ∑ j, a i * a j * (weight (1 / 2) X * (e i X * e j X)) := fun X => by
    rw [hx, sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    ring
  rw [sum_congr rfl fun X _ => this X, sum_comm, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, sum_weight_e_mul_e]
  simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Distinct natural numbers within distance `r` of `μ` are at most `2 r + 1` in number. -/
theorem card_le_of_dist (T : Finset ℕ) {μ r : ℝ} (hr : 0 ≤ r)
    (hT : ∀ m ∈ T, |(m : ℝ) - μ| ≤ r) : (#T : ℝ) ≤ 2 * r + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp; linarith
  have hsub : T ⊆ Icc (T.min' hne) (T.max' hne) := fun m hm =>
    mem_Icc.2 ⟨min'_le T m hm, le_max' T m hm⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have h1 := abs_le.1 (hT _ (min'_mem T hne))
  have h2 := abs_le.1 (hT _ (max'_mem T hne))
  have hle : T.min' hne ≤ T.max' hne := min'_le T _ (max'_mem T hne)
  have : (#T : ℝ) ≤ (T.max' hne : ℝ) - T.min' hne + 1 := by
    have : #T + T.min' hne ≤ T.max' hne + 1 := by omega
    have : (#T : ℝ) + T.min' hne ≤ T.max' hne + 1 := by exact_mod_cast this
    linarith
  linarith [h1.1, h2.2]

omit [DecidableEq ι] in
/-- **Erdős–Moser.** If `k` numbers at most `n` have distinct subset sums, then
`3 · 2^k ≤ 8 n √k + 4`. -/
theorem three_mul_two_pow_le {a : ι → ℕ} {n : ℕ} (ha : ∀ i, a i ≤ n)
    (hinj : Function.Injective fun X : Finset ι => ∑ i ∈ X, a i) :
    3 * (2 : ℝ) ^ Fintype.card ι ≤ 8 * n * Real.sqrt (Fintype.card ι) + 4 := by
  classical
  set k := Fintype.card ι
  set μ : ℝ := (∑ i, (a i : ℝ)) / 2
  set D : Finset ι → ℝ := fun X => ((∑ i ∈ X, a i : ℕ) : ℝ) - μ
  have hw : ∀ X : Finset ι, weight (1 / 2 : ℝ) X = 1 / 2 ^ k := fun X => by
    unfold weight
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
      show #X + (Fintype.card ι - #X) = k by have := card_le_univ X; omega, one_div_pow]
  have hvar : ∑ X : Finset ι, D X ^ 2 ≤ 2 ^ k * (k * n ^ 2) / 4 := by
    have h := sum_weight_mul_sq (fun i => (a i : ℝ))
    simp only [hw, ← mul_sum] at h
    have h' : ∑ X : Finset ι, D X ^ 2 = 2 ^ k * ((∑ i, (a i : ℝ) ^ 2) / 4) := by
      rw [← h, ← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
      refine sum_congr rfl fun X _ => ?_
      simp only [D, μ, Nat.cast_sum]
    rw [h']
    have : ∑ i, (a i : ℝ) ^ 2 ≤ k * n ^ 2 := by
      calc ∑ i, (a i : ℝ) ^ 2 ≤ ∑ _i : ι, (n : ℝ) ^ 2 :=
            sum_le_sum fun i _ => pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast ha i) 2
        _ = k * n ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith
  set L : ℝ := n * Real.sqrt k
  have hL : 0 ≤ L := by positivity
  have hL2 : L ^ 2 = k * n ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  set good := (univ : Finset (Finset ι)).filter fun X => D X ^ 2 ≤ L ^ 2
  -- the good sums are distinct naturals close to `μ`
  have hgood : (#good : ℝ) ≤ 2 * L + 1 := by
    have himg := card_le_of_dist (good.image fun X => ∑ i ∈ X, a i) (μ := μ) hL
      (fun m hm => by
        obtain ⟨X, hX, rfl⟩ := mem_image.1 hm
        have := (mem_filter.1 hX).2
        exact abs_le_of_sq_le_sq' this hL |> fun h => abs_le.2 h)
    rwa [card_image_of_injective _ hinj] at himg
  -- Chebyshev: the bad sets are at most a quarter
  have hbad : (#(univ.filter fun X : Finset ι => ¬ D X ^ 2 ≤ L ^ 2) : ℝ) * L ^ 2 ≤
      2 ^ k * (k * n ^ 2) / 4 := by
    refine le_trans ?_ hvar
    rw [← nsmul_eq_mul, ← sum_const]
    calc ∑ _X ∈ univ.filter (fun X : Finset ι => ¬ D X ^ 2 ≤ L ^ 2), L ^ 2
        ≤ ∑ X ∈ univ.filter (fun X : Finset ι => ¬ D X ^ 2 ≤ L ^ 2), D X ^ 2 :=
          sum_le_sum fun X hX => (not_le.1 (mem_filter.1 hX).2).le
      _ ≤ ∑ X, D X ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          fun X _ _ => sq_nonneg _
  have htot : (#good : ℝ) + #(univ.filter fun X : Finset ι => ¬ D X ^ 2 ≤ L ^ 2) = 2 ^ k := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Finset ι)))
      (fun X => D X ^ 2 ≤ L ^ 2)
    rw [card_univ, Fintype.card_finset] at this
    exact_mod_cast this
  rcases (sq_nonneg L).lt_or_eq with hpos | hzero
  · -- `L > 0`
    rw [← hL2] at hbad
    have : (#(univ.filter fun X : Finset ι => ¬ D X ^ 2 ≤ L ^ 2) : ℝ) ≤ 2 ^ k / 4 :=
      le_of_mul_le_mul_right (by linarith) hpos
    have hsq : (0 : ℝ) ≤ Real.sqrt k := Real.sqrt_nonneg _
    simp only [L] at hgood
    nlinarith
  · -- `L = 0`: all sums agree, so `k = 0`
    have hL0 : L = 0 := by nlinarith
    have hk : k = 0 := by
      rcases mul_eq_zero.1 hL0 with hn | hk
      · have hn' : n = 0 := by exact_mod_cast hn
        by_contra hk
        obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hk)
        have := @hinj ∅ {i} (by simp [Nat.le_zero.1 (hn' ▸ ha i)])
        exact (singleton_nonempty i).ne_empty this.symm
      · rwa [Real.sqrt_eq_zero (Nat.cast_nonneg _), Nat.cast_eq_zero] at hk
    rw [hk]
    norm_num

end DistinctSums
