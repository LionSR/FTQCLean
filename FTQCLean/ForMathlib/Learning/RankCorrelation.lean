/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Inversions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field

/-!
# Rank correlation: Spearman's `ρ` and Kendall's `τ`

Two rankings of `n` items differ by a permutation `σ`; item `i` has rank `i + 1` in the first
and `σ i + 1` in the second.

* `RankCorrelation.spearman_eq` (**Spearman's formula**): the Pearson correlation of the two
  rank vectors is `ρ = 1 - 6 ∑ᵢ dᵢ² / (n (n² - 1))`, where `dᵢ = (i + 1) - (σ i + 1)`.
* `RankCorrelation.spearman_one`: `ρ = 1` for identical rankings.
* `RankCorrelation.kendall_eq` (**Kendall's `τ`**): the normalized number of concordant minus
  discordant pairs is `τ = 1 - 4 inv(σ) / (n (n - 1))`, where `inv` counts inversions.
* `RankCorrelation.kendall_one`, `RankCorrelation.kendall_rev`, `RankCorrelation.kendall_mem`:
  `τ = 1` for identical rankings, `-1` for reversed ones, and always `-1 ≤ τ ≤ 1`.
* `RankCorrelation.sum_kendall`: averaged over all `n!` permutations, `τ` is `0`.

## References

* C. Spearman, *The proof and measurement of association between two things*, Amer. J. Psychol.
  15 (1904), 72–101.
* M. G. Kendall, *A new measure of rank correlation*, Biometrika 30 (1938), 81–93.
-/

open Finset Equiv

namespace RankCorrelation

variable {n : ℕ}

/-- The covariance (unnormalized) of two samples. -/
noncomputable def cov (x y : Fin n → ℝ) : ℝ :=
  ∑ i, (x i - (∑ j, x j) / n) * (y i - (∑ j, y j) / n)

/-- The Pearson correlation of two samples. -/
noncomputable def corr (x y : Fin n → ℝ) : ℝ := cov x y / Real.sqrt (cov x x * cov y y)

theorem cov_eq (x y : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    cov x y = ∑ i, x i * y i - (∑ i, x i) * (∑ i, y i) / n := by
  simp only [cov, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The ranks `1, …, n`. -/
def rank (i : Fin n) : ℝ := i + 1

theorem sum_rank (n : ℕ) : ∑ i : Fin n, rank i = n * (n + 1) / 2 := by
  simp only [rank, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) + 1)]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_rank_sq (n : ℕ) : ∑ i : Fin n, rank i ^ 2 = n * (n + 1) * (2 * n + 1) / 6 := by
  simp only [rank, Fin.sum_univ_eq_sum_range (fun i => ((i : ℝ) + 1) ^ 2)]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_rank_perm (σ : Perm (Fin n)) (f : ℝ → ℝ) :
    ∑ i : Fin n, f (rank (σ i)) = ∑ i : Fin n, f (rank i) :=
  Equiv.sum_comp σ fun i => f (rank i)

theorem sum_rank_comp (σ : Perm (Fin n)) : ∑ i, rank (σ i) = ∑ i : Fin n, rank i :=
  Equiv.sum_comp σ rank

theorem sum_rank_comp_sq (σ : Perm (Fin n)) : ∑ i, rank (σ i) ^ 2 = ∑ i : Fin n, rank i ^ 2 :=
  Equiv.sum_comp σ fun i => rank i ^ 2

/-- The variance (unnormalized) of the ranks: `n (n² - 1) / 12`. -/
theorem cov_rank (σ : Perm (Fin n)) (hn : 0 < n) :
    cov (fun i => rank (σ i)) (fun i => rank (σ i)) = n * ((n : ℝ) ^ 2 - 1) / 12 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [cov_eq _ _ hn']
  simp only [← sq, sum_rank_comp, sum_rank_comp_sq, sum_rank_sq, sum_rank]
  field_simp
  ring

/-- **Spearman's formula.** -/
theorem spearman_eq (σ : Perm (Fin n)) (hn : 2 ≤ n) :
    corr rank (fun i => rank (σ i)) =
      1 - 6 * (∑ i, (rank i - rank (σ i)) ^ 2) / (n * ((n : ℝ) ^ 2 - 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hV : (0 : ℝ) < n * ((n : ℝ) ^ 2 - 1) := by nlinarith
  have hn21 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h1 := cov_rank (n := n) 1 (by omega)
  have h2 := cov_rank σ (by omega)
  simp only [Perm.one_apply] at h1
  have hrank : (fun i : Fin n => rank i) = rank := rfl
  rw [hrank] at h1
  rw [corr, h1, h2, Real.sqrt_mul_self (by positivity), cov_eq _ _ hn0]
  have hd : ∑ i, (rank i - rank (σ i)) ^ 2 =
      2 * (n * (n + 1) * (2 * n + 1) / 6) - 2 * ∑ i, rank i * rank (σ i) := by
    have : ∀ i, (rank i - rank (σ i)) ^ 2 = rank i ^ 2 + rank (σ i) ^ 2 -
        2 * (rank i * rank (σ i)) := fun i => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_rank_comp_sq,
      sum_rank_sq]
    ring
  rw [hd, sum_rank_comp]
  simp only [sum_rank]
  field_simp
  ring

theorem spearman_one (hn : 2 ≤ n) : corr rank (fun i : Fin n => rank i) = 1 := by
  have := spearman_eq (1 : Perm (Fin n)) hn
  simpa using this

/-- Kendall's `τ`: concordant minus discordant pairs, normalized by the number of pairs. -/
noncomputable def kendall (σ : Perm (Fin n)) : ℝ :=
  (∑ p ∈ Inversions.pairs n, if σ p.1 < σ p.2 then (1 : ℝ) else -1) / (Inversions.pairs n).card

theorem sum_sign (σ : Perm (Fin n)) :
    ∑ p ∈ Inversions.pairs n, (if σ p.1 < σ p.2 then (1 : ℝ) else -1) =
      (Inversions.pairs n).card - 2 * Inversions.inv σ := by
  have hsplit : ∀ p ∈ Inversions.pairs n, (if σ p.1 < σ p.2 then (1 : ℝ) else -1) =
      1 - 2 * (if σ p.2 < σ p.1 then 1 else 0) := by
    intro p hp
    have hlt : p.1 < p.2 := (mem_filter.1 hp).2
    have hne : σ p.1 ≠ σ p.2 := fun h => hlt.ne (σ.injective h)
    rcases hne.lt_or_gt with h | h
    · simp [h, h.not_gt]
    · simp [h, h.not_gt]
      norm_num
  rw [sum_congr rfl hsplit, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one,
    sum_boole, Inversions.inv, Inversions.invSet]

/-- **Kendall's formula** `τ = 1 - 4 inv(σ) / (n (n - 1))`. -/
theorem kendall_eq (σ : Perm (Fin n)) (hn : 2 ≤ n) :
    kendall σ = 1 - 4 * Inversions.inv σ / (n * ((n : ℝ) - 1)) := by
  have hp : 2 * ((Inversions.pairs n).card : ℝ) = n * ((n : ℝ) - 1) := by
    have := Inversions.two_mul_card_pairs n
    have h' : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← h']
    exact_mod_cast this
  have hpos : (0 : ℝ) < (Inversions.pairs n).card := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  rw [kendall, sum_sign, ← hp]
  field_simp
  ring

theorem kendall_one (hn : 2 ≤ n) : kendall (1 : Perm (Fin n)) = 1 := by
  rw [kendall_eq _ hn, Inversions.inv_one]
  simp

theorem kendall_rev (hn : 2 ≤ n) : kendall (Fin.revPerm : Perm (Fin n)) = -1 := by
  have hpos : 0 < (Inversions.pairs n).card := by
    have := Inversions.two_mul_card_pairs n
    have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  rw [kendall, sum_sign, Inversions.inv_revPerm]
  have : ((Inversions.pairs n).card : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem kendall_mem (σ : Perm (Fin n)) (hn : 2 ≤ n) : -1 ≤ kendall σ ∧ kendall σ ≤ 1 := by
  have hpos : (0 : ℝ) < (Inversions.pairs n).card := by
    have := Inversions.two_mul_card_pairs n
    have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast (show 0 < (Inversions.pairs n).card by omega)
  have hle : (Inversions.inv σ : ℝ) ≤ (Inversions.pairs n).card := by
    exact_mod_cast Inversions.inv_le σ
  have hge : (0 : ℝ) ≤ Inversions.inv σ := Nat.cast_nonneg _
  rw [kendall, sum_sign, le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> linarith

/-- **Kendall's `τ` averages to zero over all permutations.** -/
theorem sum_kendall (hn : 2 ≤ n) : ∑ σ : Perm (Fin n), kendall σ = 0 := by
  have hpos : (0 : ℝ) < (Inversions.pairs n).card := by
    have := Inversions.two_mul_card_pairs n
    have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast (show 0 < (Inversions.pairs n).card by omega)
  have hsum := Inversions.sum_inv n
  have hp := Inversions.two_mul_card_pairs n
  simp only [kendall, sum_sign]
  rw [← sum_div, div_eq_zero_iff]
  left
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum]
  have : (4 : ℝ) * ∑ σ : Perm (Fin n), (Inversions.inv σ : ℝ) =
      n.factorial * (2 * (Inversions.pairs n).card) := by
    have h : 4 * ∑ σ : Perm (Fin n), Inversions.inv σ =
        n.factorial * (2 * (Inversions.pairs n).card) := by rw [hp]; exact hsum
    exact_mod_cast h
  linarith

end RankCorrelation
