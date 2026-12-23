/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Conformal prediction: distribution-free coverage

Split conformal prediction scores `n` exchangeable data points `z₁, …, zₙ` (calibration points
and one test point `t`) with a fixed nonconformity score `S`, and *covers* the test point when
its score is among the `k` smallest: fewer than `k` scores lie strictly below it
(`Conformal.rank (S ∘ z) t < k`).

* `Conformal.le_card_rank_lt`: deterministic core — for **any** real scores, at least `k` of
  the `n` points have rank `< k`; exactly `k` if the scores are distinct
  (`Conformal.card_rank_lt_of_injective`).
* `Conformal.coverage_eq`: by exchangeability, every index is equally likely to be covered.
* `Conformal.coverage_ge`: **coverage guarantee** — `P(test point covered) ≥ k / n`, with no
  assumption on the distribution; `Conformal.coverage_eq_of_distinct`: `= k / n` when ties have
  probability zero.
* `Conformal.one_sub_le_coverage`: with `k = ⌈(1 - α) n⌉`, coverage is at least `1 - α`.

Distributions are finitely supported: `μ` is a probability mass function on datasets
`Fin n → Z` over a finite space `Z`, *exchangeable* if invariant under permuting the points.

## References

* V. Vovk, A. Gammerman, G. Shafer, *Algorithmic Learning in a Random World*, Springer (2005).
* J. Lei, M. G'Sell, A. Rinaldo, R. J. Tibshirani, L. Wasserman, *Distribution-free predictive
  inference for regression*, J. Amer. Statist. Assoc. 113 (2018), 1094–1111.
-/

open Finset

namespace Conformal

section Rank

variable {ι : Type*} [Fintype ι]

/-- The number of scores strictly below the score of `i`. -/
noncomputable def rank (s : ι → ℝ) (i : ι) : ℕ := (univ.filter fun j => s j < s i).card

/-- **At least `k` points have rank below `k`.** -/
theorem le_card_rank_lt (s : ι → ℝ) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    k ≤ (univ.filter fun i => rank s i < k).card := by
  classical
  set A := univ.filter fun i => rank s i < k
  by_contra hlt
  rw [not_le] at hlt
  have hne : (univ \ A).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  obtain ⟨i, hi, hmin⟩ := exists_min_image (univ \ A) s hne
  have hsub : (univ.filter fun j => s j < s i) ⊆ A := by
    intro j hj
    rw [mem_filter] at hj
    by_contra hjA
    exact absurd (hmin j (mem_sdiff.2 ⟨mem_univ j, hjA⟩)) (not_le.2 hj.2)
  have : i ∈ A := by
    rw [mem_filter]
    exact ⟨mem_univ i, (card_le_card hsub).trans_lt hlt⟩
  exact (mem_sdiff.1 hi).2 this

theorem rank_lt_card (s : ι → ℝ) (i : ι) : rank s i < Fintype.card ι := by
  classical
  refine (card_lt_card ⟨subset_univ _, fun h => ?_⟩).trans_eq card_univ
  have := h (mem_univ i)
  rw [mem_filter] at this
  exact lt_irrefl _ this.2

theorem rank_injective {s : ι → ℝ} (hs : Function.Injective s) : Function.Injective (rank s) := by
  classical
  have key : ∀ i j, s i < s j → rank s i < rank s j := fun i j h => by
    refine card_lt_card ⟨fun l hl => ?_, fun hsub => ?_⟩
    · rw [mem_filter] at hl ⊢
      exact ⟨hl.1, hl.2.trans h⟩
    · have := hsub (mem_filter.2 ⟨mem_univ i, h⟩)
      rw [mem_filter] at this
      exact lt_irrefl _ this.2
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (hs.ne hne) with h | h
  · exact (key i j h).ne hij
  · exact (key j i h).ne hij.symm

/-- **Exactly `k` points have rank below `k`** when the scores are distinct. -/
theorem card_rank_lt_of_injective {s : ι → ℝ} (hs : Function.Injective s) {k : ℕ}
    (hk : k ≤ Fintype.card ι) : (univ.filter fun i => rank s i < k).card = k := by
  classical
  have hinj := rank_injective hs
  have himg : univ.image (rank s) = range (Fintype.card ι) := by
    refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hr
      exact mem_range.2 (rank_lt_card s i)
    · rw [card_image_of_injective _ hinj, card_range, card_univ]
  have h1 : (univ.filter fun i => rank s i < k).image (rank s) = range k := by
    ext r
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hr
      have : r ∈ univ.image (rank s) := by rw [himg]; exact mem_range.2 (by omega)
      obtain ⟨i, -, hi⟩ := mem_image.1 this
      exact ⟨i, hi ▸ hr, hi⟩
  rw [← card_image_of_injective _ hinj, h1, card_range]

theorem rank_comp_perm (s : ι → ℝ) (σ : Equiv.Perm ι) (j : ι) :
    rank (s ∘ σ) j = rank s (σ j) := by
  classical
  unfold rank
  exact card_equiv σ fun i => by simp

end Rank

variable {Z : Type*} [Fintype Z] {n : ℕ}

/-- An exchangeable probability mass function on datasets of size `n`. -/
def Exchangeable (μ : (Fin n → Z) → ℝ) : Prop := ∀ (σ : Equiv.Perm (Fin n)) z, μ (z ∘ σ) = μ z

/-- The probability that the point `t` is covered: its score is among the `k` smallest. -/
noncomputable def coverage (μ : (Fin n → Z) → ℝ) (S : Z → ℝ) (k : ℕ) (t : Fin n) : ℝ :=
  ∑ z, if rank (S ∘ z) t < k then μ z else 0

/-- **Exchangeability**: all indices are covered with the same probability. -/
theorem coverage_eq {μ : (Fin n → Z) → ℝ} (hμ : Exchangeable μ) (S : Z → ℝ) (k : ℕ)
    (i t : Fin n) : coverage μ S k i = coverage μ S k t := by
  classical
  set σ := Equiv.swap i t
  unfold coverage
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Z)) _ _ fun z => ?_
  have hz : (Equiv.arrowCongr σ (Equiv.refl Z)) z ∘ σ = z := by
    funext j
    simp
  have hr : rank (S ∘ z) i = rank (S ∘ (Equiv.arrowCongr σ (Equiv.refl Z) z)) t := by
    conv_lhs => rw [← hz]
    rw [← Function.comp_assoc, rank_comp_perm]
    simp [σ]
  have hm : μ z = μ (Equiv.arrowCongr σ (Equiv.refl Z) z) := by
    conv_lhs => rw [← hz]
    exact hμ σ _
  rw [hr, hm]

/-- `n` times the coverage is the expected number of covered points. -/
theorem card_mul_coverage {μ : (Fin n → Z) → ℝ} (hμ : Exchangeable μ) (S : Z → ℝ) (k : ℕ)
    (t : Fin n) :
    n * coverage μ S k t = ∑ z, μ z * (univ.filter fun i => rank (S ∘ z) i < k).card := by
  have : n * coverage μ S k t = ∑ i : Fin n, coverage μ S k i := by
    rw [sum_congr rfl fun i _ => coverage_eq hμ S k i t, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [this]
  unfold coverage
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- **The conformal coverage guarantee**: `P(test point covered) ≥ k / n`, for every
exchangeable distribution and every score function. -/
theorem coverage_ge {μ : (Fin n → Z) → ℝ} (hμ : Exchangeable μ) (hμ0 : ∀ z, 0 ≤ μ z)
    (hμ1 : ∑ z, μ z = 1) (S : Z → ℝ) {k : ℕ} (hk : k ≤ n) (hn : 0 < n) (t : Fin n) :
    (k : ℝ) / n ≤ coverage μ S k t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn', mul_comm, card_mul_coverage hμ S k t]
  calc (k : ℝ) = ∑ z, μ z * k := by rw [← sum_mul, hμ1, one_mul]
    _ ≤ _ := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (by
        exact_mod_cast le_card_rank_lt (S ∘ z) (by rwa [Fintype.card_fin])) (hμ0 z)

/-- With almost surely distinct scores, the coverage is **exactly** `k / n`. -/
theorem coverage_eq_of_distinct {μ : (Fin n → Z) → ℝ} (hμ : Exchangeable μ)
    (hμ1 : ∑ z, μ z = 1) (S : Z → ℝ) (hdist : ∀ z, μ z ≠ 0 → Function.Injective (S ∘ z))
    {k : ℕ} (hk : k ≤ n) (hn : 0 < n) (t : Fin n) : coverage μ S k t = k / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [eq_div_iff hn'.ne', mul_comm, card_mul_coverage hμ S k t]
  calc ∑ z, μ z * ((univ.filter fun i => rank (S ∘ z) i < k).card : ℝ) = ∑ z, μ z * k := by
        refine sum_congr rfl fun z _ => ?_
        by_cases h : μ z = 0
        · rw [h, zero_mul, zero_mul]
        · rw [card_rank_lt_of_injective (hdist z h) (by rwa [Fintype.card_fin])]
    _ = k := by rw [← sum_mul, hμ1, one_mul]

/-- **Coverage `1 - α`**: covering the `⌈(1 - α) n⌉` smallest scores. -/
theorem one_sub_le_coverage {μ : (Fin n → Z) → ℝ} (hμ : Exchangeable μ) (hμ0 : ∀ z, 0 ≤ μ z)
    (hμ1 : ∑ z, μ z = 1) (S : Z → ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hn : 0 < n)
    (t : Fin n) : 1 - α ≤ coverage μ S ⌈(1 - α) * n⌉₊ t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : ⌈(1 - α) * n⌉₊ ≤ n := by
    rw [Nat.ceil_le]
    nlinarith
  refine le_trans ?_ (coverage_ge hμ hμ0 hμ1 S hk hn t)
  rw [le_div_iff₀ hn']
  exact Nat.le_ceil _

end Conformal
