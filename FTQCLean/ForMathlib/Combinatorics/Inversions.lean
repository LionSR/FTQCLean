/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Inversions of a permutation

An inversion of `σ : Perm (Fin n)` is a pair `i < j` with `σ j < σ i`. The number of inversions
is the number of adjacent swaps bubble sort performs, and the number of comparisons beyond `n - 1`
made by insertion sort.

* `Inversions.two_mul_card_pairs`: there are `n (n - 1) / 2` pairs;
* `Inversions.inv_le`, `Inversions.inv_revPerm`: at most `n (n - 1) / 2` inversions, attained by
  the reversal;
* `Inversions.inv_one`: the identity has none;
* `Inversions.inv_symm`: `σ` and `σ⁻¹` have equally many inversions;
* `Inversions.sum_inv`: summed over all `n!` permutations, `4 ∑_σ inv σ = n! · n (n - 1)`; a
  uniformly random permutation has `n (n - 1) / 4` inversions on average.

## References

* D. E. Knuth, *The Art of Computer Programming*, Vol. 3, §5.1.1.
-/

open Finset Equiv

namespace Inversions

variable {n : ℕ}

/-- The pairs `i < j`. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2

/-- The inversions of `σ`. -/
def invSet (σ : Perm (Fin n)) : Finset (Fin n × Fin n) := (pairs n).filter fun p => σ p.2 < σ p.1

/-- The number of inversions. -/
def inv (σ : Perm (Fin n)) : ℕ := (invSet σ).card

theorem two_mul_card_pairs (n : ℕ) : 2 * (pairs n).card = n * (n - 1) := by
  have h1 : (univ.filter fun p : Fin n × Fin n => p.2 < p.1).card = (pairs n).card := by
    refine card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun _ _ _ _ h => ?_) fun p hp => ?_
    · simpa [pairs] using hp
    · simpa using h
    · exact ⟨p.swap, by simpa [pairs] using hp, by simp⟩
  have h2 : (pairs n).card + (univ.filter fun p : Fin n × Fin n => p.2 < p.1).card =
      (univ : Finset (Fin n)).offDiag.card := by
    rw [pairs, ← card_union_of_disjoint]
    · congr 1
      ext ⟨a, b⟩
      simp only [mem_union, mem_filter, mem_univ, true_and, mem_offDiag, ne_eq]
      exact ⟨fun h => h.elim ne_of_lt ne_of_gt, fun h => lt_or_gt_of_ne h⟩
    · rw [disjoint_filter]; intro p _ h h'; exact lt_asymm h h'
  rw [offDiag_card, card_univ, Fintype.card_fin, h1] at h2
  rw [Nat.mul_sub_one]; omega

theorem inv_le (σ : Perm (Fin n)) : inv σ ≤ (pairs n).card := card_filter_le _ _

theorem inv_one : inv (1 : Perm (Fin n)) = 0 := by
  unfold inv invSet
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p hp
  exact (mem_filter.1 hp).2.asymm

/-- The reversal has the maximal number of inversions. -/
theorem inv_revPerm : inv (Fin.revPerm : Perm (Fin n)) = (pairs n).card := by
  unfold inv invSet
  congr 1
  refine filter_true_of_mem fun p hp => ?_
  simpa [pairs] using hp

/-- `σ ↦ σ⁻¹` preserves the number of inversions. -/
theorem inv_symm (σ : Perm (Fin n)) : inv σ⁻¹ = inv σ := by
  unfold inv invSet pairs
  refine card_bij (fun p _ => (σ⁻¹ p.2, σ⁻¹ p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_)
    fun p hp => ?_
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    simpa using And.symm hp
  · simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.2 h.1
  · simp only [mem_filter, mem_univ, true_and] at hp
    refine ⟨(σ p.2, σ p.1), ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and]
    simpa using And.symm hp

/-- Half of all permutations invert a given pair. -/
theorem two_mul_card_inverting {i j : Fin n} (hij : i ≠ j) :
    2 * (univ.filter fun σ : Perm (Fin n) => σ j < σ i).card = n.factorial := by
  have hbij : (univ.filter fun σ : Perm (Fin n) => σ j < σ i).card =
      (univ.filter fun σ : Perm (Fin n) => ¬ σ j < σ i).card := by
    refine card_bij' (fun σ _ => σ * swap i j) (fun σ _ => σ * swap i j) (fun σ hσ => ?_)
      (fun σ hσ => ?_) (fun σ _ => ?_) fun σ _ => ?_
    · simp only [mem_filter, mem_univ, true_and, Perm.coe_mul, Function.comp_apply,
        swap_apply_left, swap_apply_right, not_lt] at hσ ⊢
      exact hσ.le
    · simp only [mem_filter, mem_univ, true_and, Perm.coe_mul, Function.comp_apply,
        swap_apply_left, swap_apply_right, not_lt] at hσ ⊢
      exact lt_of_le_of_ne hσ fun h => hij (σ.injective h)
    · simp [mul_assoc]
    · simp [mul_assoc]
  have := card_filter_add_card_filter_not (s := (univ : Finset (Perm (Fin n))))
    (fun σ => σ j < σ i)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at this
  omega

/-- **Average number of inversions**: `4 ∑_σ inv σ = n! · n (n - 1)`. -/
theorem sum_inv (n : ℕ) : 4 * ∑ σ : Perm (Fin n), inv σ = n.factorial * (n * (n - 1)) := by
  have h : ∑ σ : Perm (Fin n), inv σ =
      ∑ p ∈ pairs n, (univ.filter fun σ : Perm (Fin n) => σ p.2 < σ p.1).card := by
    simp only [inv, invSet, card_filter]
    exact sum_comm
  have h2 : ∀ p ∈ pairs n,
      2 * (univ.filter fun σ : Perm (Fin n) => σ p.2 < σ p.1).card = n.factorial :=
    fun p hp => two_mul_card_inverting (mem_filter.1 hp).2.ne
  rw [h, ← two_mul_card_pairs, show (4 : ℕ) = 2 * 2 by rfl, mul_assoc, mul_sum,
    sum_congr rfl h2, sum_const, smul_eq_mul]
  ring

end Inversions
