/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Fixed points of a uniformly random permutation

* `RandomPermutation.card_apply_eq`: for any `i, j`, exactly `n! / n` permutations of `Fin n`
  send `i` to `j` (`n · #{σ | σ i = j} = n!`);
* `RandomPermutation.sum_fix`: the total number of fixed points over all permutations is `n!`
  (for `n ≥ 1`), so a uniformly random permutation has exactly one fixed point on average;
* `RandomPermutation.card_apply_eq_pair`: for `i ≠ i'` and `j ≠ j'`,
  `n (n - 1) · #{σ | σ i = j ∧ σ i' = j'} = n!`;
* `RandomPermutation.sum_fix_pairs`: the expected number of ordered pairs of distinct fixed
  points is `1` (for `n ≥ 2`), so the number of fixed points has variance `1`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. 1, §IV.4.
-/

open Finset Equiv

namespace RandomPermutation

variable {n : ℕ}

/-- The fixed points of `σ`. -/
def fix (σ : Perm (Fin n)) : Finset (Fin n) := univ.filter fun i => σ i = i

theorem card_apply_eq_eq (i j j' : Fin n) :
    (univ.filter fun σ : Perm (Fin n) => σ i = j).card =
      (univ.filter fun σ : Perm (Fin n) => σ i = j').card := by
  refine card_bij' (fun σ _ => swap j j' * σ) (fun σ _ => swap j j' * σ) (fun σ hσ => ?_)
    (fun σ hσ => ?_) (fun σ _ => ?_) fun σ _ => ?_
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [hσ]
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [hσ]
  · simp [← mul_assoc]
  · simp [← mul_assoc]

/-- **`σ i` is uniform.** -/
theorem card_apply_eq (i j : Fin n) :
    n * (univ.filter fun σ : Perm (Fin n) => σ i = j).card = n.factorial := by
  have h : ∑ j' : Fin n, (univ.filter fun σ : Perm (Fin n) => σ i = j').card =
      (univ : Finset (Perm (Fin n))).card := by
    rw [← card_biUnion]
    · congr 1; ext σ; simp
    · intro a _ b _ hab; rw [Function.onFun, disjoint_filter]; intro σ _ h h'; exact hab (h ▸ h')
  rw [sum_congr rfl fun j' _ => card_apply_eq_eq i j' j, sum_const, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] at h
  exact h

/-- **One fixed point on average.** -/
theorem sum_fix (hn : 1 ≤ n) : ∑ σ : Perm (Fin n), (fix σ).card = n.factorial := by
  have : ∑ σ : Perm (Fin n), (fix σ).card =
      ∑ i : Fin n, (univ.filter fun σ : Perm (Fin n) => σ i = i).card := by
    simp only [fix, card_filter]; exact sum_comm
  rw [this]
  have h := fun i : Fin n => card_apply_eq i i
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hc : ∀ i : Fin (m + 1), (univ.filter fun σ : Perm (Fin (m + 1)) => σ i = i).card =
      m.factorial := fun i => by
    have := h i
    rw [Nat.factorial_succ] at this
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) this
  rw [sum_congr rfl fun i _ => hc i, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.factorial_succ]

theorem card_pair_eq_eq (i i' : Fin n) {j j' j'' : Fin n} (hj' : j' ≠ j) (hj'' : j'' ≠ j) :
    (univ.filter fun σ : Perm (Fin n) => σ i = j ∧ σ i' = j').card =
      (univ.filter fun σ : Perm (Fin n) => σ i = j ∧ σ i' = j'').card := by
  refine card_bij' (fun σ _ => swap j' j'' * σ) (fun σ _ => swap j' j'' * σ) (fun σ hσ => ?_)
    (fun σ hσ => ?_) (fun σ _ => ?_) fun σ _ => ?_
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [hσ, swap_apply_of_ne_of_ne hj'.symm hj''.symm]
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [hσ, swap_apply_of_ne_of_ne hj'.symm hj''.symm]
  · simp [← mul_assoc]
  · simp [← mul_assoc]

/-- **`(σ i, σ i')` is uniform over distinct pairs.** -/
theorem card_apply_eq_pair {i i' j j' : Fin n} (hi : i ≠ i') (hj : j' ≠ j) :
    n * (n - 1) * (univ.filter fun σ : Perm (Fin n) => σ i = j ∧ σ i' = j').card =
      n.factorial := by
  have h : ∑ j'' ∈ univ.erase j,
      (univ.filter fun σ : Perm (Fin n) => σ i = j ∧ σ i' = j'').card =
      (univ.filter fun σ : Perm (Fin n) => σ i = j).card := by
    rw [← card_biUnion]
    · congr 1
      ext σ
      simp only [mem_biUnion, mem_erase, mem_univ, and_true, mem_filter, true_and]
      constructor
      · rintro ⟨_, _, h, _⟩; exact h
      · intro h
        refine ⟨σ i', fun h' => hi (σ.injective (h.trans h'.symm)), h, rfl⟩
    · intro a _ b _ hab
      rw [Function.onFun, disjoint_filter]
      intro σ _ h h'
      exact hab (h.2 ▸ h'.2)
  rw [sum_congr rfl fun j'' hj'' => card_pair_eq_eq i i' (ne_of_mem_erase hj'') hj,
    sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [mul_assoc, h, card_apply_eq]

/-- **Second factorial moment**: the ordered pairs of distinct fixed points, summed over all
permutations, number `n!` (for `n ≥ 2`). With `sum_fix`, the number of fixed points has mean
and variance `1`. -/
theorem sum_fix_pairs (hn : 2 ≤ n) :
    ∑ σ : Perm (Fin n), (fix σ).offDiag.card = n.factorial := by
  have hoff : ∀ σ : Perm (Fin n), (fix σ).offDiag =
      (univ : Finset (Fin n)).offDiag.filter fun p => σ p.1 = p.1 ∧ σ p.2 = p.2 := fun σ => by
    ext p; simp [fix]; tauto
  have : ∑ σ : Perm (Fin n), (fix σ).offDiag.card = ∑ p ∈ (univ : Finset (Fin n)).offDiag,
      (univ.filter fun σ : Perm (Fin n) => σ p.1 = p.1 ∧ σ p.2 = p.2).card := by
    simp only [hoff, card_filter]; exact sum_comm
  rw [this]
  have hpos : n * (n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hc : ∀ p ∈ (univ : Finset (Fin n)).offDiag,
      (univ.filter fun σ : Perm (Fin n) => σ p.1 = p.1 ∧ σ p.2 = p.2).card =
        n.factorial / (n * (n - 1)) := fun p hp => by
    have hp' := (mem_offDiag.1 hp).2.2
    exact Nat.eq_div_of_mul_eq_right hpos (card_apply_eq_pair hp' (Ne.symm hp'))
  rw [sum_congr rfl hc, sum_const, offDiag_card, card_univ, Fintype.card_fin, smul_eq_mul,
    ← Nat.mul_sub_one]
  obtain ⟨p, q⟩ : ∃ p : Fin n × Fin n, p.1 ≠ p.2 :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  exact Nat.mul_div_cancel' ⟨_, (card_apply_eq_pair q (Ne.symm q)).symm⟩

end RandomPermutation
