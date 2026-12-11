/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Order.Interval.Finset.Fin

/-!
# Records of a random permutation

Position `k` is a *record* (left-to-right maximum) of `σ : Perm (Fin n)` when `σ k` exceeds every
earlier value. Equivalently, the maximum of `σ` over the window `[0, k]` sits at `k`.

* `Records.card_maxAt_eq`: the maximum of the window `[0, k]` is equally likely to sit at
  each of its `k + 1` positions;
* `Records.card_record`: hence `(k + 1) · #{σ | k is a record} = n!`;
* `Records.sum_records`: the expected number of records is the harmonic number `H_n`.

Records count, for instance, the number of times the running maximum is updated by a linear
scan, and the number of hires in the hiring problem.

## References

* D. E. Knuth, *The Art of Computer Programming*, Vol. 1, §1.2.10.
-/

open Finset Equiv

namespace Records

variable {n : ℕ}

/-- The maximum of `σ` over the window `[0, k]` sits at `t`. -/
def MaxAt (σ : Perm (Fin n)) (k t : Fin n) : Prop := ∀ j, j ≤ k → j ≠ t → σ j < σ t

/-- `k` is a record of `σ`. -/
def IsRecord (σ : Perm (Fin n)) (k : Fin n) : Prop := MaxAt σ k k

instance (σ : Perm (Fin n)) (k t : Fin n) : Decidable (MaxAt σ k t) := by
  unfold MaxAt; infer_instance

instance (σ : Perm (Fin n)) (k : Fin n) : Decidable (IsRecord σ k) := by
  unfold IsRecord; infer_instance

theorem maxAt_mul_swap {σ : Perm (Fin n)} {k t t' : Fin n} (ht : t ≤ k) (ht' : t' ≤ k)
    (h : MaxAt σ k t) : MaxAt (σ * swap t t') k t' := by
  intro j hj hjt'
  simp only [Perm.coe_mul, Function.comp_apply, swap_apply_right]
  by_cases htt : t = t'
  · subst htt; simpa using h j hj hjt'
  by_cases hjt : j = t
  · subst hjt; rw [swap_apply_left]; exact h t' ht' (Ne.symm htt)
  · rw [swap_apply_of_ne_of_ne hjt hjt']; exact h j hj hjt

theorem card_maxAt_eq {k t t' : Fin n} (ht : t ≤ k) (ht' : t' ≤ k) :
    (univ.filter fun σ : Perm (Fin n) => MaxAt σ k t).card =
      (univ.filter fun σ : Perm (Fin n) => MaxAt σ k t').card := by
  refine card_bij' (fun σ _ => σ * swap t t') (fun σ _ => σ * swap t t') (fun σ hσ => ?_)
    (fun σ hσ => ?_) (fun σ _ => ?_) fun σ _ => ?_
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact maxAt_mul_swap ht ht' hσ
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [swap_comm]; exact maxAt_mul_swap ht' ht hσ
  · simp [mul_assoc]
  · simp [mul_assoc]

theorem sum_card_maxAt (k : Fin n) :
    ∑ t ∈ Iic k, (univ.filter fun σ : Perm (Fin n) => MaxAt σ k t).card = n.factorial := by
  rw [← card_biUnion]
  · have : n.factorial = (univ : Finset (Perm (Fin n))).card := by
      rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [this]
    congr 1
    ext σ
    simp only [mem_biUnion, mem_Iic, mem_filter, mem_univ, true_and, iff_true]
    obtain ⟨t, ht, hmax⟩ := exists_max_image (Iic k) σ ⟨k, mem_Iic.2 le_rfl⟩
    refine ⟨t, mem_Iic.1 ht, fun j hj hjt => ?_⟩
    exact lt_of_le_of_ne (hmax j (mem_Iic.2 hj)) fun he => hjt (σ.injective he)
  · intro a ha b hb hab
    rw [Function.onFun, disjoint_filter]
    intro σ _ h h'
    exact lt_asymm (h b (mem_Iic.1 hb) (Ne.symm hab)) (h' a (mem_Iic.1 ha) hab)

/-- **Position `k` is a record with probability `1 / (k + 1)`.** -/
theorem card_record (k : Fin n) :
    (k + 1) * (univ.filter fun σ : Perm (Fin n) => IsRecord σ k).card = n.factorial := by
  have := sum_card_maxAt k
  rw [sum_congr rfl fun t ht => card_maxAt_eq (mem_Iic.1 ht) le_rfl, sum_const, Fin.card_Iic,
    smul_eq_mul] at this
  exact this

/-- **Expected number of records**: `∑_σ #records(σ) = n! · H_n`. -/
theorem sum_records (n : ℕ) :
    (∑ σ : Perm (Fin n), (univ.filter fun k => IsRecord σ k).card : ℚ) =
      n.factorial * harmonic n := by
  have h1 : ∑ σ : Perm (Fin n), (univ.filter fun k => IsRecord σ k).card =
      ∑ k : Fin n, (univ.filter fun σ : Perm (Fin n) => IsRecord σ k).card := by
    simp only [card_filter]; exact sum_comm
  have h2 : ∀ k : Fin n, ((univ.filter fun σ : Perm (Fin n) => IsRecord σ k).card : ℚ) =
      n.factorial * ((k : ℕ) + 1 : ℚ)⁻¹ := fun k => by
    have := card_record k
    rw [eq_mul_inv_iff_mul_eq₀ (by positivity), mul_comm]
    exact_mod_cast this
  rw [← Nat.cast_sum, h1, Nat.cast_sum, sum_congr rfl fun k _ => h2 k, ← mul_sum, harmonic,
    Fin.sum_univ_eq_sum_range (fun i => ((i : ℚ) + 1)⁻¹)]
  push_cast
  rfl

end Records
