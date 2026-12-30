/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The first gap above the minimum weight of distinct binary columns

The minimum total Hamming weight for a given number of columns is
obtained by taking the lightest layers first. For a matrix with
orthogonal rows over `F2`, including self-orthogonality, the first
integer *above* this floor is also excluded away from the last layer.
The obstruction uses the first moment of the deficit modulo two.
-/

open Finset

namespace F2.WeightFloor

variable {κ : Type*} [Fintype κ]

/-- A set of binary columns with pairwise orthogonal rows, including
the diagonal. -/
def GramZero (T : Finset (κ → F2)) : Prop := ∀ i j, ∑ x ∈ T, x i * x j = 0

/-- Total possible saving below price `s` across the entire cube.
The zero column is included. -/
def saving (r s : ℕ) : ℕ := ∑ j ∈ range s, r.choose j * (s - j)

private theorem saving_eq [DecidableEq κ] (s : ℕ) :
    saving (Fintype.card κ) s = ∑ x : κ → F2, (s - hammingNorm x) := by
  let A := univ.filter fun x : κ → F2 => hammingNorm x < s
  have hm : ∀ x ∈ A, hammingNorm x ∈ range s :=
    fun _ hx => mem_range.mpr (mem_filter.mp hx).2
  have he : ∑ x ∈ A, (s - hammingNorm x) = ∑ x : κ → F2, (s - hammingNorm x) := by
    refine sum_subset (filter_subset _ _) ?_
    intro x hx hn
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hx, h⟩))
  rw [← he, ← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun j hj => ?_
  have ht : A.filter (fun x => hammingNorm x = j) =
      univ.filter (fun x : κ → F2 => hammingNorm x = j) := by
    ext x
    simp only [A, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp (fun h => h.symm ▸ mem_range.mp hj)
  rw [ht]
  have hc : #{x : κ → F2 | hammingNorm x = j} = (Fintype.card κ).choose j := by
    simp [card_hammingNorm_eq, F2, ZMod.card]
  rw [← hc, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

/-- How much a selected column is over the price, or an omitted
column under it. -/
def gap (T : Finset (κ → F2)) (s : ℕ) (x : κ → F2) : ℕ :=
  if x ∈ T then hammingNorm x - s else s - hammingNorm x

private theorem balance (T : Finset (κ → F2)) (s : ℕ) (x : κ → F2) :
    gap T s x + (if x ∈ T then s else 0) =
      (s - hammingNorm x) + (if x ∈ T then hammingNorm x else 0) := by
  unfold gap
  split <;> omega

theorem weight_eq [DecidableEq κ] (T : Finset (κ → F2)) (s : ℕ) :
    (∑ x ∈ T, hammingNorm x) + saving (Fintype.card κ) s =
      #T * s + ∑ x, gap T s x := by
  have h := sum_congr (s₁ := univ) rfl fun x _ => balance T s x
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul,
    ← saving_eq] at h
  omega

/-- Counting distinct light columns. -/
theorem weight_lower (T : Finset (κ → F2)) (s : ℕ) :
    #T * s ≤ (∑ x ∈ T, hammingNorm x) + saving (Fintype.card κ) s := by
  classical
  rw [weight_eq]
  exact Nat.le_add_right _ _

/-- Orthogonality kills the first moment of the excess modulo two. -/
private theorem gram_moment {T : Finset (κ → F2)} (hT : GramZero T) (s : ℕ) (j : κ) :
    ∑ x ∈ T, ((s : F2) - hammingNorm x) * x j = 0 := by
  have hz : ∑ x ∈ T, x j = 0 := by
    refine (sum_congr rfl ?_).trans (hT j j)
    intro x _
    rcases F2.eq_zero_or_eq_one (x j) with he | he <;> rw [he] <;> simp
  simp_rw [sub_mul, ← sum_zmod_two_eq_hammingNorm, sum_mul]
  rw [sum_sub_distrib, ← mul_sum, hz, mul_zero, sum_comm]
  simp [show ∀ i, ∑ x ∈ T, x i * x j = 0 from fun i => hT i j]

private theorem gap_moment [DecidableEq κ] {T : Finset (κ → F2)} (hT : GramZero T)
    (s : ℕ) (j : κ) :
    ∑ x, (gap T s x : F2) * x j = ∑ x : κ → F2, ((s - hammingNorm x : ℕ) : F2) * x j := by
  have he : ∀ x, (gap T s x : F2) * x j =
      ((s - hammingNorm x : ℕ) : F2) * x j -
        (if x ∈ T then ((s : F2) - hammingNorm x) * x j else 0) := by
    intro x
    have h := congrArg (Nat.cast : ℕ → F2) (balance T s x)
    by_cases hx : x ∈ T
    · simp only [hx, ite_true, Nat.cast_add] at h ⊢
      rw [← sub_mul]
      exact congrArg (· * x j) (by
        rw [eq_sub_iff_add_eq, ← add_sub_assoc, h, add_sub_cancel_right])
    · simp [gap, hx]
  simp_rw [he]
  rw [sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, gram_moment hT, sub_zero]

private theorem one_point [DecidableEq κ] {f : (κ → F2) → ℕ} (h : ∑ x, f x = 1) :
    ∃ x, f x = 1 ∧ ∀ j, ∑ y, (f y : F2) * y j = x j := by
  obtain ⟨x, hx, hp⟩ := exists_ne_zero_of_sum_ne_zero (by rw [h]; decide : ∑ x, f x ≠ 0)
  have he := sum_erase_add univ f hx
  have h0 : ∑ y ∈ univ.erase x, f y = 0 := by omega
  have hx1 : f x = 1 := by omega
  refine ⟨x, hx1, fun j => ?_⟩
  rw [← sum_erase_add _ _ hx, sum_eq_zero (fun y hy => ?_), hx1, Nat.cast_one, one_mul, zero_add]
  rw [(sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h0 y hy, Nat.cast_zero, zero_mul]

/-- **Unit gap obstruction.** If the zero column is included and the
Gram matrix vanishes, a weight excess of one over the shell bound
is impossible for `s + 1 < r`. The price need not be a minimizing
threshold. -/
theorem weight_ne_succ {T : Finset (κ → F2)} (hT : GramZero T) (h0 : 0 ∈ T)
    {s : ℕ} (hs : s + 1 < Fintype.card κ) :
    (∑ x ∈ T, hammingNorm x) + saving (Fintype.card κ) s ≠ #T * s + 1 := by
  classical
  rw [weight_eq]
  intro h
  obtain ⟨x, hx, hcol⟩ := one_point (Nat.add_left_cancel h)
  have hconst : ∀ i j, x i = x j := by
    intro i j
    rw [← hcol i, ← hcol j, gap_moment hT, gap_moment hT]
    refine Fintype.sum_equiv ((Equiv.swap i j).arrowCongr (Equiv.refl F2)) _ _ fun y => ?_
    change _ = ((s - hammingNorm (y ∘ ⇑(Equiv.swap i j).symm) : ℕ) : F2) *
      y ((Equiv.swap i j).symm j)
    rw [hammingNorm_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
  by_cases hz : x = 0
  · subst x
    simp [gap, h0] at hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  have hw : hammingNorm x = Fintype.card κ := by
    unfold hammingNorm
    rw [filter_true_of_mem (fun j _ => by rw [hconst j i]; exact hi), card_univ]
  unfold gap at hx
  split at hx <;> omega

end F2.WeightFloor
