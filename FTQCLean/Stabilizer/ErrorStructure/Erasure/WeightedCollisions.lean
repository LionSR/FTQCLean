/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.HashingBound
import FTQCLean.Stabilizer.Bounds.Counting

/-!
# Weighted logical collisions for one code

The usual random stabilizer count (Gottesman, eq. (7.3)) bounds the
chance a nonzero difference is logical. Here we use arbitrary weights
on a family of differences, and then two independent formal copies of
the Pauli weight enumerator. One resulting code controls the weighted
number of *all* errors that can have a lighter or equally light
logical competitor. The weights need not be probabilities.
-/

open Finset

namespace StabCode

variable {ι : Type*} [Fintype ι] {k : ℕ}

open Classical in
/-- Weighted averaging with multiplicity. The map into the symplectic
space need not be injective, and zero differences are harmless. -/
theorem exists_weighted_logical {X : Type*} (hk : k ≤ Fintype.card ι)
    (T : Finset X) (v : X → Symp ι F2) (a : X → ℝ) (ha : ∀ x ∈ T, 0 ≤ a x) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∑ x ∈ T with v x ∈ Symp.dual S.hat ∧ v x ∉ S.hat, a x ≤
        (∑ x ∈ T, a x) / 2 ^ (Fintype.card ι - k) := by
  let : Fintype (StabCode ι) := Fintype.ofFinite _
  let C := univ.filter (fun S : StabCode ι => S.numLogical = k)
  let P (x : X) (S : StabCode ι) := v x ∈ Symp.dual S.hat ∧ v x ∉ S.hat
  have hc : C.card = Nat.card {S : StabCode ι // S.numLogical = k} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hn : C.Nonempty :=
    card_pos.mp (Nat.pos_of_ne_zero (hc ▸ card_numLogical_ne_zero hk))
  have hh (x : X) :
      ((C.filter (P x)).card : ℝ) ≤ C.card / 2 ^ (Fintype.card ι - k) := by
    by_cases hz : v x = 0
    · have he : C.filter (P x) = ∅ :=
        filter_eq_empty_iff.mpr fun S _ h => h.2 (hz ▸ zero_mem _)
      rw [he,card_empty,Nat.cast_zero]
      positivity
    have ht := card_logical_mul_le hk hz
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← hc] at ht
    have he : C.filter (P x) = univ.filter fun S : StabCode ι =>
        S.numLogical = k ∧ v x ∈ Symp.dual S.hat ∧ v x ∉ S.hat := by
      unfold C
      rw [filter_filter]
    rw [le_div_iff₀ (by positivity),he]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2 : ℝ)^k)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    exact ht
  have hsum :
      ∑ S ∈ C, ∑ x ∈ T with P x S, a x ≤
        ∑ _S ∈ C, (∑ x ∈ T, a x) / 2 ^ (Fintype.card ι - k) := by
    simp_rw [sum_filter]
    rw [sum_comm,sum_const,nsmul_eq_mul]
    refine le_trans (b := ∑ x ∈ T, ((C.card : ℝ) / 2 ^ (Fintype.card ι - k)) * a x)
      (sum_le_sum (fun x hx => ?_)) (le_of_eq ?_)
    · rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hh x) (ha x hx)
    · rw [← mul_sum]
      ring
  obtain ⟨S,hS,hl⟩ := exists_le_of_sum_le hn hsum
  exact ⟨S,(mem_filter.mp hS).2,hl⟩

variable [DecidableEq ι]

open Classical in
/-- All errors with a logical competitor of at most the same weight.
This includes ties, for every choice of minimum-weight representatives. -/
noncomputable def collisions (S : StabCode ι) : Finset (Symp ι F2) :=
  univ.filter fun x => ∃ y : Symp ι F2, y.weight ≤ x.weight ∧
    x - y ∈ Symp.dual S.hat ∧ x - y ∉ S.hat

@[simp] theorem mem_collisions (S : StabCode ι) (x : Symp ι F2) :
    x ∈ S.collisions ↔ ∃ y : Symp ι F2, y.weight ≤ x.weight ∧
      x - y ∈ Symp.dual S.hat ∧ x - y ∉ S.hat := by
  simp [collisions]

/-- The generating function of Pauli weights. -/
theorem sum_pow_weight (z : ℝ) :
    ∑ x : Symp ι F2, z ^ x.weight = (1 + 3*z) ^ Fintype.card ι := by
  have hm : ∀ x ∈ (univ : Finset (Symp ι F2)), x.weight ∈ range (Fintype.card ι + 1) :=
    fun x _ => mem_range.mpr (Nat.lt_add_one_of_le (Symp.weight_le_card x))
  rw [← sum_fiberwise_of_maps_to' (g := Symp.weight) hm (fun j => z ^ j),add_comm 1 (3*z),add_pow]
  refine sum_congr rfl fun j _ => ?_
  have hc := Symp.card_weight_eq (ι := ι) j
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hc
  rw [sum_const,nsmul_eq_mul,hc]
  push_cast
  ring

/-- **Stabilizer selection by a weighted collision bound.** The same
code can be used against every noise law that is subsequently bounded
by this enumerator. -/
theorem exists_few_collisions (hk : k ≤ Fintype.card ι) {z : ℝ} (hz : 0 ≤ z)
    (hz' : z ≤ 1) :
    ∃ S : StabCode ι, S.numLogical = k ∧
      ∑ x ∈ S.collisions, (z ^ 2) ^ x.weight ≤
        ((1 + 3*z) ^ Fintype.card ι)^2 / 2 ^ (Fintype.card ι - k) := by
  classical
  let a (u : Symp ι F2 × Symp ι F2) := z ^ u.1.weight * z ^ u.2.weight
  obtain ⟨S,hS,h⟩ := exists_weighted_logical hk univ
    (fun u : Symp ι F2 × Symp ι F2 => u.1 - u.2) a (fun _ _ => by unfold a; positivity)
  have he : (∑ u, a u) = ((1 + 3*z) ^ Fintype.card ι)^2 := by
    rw [Fintype.sum_prod_type]
    simp only [a,← mul_sum,← sum_mul,sum_pow_weight,sq]
  rw [he] at h
  refine ⟨S,hS,le_trans ?_ h⟩
  rw [sum_filter,Fintype.sum_prod_type]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun x _ _ => sum_nonneg (fun y _ => ?_)))
  · intro x hx
    obtain ⟨y,hy,h1,h2⟩ := (mem_collisions S x).mp hx
    refine le_trans ?_ (single_le_sum (fun i _ => ?_) (mem_univ y))
    · rw [ite_eq_left ⟨h1,h2⟩]
      change _ ≤ z ^ x.weight * z ^ y.weight
      rw [← pow_mul,two_mul,pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz hz' hy) (by positivity)
    · unfold a; split_ifs <;> positivity
  · unfold a; split_ifs <;> positivity

end StabCode
