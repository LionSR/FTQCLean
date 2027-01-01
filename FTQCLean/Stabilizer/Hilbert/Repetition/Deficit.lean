/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.BinaryLine
import FTQCLean.Classical.Linear
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exact syndrome deficit of a repetition check

At the critical radius, every attainable syndrome is represented.
Two full words share a syndrome exactly when equal or complementary.
A half-volume identity then treats both parities together.
-/

open Finset Matrix ListDecoding

namespace Matrix

private theorem twice_ball {n t : ℕ} (ht : 1 ≤ t) (h : 2 * t ≤ n + 1) (hn : n ≤ 2 * t) :
    2 * hammingBallCard 2 n t = 2 ^ n + 2 * (2 * t - 1).choose t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have he : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hp : 2 ^ (2 * m + 1) = 4 ^ m * 2 := by rw [pow_succ, pow_mul]; rfl
  rw [he]
  rcases (show n = 2 * m + 1 ∨ n = 2 * m + 1 + 1 from by omega) with rfl | rfl
  · simp only [hammingBallCard, Nat.reduceSub, one_pow, one_mul, sum_range_succ _ (m + 1),
      Nat.sum_range_choose_halfway, hp]
    omega
  · have hs := sum_range_succ' (Nat.choose (2 * m + 1)) (m + 1)
    rw [sum_range_succ, Nat.sum_range_choose_halfway, Nat.choose_zero_right] at hs
    simp only [hammingBallCard, Nat.reduceSub, one_pow, one_mul, pow_succ _ (2 * m + 1), hp]
    rw [sum_range_succ']
    simp only [Nat.choose_succ_succ' (2 * m + 1), sum_add_distrib, Nat.sum_range_choose_halfway,
      Nat.choose_zero_right]
    omega

variable {R J : Type} [Fintype J] {H : Matrix R J F2}

theorem repetition_kernel
    (h : LinearCode.ofCheck H = Submodule.span F2 {fun _ : J => (1 : F2)})
    (x : J → F2) : H *ᵥ x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [← LinearCode.mem_ofCheck, h, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · exact .inl (zero_smul _ _)
    · exact .inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private theorem complement_weight (x : J → F2) :
    hammingNorm x + hammingNorm (x + 1) = Fintype.card J := by
  have he : (univ.filter fun j => (x + 1) j ≠ 0) =
      univ.filter (fun j => ¬ x j ≠ 0) := by
    ext j
    rcases F2.eq_zero_or_eq_one (x j) with h | h <;> simp [h, CharTwo.add_self_eq_zero]
  rw [hammingNorm, hammingNorm, he, card_filter_add_card_filter_not, card_univ]

variable [Fintype R] [DecidableEq J]

theorem activeSites_of_repetition
    (h : LinearCode.ofCheck H = Submodule.span F2 {fun _ : J => (1 : F2)}) :
    H.activeSites = univ := by
  ext j
  exact iff_of_true (mem_activeSites.mpr ⟨1, (repetition_kernel h _).mpr (.inr rfl), one_ne_zero⟩)
    (mem_univ _)

/-- The critical deficit is the same central count in both parities.
Below that radius it vanishes. -/
theorem syndromeDeficit_repetition
    (h : LinearCode.ofCheck H = Submodule.span F2 {fun _ : J => (1 : F2)})
    {t : ℕ} (ht : 1 ≤ t) (hd : 2 * t ≤ Fintype.card J + 1) :
    H.syndromeDeficit t =
      if Fintype.card J ≤ 2 * t then (2 * t - 1).choose t else 0 := by
  have := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card J)
  let W := ball (0 : J → F2) t
  have eq (x y : J → F2) : H *ᵥ y = H *ᵥ x ↔ y = x ∨ y = x + 1 := by
    rw [← sub_eq_zero, ← mulVec_sub, repetition_kernel h, sub_eq_zero, sub_eq_iff_eq_add,
      add_comm 1]
  by_cases hu : Fintype.card J ≤ 2 * t
  case neg =>
    rw [ite_eq_right hu]
    have inj : Set.InjOn H.mulVec W := by
      intro x hx y hy he
      rcases (eq y x).mp he with h | h
      · exact h
      · have hx' : hammingNorm x ≤ t := by simpa [W, ball, hammingDist_zero_left] using hx
        have hy' : hammingNorm y ≤ t := by simpa [W, ball, hammingDist_zero_left] using hy
        rw [h] at hx'
        have := complement_weight y
        omega
    change W.card - (W.image H.mulVec).card = _
    rw [card_image_of_injOn inj, Nat.sub_self]
  rw [ite_eq_left hu]
  have all (x : J → F2) (_ : x ∈ (univ : Finset (J → F2))) : H *ᵥ x ∈ W.image H.mulVec := by
    by_cases hx : hammingNorm x ≤ t
    · exact mem_image_of_mem _ (by simpa [W, ball, hammingDist_zero_left] using hx)
    · have hx' := complement_weight x
      refine mem_image.mpr ⟨x + 1, ?_, (eq x _).mpr (.inr rfl)⟩
      simp only [W, ball, mem_filter, mem_univ, hammingDist_zero_left, true_and]
      omega
  have count (s) (hs : s ∈ W.image H.mulVec) :
      (univ.filter fun x => H *ᵥ x = s).card = 2 := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hs
    have he : (univ.filter fun y => H *ᵥ y = H *ᵥ x) = {x, x + 1} := by
      ext y
      simp [eq]
    rw [he, card_pair (by simp)]
  have hfull := card_eq_sum_card_fiberwise all
  rw [sum_congr rfl count, sum_const, smul_eq_mul, card_univ, Fintype.card_fun,
    show Fintype.card F2 = 2 from ZMod.card _] at hfull
  have hw : W.card = hammingBallCard 2 (Fintype.card J) t := by
    unfold W
    rw [card_ball, show Fintype.card F2 = 2 from ZMod.card _]
  change W.card - (W.image H.mulVec).card = _
  have := twice_ball ht hd hu
  omega

end Matrix
