/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Classical.CharacterSum
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Interference between two sums over the orientations of a code

The discarded and retained parts for a single orientation are orthogonal.
A bound for each of the two orders of every balanced split therefore
bounds the full overlap at a cost independent of the number of orientations.
-/

open Matrix
open scoped RealInnerProductSpace

namespace Reliability.OutcomeSplit

noncomputable section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The sum over one side of the split given by a. -/
def side (f : (ι → F2) → E) (a : ι → F2) (c : F2) : E :=
  ∑ i with a ⬝ᵥ i = c, f i

private theorem count (i j : ι → F2) (h : i ≠ j) :
    2 * ∑ a : ι → F2, (if a ⬝ᵥ i ≠ a ⬝ᵥ j then (1 : ℝ) else 0) =
      (2 : ℝ) ^ Fintype.card ι := by
  have he (a : ι → F2) : 2 * (if a ⬝ᵥ i ≠ a ⬝ᵥ j then (1 : ℝ) else 0) =
      1 - (-1 : ℝ) ^ (a ⬝ᵥ (i - j)).val := by
    rw [dotProduct_sub]
    by_cases hw : a ⬝ᵥ i = a ⬝ᵥ j
    · simp [hw]
    rw [ite_eq_left hw, F2.eq_one_of_ne_zero (sub_ne_zero.mpr hw)]
    rw [show (1 : F2).val = 1 from rfl]
    norm_num
  rw [Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, F2.sum_neg_one_pow_dotProduct, ite_eq_right (sub_ne_zero.mpr h)]
  simp

private theorem mixed (f g : (ι → F2) → E) (a : ι → F2) :
    ⟪side f a 0, side g a 1⟫ + ⟪side f a 1, side g a 0⟫ =
      ∑ i, ∑ j, (if a ⬝ᵥ i ≠ a ⬝ᵥ j then (1 : ℝ) else 0) * ⟪f i, g j⟫ := by
  simp only [side, sum_inner]
  simp only [inner_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : a ⬝ᵥ i = 0
  · simp only [hi, zero_ne_one, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : a ⬝ᵥ j = 0
    · simp [hj]
    simp [F2.eq_one_of_ne_zero hj]
  simp only [F2.eq_one_of_ne_zero hi, one_ne_zero, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : a ⬝ᵥ j = 0
  · simp [hj]
  simp [F2.eq_one_of_ne_zero hj]

/-- The two orders of every split together count each off-diagonal
inner product half as many times as there are orientations. -/
theorem identity (f g : (ι → F2) → E) (h : ∀ i, ⟪f i, g i⟫ = 0) :
    2 * ∑ a, (⟪side f a 0, side g a 1⟫ + ⟪side f a 1, side g a 0⟫) =
      (2 : ℝ) ^ Fintype.card ι * ⟪∑ i, f i, ∑ i, g i⟫ := by
  simp_rw [mixed]
  rw [Finset.sum_comm, sum_inner, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm, inner_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases he : i = j
  · subst j
    simp [h i]
  rw [← Finset.sum_mul, ← mul_assoc, count i j he]

/-- Bounds for the cross terms of all splits give a bound for the
total overlap. The functional zero gives an empty side. -/
theorem overlap (f g : (ι → F2) → E) (h : ∀ i, ⟪f i, g i⟫ = 0)
    {u : ℝ} (hu : 0 ≤ u)
    (hs : ∀ a : ι → F2, a ≠ 0 → ∀ c d : F2, c ≠ d →
      |⟪side f a c, side g a d⟫| ≤ u) :
    |⟪∑ i, f i, ∑ i, g i⟫| ≤ 4 * u := by
  have one (a : ι → F2) :
      |⟪side f a 0, side g a 1⟫ + ⟪side f a 1, side g a 0⟫| ≤ u + u := by
    by_cases ha : a = 0
    · simpa [ha, side] using add_nonneg hu hu
    exact (abs_add_le _ _).trans (add_le_add (hs a ha 0 1 zero_ne_one)
      (hs a ha 1 0 one_ne_zero))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℝ) ^ Fintype.card ι)
  have hh := congrArg abs (identity f g h)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by positivity : 0 < (2 : ℝ) ^ Fintype.card ι)] at hh
  rw [← hh]
  refine le_trans (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ one i)) zero_le_two) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact le_of_eq (by ring)

/-- If both the full output and the retained part have almost unit
squared norm, small split overlaps force the discarded part to be small. -/
theorem discarded (f g : (ι → F2) → E) (h : ∀ i, ⟪f i, g i⟫ = 0)
    {u a b : ℝ} (hu : 0 ≤ u)
    (hs : ∀ x : ι → F2, x ≠ 0 → ∀ c d : F2, c ≠ d →
      |⟪side f x c, side g x d⟫| ≤ u)
    (ha : ‖(∑ i, f i) + ∑ i, g i‖ ^ 2 ≤ 1 + a)
    (hb : 1 - b ≤ ‖∑ i, g i‖ ^ 2) :
    ‖∑ i, f i‖ ^ 2 ≤ a + b + 8 * u := by
  have he := (abs_le.mp (overlap f g h hu hs)).1
  rw [norm_add_sq_real] at ha
  linarith


end

end Reliability.OutcomeSplit
