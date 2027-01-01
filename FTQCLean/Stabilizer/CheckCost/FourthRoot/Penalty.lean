/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Score

/-!
# A joint price for local parity and edge count

The cost of four or more interactions is reduced by at most
the number of odd vertices at the site. For a prescribed price
the extremal class proportions in the resulting quadratic
inequality are `3 : 3 : 2`. The asymmetry matters when bounding
the constant in the fourth-root correction.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}

/-- Net charge for a site after crediting its contribution
to the parity budget. A site of load at most three pays zero. -/
def penalty (g : κ → Symp ι F2) (i : ι) := 6 * excess g i - #(oddRows g i)

omit [DecidableEq κ] in
theorem penalty_bounds (g : κ → Symp ι F2) (i : ι) :
    2 * excess g i ≤ penalty g i ∧ penalty g i ≤ 6 * excess g i := by
  have := oddRows_le g i
  unfold penalty excess
  omega

omit [DecidableEq κ] in
private theorem odd_price (g : κ → Symp ι F2) (i : ι) :
    #(oddRows g i) + (if siteLoad g i ≤ 1 then 2 else 0) + penalty g i ≤
      (if siteLoad g i ≤ 2 then 2 else 0) + (if i ∈ stars g then 2 else 0) + 6 * excess g i := by
  have hh := oddRows_cost g i
  unfold penalty
  by_cases hs : siteLoad g i ≤ 3
  · rw [show excess g i = 0 by unfold excess; omega] at hh ⊢
    omega
  have := oddRows_le g i
  rw [ite_eq_right (show ¬siteLoad g i ≤ 1 by omega)]
  unfold excess
  omega

/-- Total parity charge with the actual odd degrees retained
at all the expensive sites outside the peak. -/
theorem penalty_budget (g : κ → Symp ι F2) (p : ι)
    (ho : ∀ j k, form (g j) (g k) = 0)
    (hp : ∀ i, siteLoad g i = 2 → ∀ t, 1 ≤ #(labels g (i, t))) :
    2 * #(occupied g) + 5 * siteLoad g p + narrow g p + (∑ i ∈ univ.erase p, penalty g i) ≤
      2 * #(light g 2) + 2 * #(stars g) + 6 * (∑ i, excess g i) + 18 := by
  have hh := sum_le_sum (s := univ) fun i _ => odd_price g i
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, smul_eq_mul] at hh
  rw [← add_sum_erase _ (penalty g) (mem_univ p)] at hh
  have ht : #(oddRows g p) + narrow g p ≤ siteLoad g p := oddRows_narrow g (.refl κ) p
  have hu := occupied_cost g ho hp
  have he : 5 * siteLoad g p + narrow g p ≤ penalty g p + 18 := by
    unfold penalty excess
    omega
  unfold light at *
  omega

omit [DecidableEq κ] in
/-- Keep the shift by eighteen explicit for sharper finite
bounds when paying for exceptional sites as well as edges. -/
theorem score_shift (g : κ → Symp ι F2) (i : ι) {w : κ → κ → ℤ}
    (hs : ∀ j k, w j k = w k j) (hb : ∀ j k, w j k ≤ 4) (hl : 3 < siteLoad g i) :
    21 * score g w i ≤ 2 * ((penalty g i : ℤ) + 18) ^ 2 := by
  classical
  obtain ⟨A, B, C, f, hodd⟩ :
      ∃ A B C, Frame g i A B C ∧ #(oddRows g i) ≤ #A + #B := by
    rcases oddRows_eq g i with hh | ⟨t, ht⟩
    · exact ⟨_, _, _, Frame.xyz g i, by simp [hh.2.2]⟩
    obtain ⟨A, B, C, f, hf⟩ := Frame.of_label g i t
    exact ⟨A, B, C, f, by rw [ht, hf, card_union_of_disjoint f.ab]⟩
  have hq : 21 * score g w i ≤ 2 * (5 * (#A : ℤ) + 5 * #B + 6 * #C) ^ 2 := by
    have h (X Y : Finset κ) : rectangle w X Y ≤ (#X : ℤ) * #Y * 4 :=
      (sum_le_sum fun j _ => sum_le_sum fun k _ => hb j k).trans_eq (by simp [mul_assoc])
    rw [f.score_eq hs]
    linarith only [h A B, h A C, h B C, sq_nonneg ((#A : ℤ) - #B),
      sq_nonneg ((#A : ℤ) + #B - 3 * #C)]
  have hp : 5 * (#A : ℤ) + 5 * #B + 6 * #C ≤ (penalty g i : ℤ) + 18 := by
    unfold penalty excess
    have := f.load
    omega
  exact hq.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by omega) hp 2) (by decide))

omit [DecidableEq κ] in
/-- Pricing edges with this charge costs a factor of 21/2,
with a lower-order term linear in the load. -/
theorem score_penalty (g : κ → Symp ι F2) (i : ι) {w : κ → κ → ℤ}
    (hs : ∀ j k, w j k = w k j) (hb : ∀ j k, w j k ≤ 4) :
    21 * score g w i ≤ 2 * (penalty g i : ℤ) ^ 2 + 432 * siteLoad g i := by
  classical
  by_cases hl : siteLoad g i ≤ 3
  · have hh : (siteLoad g i : ℤ) ^ 2 ≤ 3 * siteLoad g i := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    linarith only [score_bound_four g i hs hb, hh, sq_nonneg (penalty g i : ℤ),
      Int.natCast_nonneg (siteLoad g i)]
  have hu : (penalty g i : ℤ) + 18 ≤ 6 * siteLoad g i := by
    unfold penalty excess
    omega
  have ht := score_shift g i hs hb (by omega)
  linarith only [ht, hu]

end Symp.Checks.Corners
