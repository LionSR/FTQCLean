/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Pricing

/-!
# A positive lower bound on the second moment off the peak

Suppose the rank, smallest peak class, numbers of single edges
and stars and load on exceptions are all within a linear error
of their extremal values. The imbalance in the integral class
sizes must be paid for by a square of excess elsewhere.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

namespace SitePartition

variable (h : SitePartition g p D T S E)
include h

private theorem larger_odd (f : Frame g p A B C) (hx : oddRows g p = A ∪ B)
    (hb : #C < #B) :
    60 * #D ≤ 24 * #A + 36 * #B + 48 * #S +
      4 * (∑ i ∈ univ.erase p, excess g i) ^ 2 + 48 * ∑ i ∈ E, siteLoad g i := by
  have hh := h.price_difference f hx
  have hl : (#A : ℤ) ≤ (#A : ℤ) * ((#B : ℤ) - #C) :=
    le_mul_of_one_le_right (by omega) (by omega)
  apply Int.ofNat_le.mp
  push_cast
  linarith only [hh, hl]

private theorem larger_even (f : Frame g p A B C) (ha : #A < #C) (hb : #B < #C) :
    24 * (#A + #B) + 12 * #D ≤ 18 * Fintype.card κ + 24 * #S +
      4 * (∑ i ∈ univ.erase p, excess g i) ^ 2 + 24 * ∑ i ∈ E, siteLoad g i := by
  have hh := h.price_cut f
  have hl : (#A : ℤ) ≤ (#A : ℤ) * ((#C : ℤ) - #B) :=
    le_mul_of_one_le_right (by omega) (by omega)
  have hr : (#B : ℤ) ≤ (#B : ℤ) * ((#C : ℤ) - #A) :=
    le_mul_of_one_le_right (by omega) (by omega)
  apply Int.ofNat_le.mp
  push_cast
  linarith only [hh, hl, hr]

/-- The two price tests cover all possible orderings of the
three Pauli classes. The term quadratic in excess is essential
when the tolerances are of lower order than `t`. -/
theorem imbalance {t d : ℕ} (ht : 11 * d ≤ t) (hp : 0 < t)
    (hr : 3 * Fintype.card κ ≤ 9 * t + d) (hz : t ≤ narrow g p + 3 * d)
    (hd : 4 * t ≤ 3 * #D + d) (hs : 3 * #S ≤ t + 17 * d)
    (he : (∑ i ∈ E, siteLoad g i) ≤ 20 * d) :
    t ≤ 2 * (∑ i ∈ univ.erase p, excess g i) ^ 2 + 400 * d := by
  have hn := h.peak_odd_bound
  rcases oddRows_eq g p with hh | ⟨u, hu⟩
  · rw [hh.2.2, card_empty] at hn
    omega
  obtain ⟨A, B, C, f, hx⟩ := Frame.of_label g p u
  have hA := f.min_le
  have hB := f.rotate.min_le
  have hC := f.rotate.rotate.min_le
  have hm : siteLoad g p ≤ Fintype.card κ := card_le_univ _
  rw [f.load] at hm
  have heq := hu.trans hx
  obtain ⟨nb, na⟩ := f.imbalance heq (by omega) (by omega)
  rcases lt_or_gt_of_ne nb with hb | hb
  · rcases lt_or_gt_of_ne na with ha | ha
    · have := h.larger_even f ha hb
      omega
    have := h.larger_odd f.swap (heq.trans (union_comm _ _)) ha
    omega
  have := h.larger_odd f heq hb
  omega

end SitePartition

end Symp.Checks.Corners
