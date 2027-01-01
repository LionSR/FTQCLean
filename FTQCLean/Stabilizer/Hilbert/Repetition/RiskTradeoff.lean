/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.SplitBounds
import FTQCLean.Stabilizer.Hilbert.Repetition.CheckBudget
import FTQCLean.Stabilizer.Hilbert.Surface.MatchingLoss

/-!
# Sharp check-weight transition for repetition products

For odd distance `d ≥ 7`, a bound of seven on the quantum check
weight forces a leading coefficient of order `d² choose(d,t)`.
Weight eight permits the exact optimum `2d choose(d,t)`, attained
by the four-site construction. For check weight at most five the
ordinary open square is itself optimal.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}

/-- The check bases enter the two bounds only through the total
number of weight-two rows. Only a factor of two separates the two
estimates on the excess over the line count. -/
theorem sandwich (h : RepBasis H) (k : RepBasis K) (ht : 4 ≤ t) (hm : m + 1 = 2 * t - 1) :
    let b := (links H).card + (links K).card
    (((2 * (m + 1) + b * m) * (m + 1).choose t : ℕ) : ℝ) ≤ (hgp H K).toStabCode.leadingRisk t ∧
    (hgp H K).toStabCode.leadingRisk t ≤
      (((2 * (m + 1) + b * (2 * m)) * (m + 1).choose t : ℕ) : ℝ) := by
  have hd := StabCode.le_distance_iff.mp (h.distance k).ge
  dsimp only
  rw [leadingRisk_eq_independentCount hd (by omega) (by omega) (by omega) (by omega),
    independentCount, h.count k (by omega) hm, k.count h (by omega) hm,
    Nat.cast_le, Nat.cast_le]
  have hk := k.split_bounds hm
  have hh := h.split_bounds hm
  constructor
  · refine le_trans ?_ (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk.1) _)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh.1) _))
    exact le_of_eq (by ring)
  · refine le_trans (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hk.2) _)
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh.2) _)) ?_
    exact le_of_eq (by ring)

theorem lower_of_links (h : RepBasis H) (k : RepBasis K) (ht : 4 ≤ t) (hm : m + 1 = 2 * t - 1)
    {b : ℕ} (hb : b ≤ (links H).card + (links K).card) :
    (((2 * (m + 1) + b * m) * (m + 1).choose t : ℕ) : ℝ) ≤ (hgp H K).toStabCode.leadingRisk t :=
  le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_right m hb) _))) (h.sandwich k ht hm).1

/-- A uniform upper bound, even for dense check bases. -/
theorem upper (h : RepBasis H) (k : RepBasis K) (ht : 4 ≤ t) (hm : m + 1 = 2 * t - 1) :
    (hgp H K).toStabCode.leadingRisk t ≤
      (((2 * (m + 1) + 4 * m ^ 2) * (m + 1).choose t : ℕ) : ℝ) := by
  refine le_trans (h.sandwich k ht hm).2 (Nat.cast_le.mpr (Nat.mul_le_mul_right _
    (Nat.add_le_add_left ?_ _)))
  exact le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add h.links_le k.links_le))
    (le_of_eq (by ring))

/-- **Weight seven forces a quadratic prefactor.** -/
theorem seven_lower (h : RepBasis H) (k : RepBasis K) (ht : 4 ≤ t) (hm : m + 1 = 2 * t - 1)
    (hx : (hgpHX H K).RowWeightLe 7) (hz : (hgpHZ H K).RowWeightLe 7) :
    (((2 * (m + 1) + (m - 2) * m) * (m + 1).choose t : ℕ) : ℝ) ≤
      (hgp H K).toStabCode.leadingRisk t :=
  h.lower_of_links k ht hm (h.seven k hm hx hz)

theorem six_lower (h : RepBasis H) (k : RepBasis K) (ht : 4 ≤ t) (hm : m + 1 = 2 * t - 1)
    (hx : (hgpHX H K).RowWeightLe 6) (hz : (hgpHZ H K).RowWeightLe 6) :
    (((2 * (m + 1) + m * m) * (m + 1).choose t : ℕ) : ℝ) ≤
      (hgp H K).toStabCode.leadingRisk t :=
  h.lower_of_links k ht hm (h.six k (by omega) hx hz)

/-- **Optimality of the open square at check weight at most five.** -/
theorem surface_optimal (h : RepBasis H) (k : RepBasis K) (ht : 4 ≤ t) (hm : m + 1 = 2 * t - 1)
    (hx : (hgpHX H K).RowWeightLe 5) (hz : (hgpHZ H K).RowWeightLe 5) :
    (surfaceCode m).toStabCode.leadingRisk t ≤ (hgp H K).toStabCode.leadingRisk t := by
  refine le_trans ?_ (h.sandwich k ht hm).1
  rw [leadingRisk_surfaceCode_odd (by omega : 3 ≤ t) hm, ← hm, h.five k (by omega) hx,
    k.five h (by omega) (swapped_row_weight hz), Nat.cast_le]
  exact le_of_eq (by ring)

end HGP.RepBasis
