/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.FiniteLower
import FTQCLean.Stabilizer.Hilbert.Repetition.SevenExcess
import FTQCLean.Stabilizer.Hilbert.ProtectedDimension.FourSiteChecks
import FTQCLean.Stabilizer.Hilbert.Surface.MatchingLoss

/-!
# Polynomial-rate lower bounds for repetition products

The leading coefficient gives a finite-rate lower bound up to `1/(10d)`
on the open square, `1/(18d)` with the four-site checks, and `1/(22d)`
uniformly over the entire weight-seven class. These are sufficient
intervals, with no claim that their endpoints are sharp.
-/

open Finset Matrix CSSCode

namespace HGP

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2} {p : ℝ}

namespace RepBasis

theorem finite_lower (h : RepBasis H) (k : RepBasis K) (ht : 3 ≤ t) (hm : m + 1 = 2 * t - 1)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (hh : H.ColWeightLe Δ) (hk : K.ColWeightLe Δ)
    (hH : H.RowWeightLe Δ) (hK : K.RowWeightLe Δ)
    (hp : 0 ≤ p) (hN : (((1 + 2 * Δ) * (2 * (m + 1)) : ℕ) : ℝ) * p ≤ 1) :
    p ^ t * (hgp H K).toStabCode.leadingRisk t ≤ (hgp H K).toStabCode.localRisk p := by
  have hd := StabCode.le_distance_iff.mp (h.distance k).ge
  refine HGP.finite_lower hd (by omega) ht (by simp; omega) (by simp; omega)
    hh hk hH hK hp hN ?_
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have he : m + 1 ≤ (1 + 2 * Δ) * (t - 1) := by
    exact le_trans (by omega : m + 1 ≤ 3 * (t - 1)) (Nat.mul_le_mul_right _ (by omega))
  have hn : (m + 1) * (m + 1) + m * m ≤ ((1 + 2 * Δ) * (2 * (m + 1))) * (t - 1) := by
    nlinarith [Nat.mul_le_mul_right (2 * (m + 1)) he]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hp) ?_
  rw [Nat.cast_mul, mul_right_comm]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hN

/-- **Uniform finite-rate lower bound for the entire weight-seven class.** -/
theorem seven_local (h : RepBasis H) (k : RepBasis K) (ht : 3 ≤ t) (hm : m + 1 = 2 * t - 1)
    (hx : (hgpHX H K).RowWeightLe 7) (hz : (hgpHZ H K).RowWeightLe 7)
    (hp : 0 ≤ p) (hN : 22 * (m + 1 : ℝ) * p ≤ 1) :
    p ^ t * (hgp H K).toStabCode.leadingRisk t ≤ (hgp H K).toStabCode.localRisk p := by
  have hu := swapped_row_weight hz
  refine h.finite_lower k ht hm (by decide : 1 ≤ 5)
    (k.col_of_check (by omega) hu) (h.col_of_check (by omega) hx)
    ((h.four_of_seven k (by omega) hx).mono (by decide))
    ((k.four_of_seven h (by omega) hu).mono (by decide)) hp ?_
  push_cast
  linarith only [hN]

end RepBasis

theorem FourSite.local_lower (ht : 3 ≤ t) (hm : m + 1 = 2 * t - 1)
    (hp : 0 ≤ p) (hN : 18 * (m + 1 : ℝ) * p ≤ 1) :
    p ^ t * ((2 * (m + 1) * (m + 1).choose t : ℕ) : ℝ) ≤ (FourSite.code m).localRisk p := by
  have h := FourSite.basis_odd ht hm
  have hw : (FourSite.check m).RowWeightLe 4 := fun i => (FourSite.row (by omega) i).le
  rw [← FourSite.optimal ht hm]
  refine h.finite_lower h ht hm (by decide : 1 ≤ 4) (FourSite.col m) (FourSite.col m)
    hw hw hp ?_
  push_cast
  linarith only [hN]

end HGP

theorem localRisk_surfaceCode_odd_lower {t m : ℕ} {p : ℝ} (ht : 3 ≤ t)
    (hm : m + 1 = 2 * t - 1) (hp : 0 ≤ p) (hN : 10 * (m + 1 : ℝ) * p ≤ 1) :
    p ^ t * ((2 * (m + 1 + m ^ 2) * (2 * t - 1).choose t : ℕ) : ℝ) ≤
      (surfaceCode m).toStabCode.localRisk p := by
  rw [← leadingRisk_surfaceCode_odd ht hm]
  have h : HGP.RepBasis (openRepCheck m) := rfl
  refine h.finite_lower h ht hm (by decide : 1 ≤ 2)
    (colWeightLe_openRepCheck m) (colWeightLe_openRepCheck m)
    (rowWeightLe_openRepCheck m) (rowWeightLe_openRepCheck m) hp ?_
  push_cast
  linarith only [hN]
