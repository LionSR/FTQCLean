/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.SplitRigidity
import FTQCLean.Stabilizer.Hilbert.Repetition.RiskTradeoff

/-!
# When the open square is optimal

The universal lower estimate at a fixed number of weight-two rows
is tight precisely when each factor containing such a row faces a
matrix of column weight at most two. In particular every repetition
product with quantum check weight at most four has the same leading
loss. Allowing weight five adds only strictly worse codes.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}

private theorem mul_split_iff (k : RepBasis K) (ht : 3 ≤ t) (hm : m + 1 = 2 * t - 1)
    (b : ℕ) : b * (splitMasks K (m + 1) t).card = b * (m * (m + 1).choose t) ↔
      b = 0 ∨ K.ColWeightLe 2 := by
  rw [← k.split_eq_iff ht hm]
  rcases b.eq_zero_or_pos with h | h
  · simp [h]
  · exact ⟨fun e => Or.inr (Nat.eq_of_mul_eq_mul_left h e), fun e =>
      congrArg (b * ·) (e.resolve_left h.ne')⟩

theorem sandwich_eq_iff (h : RepBasis H) (k : RepBasis K) (ht : 4 ≤ t)
    (hm : m + 1 = 2 * t - 1) :
    let b := (links H).card + (links K).card
    (hgp H K).toStabCode.leadingRisk t =
      (((2 * (m + 1) + b * m) * (m + 1).choose t : ℕ) : ℝ) ↔
      ((links H).card = 0 ∨ K.ColWeightLe 2) ∧ ((links K).card = 0 ∨ H.ColWeightLe 2) := by
  have hd := StabCode.le_distance_iff.mp (h.distance k).ge
  dsimp only
  rw [leadingRisk_eq_independentCount hd (by omega) (by omega) (by omega) (by omega),
    independentCount, h.count k (by omega) hm, k.count h (by omega) hm, Nat.cast_inj,
    ← k.mul_split_iff (by omega) hm, ← h.mul_split_iff (by omega) hm]
  let g := (m + 1).choose t
  have he : (2 * (m + 1) + ((links H).card + (links K).card) * m) * g =
      ((m + 1) * g + (links H).card * (m * g)) +
      ((m + 1) * g + (links K).card * (m * g)) := by ring
  rw [he]
  have hh := Nat.mul_le_mul_left (links K).card (h.split_bounds hm).1
  have hk := Nat.mul_le_mul_left (links H).card (k.split_bounds hm).1
  dsimp only [g] at *
  omega

theorem row_two (h : RepBasis H) (he : (links H).card = m) : H.RowWeightLe 2 := by
  rw [h.card_links] at he
  have hh := filter_card_eq (he.trans (Fintype.card_fin m).symm |>.trans card_univ.symm)
  exact fun i => (hh i (mem_univ _)).le

/-- **No benefit from weight five.** Among all maximum-weight-five
presentations of this type, exactly those of maximum weight at most
four attain the open-square optimum. -/
theorem surface_eq_iff (h : RepBasis H) (k : RepBasis K) (ht : 4 ≤ t) (hm : m + 1 = 2 * t - 1)
    (hx : (hgpHX H K).RowWeightLe 5) (hz : (hgpHZ H K).RowWeightLe 5) :
    (hgp H K).toStabCode.leadingRisk t = (surfaceCode m).toStabCode.leadingRisk t ↔
      (hgpHX H K).RowWeightLe 4 ∧ (hgpHZ H K).RowWeightLe 4 := by
  have hh := h.five k (by omega) hx
  have hk := k.five h (by omega) (swapped_row_weight hz)
  have he := h.sandwich_eq_iff k ht hm
  dsimp only at he
  rw [hh, hk, or_iff_right (by omega : m ≠ 0), or_iff_right (by omega : m ≠ 0),
    show 2 * (m + 1) + (m + m) * m = 2 * (m + 1 + m ^ 2) by ring] at he
  rw [leadingRisk_surfaceCode_odd (by omega : 3 ≤ t) hm, ← hm, he]
  exact ⟨fun ⟨c, d⟩ => ⟨rowWeightLe_hgpHX (h.row_two hh) c, rowWeightLe_hgpHZ d (k.row_two hk)⟩,
    fun ⟨x, z⟩ => ⟨h.col_of_check (by omega) x,
      k.col_of_check (by omega) (swapped_row_weight z)⟩⟩

end HGP.RepBasis
