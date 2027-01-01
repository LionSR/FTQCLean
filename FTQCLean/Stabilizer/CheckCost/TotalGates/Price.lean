/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.SharpCap
import FTQCLean.Stabilizer.CheckCost.TotalGates.Uniform

/-!
# A lower price for a deadline with free register length

For `U = 3t+1-ρ` and `t ≥ 65536 + 4200ρ`, a cap of `U` on
any one of the three resources forces the total price
`3k + U + (23t + √D - 48 - 10ρ)/3`, where
`D = 63(k-t²) + (56+42ρ)t`. The same square-root penalty
holds as at a prescribed length, now charging for `U`
sites even if a competitor uses fewer.
-/

namespace StabCode.Work

/-- A certificate with only natural-number inequalities.
`b,u,v` control the peak region and `δ,Y` the shift to the cap. -/
structure TotalPeakTest (k e ρ b u v δ Y : ℕ) : Prop where
  region : PeakRegion k (3 * k.sqrt + 1 - ρ + e) b u v
  shift : PeakShift k e ρ δ Y 1 (2 * k.sqrt + 1 - 2 * v) (3 * k.sqrt + 1 - ρ - u)

variable {k e ρ b u v δ Y G U c y : ℕ}

theorem PeakWork.total_edges (h : PeakWork k G U) (p : TotalPeakTest k e ρ b u v δ Y)
    (hg : G ≤ 3 * k + (3 * k.sqrt + 1 - ρ + e))
    (ht : U ≤ 3 * k.sqrt + 1 - ρ) :
    HasEdges k e ρ Y := by
  obtain ⟨n, S, M, hm, hl, hd, hw, hb⟩ := h
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  have := (show Work n k 3 G from ⟨S, M, hm, hd, hl, hw⟩).lower
  obtain ⟨_, _, _, _, _, _, _, c, hu, hv, hc, he⟩ :=
    p.region.profile (e := G - (n + 2 * k)) hm.isGeneratedBy hd hl (hw.trans (by omega))
      (fun i => (hb i).trans ht) (by omega)
  have := c.full
  have := c.rows
  exact p.shift.edges c hc (by omega) (by omega) (by omega)

private theorem uniform_test (hk : 65536 + 4200 * ρ ≤ k.sqrt)
    (hl : 8 ≤ c) (hv : 100 * c ≤ 800 + ρ) (hu : 14 * k.sqrt + 3 * ρ ^ 2 ≤ 2 * k.sqrt * c)
    (he : 23 * k.sqrt + y = 3 * e + 40 + 9 * ρ + c)
    (hy : 48 ≤ y) (hn : 7 * ρ ^ 2 + y ^ 2 < peakDemand k ρ) :
    TotalPeakTest k e ρ (k.sqrt / 6) (3 * k.sqrt - k.sqrt / 180) (11 * k.sqrt / 12)
      (ρ + c) (2 * y - 74) := by
  have hh := peak_demand_small hk (show y ^ 2 ≤ peakDemand k ρ by omega)
  have ht := Nat.sub_add_cancel (show 74 ≤ 2 * y by omega)
  have hr := Nat.sub_add_cancel (show ρ ≤ 3 * k.sqrt + 1 by omega)
  refine ⟨PeakRegion.uniform (by omega) ?_ ?_, PeakShift.price_test hk hl hv hu he hy hn ?_ ?_⟩
  · linarith only [hk, he, hr, hv, hy, Nat.zero_le ρ]
  · linarith only [he, hr, hh, hl, Nat.zero_le ρ]
  · have hw : 6 * (2 * k.sqrt + 1 - 2 * (11 * k.sqrt / 12)) ≤ k.sqrt + 17 := by omega
    norm_num
    linarith only [hw, hh, hk, ht, hv, Nat.zero_le ρ]
  have hd : 180 * (3 * k.sqrt + 1 - ρ - (3 * k.sqrt - k.sqrt / 180)) ≤ k.sqrt + 180 :=
    by omega
  norm_num
  linarith only [hd, hh, hk, ht, hr, Nat.zero_le ρ]

namespace PeakWork

variable (h : PeakWork k G U) (hk : 65536 + 4200 * ρ ≤ k.sqrt)
  (ht : U ≤ 3 * k.sqrt + 1 - ρ)
include h hk ht

private theorem squared (hg : G ≤ 3 * k + (3 * k.sqrt + 1 - ρ + e))
    (he : 23 * k.sqrt ≤ 3 * e) :
    peakDemand k ρ ≤ 7 * ρ ^ 2 +
      (3 * e + 40 + 9 * ρ + shiftCost k.sqrt ρ - 23 * k.sqrt) ^ 2 := by
  by_contra! hn
  obtain ⟨hl, hv, hu⟩ := PeakShift.shift_bounds hk
  have hy := Nat.add_sub_of_le (show 23 * k.sqrt ≤ 3 * e + 40 + 9 * ρ + shiftCost k.sqrt ρ
    by omega)
  have p := uniform_test hk hl hv hu hy (by omega) hn
  exact PeakShift.cap_fails hk hl hy (by omega) hn (h.total_edges p hg ht)

/-- The total budget forces the full square-root price, including
the dependence on the position between consecutive squares. -/
theorem total_peak_square (hg : G ≤ 3 * k + (3 * k.sqrt + 1 - ρ + e)) :
    23 * k.sqrt ≤ 3 * e ∧ peakDemand k ρ ≤ 7 * ρ ^ 2 +
      (3 * e + 40 + 9 * ρ + shiftCost k.sqrt ρ - 23 * k.sqrt) ^ 2 := by
  suffices he : 23 * k.sqrt ≤ 3 * e from ⟨he, h.squared hk ht hg he⟩
  by_contra! hn
  let m := (23 * k.sqrt + 2) / 3
  have hm : 23 * k.sqrt ≤ 3 * m := by unfold m; omega
  have hx := h.squared hk ht (hg.trans (Nat.add_le_add_left (Nat.add_le_add_left
    (by omega : e ≤ m) _) _)) hm
  have hv := (PeakShift.shift_bounds hk).2.1
  have hy : 3 * m + 40 + 9 * ρ + shiftCost k.sqrt ρ - 23 * k.sqrt ≤ 50 + 10 * ρ := by
    unfold m
    omega
  unfold peakDemand at hx
  nlinarith only [hx, Nat.pow_le_pow_left hy 2, hk, Nat.mul_le_mul_left ρ hk,
    Nat.zero_le ρ, Nat.zero_le (ρ ^ 2), Nat.zero_le (k - k.sqrt ^ 2)]

theorem total_peak_price :
    3 * (3 * k + (3 * k.sqrt + 1 - ρ)) + 23 * k.sqrt + (peakDemand k ρ - 1).sqrt + 1 ≤
      3 * G + 48 + 10 * ρ := by
  obtain ⟨he, hs⟩ := h.total_peak_square (e := G - (3 * k + (3 * k.sqrt + 1 - ρ)))
    hk ht (by omega)
  have := price_of_peak_square hk he hs
  omega

end PeakWork

end StabCode.Work
