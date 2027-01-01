/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.PeakCap
import FTQCLean.Stabilizer.CheckCost.FourthRoot.SharpCap

/-!
# A sharper finite obstruction for all three readout resources

The projection and unit-cut tests charge even a relaxed circuit
for each missing unit of peak capacity. At a fixed premium the
strict version rules out any of the three resource reductions.
-/

open StabCode.Work

namespace PauliReadout

variable {n k A G T e ρ : ℕ}

/-- Keep the smaller quadratic correction when the saving grows. -/
theorem Relaxed.peak_square (h : Relaxed n k A G T) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (hu : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    let e := G - (n + 2 * k)
    23 * k.sqrt ≤ 3 * e ∧ peakDemand k ρ ≤
      7 * ρ ^ 2 + (3 * e + 40 + 9 * ρ + shiftCost k.sqrt ρ - 23 * k.sqrt) ^ 2 := by
  obtain ⟨_, _, hm, hl, hd, hg, ht⟩ := h.bounded_basis (by have := Nat.sqrt_le_self k; omega)
  have := h.payload_bound
  exact StabCode.Work.peak_square hm.isGeneratedBy hd hl
    (hg.trans (by omega)) (fun i => (ht i).trans hu) hk

/-- A cap on just one resource forces the sharper premium. -/
theorem Relaxed.peak_price (h : Relaxed n k A G T) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (hu : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    3 * (n + 2 * k) + 23 * k.sqrt + (peakDemand k ρ - 1).sqrt + 1 ≤
      3 * G + 48 + 10 * ρ := by
  obtain ⟨_, _, hm, hl, hd, hg, ht⟩ := h.bounded_basis (by have := Nat.sqrt_le_self k; omega)
  have := h.payload_bound
  have := StabCode.Work.peak_lower (e := G - (n + 2 * k)) hm.isGeneratedBy hd hl
    (hg.trans (by omega)) (fun i => (ht i).trans hu) hk
  omega

theorem Relaxed.peak_floor (h : Relaxed n k A (n + 2 * k + e) T)
    (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (he : 3 * e + 48 + 10 * ρ < 23 * k.sqrt + (peakDemand k ρ - 1).sqrt + 1) :
    3 * k.sqrt + 1 - ρ < min T (min A (n - k)) := by
  by_contra! hn
  have := h.peak_price hk hn
  omega

/-- A matching circuit certifies the minima also for budgets
smaller than the uniform constructions require. -/
theorem exact_at_price {s : ℕ} (h : Direct (k + s) k s (k + s + 2 * k + e) s)
    (hk : 65536 + 5500 * ρ ≤ k.sqrt) (hs : s = 3 * k.sqrt + 1 - ρ + 1)
    (he : 3 * e + 48 + 10 * ρ < 23 * k.sqrt + (peakDemand k ρ - 1).sqrt + 1) :
    spare k e = s ∧ depthAtPremium k e = s ∧ wiresAtPremium k e = 2 * s := by
  apply minima_of_match h
  intro n A T hh
  rw [hs]
  exact hh.peak_floor hk he

end PauliReadout
