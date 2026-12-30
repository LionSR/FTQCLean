/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Cost

/-!
# A finite edge test with one total gate count

At a proposed cap `U = 3⌊√k⌋ + 1 - ρ` and gate count `3k+U+e`
the effective premium can exceed `e`, but by at most the gap
between `U` and the actual load `l`. Use the two-site test to
control the range and charge `U-l` explicitly in both
quadratic comparisons.
-/

open StabCode.Work

namespace PauliReadout

variable {k e ρ b u v δ Y n A T G : ℕ}

theorem Relaxed.total_edges (h : Relaxed n k A G T) (p : TotalPeakTest k e ρ b u v δ Y)
    (hg : G ≤ 3 * k + (3 * k.sqrt + 1 - ρ + e))
    (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    HasEdges k e ρ Y := by
  have hk : 0 < k := by have := p.region.size; have := Nat.sqrt_le_self k; omega
  exact (h.peak_work hk).total_edges p hg ht

/-- At any length, a cap on a single resource forces a
strictly larger total gate count if the edge test fails. -/
theorem Relaxed.total_gates_of_failed_test (h : Relaxed n k A G T)
    (p : TotalPeakTest k e ρ b u v δ Y) (hf : ¬HasEdges k e ρ Y)
    (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    3 * k + (3 * k.sqrt + 1 - ρ + e) < G :=
  lt_of_not_ge fun hh => hf (h.total_edges p hh ht)

theorem Relaxed.total_peak_of_failed_test (h : Relaxed n k A G T)
    (p : TotalPeakTest k e ρ b u v δ Y) (hf : ¬HasEdges k e ρ Y)
    (hg : G ≤ 3 * k + (3 * k.sqrt + 1 - ρ + e)) :
    3 * k.sqrt + 1 - ρ < min T (min A (n - k)) :=
  lt_of_not_ge fun ht => hf (h.total_edges p hg ht)

theorem Relaxed.total_peak_square (h : Relaxed n k A G T)
    (hk : 65536 + 4200 * ρ ≤ k.sqrt)
    (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ)
    (hg : G ≤ 3 * k + (3 * k.sqrt + 1 - ρ + e)) :
    23 * k.sqrt ≤ 3 * e ∧ peakDemand k ρ ≤ 7 * ρ ^ 2 +
      (3 * e + 40 + 9 * ρ + shiftCost k.sqrt ρ - 23 * k.sqrt) ^ 2 :=
  (h.peak_work (by have := Nat.sqrt_le_self k; omega)).total_peak_square hk ht hg

/-- The lower price holds at every length, even if the
competitor uses fewer spare sites than the cap. -/
theorem Relaxed.total_peak_price (h : Relaxed n k A G T)
    (hk : 65536 + 4200 * ρ ≤ k.sqrt)
    (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    3 * (3 * k + (3 * k.sqrt + 1 - ρ)) + 23 * k.sqrt + (peakDemand k ρ - 1).sqrt + 1 ≤
      3 * G + 48 + 10 * ρ :=
  (h.peak_work (by have := Nat.sqrt_le_self k; omega)).total_peak_price hk ht

end PauliReadout
