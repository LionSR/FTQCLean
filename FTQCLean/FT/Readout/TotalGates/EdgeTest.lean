/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Cost
import FTQCLean.Stabilizer.TotalGates.Region
import FTQCLean.Stabilizer.FourthRoot.PeakTest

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

/-- A certificate with only natural-number inequalities.
`b,u,v` control the peak region and `δ,Y` the shift to the cap. -/
structure TotalPeakTest (k e ρ b u v δ Y : ℕ) : Prop where
  region : PeakRegion k (3 * k.sqrt + 1 - ρ + e) b u v
  shift : PeakShift k e ρ δ Y 1 (2 * k.sqrt + 1 - 2 * v) (3 * k.sqrt + 1 - ρ - u)

variable {k e ρ b u v δ Y n A T G : ℕ}

theorem Relaxed.total_edges (h : Relaxed n k A G T) (p : TotalPeakTest k e ρ b u v δ Y)
    (hg : G ≤ 3 * k + (3 * k.sqrt + 1 - ρ + e))
    (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    HasEdges k e ρ Y := by
  have hk : 0 < k := by have := p.region.size; have := Nat.sqrt_le_self k; omega
  obtain ⟨S, _, hm, hl, hd, hw, hb⟩ := h.bounded_basis hk
  have hr := S.rank_add_numLogical
  rw [Fintype.card_fin] at hr
  have := h.payload_bound
  obtain ⟨_, _, _, _, _, _, _, c, hu, hv, hc, he⟩ :=
    p.region.profile (e := G - (n + 2 * k)) hm.isGeneratedBy hd hl (hw.trans (by omega))
      (fun i => (hb i).trans ht) (by omega)
  have := c.full
  have := c.rows
  exact p.shift.edges c hc (by omega) (by omega) (by omega)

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

end PauliReadout
