/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.PeakTest
import FTQCLean.FT.Readout.Bounds.PeakCap

/-!
# Testing integer gate and peak budgets together

The test is useful below the uniform threshold for a saving.
Only the five integer inequalities of `PeakTest` and one failed
edge count are required after choosing the two offsets.
-/

open StabCode.Work

namespace PauliReadout

variable {n k A G T e ρ δ Y : ℕ}

theorem Relaxed.edge_test (h : Relaxed n k A G T) (hk : 0 < k)
    (p : PeakTest k e ρ δ Y) (hg : G ≤ n + 2 * k + e)
    (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    HasEdges k e ρ Y := by
  obtain ⟨_, _, hm, hl, hd, hw, hb⟩ := h.bounded_basis hk
  obtain ⟨_, _, _, _, _, _, _, c, hc, _⟩ :=
    StabCode.Work.capped_profile hm.isGeneratedBy hd hl (hw.trans hg)
      (fun i => (hb i).trans ht) hk p.high
  exact p.edges c hc

/-- A failed test forces a strictly larger premium, even over
arbitrary register lengths and schedules. -/
theorem Relaxed.gates_of_failed_test (h : Relaxed n k A G T) (hk : 0 < k)
    (p : PeakTest k e ρ δ Y) (hf : ¬HasEdges k e ρ Y)
    (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    n + 2 * k + (e + 1) ≤ G := by
  by_contra! hn
  exact hf (h.edge_test hk p (by omega) ht)

theorem Relaxed.peak_of_failed_test (h : Relaxed n k A G T) (hk : 0 < k)
    (p : PeakTest k e ρ δ Y) (hf : ¬HasEdges k e ρ Y)
    (hg : G ≤ n + 2 * k + e) :
    3 * k.sqrt + 1 - ρ < min T (min A (n - k)) := by
  by_contra! hn
  exact hf (h.edge_test hk p hg hn)

/-- If a circuit comes within one of the certified floor,
the three optima lie in intervals of length one or two. -/
theorem near_minima {s : ℕ} (h : Direct (k + (s + 1)) k (s + 1)
    (k + (s + 1) + 2 * k + e) (s + 1))
    (hl : ∀ {n A T : ℕ}, Relaxed n k A (n + 2 * k + e) T → s ≤ min T (min A (n - k))) :
    spare k e ∈ Set.Icc s (s + 1) ∧ depthAtPremium k e ∈ Set.Icc s (s + 1) ∧
      wiresAtPremium k e ∈ Set.Icc (2 * s) (2 * (s + 1)) := by
  have hm := iff_spare.mp h.work_bound
  have hs := hl (Direct.of_premium hm.1).relaxed
  obtain ⟨_, _, hd⟩ := depthAtPremium_spec hm.1
  have ht := hl hd.relaxed
  obtain ⟨_, _, _, hw, hb⟩ := wiresAtPremium_spec hm.1
  have hw' := hl hw.relaxed
  have := h.depth_le
  have := h.wires_le
  simp only [Set.mem_Icc]
  omega

end PauliReadout
