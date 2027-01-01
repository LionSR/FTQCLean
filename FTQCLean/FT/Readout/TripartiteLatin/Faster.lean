/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.PeakCap
import FTQCLean.FT.Readout.TripartiteLatin.Saving
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FastWindow

/-!
# Optimal prices under faster clocks

The upper estimates fit a single fixed length with a control
per spare site. The lower estimates still hold with two of the
three budgets unconstrained, and even for relaxed circuits.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k m n A G T e : ℕ}

theorem Relaxed.faster_lower (h : Relaxed n k A G T) (hk : 65536 * (m + 2) ≤ k.sqrt)
    (hu : min T (min A (n - k)) ≤ 3 * k.sqrt - m) :
    3 * (n + 2 * k) + 23 * k.sqrt + (fastDemand k m - 1).sqrt + 1 ≤
      3 * G + 58 + 10 * m := by
  obtain ⟨_, _, hm, hl, hd, hg, ht⟩ := h.bounded_basis (by have := Nat.sqrt_le_self k; omega)
  have := h.payload_bound
  have := StabCode.Work.faster_lower (e := G - (n + 2 * k)) hm.isGeneratedBy hd hl
    (hg.trans (by omega)) (fun i => (ht i).trans hu) hk
  omega

/-- Reduce all three budgets in one direct readout. -/
theorem Direct.faster (hk : 65536 * (m + 2) ≤ k.sqrt)
    (hn : k + (3 * k.sqrt - m) ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + batchPrice k k.sqrt (m + 1)) (3 * k.sqrt - m) := by
  have s := Saving.at_floor (ρ := m + 1) (by omega) hk
  have he : 3 * k.sqrt + 1 - (m + 1) = 3 * k.sqrt - m := by omega
  exact he ▸ Direct.saving s (by omega) ha

/-- Uniform interval with arbitrary length and control count. -/
theorem freeExcess_faster (hk : 65536 * (m + 2) ≤ k.sqrt) :
    FastWindow k m (freeExcess k (3 * k.sqrt - m)) := by
  obtain ⟨he, _, _, hu⟩ := (Direct.faster hk (A := 3 * k.sqrt - m) le_rfl (by omega)).free_price
  have := hu.relaxed.faster_lower hk (min_le_left _ _)
  exact ⟨by omega, he⟩

/-- The same interval at fixed length whenever the minimum
of the three budgets is `3t-m`. -/
theorem deadlineGates_faster (hk : 65536 * (m + 2) ≤ k.sqrt) (ha : n - k ≤ A)
    (ht : min T (min A (n - k)) = 3 * k.sqrt - m) :
    FastWindow k m (deadlineGates n k A T - (n + 2 * k)) := by
  obtain ⟨hd, hu⟩ := deadlineGates_spec
    ((Direct.faster hk (by omega : k + (3 * k.sqrt - m) ≤ n) ha).mono
      le_rfl le_rfl le_rfl (by omega : 3 * k.sqrt - m ≤ T))
  have := hd.relaxed.faster_lower hk ht.le
  constructor <;> omega

end PauliReadout
