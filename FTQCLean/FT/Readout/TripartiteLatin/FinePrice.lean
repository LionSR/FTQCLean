/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.PeakPrice
import FTQCLean.FT.Readout.TripartiteLatin.Saving
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.FineWindow

/-!
# A direct readout with a sixteenth-root remainder

The resource cap is imposed on all three quantities for the
upper bound and on just one for the lower bound. The two
estimates share the same payload-dependent square root.
-/

open StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout

variable {k t ρ n A T : ℕ}

theorem Direct.fine (s : Balanced k t ρ) (hn : k + (3 * t + 1 - ρ) ≤ n) (ha : n - k ≤ A) :
    Direct n k A (n + 2 * k + finePrice k t ρ) (3 * t + 1 - ρ) := by
  rw [← s.checks] at hn ⊢
  exact .of_latin_batches s.design hn ha

/-- Optimize the premium over all lengths and control counts. -/
theorem freeExcess_fine (h : Balanced k k.sqrt ρ) :
    FineWindow k ρ (freeExcess k (3 * k.sqrt + 1 - ρ)) := by
  obtain ⟨he, _, _, hu⟩ := (Direct.fine h (A := 3 * k.sqrt + 1 - ρ) le_rfl (by omega)).free_price
  have := hu.relaxed.peak_price (peak_size h.room) (min_le_left _ _)
  exact ⟨h.room, by omega, he⟩

/-- The same two-sided estimate holds for the minimum gate
count at any compatible register size and control budget. -/
theorem deadlineGates_fine (h : Balanced k k.sqrt ρ) (ha : n - k ≤ A)
    (ht : min T (min A (n - k)) = 3 * k.sqrt + 1 - ρ) :
    FineWindow k ρ (deadlineGates n k A T - (n + 2 * k)) := by
  have := h.room
  obtain ⟨hd, hu⟩ := deadlineGates_spec
    ((Direct.fine h (by omega : k + (3 * k.sqrt + 1 - ρ) ≤ n) ha).mono
      le_rfl le_rfl le_rfl (by omega : 3 * k.sqrt + 1 - ρ ≤ T))
  have := hd.relaxed.peak_price (peak_size h.room) ht.le
  exact ⟨h.room, by omega, by omega⟩

/-- Any competing relaxed schedule, even of a different length
or width, must pay within the indicated gap of our schedule. -/
theorem Relaxed.fine_gap {G : ℕ} (h : Relaxed n k A G T)
    (hk : 65536 * (ρ + 1) ≤ k.sqrt) (ht : min T (min A (n - k)) ≤ 3 * k.sqrt + 1 - ρ) :
    n + 2 * k + finePrice k k.sqrt ρ ≤
      G + 20 * (span k.sqrt ρ).sqrt.sqrt.sqrt + 2 * ρ + 77 := by
  have := h.peak_price (peak_size hk) ht
  have := FineWindow.bid hk
  have := FineWindow.ceiling (peakDemand k ρ)
  omega

/-- The first third of each square interval also admits a
tighter bound with no layers removed. -/
theorem tight_fine (hk : 65536 ≤ k.sqrt) (hq : 3 * k ≤ 3 * k.sqrt ^ 2 + 2 * k.sqrt) :
    finePrice k k.sqrt 0 ≤ freeExcess k (3 * k.sqrt + 1) + 20 * k.sqrt.sqrt.sqrt.sqrt + 77 := by
  have h := freeExcess_fine (Balanced.at_floor (ρ := 0) (by omega : 65536 * (0 + 1) ≤ k.sqrt)
    (fun _ => hq))
  simpa [span] using h.gap

end PauliReadout
