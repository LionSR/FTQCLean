/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.PairedLatin.Budget
import FTQCLean.FT.Readout.Bounds.DeadlineCost
import FTQCLean.Stabilizer.CheckCost.CornerParity.Compression

/-!
# Compressed affine prices and simultaneous work and time

An upper bound on the universal premium gives an explicit
sufficient length for its exact attainment without any deadline.
With a deadline, the paired construction proves a bound on the
excess paid over the best unconstrained price.
-/

open StabCode.Work Symp.Checks.PairedLatin

namespace PauliReadout

variable {n k A G T e : ℕ}

/-- The exact unconstrained gate count from the compressed
length onward. The optimizing basis is scheduled diagonally. -/
theorem leastGates_compressed (he : premium k ≤ e)
    (hn : k + allowance k e ≤ n) (ha : n - k ≤ A) :
    leastGates n k A = n + 2 * k + premium k := by
  have hd := direct_of_work ha ((iff_of_allowance he hn).mpr le_rfl)
  obtain ⟨⟨_, h⟩, hu⟩ := leastGates_spec hd
  exact hu.antisymm h.payload_bound

theorem extra_compressed {B : ℕ} (m : ℕ) (he : premium k ≤ e)
    (hn : k + allowance k e ≤ n) (ha : n - k ≤ A) (hb : n + m - k ≤ B) :
    leastGates (n + m) k B = leastGates n k A + m := by
  rw [leastGates_compressed he (hn.trans (Nat.le_add_right _ _)) hb,
    leastGates_compressed he hn ha]
  omega

/-- The quadratic obstruction holds for all feasible clocks,
including clocks with control copies and signed corrections. -/
theorem Direct.premium_lower (h : Direct n k A (n + 2 * k + e) T) :
    529 * k ≤ 9 * (e + 3) ^ 2 + 1564 * e := by
  have he : premium k ≤ e := by have := h.payload_bound; omega
  exact (premium_parity k).trans (by gcongr)

/-- **One design for three resources.** The deadline overhead
above the unrestricted minimum is at most fourth-root order
even when the number of available controls is just `n−k`. -/
theorem paired_prices (hn : k + room k ≤ n) (ha : n - k ≤ A)
    (ht : ticks k ≤ T) :
    n + 2 * k + premium k ≤ leastGates n k A ∧
    leastGates n k A ≤ deadlineGates n k A T ∧
    deadlineGates n k A T ≤ n + 2 * k + cost k ∧
    Direct n k A (deadlineGates n k A T) T := by
  obtain ⟨hd, hu⟩ := deadlineGates_spec
    ((Direct.paired hn ha).mono le_rfl le_rfl le_rfl ht)
  obtain ⟨⟨_, h⟩, hl⟩ := leastGates_spec hd
  exact ⟨h.payload_bound, hl, hu, hd⟩

theorem paired_surcharge (hn : k + room k ≤ n) (ha : n - k ≤ A) (ht : ticks k ≤ T) :
    deadlineGates n k A T ≤ leastGates n k A +
      (9 * (13 * k.sqrt).sqrt + 12 * (2 * (13 * k.sqrt).sqrt).sqrt + 129) := by
  obtain ⟨hl, _, hu, _⟩ := paired_prices hn ha ht
  have := premium_parity_lower k
  unfold cost at hu
  omega

end PauliReadout
