/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.FirstClock
import FTQCLean.Stabilizer.CheckCost.Redundancy.PackedLength

/-!
# Exact budgets in the initial range of ranks

These are scalar inequalities on at most four clocks per rank.
No code, schedule, or register of exponentially growing size is
enumerated in the kernel.
-/

open Finset StabCode

namespace PauliReadout

private def smallTest (r : ℕ) :=
  DeadlineRange (packedLength r) r ((3 * packedLength r + 1) / 4) (firstClock r) 4

private instance (r : ℕ) : Decidable (smallTest r) := by unfold smallTest; infer_instance

private theorem smallTests : ∀ r ∈ Ico 16 64, smallTest r := by decide +kernel

theorem finite_clocks {n r w : ℕ} (hp : PackedWeight n r w) (hr : 16 ≤ r) (hu : r < 64) :
    DeadlineRange n r w (firstClock r) 4 := by
  have hh := smallTests r (mem_Ico.mpr ⟨hr, hu⟩)
  unfold smallTest at hh
  rwa [packed_length hp, ← hp.weight] at hh

end PauliReadout
