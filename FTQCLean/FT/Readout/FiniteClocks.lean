/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.FirstClock

/-!
# Exact budgets in the initial range of ranks

These are scalar inequalities on at most four clocks per rank.
No code, schedule, or register of exponentially growing size is
enumerated in the kernel.
-/

open Finset StabCode

namespace PauliReadout

/-- The longest one-error block of rank `r` for `r ≥ 4`. -/
def packedLength (r : ℕ) := (2 ^ r - (if r % 2 = 0 then 1 else 8)) / 3

theorem packed_length {n r w : ℕ} (hp : PackedWeight n r w) : packedLength r = n := by
  unfold packedLength
  rcases hp.size with he | he
  · have := hp.full_rank he
    rw [ite_eq_left (by omega : r % 2 = 0)]
    omega
  have := hp.seven_rank he
  rw [ite_eq_right (by omega : r % 2 ≠ 0)]
  omega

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
