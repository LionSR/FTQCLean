/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TotalGates.Distribution

/-!
# Position-sensitive readout prices

The tests evaluate the three peaks, the wrap at the final
offset, and exact counts without enumerating a square interval.
-/

open StabCode.Work Filter Finset

namespace ReadoutPositionTests

/-- The finite lower bound starts at this square. -/
example : 502702 ≤ premium (2 ^ 32) ∧ 12885601200 ≤ totalWork (2 ^ 32) := by
  have hr : Nat.sqrt (2 ^ 32) = 65536 := Nat.sqrt_eq 65536
  have hk : 65536 ≤ Nat.sqrt (2 ^ 32) := hr.ge
  have hp := premium_thirds_lower hk
  have hg := totalWork_thirds hk
  have h : positionRoot (2 ^ 32) = 958 := by decide +kernel
  rw [hr, h] at hp hg
  omega

/-- Boundary between successive thirds, then the last integer
before the next square. -/
example : positionDemand (1200000 ^ 2 + 800000) = 56 * 1200000 ∧
    positionDemand (1200000 ^ 2 + 1600000) = 56 * 1200000 ∧
    positionDemand (1200000 ^ 2 + 2400000) = 56 * 1200000 := by
  decide +kernel

/-- The three maxima are simultaneous when `6 ∣ t`. -/
theorem three_peaks {m : ℕ} :
    let t := 6 * m
    positionDemand (t ^ 2 + m) = 98 * t ∧
    positionDemand (t ^ 2 + 5 * m) = 98 * t ∧
    positionDemand (t ^ 2 + 9 * m) = 98 * t := by
  intro t
  have hp {v j : ℕ} (hv : v ≤ 2 * t) (he : 3 * v = 2 * (j * t) + 3 * m) :
      positionDemand (t ^ 2 + v) = 98 * t := by
    rw [demand_third (j := j) (u := 3 * m) (sqrt_offset hv) (by omega) (by unfold t; omega)]
    unfold t
    omega
  unfold t at *
  exact ⟨hp (j := 0) (by omega) (by omega), hp (j := 1) (by omega) (by omega),
    hp (j := 2) (by omega) (by omega)⟩

/-- A later peak where the first position test gives no improvement. -/
example : 7668257 ≤ premium 1000001500000 ∧ 3000015168259 ≤ totalWork 1000001500000 := by
  have hr : Nat.sqrt 1000001500000 = 1000000 :=
    sqrt_offset (t := 1000000) (v := 1500000) (by decide)
  have hk : 65536 ≤ Nat.sqrt 1000001500000 := by rw [hr]; decide
  have hp := premium_thirds_lower hk
  have hg := totalWork_thirds hk
  have h : positionRoot 1000001500000 = 4950 := by decide +kernel
  rw [hr, h] at hp hg
  omega

example : #(highOffsets 1000000 (21 * 1000000)) = 1000001 := by
  rw [highOffsets_half (t := 1000000) (by decide)]
  decide

example : #(highOffsets (10 ^ 12) (21 * 10 ^ 12)) = 1000000000001 := by
  rw [highOffsets_half (by decide)]
  decide

/-- Upper quartile certificate for both gate prices. -/
example : 1 / 4 ≤ liminf (gateFraction (175 / 2)) atTop := by
  convert gateFraction_liminf (x := 175 / 2) (by norm_num) using 1
  norm_num

end ReadoutPositionTests
