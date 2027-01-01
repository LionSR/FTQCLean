/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.BalancedCost

/-!
# Small executable checks of the pipelined resource calculation

The first column is the deadline in two-qubit layers before late
sign correction. Then come the demand on the balanced weight profile,
the cost with a single width and the number of correction layers
for that common width.
-/

open PauliReadout

private def table (T : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let c := copiesNeeded 656 T
  (T, copiesNeeded 648 T + 11 * c, 12 * c, 12 ⌈/⌉ c)

example : [15, 16, 17, 20, 25, 30, 40, 50, 60, 65, 70, 100, 200, 300, 656].map table =
    [(15, 911, 912, 1), (16, 791, 792, 1), (17, 719, 720, 1), (20, 551, 552, 1),
     (25, 396, 396, 1), (30, 312, 312, 1), (40, 228, 228, 1), (50, 180, 180, 1),
     (60, 144, 144, 1), (65, 132, 132, 2), (70, 120, 120, 2), (100, 84, 84, 2),
     (200, 48, 48, 3), (300, 36, 36, 4), (656, 12, 12, 12)] := by
  decide +kernel

example : copiesNeeded 0 1 = 1 := by decide

example : copiesNeeded 1 1 = 1 := by decide

example : copiesNeeded 646 15 * 4 + copiesNeeded 660 15 * 8 = 904 := by decide +kernel

example : throughput 74 15 = 646 ∧ throughput 76 15 = 660 := by decide +kernel
