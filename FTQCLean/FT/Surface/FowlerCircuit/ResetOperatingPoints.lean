/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.ResetThreshold

/-!
# Finite-distance operating points

The same decoder as at threshold, with a larger exponential base
at lower error rates. In particular, the estimates remain uniform at
the cutoffs in `RefinedThreshold`, even as its length sum diverges.
-/

namespace FowlerCircuit

open FowlerCircuit.Directed

theorem eightStep_at_960 (b : CheckBasis) : Eight b (1 / 960) (801 / 1000) (13 / 10) := by
  cases b <;> decide +kernel

theorem sixStep_at_740 (b : CheckBasis) : Six b (1 / 740) (4 / 5) (131 / 100) := by
  cases b <;> decide +kernel

theorem eightStep_per_mille (b : CheckBasis) : Eight b (1 / 1000) (4 / 5) (73 / 50) := by
  cases b <;> decide +kernel

theorem sixStep_per_mille (b : CheckBasis) : Six b (1 / 1000) (79 / 100) (211 / 100) := by
  cases b <;> decide +kernel

theorem eightStep_at_5000 (b : CheckBasis) : Eight b (1 / 5000) (3 / 4) 4 := by
  cases b <;> decide +kernel

theorem sixStep_at_5000 (b : CheckBasis) : Six b (1 / 5000) (37 / 50) (47 / 10) := by
  cases b <;> decide +kernel

end FowlerCircuit
