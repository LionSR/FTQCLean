/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.Repeated.Passage

/-!
# Improved operating points without ancilla reset

All points refer to the circuit of Wang, Fowler and Hollenberg
(arXiv:1009.3686, Fig. 1). Different preparation and measurement
assumptions give different statements. See `RepeatedPassage` for the
finite test and `RepeatedThreshold` for the definitions of the models.
-/

namespace FowlerCircuit

open FowlerCircuit.Directed

/-- Noiseless preparation, common gate, idle and projection error rate. -/
theorem standard_rate (b : CheckBasis) :
    let p : ℚ := 173 / 100000
    Repeated b p p p p 0 (803 / 1000) (26 / 25) (repeatedStandardExp b) := by
  cases b <;> decide +kernel

/-- Common rate including preparation. -/
theorem full_rate (b : CheckBasis) :
    let p : ℚ := 1589 / 1000000
    Repeated b p p p (2 * p) 0 (19 / 20) (51 / 50) (repeatedRegionExp b) := by
  cases b <;> decide +kernel

/-- Idle rate `4p/5`, projection and preparation rates `8p/15`. -/
theorem balanced_rate (b : CheckBasis) :
    let p : ℚ := 178 / 100000
    Repeated b p (4 / 5 * p) (8 / 15 * p) (2 * (8 / 15 * p)) 0 (19 / 20)
      (21 / 20) (repeatedRegionExp b) := by
  cases b <;> decide +kernel

/-- Idle rate `p/1000`, projection and preparation rates `p/100`. -/
theorem ionTrap_rate (b : CheckBasis) :
    let p : ℚ := 228 / 100000
    Repeated b p (p / 1000) (p / 100) (2 * (p / 100)) 0 (19 / 20)
      (51 / 50) (repeatedRegionExp b) := by
  cases b <;> decide +kernel

/-- Arbitrary split between wrong projections and wrong reports. -/
theorem misreport_rate (b : CheckBasis) :
    let p : ℚ := 117 / 100000
    Repeated b p p p (2 * p) p (803 / 1000) (27 / 25) (repeatedMisreportExp b) := by
  cases b <;> decide +kernel

/-- An operating point for `standardRates` below threshold. -/
theorem standard_per_mille (b : CheckBasis) :
    let p : ℚ := 1 / 1000
    Repeated b p p p p 0 (98 / 125) (233 / 100) (repeatedStandardExp b) := by
  cases b <;> decide +kernel

/-- A common error cap of one per mille, including wrong reports. -/
theorem misreport_per_mille (b : CheckBasis) :
    let p : ℚ := 1 / 1000
    Repeated b p p p (2 * p) p (4 / 5) (89 / 50) (repeatedMisreportExp b) := by
  cases b <;> decide +kernel

end FowlerCircuit
