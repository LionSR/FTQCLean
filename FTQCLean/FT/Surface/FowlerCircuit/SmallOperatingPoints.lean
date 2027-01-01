/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.SmallBlossom

/-!
# Rates supported by the smaller blossom graphs

All operating points below hold in both bases. The parameters of
`Reset` and `Repeated` translate directly to output-law guarantees
via the theorems of `SmallBlossom`.
-/

namespace FowlerCircuit

open FowlerCircuit.Directed

/-! ### The ordinary blossom decoder -/

theorem unit_eightStep_rate (b : CheckBasis) :
    Reset b (9 / 10000) (9 / 10000) (23 / 500) (11 / 10) unitExp := by
  cases b <;> decide +kernel

theorem unit_sixStep_rate (b : CheckBasis) :
    Reset b (124 / 100000) 0 (23 / 500) (109 / 100) unitExp := by
  cases b <;> decide +kernel

theorem unit_sixStep_per_mille (b : CheckBasis) :
    Reset b (1 / 1000) 0 (21 / 500) (46 / 25) unitExp := by
  cases b <;> decide +kernel

/-! ### Costs 3 and 4 -/

theorem short_eightStep_rate (b : CheckBasis) :
    Reset b (1068 / 1000000) (1068 / 1000000) (203 / 500) (103 / 100) shortExp := by
  cases b <;> decide +kernel

theorem short_sixStep_rate (b : CheckBasis) :
    Reset b (137 / 100000) 0 (407 / 1000) (103 / 100) shortExp := by
  cases b <;> decide +kernel

theorem short_eightStep_per_mille (b : CheckBasis) :
    Reset b (1 / 1000) (1 / 1000) (201 / 500) (707 / 500) shortExp := by
  cases b <;> decide +kernel

theorem short_sixStep_per_mille (b : CheckBasis) :
    Reset b (1 / 1000) 0 (391 / 1000) (211 / 100) shortExp := by
  cases b <;> decide +kernel

/-! ### Costs 4 and 5 -/

theorem short_standard_rate (b : CheckBasis) :
    let p : ℚ := 168 / 100000
    Repeated b p p p p 0 (64 / 125) (21 / 20) (repeatedShortExp b false) := by
  cases b <;> decide +kernel

theorem short_full_rate (b : CheckBasis) :
    let p : ℚ := 155 / 100000
    Repeated b p p p (2 * p) 0 (64 / 125) (21 / 20) (repeatedShortExp b false) := by
  cases b <;> decide +kernel

theorem short_balanced_rate (b : CheckBasis) :
    let p : ℚ := 175 / 100000
    Repeated b p (4 / 5 * p) (8 / 15 * p) (2 * (8 / 15 * p)) 0 (64 / 125)
      (21 / 20) (repeatedShortExp b false) := by
  cases b <;> decide +kernel

theorem short_ionTrap_rate (b : CheckBasis) :
    let p : ℚ := 229 / 100000
    Repeated b p (p / 1000) (p / 100) (2 * (p / 100)) 0 (103 / 200)
      (21 / 20) (repeatedShortExp b false) := by
  cases b <;> decide +kernel

theorem short_misreport_rate (b : CheckBasis) :
    let p : ℚ := 115 / 100000
    Repeated b p p p (2 * p) p (497 / 1000) (21 / 20) (repeatedShortExp b true) := by
  cases b <;> decide +kernel

end FowlerCircuit
