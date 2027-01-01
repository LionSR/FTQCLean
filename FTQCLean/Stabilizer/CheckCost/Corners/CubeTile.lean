/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.Tail

/-!
# The cube construction for a peak data load of four

Use the twelve edges of a cube as the row labels. Put a site at
each of eight vertices, with three incident edges of different
Pauli types. Put a site at each of six faces, with its two opposite
pairs of edges of types X and Z. Every corner is counted exactly
twice in the commutator. The mean load is only `24/7`.
-/

open Finset FTQCLean.Cert.SyndromeColumns

namespace Symp.Checks

/-- Three banks of four parallel edges, least significant bit
first. The eight vertices precede the six faces. -/
def cubePairs : List Pair :=
  [(17, 257), (66, 258), (20, 516), (72, 520), (33, 1025), (130, 1026),
    (36, 2052), (136, 2056), (80, 768), (160, 3072), (3, 1280), (12, 2560), (5, 48), (10, 192)]

def cubeRows : Fin 12 → Symp (Fin 14) F2 := matrix 12 cubePairs

/-- All rows have weight four. -/
theorem cube_weight (j : Fin 12) : weight (cubeRows j) = 4 := by
  change weight (matrix 12 cubePairs j) = 4
  rw [← touches_eq]
  exact (show ∀ i : Fin 12, touches i cubePairs = 4 by decide +kernel) j

/-- Forty-eight incidences, fourteen sites, and all forty-two
nonzero single-error columns have weight at least two. -/
theorem cube_tile : Tile cubeRows 2 4 48 := by
  have h := check_sound (r := 12) (L := cubePairs) (by decide +kernel)
  exact ⟨h.1, h.2, by decide +kernel, by decide +kernel, by simp [cube_weight]⟩

end Symp.Checks
