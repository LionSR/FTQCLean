/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode

/-!
# The `[[91, 1, 11]]` `6.6.6` triangular color code

The `6.6.6` (hexagonal) triangular color code of distance `11`: 30 hexagons and 15 faces of
weight four on the boundary.

The qubits are numbered along the lattice, so that at most eleven faces are open at a time, and the
lower bound for the distance is a trellis (`Trellis.Check`) with one slot for each open face and one
for the parity. A logical operator of weight `11` along one side gives the upper bound.

## Main statements

* `ColorCode2D.tri91_numLogical`: the code encodes one logical qubit.
* `ColorCode2D.tri91_distance`: the distance is `11`.
-/

open Finset

namespace ColorCode2D

/-- The `[[91, 1, 11]]` `6.6.6` triangular color code: 45 faces on 91 qubits. -/
def tri91 : ColorComplex2D (Fin 91) (Fin 45) where
  face := ![
    ({0, 1, 2, 3} : Finset (Fin 91)),
    {1, 2, 4, 5},
    {2, 3, 5, 6, 8, 9},
    {4, 5, 7, 8, 10, 11},
    {6, 9, 12, 13},
    {7, 10, 14, 15},
    {8, 9, 11, 12, 16, 17},
    {10, 11, 15, 16, 20, 21},
    {12, 13, 17, 18, 22, 23},
    {14, 15, 19, 20, 24, 25},
    {16, 17, 21, 22, 26, 27},
    {18, 23, 28, 29},
    {19, 24, 30, 31},
    {20, 21, 25, 26, 32, 33},
    {22, 23, 27, 28, 34, 35},
    {24, 25, 31, 32, 38, 39},
    {26, 27, 33, 34, 40, 41},
    {28, 29, 35, 36, 42, 43},
    {30, 31, 37, 38, 44, 45},
    {32, 33, 39, 40, 46, 47},
    {34, 35, 41, 42, 48, 49},
    {36, 43, 50, 51},
    {37, 44, 52, 53},
    {38, 39, 45, 46, 54, 55},
    {40, 41, 47, 48, 56, 57},
    {42, 43, 49, 50, 58, 59},
    {44, 45, 53, 54, 62, 63},
    {46, 47, 55, 56, 64, 65},
    {48, 49, 57, 58, 66, 67},
    {50, 51, 59, 60, 68, 69},
    {52, 53, 61, 62, 70, 71},
    {54, 55, 63, 64, 72, 73},
    {56, 57, 65, 66, 74, 75},
    {58, 59, 67, 68, 76, 77},
    {60, 69, 78, 79},
    {61, 70, 80, 81},
    {70, 71, 81, 82},
    {62, 63, 71, 72, 82, 83},
    {72, 73, 83, 84},
    {64, 65, 73, 74, 84, 85},
    {74, 75, 85, 86},
    {66, 67, 75, 76, 86, 87},
    {76, 77, 87, 88},
    {68, 69, 77, 78, 88, 89},
    {78, 79, 89, 90}
  ]
  color := ![0, 2, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 1,
    1, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1]
  disjoint_same_color := by decide +kernel
  even_face := by decide +kernel
  even_inter := by decide +kernel

theorem tri91_exists_mem_face : ∀ f, ∃ v ∈ tri91.face f, ∀ g ≠ f, Fin.val g ≤ Fin.val f →
    v ∉ tri91.face g := by
  decide +kernel

theorem tri91_finrank_C_X : Module.finrank F2 tri91.toCSSCode.C_X = 45 :=
  (tri91.finrank_C_X_of_peel Fin.val tri91_exists_mem_face).trans (Fintype.card_fin 45)

/-- `tri91` encodes exactly `1` logical qubit. -/
theorem tri91_numLogical : tri91.toStabCode.numLogical = 1 :=
  tri91.numLogical_eq_one_of_peel (by simp) Fin.val tri91_exists_mem_face

/-- The slots of the faces in the trellis: at most 11 faces are open at a time. -/
def tri91Slot : Fin 45 → ℕ :=
  ![0, 1, 2, 0, 1, 3, 4, 2, 0, 1, 3, 4, 5, 6, 2, 0, 1, 3, 4, 5, 6, 2, 7, 8, 0, 1, 3, 4, 5, 6, 2,
    7, 8, 0, 1, 9, 6, 10, 2, 3, 7, 4, 8, 5, 0]

/-- **No logical operator has weight less than `11`**, from a trellis with `2 ^ 12` states. -/
theorem tri91_xDistGE : tri91.toCSSCode.XDistGE 11 :=
  tri91.xDistGE_of_trellis (b := 11) (e := 4) (d := 10) (by decide) tri91_numLogical tri91Slot
    (by decide +kernel)

/-- **The `X`-distance of `tri91` is `11`.** -/
theorem tri91_xDistance : tri91.toCSSCode.xDistance = 11 :=
  tri91.xDistance_eq_of_xDistGE
    (s := {80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90})
    (by decide +kernel) (by decide +kernel) tri91_xDistGE

/-- The `Z`-distance of `tri91` is `11`. -/
theorem tri91_zDistance : tri91.toCSSCode.zDistance = 11 :=
  tri91.zDistance_eq_xDistance.trans tri91_xDistance

/-- **The distance of `tri91` is `11`.** -/
theorem tri91_distance : tri91.toStabCode.distance = 11 :=
  tri91.distance_eq_xDistance.trans tri91_xDistance

end ColorCode2D
