/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode

/-!
# The `[[61, 1, 9]]` `6.6.6` triangular color code

The `6.6.6` (hexagonal) triangular color code of distance `9`: 18 hexagons and 12 faces of
weight four on the boundary.

The qubits are numbered along the lattice, so that at most nine faces are open at a time, and the
lower bound for the distance is a trellis (`Trellis.Check`) with one slot for each open face and one
for the parity. A logical operator of weight `9` along one side gives the upper bound.

## Main statements

* `ColorCode2D.tri61_numLogical`: the code encodes one logical qubit.
* `ColorCode2D.tri61_distance`: the distance is `9`.
-/

open Finset

namespace ColorCode2D

/-- The `[[61, 1, 9]]` `6.6.6` triangular color code: 30 faces on 61 qubits. -/
def tri61 : ColorComplex2D (Fin 61) (Fin 30) where
  face := ![
    ({0, 1, 2, 3} : Finset (Fin 61)),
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
    {44, 45, 53, 54},
    {38, 39, 45, 46, 54, 55},
    {46, 47, 55, 56},
    {40, 41, 47, 48, 56, 57},
    {48, 49, 57, 58},
    {42, 43, 49, 50, 58, 59},
    {50, 51, 59, 60}
  ]
  color := ![0, 2, 1, 0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0, 2, 1, 2, 1, 2, 1, 2,
    1]
  disjoint_same_color := by decide +kernel
  even_face := by decide +kernel
  even_inter := by decide +kernel

theorem tri61_exists_mem_face : ∀ f, ∃ v ∈ tri61.face f, ∀ g ≠ f, Fin.val g ≤ Fin.val f →
    v ∉ tri61.face g := by
  decide +kernel

theorem tri61_finrank_C_X : Module.finrank F2 tri61.toCSSCode.C_X = 30 :=
  (tri61.finrank_C_X_of_peel Fin.val tri61_exists_mem_face).trans (Fintype.card_fin 30)

/-- `tri61` encodes exactly `1` logical qubit. -/
theorem tri61_numLogical : tri61.toStabCode.numLogical = 1 :=
  tri61.numLogical_eq_one_of_peel (by simp) Fin.val tri61_exists_mem_face

/-- The slots of the faces in the trellis: at most 9 faces are open at a time. -/
def tri61Slot : Fin 30 → ℕ :=
  ![0, 1, 2, 0, 1, 3, 4, 2, 0, 1, 3, 4, 5, 6, 2, 0, 1, 3, 4, 5, 6, 2, 7, 3, 8, 4, 0, 5, 1, 6]

/-- **No logical operator has weight less than `9`**, from a trellis with `2 ^ 10` states. -/
theorem tri61_xDistGE : tri61.toCSSCode.XDistGE 9 :=
  tri61.xDistGE_of_trellis (b := 9) (e := 4) (d := 8) (by decide) tri61_numLogical tri61Slot
    (by decide +kernel)

/-- **The `X`-distance of `tri61` is `9`.** -/
theorem tri61_xDistance : tri61.toCSSCode.xDistance = 9 :=
  tri61.xDistance_eq_of_xDistGE
    (s := {52, 53, 54, 55, 56, 57, 58, 59, 60})
    (by decide +kernel) (by decide +kernel) tri61_xDistGE

/-- The `Z`-distance of `tri61` is `9`. -/
theorem tri61_zDistance : tri61.toCSSCode.zDistance = 9 :=
  tri61.zDistance_eq_xDistance.trans tri61_xDistance

/-- **The distance of `tri61` is `9`.** -/
theorem tri61_distance : tri61.toStabCode.distance = 9 :=
  tri61.distance_eq_xDistance.trans tri61_xDistance

end ColorCode2D
