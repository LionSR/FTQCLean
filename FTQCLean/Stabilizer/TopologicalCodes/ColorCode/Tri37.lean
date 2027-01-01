/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode

/-!
# The `[[37, 1, 7]]` `6.6.6` triangular color code

The `6.6.6` (hexagonal) triangular color code of distance `7`: nine hexagons and nine faces of
weight four on the boundary.

The lower bound for the distance is a trellis (`Trellis.Check`) with one slot for each open face and
one for the parity. A logical operator of weight `7` gives the upper bound.

## Main statements

* `ColorCode2D.tri37_numLogical`: the code encodes one logical qubit.
* `ColorCode2D.tri37_distance`: the distance is `7`.
-/

open Finset

namespace ColorCode2D

/-- The `[[37, 1, 7]]` `6.6.6` triangular color code: 18 faces on 37 qubits. -/
def tri37 : ColorComplex2D (Fin 37) (Fin 18) where
  face := ![
    ({1, 2, 7, 8} : Finset (Fin 37)),
    {3, 4, 9, 10},
    {5, 6, 11, 12},
    {0, 1, 7, 13},
    {2, 3, 8, 9, 14, 15},
    {4, 5, 10, 11, 16, 17},
    {7, 8, 13, 14, 18, 19},
    {9, 10, 15, 16, 20, 21},
    {11, 12, 17, 22},
    {14, 15, 19, 20, 23, 24},
    {16, 17, 21, 22, 25, 26},
    {18, 19, 23, 27},
    {20, 21, 24, 25, 28, 29},
    {23, 24, 27, 28, 30, 31},
    {25, 26, 29, 32},
    {28, 29, 31, 32, 33, 34},
    {30, 31, 33, 35},
    {33, 34, 35, 36}
  ]
  color := ![0, 0, 0, 1, 1, 1, 2, 2, 2, 0, 0, 1, 1, 2, 2, 0, 1, 2]
  disjoint_same_color := by decide +kernel
  even_face := by decide +kernel
  even_inter := by decide +kernel

theorem tri37_exists_mem_face : ∀ f, ∃ v ∈ tri37.face f, ∀ g ≠ f, Fin.val g ≤ Fin.val f →
    v ∉ tri37.face g := by
  decide +kernel

theorem tri37_finrank_C_X : Module.finrank F2 tri37.toCSSCode.C_X = 18 :=
  (tri37.finrank_C_X_of_peel Fin.val tri37_exists_mem_face).trans (Fintype.card_fin 18)

/-- `tri37` encodes exactly `1` logical qubit. -/
theorem tri37_numLogical : tri37.toStabCode.numLogical = 1 :=
  tri37.numLogical_eq_one_of_peel (by simp) Fin.val tri37_exists_mem_face

/-- **No logical operator has weight less than `7`**, from a trellis with `2 ^ 8` states. -/
theorem tri37_xDistGE : tri37.toCSSCode.XDistGE 7 :=
  tri37.xDistGE_of_trellis (b := 7) (e := 3) (d := 6) (by decide) tri37_numLogical
    ![1, 3, 5, 0, 2, 4, 6, 1, 3, 0, 2, 4, 5, 1, 0, 2, 3, 0] (by decide +kernel)

/-- **The `X`-distance of `tri37` is `7`.** -/
theorem tri37_xDistance : tri37.toCSSCode.xDistance = 7 :=
  tri37.xDistance_eq_of_xDistGE (s := {6, 12, 22, 26, 32, 34, 36})
    (by decide +kernel) (by decide +kernel) tri37_xDistGE

/-- The `Z`-distance of `tri37` is `7`. -/
theorem tri37_zDistance : tri37.toCSSCode.zDistance = 7 :=
  tri37.zDistance_eq_xDistance.trans tri37_xDistance

/-- **The distance of `tri37` is `7`.** -/
theorem tri37_distance : tri37.toStabCode.distance = 7 :=
  tri37.distance_eq_xDistance.trans tri37_xDistance

end ColorCode2D
