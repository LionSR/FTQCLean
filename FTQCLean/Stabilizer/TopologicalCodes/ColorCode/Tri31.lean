/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode

/-!
# The `[[31, 1, 7]]` `4.8.8` triangular color code

The third member of the `4.8.8` family after `[[7, 1, 3]]` and `[[17, 1, 5]]`: three octagons and
twelve faces of weight four.

The lower bound for the distance is a trellis (`Trellis.Check`) with one slot for each open face and
one for the parity. A logical operator of weight `7` gives the upper bound.

## Main statements

* `ColorCode2D.tri31_numLogical`: the code encodes one logical qubit.
* `ColorCode2D.tri31_distance`: the distance is `7`.
-/

open Finset

namespace ColorCode2D

/-- The `[[31, 1, 7]]` `4.8.8` triangular color code: 15 faces on 31 qubits. -/
def tri31 : ColorComplex2D (Fin 31) (Fin 15) where
  face := ![
    ({0, 1, 2, 3} : Finset (Fin 31)),
    {4, 5, 8, 9},
    {6, 7, 10, 11},
    {12, 13, 18, 19},
    {14, 15, 20, 21},
    {16, 17, 22, 23},
    {1, 3, 6, 7},
    {4, 8, 12, 13},
    {2, 3, 5, 6, 9, 10, 14, 15},
    {8, 9, 13, 14, 19, 20, 25, 26},
    {10, 11, 15, 16, 21, 22, 27, 28},
    {17, 23, 29, 30},
    {18, 19, 24, 25},
    {20, 21, 26, 27},
    {22, 23, 28, 29}
  ]
  color := ![0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 2, 2, 1, 1, 1]
  disjoint_same_color := by decide +kernel
  even_face := by decide +kernel
  even_inter := by decide +kernel

/-- An order of the faces in which every face has a qubit on none of the earlier faces. -/
def tri31Rank : Fin 15 → ℕ := ![0, 1, 3, 5, 7, 8, 2, 4, 6, 9, 11, 13, 14, 10, 12]

theorem tri31_exists_mem_face : ∀ f, ∃ v ∈ tri31.face f, ∀ g ≠ f, tri31Rank g ≤ tri31Rank f →
    v ∉ tri31.face g := by
  decide +kernel

theorem tri31_finrank_C_X : Module.finrank F2 tri31.toCSSCode.C_X = 15 :=
  (tri31.finrank_C_X_of_peel tri31Rank tri31_exists_mem_face).trans (Fintype.card_fin 15)

/-- `tri31` encodes exactly `1` logical qubit. -/
theorem tri31_numLogical : tri31.toStabCode.numLogical = 1 :=
  tri31.numLogical_eq_one_of_peel (by simp) tri31Rank tri31_exists_mem_face

/-- **No logical operator has weight less than `7`**, from a trellis with `2 ^ 8` states. -/
theorem tri31_xDistGE : tri31.toCSSCode.XDistGE 7 :=
  tri31.xDistGE_of_trellis (b := 7) (e := 3) (d := 6) (by decide) tri31_numLogical
    ![0, 0, 4, 4, 3, 2, 1, 3, 2, 1, 0, 5, 6, 4, 3] (by decide +kernel)

/-- **The `X`-distance of `tri31` is `7`.** -/
theorem tri31_xDistance : tri31.toCSSCode.xDistance = 7 :=
  tri31.xDistance_eq_of_xDistGE (s := {24, 25, 26, 27, 28, 29, 30})
    (by decide +kernel) (by decide +kernel) tri31_xDistGE

/-- The `Z`-distance of `tri31` is `7`. -/
theorem tri31_zDistance : tri31.toCSSCode.zDistance = 7 :=
  tri31.zDistance_eq_xDistance.trans tri31_xDistance

/-- **The distance of `tri31` is `7`.** -/
theorem tri31_distance : tri31.toStabCode.distance = 7 :=
  tri31.distance_eq_xDistance.trans tri31_xDistance

end ColorCode2D
