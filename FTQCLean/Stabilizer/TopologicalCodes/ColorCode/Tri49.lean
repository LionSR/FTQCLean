/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TopologicalCodes.ColorCode

/-!
# The `[[49, 1, 9]]` `4.8.8` triangular color code

The fourth member of the `4.8.8` family after `[[7, 1, 3]]`, `[[17, 1, 5]]` and `[[31, 1, 7]]`:
six octagons and eighteen faces of weight four.

The qubits are numbered along the lattice, so that at most six faces are open at a time, and the
lower bound for the distance is a trellis (`Trellis.Check`) with one slot for each open face and one
for the parity. A logical operator of weight `9` gives the upper bound.

## Main statements

* `ColorCode2D.tri49_numLogical`: the code encodes one logical qubit.
* `ColorCode2D.tri49_distance`: the distance is `9`.
-/

open Finset

namespace ColorCode2D

/-- The `[[49, 1, 9]]` `4.8.8` triangular color code: 24 faces on 49 qubits. -/
def tri49 : ColorComplex2D (Fin 49) (Fin 24) where
  face := ![
    ({1, 2, 3, 4} : Finset (Fin 49)),
    {1, 3, 5, 6},
    {0, 2, 4, 7},
    {5, 6, 8, 9},
    {3, 4, 6, 7, 9, 10, 13, 14},
    {11, 12, 15, 16},
    {13, 14, 17, 18},
    {11, 15, 19, 20},
    {8, 9, 12, 13, 16, 17, 21, 22},
    {10, 14, 18, 23},
    {19, 20, 24, 25},
    {21, 22, 26, 27},
    {15, 16, 20, 21, 25, 26, 29, 30},
    {17, 18, 22, 23, 27, 28, 31, 32},
    {29, 30, 33, 34},
    {31, 32, 35, 36},
    {26, 27, 30, 31, 34, 35, 37, 38},
    {28, 32, 36, 39},
    {33, 34, 37, 40},
    {37, 38, 40, 41},
    {35, 36, 38, 39, 41, 42, 43, 44},
    {43, 44, 45, 46},
    {42, 44, 46, 47},
    {45, 46, 47, 48}
  ]
  color := ![0, 2, 2, 0, 1, 0, 0, 2, 2, 2, 0, 0, 1, 1, 0, 0, 2, 2, 1, 0, 1, 0, 2, 1]
  disjoint_same_color := by decide +kernel
  even_face := by decide +kernel
  even_inter := by decide +kernel

theorem tri49_exists_mem_face : ∀ f, ∃ v ∈ tri49.face f, ∀ g ≠ f, Fin.val g ≤ Fin.val f →
    v ∉ tri49.face g := by
  decide +kernel

theorem tri49_finrank_C_X : Module.finrank F2 tri49.toCSSCode.C_X = 24 :=
  (tri49.finrank_C_X_of_peel Fin.val tri49_exists_mem_face).trans (Fintype.card_fin 24)

/-- `tri49` encodes exactly `1` logical qubit. -/
theorem tri49_numLogical : tri49.toStabCode.numLogical = 1 :=
  tri49.numLogical_eq_one_of_peel (by simp) Fin.val tri49_exists_mem_face

/-- The slots of the faces in the trellis: at most 6 faces are open at a time. -/
def tri49Slot : Fin 24 → ℕ :=
  ![1, 2, 0, 1, 3, 2, 5, 4, 0, 1, 5, 4, 3, 2, 4, 3, 0, 1, 2, 3, 4, 1, 0, 2]

/-- **No logical operator has weight less than `9`**, from a trellis with `2 ^ 7` states. -/
theorem tri49_xDistGE : tri49.toCSSCode.XDistGE 9 :=
  tri49.xDistGE_of_trellis (b := 6) (e := 4) (d := 8) (by decide) tri49_numLogical tri49Slot
    (by decide +kernel)

/-- **The `X`-distance of `tri49` is `9`.** -/
theorem tri49_xDistance : tri49.toCSSCode.xDistance = 9 :=
  tri49.xDistance_eq_of_xDistGE
    (s := {24, 25, 30, 34, 40, 41, 44, 46, 48})
    (by decide +kernel) (by decide +kernel) tri49_xDistGE

/-- The `Z`-distance of `tri49` is `9`. -/
theorem tri49_zDistance : tri49.toCSSCode.zDistance = 9 :=
  tri49.zDistance_eq_xDistance.trans tri49_xDistance

/-- **The distance of `tri49` is `9`.** -/
theorem tri49_distance : tri49.toStabCode.distance = 9 :=
  tri49.distance_eq_xDistance.trans tri49_xDistance

end ColorCode2D
