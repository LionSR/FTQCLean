/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Stabilizer.ColorCodeCluster

/-!
# The `[[49, 1, 9]]` `4.8.8` triangular color code

The fourth member of the `4.8.8` family after `[[7, 1, 3]]`, `[[17, 1, 5]]` and `[[31, 1, 7]]`:
six octagons and eighteen faces of weight four.

The search `ClusterSearch.grow` grows the clusters of flipped faces from every qubit in turn
(`ColorComplex2D.xDistGE_of_grow`); it visits 4841 nodes and shows that the logical
operators have weight at least `8`. They have odd weight, which gives `9`
(`ColorComplex2D.xDistGE_succ_of_even`), and a logical operator of weight `9` gives the upper
bound. The tables of the search are written by `tools/color_cluster_search.py`.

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

/-- The faces as bit masks of qubits. -/
def tri49FaceMask : Fin 24 → ℕ :=
  ![30, 106, 149, 864, 26328, 104448, 417792, 1607680, 6501120, 8668160, 51904512, 207618048,
    1714520064, 6858080256, 27380416512, 109521666048, 467279020032, 623038693376, 1262720385024,
    3710851743744, 33913061769216, 131941395333120, 233096465088512, 527765581332480]

theorem tri49_checkMatrix_eq : tri49.checkMatrix =
    Matrix.of fun f v => if Nat.testBit (tri49FaceMask f) v.val then 1 else 0 := by
  decide +kernel

/-- The columns of a right inverse of `tri49.checkMatrix`, as bit masks of qubits. -/
def tri49RightInverseMask : Fin 24 → ℕ :=
  ![5, 7, 1, 39, 10, 4391, 8493, 6439, 295, 1034, 530727, 2132263, 34816, 139274, 536905728,
    2216829229, 69206311, 268574730, 9126840320, 146635000103, 36507361290, 8832600383498,
    4434553872394, 44016972472330]

/-- A right inverse of `tri49.checkMatrix`, certifying full rank `24`. -/
def tri49RightInverse : Matrix (Fin 49) (Fin 24) F2 :=
  Matrix.of fun v f => if Nat.testBit (tri49RightInverseMask f) v.val then 1 else 0

theorem tri49_checkMatrix_mul_rightInverse : tri49.checkMatrix * tri49RightInverse = 1 := by
  rw [tri49_checkMatrix_eq, tri49RightInverse]
  exact SyndromeSearch.bitMatrix_mul_eq_one _ _ (by decide +kernel)

theorem tri49_finrank_C_X : Module.finrank F2 tri49.toCSSCode.C_X = 24 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one tri49_checkMatrix_mul_rightInverse).trans
    (Fintype.card_fin 24)

/-- `tri49` encodes exactly `1` logical qubit. -/
theorem tri49_numLogical : tri49.toStabCode.numLogical = 1 := by
  have h := tri49.toCSSCode.numLogical_toStabCode_add
  rw [← tri49.isSelfDual, tri49_finrank_C_X, Fintype.card_fin] at h
  change tri49.toStabCode.numLogical + 24 + 24 = 49 at h
  omega

namespace Tri49

open Matrix

/-! ### The search -/

/-- The codes of the qubits under `clusterMatrix`, `25` bits each. -/
def colTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x00000000000001000001800001c00001e00000b00000e800006400002a000031,
     0x00003080002440002620001610001488000c44000a820004410005408002c040,
     0x02a02001401000440800a4040062020050010020008022004025002013001012,
     0x8008090004091002050801048800828400429000215000104800082800042100,
     0x023100011080009400005600002a00001a80000e400006800003800001200000]

/-- The code of a qubit: its faces, in the opposite order, and its parity. -/
def col (q : ℕ) : ℕ := (colTable >>> (25 * q)) % 2 ^ 25

theorem matrixCode_single (i : Fin 49) :
    ClusterSearch.matrixCode tri49.clusterMatrix (Pi.single i 1) = col i := by
  rw [ClusterSearch.matrixCode, Matrix.mulVec_single_one, ColorComplex2D.clusterMatrix,
    tri49_checkMatrix_eq]
  revert i
  decide +kernel

theorem maskCode_one : ClusterSearch.maskCode col 49 (2 ^ 49 - 1) = 2 ^ 24 := by
  decide +kernel

/-- The qubits of the faces, in the opposite order, a byte each, `8` per face. -/
def nbrTable : ℕ :=
  ClusterSearch.ofDigits256
    [0xffffffff04030201ffffffff06050301ffffffff07040200ffffffff09080605,
     0x0e0d0a0907060403ffffffff100f0c0bffffffff12110e0dffffffff14130f0b,
     0x161511100d0c0908ffffffff17120e0affffffff19181413ffffffff1b1a1615,
     0x1e1d1a191514100f201f1c1b17161211ffffffff22211e1dffffffff2423201f,
     0x262523221f1e1b1affffffff2724201cffffffff28252221ffffffff29282625,
     0x2c2b2a2927262423ffffffff2e2d2c2bffffffff2f2e2c2affffffff302f2e2d]

/-- The qubits of a face of the search. -/
def nbr (c : ℕ) : List ℕ :=
  let x := nbrTable >>> (64 * c)
  [x % 256, (x >>> 8) % 256, (x >>> 16) % 256, (x >>> 24) % 256, (x >>> 32) % 256, (x >>> 40) % 256,
    (x >>> 48) % 256, (x >>> 56) % 256].filter (· < 49)

theorem nbr_spec : ∀ (i : Fin 49) (c : Fin 24), (col i).testBit c = true → i.val ∈ nbr c := by
  decide +kernel

theorem pop_col_le : ∀ i : Fin 49, SyndromeSearch.pop 24 (col i &&& (2 ^ 24 - 1)) ≤ 3 := by
  decide +kernel

/-- The open nodes of the search 0 levels below the qubits. -/
def frontier : List (ℕ × ℕ × ℕ) :=
  ClusterSearch.expandBranch (ClusterSearch.expand col nbr (2 ^ 24 - 1) 3 0 6) col
    (List.range 49) 0

theorem frontier_drop : frontier.drop 49 = [] := by
  decide +kernel

/-- The open nodes `0` to `48` (4841 nodes). -/
theorem search0 : ∀ x ∈ (frontier.drop 0).take (49 - 0),
    ClusterSearch.grow col nbr (2 ^ 24 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr (2 ^ 24 - 1) 3 x.1 x.2.1 x.2.2 = true :=
  SyndromeSearch.forall_mem_of_chunks (F := frontier) (a := 0)
    (P := fun x : ℕ × ℕ × ℕ => ClusterSearch.grow col nbr (2 ^ 24 - 1) 3 x.1 x.2.1 x.2.2 = true)
    (bs := [49])
    ⟨search0, frontier_drop⟩

/-- **No logical operator of weight below 9**: the search shows weight at least 8, and the
logical operators have odd weight. -/
theorem xDistGE : tri49.toCSSCode.XDistGE 9 :=
  tri49.xDistGE_succ_of_even (by rw [Fintype.card_fin]; decide) tri49_numLogical ⟨4, rfl⟩
    (tri49.xDistGE_of_grow tri49_numLogical (D := 6) matrixCode_single maskCode_one
      (fun i c hc h => nbr_spec i ⟨c, hc⟩ h) pop_col_le
      (ClusterSearch.branch_grow_of_expand (D := 0) grow_frontier))

/-- A logical operator of weight 9. -/
def lightWord : Fin 49 → F2 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1]

theorem lightWord_mem_dual : lightWord ∈ tri49.toCSSCode.C_Z.dual := by
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
    tri49_checkMatrix_eq]
  decide +kernel

theorem lightWord_notMem_C_X : lightWord ∉ tri49.toCSSCode.C_X := by
  intro hmem
  have heven := tri49.even_hammingNorm_C_X hmem
  have hw : hammingNorm lightWord = 9 := by decide +kernel
  rw [hw] at heven
  omega

end Tri49

open Tri49 in
/-- **The `X`-distance of `tri49` is `9`.** -/
theorem tri49_xDistance : tri49.toCSSCode.xDistance = 9 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun x : {x : Fin 49 → F2 //
          x ∈ tri49.toCSSCode.C_Z.dual ∧ x ∉ tri49.toCSSCode.C_X} => (hammingNorm x.val : ℕ∞))
      ⟨lightWord, lightWord_mem_dual, lightWord_notMem_C_X⟩
    have hw : hammingNorm lightWord = 9 := by decide +kernel
    simpa [CSSCode.xDistance, hw] using hle
  · rw [show (9 : ℕ∞) = ((9 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff]
    exact xDistGE

/-- The `Z`-distance of `tri49` is `9`. -/
theorem tri49_zDistance : tri49.toCSSCode.zDistance = 9 := by
  rw [← tri49.isSelfDual.xDistance_eq_zDistance, tri49_xDistance]

/-- **The distance of `tri49` is `9`.** -/
theorem tri49_distance : tri49.toStabCode.distance = 9 := by
  rw [ColorComplex2D.toStabCode, tri49.isSelfDual.distance_toStabCode, tri49_xDistance]

end ColorCode2D
