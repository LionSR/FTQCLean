/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Stabilizer.ColorCodeCluster

/-!
# The `[[61, 1, 9]]` `6.6.6` triangular color code

The `6.6.6` (hexagonal) triangular color code of distance `9`: 18 hexagons and 12 faces of
weight four on the boundary.

The search `ClusterSearch.grow` grows the clusters of flipped faces from every qubit in turn
(`ColorComplex2D.xDistGE_of_grow`); it visits 6127 nodes and shows that the logical
operators have weight at least `8`. They have odd weight, which gives `9`
(`ColorComplex2D.xDistGE_succ_of_even`), and a logical operator of weight `9` gives the upper
bound. The tables of the search are written by `tools/color_cluster_search.py`.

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

/-- The faces as bit masks of qubits. -/
def tri61FaceMask : Fin 30 → ℕ :=
  ![15, 54, 876, 3504, 12864, 50304, 203520, 3247104, 12988416, 51953664, 207814656, 813957120,
    3238526976, 12988710912, 51954843648, 831126503424, 3324506013696, 13298024054784,
    53192096219136, 212768384876544, 851073539506176, 3386564533026816, 13528528507109376,
    27074374322356224, 54149573278433280, 108297497289424896, 216598293113733120,
    433189989157699584, 866393172454932480, 1732759956630798336]

theorem tri61_checkMatrix_eq : tri61.checkMatrix =
    Matrix.of fun f v => if Nat.testBit (tri61FaceMask f) v.val then 1 else 0 := by
  decide +kernel

/-- The columns of a right inverse of `tri61.checkMatrix`, as bit masks of qubits. -/
def tri61RightInverseMask : Fin 30 → ℕ :=
  ![1, 3, 6, 19, 70, 147, 277, 1152, 4435, 16531, 66965, 266579, 540819, 1066003, 4265158,
    17301504, 68239750, 272958869, 1074282643, 4313334803, 17252242752, 68992435605, 138513236115,
    17729624997888, 275968442515, 70648992367744, 1103891072405, 282595985805525, 4415563321557,
    1130383925073216]

/-- A right inverse of `tri61.checkMatrix`, certifying full rank `30`. -/
def tri61RightInverse : Matrix (Fin 61) (Fin 30) F2 :=
  Matrix.of fun v f => if Nat.testBit (tri61RightInverseMask f) v.val then 1 else 0

theorem tri61_checkMatrix_mul_rightInverse : tri61.checkMatrix * tri61RightInverse = 1 := by
  rw [tri61_checkMatrix_eq, tri61RightInverse]
  exact SyndromeSearch.bitMatrix_mul_eq_one _ _ (by decide +kernel)

theorem tri61_finrank_C_X : Module.finrank F2 tri61.toCSSCode.C_X = 30 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one tri61_checkMatrix_mul_rightInverse).trans
    (Fintype.card_fin 30)

/-- `tri61` encodes exactly `1` logical qubit. -/
theorem tri61_numLogical : tri61.toStabCode.numLogical = 1 := by
  have h := tri61.toCSSCode.numLogical_toStabCode_add
  rw [← tri61.isSelfDual, tri61_finrank_C_X, Fintype.card_fin] at h
  change tri61.toStabCode.numLogical + 30 + 30 = 61 at h
  omega

namespace Tri61

open Matrix

/-! ### The search -/

/-- The codes of the qubits under `clusterMatrix`, `31` bits each. -/
def colTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x00000000000000000000000000000000000000040000001800000070000001a0,
     0x000006400000188000006100000182000006040000080800002030000040e000,
     0x01034000020c80000831000010c20000430400008c0800022050000480a00011,
     0x0440002408800088410001208200004404000110080012401000288020009200,
     0x4001440080049001000820020020800400490008011400100248002008a00040,
     0x1240008049000100a200020248000405100008024000100900002054000040c8,
     0x000082a0000104400002110000042a00000898000011500000254000004c8000,
     0x008a00000128000002e00000054000000d0000001e0000003800000060000000]

/-- The code of a qubit: its faces, in the opposite order, and its parity. -/
def col (q : ℕ) : ℕ := (colTable >>> (31 * q)) % 2 ^ 31

theorem matrixCode_single (i : Fin 61) :
    ClusterSearch.matrixCode tri61.clusterMatrix (Pi.single i 1) = col i := by
  rw [ClusterSearch.matrixCode, Matrix.mulVec_single_one, ColorComplex2D.clusterMatrix,
    tri61_checkMatrix_eq]
  revert i
  decide +kernel

theorem maskCode_one : ClusterSearch.maskCode col 61 (2 ^ 61 - 1) = 2 ^ 30 := by
  decide +kernel

/-- The qubits of the faces, in the opposite order, a byte each, `6` per face. -/
def nbrTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x000000000000000000000000ffff03020100ffff050402010908060503020b0a,
     0x08070504ffff0d0c0906ffff0f0e0a0711100c0b09081514100f0b0a17161211,
     0x0d0c191814130f0e1b1a16151110ffff1d1c1712ffff1f1e181321201a191514,
     0x23221c1b17162726201f1918292822211b1a2b2a24231d1c2d2c26251f1e2f2e,
     0x2827212031302a292322ffff33322b24ffff35342c25ffff36352d2c37362e2d,
     0x2726ffff38372f2e3938302f2928ffff3a3931303b3a32312b2affff3c3b3332]

/-- The qubits of a face of the search. -/
def nbr (c : ℕ) : List ℕ :=
  let x := nbrTable >>> (48 * c)
  [x % 256, (x >>> 8) % 256, (x >>> 16) % 256, (x >>> 24) % 256, (x >>> 32) % 256, (x >>> 40) %
    256].filter (· < 61)

theorem nbr_spec : ∀ (i : Fin 61) (c : Fin 30), (col i).testBit c = true → i.val ∈ nbr c := by
  decide +kernel

theorem pop_col_le : ∀ i : Fin 61, SyndromeSearch.pop 30 (col i &&& (2 ^ 30 - 1)) ≤ 3 := by
  decide +kernel

/-- The open nodes of the search 0 levels below the qubits. -/
def frontier : List (ℕ × ℕ × ℕ) :=
  ClusterSearch.expandBranch (ClusterSearch.expand col nbr (2 ^ 30 - 1) 3 0 6) col
    (List.range 61) 0

theorem frontier_drop : frontier.drop 61 = [] := by
  decide +kernel

/-- The open nodes `0` to `25` (4983 nodes). -/
theorem search0 : ∀ x ∈ (frontier.drop 0).take (26 - 0),
    ClusterSearch.grow col nbr (2 ^ 30 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `26` to `60` (1144 nodes). -/
theorem search1 : ∀ x ∈ (frontier.drop 26).take (61 - 26),
    ClusterSearch.grow col nbr (2 ^ 30 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr (2 ^ 30 - 1) 3 x.1 x.2.1 x.2.2 = true :=
  SyndromeSearch.forall_mem_of_chunks (F := frontier) (a := 0)
    (P := fun x : ℕ × ℕ × ℕ => ClusterSearch.grow col nbr (2 ^ 30 - 1) 3 x.1 x.2.1 x.2.2 = true)
    (bs := [26, 61])
    ⟨search0, search1, frontier_drop⟩

/-- **No logical operator of weight below 9**: the search shows weight at least 8, and the
logical operators have odd weight. -/
theorem xDistGE : tri61.toCSSCode.XDistGE 9 :=
  tri61.xDistGE_succ_of_even (by rw [Fintype.card_fin]; decide) tri61_numLogical ⟨4, rfl⟩
    (tri61.xDistGE_of_grow tri61_numLogical (D := 6) matrixCode_single maskCode_one
      (fun i c hc h => nbr_spec i ⟨c, hc⟩ h) pop_col_le
      (ClusterSearch.branch_grow_of_expand (D := 0) grow_frontier))

/-- A logical operator of weight 9. -/
def lightWord : Fin 61 → F2 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]

theorem lightWord_mem_dual : lightWord ∈ tri61.toCSSCode.C_Z.dual := by
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
    tri61_checkMatrix_eq]
  decide +kernel

theorem lightWord_notMem_C_X : lightWord ∉ tri61.toCSSCode.C_X := by
  intro hmem
  have heven := tri61.even_hammingNorm_C_X hmem
  have hw : hammingNorm lightWord = 9 := by decide +kernel
  rw [hw] at heven
  omega

end Tri61

open Tri61 in
/-- **The `X`-distance of `tri61` is `9`.** -/
theorem tri61_xDistance : tri61.toCSSCode.xDistance = 9 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun x : {x : Fin 61 → F2 //
          x ∈ tri61.toCSSCode.C_Z.dual ∧ x ∉ tri61.toCSSCode.C_X} => (hammingNorm x.val : ℕ∞))
      ⟨lightWord, lightWord_mem_dual, lightWord_notMem_C_X⟩
    have hw : hammingNorm lightWord = 9 := by decide +kernel
    simpa [CSSCode.xDistance, hw] using hle
  · rw [show (9 : ℕ∞) = ((9 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff]
    exact xDistGE

/-- The `Z`-distance of `tri61` is `9`. -/
theorem tri61_zDistance : tri61.toCSSCode.zDistance = 9 := by
  rw [← tri61.isSelfDual.xDistance_eq_zDistance, tri61_xDistance]

/-- **The distance of `tri61` is `9`.** -/
theorem tri61_distance : tri61.toStabCode.distance = 9 := by
  rw [ColorComplex2D.toStabCode, tri61.isSelfDual.distance_toStabCode, tri61_xDistance]

end ColorCode2D
