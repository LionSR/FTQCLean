/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Stabilizer.ColorCodeCluster

/-!
# The `[[91, 1, 11]]` `6.6.6` triangular color code

The `6.6.6` (hexagonal) triangular color code of distance `11`: 30 hexagons and 15 faces of
weight four on the boundary.

The search `ClusterSearch.grow` grows the clusters of flipped faces from every qubit in turn
(`ColorComplex2D.xDistGE_of_grow`); it visits 52410 nodes and shows that the logical
operators have weight at least `10`. They have odd weight, which gives `11`
(`ColorComplex2D.xDistGE_succ_of_even`), and a logical operator of weight `11` gives the upper
bound. The tables of the search are written by `tools/color_cluster_search.py`.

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

/-- The faces as bit masks of qubits. -/
def tri91FaceMask : Fin 45 → ℕ :=
  ![15, 54, 876, 3504, 12864, 50304, 203520, 3247104, 12988416, 51953664, 207814656, 813957120,
    3238526976, 12988710912, 51954843648, 831126503424, 3324506013696, 13298024054784,
    53192096219136, 212768384876544, 851073539506176, 3386564533026816, 13528528507109376,
    54149573278433280, 216598293113733120, 866393172454932480, 13862132429604519936,
    55448529718418079744, 221794118873672318976, 887176475494689275904, 3548705901978757103616,
    14194823607915028414464, 56779294431660113657856, 227117177726640454631424,
    907285813442835193528320, 3627960356307614149115904, 7257096692549927282147328,
    14514207220157909846458368, 29028386770199709128589312, 58056828880631639385833472,
    116113547080798836514357248, 232227315522526557543333888, 464454188323195346057428992,
    928909262090106230173335552, 1857816753292781384229715968]

theorem tri91_checkMatrix_eq : tri91.checkMatrix =
    Matrix.of fun f v => if Nat.testBit (tri91FaceMask f) v.val then 1 else 0 := by
  decide +kernel

/-- The columns of a right inverse of `tri91.checkMatrix`, as bit masks of qubits. -/
def tri91RightInverseMask : Fin 45 → ℕ :=
  ![1, 3, 6, 19, 70, 147, 277, 1152, 4435, 16531, 66965, 266579, 540819, 1066003, 4265158,
    17301504, 68239750, 272958869, 1074282643, 4313334803, 17252242752, 68992435605, 138513236115,
    275968442515, 1103891072405, 4415563321557, 17729624997888, 70648992367744, 282595985805525,
    1130383925073216, 4503738140606611, 18032404102922387, 72129338330382613, 288517353338830848,
    1154051888531920192, 2310346747354300563, 1182897463726624997376, 4616207211315085459,
    4727000687298543616000, 18464846574901543955, 18908002766654288774406, 73859386030095356352,
    75632011066339070595520, 295437544120381101376, 302528044247694592180224]

/-- A right inverse of `tri91.checkMatrix`, certifying full rank `45`. -/
def tri91RightInverse : Matrix (Fin 91) (Fin 45) F2 :=
  Matrix.of fun v f => if Nat.testBit (tri91RightInverseMask f) v.val then 1 else 0

theorem tri91_checkMatrix_mul_rightInverse : tri91.checkMatrix * tri91RightInverse = 1 := by
  rw [tri91_checkMatrix_eq, tri91RightInverse]
  exact SyndromeSearch.bitMatrix_mul_eq_one _ _ (by decide +kernel)

theorem tri91_finrank_C_X : Module.finrank F2 tri91.toCSSCode.C_X = 45 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one tri91_checkMatrix_mul_rightInverse).trans
    (Fintype.card_fin 45)

/-- `tri91` encodes exactly `1` logical qubit. -/
theorem tri91_numLogical : tri91.toStabCode.numLogical = 1 := by
  have h := tri91.toCSSCode.numLogical_toStabCode_add
  rw [← tri91.isSelfDual, tri91_finrank_C_X, Fintype.card_fin] at h
  change tri91.toStabCode.numLogical + 45 + 45 = 91 at h
  omega

namespace Tri91

open Matrix

/-! ### The search -/

/-- The codes of the qubits under `clusterMatrix`, `46` bits each. -/
def colTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x0000000000000000000000000000000000000000020000000000180000000000,
     0xe00000000006800000000032000000000188000000000c200000000060800000,
     0x00030200000000180800000000c0200000000200800000001006000000004038,
     0x0000000201a0000000080c800000004062000000010308000000081820000000,
     0x20c08000000106020000000430080000002100a0000000880280000004202200,
     0x0000110088000000840820000002202080000010820200000044080800000010,
     0x8020000000840080000022200200000090800800000444002000001210008000,
     0x0088800200000242000800001110002000004040008000020200020000088800,
     0x0800004240002000011100008000084800020000222000080001090000200004,
     0x4400008000222000020000908000080004440000200012100000800088800002,
     0x0002420000080001100000200008800000800124000002000510000008002480,
     0x00002000a2000000800490000002001040000008008200000020024800000080,
     0x1140000002004900000008022800000020092000000080490000000201440000,
     0x0008092000000020288000000080240000000201200000000815000000002064,
     0x0000000082a00000000208800000000844000000002150000000008980000000,
     0x022a000000000950000000002640000000008a000000000250000000000b8000,
     0x0000002a0000000000d00000000003c0000000000e0000000000300000000000]

/-- The code of a qubit: its faces, in the opposite order, and its parity. -/
def col (q : ℕ) : ℕ := (colTable >>> (46 * q)) % 2 ^ 46

theorem matrixCode_single (i : Fin 91) :
    ClusterSearch.matrixCode tri91.clusterMatrix (Pi.single i 1) = col i := by
  rw [ClusterSearch.matrixCode, Matrix.mulVec_single_one, ColorComplex2D.clusterMatrix,
    tri91_checkMatrix_eq]
  revert i
  decide +kernel

theorem maskCode_one : ClusterSearch.maskCode col 91 (2 ^ 91 - 1) = 2 ^ 45 := by
  decide +kernel

/-- The qubits of the faces, in the opposite order, a byte each, `6` per face. -/
def nbrTable : ℕ :=
  ClusterSearch.ofDigits256
    [0x000000000000000000000000000000000000ffff03020100ffff050402010908,
     0x060503020b0a08070504ffff0d0c0906ffff0f0e0a0711100c0b09081514100f,
     0x0b0a171612110d0c191814130f0e1b1a16151110ffff1d1c1712ffff1f1e1813,
     0x21201a19151423221c1b17162726201f1918292822211b1a2b2a24231d1c2d2c,
     0x26251f1e2f2e2827212031302a292322ffff33322b24ffff35342c2537362e2d,
     0x27263938302f29283b3a32312b2a3f3e36352d2c414038372f2e43423a393130,
     0x45443c3b333247463e3d35344948403f37364b4a424139384d4c44433b3affff,
     0x4f4e453cffff5150463dffff52514746535248473f3effff5453494855544a49,
     0x4140ffff56554b4a57564c4b4342ffff58574d4c59584e4d4544ffff5a594f4e]

/-- The qubits of a face of the search. -/
def nbr (c : ℕ) : List ℕ :=
  let x := nbrTable >>> (48 * c)
  [x % 256, (x >>> 8) % 256, (x >>> 16) % 256, (x >>> 24) % 256, (x >>> 32) % 256, (x >>> 40) %
    256].filter (· < 91)

theorem nbr_spec : ∀ (i : Fin 91) (c : Fin 45), (col i).testBit c = true → i.val ∈ nbr c := by
  decide +kernel

theorem pop_col_le : ∀ i : Fin 91, SyndromeSearch.pop 45 (col i &&& (2 ^ 45 - 1)) ≤ 3 := by
  decide +kernel

/-- The open nodes of the search 1 level below the qubits. -/
def frontier : List (ℕ × ℕ × ℕ) :=
  ClusterSearch.expandBranch (ClusterSearch.expand col nbr (2 ^ 45 - 1) 3 1 8) col
    (List.range 91) 0

theorem frontier_drop : frontier.drop 61 = [] := by
  decide +kernel

/-- The open nodes `0` to `1` (3678 nodes). -/
theorem search0 : ∀ x ∈ (frontier.drop 0).take (2 - 0),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `2` to `3` (4431 nodes). -/
theorem search1 : ∀ x ∈ (frontier.drop 2).take (4 - 2),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `4` to `5` (3648 nodes). -/
theorem search2 : ∀ x ∈ (frontier.drop 4).take (6 - 4),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `6` to `7` (3327 nodes). -/
theorem search3 : ∀ x ∈ (frontier.drop 6).take (8 - 6),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `8` to `10` (4588 nodes). -/
theorem search4 : ∀ x ∈ (frontier.drop 8).take (11 - 8),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `11` to `14` (4239 nodes). -/
theorem search5 : ∀ x ∈ (frontier.drop 11).take (15 - 11),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `15` to `17` (3642 nodes). -/
theorem search6 : ∀ x ∈ (frontier.drop 15).take (18 - 15),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `18` to `20` (4346 nodes). -/
theorem search7 : ∀ x ∈ (frontier.drop 18).take (21 - 18),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `21` to `25` (4089 nodes). -/
theorem search8 : ∀ x ∈ (frontier.drop 21).take (26 - 21),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `26` to `29` (4315 nodes). -/
theorem search9 : ∀ x ∈ (frontier.drop 26).take (30 - 26),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `30` to `35` (4967 nodes). -/
theorem search10 : ∀ x ∈ (frontier.drop 30).take (36 - 30),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `36` to `43` (4835 nodes). -/
theorem search11 : ∀ x ∈ (frontier.drop 36).take (44 - 36),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

/-- The open nodes `44` to `60` (2305 nodes). -/
theorem search12 : ∀ x ∈ (frontier.drop 44).take (61 - 44),
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true := by
  decide +kernel

theorem grow_frontier : ∀ x ∈ frontier,
    ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true :=
  SyndromeSearch.forall_mem_of_chunks (F := frontier) (a := 0)
    (P := fun x : ℕ × ℕ × ℕ => ClusterSearch.grow col nbr (2 ^ 45 - 1) 3 x.1 x.2.1 x.2.2 = true)
    (bs := [2, 4, 6, 8, 11, 15, 18, 21, 26, 30, 36, 44, 61])
    ⟨search0, search1, search2, search3, search4, search5, search6, search7, search8, search9,
      search10, search11, search12, frontier_drop⟩

/-- **No logical operator of weight below 11**: the search shows weight at least 10, and the
logical operators have odd weight. -/
theorem xDistGE : tri91.toCSSCode.XDistGE 11 :=
  tri91.xDistGE_succ_of_even (by rw [Fintype.card_fin]; decide) tri91_numLogical ⟨5, rfl⟩
    (tri91.xDistGE_of_grow tri91_numLogical (D := 8) matrixCode_single maskCode_one
      (fun i c hc h => nbr_spec i ⟨c, hc⟩ h) pop_col_le
      (ClusterSearch.branch_grow_of_expand (D := 1) grow_frontier))

/-- A logical operator of weight 11. -/
def lightWord : Fin 91 → F2 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

theorem lightWord_mem_dual : lightWord ∈ tri91.toCSSCode.C_Z.dual := by
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck,
    tri91_checkMatrix_eq]
  decide +kernel

theorem lightWord_notMem_C_X : lightWord ∉ tri91.toCSSCode.C_X := by
  intro hmem
  have heven := tri91.even_hammingNorm_C_X hmem
  have hw : hammingNorm lightWord = 11 := by decide +kernel
  rw [hw] at heven
  omega

end Tri91

open Tri91 in
/-- **The `X`-distance of `tri91` is `11`.** -/
theorem tri91_xDistance : tri91.toCSSCode.xDistance = 11 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun x : {x : Fin 91 → F2 //
          x ∈ tri91.toCSSCode.C_Z.dual ∧ x ∉ tri91.toCSSCode.C_X} => (hammingNorm x.val : ℕ∞))
      ⟨lightWord, lightWord_mem_dual, lightWord_notMem_C_X⟩
    have hw : hammingNorm lightWord = 11 := by decide +kernel
    simpa [CSSCode.xDistance, hw] using hle
  · rw [show (11 : ℕ∞) = ((11 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff]
    exact xDistGE

/-- The `Z`-distance of `tri91` is `11`. -/
theorem tri91_zDistance : tri91.toCSSCode.zDistance = 11 := by
  rw [← tri91.isSelfDual.xDistance_eq_zDistance, tri91_xDistance]

/-- **The distance of `tri91` is `11`.** -/
theorem tri91_distance : tri91.toStabCode.distance = 11 := by
  rw [ColorComplex2D.toStabCode, tri91.isSelfDual.distance_toStabCode, tri91_xDistance]

end ColorCode2D
