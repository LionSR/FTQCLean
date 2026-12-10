/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Stabilizer.SyndromeSearch

/-!
# The `[[61, 1, 9]]` `6.6.6` triangular color code

The `6.6.6` (hexagonal) triangular color code of distance `9`: 18 hexagons and 12 faces of
weight four on the boundary.

The qubits are numbered along the lattice, so that every face closes early in the search
`SyndromeSearch.search` over the codes (syndrome and parity) of the vectors of weight at most `7`,
which visits about `6.5 · 10⁴` nodes, checked in chunks of states at the leaves of a splitting of
the search tree; the logical operators have odd weight, which gives the weight `8`. A logical
operator of weight `9` gives the upper bound.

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

/-- A right inverse of `tri61.checkMatrix`, certifying full rank `30`. -/
def tri61RightInverse : Matrix (Fin 61) (Fin 30) F2 :=
  Matrix.of fun v f =>
    match v.val with
    | 0 => if Nat.testBit 493764459 f.val then 1 else 0
    | 1 => if Nat.testBit 21855038 f.val then 1 else 0
    | 2 => if Nat.testBit 472073300 f.val then 1 else 0
    | 4 => if Nat.testBit 493764456 f.val then 1 else 0
    | 6 => if Nat.testBit 940591376 f.val then 1 else 0
    | 7 => if Nat.testBit 526866080 f.val then 1 else 0
    | 8 => if Nat.testBit 607325504 f.val then 1 else 0
    | 10 => if Nat.testBit 641361024 f.val then 1 else 0
    | 12 => if Nat.testBit 940591360 f.val then 1 else 0
    | 14 => if Nat.testBit 962408960 f.val then 1 else 0
    | 16 => if Nat.testBit 472073216 f.val then 1 else 0
    | 18 => if Nat.testBit 270665728 f.val then 1 else 0
    | 19 => if Nat.testBit 239898624 f.val then 1 else 0
    | 20 => if Nat.testBit 974725120 f.val then 1 else 0
    | 22 => if Nat.testBit 674381824 f.val then 1 else 0
    | 24 => if Nat.testBit 218660864 f.val then 1 else 0
    | 26 => if Nat.testBit 873529344 f.val then 1 else 0
    | 28 => if Nat.testBit 270663680 f.val then 1 else 0
    | 30 => if Nat.testBit 54788096 f.val then 1 else 0
    | 32 => if Nat.testBit 235405312 f.val then 1 else 0
    | 34 => if Nat.testBit 940572672 f.val then 1 else 0
    | 36 => if Nat.testBit 538968064 f.val then 1 else 0
    | 37 => if Nat.testBit 12582912 f.val then 1 else 0
    | 38 => if Nat.testBit 50331648 f.val then 1 else 0
    | 40 => if Nat.testBit 201326592 f.val then 1 else 0
    | 42 => if Nat.testBit 805306368 f.val then 1 else 0
    | 44 => if Nat.testBit 8388608 f.val then 1 else 0
    | 46 => if Nat.testBit 33554432 f.val then 1 else 0
    | 48 => if Nat.testBit 134217728 f.val then 1 else 0
    | 50 => if Nat.testBit 536870912 f.val then 1 else 0
    | _ => 0

theorem tri61_checkMatrix_mul_rightInverse : tri61.checkMatrix * tri61RightInverse = 1 := by
  rw [tri61_checkMatrix_eq]
  decide +kernel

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

/-! ### The code of a vector: syndrome and parity -/

/-- The 30 checks and the all-ones row. -/
def rowK : Matrix (Fin 31) (Fin 61) F2 :=
  Matrix.of fun r i => if h : r.val < 30 then tri61.checkMatrix ⟨r.val, h⟩ i else 1

/-- The code of a vector: its syndrome (30 bits) and its parity (bit `30`), in binary. -/
def code (u : Fin 61 → F2) : ℕ := (SyndromePacking.bitmask 31).enc (rowK *ᵥ u)

theorem code_add (u v : Fin 61 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 31).add_enc]
  rfl

theorem rowK_mulVec_eq_zero {c : Fin 61 → F2} (hc : c ∈ tri61.toCSSCode.C_X) :
    rowK *ᵥ c = 0 := by
  have hdual : c ∈ tri61.toCSSCode.C_Z.dual := tri61.toCSSCode.orth hc
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hdual
  have hone := tri61.one_mem_dual_C_X
  rw [LinearCode.mem_dual] at hone
  funext r
  by_cases hr : r.val < 30
  · have := congrFun hdual ⟨r.val, hr⟩
    simpa [rowK, mulVec, hr, dotProduct] using this
  · have := hone c hc
    simpa [rowK, mulVec, hr, dotProduct] using this

theorem code_one : code 1 = 1073741824 := by
  rw [code, rowK, tri61_checkMatrix_eq]
  decide +kernel

/-- **The logical operators**: a vector of the dual outside the stabilizer is the sum of a
stabilizer and the all-ones vector; its code is `2 ^ 30` and its weight is odd. -/
theorem code_eq_and_odd (u : Fin 61 → F2) (hu : u ∈ tri61.toCSSCode.C_Z.dual)
    (hX : u ∉ tri61.toCSSCode.C_X) : code u = 1073741824 ∧ hammingNorm u % 2 = 1 := by
  rw [tri61.C_Z_dual_eq_sup_one (by decide) tri61_numLogical, Submodule.mem_sup] at hu
  obtain ⟨c, hcX, z, hz, rfl⟩ := hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · exact absurd (by simpa using hcX) hX
  · have h0 : code c = 0 := by
      rw [code, rowK_mulVec_eq_zero hcX]
      decide
    refine ⟨by rw [one_smul, code_add, h0, code_one]; rfl, ?_⟩
    have heven := tri61.even_hammingNorm_C_X hcX
    have hsum : ∑ v, (c + (1 : F2) • (1 : Fin 61 → F2)) v = 1 := by
      have hc0 : ∑ v, c v = 0 := by
        have := LinearCode.mem_dual.1 tri61.one_mem_dual_C_X c hcX
        simpa [dotProduct] using this
      simp only [one_smul, Pi.add_apply, Pi.one_apply, Finset.sum_add_distrib, hc0, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      decide +kernel
    rw [sum_zmod_two_eq_hammingNorm] at hsum
    have := congrArg ZMod.val hsum
    rwa [ZMod.val_natCast, ZMod.val_one] at this

/-! ### The search -/

/-- The codes of the single qubits. -/
def colCode : Fin 61 → ℕ :=
  ![1073741825, 1073741827, 1073741831, 1073741829, 1073741834, 1073741838, 1073741844, 1073741864,
    1073741900, 1073741908, 1073741992, 1073742024, 1073742160, 1073742096, 1073742368, 1073742496,
    1073743040, 1073743168, 1073744128, 1073746432, 1073750656, 1073751168, 1073759488, 1073760512,
    1073779200, 1073783296, 1073816576, 1073824768, 1073891328, 1073874944, 1074008064, 1074040832,
    1074307072, 1074339840, 1074872320, 1074937856, 1075970048, 1078198272, 1090813952, 1091076096,
    1141440512, 1141964800, 1343356928, 1344405504, 1086586880, 1099169792, 1124597760, 1174929408,
    1276116992, 1477443584, 1881145344, 1612709888, 1077936128, 1086324736, 1098907648, 1124073472,
    1174405120, 1275068416, 1476395008, 1879048192, 1610612736]

theorem code_single (i : Fin 61) : code (Pi.single i 1) = colCode i := by
  rw [code, Matrix.mulVec_single_one, rowK, tri61_checkMatrix_eq]
  revert i
  decide +kernel

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 61 → ℕ :=
  ![0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 4, 0, 8, 0, 16, 0, 32, 0, 64, 0, 0, 0, 128, 0, 256, 0, 512, 0,
    1024, 0, 2048, 0, 4096, 0, 8192, 0, 16384, 0, 0, 0, 32768, 0, 65536, 0, 131072, 0, 262144, 0,
    524288, 0, 1048576, 0, 2097152, 0, 4194304, 8388608, 16777216, 33554432, 67108864, 134217728,
    268435456]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 1073741825), (0, 1073741827), (0, 1073741831), (0, 1073741829), (1, 1073741834),
    (0, 1073741838), (2, 1073741844), (0, 1073741864), (0, 1073741900), (0, 1073741908),
    (4, 1073741992), (0, 1073742024), (8, 1073742160), (0, 1073742096), (16, 1073742368),
    (0, 1073742496), (32, 1073743040), (0, 1073743168), (64, 1073744128), (0, 1073746432),
    (0, 1073750656), (0, 1073751168), (128, 1073759488), (0, 1073760512), (256, 1073779200),
    (0, 1073783296), (512, 1073816576), (0, 1073824768), (1024, 1073891328), (0, 1073874944),
    (2048, 1074008064), (0, 1074040832), (4096, 1074307072), (0, 1074339840), (8192, 1074872320),
    (0, 1074937856), (16384, 1075970048), (0, 1078198272), (0, 1090813952), (0, 1091076096),
    (32768, 1141440512), (0, 1141964800), (65536, 1343356928), (0, 1344405504),
    (131072, 1086586880), (0, 1099169792), (262144, 1124597760), (0, 1174929408),
    (524288, 1276116992), (0, 1477443584), (1048576, 1881145344), (0, 1612709888),
    (2097152, 1077936128), (0, 1086324736), (4194304, 1098907648), (8388608, 1124073472),
    (16777216, 1174405120), (33554432, 1275068416), (67108864, 1476395008),
    (134217728, 1879048192), (268435456, 1610612736)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

/-- The splitting of the search tree: the nodes split (`true`) and the leaves (`false`). -/
def oracle : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, false, false, false, false, false, false, false, false, false, false, false, false,
    false, false, false, false, false, false]

/-- The states of the search at the leaves of the splitting. -/
def frontier : List (ℕ × ℕ × ℕ) := (SyndromeSearch.expandG 1073741824 searchList 0 oracle 0 7).1

theorem frontier_drop : frontier.drop 18 = [] := by decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_0 : ∀ x ∈ (frontier.drop 0).take (17 - 0),
    SyndromeSearch.searchOne 1073741824 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_1 : ∀ x ∈ (frontier.drop 17).take (18 - 17),
    SyndromeSearch.searchOne 1073741824 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

theorem search_7 : SyndromeSearch.search searchList 0 7 [1073741824] = true := by
  rw [← SyndromeSearch.searchOne_eq]
  exact SyndromeSearch.searchOne_of_expandG (L₀ := searchList) (i := 0) (o := oracle) rfl
    fun x hx => SyndromeSearch.forall_mem_of_chunks
      (P := fun x =>
        SyndromeSearch.searchOne 1073741824 (searchList.drop x.1) x.2.1 x.2.2 = true)
      (F := frontier) (a := 0)
      (bs := [17, 18])
      ⟨chunk_0, chunk_1, frontier_drop⟩ x hx

/-- **No logical operator of weight below 9.** -/
theorem xDistGE : tri61.toCSSCode.XDistGE 9 :=
  SyndromeSearch.xDistGE_of_search_odd _ code_add
    (fun u hu hX => List.mem_singleton.2 (code_eq_and_odd u hu hX).1)
    (fun u hu hX => (code_eq_and_odd u hu hX).2) searchList_eq rfl searchList_valid search_7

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
          x ∈ tri61.toCSSCode.C_Z.dual ∧ x ∉ tri61.toCSSCode.C_X} => (hammingNorm x.1 : ℕ∞))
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
