/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Stabilizer.SyndromeSearch

/-!
# The `[[91, 1, 11]]` `6.6.6` triangular color code

The `6.6.6` (hexagonal) triangular color code of distance `11`: 30 hexagons and 15 faces of
weight four on the boundary.

The qubits are numbered along the lattice, so that every face closes early in the search
`SyndromeSearch.search` over the codes (syndrome and parity) of the vectors of weight at most `9`,
which visits about `8.3 · 10⁵` nodes, checked in chunks of states at the leaves of a splitting of
the search tree; the logical operators have odd weight, which gives the weight `10`. A logical
operator of weight `11` gives the upper bound.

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

/-- A right inverse of `tri91.checkMatrix`, certifying full rank `45`. -/
def tri91RightInverse : Matrix (Fin 91) (Fin 45) F2 :=
  Matrix.of fun v f =>
    match v.val with
    | 0 => if Nat.testBit 729405079403 f.val then 1 else 0
    | 1 => if Nat.testBit 1824300825406 f.val then 1 else 0
    | 2 => if Nat.testBit 1104127673428 f.val then 1 else 0
    | 4 => if Nat.testBit 729405079400 f.val then 1 else 0
    | 6 => if Nat.testBit 15411182586128 f.val then 1 else 0
    | 7 => if Nat.testBit 6772557829792 f.val then 1 else 0
    | 8 => if Nat.testBit 16514706246976 f.val then 1 else 0
    | 10 => if Nat.testBit 10463232025728 f.val then 1 else 0
    | 12 => if Nat.testBit 15411182586112 f.val then 1 else 0
    | 14 => if Nat.testBit 17235483374080 f.val then 1 else 0
    | 16 => if Nat.testBit 1104127673344 f.val then 1 else 0
    | 18 => if Nat.testBit 30794951297024 f.val then 1 else 0
    | 19 => if Nat.testBit 30693334487040 f.val then 1 else 0
    | 20 => if Nat.testBit 9368298397696 f.val then 1 else 0
    | 22 => if Nat.testBit 19817787703296 f.val then 1 else 0
    | 24 => if Nat.testBit 31626285842432 f.val then 1 else 0
    | 26 => if Nat.testBit 20921374015488 f.val then 1 else 0
    | 28 => if Nat.testBit 30794951294976 f.val then 1 else 0
    | 30 => if Nat.testBit 7876043341824 f.val then 1 else 0
    | 32 => if Nat.testBit 30245579653120 f.val then 1 else 0
    | 34 => if Nat.testBit 15411182567424 f.val then 1 else 0
    | 36 => if Nat.testBit 8813811859456 f.val then 1 else 0
    | 37 => if Nat.testBit 1961797615616 f.val then 1 else 0
    | 38 => if Nat.testBit 7978044358656 f.val then 1 else 0
    | 40 => if Nat.testBit 31899007320064 f.val then 1 else 0
    | 42 => if Nat.testBit 22016572784640 f.val then 1 else 0
    | 44 => if Nat.testBit 1788920987648 f.val then 1 else 0
    | 46 => if Nat.testBit 7151254765568 f.val then 1 else 0
    | 48 => if Nat.testBit 28596160692224 f.val then 1 else 0
    | 50 => if Nat.testBit 8813809762304 f.val then 1 else 0
    | 52 => if Nat.testBit 447750340608 f.val then 1 else 0
    | 54 => if Nat.testBit 1926292832256 f.val then 1 else 0
    | 56 => if Nat.testBit 7700876361728 f.val then 1 else 0
    | 58 => if Nat.testBit 30794915512320 f.val then 1 else 0
    | 60 => if Nat.testBit 17609365913600 f.val then 1 else 0
    | 61 => if Nat.testBit 103079215104 f.val then 1 else 0
    | 62 => if Nat.testBit 412316860416 f.val then 1 else 0
    | 64 => if Nat.testBit 1649267441664 f.val then 1 else 0
    | 66 => if Nat.testBit 6597069766656 f.val then 1 else 0
    | 68 => if Nat.testBit 26388279066624 f.val then 1 else 0
    | 70 => if Nat.testBit 68719476736 f.val then 1 else 0
    | 72 => if Nat.testBit 274877906944 f.val then 1 else 0
    | 74 => if Nat.testBit 1099511627776 f.val then 1 else 0
    | 76 => if Nat.testBit 4398046511104 f.val then 1 else 0
    | 78 => if Nat.testBit 17592186044416 f.val then 1 else 0
    | _ => 0

theorem tri91_checkMatrix_mul_rightInverse : tri91.checkMatrix * tri91RightInverse = 1 := by
  rw [tri91_checkMatrix_eq]
  decide +kernel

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

/-! ### The code of a vector: syndrome and parity -/

/-- The 45 checks and the all-ones row. -/
def rowK : Matrix (Fin 46) (Fin 91) F2 :=
  Matrix.of fun r i => if h : r.val < 45 then tri91.checkMatrix ⟨r.val, h⟩ i else 1

/-- The code of a vector: its syndrome (45 bits) and its parity (bit `45`), in binary. -/
def code (u : Fin 91 → F2) : ℕ := (SyndromePacking.bitmask 46).enc (rowK *ᵥ u)

theorem code_add (u v : Fin 91 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 46).add_enc]
  rfl

theorem rowK_mulVec_eq_zero {c : Fin 91 → F2} (hc : c ∈ tri91.toCSSCode.C_X) :
    rowK *ᵥ c = 0 := by
  have hdual : c ∈ tri91.toCSSCode.C_Z.dual := tri91.toCSSCode.orth hc
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hdual
  have hone := tri91.one_mem_dual_C_X
  rw [LinearCode.mem_dual] at hone
  funext r
  by_cases hr : r.val < 45
  · have := congrFun hdual ⟨r.val, hr⟩
    simpa [rowK, mulVec, hr, dotProduct] using this
  · have := hone c hc
    simpa [rowK, mulVec, hr, dotProduct] using this

theorem code_one : code 1 = 35184372088832 := by
  rw [code, rowK, tri91_checkMatrix_eq]
  decide +kernel

/-- **The logical operators**: a vector of the dual outside the stabilizer is the sum of a
stabilizer and the all-ones vector; its code is `2 ^ 45` and its weight is odd. -/
theorem code_eq_and_odd (u : Fin 91 → F2) (hu : u ∈ tri91.toCSSCode.C_Z.dual)
    (hX : u ∉ tri91.toCSSCode.C_X) : code u = 35184372088832 ∧ hammingNorm u % 2 = 1 := by
  rw [tri91.C_Z_dual_eq_sup_one (by decide) tri91_numLogical, Submodule.mem_sup] at hu
  obtain ⟨c, hcX, z, hz, rfl⟩ := hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · exact absurd (by simpa using hcX) hX
  · have h0 : code c = 0 := by
      rw [code, rowK_mulVec_eq_zero hcX]
      decide
    refine ⟨by rw [one_smul, code_add, h0, code_one]; rfl, ?_⟩
    have heven := tri91.even_hammingNorm_C_X hcX
    have hsum : ∑ v, (c + (1 : F2) • (1 : Fin 91 → F2)) v = 1 := by
      have hc0 : ∑ v, c v = 0 := by
        have := LinearCode.mem_dual.1 tri91.one_mem_dual_C_X c hcX
        simpa [dotProduct] using this
      simp only [one_smul, Pi.add_apply, Pi.one_apply, Finset.sum_add_distrib, hc0, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      decide +kernel
    rw [sum_zmod_two_eq_hammingNorm] at hsum
    have := congrArg ZMod.val hsum
    rwa [ZMod.val_natCast, ZMod.val_one] at this

/-! ### The search -/

/-- The codes of the single qubits. -/
def colCode : Fin 91 → ℕ :=
  ![35184372088833, 35184372088835, 35184372088839, 35184372088837, 35184372088842, 35184372088846,
    35184372088852, 35184372088872, 35184372088908, 35184372088916, 35184372089000, 35184372089032,
    35184372089168, 35184372089104, 35184372089376, 35184372089504, 35184372090048, 35184372090176,
    35184372091136, 35184372093440, 35184372097664, 35184372098176, 35184372106496, 35184372107520,
    35184372126208, 35184372130304, 35184372163584, 35184372171776, 35184372238336, 35184372221952,
    35184372355072, 35184372387840, 35184372654080, 35184372686848, 35184373219328, 35184373284864,
    35184374317056, 35184376545280, 35184380772352, 35184381034496, 35184389455872, 35184389980160,
    35184406822912, 35184407871488, 35184443654144, 35184447848448, 35184515219456, 35184523608064,
    35184658350080, 35184675127296, 35184944611328, 35184911056896, 35185450024960, 35185517133824,
    35186595069952, 35186662178816, 35188818051072, 35188952268800, 35193264013312, 35193532448768,
    35202088828928, 35219805569024, 35322951892992, 35324025634816, 35736409604096, 35738557087744,
    37387958747136, 37392253714432, 43989591916544, 43998181851136, 35288525045760, 35391604260864,
    35598836432896, 36011153293312, 36837934497792, 38487201939456, 41790031790080, 48387101556736,
    61589831024640, 52793738002432, 35218731827200, 35287451303936, 35390530519040, 35596688949248,
    36009005809664, 36833639530496, 38482906972160, 41781441855488, 48378511622144, 61572651155456,
    52776558133248]

theorem code_single (i : Fin 91) : code (Pi.single i 1) = colCode i := by
  rw [code, Matrix.mulVec_single_one, rowK, tri91_checkMatrix_eq]
  revert i
  decide +kernel

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 91 → ℕ :=
  ![0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 4, 0, 8, 0, 16, 0, 32, 0, 64, 0, 0, 0, 128, 0, 256, 0, 512, 0,
    1024, 0, 2048, 0, 4096, 0, 8192, 0, 16384, 0, 0, 0, 32768, 0, 65536, 0, 131072, 0, 262144, 0,
    524288, 0, 1048576, 0, 2097152, 0, 4194304, 0, 8388608, 0, 16777216, 0, 33554432, 0, 0, 0,
    67108864, 0, 134217728, 0, 268435456, 0, 536870912, 0, 1073741824, 0, 2147483648, 0,
    4294967296, 0, 8589934592, 0, 17179869184, 0, 34359738368, 68719476736, 137438953472,
    274877906944, 549755813888, 1099511627776, 2199023255552, 4398046511104, 8796093022208]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 35184372088833), (0, 35184372088835), (0, 35184372088839), (0, 35184372088837),
    (1, 35184372088842), (0, 35184372088846), (2, 35184372088852), (0, 35184372088872),
    (0, 35184372088908), (0, 35184372088916), (4, 35184372089000), (0, 35184372089032),
    (8, 35184372089168), (0, 35184372089104), (16, 35184372089376), (0, 35184372089504),
    (32, 35184372090048), (0, 35184372090176), (64, 35184372091136), (0, 35184372093440),
    (0, 35184372097664), (0, 35184372098176), (128, 35184372106496), (0, 35184372107520),
    (256, 35184372126208), (0, 35184372130304), (512, 35184372163584), (0, 35184372171776),
    (1024, 35184372238336), (0, 35184372221952), (2048, 35184372355072), (0, 35184372387840),
    (4096, 35184372654080), (0, 35184372686848), (8192, 35184373219328), (0, 35184373284864),
    (16384, 35184374317056), (0, 35184376545280), (0, 35184380772352), (0, 35184381034496),
    (32768, 35184389455872), (0, 35184389980160), (65536, 35184406822912), (0, 35184407871488),
    (131072, 35184443654144), (0, 35184447848448), (262144, 35184515219456), (0, 35184523608064),
    (524288, 35184658350080), (0, 35184675127296), (1048576, 35184944611328), (0, 35184911056896),
    (2097152, 35185450024960), (0, 35185517133824), (4194304, 35186595069952), (0, 35186662178816),
    (8388608, 35188818051072), (0, 35188952268800), (16777216, 35193264013312),
    (0, 35193532448768), (33554432, 35202088828928), (0, 35219805569024), (0, 35322951892992),
    (0, 35324025634816), (67108864, 35736409604096), (0, 35738557087744),
    (134217728, 37387958747136), (0, 37392253714432), (268435456, 43989591916544),
    (0, 43998181851136), (536870912, 35288525045760), (0, 35391604260864),
    (1073741824, 35598836432896), (0, 36011153293312), (2147483648, 36837934497792),
    (0, 38487201939456), (4294967296, 41790031790080), (0, 48387101556736),
    (8589934592, 61589831024640), (0, 52793738002432), (17179869184, 35218731827200),
    (0, 35287451303936), (34359738368, 35390530519040), (68719476736, 35596688949248),
    (137438953472, 36009005809664), (274877906944, 36833639530496), (549755813888, 38482906972160),
    (1099511627776, 41781441855488), (2199023255552, 48378511622144),
    (4398046511104, 61572651155456), (8796093022208, 52776558133248)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

/-- The splitting of the search tree: the nodes split (`true`) and the leaves (`false`). -/
def oracle : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, false, false, false, false, false, false, false,
    false, true, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, true, true, true, true, true, true, false, false, false, false, false, false,
    false, false, false, false, false, false, true, false, true, false, false, false, false, false,
    false, false, false, false, false, false, false, true, true, true, true, true, false, true,
    true, true, true, true, true, true, true, false, false, false, false, false, false, false,
    false, false, false, false, false, false, true, true, true, true, true, false, true, true,
    true, true, true, false, false, false, false, false, false, false, false, false, false, false,
    false, false, true, false, true, false, false, false, false, false, false, false, false, true,
    true, true, false, true, true, true, true, true, true, false, false, false, false, false,
    false, false, false, false, true, true, true, false, true, true, true, false, false, false,
    false, false, false, false, true, false, true, false, false, false, false, true, false, true,
    true, true, true, false, false, false, false, false, true, true, true, false, true, true, true,
    false, false, false, false, false, true, false, false]

/-- The states of the search at the leaves of the splitting. -/
def frontier : List (ℕ × ℕ × ℕ) := (SyndromeSearch.expandG 35184372088832 searchList 0 oracle 0 9).1

theorem frontier_drop : frontier.drop 127 = [] := by decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_0 : ∀ x ∈ (frontier.drop 0).take (1 - 0),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_1 : ∀ x ∈ (frontier.drop 1).take (7 - 1),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_2 : ∀ x ∈ (frontier.drop 7).take (11 - 7),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_3 : ∀ x ∈ (frontier.drop 11).take (15 - 11),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_4 : ∀ x ∈ (frontier.drop 15).take (19 - 15),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_5 : ∀ x ∈ (frontier.drop 19).take (21 - 19),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_6 : ∀ x ∈ (frontier.drop 21).take (28 - 21),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_7 : ∀ x ∈ (frontier.drop 28).take (29 - 28),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_8 : ∀ x ∈ (frontier.drop 29).take (36 - 29),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_9 : ∀ x ∈ (frontier.drop 36).take (41 - 36),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_10 : ∀ x ∈ (frontier.drop 41).take (44 - 41),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_11 : ∀ x ∈ (frontier.drop 44).take (46 - 44),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_12 : ∀ x ∈ (frontier.drop 46).take (50 - 46),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_13 : ∀ x ∈ (frontier.drop 50).take (53 - 50),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_14 : ∀ x ∈ (frontier.drop 53).take (54 - 53),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_15 : ∀ x ∈ (frontier.drop 54).take (57 - 54),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_16 : ∀ x ∈ (frontier.drop 57).take (68 - 57),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_17 : ∀ x ∈ (frontier.drop 68).take (71 - 68),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_18 : ∀ x ∈ (frontier.drop 71).take (79 - 71),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_19 : ∀ x ∈ (frontier.drop 79).take (82 - 79),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_20 : ∀ x ∈ (frontier.drop 82).take (85 - 82),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_21 : ∀ x ∈ (frontier.drop 85).take (87 - 85),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_22 : ∀ x ∈ (frontier.drop 87).take (90 - 87),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_23 : ∀ x ∈ (frontier.drop 90).take (91 - 90),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_24 : ∀ x ∈ (frontier.drop 91).take (94 - 91),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_25 : ∀ x ∈ (frontier.drop 94).take (101 - 94),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_26 : ∀ x ∈ (frontier.drop 101).take (102 - 101),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_27 : ∀ x ∈ (frontier.drop 102).take (106 - 102),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_28 : ∀ x ∈ (frontier.drop 106).take (110 - 106),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_29 : ∀ x ∈ (frontier.drop 110).take (112 - 110),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_30 : ∀ x ∈ (frontier.drop 112).take (113 - 112),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_31 : ∀ x ∈ (frontier.drop 113).take (114 - 113),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_32 : ∀ x ∈ (frontier.drop 114).take (117 - 114),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_33 : ∀ x ∈ (frontier.drop 117).take (120 - 117),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_34 : ∀ x ∈ (frontier.drop 120).take (123 - 120),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_35 : ∀ x ∈ (frontier.drop 123).take (124 - 123),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_36 : ∀ x ∈ (frontier.drop 124).take (125 - 124),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_37 : ∀ x ∈ (frontier.drop 125).take (126 - 125),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search from a chunk of the states.
theorem chunk_38 : ∀ x ∈ (frontier.drop 126).take (127 - 126),
    SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true := by
  decide +kernel

theorem search_9 : SyndromeSearch.search searchList 0 9 [35184372088832] = true := by
  rw [← SyndromeSearch.searchOne_eq]
  exact SyndromeSearch.searchOne_of_expandG (L₀ := searchList) (i := 0) (o := oracle) rfl
    fun x hx => SyndromeSearch.forall_mem_of_chunks
      (P := fun x =>
        SyndromeSearch.searchOne 35184372088832 (searchList.drop x.1) x.2.1 x.2.2 = true)
      (F := frontier) (a := 0)
      (bs := [1, 7, 11, 15, 19, 21, 28, 29, 36, 41, 44, 46, 50, 53, 54, 57, 68, 71, 79, 82, 85, 87,
        90, 91, 94, 101, 102, 106, 110, 112, 113, 114, 117, 120, 123, 124, 125, 126, 127])
      ⟨chunk_0, chunk_1, chunk_2, chunk_3, chunk_4, chunk_5, chunk_6, chunk_7, chunk_8, chunk_9,
        chunk_10, chunk_11, chunk_12, chunk_13, chunk_14, chunk_15, chunk_16, chunk_17, chunk_18,
        chunk_19, chunk_20, chunk_21, chunk_22, chunk_23, chunk_24, chunk_25, chunk_26, chunk_27,
        chunk_28, chunk_29, chunk_30, chunk_31, chunk_32, chunk_33, chunk_34, chunk_35, chunk_36,
        chunk_37, chunk_38, frontier_drop⟩ x hx

/-- **No logical operator of weight below 11.** -/
theorem xDistGE : tri91.toCSSCode.XDistGE 11 :=
  SyndromeSearch.xDistGE_of_search_odd _ code_add
    (fun u hu hX => List.mem_singleton.2 (code_eq_and_odd u hu hX).1)
    (fun u hu hX => (code_eq_and_odd u hu hX).2) searchList_eq rfl searchList_valid search_9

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
          x ∈ tri91.toCSSCode.C_Z.dual ∧ x ∉ tri91.toCSSCode.C_X} => (hammingNorm x.1 : ℕ∞))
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
