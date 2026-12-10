/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.Stabilizer.SyndromeSearch

/-!
# The `[[49, 1, 9]]` `4.8.8` triangular color code

The fourth member of the `4.8.8` family after `[[7, 1, 3]]`, `[[17, 1, 5]]` and `[[31, 1, 7]]`:
six octagons and eighteen faces of weight four.

The qubits are numbered row by row, so that every face closes early in the search
`SyndromeSearch.search` over the codes (syndrome and parity) of the vectors of weight at most
`7`, which visits about 36910 nodes; the logical operators have odd weight, which gives the
weight `8`. A logical operator of weight `9` gives the upper bound.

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

/-- A right inverse of `tri49.checkMatrix`, certifying full rank `24`. -/
def tri49RightInverse : Matrix (Fin 49) (Fin 24) F2 :=
  Matrix.of fun v f =>
    match v.val with
    | 0 => ![1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] f
    | 1 => ![0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1] f
    | 2 => ![1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] f
    | 3 => ![0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1] f
    | 5 => ![0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] f
    | 8 => ![0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] f
    | 10 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] f
    | 11 => ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0] f
    | 12 => ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] f
    | 13 => ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1] f
    | 15 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0] f
    | 17 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1] f
    | 19 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] f
    | 21 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] f
    | 26 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0] f
    | 28 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0] f
    | 29 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0] f
    | 31 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1] f
    | 33 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] f
    | 35 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] f
    | 37 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0] f
    | 42 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] f
    | 43 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] f
    | 45 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] f
    | _ => 0

theorem tri49_checkMatrix_mul_rightInverse : tri49.checkMatrix * tri49RightInverse = 1 := by
  decide +kernel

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

/-! ### The code of a vector: syndrome and parity -/

/-- The 24 checks and the all-ones row. -/
def rowK : Matrix (Fin 25) (Fin 49) F2 :=
  Matrix.of fun r i => if h : r.val < 24 then tri49.checkMatrix ⟨r.val, h⟩ i else 1

/-- The code of a vector: its syndrome (24 bits) and its parity (bit `24`), in binary. -/
def code (u : Fin 49 → F2) : ℕ := (SyndromePacking.bitmask 25).enc (rowK *ᵥ u)

theorem code_add (u v : Fin 49 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 25).add_enc]
  rfl

theorem rowK_mulVec_eq_zero {c : Fin 49 → F2} (hc : c ∈ tri49.toCSSCode.C_X) :
    rowK *ᵥ c = 0 := by
  have hdual : c ∈ tri49.toCSSCode.C_Z.dual := tri49.toCSSCode.orth hc
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hdual
  have hone := tri49.one_mem_dual_C_X
  rw [LinearCode.mem_dual] at hone
  funext r
  by_cases hr : r.val < 24
  · have := congrFun hdual ⟨r.val, hr⟩
    simpa [rowK, mulVec, hr, dotProduct] using this
  · have := hone c hc
    simpa [rowK, mulVec, hr, dotProduct] using this

theorem code_one : code 1 = 16777216 := by decide +kernel

/-- **The logical operators**: a vector of the dual outside the stabilizer is the sum of a
stabilizer and the all-ones vector; its code is `2 ^ 24` and its weight is odd. -/
theorem code_eq_and_odd (u : Fin 49 → F2) (hu : u ∈ tri49.toCSSCode.C_Z.dual)
    (hX : u ∉ tri49.toCSSCode.C_X) : code u = 16777216 ∧ hammingNorm u % 2 = 1 := by
  rw [tri49.C_Z_dual_eq_sup_one (by decide) tri49_numLogical, Submodule.mem_sup] at hu
  obtain ⟨c, hcX, z, hz, rfl⟩ := hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · exact absurd (by simpa using hcX) hX
  · have h0 : code c = 0 := by
      rw [code, rowK_mulVec_eq_zero hcX]
      decide
    refine ⟨by rw [one_smul, code_add, h0, code_one]; rfl, ?_⟩
    have heven := tri49.even_hammingNorm_C_X hcX
    have hsum : ∑ v, (c + (1 : F2) • (1 : Fin 49 → F2)) v = 1 := by
      have hc0 : ∑ v, c v = 0 := by
        have := LinearCode.mem_dual.1 tri49.one_mem_dual_C_X c hcX
        simpa [dotProduct] using this
      simp only [one_smul, Pi.add_apply, Pi.one_apply, Finset.sum_add_distrib, hc0, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      decide
    rw [sum_zmod_two_eq_hammingNorm] at hsum
    have := congrArg ZMod.val hsum
    rwa [ZMod.val_natCast, ZMod.val_one] at this

/-! ### The search -/

/-- The codes of the single qubits. -/
def colCode : Fin 49 → ℕ :=
  ![16777220, 16777219, 16777221, 16777235, 16777237, 16777226, 16777242, 16777236, 16777480,
    16777496, 16777744, 16777376, 16777504, 16777552, 16777808, 16781472, 16781600, 16785728,
    16785984, 16778368, 16782464, 16783616, 16787712, 16785920, 16778240, 16782336, 16848896,
    16852992, 16916480, 16797696, 16863232, 16883712, 16949248, 17055744, 17121280, 17924096,
    17989632, 17629184, 18415616, 17956864, 17563648, 18350080, 22020096, 19922944, 24117248,
    27262976, 31457280, 29360128, 25165824]

theorem code_single : ∀ i : Fin 49, code (Pi.single i 1) = colCode i := by
  decide +kernel

/-- The masks of the search: the checks whose qubits all come before the qubit. -/
def searchMasks : Fin 49 → ℕ :=
  ![0, 0, 0, 0, 0, 1, 0, 2, 4, 0, 8, 0, 0, 0, 0, 16, 0, 32, 0, 64, 0, 128, 0, 256, 512, 0, 1024, 0,
    2048, 0, 0, 4096, 0, 8192, 0, 16384, 0, 32768, 0, 65536, 131072, 262144, 524288, 0, 0, 1048576,
    0, 2097152, 4194304]

/-- The qubits of the search: masks and codes. -/
def searchList : List (ℕ × ℕ) :=
  [(0, 16777220), (0, 16777219), (0, 16777221), (0, 16777235), (0, 16777237), (1, 16777226),
    (0, 16777242), (2, 16777236), (4, 16777480), (0, 16777496), (8, 16777744), (0, 16777376),
    (0, 16777504), (0, 16777552), (0, 16777808), (16, 16781472), (0, 16781600), (32, 16785728),
    (0, 16785984), (64, 16778368), (0, 16782464), (128, 16783616), (0, 16787712), (256, 16785920),
    (512, 16778240), (0, 16782336), (1024, 16848896), (0, 16852992), (2048, 16916480),
    (0, 16797696), (0, 16863232), (4096, 16883712), (0, 16949248), (8192, 17055744), (0, 17121280),
    (16384, 17924096), (0, 17989632), (32768, 17629184), (0, 18415616), (65536, 17956864),
    (131072, 17563648), (262144, 18350080), (524288, 22020096), (0, 19922944), (0, 24117248),
    (1048576, 27262976), (0, 31457280), (2097152, 29360128), (4194304, 25165824)]

theorem searchList_eq :
    searchList = List.ofFn fun i => (searchMasks i, code (Pi.single i 1)) := by
  simp only [code_single]
  decide +kernel

theorem searchList_valid : SyndromeSearch.Valid searchList = true := by decide +kernel

set_option maxHeartbeats 0 in
-- The kernel runs the search over the vectors of weight at most 7.
theorem search_7 : SyndromeSearch.search searchList 0 7 [16777216] = true := by decide +kernel

/-- **No logical operator of weight below 9.** -/
theorem xDistGE : tri49.toCSSCode.XDistGE 9 :=
  SyndromeSearch.xDistGE_of_search_odd _ code_add
    (fun u hu hX => List.mem_singleton.2 (code_eq_and_odd u hu hX).1)
    (fun u hu hX => (code_eq_and_odd u hu hX).2) searchList_eq rfl searchList_valid search_7

/-- A logical operator of weight 9. -/
def lightWord : Fin 49 → F2 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1]

theorem lightWord_mem_dual : lightWord ∈ tri49.toCSSCode.C_Z.dual := by
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide +kernel

theorem lightWord_notMem_C_X : lightWord ∉ tri49.toCSSCode.C_X := by
  intro hmem
  have heven := tri49.even_hammingNorm_C_X hmem
  have hw : hammingNorm lightWord = 9 := by decide
  rw [hw] at heven
  omega

end Tri49

open Tri49 in
/-- **The `X`-distance of `tri49` is `9`.** -/
theorem tri49_xDistance : tri49.toCSSCode.xDistance = 9 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun x : {x : Fin 49 → F2 // x ∈ tri49.toCSSCode.C_Z.dual ∧ x ∉ tri49.toCSSCode.C_X} =>
        (hammingNorm x.1 : ℕ∞))
      ⟨lightWord, lightWord_mem_dual, lightWord_notMem_C_X⟩
    have hw : hammingNorm lightWord = 9 := by decide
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
