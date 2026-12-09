/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Certificate
import FTQCLean.Classical.Decoding
import FTQCLean.Classical.HammingCode
import FTQCLean.Classical.Singleton
import FTQCLean.ForMathlib.FiniteField.GF4
/-!
# The [5,3,3] Hamming code over the field with four elements

The Hamming code over `GF4` with two checks, given by the parity-check matrix printed in the
book, with its parameters certified from this literal matrix. The five columns represent the
five lines through the origin of the plane over `GF4`.

Source: Gottesman, Section 4.4.2, equation (4.15), p. 70.

## Data

* `HammingGF4.checkMatrix`: equation (4.15).
* `HammingGF4.code`: the code checked by `checkMatrix`.
* `HammingGF4.decoder`: the syndrome decoder for single errors.

## Certified facts

| Fact | Certificate | Cases |
|---|---|---|
| dimension 3 | right inverse of the check matrix | one 2 × 5 by 5 × 2 product |
| distance at least 3 | depth-first check of the words of weight at most 2 | 106 words |
| distance at most 3 | the codeword `11100` | 1 |
| single errors decoded | the decoder returns each single error from its syndrome | 21 words |
| member of the Hamming family | each nonzero syndrome is a multiple of one column | 16 × 5 |

## Main statements

* `HammingGF4.hasParams`: the code is a `[5, 3, 3]` code over `GF4`.
* `HammingGF4.isSyndromeDecoder_decoder`: correction of single errors.
* `HammingGF4.isHammingMatrix_checkMatrix`, `HammingGF4.isPerfect_code`,
  `HammingGF4.isMDS_code`: the code is a Hamming code, perfect, and maximum distance
  separable.
-/

open Matrix GF4

namespace HammingGF4

/-- The parity-check matrix of the [5,3,3] Hamming code over `GF4`
(Gottesman, equation (4.15), p. 70). -/
def checkMatrix : Matrix (Fin 2) (Fin 5) GF4 :=
  !![0, 1, 1, 1, 1;
     1, 0, 1, ω, ω ^ 2]

/-- The [5,3,3] Hamming code over `GF4`: the words annihilated by the matrix (4.15).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/q-ary_hamming> -/
def code : LinearCode GF4 (Fin 5) :=
  LinearCode.ofCheck checkMatrix

/-! ### Dimension -/

/-- A right inverse of the parity-check matrix: the certificate of its rank. -/
def checkRightInverse : Matrix (Fin 5) (Fin 2) GF4 :=
  !![0, 1;
     1, 0;
     0, 0;
     0, 0;
     0, 0]

theorem checkMatrix_mul_checkRightInverse : checkMatrix * checkRightInverse = 1 := by
  decide

/-- The code has dimension 3. -/
theorem finrank_code : Module.finrank GF4 code = 3 := by
  have h := LinearCode.finrank_ofCheck_add_card_of_mul_eq_one checkMatrix_mul_checkRightInverse
  simp only [Fintype.card_fin] at h
  exact Nat.add_right_cancel h

/-! ### Distance -/

/-- The columns of the parity-check matrix, as the list read by the distance check. -/
def checkColumns : List (Fin 2 → GF4) :=
  [![0, 1], ![1, 0], ![1, 1], ![1, ω], ![1, ω ^ 2]]

theorem checkColumns_eq :
    checkColumns =
      List.ofFn fun j => (SyndromePacking.function GF4 (Fin 2)).enc (checkMatrix.col j) := by
  decide

/-- No nonzero word of weight at most 2 has zero syndrome: the depth-first check over the
1 + 15 + 90 words of weight at most 2 succeeds. -/
theorem three_le_minDist_code :
    (3 : ℕ∞) ≤ ClassicalCode.minDist (code : Set (Fin 5 → GF4)) :=
  LinearCode.natCast_le_minDist_ofCheck_of_lowWeightCheck checkMatrix
    (SyndromePacking.function GF4 (Fin 2)) mem_nonzeroList checkColumns_eq (d := 2) (by decide)

/-- A codeword of weight 3. -/
def lightWord : Fin 5 → GF4 := ![1, 1, 1, 0, 0]

theorem lightWord_mem : lightWord ∈ code := by
  rw [code, LinearCode.mem_ofCheck]
  decide

/-- The code has minimum distance 3. -/
theorem minDist_code : ClassicalCode.minDist (code : Set (Fin 5 → GF4)) = 3 := by
  refine le_antisymm ?_ ?_
  · have h := LinearCode.minDist_le_hammingNorm code lightWord_mem (by decide)
    have h3 : hammingNorm lightWord = 3 := by decide
    simpa [h3] using h
  · exact three_le_minDist_code

/-- The code is a `[5, 3, 3]` code over `GF4` (Gottesman, Section 4.4.2, p. 70). -/
theorem hasParams : LinearCode.HasParams code 5 3 3 where
  card_index := by simp
  finrank_eq := finrank_code
  minDist_eq := by simpa using minDist_code

/-- The code meets the Singleton bound. -/
theorem isMDS_code : LinearCode.IsMDS code := by
  rw [LinearCode.IsMDS, minDist_code, finrank_code]
  rfl

/-! ### Decoding of single errors -/

/-- The syndrome decoder for single errors: at the column of which the syndrome is a nonzero
multiple the error estimate is that multiple, and it is zero elsewhere. -/
def decoder (s : Fin 2 → GF4) : Fin 5 → GF4 :=
  fun j => (nonzeroList.find? fun a => a • checkMatrix.col j = s).getD 0

/-- The decoder returns every error of weight at most 1 from its syndrome. -/
theorem isSyndromeDecoder_decoder :
    LinearCode.IsSyndromeDecoder checkMatrix {e | hammingNorm e ≤ 1} decoder := by
  have h0 : decoder (checkMatrix *ᵥ 0) = 0 := by decide
  have h1 : ∀ (j : Fin 5) (a : GF4),
      decoder (checkMatrix *ᵥ Pi.single j a) = Pi.single j a := by
    decide
  intro e he
  rcases eq_zero_or_exists_eq_single_of_hammingNorm_le_one he with rfl | ⟨j, a, rfl⟩
  · exact h0
  · exact h1 j a

/-! ### The code as a member of the Hamming family -/

set_option maxRecDepth 100000 in
/-- The columns of the parity-check matrix represent the five lines of the plane over
`GF4`. -/
theorem isHammingMatrix_checkMatrix : checkMatrix.IsHammingMatrix where
  col_ne_zero := by decide
  existsUnique_col := by
    have h : ∀ v : Fin 2 → GF4, v ≠ 0 →
        ∃ j, (∃ a : GF4, v = a • checkMatrix.col j) ∧
          ∀ j', (∃ a : GF4, v = a • checkMatrix.col j') → j' = j := by
      decide
    exact h

/-- The [5,3,3] Hamming code over `GF4` is perfect
(Gottesman, text after Definition 4.14, p. 73). -/
theorem isPerfect_code : ClassicalCode.IsPerfect (code : Set (Fin 5 → GF4)) 1 :=
  isHammingMatrix_checkMatrix.isPerfect

end HammingGF4
