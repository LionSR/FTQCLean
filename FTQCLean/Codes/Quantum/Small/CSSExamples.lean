/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.CanonicalCodes
import FTQCLean.Stabilizer.Concatenation
import FTQCLean.Stabilizer.CSSGenerators
import FTQCLean.Stabilizer.CSSLogical

/-!
# Examples of CSS and non-CSS codes, and Shor's code as a concatenation

The five-qubit code with stabilizer generators `XZZXI, IXZZX, XIXZZ, ZXIXZ` is not a CSS code:
in a CSS code the `X` part of a stabilizer element is again a stabilizer element, but the `X` part
`XIIXI` of `XZZXI` anticommutes with `ZXIXZ`.

Shor's nine-qubit code is the concatenation of the three-qubit phase-flip code (stabilizer
`⟨X₁X₂, X₂X₃⟩`), the inner code, with the three-qubit bit-flip code (stabilizer `⟨Z₁Z₂, Z₂Z₃⟩`,
logical `X = X₁X₂X₃`), the outer code applied to each of the three qubits of the inner code.
The library places the qubit `(i, j)` of `Fin 3 × Fin 3` at qubit `j` of block `i`, so that the
concatenation `phaseFlip.concat bitFlip bitFlipFrame` of `FTQCLean.Stabilizer.Concatenation`
is the inner code `C₁` of the notes composed with the outer code `C₂`.

Sources: R. Trivedi, *NAT3045: Quantum error correction and fault tolerance* (Summer 2026),
Part 2, §2.1 (Examples after Theorem 2.2, item 3) and §3 (Example after Definition 3.1); the
same example in the Summer 2025 notes *GF(4) stabilizer codes, concatenated codes, toric code*,
§2.

## Main definitions

* `ShorConcatenation.phaseFlip`, `ShorConcatenation.bitFlip`: the two three-qubit codes.
* `ShorConcatenation.bitFlipFrame`: the logical frame `X̄ = XXX`, `Z̄ = ZII` of the bit-flip code.

## Main statements

* `FiveQubit513.not_isCSS_cyclic`: the five-qubit code is not CSS.
* `ShorConcatenation.numLogical_phaseFlip`, `ShorConcatenation.numLogical_bitFlip`: both codes
  encode one qubit.
* `ShorConcatenation.distance_phaseFlip`, `ShorConcatenation.distance_bitFlip`: both codes have
  distance one, so both are `[[3, 1, 1]]` codes.
* `ShorConcatenation.shor_eq_concat`: Shor's code is the concatenation of the phase-flip code
  with the bit-flip code.
-/

open Matrix Module GenPauli

namespace FiveQubit513

/-- **Trivedi, NAT3045 (2026), Part 2, §2.1, Examples, item 3.** The five-qubit code with
stabilizer generators `XZZXI, IXZZX, XIXZZ, ZXIXZ` is not a CSS code. -/
theorem not_isCSS_cyclic : ¬ cyclic.IsCSS := by
  intro h
  have h0 := cyclic_isBasis.isGeneratedBy.mem 0
  have h3 := cyclic_isBasis.isGeneratedBy.mem 3
  have hc := cyclic.commute (h.ofX_mem h0) h3
  revert hc
  decide

end FiveQubit513

namespace ShorConcatenation

/-- The check matrix `(110; 011)` of the three-bit repetition code. -/
def checkMatrix : Matrix (Fin 2) (Fin 3) F2 :=
  !![1, 1, 0; 0, 1, 1]

/-- A right inverse of `checkMatrix`, certifying that it has rank `2`. -/
def checkRightInverse : Matrix (Fin 3) (Fin 2) F2 :=
  !![1, 1; 0, 1; 0, 0]

/-- `checkRightInverse` is a right inverse of `checkMatrix`. -/
theorem checkMatrix_mul_checkRightInverse : checkMatrix * checkRightInverse = 1 := by
  decide

/-- The empty check matrix. -/
def noChecks : Matrix (Fin 0) (Fin 3) F2 := 0

/-- The phase-flip checks satisfy the CSS orthogonality condition. -/
theorem checkMatrix_mul_transpose_noChecks : checkMatrix * noChecksᵀ = 0 := by
  decide

/-- The bit-flip checks satisfy the CSS orthogonality condition. -/
theorem noChecks_mul_transpose_checkMatrix : noChecks * checkMatrixᵀ = 0 := by
  decide

/-- The three-qubit phase-flip code, with stabilizer `⟨X₁X₂, X₂X₃⟩` (Trivedi, NAT3045 (2026),
Part 2, §3, Example: the inner code `C₁`). -/
def phaseFlipCSS : CSSCode (Fin 3) :=
  CSSCode.ofCheck checkMatrix noChecks checkMatrix_mul_transpose_noChecks

/-- The three-qubit bit-flip code, with stabilizer `⟨Z₁Z₂, Z₂Z₃⟩` (Trivedi, NAT3045 (2026),
Part 2, §3, Example: the outer code `C₂`). -/
def bitFlipCSS : CSSCode (Fin 3) :=
  CSSCode.ofCheck noChecks checkMatrix noChecks_mul_transpose_checkMatrix

/-- The stabilizer of the phase-flip code. -/
def phaseFlip : StabCode (Fin 3) := phaseFlipCSS.toStabCode

/-- The stabilizer of the bit-flip code. -/
def bitFlip : StabCode (Fin 3) := bitFlipCSS.toStabCode

/-- The two checks of the repetition code are independent. -/
theorem finrank_ofGenerator_checkMatrix :
    finrank F2 (LinearCode.ofGenerator checkMatrix) = 2 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one checkMatrix_mul_checkRightInverse).trans
    (Fintype.card_fin 2)

/-- The empty family of checks spans the zero code. -/
theorem finrank_ofGenerator_noChecks : finrank F2 (LinearCode.ofGenerator noChecks) = 0 := by
  rw [LinearCode.finrank_ofGenerator, ← Matrix.finrank_span_range_row]
  simp

/-- The phase-flip code encodes one qubit. -/
theorem numLogical_phaseFlip : phaseFlip.numLogical = 1 := by
  have h := phaseFlipCSS.numLogical_toStabCode_add
  rw [phaseFlipCSS, CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z, finrank_ofGenerator_checkMatrix,
    finrank_ofGenerator_noChecks, Fintype.card_fin] at h
  change phaseFlip.numLogical + 2 + 0 = 3 at h
  omega

/-- The bit-flip code encodes one qubit. -/
theorem numLogical_bitFlip : bitFlip.numLogical = 1 := by
  have h := bitFlipCSS.numLogical_toStabCode_add
  rw [bitFlipCSS, CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z, finrank_ofGenerator_checkMatrix,
    finrank_ofGenerator_noChecks, Fintype.card_fin] at h
  change bitFlip.numLogical + 0 + 2 = 3 at h
  omega

/-- The vector `(1, 0, 0)` is not a sum of rows of the check matrix `(110; 011)`. -/
private theorem single_zero_notMem_ofGenerator_checkMatrix :
    (Pi.single 0 1 : Fin 3 → F2) ∉ LinearCode.ofGenerator checkMatrix := by
  rw [LinearCode.mem_ofGenerator]
  decide

/-- The vector `(1, 0, 0)` has weight one. -/
private theorem hammingNorm_single_zero : hammingNorm (Pi.single 0 1 : Fin 3 → F2) = 1 := by
  decide

/-- A stabilizer that is not at distance at least `2` has distance `1`. -/
private theorem distance_eq_one_of_not_distGE_two {S : StabCode (Fin 3)} (h : ¬ S.DistGE 2) :
    S.distance = 1 := by
  refine le_antisymm ?_ (by exact_mod_cast StabCode.le_distance_iff.2 (StabCode.distGE_one S))
  by_contra hlt
  exact h (StabCode.le_distance_iff.1 (Order.add_one_le_of_lt (not_le.1 hlt)))

/-- **Trivedi, NAT3045 (2026), Part 2, §3, Example.** The phase-flip code has distance `1`: the
single-qubit operator `X₁` commutes with the stabilizer `⟨X₁X₂, X₂X₃⟩` and is not in it. With
`numLogical_phaseFlip` it is a `[[3, 1, 1]]` code. -/
theorem distance_phaseFlip : phaseFlip.distance = 1 := by
  refine distance_eq_one_of_not_distGE_two fun h ↦ ?_
  rw [phaseFlip, phaseFlipCSS, CSSCode.distGE_toStabCode_iff, CSSCode.xDistGE_ofCheck_iff] at h
  exact single_zero_notMem_ofGenerator_checkMatrix
    (h.1 _ (by decide) (by rw [hammingNorm_single_zero]; decide))

/-- **Trivedi, NAT3045 (2026), Part 2, §3, Example.** The bit-flip code has distance `1`: the
single-qubit operator `Z₁` commutes with the stabilizer `⟨Z₁Z₂, Z₂Z₃⟩` and is not in it. With
`numLogical_bitFlip` it is a `[[3, 1, 1]]` code. -/
theorem distance_bitFlip : bitFlip.distance = 1 := by
  refine distance_eq_one_of_not_distGE_two fun h ↦ ?_
  rw [bitFlip, bitFlipCSS, CSSCode.distGE_toStabCode_iff, CSSCode.zDistGE_ofCheck_iff] at h
  exact single_zero_notMem_ofGenerator_checkMatrix
    (h.2 _ (by decide) (by rw [hammingNorm_single_zero]; decide))

/-- The logical frame of the bit-flip code with `X̄ = X₁X₂X₃` (as in the notes) and `Z̄ = Z₁`. -/
def bitFlipFrame : bitFlip.LogicalFrame Unit :=
  bitFlipCSS.logicalFrameOfVectors (fun _ ↦ 1) (fun _ ↦ Pi.single 0 1)
    (fun _ ↦ by
      rw [bitFlipCSS, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
      decide)
    (fun _ ↦ by
      rw [bitFlipCSS, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
      decide)
    (fun _ ↦ by decide) (fun i j h ↦ absurd (Subsingleton.elim i j) h)
    (by rw [Fintype.card_unit]; exact numLogical_bitFlip.symm)

/-- **Trivedi, NAT3045 (2026), Part 2, §3, Example after Definition 3.1.** Shor's nine-qubit code
is the concatenation of the phase-flip code `⟨X₁X₂, X₂X₃⟩` with the bit-flip code
`⟨Z₁Z₂, Z₂Z₃⟩` (logical `X̄ = X₁X₂X₃`): its stabilizer is generated by the `Z` checks `ZZ` inside
each block of three qubits and the encoded checks `X₁ ⋯ X₆`, `X₄ ⋯ X₉`. -/
theorem shor_eq_concat : Shor913.code = phaseFlip.concat bitFlip bitFlipFrame := by
  have hle : Shor913.code ≤ phaseFlip.concat bitFlip bitFlipFrame := by
    intro P hP
    have hgen := CSSCode.ofCheck_isGeneratedBy Shor913.HX Shor913.HZ Shor913.HX_mul_transpose_HZ
    change P ∈ Shor913.css.toStabCode.toSubgroup at hP
    rw [Shor913.css, ← hgen] at hP
    refine (Subgroup.closure_le (K := (phaseFlip.concat bitFlip bitFlipFrame).toSubgroup)).2
      ?_ hP
    rintro _ ⟨r | ⟨b, k⟩, rfl⟩
    · have hmem : ∀ r : Fin 2, Pauli.ofX (checkMatrix.row r) ∈ phaseFlip := fun r ↦
        CSSCode.ofX_mem_toStabCode (LinearCode.row_mem_ofGenerator checkMatrix r)
      have hX : ∀ r : Fin 2, CSSCode.checkGenerators Shor913.HX Shor913.HZ (Sum.inl r) =
          bitFlipFrame.encodeTop (Pauli.ofX (checkMatrix.row r)) := by
        have h01 : (Pauli.ofX (checkMatrix.row 0) : Pauli (Fin 3)) = X 0 * X 1 := by decide
        have h12 : (Pauli.ofX (checkMatrix.row 1) : Pauli (Fin 3)) = X 1 * X 2 := by decide
        intro r
        fin_cases r
        · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, h01, map_mul,
            StabCode.LogicalFrame.encodeTop_X, StabCode.LogicalFrame.encodeTop_X]
          decide
        · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, h12, map_mul,
            StabCode.LogicalFrame.encodeTop_X, StabCode.LogicalFrame.encodeTop_X]
          decide
      rw [hX r]
      exact StabCode.encodeTop_mem_concat _ _ _ (hmem r)
    · have hZ : CSSCode.checkGenerators Shor913.HX Shor913.HZ (Sum.inr (b, k)) =
          Pauli.embedBlock b (Pauli.ofZ (checkMatrix.row k)) := by
        revert b k
        decide
      rw [hZ]
      exact StabCode.embedBlock_mem_concat _ _ _ b
        (CSSCode.ofZ_mem_toStabCode (LinearCode.row_mem_ofGenerator checkMatrix k))
  have hrank : Shor913.code.rank = (phaseFlip.concat bitFlip bitFlipFrame).rank := by
    rw [Shor913.rank_code, StabCode.rank_concat, Fintype.card_fin]
    have h1 : phaseFlip.rank = 2 := by
      rw [phaseFlip, CSSCode.rank_toStabCode, phaseFlipCSS, CSSCode.ofCheck_C_X,
        CSSCode.ofCheck_C_Z, finrank_ofGenerator_checkMatrix, finrank_ofGenerator_noChecks]
    have h2 : bitFlip.rank = 2 := by
      rw [bitFlip, CSSCode.rank_toStabCode, bitFlipCSS, CSSCode.ofCheck_C_X,
        CSSCode.ofCheck_C_Z, finrank_ofGenerator_checkMatrix, finrank_ofGenerator_noChecks]
    rw [h1, h2]
  refine StabCode.eq_of_le_of_hat_le hle ?_
  exact (Submodule.eq_of_le_of_finrank_eq (StabCode.hat_mono hle) hrank).ge

end ShorConcatenation
