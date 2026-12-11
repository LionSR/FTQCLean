/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ReedMuller
import FTQCLean.Codes.Quantum.Small
import FTQCLean.FT.Noise.LocalStochastic
import FTQCLean.FT.Transversal
import FTQCLean.Stabilizer.HGP

/-!
# Concrete transversal gate instances and 15-to-1 magic-state distillation

This file instantiates the general transversal gate theorems of `FTQCLean.FT.Transversal` on the
canonical stabilizer codes of Gottesman's book and neutral-atom fault-tolerant quantum processors
(Bluvstein et al., 2023, 2025), and proves the exact Bravyi–Kitaev 15-to-1 magic-state distillation
cubic error suppression (`35 p^3 + O(p^5)`) on the `[[15, 1, 3]]` punctured quantum Reed-Muller code
`QRM15`:

1. **Steane `[[7, 1, 3]]` (`Steane713`)**: full transversal Clifford group (`CNOT`, `H`, `S`) with
   exact logical actions `H^⊗7 : (X̄, Z̄) ↦ (Z̄, X̄)` and `S^⊗7 : (X̄, Z̄) ↦ (-i X̄ Z̄, Z̄)`
   (logical `S†`, since `wt(1111111) = 7 ≡ 3 (mod 4)`).
2. **`[[4, 2, 2]]` (`Code422`) and `[[16, 6, 4]]` (`quantumReedMuller_1_1_4`)**: transversal `CNOT`,
   `H`, and `S` preserving both the stabilizer group and the Hilbert-space code space.
3. **Unrotated surface code (`surfaceCode m`) and Kitaev toric code (`toricCode L hL`)**:
   transversal `CNOT` preserving both the two-block stabilizer and the two-block code space.
4. **Punctured quantum Reed-Muller `[[15, 1, 3]]` (`QRM15`)**: transversal `CNOT` and transversal
   non-Clifford `T = R_{π/8}` gate preserving the code space and acting diagonally on `|0̄⟩` and
   `|1̄⟩` with relative eigenphase `e^{-iπ/4}` (logical `T†`).
5. **15-to-1 Bravyi–Kitaev magic-state distillation on `QRM15`**: every `Z`-stabilizer has even
   Hamming weight, every logical `Z` error in `C_X⊥ \ C_Z` has odd Hamming weight at least `3`,
   there are exactly `35 = (15 · 14) / 6` weight-3 logical `Z` errors, and under independent
   per-qubit `Z` error rate `p` the post-selected logical error rate satisfies
   `logicalZErrProb p = 35 p^3 (1 - p)^12 + ∑_{wt ≥ 5} faultWeight p Φ ≤ 35 p^3 + 2^15 p^5`,
   yielding strict error suppression `logicalZErrProb p / acceptProb p < p` for `0 < p ≤ 1 / 100`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Chapter 12 (Section 12.1) and Chapter 13; S. Bravyi and A. Kitaev (2005); D. Bluvstein et
al. (2023, 2025).

## Main definitions

* `QRM15.faultVec`: the binary indicator vector of a qubit fault set `Φ` on `QRM15`.
* `QRM15.acceptProb`: the post-selection acceptance probability of 15-to-1 distillation on `QRM15`.
* `QRM15.logicalZErrProb`: the unnormalized undetected logical `Z` error probability on `QRM15`.

## Main statements

* `Steane713.mapAut_transversalCNOT`, `Steane713.map_codeSpace_transversalCNOT`,
  `Steane713.mapAut_transversalH`, `Steane713.map_codeSpace_transversalH`,
  `Steane713.transversalH_logicalX`, `Steane713.transversalH_logicalZ`,
  `Steane713.mapAut_transversalS`, `Steane713.map_codeSpace_transversalS`,
  `Steane713.transversalS_logicalX`, `Steane713.transversalS_logicalZ`: full transversal Clifford
  group on the Steane `[[7, 1, 3]]` code.
* `Code422.mapAut_transversalCNOT`, `Code422.map_codeSpace_transversalCNOT`,
  `Code422.mapAut_transversalH`, `Code422.map_codeSpace_transversalH`,
  `Code422.mapAut_transversalS`, `Code422.map_codeSpace_transversalS`: transversal `CNOT`, `H`, `S`
  on `[[4, 2, 2]]`.
* `QRM1664.mapAut_transversalCNOT`, `QRM1664.map_codeSpace_transversalCNOT`,
  `QRM1664.mapAut_transversalH`, `QRM1664.map_codeSpace_transversalH`,
  `QRM1664.mapAut_transversalS`, `QRM1664.map_codeSpace_transversalS`: transversal `CNOT`, `H`, `S`
  on `[[16, 6, 4]]`.
* `surfaceCode_mapAut_transversalCNOT`, `surfaceCode_map_codeSpace_transversalCNOT`,
  `toricCode_mapAut_transversalCNOT`, `toricCode_map_codeSpace_transversalCNOT`: transversal `CNOT`
  on the surface and toric codes.
* `QRM15.mapAut_transversalCNOT`, `QRM15.map_codeSpace_transversalCNOT`,
  `QRM15.transversalT_mulVec_cosetState_zero`, `QRM15.transversalT_mulVec_cosetState_one`,
  `QRM15.map_codeSpace_transversalT`: transversal `CNOT` and non-Clifford `T` on `[[15, 1, 3]]`.
* `QRM15.even_hammingNorm_C_Z`, `QRM15.card_logicalZ_weight_lt_three`,
  `QRM15.card_logicalZ_weight_three`, `QRM15.acceptProb_ge`,
  `QRM15.logicalZErrProb_eq_leading_add`, `QRM15.logicalZErrProb_le`,
  `QRM15.distillation_improves`: 15-to-1 Bravyi–Kitaev cubic error suppression on `QRM15`.
-/

open Finset Matrix

/-! ### Part 1: Steane `[[7, 1, 3]]` — full transversal Clifford group (`CNOT`, `H`, `S`) -/

namespace Steane713

/-- Transversal `CNOT` preserves the two-block stabilizer of the Steane `[[7, 1, 3]]` code. -/
theorem mapAut_transversalCNOT :
    css.twoBlock.toStabCode.mapAut (PauliAut.transversalCNOT (Fin 7)) =
      css.twoBlock.toStabCode :=
  css.mapAut_transversalCNOT

/-- Transversal `CNOT` preserves the two-block code space of the Steane `[[7, 1, 3]]` code. -/
theorem map_codeSpace_transversalCNOT :
    css.twoBlock.toStabCode.codeSpace.map (Clifford.transversalCNOT (Fin 7)).mulVecLin =
      css.twoBlock.toStabCode.codeSpace :=
  css.map_codeSpace_transversalCNOT

/-- Transversal Hadamard `H^⊗7` preserves the stabilizer of the Steane `[[7, 1, 3]]` code. -/
theorem mapAut_transversalH :
    code.mapAut (PauliAut.transversalH (Fin 7)) = code :=
  isSelfDual.mapAut_transversalH

/-- Transversal Hadamard `H^⊗7` preserves the code space of the Steane `[[7, 1, 3]]` code. -/
theorem map_codeSpace_transversalH :
    code.codeSpace.map (Clifford.transversalH (Fin 7)).mulVecLin = code.codeSpace :=
  isSelfDual.map_codeSpace_transversalH

/-- Transversal Hadamard `H^⊗7` maps the Steane logical `X` operator `X^⊗7` to `Z^⊗7`. -/
theorem transversalH_logicalX :
    PauliAut.transversalH (Fin 7) logicalX = logicalZ :=
  PauliAut.transversalH_ofX 1

/-- Transversal Hadamard `H^⊗7` maps the Steane logical `Z` operator `Z^⊗7` to `X^⊗7`. -/
theorem transversalH_logicalZ :
    PauliAut.transversalH (Fin 7) logicalZ = logicalX :=
  PauliAut.transversalH_ofZ 1

/-- Transversal phase gate `S^⊗7` preserves the stabilizer of the Steane `[[7, 1, 3]]` code. -/
theorem mapAut_transversalS :
    code.mapAut (PauliAut.transversalS (Fin 7)) = code :=
  isSelfDual.mapAut_transversalS isDoublyEven

/-- Transversal phase gate `S^⊗7` preserves the code space of the Steane `[[7, 1, 3]]` code. -/
theorem map_codeSpace_transversalS :
    code.codeSpace.map (Clifford.transversalS (Fin 7)).mulVecLin = code.codeSpace :=
  isSelfDual.map_codeSpace_transversalS isDoublyEven

/-- Transversal phase gate `S^⊗7` acts on the Steane logical `X` operator `X^⊗7` as logical `S†`
(`X̄ ↦ -i X̄ Z̄`), since `wt(1111111) = 7 ≡ 3 (mod 4)`. -/
theorem transversalS_logicalX :
    PauliAut.transversalS (Fin 7) logicalX = -(Pauli.scalar 1 * logicalX * logicalZ) :=
  PauliAut.transversalS_ofX_of_mod_four_eq_three (by decide)

/-- Transversal phase gate `S^⊗7` fixes the Steane logical `Z` operator `Z^⊗7`. -/
theorem transversalS_logicalZ :
    PauliAut.transversalS (Fin 7) logicalZ = logicalZ :=
  PauliAut.transversalS_ofZ 1

end Steane713

/-! ### Part 2: `[[4, 2, 2]]` (`Code422`) and `[[16, 6, 4]]` (`quantumReedMuller_1_1_4`) -/

namespace Code422

/-- Transversal `CNOT` preserves the two-block stabilizer of the `[[4, 2, 2]]` code. -/
theorem mapAut_transversalCNOT :
    css.twoBlock.toStabCode.mapAut (PauliAut.transversalCNOT (Fin 4)) =
      css.twoBlock.toStabCode :=
  css.mapAut_transversalCNOT

/-- Transversal `CNOT` preserves the two-block code space of the `[[4, 2, 2]]` code. -/
theorem map_codeSpace_transversalCNOT :
    css.twoBlock.toStabCode.codeSpace.map (Clifford.transversalCNOT (Fin 4)).mulVecLin =
      css.twoBlock.toStabCode.codeSpace :=
  css.map_codeSpace_transversalCNOT

/-- Transversal Hadamard `H^⊗4` preserves the stabilizer of the `[[4, 2, 2]]` code. -/
theorem mapAut_transversalH :
    code.mapAut (PauliAut.transversalH (Fin 4)) = code :=
  isSelfDual.mapAut_transversalH

/-- Transversal Hadamard `H^⊗4` preserves the code space of the `[[4, 2, 2]]` code. -/
theorem map_codeSpace_transversalH :
    code.codeSpace.map (Clifford.transversalH (Fin 4)).mulVecLin = code.codeSpace :=
  isSelfDual.map_codeSpace_transversalH

/-- Transversal phase gate `S^⊗4` preserves the stabilizer of the `[[4, 2, 2]]` code. -/
theorem mapAut_transversalS :
    code.mapAut (PauliAut.transversalS (Fin 4)) = code :=
  isSelfDual.mapAut_transversalS isDoublyEven

/-- Transversal phase gate `S^⊗4` preserves the code space of the `[[4, 2, 2]]` code. -/
theorem map_codeSpace_transversalS :
    code.codeSpace.map (Clifford.transversalS (Fin 4)).mulVecLin = code.codeSpace :=
  isSelfDual.map_codeSpace_transversalS isDoublyEven

end Code422

namespace QRM1664

/-- Transversal `CNOT` preserves the two-block stabilizer of the `[[16, 6, 4]]` hypercube code
`quantumReedMuller_1_1_4` (Bluvstein et al., 2025). -/
theorem mapAut_transversalCNOT :
    quantumReedMuller_1_1_4.twoBlock.toStabCode.mapAut
        (PauliAut.transversalCNOT (Fin 4 → ZMod 2)) =
      quantumReedMuller_1_1_4.twoBlock.toStabCode :=
  quantumReedMuller_1_1_4.mapAut_transversalCNOT

/-- Transversal `CNOT` preserves the two-block code space of the `[[16, 6, 4]]` hypercube code
`quantumReedMuller_1_1_4`. -/
theorem map_codeSpace_transversalCNOT :
    quantumReedMuller_1_1_4.twoBlock.toStabCode.codeSpace.map
        (Clifford.transversalCNOT (Fin 4 → ZMod 2)).mulVecLin =
      quantumReedMuller_1_1_4.twoBlock.toStabCode.codeSpace :=
  quantumReedMuller_1_1_4.map_codeSpace_transversalCNOT

/-- Transversal Hadamard `H^⊗16` preserves the stabilizer of the `[[16, 6, 4]]` hypercube code. -/
theorem mapAut_transversalH :
    quantumReedMuller_1_1_4.toStabCode.mapAut (PauliAut.transversalH (Fin 4 → ZMod 2)) =
      quantumReedMuller_1_1_4.toStabCode :=
  isSelfDual_quantumReedMuller_1_1_4.mapAut_transversalH

/-- Transversal Hadamard `H^⊗16` preserves the code space of the `[[16, 6, 4]]` hypercube code. -/
theorem map_codeSpace_transversalH :
    quantumReedMuller_1_1_4.toStabCode.codeSpace.map
        (Clifford.transversalH (Fin 4 → ZMod 2)).mulVecLin =
      quantumReedMuller_1_1_4.toStabCode.codeSpace :=
  isSelfDual_quantumReedMuller_1_1_4.map_codeSpace_transversalH

/-- Transversal phase gate `S^⊗16` preserves the stabilizer of the `[[16, 6, 4]]` hypercube code. -/
theorem mapAut_transversalS :
    quantumReedMuller_1_1_4.toStabCode.mapAut (PauliAut.transversalS (Fin 4 → ZMod 2)) =
      quantumReedMuller_1_1_4.toStabCode :=
  isSelfDual_quantumReedMuller_1_1_4.mapAut_transversalS isDoublyEven_quantumReedMuller_1_1_4

/-- Transversal phase gate `S^⊗16` preserves the code space of the `[[16, 6, 4]]` hypercube code. -/
theorem map_codeSpace_transversalS :
    quantumReedMuller_1_1_4.toStabCode.codeSpace.map
        (Clifford.transversalS (Fin 4 → ZMod 2)).mulVecLin =
      quantumReedMuller_1_1_4.toStabCode.codeSpace :=
  isSelfDual_quantumReedMuller_1_1_4.map_codeSpace_transversalS isDoublyEven_quantumReedMuller_1_1_4

end QRM1664

/-! ### Part 3: Surface code and toric code — transversal `CNOT` -/

/-- Transversal `CNOT` preserves the two-block stabilizer of the unrotated surface code
`surfaceCode m` of distance `m + 1`. -/
theorem surfaceCode_mapAut_transversalCNOT (m : ℕ) :
    (surfaceCode m).twoBlock.toStabCode.mapAut
        (PauliAut.transversalCNOT ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m))) =
      (surfaceCode m).twoBlock.toStabCode :=
  (surfaceCode m).mapAut_transversalCNOT

/-- Transversal `CNOT` preserves the two-block code space of the unrotated surface code
`surfaceCode m` of distance `m + 1`. -/
theorem surfaceCode_map_codeSpace_transversalCNOT (m : ℕ) :
    (surfaceCode m).twoBlock.toStabCode.codeSpace.map
        (Clifford.transversalCNOT ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m))).mulVecLin =
      (surfaceCode m).twoBlock.toStabCode.codeSpace :=
  (surfaceCode m).map_codeSpace_transversalCNOT

/-- Transversal `CNOT` preserves the two-block stabilizer of the Kitaev toric code
`toricCode L hL` (`L ≥ 2`). -/
theorem toricCode_mapAut_transversalCNOT (L : ℕ) (hL : 2 ≤ L) :
    (toricCode L hL).twoBlock.toStabCode.mapAut
        (PauliAut.transversalCNOT ((Fin L × Fin L) ⊕ (Fin L × Fin L))) =
      (toricCode L hL).twoBlock.toStabCode :=
  (toricCode L hL).mapAut_transversalCNOT

/-- Transversal `CNOT` preserves the two-block code space of the Kitaev toric code
`toricCode L hL` (`L ≥ 2`). -/
theorem toricCode_map_codeSpace_transversalCNOT (L : ℕ) (hL : 2 ≤ L) :
    (toricCode L hL).twoBlock.toStabCode.codeSpace.map
        (Clifford.transversalCNOT ((Fin L × Fin L) ⊕ (Fin L × Fin L))).mulVecLin =
      (toricCode L hL).twoBlock.toStabCode.codeSpace :=
  (toricCode L hL).map_codeSpace_transversalCNOT

/-! ### Part 4: Punctured QRM `[[15, 1, 3]]` (`QRM15`) — transversal `CNOT` and non-Clifford `T` -/

namespace QRM15

/-- Transversal `CNOT` preserves the two-block stabilizer of the `[[15, 1, 3]]` code `QRM15`. -/
theorem mapAut_transversalCNOT :
    QRM15.twoBlock.toStabCode.mapAut
        (PauliAut.transversalCNOT {x : Fin 4 → ZMod 2 // x ≠ 0}) =
      QRM15.twoBlock.toStabCode :=
  CSSCode.mapAut_transversalCNOT QRM15

/-- Transversal `CNOT` preserves the two-block code space of the `[[15, 1, 3]]` code `QRM15`. -/
theorem map_codeSpace_transversalCNOT :
    QRM15.twoBlock.toStabCode.codeSpace.map
        (Clifford.transversalCNOT {x : Fin 4 → ZMod 2 // x ≠ 0}).mulVecLin =
      QRM15.twoBlock.toStabCode.codeSpace :=
  CSSCode.map_codeSpace_transversalCNOT QRM15

/-- Transversal `T = R_{π/8}` acts on the logical `|0̄⟩` coset state of `QRM15` by the exact
eigenphase `e^{-15 i π / 8}`. -/
theorem transversalT_mulVec_cosetState_zero :
    Clifford.transversalT {x : Fin 4 → ZMod 2 // x ≠ 0} *ᵥ QRM15.cosetState 0 =
      Complex.exp (-(15 : ℂ) * (Real.pi / 8) * Complex.I) • QRM15.cosetState 0 := by
  have h := CSSCode.transversalT_mulVec_cosetState_zero QRM15 QRM15.hammingNorm_mod_eight
  simpa [QRM15.card] using h

/-- Transversal `T = R_{π/8}` acts on the logical `|1̄⟩` coset state of `QRM15` by the eigenphase
`e^{-15 i π / 8} e^{-i π / 4}`, imparting relative phase `e^{-i π / 4}` with respect to `|0̄⟩`
(logical `T†`). -/
theorem transversalT_mulVec_cosetState_one :
    Clifford.transversalT {x : Fin 4 → ZMod 2 // x ≠ 0} *ᵥ QRM15.cosetState 1 =
      (Complex.exp (-(15 : ℂ) * (Real.pi / 8) * Complex.I) *
        Complex.exp (-(Real.pi / 4) * Complex.I)) • QRM15.cosetState 1 := by
  have h := CSSCode.transversalT_mulVec_cosetState_of_mod_eight_eq_seven QRM15 1
    QRM15.hammingNorm_one_add_mod_eight
  simpa [QRM15.card] using h

/-- Transversal non-Clifford `T = R_{π/8}` preserves the code space of `QRM15` (Gottesman,
Chapter 13; Bravyi–Kitaev 2005). -/
theorem map_codeSpace_transversalT :
    QRM15.toStabCode.codeSpace.map
        (Clifford.transversalT {x : Fin 4 → ZMod 2 // x ≠ 0}).mulVecLin =
      QRM15.toStabCode.codeSpace :=
  CSSCode.map_codeSpace_transversalT_of_numLogical_eq_one QRM15 1
    QRM15.numLogical_eq QRM15.one_mem_dual_C_Z
    QRM15.hammingNorm_mod_eight QRM15.hammingNorm_one_add_mod_eight

/-! ### Part 5: 15-to-1 Bravyi–Kitaev magic-state distillation error suppression on `QRM15` -/

/-- Every `Z`-stabilizer codeword in `QRM15.C_Z` has even Hamming weight. -/
theorem even_hammingNorm_C_Z {z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2} (hz : z ∈ QRM15.C_Z) :
    Even (hammingNorm z) :=
  even_iff_two_dvd.2 (two_dvd_hammingNorm_C_Z z hz)

/-- Every undetected logical `Z` error `z ∈ QRM15.C_X.dual \ QRM15.C_Z` has odd Hamming weight. -/
theorem odd_hammingNorm_logicalZ {z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2}
    (hz : z ∈ QRM15.C_X.dual) (hz' : z ∉ QRM15.C_Z) :
    Odd (hammingNorm z) := by
  rw [dual_C_X_eq_puncturedReedMuller_two, mem_puncturedReedMuller_iff_mem_even_or_one_add] at hz
  rcases hz with h | ⟨w, hw, rfl⟩
  · exact absurd h hz'
  · have hsum := hammingNorm_one_add_add_hammingNorm w
    rw [card] at hsum
    obtain ⟨k, hk⟩ := two_dvd_hammingNorm_C_Z w hw
    exact ⟨7 - k, by omega⟩

/-- Every undetected logical `Z` error `z ∈ QRM15.C_X.dual \ QRM15.C_Z` has Hamming weight at
least `3`. -/
theorem three_le_hammingNorm_logicalZ {z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2}
    (hz : z ∈ QRM15.C_X.dual) (hz' : z ∉ QRM15.C_Z) :
    3 ≤ hammingNorm z := by
  by_contra hlt
  push Not at hlt
  have hge : (3 : ℕ∞) ≤ QRM15.zDistance := by rw [zDistance_eq]
  exact hz' ((CSSCode.le_zDistance_iff.1 hge) z hz hlt)

open Classical in
/-- No word of Hamming weight strictly less than `3` lies in `QRM15.C_X.dual \ QRM15.C_Z`. -/
theorem card_logicalZ_weight_lt_three :
    #{z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 |
      z ∈ QRM15.C_X.dual ∧ z ∉ QRM15.C_Z ∧ hammingNorm z < 3} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro z _ ⟨hz, hz', hlt⟩
  have h3 := three_le_hammingNorm_logicalZ hz hz'
  omega

/-- The binary indicator vector of a set of faulty qubits `Φ` in `QRM15`. -/
def faultVec (Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}) :
    {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 :=
  fun q => if q ∈ Φ then 1 else 0

/-- The empty fault set corresponds to the zero error vector. -/
@[simp] theorem faultVec_empty :
    faultVec (∅ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}) = 0 := by
  ext q
  simp [faultVec]

/-- The Hamming weight of `faultVec Φ` equals the cardinality `#Φ`. -/
@[simp] theorem hammingNorm_faultVec (Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}) :
    hammingNorm (faultVec Φ) = #Φ := by
  rw [hammingNorm]
  have h : (univ.filter fun q : {x : Fin 4 → ZMod 2 // x ≠ 0} => faultVec Φ q ≠ 0) = Φ := by
    ext q
    simp [faultVec]
  rw [h]

/-- Equivalence between fault sets `Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}` and binary error
vectors `{x : Fin 4 → ZMod 2 // x ≠ 0} → F2`. -/
def faultVecEquiv :
    Finset {x : Fin 4 → ZMod 2 // x ≠ 0} ≃ ({x : Fin 4 → ZMod 2 // x ≠ 0} → F2) where
  toFun := faultVec
  invFun z := univ.filter fun q => z q ≠ 0
  left_inv Φ := by
    ext q
    simp [faultVec]
  right_inv z := by
    ext q
    simp only [faultVec, mem_filter, mem_univ, true_and]
    rcases F2.eq_zero_or_eq_one (z q) with h | h <;> simp [h]

/-- A `Z`-fault set `Φ` passes the `X`-stabilizer syndrome check of `QRM15` (`faultVec Φ ∈ C_X⊥`)
if and only if the nonzero coordinate labels in `Φ` sum to `0` in `Fin 4 → ZMod 2`. -/
theorem faultVec_mem_dual_C_X_iff (Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}) :
    faultVec Φ ∈ QRM15.C_X.dual ↔ ∑ q ∈ Φ, q.val = 0 := by
  rw [dual_C_X_eq_binaryHammingCode, binaryHammingCode, LinearCode.mem_ofCheck, funext_iff,
    funext_iff]
  refine forall_congr' fun i => ?_
  simp only [Matrix.mulVec, dotProduct, binaryHammingMatrix_apply, faultVec, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_apply, Pi.zero_apply]

private theorem add_eq_zero_iff_vec (u v : Fin 4 → ZMod 2) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    funext i
    exact CharTwo.add_eq_zero.1 (congrFun h i)
  · rintro rfl
    exact F2.vec_add_self u

private theorem add_ne_zero_of_ne {a b : {x : Fin 4 → ZMod 2 // x ≠ 0}} (hab : a ≠ b) :
    a.val + b.val ≠ 0 := by
  intro h0
  exact hab (Subtype.ext ((add_eq_zero_iff_vec a.val b.val).1 h0))

private theorem card_sum_zero_triples :
    #{Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0} | ∑ q ∈ Φ, q.val = 0 ∧ #Φ = 3} = 35 := by
  set Q := {x : Fin 4 → ZMod 2 // x ≠ 0}
  set T : Finset (Finset Q) := univ.filter fun Φ : Finset Q => ∑ q ∈ Φ, q.val = 0 ∧ #Φ = 3
  set P : Finset (Q × Q) := (univ : Finset Q).offDiag
  let pairTriple : Q × Q → Finset Q := fun p =>
    if h : p.1 ≠ p.2 then {p.1, p.2, ⟨p.1.val + p.2.val, add_ne_zero_of_ne h⟩} else ∅
  have hpt : ∀ {a b : Q} (h : a ≠ b),
      pairTriple (a, b) = {a, b, ⟨a.val + b.val, add_ne_zero_of_ne h⟩} :=
    fun h => dite_eq_left h
  have hmaps : ∀ p ∈ P, pairTriple p ∈ T := by
    rintro ⟨a, b⟩ hp
    have hab : a ≠ b := (Finset.mem_offDiag.1 hp).2.2
    let c : Q := ⟨a.val + b.val, add_ne_zero_of_ne hab⟩
    have hac : a ≠ c := by
      intro h
      have h1 : a.val = a.val + b.val := congrArg Subtype.val h
      have hb0 : b.val = 0 := by
        have := congrArg (a.val + ·) h1
        simpa [← add_assoc, F2.vec_add_self] using this.symm
      exact b.property hb0
    have hbc : b ≠ c := by
      intro h
      have h1 : b.val = a.val + b.val := congrArg Subtype.val h
      have ha0 : a.val = 0 := by
        have := congrArg (· + b.val) h1
        simpa [add_assoc, F2.vec_add_self] using this.symm
      exact a.property ha0
    have hcard3 : #({a, b, c} : Finset Q) = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc]
      · simp [hab, hac]
    have hsum0 : ∑ q ∈ ({a, b, c} : Finset Q), q.val = 0 := by
      rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
        Finset.sum_singleton]
      change a.val + (b.val + (a.val + b.val)) = 0
      rw [← add_assoc, F2.vec_add_self]
    simp only [T, mem_filter, mem_univ, true_and, hpt hab]
    exact ⟨hsum0, hcard3⟩
  have hfiber : ∀ Φ ∈ T, #{p ∈ P | pairTriple p = Φ} = 6 := by
    intro Φ hΦ
    obtain ⟨hsum, hcard⟩ := (mem_filter.1 hΦ).2
    have hfilt : P.filter (fun p => pairTriple p = Φ) = Φ.offDiag := by
      ext ⟨a, b⟩
      simp only [mem_filter, Finset.mem_offDiag, mem_univ, true_and, P]
      constructor
      · rintro ⟨hab, heq⟩
        rw [hpt hab] at heq
        refine ⟨?_, ?_, hab⟩
        · rw [← heq]; simp
        · rw [← heq]; simp
      · rintro ⟨ha, hb, hab⟩
        refine ⟨hab, ?_⟩
        rw [hpt hab]
        have hb' : b ∈ Φ.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
        have hcard1 : #((Φ.erase a).erase b) = 1 := by
          rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hcard]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hcard1
        have hca : c ≠ a := by
          have hc_mem : c ∈ (Φ.erase a).erase b := by rw [hc]; exact mem_singleton_self c
          exact (Finset.mem_erase.1 (Finset.mem_erase.1 hc_mem).2).1
        have hcb : c ≠ b := by
          have hc_mem : c ∈ (Φ.erase a).erase b := by rw [hc]; exact mem_singleton_self c
          exact (Finset.mem_erase.1 hc_mem).1
        have hΦeq : Φ = {a, b, c} := by
          rw [← Finset.insert_erase ha, ← Finset.insert_erase hb', hc]
        have hsum3 : a.val + (b.val + c.val) = 0 := by
          rw [hΦeq, Finset.sum_insert (by simp [hab, hca.symm]),
            Finset.sum_insert (by simp [hcb.symm]), Finset.sum_singleton] at hsum
          exact hsum
        have hc_eq : c = ⟨a.val + b.val, add_ne_zero_of_ne hab⟩ := by
          apply Subtype.ext
          have h1 : (a.val + b.val) + c.val = 0 := by rwa [add_assoc]
          exact ((add_eq_zero_iff_vec (a.val + b.val) c.val).1 h1).symm
        rw [hΦeq, hc_eq]
    rw [hfilt, Finset.offDiag_card, hcard]
  have hcount : #P = ∑ Φ ∈ T, #{p ∈ P | pairTriple p = Φ} :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hP : #P = 210 := by
    rw [Finset.offDiag_card, Finset.card_univ, card]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hP] at hcount
  omega

open Classical in
/-- **Exact weight-3 logical `Z` error count of `QRM15`** (Gottesman, Chapter 13; Bravyi–Kitaev
2005): there are exactly `35 = (15 · 14) / 6` weight-3 logical `Z` operators in
`QRM15.C_X.dual \ QRM15.C_Z` (corresponding to the `35` two-dimensional subspaces of `𝔽₂⁴`). -/
theorem card_logicalZ_weight_three :
    #{z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 |
      z ∈ QRM15.C_X.dual ∧ z ∉ QRM15.C_Z ∧ hammingNorm z = 3} = 35 := by
  have hbij :
      #{Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0} | ∑ q ∈ Φ, q.val = 0 ∧ #Φ = 3} =
      #{z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 |
        z ∈ QRM15.C_X.dual ∧ z ∉ QRM15.C_Z ∧ hammingNorm z = 3} := by
    refine Finset.card_equiv faultVecEquiv fun Φ => ?_
    simp only [mem_filter, mem_univ, true_and, faultVecEquiv, Equiv.coe_fn_mk,
      faultVec_mem_dual_C_X_iff, hammingNorm_faultVec]
    constructor
    · rintro ⟨hsum, hcard⟩
      refine ⟨hsum, fun hmem => ?_, hcard⟩
      have heven := even_hammingNorm_C_Z hmem
      rw [hammingNorm_faultVec, hcard] at heven
      exact absurd heven (by decide)
    · rintro ⟨hsum, _, hcard⟩
      exact ⟨hsum, hcard⟩
  rw [← hbij, card_sum_zero_triples]

open Classical in
/-- The post-selection acceptance probability of 15-to-1 Bravyi–Kitaev magic-state distillation on
`QRM15` under independent per-qubit `Z` error probability `p`: the sum of `faultWeight` over all
fault paths `Φ` with trivial `X`-syndrome (`faultVec Φ ∈ QRM15.C_X.dual`). -/
noncomputable def acceptProb (p : ℝ) : ℝ :=
  ∑ Φ with faultVec Φ ∈ QRM15.C_X.dual, faultWeight (fun _ => p) Φ

open Classical in
/-- The unnormalized probability of an undetected logical `Z` error in 15-to-1 Bravyi–Kitaev
magic-state distillation on `QRM15` under independent per-qubit `Z` error probability `p`: the sum
of `faultWeight` over all accepted fault paths `Φ` that act nontrivially on the encoded qubit
(`faultVec Φ ∈ QRM15.C_X.dual ∧ faultVec Φ ∉ QRM15.C_Z`). -/
noncomputable def logicalZErrProb (p : ℝ) : ℝ :=
  ∑ Φ with faultVec Φ ∈ QRM15.C_X.dual ∧ faultVec Φ ∉ QRM15.C_Z, faultWeight (fun _ => p) Φ

/-- Under homogeneous independent noise of rate `p`, the probability of a fault path `Φ` on the
`15` qubits of `QRM15` is `p ^ #Φ * (1 - p) ^ (15 - #Φ)`. -/
theorem faultWeight_const (p : ℝ) (Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}) :
    faultWeight (fun _ => p) Φ = p ^ #Φ * (1 - p) ^ (15 - #Φ) := by
  rw [faultWeight, Finset.prod_const, Finset.prod_const, Finset.card_compl, card]

/-- The post-selection acceptance probability on `QRM15` is at least the zero-fault probability
`(1 - p) ^ 15`. -/
theorem acceptProb_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ 15 ≤ acceptProb p := by
  unfold acceptProb
  have h0 : (1 - p) ^ 15 =
      faultWeight (fun _ => p) (∅ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0}) := by
    rw [faultWeight_const]
    simp
  rw [h0]
  exact Finset.single_le_sum
    (fun Φ _ => faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) Φ)
    (by simp [faultVec_empty])

open Classical in
/-- Exact leading-order decomposition of the logical `Z` error probability of 15-to-1 distillation
on `QRM15`: the `35` weight-3 logical `Z` operators contribute `35 p^3 (1 - p)^12`, and because
every logical `Z` error has odd Hamming weight `≥ 3`, all remaining terms have fault weight at
least `5` (Gottesman, Chapter 13; Bravyi–Kitaev 2005). -/
theorem logicalZErrProb_eq_leading_add (p : ℝ) :
    logicalZErrProb p =
      35 * p ^ 3 * (1 - p) ^ 12 +
        ∑ Φ with faultVec Φ ∈ QRM15.C_X.dual ∧ faultVec Φ ∉ QRM15.C_Z ∧ 5 ≤ #Φ,
          faultWeight (fun _ => p) Φ := by
  unfold logicalZErrProb
  let S := univ.filter fun Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0} =>
    faultVec Φ ∈ QRM15.C_X.dual ∧ faultVec Φ ∉ QRM15.C_Z
  let S₃ := univ.filter fun Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0} =>
    faultVec Φ ∈ QRM15.C_X.dual ∧ faultVec Φ ∉ QRM15.C_Z ∧ #Φ = 3
  let S₅ := univ.filter fun Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0} =>
    faultVec Φ ∈ QRM15.C_X.dual ∧ faultVec Φ ∉ QRM15.C_Z ∧ 5 ≤ #Φ
  have hdisj : Disjoint S₃ S₅ := by
    rw [Finset.disjoint_left]
    intro Φ h3 h5
    have hc3 : #Φ = 3 := (mem_filter.1 h3).2.2.2
    have hc5 : 5 ≤ #Φ := (mem_filter.1 h5).2.2.2
    omega
  have hunion : S = S₃ ∪ S₅ := by
    ext Φ
    simp only [S, S₃, S₅, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have hge3 : 3 ≤ #Φ := by
        simpa [hammingNorm_faultVec] using three_le_hammingNorm_logicalZ h1 h2
      have hodd : Odd #Φ := by
        simpa [hammingNorm_faultVec] using odd_hammingNorm_logicalZ h1 h2
      obtain ⟨k, hk⟩ := hodd
      by_cases h3 : #Φ = 3
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  change ∑ Φ ∈ S, faultWeight (fun _ => p) Φ =
    35 * p ^ 3 * (1 - p) ^ 12 + ∑ Φ ∈ S₅, faultWeight (fun _ => p) Φ
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  have hterm : ∀ Φ ∈ S₃, faultWeight (fun _ => p) Φ = p ^ 3 * (1 - p) ^ 12 := by
    intro Φ hΦ
    have hc3 : #Φ = 3 := (mem_filter.1 hΦ).2.2.2
    rw [faultWeight_const, hc3]
  have hcard3 : #S₃ = 35 := by
    have hbij : #S₃ = #{z : {x : Fin 4 → ZMod 2 // x ≠ 0} → F2 |
        z ∈ QRM15.C_X.dual ∧ z ∉ QRM15.C_Z ∧ hammingNorm z = 3} := by
      refine Finset.card_equiv faultVecEquiv fun Φ => ?_
      simp only [S₃, mem_filter, mem_univ, true_and, faultVecEquiv, Equiv.coe_fn_mk,
        hammingNorm_faultVec]
    rw [hbij, card_logicalZ_weight_three]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard3, nsmul_eq_mul]
  push_cast
  ring

/-- Upper bound on the logical `Z` error probability of 15-to-1 distillation on `QRM15`:
`logicalZErrProb p ≤ 35 p^3 + 2^15 p^5` for all `0 ≤ p ≤ 1`. -/
theorem logicalZErrProb_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    logicalZErrProb p ≤ 35 * p ^ 3 + 2 ^ 15 * p ^ 5 := by
  classical
  rw [logicalZErrProb_eq_leading_add p]
  refine add_le_add ?_ ?_
  · have hpow : (1 - p) ^ 12 ≤ 1 := pow_le_one₀ (sub_nonneg.2 hp1) (by linarith)
    have hnonneg : 0 ≤ 35 * p ^ 3 := by positivity
    nlinarith
  · let S₅ := univ.filter fun Φ : Finset {x : Fin 4 → ZMod 2 // x ≠ 0} =>
      faultVec Φ ∈ QRM15.C_X.dual ∧ faultVec Φ ∉ QRM15.C_Z ∧ 5 ≤ #Φ
    have hle_sum :
        ∑ Φ ∈ S₅, faultWeight (fun _ => p) Φ ≤ ∑ _Φ ∈ S₅, p ^ 5 := by
      refine Finset.sum_le_sum fun Φ hΦ => ?_
      have h5 : 5 ≤ #Φ := (mem_filter.1 hΦ).2.2.2
      rw [faultWeight_const]
      have hp5 : p ^ #Φ ≤ p ^ 5 := pow_le_pow_of_le_one hp0 hp1 h5
      have h1p : (1 - p) ^ (15 - #Φ) ≤ 1 := pow_le_one₀ (sub_nonneg.2 hp1) (by linarith)
      have hnonneg1 : 0 ≤ p ^ #Φ := pow_nonneg hp0 _
      calc p ^ #Φ * (1 - p) ^ (15 - #Φ)
          ≤ p ^ #Φ * 1 := mul_le_mul_of_nonneg_left h1p hnonneg1
        _ = p ^ #Φ := mul_one _
        _ ≤ p ^ 5 := hp5
    have hcard : (#S₅ : ℝ) ≤ 2 ^ 15 := by
      have hnat : #S₅ ≤ 2 ^ 15 := by
        calc #S₅ ≤ #(univ : Finset (Finset {x : Fin 4 → ZMod 2 // x ≠ 0})) :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = 2 ^ Fintype.card {x : Fin 4 → ZMod 2 // x ≠ 0} := by
              rw [Finset.card_univ, Fintype.card_finset]
          _ = 2 ^ 15 := by rw [card]
      exact_mod_cast hnat
    have hsum_const : ∑ _Φ ∈ S₅, p ^ 5 = (#S₅ : ℝ) * p ^ 5 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ Φ ∈ S₅, faultWeight (fun _ => p) Φ
        ≤ (#S₅ : ℝ) * p ^ 5 := hle_sum.trans_eq hsum_const
      _ ≤ 2 ^ 15 * p ^ 5 := mul_le_mul_of_nonneg_right hcard (pow_nonneg hp0 5)

private theorem one_sub_mul_le_one_sub_pow {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hmul : (1 - (n : ℝ) * p) * (1 - p) ≤ (1 - p) ^ n * (1 - p) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (n : ℝ) * p ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg p)
    push_cast
    nlinarith

/-- **Strict magic-state error suppression of 15-to-1 distillation on `QRM15`** (Gottesman,
Chapter 13; Bravyi–Kitaev 2005; Bluvstein et al. 2025): for every input `Z` error rate
`0 < p ≤ 1 / 100`, the post-selected logical `Z` error rate `logicalZErrProb p / acceptProb p` is
strictly smaller than `p`. -/
theorem distillation_improves {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 100) :
    logicalZErrProb p / acceptProb p < p := by
  have hp0' : 0 ≤ p := hp0.le
  have hp1 : p ≤ 1 := by linarith
  have hbern : 1 - 15 * p ≤ (1 - p) ^ 15 := by
    simpa using one_sub_mul_le_one_sub_pow hp1 15
  have hacc : (17 : ℝ) / 20 ≤ acceptProb p := by
    calc (17 : ℝ) / 20 ≤ 1 - 15 * p := by linarith
      _ ≤ (1 - p) ^ 15 := hbern
      _ ≤ acceptProb p := acceptProb_ge hp0' hp1
  have hacc_pos : 0 < acceptProb p := by linarith
  rw [div_lt_iff₀ hacc_pos]
  have hp2 : p ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
  have hp4 : p ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by
    have hsq : (p ^ 2) ^ 2 ≤ ((1 / 100 : ℝ) ^ 2) ^ 2 := by nlinarith
    linarith
  have hpoly : 35 * p ^ 2 + 2 ^ 15 * p ^ 4 < acceptProb p := by
    have hnum : (35 : ℝ) * (1 / 100) ^ 2 + 2 ^ 15 * (1 / 100) ^ 4 < 17 / 20 := by norm_num
    linarith
  have hmul : p * (35 * p ^ 2 + 2 ^ 15 * p ^ 4) < p * acceptProb p :=
    mul_lt_mul_of_pos_left hpoly hp0
  have hle : logicalZErrProb p ≤ p * (35 * p ^ 2 + 2 ^ 15 * p ^ 4) := by
    calc logicalZErrProb p ≤ 35 * p ^ 3 + 2 ^ 15 * p ^ 5 := logicalZErrProb_le hp0' hp1
      _ = p * (35 * p ^ 2 + 2 ^ 15 * p ^ 4) := by ring
  exact lt_of_le_of_lt hle hmul

end QRM15
