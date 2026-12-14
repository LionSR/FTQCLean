/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Circuit
import FTQCLean.Codes.Classical.Hamming743
import FTQCLean.Codes.Classical.HammingGF4
import FTQCLean.Stabilizer.Bounds
import FTQCLean.Stabilizer.CSS
import FTQCLean.Stabilizer.Equivalence
import FTQCLean.Stabilizer.GF4
import FTQCLean.Stabilizer.Hilbert.Detection
import FTQCLean.Stabilizer.Logical

/-!
# Canonical small quantum codes

The four canonical small stabilizer codes of Gottesman's Chapters 1, 3, and 5 and neutral-atom
fault-tolerant quantum computing experiments (Bluvstein et al., 2023, 2025), with all parameters,
degeneracy properties, logical operators, and bound-saturation facts certified:

1. **`Code422`** (`[[4, 2, 2]]`): the four-qubit error-detecting self-dual doubly-even CSS code
   with `C_X = C_Z = span {1111}`, saturating the quantum Singleton bound (`2 + 2*(2 - 1) = 4`).
2. **`Steane713`** (`[[7, 1, 3]]`): Steane's seven-qubit self-dual doubly-even nondegenerate CSS
   code, constructed via `CSSCode.ofWeaklySelfDual Hamming743.code.dual`, with transversal
   weight-7 logical operators (`ofX 1`, `ofZ 1`) and minimum-weight (weight-3) representatives
   from `Hamming743.lightWord`.
3. **`Shor913`** (`[[9, 1, 3]]`): Shor's nine-qubit degenerate CSS code on `Fin 3 × Fin 3` with
   six weight-2 `Z` checks and two weight-6 `X` checks, certifying both `IsDegenerateFor 1` and
   `IsDegenerate`.
4. **`FiveQubit513`** (`[[5, 1, 3]]`): the five-qubit perfect nondegenerate stabilizer code, given
   both through the `GF(4)` Hamming construction `StabCode.ofLinearGF4` on
   `HammingGF4.code.hermitianDual GF4.conj` (`FiveQubit513.ofGF4`) and through the explicit cyclic
   generators `XZZXI, IXZZX, XIXZZ, ZXIXZ` (`FiveQubit513.cyclic`, matching
   `CliffordCircuit.fiveQubitEncoder`), together with an explicit single-qubit Clifford + swap
   equivalence between the two presentations and proofs that both saturate the quantum Hamming and
   quantum Singleton bounds.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 1.2 (Shor code), Section 3.3 (five-qubit code, Shor code degeneracy, pp. 47–52),
Section 5.1 (Steane code, pp. 77–79), Section 5.2.4 (five-qubit code from `GF(4)` Hamming code,
pp. 83–84), Section 6.4.1 (five-qubit encoder, pp. 105–107), and Sections 7.2–7.3 (quantum
Hamming and Singleton bounds, pp. 111–112).

## Main definitions

* `Code422.css`, `Code422.code`, `Code422.logicalFrame`: the `[[4, 2, 2]]` CSS code.
* `Steane713.css`, `Steane713.code`, `Steane713.logicalFrame`, `Steane713.lightLogicalFrame`:
  the `[[7, 1, 3]]` Steane code.
* `Shor913.css`, `Shor913.code`, `Shor913.logicalFrame`: the `[[9, 1, 3]]` Shor code.
* `FiveQubit513.ofGF4`, `FiveQubit513.cyclic`, `FiveQubit513.cyclicLogicalFrame`: the
  `[[5, 1, 3]]` code via `GF(4)` and via cyclic generators.

## Main statements

* `Code422.rank_code`, `Code422.numLogical_code`, `Code422.xDistance_eq`, `Code422.zDistance_eq`,
  `Code422.distance_code`, `Code422.isSelfDual`, `Code422.isDoublyEven`,
  `Code422.singleton_bound_eq`.
* `Steane713.rank_code`, `Steane713.numLogical_code`, `Steane713.xDistance_eq`,
  `Steane713.zDistance_eq`, `Steane713.distance_code`, `Steane713.not_isDegenerate`,
  `Steane713.not_isDegenerateFor_one`, `Steane713.isSelfDual`, `Steane713.isDoublyEven`.
* `Shor913.rank_code`, `Shor913.numLogical_code`, `Shor913.xDistance_eq`, `Shor913.zDistance_eq`,
  `Shor913.distance_code`, `Shor913.isDegenerate`, `Shor913.isDegenerateFor_one`.
* `FiveQubit513.rank_ofGF4`, `FiveQubit513.numLogical_ofGF4`, `FiveQubit513.distance_ofGF4`,
  `FiveQubit513.isEquivalent_ofGF4_cyclic`, `FiveQubit513.hat_map_equivalenceAut` (the two
  presentations have the same stabilizer up to local Cliffords and signs),
  `FiveQubit513.hat_ofGF4_ne_hat_cyclic` (but differ as stabilizers), `FiveQubit513.rank_cyclic`,
  `FiveQubit513.numLogical_cyclic`, `FiveQubit513.distance_cyclic`,
  `FiveQubit513.not_isDegenerateFor_one_cyclic`, `FiveQubit513.hamming_bound_cyclic_eq`,
  `FiveQubit513.singleton_bound_cyclic_eq`.
-/

open Finset Matrix Module

/-! ### Auxiliary lemmas -/

private theorem hammingNorm_x_le_pauli_weight {ι : Type*} [Fintype ι] (P : Pauli ι) :
    hammingNorm P.x ≤ P.weight := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  exact GenPauli.mem_support.2 (Or.inl hi.2)

private theorem hammingNorm_z_le_pauli_weight {ι : Type*} [Fintype ι] (P : Pauli ι) :
    hammingNorm P.z ≤ P.weight := by
  refine Finset.card_le_card fun i hi => ?_
  rw [Finset.mem_filter] at hi
  exact GenPauli.mem_support.2 (Or.inr hi.2)

private theorem weight_ofX {ι : Type*} [Fintype ι] (x : ι → F2) :
    (Pauli.ofX x : Pauli ι).weight = hammingNorm x := by
  rw [GenPauli.weight_eq_card_support, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i => by simp)

private theorem weight_ofZ {ι : Type*} [Fintype ι] (z : ι → F2) :
    (Pauli.ofZ z : Pauli ι).weight = hammingNorm z := by
  rw [GenPauli.weight_eq_card_support, hammingNorm]
  exact congrArg Finset.card (Finset.ext fun i => by simp)

private theorem weight_hadamard {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) (P : Pauli ι) :
    (PauliAut.hadamard j P).weight = P.weight := by
  rw [GenPauli.weight_eq_card_support, GenPauli.weight_eq_card_support]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  rw [GenPauli.mem_support, GenPauli.mem_support]
  by_cases h : i = j
  · subst h
    simp [PauliAut.hadamard_apply, Pauli.hadamardFun, or_comm]
  · simp [PauliAut.hadamard_apply, Pauli.hadamardFun, h]

private theorem weight_phaseGate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (j : ι) (P : Pauli ι) : (PauliAut.phaseGate j P).weight = P.weight := by
  rw [GenPauli.weight_eq_card_support, GenPauli.weight_eq_card_support]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  rw [GenPauli.mem_support, GenPauli.mem_support]
  by_cases h : i = j
  · subst h
    simp only [PauliAut.phaseGate_apply, Pauli.phaseFun, Function.update_self]
    generalize P.x i = a
    generalize P.z i = b
    revert a b
    decide
  · simp [PauliAut.phaseGate_apply, Pauli.phaseFun, h]

private theorem weight_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) (P : Pauli ι) :
    (PauliAut.swap a b P).weight = P.weight := by
  simpa [PauliAut.swap] using GenPauli.weight_reindex (Equiv.swap a b) P

/-! ### The `[[4, 2, 2]]` error-detecting CSS code -/

namespace Code422

/-- The single check row `1111` generating both `C_X` and `C_Z` of the `[[4, 2, 2]]` code. -/
def checkMatrix : Matrix (Fin 1) (Fin 4) F2 :=
  !![1, 1, 1, 1]

/-- A right inverse of `checkMatrix`, certifying its rank `1`. -/
def checkRightInverse : Matrix (Fin 4) (Fin 1) F2 :=
  !![1; 0; 0; 0]

theorem checkMatrix_mul_checkRightInverse : checkMatrix * checkRightInverse = 1 := by
  decide

/-- The binary repetition code `span {1111}` of length 4. -/
def classicalCode : LinearCode F2 (Fin 4) :=
  LinearCode.ofGenerator checkMatrix

/-- The classical code of `Code422` is `span {1111}`. -/
theorem classicalCode_eq_span : classicalCode = Submodule.span F2 {(1 : Fin 4 → F2)} := by
  rw [classicalCode, LinearCode.ofGenerator]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    decide
  · rintro rfl
    exact ⟨0, by decide⟩

/-- The classical code `span {1111}` has dimension `1`. -/
theorem finrank_classicalCode : Module.finrank F2 classicalCode = 1 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one checkMatrix_mul_checkRightInverse).trans
    (Fintype.card_fin 1)

/-- Every codeword in `span {1111}` has Hamming weight divisible by `4`. -/
theorem four_dvd_hammingNorm_of_mem {x : Fin 4 → F2} (hx : x ∈ classicalCode) :
    4 ∣ hammingNorm x := by
  rw [classicalCode, LinearCode.mem_ofGenerator] at hx
  obtain ⟨c, rfl⟩ := hx
  revert c
  decide

/-- Every nonzero codeword in `span {1111}` has Hamming weight `4`. -/
theorem hammingNorm_eq_four_of_mem {x : Fin 4 → F2} (hx : x ∈ classicalCode) (hx0 : x ≠ 0) :
    hammingNorm x = 4 := by
  rw [classicalCode, LinearCode.mem_ofGenerator] at hx
  obtain ⟨c, rfl⟩ := hx
  revert c hx0
  decide

/-- The classical code `span {1111}` is weakly self-dual. -/
theorem isWeaklySelfDual_classicalCode : classicalCode.IsWeaklySelfDual :=
  CSSCode.isWeaklySelfDual_of_four_dvd_hammingNorm fun _ hx => four_dvd_hammingNorm_of_mem hx

/-- The `[[4, 2, 2]]` error-detecting CSS code with `C_X = C_Z = span {1111}`
(Gottesman, Section 5.1; Bluvstein et al., 2023). -/
def css : CSSCode (Fin 4) :=
  CSSCode.ofWeaklySelfDual classicalCode isWeaklySelfDual_classicalCode

/-- The stabilizer of the `[[4, 2, 2]]` code.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_4_2_2> -/
def code : StabCode (Fin 4) :=
  css.toStabCode

/-- The `[[4, 2, 2]]` code uses `4` physical qubits. -/
theorem card_index : Fintype.card (Fin 4) = 4 :=
  Fintype.card_fin 4

/-- The `[[4, 2, 2]]` CSS code is self-dual (`C_X = C_Z`). -/
theorem isSelfDual : css.IsSelfDual :=
  CSSCode.isSelfDual_ofWeaklySelfDual classicalCode isWeaklySelfDual_classicalCode

/-- The `[[4, 2, 2]]` CSS code is doubly even (`4 ∣ hammingNorm x` for all `x ∈ C_X`). -/
theorem isDoublyEven : css.IsDoublyEven :=
  fun _ hx => four_dvd_hammingNorm_of_mem hx

/-- The `[[4, 2, 2]]` code has stabilizer rank `2`. -/
theorem rank_code : code.rank = 2 := by
  rw [code, css.rank_toStabCode, css, CSSCode.ofWeaklySelfDual_C_X, CSSCode.ofWeaklySelfDual_C_Z,
    finrank_classicalCode]

/-- The `[[4, 2, 2]]` code encodes `2` logical qubits. -/
theorem numLogical_code : code.numLogical = 2 := by
  have h := CSSCode.numLogical_ofWeaklySelfDual_add classicalCode isWeaklySelfDual_classicalCode
  rw [finrank_classicalCode, Fintype.card_fin] at h
  change code.numLogical + 2 * 1 = 4 at h
  omega

/-- A weight-2 logical vector `1100` in `classicalCode.dual \ classicalCode`. -/
def logicalVec0 : Fin 4 → F2 := ![1, 1, 0, 0]

/-- A second weight-2 logical vector `1010` in `classicalCode.dual \ classicalCode`. -/
def logicalVec1 : Fin 4 → F2 := ![1, 0, 1, 0]

theorem logicalVec0_mem_dual : logicalVec0 ∈ classicalCode.dual := by
  rw [classicalCode, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem logicalVec1_mem_dual : logicalVec1 ∈ classicalCode.dual := by
  rw [classicalCode, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem logicalVec0_notMem : logicalVec0 ∉ classicalCode := by
  intro h
  have h4 := hammingNorm_eq_four_of_mem h (by decide)
  have h2 : hammingNorm logicalVec0 = 2 := by decide
  omega

theorem logicalVec1_notMem : logicalVec1 ∉ classicalCode := by
  intro h
  have h4 := hammingNorm_eq_four_of_mem h (by decide)
  have h2 : hammingNorm logicalVec1 = 2 := by decide
  omega

/-- The `X`-distance of the `[[4, 2, 2]]` code is `2`. -/
theorem xDistance_eq : css.xDistance = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le (fun x : {x : Fin 4 → F2 // x ∈ css.C_Z.dual ∧ x ∉ css.C_X} =>
      (hammingNorm x.val : ℕ∞)) ⟨logicalVec0, logicalVec0_mem_dual, logicalVec0_notMem⟩
    have h2 : hammingNorm logicalVec0 = 2 := by decide
    simpa [CSSCode.xDistance, h2] using hle
  · exact (CSSCode.le_xDistance_iff (d := 2)).2 fun x hx hw => by
      rw [css, CSSCode.ofWeaklySelfDual_C_Z, classicalCode, LinearCode.dual_ofGenerator,
        LinearCode.mem_ofCheck] at hx
      have hx0 : x = 0 := (by decide : ∀ y : Fin 4 → F2,
        checkMatrix *ᵥ y = 0 → hammingNorm y < 2 → y = 0) x hx hw
      rw [hx0]
      exact css.C_X.zero_mem

/-- The `Z`-distance of the `[[4, 2, 2]]` code is `2`. -/
theorem zDistance_eq : css.zDistance = 2 := by
  rw [← isSelfDual.xDistance_eq_zDistance, xDistance_eq]

/-- The quantum distance of the `[[4, 2, 2]]` code is `2`. -/
theorem distance_code : code.distance = 2 := by
  rw [code, isSelfDual.distance_toStabCode, xDistance_eq]

/-- The `[[4, 2, 2]]` code has distance at least `2` (it detects every single-qubit error). -/
theorem distGE_code : code.DistGE 2 :=
  StabCode.le_distance_iff.1 distance_code.ge

/-- Every nonidentity stabilizer element of `Code422` has weight `4`. -/
theorem weight_eq_four_of_mem {P : Pauli (Fin 4)} (hP : P ∈ code) (hP1 : P ≠ 1) :
    P.weight = 4 := by
  have hle : P.weight ≤ 4 := by
    simpa using P.weight_le_card
  have hge : 4 ≤ P.weight := by
    obtain ⟨hx, hz, hph⟩ := hP
    by_cases hx0 : P.x = 0
    · have hz0 : P.z ≠ 0 := fun h => hP1 (GenPauli.ext hx0 h hph)
      calc 4 = hammingNorm P.z := (hammingNorm_eq_four_of_mem hz hz0).symm
        _ ≤ P.weight := hammingNorm_z_le_pauli_weight P
    · calc 4 = hammingNorm P.x := (hammingNorm_eq_four_of_mem hx hx0).symm
        _ ≤ P.weight := hammingNorm_x_le_pauli_weight P
  omega

/-- The `[[4, 2, 2]]` code is nondegenerate. -/
theorem not_isDegenerate : ¬ code.IsDegenerate := by
  rintro ⟨P, hP, hP1, hlt⟩
  rw [distance_code, weight_eq_four_of_mem hP hP1] at hlt
  exact absurd (Nat.cast_lt.1 hlt) (by decide)

/-- The `[[4, 2, 2]]` code saturates the quantum Singleton bound `k + 2 (d - 1) = n`
(cf. `StabCode.singleton_bound`, Gottesman, Theorem 7.3, p. 112). -/
theorem singleton_bound_eq : code.numLogical + 2 * (2 - 1) = Fintype.card (Fin 4) := by
  have _ := StabCode.singleton_bound (S := code) (δ := 1) (by rw [numLogical_code]; omega)
    distGE_code
  rw [numLogical_code, Fintype.card_fin]

/-- Explicit logical `X` operators for the two encoded qubits of `Code422`:
`X̄₀ = X₀ X₁` and `X̄₁ = X₀ X₂`. -/
def logicalX : Fin 2 → Pauli (Fin 4)
  | 0 => Pauli.ofX logicalVec0
  | 1 => Pauli.ofX logicalVec1

/-- Explicit logical `Z` operators for the two encoded qubits of `Code422`:
`Z̄₀ = Z₀ Z₂` and `Z̄₁ = Z₀ Z₁`. -/
def logicalZ : Fin 2 → Pauli (Fin 4)
  | 0 => Pauli.ofZ logicalVec1
  | 1 => Pauli.ofZ logicalVec0

/-- An explicit logical frame for the `[[4, 2, 2]]` code. -/
def logicalFrame : code.LogicalFrame (Fin 2) where
  xbar := logicalX
  zbar := logicalZ
  isHermitian_xbar := by decide
  isHermitian_zbar := by decide
  xbar_mem j := by
    fin_cases j
    · exact CSSCode.ofX_mem_normalizer_toStabCode_iff.2 logicalVec0_mem_dual
    · exact CSSCode.ofX_mem_normalizer_toStabCode_iff.2 logicalVec1_mem_dual
  zbar_mem j := by
    fin_cases j
    · exact CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 logicalVec1_mem_dual
    · exact CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 logicalVec0_mem_dual
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, numLogical_code]

end Code422

/-! ### The Steane `[[7, 1, 3]]` code -/

namespace Steane713

/-- Every codeword in the dual of the `[7, 4, 3]` Hamming code has weight divisible by `4`. -/
theorem four_dvd_hammingNorm_of_mem_dual {x : Fin 7 → F2} (hx : x ∈ Hamming743.code.dual) :
    4 ∣ hammingNorm x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · rw [Hamming743.hammingNorm_eq_four_of_mem_dual hx hx0]

/-- The dual `[7, 3, 4]` Hamming code is weakly self-dual. -/
theorem isWeaklySelfDual_dual : Hamming743.code.dual.IsWeaklySelfDual :=
  CSSCode.isWeaklySelfDual_of_four_dvd_hammingNorm fun _ hx => four_dvd_hammingNorm_of_mem_dual hx

/-- The Steane `[[7, 1, 3]]` CSS code, built as `CSSCode.ofWeaklySelfDual Hamming743.code.dual`
(Gottesman, Section 5.1, pp. 77–79; Bluvstein et al., 2023). -/
def css : CSSCode (Fin 7) :=
  CSSCode.ofWeaklySelfDual Hamming743.code.dual isWeaklySelfDual_dual

/-- The stabilizer of the Steane `[[7, 1, 3]]` code.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/steane> -/
def code : StabCode (Fin 7) :=
  css.toStabCode

/-- The Steane `[[7, 1, 3]]` CSS code is self-dual (`C_X = C_Z`). -/
theorem isSelfDual : css.IsSelfDual :=
  CSSCode.isSelfDual_ofWeaklySelfDual Hamming743.code.dual isWeaklySelfDual_dual

/-- The Steane `[[7, 1, 3]]` CSS code is doubly even (`4 ∣ hammingNorm x` for all `x ∈ C_X`). -/
theorem isDoublyEven : css.IsDoublyEven :=
  fun _ hx => four_dvd_hammingNorm_of_mem_dual hx

/-- The Steane code has stabilizer rank `6`. -/
theorem rank_code : code.rank = 6 := by
  rw [code, css.rank_toStabCode, css, CSSCode.ofWeaklySelfDual_C_X, CSSCode.ofWeaklySelfDual_C_Z,
    Hamming743.hasParams_dual.finrank_eq]

/-- The Steane code encodes `1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 := by
  have h := CSSCode.numLogical_ofWeaklySelfDual_add Hamming743.code.dual isWeaklySelfDual_dual
  rw [Hamming743.hasParams_dual.finrank_eq, Fintype.card_fin] at h
  change code.numLogical + 2 * 3 = 7 at h
  omega

/-- The weight-3 Hamming codeword `0000111` lies outside `Hamming743.code.dual`. -/
theorem lightWord_notMem_dual : Hamming743.lightWord ∉ Hamming743.code.dual := by
  intro h
  have h4 := Hamming743.hammingNorm_eq_four_of_mem_dual h (by decide)
  have h3 : hammingNorm Hamming743.lightWord = 3 := by decide
  omega

/-- The `X`-distance of the Steane code is `3`. -/
theorem xDistance_eq : css.xDistance = 3 := by
  refine le_antisymm ?_ ?_
  · have hmem : Hamming743.lightWord ∈ css.C_Z.dual := by
      rw [css, CSSCode.ofWeaklySelfDual_C_Z, LinearCode.dual_dual]
      exact Hamming743.lightWord_mem
    have hle := iInf_le (fun x : {x : Fin 7 → F2 // x ∈ css.C_Z.dual ∧ x ∉ css.C_X} =>
      (hammingNorm x.val : ℕ∞)) ⟨Hamming743.lightWord, hmem, lightWord_notMem_dual⟩
    have h3 : hammingNorm Hamming743.lightWord = 3 := by decide
    simpa [CSSCode.xDistance, h3] using hle
  · have h := css.minDist_dual_le_xDistance
    simpa [css, LinearCode.dual_dual, Hamming743.minDist_code] using h

/-- The `Z`-distance of the Steane code is `3`. -/
theorem zDistance_eq : css.zDistance = 3 := by
  rw [← isSelfDual.xDistance_eq_zDistance, xDistance_eq]

/-- The quantum distance of the Steane code is `3`. -/
theorem distance_code : code.distance = 3 := by
  rw [code, isSelfDual.distance_toStabCode, xDistance_eq]

/-- The Steane code has distance at least `3` (it corrects every single-qubit error). -/
theorem distGE_code : code.DistGE 3 :=
  StabCode.le_distance_iff.1 distance_code.ge

/-- Every nonidentity stabilizer element of the Steane code has weight at least `4`. -/
theorem four_le_weight_of_mem {P : Pauli (Fin 7)} (hP : P ∈ code) (hP1 : P ≠ 1) :
    4 ≤ P.weight := by
  obtain ⟨hx, hz, hph⟩ := hP
  by_cases hx0 : P.x = 0
  · have hz0 : P.z ≠ 0 := fun h => hP1 (GenPauli.ext hx0 h hph)
    calc 4 = hammingNorm P.z := (Hamming743.hammingNorm_eq_four_of_mem_dual hz hz0).symm
      _ ≤ P.weight := hammingNorm_z_le_pauli_weight P
  · calc 4 = hammingNorm P.x := (Hamming743.hammingNorm_eq_four_of_mem_dual hx hx0).symm
      _ ≤ P.weight := hammingNorm_x_le_pauli_weight P

/-- The Steane code is nondegenerate. -/
theorem not_isDegenerate : ¬ code.IsDegenerate := by
  rintro ⟨P, hP, hP1, hlt⟩
  rw [distance_code] at hlt
  have h4 := four_le_weight_of_mem hP hP1
  have hlt' : P.weight < 3 := Nat.cast_lt.1 hlt
  omega

/-- The Steane code is nondegenerate for single-qubit errors. -/
theorem not_isDegenerateFor_one : ¬ code.IsDegenerateFor 1 := by
  rintro ⟨P, hP, hP1, hw⟩
  have h4 := four_le_weight_of_mem hP hP1
  omega

/-! #### Explicit logical operators for the Steane code -/

/-- The all-ones word `1111111` belongs to the `[7, 4, 3]` Hamming code. -/
theorem ones_mem_hamming : (1 : Fin 7 → F2) ∈ Hamming743.code := by
  rw [Hamming743.code, LinearCode.mem_ofCheck]
  decide

/-- The all-ones word `1111111` does not belong to the dual `[7, 3, 4]` code. -/
theorem ones_notMem_dual : (1 : Fin 7 → F2) ∉ Hamming743.code.dual := by
  intro h
  have h4 := Hamming743.hammingNorm_eq_four_of_mem_dual h (by decide)
  have h7 : hammingNorm (1 : Fin 7 → F2) = 7 := by decide
  omega

/-- The transversal logical `X` operator `X̄ = X^⊗7` of the Steane code. -/
def logicalX : Pauli (Fin 7) := Pauli.ofX 1

/-- The transversal logical `Z` operator `Z̄ = Z^⊗7` of the Steane code. -/
def logicalZ : Pauli (Fin 7) := Pauli.ofZ 1

theorem logicalX_mem_normalizer : logicalX ∈ code.normalizer := by
  rw [logicalX, code, CSSCode.ofX_mem_normalizer_toStabCode_iff, css, CSSCode.ofWeaklySelfDual_C_Z,
    LinearCode.dual_dual]
  exact ones_mem_hamming

theorem logicalZ_mem_normalizer : logicalZ ∈ code.normalizer := by
  rw [logicalZ, code, CSSCode.ofZ_mem_normalizer_toStabCode_iff, css, CSSCode.ofWeaklySelfDual_C_X,
    LinearCode.dual_dual]
  exact ones_mem_hamming

theorem logicalX_toSymp_notMem_hat : logicalX.toSymp ∉ code.hat := by
  rw [code, CSSCode.mem_hat_toStabCode]
  rintro ⟨hx, _⟩
  exact ones_notMem_dual hx

theorem logicalZ_toSymp_notMem_hat : logicalZ.toSymp ∉ code.hat := by
  rw [code, CSSCode.mem_hat_toStabCode]
  rintro ⟨_, hz⟩
  exact ones_notMem_dual hz

theorem logicalX_notMem_code : logicalX ∉ code :=
  fun h => logicalX_toSymp_notMem_hat (StabCode.toSymp_mem_hat h)

theorem logicalZ_notMem_code : logicalZ ∉ code :=
  fun h => logicalZ_toSymp_notMem_hat (StabCode.toSymp_mem_hat h)

theorem weight_logicalX : logicalX.weight = 7 := by
  rw [logicalX, weight_ofX]
  decide

theorem weight_logicalZ : logicalZ.weight = 7 := by
  rw [logicalZ, weight_ofZ]
  decide

/-- The canonical transversal logical frame `(X^⊗7, Z^⊗7)` of the Steane code. -/
def logicalFrame : code.LogicalFrame (Fin 1) where
  xbar _ := logicalX
  zbar _ := logicalZ
  isHermitian_xbar _ := by decide
  isHermitian_zbar _ := by decide
  xbar_mem _ := logicalX_mem_normalizer
  zbar_mem _ := logicalZ_mem_normalizer
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, numLogical_code]

/-- A minimum-weight (weight-3) logical `X` operator of the Steane code from
`Hamming743.lightWord`. -/
def lightLogicalX : Pauli (Fin 7) := Pauli.ofX Hamming743.lightWord

/-- A minimum-weight (weight-3) logical `Z` operator of the Steane code from
`Hamming743.lightWord`. -/
def lightLogicalZ : Pauli (Fin 7) := Pauli.ofZ Hamming743.lightWord

theorem lightLogicalX_mem_normalizer : lightLogicalX ∈ code.normalizer := by
  rw [lightLogicalX, code, CSSCode.ofX_mem_normalizer_toStabCode_iff, css,
    CSSCode.ofWeaklySelfDual_C_Z, LinearCode.dual_dual]
  exact Hamming743.lightWord_mem

theorem lightLogicalZ_mem_normalizer : lightLogicalZ ∈ code.normalizer := by
  rw [lightLogicalZ, code, CSSCode.ofZ_mem_normalizer_toStabCode_iff, css,
    CSSCode.ofWeaklySelfDual_C_X, LinearCode.dual_dual]
  exact Hamming743.lightWord_mem

theorem lightLogicalX_toSymp_notMem_hat : lightLogicalX.toSymp ∉ code.hat := by
  rw [code, CSSCode.mem_hat_toStabCode]
  rintro ⟨hx, _⟩
  exact lightWord_notMem_dual hx

theorem lightLogicalZ_toSymp_notMem_hat : lightLogicalZ.toSymp ∉ code.hat := by
  rw [code, CSSCode.mem_hat_toStabCode]
  rintro ⟨_, hz⟩
  exact lightWord_notMem_dual hz

theorem lightLogicalX_notMem_code : lightLogicalX ∉ code :=
  fun h => lightLogicalX_toSymp_notMem_hat (StabCode.toSymp_mem_hat h)

theorem lightLogicalZ_notMem_code : lightLogicalZ ∉ code :=
  fun h => lightLogicalZ_toSymp_notMem_hat (StabCode.toSymp_mem_hat h)

theorem weight_lightLogicalX : lightLogicalX.weight = 3 := by
  rw [lightLogicalX, weight_ofX]
  decide

theorem weight_lightLogicalZ : lightLogicalZ.weight = 3 := by
  rw [lightLogicalZ, weight_ofZ]
  decide

/-- A minimum-weight logical frame of weight `3` for the Steane code. -/
def lightLogicalFrame : code.LogicalFrame (Fin 1) where
  xbar _ := lightLogicalX
  zbar _ := lightLogicalZ
  isHermitian_xbar _ := by decide
  isHermitian_zbar _ := by decide
  xbar_mem _ := lightLogicalX_mem_normalizer
  zbar_mem _ := lightLogicalZ_mem_normalizer
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, numLogical_code]

end Steane713

/-! ### The Shor `[[9, 1, 3]]` code -/

namespace Shor913

/-- The `X`-check matrix of Shor's nine-qubit code on `Fin 3 × Fin 3` (block × qubit):
two weight-6 checks `X_{0,*} X_{1,*}` and `X_{1,*} X_{2,*}` (Gottesman, Section 1.2 and
Section 3.3, p. 51). -/
def HX : Matrix (Fin 2) (Fin 3 × Fin 3) F2 :=
  Matrix.of fun r p =>
    match r with
    | 0 => if p.1 = 0 ∨ p.1 = 1 then 1 else 0
    | 1 => if p.1 = 1 ∨ p.1 = 2 then 1 else 0

/-- The `Z`-check matrix of Shor's nine-qubit code on `Fin 3 × Fin 3`: six weight-2 checks
`Z_{b,0} Z_{b,1}` and `Z_{b,1} Z_{b,2}` within each of the three blocks `b : Fin 3`. -/
def HZ : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 3) F2 :=
  Matrix.of fun r p =>
    match r.2 with
    | 0 => if p.1 = r.1 ∧ (p.2 = 0 ∨ p.2 = 1) then 1 else 0
    | 1 => if p.1 = r.1 ∧ (p.2 = 1 ∨ p.2 = 2) then 1 else 0

/-- A right inverse of `HX`, certifying `rank HX = 2`. -/
def HXRightInverse : Matrix (Fin 3 × Fin 3) (Fin 2) F2 :=
  Matrix.of fun p r =>
    match r with
    | 0 => if p = (0, 0) then 1 else 0
    | 1 => if p = (2, 0) then 1 else 0

/-- A right inverse of `HZ`, certifying `rank HZ = 6`. -/
def HZRightInverse : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 2) F2 :=
  Matrix.of fun p r =>
    match r.2 with
    | 0 => if p.1 = r.1 ∧ p.2 = 0 then 1 else 0
    | 1 => if p.1 = r.1 ∧ p.2 = 2 then 1 else 0

theorem HX_mul_transpose_HZ : HX * HZᵀ = 0 := by
  decide

theorem HX_mul_HXRightInverse : HX * HXRightInverse = 1 := by
  decide

theorem HZ_mul_HZRightInverse : HZ * HZRightInverse = 1 := by
  decide

/-- Both `X` checks of Shor's code have weight `6`. -/
theorem hammingNorm_HX_row (i : Fin 2) : hammingNorm (HX.row i) = 6 := by
  revert i
  decide

/-- All six `Z` checks of Shor's code have weight `2`. -/
theorem hammingNorm_HZ_row (j : Fin 3 × Fin 2) : hammingNorm (HZ.row j) = 2 := by
  revert j
  decide

/-- Shor's `[[9, 1, 3]]` CSS code on `Fin 3 × Fin 3`. -/
def css : CSSCode (Fin 3 × Fin 3) :=
  CSSCode.ofCheck HX HZ HX_mul_transpose_HZ

/-- The stabilizer of Shor's `[[9, 1, 3]]` code.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/shor_nine> -/
def code : StabCode (Fin 3 × Fin 3) :=
  css.toStabCode

/-- Shor's code uses `9` physical qubits. -/
theorem card_index : Fintype.card (Fin 3 × Fin 3) = 9 := by
  decide

theorem finrank_C_X : Module.finrank F2 css.C_X = 2 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one HX_mul_HXRightInverse).trans (Fintype.card_fin 2)

theorem finrank_C_Z : Module.finrank F2 css.C_Z = 6 :=
  (LinearCode.finrank_ofGenerator_of_mul_eq_one HZ_mul_HZRightInverse).trans (by decide)

/-- Shor's code has stabilizer rank `8`. -/
theorem rank_code : code.rank = 8 := by
  rw [code, css.rank_toStabCode, finrank_C_X, finrank_C_Z]

/-- Shor's code encodes `1` logical qubit. -/
theorem numLogical_code : code.numLogical = 1 := by
  have h := css.numLogical_toStabCode_add
  rw [finrank_C_X, finrank_C_Z, card_index] at h
  change code.numLogical + 2 + 6 = 9 at h
  omega

/-- The weight-3 logical `X` vector `X_{0,0} X_{0,1} X_{0,2}` acting on block `0`. -/
def logicalXVec : Fin 3 × Fin 3 → F2 :=
  fun p => if p.1 = 0 then 1 else 0

/-- The weight-3 logical `Z` vector `Z_{0,0} Z_{1,0} Z_{2,0}` acting on qubit `0` of each block. -/
def logicalZVec : Fin 3 × Fin 3 → F2 :=
  fun p => if p.2 = 0 then 1 else 0

theorem logicalXVec_mem_C_Z_dual : logicalXVec ∈ css.C_Z.dual := by
  rw [css, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem logicalZVec_mem_C_X_dual : logicalZVec ∈ css.C_X.dual := by
  rw [css, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  decide

theorem logicalXVec_dotProduct_logicalZVec : logicalXVec ⬝ᵥ logicalZVec = 1 := by
  decide

theorem logicalXVec_notMem_C_X : logicalXVec ∉ css.C_X := by
  intro hx
  have h0 : logicalXVec ⬝ᵥ logicalZVec = 0 :=
    LinearCode.mem_dual.1 logicalZVec_mem_C_X_dual logicalXVec hx
  rw [logicalXVec_dotProduct_logicalZVec] at h0
  exact one_ne_zero h0

theorem logicalZVec_notMem_C_Z : logicalZVec ∉ css.C_Z := by
  intro hz
  have h0 : logicalZVec ⬝ᵥ logicalXVec = 0 :=
    LinearCode.mem_dual.1 logicalXVec_mem_C_Z_dual logicalZVec hz
  rw [dotProduct_comm, logicalXVec_dotProduct_logicalZVec] at h0
  exact one_ne_zero h0

private theorem block_const_of_HZ_mulVec_eq_zero {x : Fin 3 × Fin 3 → F2} (hx : HZ *ᵥ x = 0)
    (b q : Fin 3) : x (b, q) = x (b, 0) := by
  have h01 : x (b, 0) + x (b, 1) = 0 := by
    have h := congrFun hx (b, 0)
    fin_cases b <;>
      simpa [Matrix.mulVec, dotProduct, HZ, Fin.sum_univ_three, Fintype.sum_prod_type] using h
  have h12 : x (b, 1) + x (b, 2) = 0 := by
    have h := congrFun hx (b, 1)
    fin_cases b <;>
      simpa [Matrix.mulVec, dotProduct, HZ, Fin.sum_univ_three, Fintype.sum_prod_type] using h
  have heq01 : x (b, 1) = x (b, 0) := (CharTwo.add_eq_zero.1 h01).symm
  have heq12 : x (b, 2) = x (b, 1) := (CharTwo.add_eq_zero.1 h12).symm
  fin_cases q
  · rfl
  · exact heq01
  · exact heq12.trans heq01

/-- The `X`-distance of Shor's code is `3`. -/
theorem xDistance_eq : css.xDistance = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun x : {x : Fin 3 × Fin 3 → F2 // x ∈ css.C_Z.dual ∧ x ∉ css.C_X} =>
        (hammingNorm x.val : ℕ∞))
      ⟨logicalXVec, logicalXVec_mem_C_Z_dual, logicalXVec_notMem_C_X⟩
    have h3 : hammingNorm logicalXVec = 3 := by decide
    simpa [CSSCode.xDistance, h3] using hle
  · refine (CSSCode.le_xDistance_iff (d := 3)).2 ?_
    rw [css, CSSCode.xDistGE_ofCheck_iff]
    intro x hx hw
    have hx0 : x = 0 := by
      funext ⟨b, q⟩
      rw [block_const_of_HZ_mulVec_eq_zero hx b q]
      by_contra hne
      have hsub : (Finset.univ.image fun r : Fin 3 => (b, r)) ⊆
          Finset.univ.filter fun p : Fin 3 × Fin 3 => x p ≠ 0 := by
        intro p hp
        rcases Finset.mem_image.1 hp with ⟨r, _, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rwa [block_const_of_HZ_mulVec_eq_zero hx b r]⟩
      have hcard : 3 ≤ hammingNorm x := by
        calc 3 = (Finset.univ.image fun r : Fin 3 => (b, r)).card := by
              rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2,
                Finset.card_univ, Fintype.card_fin]
          _ ≤ hammingNorm x := Finset.card_le_card hsub
      omega
    rw [hx0]
    exact (LinearCode.ofGenerator HX).zero_mem

private theorem block_parity_eq_of_HX_mulVec_eq_zero {z : Fin 3 × Fin 3 → F2}
    (hz : HX *ᵥ z = 0) (b : Fin 3) :
    z (b, 0) + z (b, 1) + z (b, 2) = z (0, 0) + z (0, 1) + z (0, 2) := by
  have h01 : (z (0, 0) + z (0, 1) + z (0, 2)) + (z (1, 0) + z (1, 1) + z (1, 2)) = 0 := by
    have h := congrFun hz 0
    simpa [Matrix.mulVec, dotProduct, HX, Fin.sum_univ_three, Fintype.sum_prod_type, add_assoc]
      using h
  have h12 : (z (1, 0) + z (1, 1) + z (1, 2)) + (z (2, 0) + z (2, 1) + z (2, 2)) = 0 := by
    have h := congrFun hz 1
    simpa [Matrix.mulVec, dotProduct, HX, Fin.sum_univ_three, Fintype.sum_prod_type, add_assoc]
      using h
  have heq1 : z (1, 0) + z (1, 1) + z (1, 2) = z (0, 0) + z (0, 1) + z (0, 2) :=
    (CharTwo.add_eq_zero.1 h01).symm
  have heq2 : z (2, 0) + z (2, 1) + z (2, 2) = z (1, 0) + z (1, 1) + z (1, 2) :=
    (CharTwo.add_eq_zero.1 h12).symm
  fin_cases b
  · rfl
  · exact heq1
  · exact heq2.trans heq1

/-- The `Z`-distance of Shor's code is `3`. -/
theorem zDistance_eq : css.zDistance = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := iInf_le
      (fun z : {z : Fin 3 × Fin 3 → F2 // z ∈ css.C_X.dual ∧ z ∉ css.C_Z} =>
        (hammingNorm z.val : ℕ∞))
      ⟨logicalZVec, logicalZVec_mem_C_X_dual, logicalZVec_notMem_C_Z⟩
    have h3 : hammingNorm logicalZVec = 3 := by decide
    simpa [CSSCode.zDistance, h3] using hle
  · refine (CSSCode.le_zDistance_iff (d := 3)).2 ?_
    rw [css, CSSCode.zDistGE_ofCheck_iff]
    intro z hz hw
    have hpar0 : z (0, 0) + z (0, 1) + z (0, 2) = 0 := by
      by_contra hne
      have hex : ∀ b : Fin 3, ∃ q : Fin 3, z (b, q) ≠ 0 := by
        intro b
        have hb : z (b, 0) + z (b, 1) + z (b, 2) ≠ 0 := by
          rwa [block_parity_eq_of_HX_mulVec_eq_zero hz b]
        by_contra hall
        push Not at hall
        exact hb (by simp [hall 0, hall 1, hall 2])
      choose q hq using hex
      have hsub : (Finset.univ.image fun b : Fin 3 => (b, q b)) ⊆
          Finset.univ.filter fun p : Fin 3 × Fin 3 => z p ≠ 0 := by
        intro p hp
        rcases Finset.mem_image.1 hp with ⟨b, _, rfl⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hq b⟩
      have hcard : 3 ≤ hammingNorm z := by
        calc 3 = (Finset.univ.image fun b : Fin 3 => (b, q b)).card := by
              rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1,
                Finset.card_univ, Fintype.card_fin]
          _ ≤ hammingNorm z := Finset.card_le_card hsub
      omega
    have hpar : ∀ b : Fin 3, z (b, 0) + z (b, 1) + z (b, 2) = 0 := fun b =>
      (block_parity_eq_of_HX_mulVec_eq_zero hz b).trans hpar0
    have hmid : ∀ b : Fin 3, z (b, 0) + z (b, 2) = z (b, 1) := fun b => by
      have := congrArg (· + z (b, 1)) (hpar b)
      have heq : z (b, 0) + z (b, 1) + z (b, 2) + z (b, 1) = z (b, 0) + z (b, 2) := by
        calc z (b, 0) + z (b, 1) + z (b, 2) + z (b, 1)
            = z (b, 0) + z (b, 2) + (z (b, 1) + z (b, 1)) := by abel
          _ = z (b, 0) + z (b, 2) := by rw [CharTwo.add_self_eq_zero, add_zero]
      rw [heq, zero_add] at this
      exact this
    rw [LinearCode.mem_ofGenerator]
    refine ⟨fun r => match r.2 with | 0 => z (r.1, 0) | 1 => z (r.1, 2), ?_⟩
    funext ⟨b, q⟩
    fin_cases b <;> fin_cases q <;>
      simp [Matrix.vecMul, dotProduct, HZ, Fin.sum_univ_three, Fin.sum_univ_two,
        Fintype.sum_prod_type, hmid]

/-- The quantum distance of Shor's code is `3`. -/
theorem distance_code : code.distance = 3 := by
  rw [code, css.distance_toStabCode, xDistance_eq, zDistance_eq, min_self]

/-- Shor's code has distance at least `3` (it corrects every single-qubit error). -/
theorem distGE_code : code.DistGE 3 :=
  StabCode.le_distance_iff.1 distance_code.ge

/-- Shor's code is degenerate for single-qubit errors: the weight-2 stabilizer `Z_{(0,0)} Z_{(0,1)}`
lies in the stabilizer (Gottesman, Section 3.3, p. 51). -/
theorem isDegenerateFor_one : code.IsDegenerateFor 1 := by
  refine ⟨Pauli.ofZ (HZ.row (0, 0)), ?_, ?_, ?_⟩
  · exact CSSCode.ofZ_mem_toStabCode (LinearCode.row_mem_ofGenerator HZ (0, 0))
  · decide
  · rw [weight_ofZ, hammingNorm_HZ_row (0, 0)]

/-- Shor's code is degenerate: it has a weight-2 stabilizer element while its distance is `3`
(Gottesman, Section 3.3, Definition 3.9, pp. 51–52). -/
theorem isDegenerate : code.IsDegenerate :=
  isDegenerateFor_one.isDegenerate distGE_code

/-- Logical `X` operator `X_{0,0} X_{0,1} X_{0,2}` of Shor's code. -/
def logicalX : Pauli (Fin 3 × Fin 3) := Pauli.ofX logicalXVec

/-- Logical `Z` operator `Z_{0,0} Z_{1,0} Z_{2,0}` of Shor's code. -/
def logicalZ : Pauli (Fin 3 × Fin 3) := Pauli.ofZ logicalZVec

/-- An explicit weight-3 logical frame for Shor's `[[9, 1, 3]]` code. -/
def logicalFrame : code.LogicalFrame (Fin 1) where
  xbar _ := logicalX
  zbar _ := logicalZ
  isHermitian_xbar _ := by decide
  isHermitian_zbar _ := by decide
  xbar_mem _ := CSSCode.ofX_mem_normalizer_toStabCode_iff.2 logicalXVec_mem_C_Z_dual
  zbar_mem _ := CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 logicalZVec_mem_C_X_dual
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, numLogical_code]

end Shor913

/-! ### The five-qubit `[[5, 1, 3]]` code -/

namespace FiveQubit513

/-! #### Construction from the `[5, 3, 3]` `GF(4)` Hamming code -/

/-- Entrywise Frobenius conjugate of `HammingGF4.checkMatrix`, generating the Hermitian dual of
`HammingGF4.code`. -/
def checkMatrixConj : Matrix (Fin 2) (Fin 5) GF4 :=
  Matrix.of fun i j => GF4.conj (HammingGF4.checkMatrix i j)

theorem checkMatrixConj_mul_checkRightInverse :
    checkMatrixConj * HammingGF4.checkRightInverse = 1 := by
  decide

theorem checkMatrix_mul_transpose_checkMatrixConj :
    HammingGF4.checkMatrix * checkMatrixConjᵀ = 0 := by
  decide

/-- The Hermitian dual of `HammingGF4.code` has `GF4`-dimension `2`. -/
theorem finrank_hermitianDual :
    Module.finrank GF4 (HammingGF4.code.hermitianDual GF4.conj) = 2 := by
  have h := LinearCode.finrank_hermitianDual_add_finrank GF4.conj_bijective HammingGF4.code
  rw [HammingGF4.finrank_code, Fintype.card_fin] at h
  omega

/-- The Hermitian dual of `HammingGF4.code` is generated by `checkMatrixConj`. -/
theorem hermitianDual_eq_ofGenerator :
    HammingGF4.code.hermitianDual GF4.conj = LinearCode.ofGenerator checkMatrixConj := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [LinearCode.ofGenerator, Submodule.span_le]
    rintro _ ⟨i, rfl⟩ x hx
    rw [HammingGF4.code, LinearCode.mem_ofCheck] at hx
    have hrow : ∑ j, GF4.conj (x j) * checkMatrixConj.row i j =
        GF4.conj ((HammingGF4.checkMatrix *ᵥ x) i) := by
      rw [Matrix.mulVec, dotProduct, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [checkMatrixConj, Matrix.row, map_mul, mul_comm]
    rw [hrow, hx, Pi.zero_apply, map_zero]
  · rw [LinearCode.finrank_ofGenerator_of_mul_eq_one checkMatrixConj_mul_checkRightInverse,
      Fintype.card_fin, finrank_hermitianDual]

/-- The Hermitian dual of `HammingGF4.code` is contained in `HammingGF4.code`, hence Hermitian
self-orthogonal (Gottesman, Section 5.2.4, p. 84). -/
theorem hermitianDual_le_code : HammingGF4.code.hermitianDual GF4.conj ≤ HammingGF4.code := by
  rw [hermitianDual_eq_ofGenerator, HammingGF4.code, LinearCode.ofGenerator_le_ofCheck_iff]
  exact checkMatrix_mul_transpose_checkMatrixConj

/-- `HammingGF4.code.hermitianDual GF4.conj` is Hermitian self-orthogonal. -/
theorem hermitianDual_le :
    HammingGF4.code.hermitianDual GF4.conj ≤
      (HammingGF4.code.hermitianDual GF4.conj).hermitianDual GF4.conj := by
  rw [LinearCode.hermitianDual_hermitianDual GF4.conj_conj]
  exact hermitianDual_le_code

/-- Every nonzero word in `HammingGF4.code.hermitianDual GF4.conj` has Hamming weight `4`. -/
theorem hammingNorm_eq_four_of_mem_hermitianDual {x : Fin 5 → GF4}
    (hx : x ∈ HammingGF4.code.hermitianDual GF4.conj) (hx0 : x ≠ 0) : hammingNorm x = 4 := by
  rw [hermitianDual_eq_ofGenerator, LinearCode.mem_ofGenerator] at hx
  obtain ⟨c, rfl⟩ := hx
  revert c hx0
  decide

/-- The five-qubit `[[5, 1, 3]]` stabilizer code constructed via `StabCode.ofLinearGF4` from the
Hermitian self-orthogonal `[5, 2, 4]` code `HammingGF4.code.hermitianDual GF4.conj`
(Gottesman, Section 5.2.4, Theorem 5.2, pp. 83–84).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_5_1_3> -/
noncomputable def ofGF4 : StabCode (Fin 5) :=
  StabCode.ofLinearGF4 (HammingGF4.code.hermitianDual GF4.conj) hermitianDual_le

/-- `FiveQubit513.ofGF4` has stabilizer rank `4`. -/
theorem rank_ofGF4 : ofGF4.rank = 4 := by
  rw [ofGF4, StabCode.rank_ofLinearGF4, finrank_hermitianDual]

/-- `FiveQubit513.ofGF4` encodes `1` logical qubit. -/
theorem numLogical_ofGF4 : ofGF4.numLogical = 1 := by
  have h := StabCode.numLogical_ofLinearGF4_add
    (HammingGF4.code.hermitianDual GF4.conj) hermitianDual_le
  rw [finrank_hermitianDual, Fintype.card_fin] at h
  change ofGF4.numLogical + 2 * 2 = 5 at h
  omega

/-- Every nonidentity element of `FiveQubit513.ofGF4` has weight `4`. -/
theorem weight_eq_four_of_mem_ofGF4 {P : Pauli (Fin 5)} (hP : P ∈ ofGF4) (hP1 : P ≠ 1) :
    P.weight = 4 := by
  have hhat : P.toSymp ∈ ofGF4.hat := StabCode.toSymp_mem_hat hP
  rw [ofGF4, StabCode.hat_ofLinearGF4] at hhat
  have hmem : Symp.gf4Equiv (Fin 5) P.toSymp ∈ HammingGF4.code.hermitianDual GF4.conj := hhat
  have hne : Symp.gf4Equiv (Fin 5) P.toSymp ≠ 0 := by
    intro h0
    apply hP1
    exact ofGF4.eq_one_of_toSymp_eq_zero hP ((Symp.gf4Equiv (Fin 5)).map_eq_zero_iff.1 h0)
  rw [GenPauli.weight_def, ← Symp.hammingNorm_gf4Equiv P.toSymp]
  exact hammingNorm_eq_four_of_mem_hermitianDual hmem hne

/-- `FiveQubit513.ofGF4` is nondegenerate for single-qubit errors. -/
theorem not_isDegenerateFor_one_ofGF4 : ¬ ofGF4.IsDegenerateFor 1 := by
  rintro ⟨P, hP, hP1, hw⟩
  have h4 := weight_eq_four_of_mem_ofGF4 hP hP1
  omega

/-- The weight-3 codeword `11100` of `HammingGF4.code` lies outside the Hermitian dual. -/
theorem lightWord_notMem_hermitianDual :
    HammingGF4.lightWord ∉ HammingGF4.code.hermitianDual GF4.conj := by
  intro h
  have h4 := hammingNorm_eq_four_of_mem_hermitianDual h (by decide)
  have h3 : hammingNorm HammingGF4.lightWord = 3 := by decide
  omega

/-- The quantum distance of `FiveQubit513.ofGF4` is `3`. -/
theorem distance_ofGF4 : ofGF4.distance = 3 := by
  refine le_antisymm ?_ ?_
  · set v := (Symp.gf4Equiv (Fin 5)).symm HammingGF4.lightWord
    have hv_dual : v ∈ Symp.dual ofGF4.hat := by
      rw [ofGF4, StabCode.hat_ofLinearGF4, Symp.dual_comap_gf4Equiv, Submodule.mem_comap,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearCode.traceHermDual_eq_hermitianDual, Submodule.restrictScalars_mem,
        LinearCode.hermitianDual_hermitianDual GF4.conj_conj]
      exact HammingGF4.lightWord_mem
    have hv_not : v ∉ ofGF4.hat := by
      rw [ofGF4, StabCode.hat_ofLinearGF4, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, Submodule.restrictScalars_mem]
      exact lightWord_notMem_hermitianDual
    have hle := iInf_le
      (fun w : {w : Symp (Fin 5) F2 // w ∈ Symp.dual ofGF4.hat ∧ w ∉ ofGF4.hat} =>
        (Symp.weight w.val : ℕ∞))
      ⟨v, hv_dual, hv_not⟩
    have hw : Symp.weight v = 3 := by
      rw [Symp.weight_gf4Equiv_symm]
      decide
    simpa [StabCode.distance, hw] using hle
  · have h := StabCode.minDist_hermitianDual_le_distance
      (HammingGF4.code.hermitianDual GF4.conj) hermitianDual_le
    rw [LinearCode.hermitianDual_hermitianDual GF4.conj_conj, HammingGF4.minDist_code] at h
    exact h

/-- `FiveQubit513.ofGF4` has distance at least `3`. -/
theorem distGE_ofGF4 : ofGF4.DistGE 3 :=
  StabCode.le_distance_iff.1 distance_ofGF4.ge

/-- `FiveQubit513.ofGF4` is nondegenerate. -/
theorem not_isDegenerate_ofGF4 : ¬ ofGF4.IsDegenerate := by
  rintro ⟨P, hP, hP1, hlt⟩
  rw [distance_ofGF4, weight_eq_four_of_mem_ofGF4 hP hP1] at hlt
  exact absurd (Nat.cast_lt.1 hlt) (by decide)

/-- `FiveQubit513.ofGF4` saturates the quantum Hamming bound `(1 + 5 * 3) * 2^1 = 32 = 2^5`
(perfect code; cf. `StabCode.hamming_bound`, Gottesman, Theorem 7.2, p. 111). -/
theorem hamming_bound_ofGF4_eq :
    (∑ j ∈ Finset.range 2, (Fintype.card (Fin 5)).choose j * 3 ^ j) * 2 ^ ofGF4.numLogical =
      2 ^ Fintype.card (Fin 5) := by
  have _ := StabCode.hamming_bound (S := ofGF4) (t := 1) distGE_ofGF4 not_isDegenerateFor_one_ofGF4
  rw [numLogical_ofGF4, Fintype.card_fin]
  decide

/-- `FiveQubit513.ofGF4` saturates the quantum Singleton bound `1 + 2 * (3 - 1) = 5`
(cf. `StabCode.singleton_bound`, Gottesman, Theorem 7.3, p. 112). -/
theorem singleton_bound_ofGF4_eq : ofGF4.numLogical + 2 * (3 - 1) = Fintype.card (Fin 5) := by
  have _ := StabCode.singleton_bound (S := ofGF4) (δ := 2) (by rw [numLogical_ofGF4]) distGE_ofGF4
  rw [numLogical_ofGF4, Fintype.card_fin]

/-! #### Explicit cyclic presentation (`XZZXI, IXZZX, XIXZZ, ZXIXZ`) -/

/-- The four cyclic stabilizer generators `XZZXI`, `IXZZX`, `XIXZZ`, `ZXIXZ` of the five-qubit
code (Gottesman, Section 3.3, Table 3.2, p. 47, and Section 6.4.1, pp. 105–107). -/
def cyclicGenerators : Fin 4 → Pauli (Fin 5)
  | 0 => Pauli.X 0 * Pauli.Z 1 * Pauli.Z 2 * Pauli.X 3
  | 1 => Pauli.X 1 * Pauli.Z 2 * Pauli.Z 3 * Pauli.X 4
  | 2 => Pauli.X 0 * Pauli.X 2 * Pauli.Z 3 * Pauli.Z 4
  | 3 => Pauli.Z 0 * Pauli.X 1 * Pauli.X 3 * Pauli.Z 4

theorem cyclicGenerators_isHermitian : ∀ i, (cyclicGenerators i).IsHermitian := by
  decide

theorem cyclicGenerators_commute : ∀ i j, Commute (cyclicGenerators i) (cyclicGenerators j) := by
  decide

theorem cyclicGenerators_isIndependent : GenPauli.IsIndependent cyclicGenerators := by
  rw [GenPauli.isIndependent_iff, Fintype.linearIndependent_iff]
  decide

/-- The cyclic five-qubit `[[5, 1, 3]]` stabilizer code generated by `XZZXI, IXZZX, XIXZZ, ZXIXZ`,
matching `CliffordCircuit.fiveQubitEncoder_apply`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/stab_5_1_3> -/
def cyclic : StabCode (Fin 5) :=
  StabCode.ofGenerators cyclicGenerators cyclicGenerators_isHermitian
    cyclicGenerators_commute cyclicGenerators_isIndependent

/-- `cyclicGenerators` is a basis of `FiveQubit513.cyclic`. -/
theorem cyclic_isBasis : cyclic.IsBasis cyclicGenerators :=
  StabCode.ofGenerators_isBasis cyclicGenerators cyclicGenerators_isHermitian
    cyclicGenerators_commute cyclicGenerators_isIndependent

/-- `FiveQubit513.cyclic` has stabilizer rank `4`. -/
theorem rank_cyclic : cyclic.rank = 4 := by
  rw [← cyclic_isBasis.card_eq, Fintype.card_fin]

/-- `FiveQubit513.cyclic` encodes `1` logical qubit. -/
theorem numLogical_cyclic : cyclic.numLogical = 1 := by
  have h := cyclic_isBasis.card_add_numLogical
  rw [Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- The single-qubit Clifford + swap automorphism sending `FiveQubit513.ofGF4.hat` to
`FiveQubit513.cyclic.hat` (`FiveQubit513.hat_map_equivalenceAut`): swap qubits `2` and `3`, then
apply `S ∘ H` (multiplication by `ω` in `GF4`) on qubits `2` and `3`. -/
def equivalenceAut : PauliAut (Fin 5) :=
  PauliAut.phaseGate 2 * PauliAut.hadamard 2 *
    PauliAut.phaseGate 3 * PauliAut.hadamard 3 * PauliAut.swap 2 3

private theorem weight_equivalenceAut (P : Pauli (Fin 5)) :
    (equivalenceAut P).weight = P.weight := by
  simp only [equivalenceAut, PauliAut.mul_apply, weight_phaseGate, weight_hadamard, weight_swap]

private theorem equivalenceAut_toSymp_congr {P Q : Pauli (Fin 5)} (h : P.toSymp = Q.toSymp) :
    (equivalenceAut P).toSymp = (equivalenceAut Q).toSymp := by
  obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h
  rw [map_mul, PauliAut.apply_scalar, GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add]

/-- `equivalenceAut` fixes the sign `-1`. -/
theorem equivalenceAut_neg_one :
    equivalenceAut.toMulAut.toMonoidHom (-1) = (-1 : Pauli (Fin 5)) := by
  change equivalenceAut (-1) = -1
  rw [PauliAut.apply_neg, map_one]

/-- **The two presentations of the five-qubit code have the same stabilizer up to local
Cliffords and signs.** The image of `FiveQubit513.ofGF4` (Gottesman, Section 5.2.4) under the
qubit swap `(2 3)` followed by `S H` on qubits `2` and `3` has the same symplectic span as the
cyclic code `FiveQubit513.cyclic` (Gottesman, Table 3.2): the two stabilizers agree as sets of
Paulis up to sign. -/
theorem hat_map_equivalenceAut :
    (ofGF4.map equivalenceAut.toMulAut.toMonoidHom equivalenceAut_neg_one).hat = cyclic.hat := by
  let f : Pauli (Fin 5) →* Pauli (Fin 5) := equivalenceAut.toMulAut.toMonoidHom
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [cyclic_isBasis.isGeneratedBy.hat_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    let coeffs : Fin 4 → Fin 2 → GF4 :=
      ![![GF4.ω, 1], ![1, 0], ![0, 1], ![1, GF4.ω]]
    let w : Fin 5 → GF4 := coeffs i ᵥ* checkMatrixConj
    have hw_mem : w ∈ HammingGF4.code.hermitianDual GF4.conj := by
      rw [hermitianDual_eq_ofGenerator]
      exact LinearCode.vecMul_mem_ofGenerator checkMatrixConj (coeffs i)
    have hv_hat : (Symp.gf4Equiv (Fin 5)).symm w ∈ ofGF4.hat := by
      rw [ofGF4, StabCode.hat_ofLinearGF4, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, Submodule.restrictScalars_mem]
      exact hw_mem
    obtain ⟨P, hP, hPsymp⟩ := StabCode.mem_hat.1 hv_hat
    refine ⟨f P, StabCode.map_mem_map hP, ?_⟩
    change (equivalenceAut P).toSymp = (cyclicGenerators i).toSymp
    rw [equivalenceAut_toSymp_congr
      (hPsymp.trans (GenPauli.toSymp_ofSymp ((Symp.gf4Equiv (Fin 5)).symm w)).symm)]
    have hcheck : ∀ j : Fin 4,
        (equivalenceAut (GenPauli.ofSymp ((Symp.gf4Equiv (Fin 5)).symm
          (coeffs j ᵥ* checkMatrixConj)))).toSymp = (cyclicGenerators j).toSymp := by
      decide
    exact hcheck i
  · have hr : (ofGF4.map f equivalenceAut_neg_one).rank = 4 := by
      rw [StabCode.rank_map, rank_ofGF4]
    rw [← StabCode.rank, ← StabCode.rank, rank_cyclic, hr]

/-- The two presentations of the five-qubit code are different stabilizer codes: the generator
`XZZXI` of `FiveQubit513.cyclic` is, up to sign, not in `FiveQubit513.ofGF4`. -/
theorem hat_ofGF4_ne_hat_cyclic : ofGF4.hat ≠ cyclic.hat := by
  intro h
  have hmem : (cyclicGenerators 0).toSymp ∈ ofGF4.hat := by
    rw [h, cyclic_isBasis.isGeneratedBy.hat_eq]
    exact Submodule.subset_span ⟨0, rfl⟩
  rw [ofGF4, StabCode.hat_ofLinearGF4, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    Submodule.restrictScalars_mem, hermitianDual_eq_ofGenerator,
    LinearCode.mem_ofGenerator] at hmem
  revert hmem
  decide

/-- The `GF(4)` Hamming construction `FiveQubit513.ofGF4` and the cyclic presentation
`FiveQubit513.cyclic` are equivalent stabilizer codes (via qubit swap `(2 3)`, single-qubit
Clifford gates `S H` on qubits `2, 3`, and a Pauli sign adjustment). -/
theorem isEquivalent_ofGF4_cyclic : ofGF4.IsEquivalent cyclic := by
  let f : Pauli (Fin 5) →* Pauli (Fin 5) := equivalenceAut.toMulAut.toMonoidHom
  let mapped : StabCode (Fin 5) := ofGF4.map f equivalenceAut_neg_one
  have heq1 : ofGF4.IsEquivalent mapped := by
    refine ⟨equivalenceAut.toMulAut, PauliAut.apply_scalar equivalenceAut 1,
      weight_equivalenceAut, fun P => ?_⟩
    change f P ∈ mapped ↔ P ∈ ofGF4
    rw [StabCode.mem_map]
    exact ⟨fun ⟨Q, hQ, hQP⟩ => equivalenceAut.injective hQP ▸ hQ,
      fun hP => ⟨P, hP, rfl⟩⟩
  obtain ⟨E, hE⟩ := StabCode.exists_conj_eq_of_hat_eq hat_map_equivalenceAut
  have heq2 : mapped.IsEquivalent cyclic := hE ▸ StabCode.isEquivalent_conj E mapped
  exact heq1.trans heq2

/-- Every nonidentity element of `FiveQubit513.cyclic` has weight `4`. -/
theorem weight_eq_four_of_mem_cyclic {P : Pauli (Fin 5)} (hP : P ∈ cyclic) (hP1 : P ≠ 1) :
    P.weight = 4 := by
  obtain ⟨f, -, hw, hm⟩ := isEquivalent_ofGF4_cyclic
  have hQ : f.symm P ∈ ofGF4 := (hm (f.symm P)).1 (by rwa [f.apply_symm_apply])
  have hQ1 : f.symm P ≠ 1 := fun h => hP1 (by rw [← f.apply_symm_apply P, h, map_one])
  rw [← f.apply_symm_apply P, hw]
  exact weight_eq_four_of_mem_ofGF4 hQ hQ1

/-- The quantum distance of `FiveQubit513.cyclic` is `3`. -/
theorem distance_cyclic : cyclic.distance = 3 := by
  rw [isEquivalent_ofGF4_cyclic.distance_eq, distance_ofGF4]

/-- `FiveQubit513.cyclic` has distance at least `3`. -/
theorem distGE_cyclic : cyclic.DistGE 3 :=
  StabCode.le_distance_iff.1 distance_cyclic.ge

/-- `FiveQubit513.cyclic` is nondegenerate. -/
theorem not_isDegenerate_cyclic : ¬ cyclic.IsDegenerate := by
  rintro ⟨P, hP, hP1, hlt⟩
  rw [distance_cyclic, weight_eq_four_of_mem_cyclic hP hP1] at hlt
  exact absurd (Nat.cast_lt.1 hlt) (by decide)

/-- `FiveQubit513.cyclic` is nondegenerate for single-qubit errors. -/
theorem not_isDegenerateFor_one_cyclic : ¬ cyclic.IsDegenerateFor 1 := by
  rintro ⟨P, hP, hP1, hw⟩
  have h4 := weight_eq_four_of_mem_cyclic hP hP1
  omega

/-- `FiveQubit513.cyclic` saturates the quantum Hamming bound `(1 + 5 * 3) * 2^1 = 32 = 2^5`
(perfect code; cf. `StabCode.hamming_bound`, Gottesman, Theorem 7.2, p. 111). -/
theorem hamming_bound_cyclic_eq :
    (∑ j ∈ Finset.range 2, (Fintype.card (Fin 5)).choose j * 3 ^ j) * 2 ^ cyclic.numLogical =
      2 ^ Fintype.card (Fin 5) := by
  have _ := StabCode.hamming_bound (S := cyclic) (t := 1) distGE_cyclic
    not_isDegenerateFor_one_cyclic
  rw [numLogical_cyclic, Fintype.card_fin]
  decide

/-- `FiveQubit513.cyclic` saturates the quantum Singleton bound `1 + 2 * (3 - 1) = 5`
(cf. `StabCode.singleton_bound`, Gottesman, Theorem 7.3, p. 112). -/
theorem singleton_bound_cyclic_eq : cyclic.numLogical + 2 * (3 - 1) = Fintype.card (Fin 5) := by
  have _ := StabCode.singleton_bound (S := cyclic) (δ := 2) (by rw [numLogical_cyclic])
    distGE_cyclic
  rw [numLogical_cyclic, Fintype.card_fin]

/-! #### Explicit logical operators and link to `CliffordCircuit.fiveQubitEncoder` -/

/-- The weight-3 logical `X` operator `ZIIZX` of `FiveQubit513.cyclic` produced by
`CliffordCircuit.fiveQubitEncoder` (Gottesman, Section 6.4.1, p. 107). -/
def cyclicLogicalX : Pauli (Fin 5) :=
  Pauli.Z 0 * Pauli.Z 3 * Pauli.X 4

/-- The transversal weight-5 logical `Z` operator `ZZZZZ` of `FiveQubit513.cyclic` produced by
`CliffordCircuit.fiveQubitEncoder`. -/
def cyclicLogicalZ : Pauli (Fin 5) :=
  Pauli.Z 0 * Pauli.Z 1 * Pauli.Z 2 * Pauli.Z 3 * Pauli.Z 4

/-- The transversal weight-5 logical `X` operator `XXXXX` of `FiveQubit513.cyclic`. -/
def cyclicTransversalX : Pauli (Fin 5) :=
  Pauli.ofX 1

/-- The transversal weight-5 logical `Z` operator `ZZZZZ` of `FiveQubit513.cyclic`. -/
def cyclicTransversalZ : Pauli (Fin 5) :=
  Pauli.ofZ 1

theorem cyclicLogicalX_mem_normalizer : cyclicLogicalX ∈ cyclic.normalizer := by
  rw [StabCode.mem_normalizer_iff_toSymp, cyclic_isBasis.isGeneratedBy.hat_eq, Symp.mem_dual]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    revert i
    decide
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul _ _ _ h => simp [h]

theorem cyclicLogicalZ_mem_normalizer : cyclicLogicalZ ∈ cyclic.normalizer := by
  rw [StabCode.mem_normalizer_iff_toSymp, cyclic_isBasis.isGeneratedBy.hat_eq, Symp.mem_dual]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    revert i
    decide
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul _ _ _ h => simp [h]

theorem cyclicTransversalX_mem_normalizer : cyclicTransversalX ∈ cyclic.normalizer := by
  rw [StabCode.mem_normalizer_iff_toSymp, cyclic_isBasis.isGeneratedBy.hat_eq, Symp.mem_dual]
  intro v hv
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i, rfl⟩ := h
    revert i
    decide
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul _ _ _ h => simp [h]

theorem cyclicTransversalZ_eq_cyclicLogicalZ : cyclicTransversalZ = cyclicLogicalZ := by
  decide

theorem weight_cyclicLogicalX : cyclicLogicalX.weight = 3 := by
  decide

theorem weight_cyclicLogicalZ : cyclicLogicalZ.weight = 5 := by
  decide

/-- The logical frame `(ZIIZX, ZZZZZ)` of `FiveQubit513.cyclic` produced by
`CliffordCircuit.fiveQubitEncoder`. -/
def cyclicLogicalFrame : cyclic.LogicalFrame (Fin 1) where
  xbar _ := cyclicLogicalX
  zbar _ := cyclicLogicalZ
  isHermitian_xbar _ := by decide
  isHermitian_zbar _ := by decide
  xbar_mem _ := cyclicLogicalX_mem_normalizer
  zbar_mem _ := cyclicLogicalZ_mem_normalizer
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, numLogical_cyclic]

/-- The transversal logical frame `(XXXXX, ZZZZZ)` of `FiveQubit513.cyclic`. -/
def cyclicTransversalFrame : cyclic.LogicalFrame (Fin 1) where
  xbar _ := cyclicTransversalX
  zbar _ := cyclicTransversalZ
  isHermitian_xbar _ := by decide
  isHermitian_zbar _ := by decide
  xbar_mem _ := cyclicTransversalX_mem_normalizer
  zbar_mem _ := cyclicTransversalZ_eq_cyclicLogicalZ ▸ cyclicLogicalZ_mem_normalizer
  isSymplecticFamily :=
    { apply_x_x := by decide
      apply_z_z := by decide
      apply_z_x_self := by decide
      apply_z_x_of_ne := by decide }
  card_eq := by rw [Fintype.card_fin, numLogical_cyclic]

/-- `CliffordCircuit.fiveQubitEncoder` maps the four ancilla checks `Z 0, Z 1, Z 2, Z 3` into
`FiveQubit513.cyclic` (Gottesman, Section 6.4.1, pp. 105–107). -/
theorem fiveQubitEncoder_mem_cyclic (i : Fin 4) :
    CliffordCircuit.fiveQubitEncoder.apply (Pauli.Z i.castSucc) ∈ cyclic := by
  obtain ⟨h0, h1, h2, h3, -, -⟩ := CliffordCircuit.fiveQubitEncoder_apply
  fin_cases i
  · change CliffordCircuit.fiveQubitEncoder.apply (Pauli.Z 0) ∈ cyclic
    rw [h0]
    exact cyclic_isBasis.isGeneratedBy.mem 0
  · change CliffordCircuit.fiveQubitEncoder.apply (Pauli.Z 1) ∈ cyclic
    rw [h1]
    exact cyclic_isBasis.isGeneratedBy.mem 1
  · change CliffordCircuit.fiveQubitEncoder.apply (Pauli.Z 2) ∈ cyclic
    rw [h2]
    exact mul_mem (cyclic_isBasis.isGeneratedBy.mem 0) (cyclic_isBasis.isGeneratedBy.mem 2)
  · change CliffordCircuit.fiveQubitEncoder.apply (Pauli.Z 3) ∈ cyclic
    rw [h3]
    exact mul_mem (cyclic_isBasis.isGeneratedBy.mem 1) (cyclic_isBasis.isGeneratedBy.mem 3)

/-- `CliffordCircuit.fiveQubitEncoder` maps `X 4` to `cyclicLogicalX = ZIIZX`. -/
theorem fiveQubitEncoder_logicalX :
    CliffordCircuit.fiveQubitEncoder.apply (Pauli.X 4) = cyclicLogicalX :=
  CliffordCircuit.fiveQubitEncoder_apply.2.2.2.2.1

/-- `CliffordCircuit.fiveQubitEncoder` maps `Z 4` to `cyclicLogicalZ = ZZZZZ`. -/
theorem fiveQubitEncoder_logicalZ :
    CliffordCircuit.fiveQubitEncoder.apply (Pauli.Z 4) = cyclicLogicalZ :=
  CliffordCircuit.fiveQubitEncoder_apply.2.2.2.2.2

end FiveQubit513
