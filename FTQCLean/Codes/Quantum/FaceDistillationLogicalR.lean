/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation

/-!
# The transversal gate `R^{⊗5}` on the five-qubit code

Gottesman's analysis of Protocol 13.5 (Section 13.5.3) uses that the face Clifford
`R = ½ (1 + i (X + Y + Z))`, applied transversally, is a valid gadget of the five-qubit code:
conjugation by `R` acts on each qubit by `X ↦ Z ↦ Y ↦ X` without signs, and every element of the
stabilizer carries the sign `+1`, so `R^{⊗5}` permutes the stabilizer and commutes with the code
projector `Π₅`. Its logical action is `R` itself, with no global phase (`φ = 0` in eq. (13.38)).
Consequently `R^{⊗5}` acts on `Π₅ |R±⟩^{⊗5}` by `e^{±5iπ/3} = e^{∓iπ/3}` (eqs. (13.38)–(13.40)),
and on `Π₅` applied to four `|R+⟩` and one `|R-⟩` by `e^{iπ} = -1`, which is not an eigenvalue
of the logical `R`; that projection vanishes (eq. (13.42)).

The states `|R±⟩` enter through the rank-one projectors `|R±⟩⟨R±|`.

## Main definitions

* `FaceDistillation.rPhase`, `FaceDistillation.rConj`: the action of conjugation by `R^{⊗n}`
  on Pauli operators.

## Main statements

* `FaceDistillation.toMatrix_rConj`: `R^{⊗n} P R^{⊗n †}` is the Pauli operator `rConj P`.
* `FaceDistillation.piKron_rGate_mul_projector`: `R^{⊗5}` commutes with `Π₅`.
* `FaceDistillation.decode_piKron_rGate`: the logical gate of `R^{⊗5}` is `R`.
* `FaceDistillation.piKron_rGate_mul_encoderMatrix`: the same as an intertwining relation.
* `FaceDistillation.piKron_rGate_mul_projector_mul_projRPlus`,
  `FaceDistillation.piKron_rGate_mul_projector_mul_projRMinus`: eqs. (13.38)–(13.40).
* `FaceDistillation.piKron_rGate_mul_projector_mul_oneError`: the eigenvalue `-1` with one
  wrong input.
* `FaceDistillation.projector_mul_oneError_eq_zero`: eq. (13.42) as an operator identity.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 13.5.3 (eqs. (13.38)–(13.42), pp. 243–244).
-/

open Finset Matrix MagicTwirl Pauli FiveQubit513
open scoped ComplexOrder

namespace FaceDistillation

/-! ### Conjugation of Pauli operators by `R` -/

/-- The phase in `ZMod 4` acquired by `X^x Z^z` under conjugation by `R`: `X ↦ Z`, `Z ↦ i XZ`,
`XZ ↦ -i X`. -/
def rPhase (x z : F2) : ZMod 4 := if z = 1 then (if x = 1 then 3 else 1) else 0

/-- `R` is unitary: `R R† = 1`. -/
theorem rGate_mul_conjTranspose : rGate * rGateᴴ = 1 :=
  mul_eq_one_comm.1 rGate_conjTranspose_mul_self

/-- Conjugation by `R` on a single qubit: `R X^x Z^z R† = i^{rPhase x z} X^z Z^{x + z}`. -/
theorem rGate_mul_xzMat_mul_conjTranspose (x z : F2) :
    rGate * xzMat x z * rGateᴴ = phaseChar (rPhase x z) • xzMat z (x + z) := by
  have h00 : xzMat 0 0 = 1 := by
    ext a b
    simp [xzMat_apply, Matrix.one_apply]
  have h11 : xzMat 1 1 = (-Complex.I) • sigmaY := by
    rw [sigmaY, smul_smul]
    simp
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one z with rfl | rfl
  · simp [rPhase, h00, rGate_mul_conjTranspose]
  · have h : rGate * xzMat 0 1 * rGateᴴ = Complex.I • xzMat 1 1 := rGate_conj_sigmaZ
    simpa [rPhase] using h
  · have h : rGate * xzMat 1 0 * rGateᴴ = xzMat 0 1 := rGate_conj_sigmaX
    simpa [rPhase] using h
  · rw [h11, Matrix.mul_smul, Matrix.smul_mul, rGate_conj_sigmaY]
    simp [rPhase, phaseChar_three]
    rfl

/-- The character `k ↦ i^k` turns sums into products. -/
theorem phaseChar_sum {ι : Type} (s : Finset ι) (f : ι → ZMod 4) :
    phaseChar (∑ j ∈ s, f j) = ∏ j ∈ s, phaseChar (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]

/-- The image of a Pauli operator under conjugation by `R^{⊗n}`: on each qubit
`X ↦ Z ↦ Y ↦ X`, with the phases of `rPhase`. -/
def rConj {ι : Type} [Fintype ι] (P : Pauli ι) : Pauli ι where
  x j := P.z j
  z j := P.x j + P.z j
  phase := P.phase + ∑ j, rPhase (P.x j) (P.z j)

/-- Conjugation by the transversal gate `R^{⊗n}` maps the Pauli operator `P` to `rConj P`. -/
theorem toMatrix_rConj {ι : Type} [Fintype ι] [DecidableEq ι] (P : Pauli ι) :
    toMatrix (rConj P) =
      piKron (fun _ : ι => rGate) * toMatrix P * (piKron (fun _ : ι => rGate))ᴴ := by
  rw [toMatrix_eq_smul_piKron, toMatrix_eq_smul_piKron, piKron_conjTranspose, Matrix.mul_smul,
    Matrix.smul_mul, piKron_mul, piKron_mul]
  simp_rw [rGate_mul_xzMat_mul_conjTranspose]
  rw [piKron_smul, smul_smul]
  congr 1
  simp only [rConj, AddChar.map_add_eq_mul, phaseChar_sum]

/-- `R^{⊗n}` is unitary. -/
theorem piKron_rGate_conjTranspose_mul_self {ι : Type} [Fintype ι] [DecidableEq ι] :
    (piKron (fun _ : ι => rGate))ᴴ * piKron (fun _ : ι => rGate) = 1 := by
  rw [piKron_conjTranspose, piKron_mul]
  simp [rGate_conjTranspose_mul_self]

/-! ### `R^{⊗5}` preserves the five-qubit code -/

/-- Conjugation by `R^{⊗5}` maps every stabilizer of the five-qubit code, with its sign, to a
stabilizer. -/
theorem exists_rConj_stabElt : ∀ b, ∃ b', rConj (stabElt b) = stabElt b' := by decide

/-- Distinct stabilizers have distinct images under conjugation by `R^{⊗5}`. -/
theorem rConj_stabElt_injective : Function.Injective fun b => rConj (stabElt b) := by
  intro b b'
  revert b b'
  decide

/-- Conjugation by `R^{⊗5}` fixes the code projector of the five-qubit code. -/
theorem piKron_rGate_mul_projector_mul_conjTranspose :
    piKron (fun _ : Fin 5 => rGate) * cyclic.projector * (piKron (fun _ : Fin 5 => rGate))ᴴ =
      cyclic.projector := by
  rw [projector_cyclic, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg _ ?_
  choose σ hσ using exists_rConj_stabElt
  have hinj : Function.Injective σ := fun b b' h =>
    rConj_stabElt_injective (by simp only [hσ, h])
  rw [← (Finite.injective_iff_bijective.1 hinj).sum_comp fun b => toMatrix (stabElt b)]
  exact Finset.sum_congr rfl fun b _ => by rw [← hσ, toMatrix_rConj]

/-- **`R^{⊗5}` is a valid gadget of the five-qubit code** (Gottesman, Section 13.5.3, from
eq. (13.38) to eq. (13.39)): it commutes with the code projector `Π₅`. -/
theorem piKron_rGate_mul_projector :
    piKron (fun _ : Fin 5 => rGate) * cyclic.projector =
      cyclic.projector * piKron (fun _ : Fin 5 => rGate) := by
  set U := piKron (fun _ : Fin 5 => rGate)
  calc U * cyclic.projector = U * cyclic.projector * (Uᴴ * U) := by
        rw [piKron_rGate_conjTranspose_mul_self, Matrix.mul_one]
    _ = U * cyclic.projector * Uᴴ * U := by simp only [Matrix.mul_assoc]
    _ = cyclic.projector * U := by rw [piKron_rGate_mul_projector_mul_conjTranspose]

/-! ### The logical action of `R^{⊗5}` -/

/-- **The logical gate of `R^{⊗5}` is `R`** (Gottesman, Section 13.5.3, eq. (13.38) with
`φ = 0`): decoding `R^{⊗5}` with the encoder of the transversal logical frame gives `R`, with
no global phase. -/
theorem decode_piKron_rGate (z : cyclicTransversalFrame.ZeroState) :
    toQubit ((cyclicTransversalFrame.encoderMatrix z)ᴴ * piKron (fun _ : Fin 5 => rGate) *
      cyclicTransversalFrame.encoderMatrix z) = rGate := by
  have h := decode_faceState z Complex.I
  rw [decode_projector] at h
  have h1 : (1 + 15 * Complex.I ^ 4) / 16 = 1 := by
    rw [Complex.I_pow_four]
    norm_num
  have h2 : (6 * Complex.I ^ 5 - 10 * Complex.I ^ 3) / 16 = Complex.I := by
    rw [show Complex.I ^ 5 = Complex.I ^ 4 * Complex.I by ring, Complex.I_pow_four,
      show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
    ring
  rw [show (fun _ : Fin 5 => rGate) = fun _ => faceState Complex.I from rfl, h, h1, h2,
    one_smul]
  rfl

/-- `R^{⊗5}` acts on the code space as its logical gate: `R^{⊗5} E = E (E† R^{⊗5} E)` for the
encoder `E` of the transversal logical frame (Gottesman, Section 13.5.3). -/
theorem piKron_rGate_mul_encoderMatrix (z : cyclicTransversalFrame.ZeroState) :
    piKron (fun _ : Fin 5 => rGate) * cyclicTransversalFrame.encoderMatrix z =
      cyclicTransversalFrame.encoderMatrix z *
        ((cyclicTransversalFrame.encoderMatrix z)ᴴ * piKron (fun _ : Fin 5 => rGate) *
          cyclicTransversalFrame.encoderMatrix z) := by
  set U := piKron (fun _ : Fin 5 => rGate)
  set E := cyclicTransversalFrame.encoderMatrix z
  calc U * E = U * cyclic.projector * E := by
        rw [Matrix.mul_assoc, projector_mul_encoderMatrix]
    _ = E * Eᴴ * U * E := by
        rw [piKron_rGate_mul_projector, ← encoderMatrix_mul_conjTranspose cyclicTransversalFrame z]
    _ = E * (Eᴴ * U * E) := by simp only [Matrix.mul_assoc]

/-! ### Eigenvalues of `R^{⊗5}` on projected face states -/

/-- `R |R+⟩ = e^{iπ/3} |R+⟩`, in projector form (Gottesman, eq. (13.31)). -/
theorem rGate_mul_projRPlus : rGate * projRPlus = zeta6 • projRPlus := by
  rw [rGate_eq_spectral, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, projRPlus_mul_self,
    projRMinus_mul_projRPlus, smul_zero, add_zero]

/-- `R |R-⟩ = e^{-iπ/3} |R-⟩`, in projector form (Gottesman, eq. (13.31)). -/
theorem rGate_mul_projRMinus : rGate * projRMinus = zeta6bar • projRMinus := by
  rw [rGate_eq_spectral, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, projRMinus_mul_self,
    projRPlus_mul_projRMinus, smul_zero, zero_add]

/-- `e^{5iπ/3} = e^{-iπ/3}`. -/
theorem zeta6_pow_five : zeta6 ^ 5 = zeta6bar := by
  linear_combination zeta6 ^ 2 * zeta6_pow_three - zeta6_sq - zeta6_add_zeta6bar

/-- `e^{-5iπ/3} = e^{iπ/3}`. -/
theorem zeta6bar_pow_five : zeta6bar ^ 5 = zeta6 := by
  linear_combination zeta6bar ^ 2 * zeta6bar_pow_three - zeta6bar_sq - zeta6_add_zeta6bar

/-- `e^{4iπ/3} e^{-iπ/3} = e^{iπ} = -1`. -/
theorem zeta6_pow_four_mul_zeta6bar : zeta6 ^ 4 * zeta6bar = -1 := by
  linear_combination zeta6 ^ 3 * zeta6_mul_zeta6bar + zeta6_pow_three

/-- `R^{⊗5}` acting after the code projector, on a product operator: it moves through `Π₅` and
acts sitewise. -/
theorem piKron_rGate_mul_projector_mul_piKron (B : Fin 5 → Matrix F2 F2 ℂ) :
    piKron (fun _ : Fin 5 => rGate) * (cyclic.projector * piKron B) =
      cyclic.projector * piKron (fun j => rGate * B j) := by
  rw [← Matrix.mul_assoc, piKron_rGate_mul_projector, Matrix.mul_assoc, piKron_mul]

/-- **Eqs. (13.38)–(13.40) for `|R+⟩`** (Gottesman, Section 13.5.3): with `φ = 0`,
`R^{⊗5} Π₅ |R+⟩^{⊗5} = e^{5iπ/3} Π₅ |R+⟩^{⊗5}` and `e^{5iπ/3} = e^{-iπ/3}`. -/
theorem piKron_rGate_mul_projector_mul_projRPlus :
    piKron (fun _ : Fin 5 => rGate) * (cyclic.projector * piKron (fun _ : Fin 5 => projRPlus)) =
      zeta6bar • (cyclic.projector * piKron (fun _ : Fin 5 => projRPlus)) := by
  rw [piKron_rGate_mul_projector_mul_piKron]
  simp_rw [rGate_mul_projRPlus]
  rw [piKron_smul, Matrix.mul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    zeta6_pow_five]

/-- **Eqs. (13.38)–(13.40) for `|R-⟩`** (Gottesman, Section 13.5.3): with `φ = 0`,
`R^{⊗5} Π₅ |R-⟩^{⊗5} = e^{-5iπ/3} Π₅ |R-⟩^{⊗5}` and `e^{-5iπ/3} = e^{iπ/3}`. -/
theorem piKron_rGate_mul_projector_mul_projRMinus :
    piKron (fun _ : Fin 5 => rGate) * (cyclic.projector * piKron (fun _ : Fin 5 => projRMinus)) =
      zeta6 • (cyclic.projector * piKron (fun _ : Fin 5 => projRMinus)) := by
  rw [piKron_rGate_mul_projector_mul_piKron]
  simp_rw [rGate_mul_projRMinus]
  rw [piKron_smul, Matrix.mul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    zeta6bar_pow_five]

/-- **One wrong input** (Gottesman, Section 13.5.3, before eq. (13.42)): for four inputs `|R+⟩`
and one `|R-⟩`, `R^{⊗5}` acts on the projected state by `e^{4iπ/3} e^{-iπ/3} = e^{iπ} = -1`. -/
theorem piKron_rGate_mul_projector_mul_oneError (k : Fin 5) :
    piKron (fun _ : Fin 5 => rGate) * (cyclic.projector *
        piKron (fun j => if j = k then projRMinus else projRPlus)) =
      (-1 : ℂ) •
        (cyclic.projector * piKron (fun j => if j = k then projRMinus else projRPlus)) := by
  have h : ∀ j, rGate * (if j = k then projRMinus else projRPlus) =
      (if j = k then zeta6bar else zeta6) • (if j = k then projRMinus else projRPlus) := by
    intro j
    split_ifs
    · exact rGate_mul_projRMinus
    · exact rGate_mul_projRPlus
  rw [piKron_rGate_mul_projector_mul_piKron]
  simp_rw [h]
  rw [piKron_smul, Matrix.mul_smul]
  congr 1
  fin_cases k <;> simp [Fin.prod_univ_five] <;> linear_combination zeta6_pow_four_mul_zeta6bar

/-- **A single wrong input is projected to zero** (Gottesman, eq. (13.42)): `Π₅` annihilates
four copies of `|R+⟩` and one `|R-⟩`, as an operator identity
`Π₅ (|R-⟩⟨R-| ⊗ |R+⟩⟨R+|^{⊗4}) = 0` (in any position). The operator `A` on the left-hand side
satisfies `tr (A† A) = tr (Π₅ ρ) = 0`, by the vanishing acceptance probability. -/
theorem projector_mul_oneError_eq_zero (k : Fin 5) :
    cyclic.projector * piKron (fun j => if j = k then projRMinus else projRPlus) = 0 := by
  set B := piKron (fun j => if j = k then projRMinus else projRPlus)
  have hB : B = piKron (fun j => faceState (if j = k then -invSqrt3 else invSqrt3)) :=
    congrArg piKron (funext fun j => by split_ifs <;> rfl)
  have hBH : Bᴴ = B := by
    rw [piKron_conjTranspose]
    congr 1
    funext j
    split_ifs
    · exact isSpectralFamily_projR.conjTranspose_eq true
    · exact isSpectralFamily_projR.conjTranspose_eq false
  have hBB : B * B = B := by
    rw [piKron_mul]
    congr 1
    funext j
    split_ifs
    · exact projRMinus_mul_self
    · exact projRPlus_mul_self
  have hPH : cyclic.projectorᴴ = cyclic.projector := by
    rw [StabCode.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix]
  have hPP : cyclic.projector * cyclic.projector = cyclic.projector := by
    rw [StabCode.projector_eq_projMatrix, Submodule.projMatrix_mul_self]
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, Matrix.conjTranspose_mul, hBH, hPH,
    Matrix.mul_assoc, ← Matrix.mul_assoc cyclic.projector, hPP, Matrix.trace_mul_comm,
    Matrix.mul_assoc, hBB, ← trace_oneError_mul_projector k, ← hB]
  exact Matrix.trace_mul_comm _ _

end FaceDistillation
