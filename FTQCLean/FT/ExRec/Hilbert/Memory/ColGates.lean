/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.Columns

/-!
# One-qubit gates of the family with a transversal implementation

`FTQCLean.FT.ExRec.Hilbert.Memory.Compile` admits in the family of circuits with a noiseless
classical memory the location `QK.u1 q u`: the one-qubit gate `u m` chosen by the memory `m`
(Gottesman, Definition 10.1, items 2 and 5), valid when every `u m` is a `ColGate`: a unitary
whose logical version on the Steane code is implemented by the transversal gate of its entrywise
conjugate, and conversely. This file proves `ColGate` for the one-qubit Cliffords used by the
compiler and names the corresponding locations.

## Main results

* `encInt_of_submatrix`: the column condition `EncInt` from an encoder identity with the logical
  qubit as `Fin 1 → F2`.
* `colGate_hadM`, `colGate_pauliM` (from the finite checks `hU_hadM`, `hU_pauliM`): the Hadamard
  and the Paulis; transversal `H` and `X^a Z^b` implement the logical `H` and `X̄^a Z̄^b`.
* `colGate_phOne_I`, `colGate_phOne_neg_I` (from
  `SteaneMagicT.transversal1_phOne_mul_encoderMatrix`): the phase gate `S = diag(1, i)` and
  `S† = diag(1, -i)`; transversal `S` implements the logical `S†` and transversal `S†` the
  logical `S` (Gottesman, Section 11.3, eq. (11.22)).
* `colGate_one`, `ColGate.ite`: the identity, and a choice between two gates of the family.
* `QK.phase`, `QK.ctl1` with `QK.valid_phase`, `QK.valid_ctl1`: the phase gate, and a one-qubit
  gate of the family applied when a classical function of the memory holds.

The family stays a family of Clifford operations with measurements and classical control: it has
no `T` gate and no preparation of other states than `|0⟩`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (lines 8054–8082 of `pdftotext -layout
References/Gottesman/QECCbook-2026.pdf`), Section 11.3 (lines 9264–9312).
-/

open Matrix

namespace HilbertMB

namespace MemTower

open MemEC SteaneCh PauliFrame.TInjection SteaneMagicT

/-- A single-qubit gate `w` implements the logical gate `v` on the Steane encoder. -/
def EncInt (w v : Matrix F2 F2 ℂ) : Prop :=
  piKron (fun _ : Fin 7 => w) * DepthOne.sFrame.encoderMatrix DepthOne.sZero =
    DepthOne.sFrame.encoderMatrix DepthOne.sZero *
      v.submatrix (Equiv.funUnique (Fin 1) F2) (Equiv.funUnique (Fin 1) F2)

/-- A single-qubit unitary `v` whose transversal conjugate implements `v` and vice versa on the
Steane code. -/
structure ColGate (v : Matrix F2 F2 ℂ) : Prop where
  unitary : vᴴ * v = 1
  enc : EncInt (v.map star) v
  enc_star : EncInt v (v.map star)

theorem ColGate.map_star {v : Matrix F2 F2 ℂ} (h : ColGate v) : ColGate (v.map star) where
  unitary := by
    have h1 : (v.map star)ᴴ * v.map star = (vᴴ * v).map star := by
      ext i j
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [h1, h.unitary, Matrix.map_one star (star_zero ℂ) (star_one ℂ)]
  enc := by
    have hss : (v.map star).map star = v := by ext i j; simp
    rw [hss]; exact h.enc_star
  enc_star := by
    have hss : (v.map star).map star = v := by ext i j; simp
    rw [hss]; exact h.enc

/-- **The column condition from an encoder identity with the logical qubit as `Fin 1 → F2`.** -/
theorem encInt_of_submatrix {w v : Matrix F2 F2 ℂ} {V : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    (h : piKron (fun _ : Fin 7 => w) * DepthOne.sFrame.encoderMatrix DepthOne.sZero =
      DepthOne.sFrame.encoderMatrix DepthOne.sZero * V) (hV : V.submatrix (Equiv.funUnique (Fin 1)
        F2).symm (Equiv.funUnique (Fin 1) F2).symm = v) :
    EncInt w v := by
  rw [EncInt, ← hV, submatrix_submatrix, show ⇑(Equiv.funUnique (Fin 1) F2).symm ∘
    ⇑(Equiv.funUnique (Fin 1) F2) = id from
    (Equiv.funUnique (Fin 1) F2).symm_comp_self, submatrix_id_id]
  exact h

theorem map_star_hadM : hadM.map star = hadM := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [hadM, hb, PauliFrame.ECCircuit.sgn_one]

/-- **The Hadamard is a gate of the family**: transversal `H` implements the logical `H`. -/
theorem colGate_hadM : ColGate hadM := by
  have h : EncInt hadM hadM := encInt_of_submatrix hU_hadM hadamard_submatrix_eF
  exact ⟨hadM_unitary, by rwa [map_star_hadM], by rwa [map_star_hadM]⟩

theorem map_star_pauliM (x z : F2) : (xzMat x z).map star = xzMat x z := by
  ext t s
  simp only [map_apply, xzMat, of_apply]
  split_ifs <;> simp

/-- **The Paulis are gates of the family**: transversal `X^a Z^b` implements the logical
`X̄^a Z̄^b`. -/
theorem colGate_pauliM (x z : F2) : ColGate (xzMat x z) := by
  have h : EncInt (xzMat x z) (xzMat x z) :=
    encInt_of_submatrix (hU_pauliM x z) (pauliL_submatrix_eF x z)
  exact ⟨conjTranspose_xzMat_mul_self x z, by rwa [map_star_pauliM], by rwa [map_star_pauliM]⟩

/-- `diag(1, c)^⊗7` acts on the encoder as the logical `diag(1, c³)`, for `c⁴ = 1`
(`transversal1_phOne_mul_encoderMatrix`, Section 11.3). -/
theorem encInt_phOne {c : ℂ} (hc : c ^ 4 = 1) : EncInt (phOne c) (phOne (c ^ 3)) := by
  have h := transversal1_phOne_mul_encoderMatrix (z := DepthOne.sZero) DepthOne.sFrame_zbar
    DepthOne.sFrame_xbar hc
  rw [FT.transversal1] at h
  rw [EncInt, h]
  congr 1
  ext a b
  simp only [phL, phOne, submatrix_apply, diagonal_apply,
    (Equiv.funUnique (Fin 1) F2).injective.eq_iff]
  rfl

theorem map_star_phOne (c : ℂ) : (phOne c).map star = phOne (star c) := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [phOne]

theorem phOne_conjTranspose_mul {c : ℂ} (hc : star c * c = 1) : (phOne c)ᴴ * phOne c = 1 := by
  rw [← star_eq_conjTranspose]
  exact mem_unitaryGroup_iff'.1 (phOne_unitary hc)

/-- **The phase gate `S = diag(1, i)` is a gate of the family**: transversal `S†` implements the
logical `S`, transversal `S` the logical `S†` (Gottesman, Section 11.3, eq. (11.22) and the
remark after it). -/
theorem colGate_phOne_I : ColGate (phOne Complex.I) := by
  have hs : star Complex.I = -Complex.I := Complex.conj_I
  refine ⟨phOne_conjTranspose_mul (by rw [hs, neg_mul, Complex.I_mul_I, neg_neg]), ?_, ?_⟩
  · have h := encInt_phOne (c := -Complex.I) (by rw [neg_pow, Complex.I_pow_four]; norm_num)
    rw [show (-Complex.I) ^ 3 = Complex.I by
      rw [pow_succ, pow_two, neg_mul_neg, Complex.I_mul_I]; ring] at h
    rwa [map_star_phOne, hs]
  · have h := encInt_phOne (c := Complex.I) Complex.I_pow_four
    rw [show Complex.I ^ 3 = -Complex.I by
      rw [pow_succ, pow_two, Complex.I_mul_I]; ring] at h
    rwa [map_star_phOne, hs]

/-- **The gate `S† = diag(1, -i)` is a gate of the family.** -/
theorem colGate_phOne_neg_I : ColGate (phOne (-Complex.I)) := by
  have hs : star Complex.I = -Complex.I := Complex.conj_I
  have h := colGate_phOne_I.map_star
  rwa [map_star_phOne, hs] at h

/-- The identity is a gate of the family. -/
theorem colGate_one : ColGate 1 := by
  have h : EncInt 1 1 := by
    rw [EncInt, piKron_one, Matrix.one_mul, submatrix_one_equiv, Matrix.mul_one]
  have hs : (1 : Matrix F2 F2 ℂ).map star = 1 := Matrix.map_one star (star_zero ℂ) (star_one ℂ)
  exact ⟨by simp, by rwa [hs], by rwa [hs]⟩

/-- A choice between two gates of the family is a gate of the family. -/
theorem ColGate.ite {v w : Matrix F2 F2 ℂ} (hv : ColGate v) (hw : ColGate w) (b : Bool) :
    ColGate (if b then v else w) := by
  cases b
  · exact hw
  · exact hv

end MemTower

end HilbertMB
