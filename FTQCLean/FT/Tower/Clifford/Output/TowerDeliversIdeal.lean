/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.Output.TowerDelivers

/-!
# The ideal delivered output of a tower

A family of output states of a tower delivers a state `ρ` with the tracking rule `fr`
(`FTQCLean.Tower.OutCirc.Delivers`) when its phase-point coefficients, for faults `F` at the noisy
record `s'`, are those of `ρ` conjugated by the frame `fr s'` plus the residual error, times the
probability of the ideal record `s' + flip F` (Gottesman `arXiv:1310.2984v3`, Section 6, lines
449–502). This file names the family that has these coefficients by construction: at every fault
and record it is `ρ` conjugated by that Pauli operator and scaled by that probability. It is the
output that the source's ancilla preparation leaves (Section 7, line 573: a small probability of
complete failure, plus local stochastic noise), for any tower with a tracking rule.

## Main definitions

* `FTQCLean.Tower.OutCirc.idealDelivered`: the ideal delivered output.

## Main statements

* `FTQCLean.Tower.OutCirc.ppCoef_idealDelivered`: its phase-point coefficients, for all faults.
* `FTQCLean.Tower.OutCirc.delivers_idealDelivered`: it delivers `ρ`.
* `FTQCLean.Tower.OutCirc.trace_idealDelivered`: its trace is the probability of the ideal record
  times the trace of `ρ`.
* `FTQCLean.Tower.OutCirc.posSemidef_idealDelivered`: it is positive semidefinite when `ρ` is.
-/

open Matrix Finset CSSInput ComplexOrder

namespace FTQCLean.Tower.OutCirc

variable {Out O : Type} [Fintype O] [DecidableEq O] (X : OutCirc Out O)
  (fr : (X.circ.Loc → F2) → Symp O F2) (ρ : Matrix (O → F2) (O → F2) ℂ)

/-- **The ideal delivered output of a tower** with tracking rule `fr`, for the state `ρ`
(Gottesman `arXiv:1310.2984v3`, Section 6, lines 449–502, and Section 7, line 573): with faults
`F` at the noisy record `s'`, the probability of the ideal record `s' + flip F` times `ρ`
conjugated by the Pauli operator of the frame `fr s'` plus the residual error at the ideal
record. -/
noncomputable def idealDelivered (F : X.circ.Loc → Symp X.circ.Q F2) (s' : X.circ.Loc → F2) :
    Matrix (O → F2) (O → F2) ℂ :=
  (X.circ.frag.recLaw (s' + X.circ.frag.flip F) : ℂ) •
    (Pauli.toMatrix (GenPauli.ofSymp (fr s' + X.residual fr F (s' + X.circ.frag.flip F)) :
        Pauli O) * ρ *
      (Pauli.toMatrix (GenPauli.ofSymp (fr s' + X.residual fr F (s' + X.circ.frag.flip F)) :
        Pauli O))ᴴ)

/-- **The coefficients of the ideal delivered output**: for all faults `F` and noisy records
`s'`, the probability of the ideal record `s' + flip F` times the coefficients of `ρ` shifted by
the bits of the frame `fr s'` plus the residual error at the ideal record. -/
theorem ppCoef_idealDelivered (F : X.circ.Loc → Symp X.circ.Q F2) (s' : X.circ.Loc → F2)
    (x z : O → Bool) :
    ppCoef (X.idealDelivered fr ρ F s') x z =
      (X.circ.frag.recLaw (s' + X.circ.frag.flip F) : ℂ) *
        ppCoef ρ (x + ofF (Symp.x (fr s' + X.residual fr F (s' + X.circ.frag.flip F))))
          (z + ofF (Symp.z (fr s' + X.residual fr F (s' + X.circ.frag.flip F)))) := by
  rw [idealDelivered, ppCoef_smul, ppCoef_pauli_conj]

/-- **The ideal delivered output delivers `ρ`** with the tracking rule `fr`. -/
theorem delivers_idealDelivered : X.Delivers (X.idealDelivered fr ρ) fr ρ :=
  fun F _ s' x z => X.ppCoef_idealDelivered fr ρ F s' x z

/-- **The trace of the ideal delivered output**: for all faults `F` and noisy records `s'`, the
probability of the ideal record `s' + flip F` times the trace of `ρ`. -/
theorem trace_idealDelivered (F : X.circ.Loc → Symp X.circ.Q F2) (s' : X.circ.Loc → F2) :
    (X.idealDelivered fr ρ F s').trace =
      (X.circ.frag.recLaw (s' + X.circ.frag.flip F) : ℂ) * ρ.trace := by
  rw [trace_eq_sum_ppCoef, trace_eq_sum_ppCoef, Finset.mul_sum]
  simp only [X.ppCoef_idealDelivered fr ρ F s', ← Finset.mul_sum]
  rw [sum_sum_add_right (fun x z => ppCoef ρ x z)]

/-- **The ideal delivered output of a positive semidefinite state is positive semidefinite**:
the probability of the ideal record is nonnegative, and a Pauli conjugate of a positive
semidefinite matrix is positive semidefinite. -/
theorem posSemidef_idealDelivered (hρ : ρ.PosSemidef) (F : X.circ.Loc → Symp X.circ.Q F2)
    (s' : X.circ.Loc → F2) : (X.idealDelivered fr ρ F s').PosSemidef := by
  refine (hρ.mul_mul_conjTranspose_same _).smul ?_
  rw [X.circ.frag.recLaw_eq_vecNormSq]
  exact_mod_cast vecNormSq_nonneg _

end FTQCLean.Tower.OutCirc
