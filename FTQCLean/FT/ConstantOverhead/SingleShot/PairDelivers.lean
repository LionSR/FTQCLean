/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.PairTower
import FTQCLean.FT.Tower.Register.Circuit
import FTQCLean.FT.Tower.Clifford.Output.TowerDeliversIdeal

/-!
# Delivered outputs of a tower of ancilla pairs

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–502) teleports the logical gates through
ancilla pairs prepared by towers, and Section 7, line 573, states what such a tower leaves: "a
small probability of complete failure of the ancilla, plus local stochastic noise". A tower of
pairs (`FTQCLean.Tower.PairTower`) carries its own residual error. This file states what it means
for a family of output states of the tower to deliver a state `ρ` with that residual: for faults
`F` at the noisy record `s'`, the phase-point coefficients of the output are the probability of
the ideal record `s' + flip F` times those of `ρ`, shifted by the frame `fr s'` plus the residual
error at the ideal record. For the default residual this is delivery by the circuit
(`FTQCLean.Tower.OutCirc.Delivers`).

The family that has these coefficients by construction is the ideal family: at every fault and
record, `ρ` conjugated by that Pauli operator and scaled by that probability. A family of outputs
(`FTQCLean.Tower.PairTower.IsOutput`) is positive semidefinite, and for faults acting on the qubits
of their locations its traces over the noisy records sum to `1`. The ideal family of a density
matrix and the output state of a circuit that prepares a density matrix are families of outputs.

## Main definitions

* `FTQCLean.Tower.PairTower.Delivers`: a family of output states delivers `ρ` with the residual
  of the tower.
* `FTQCLean.Tower.PairTower.ideal`: the ideal family of outputs of a tower for a state `ρ`.
* `FTQCLean.Tower.PairTower.IsOutput`: a family of outputs.

## Main statements

* `FTQCLean.Tower.PairTower.Delivers.of_outCirc`: for the default residual, delivery by the
  circuit is delivery by the tower.
* `FTQCLean.Tower.PairTower.Delivers.trace`: the trace of a delivered output is the probability of
  the ideal record times the trace of `ρ`.
* `FTQCLean.Tower.PairTower.delivers_ideal`: the ideal family delivers `ρ`.
* `FTQCLean.Tower.PairTower.ideal_eq_idealDelivered`: for the default residual it is the ideal
  delivered output of the circuit.
* `FTQCLean.Tower.PairTower.isOutput_ideal`, `FTQCLean.Tower.PairTower.isOutput_towerOut`: the
  ideal family of a density matrix and the output state of a circuit that prepares a density
  matrix are families of outputs.
-/

open Matrix Finset CSSInput ComplexOrder

namespace FTQCLean.Tower

/-- **The ideal record law, shifted, sums to one**: for every shift `f` of the records,
`∑ s, P(s + f) = 1`. -/
theorem Frag.sum_recLaw_add_right {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)
    (f : P.Loc → F2) : ∑ s, (P.recLaw (s + f) : ℂ) = 1 := by
  refine (Equiv.sum_comp (Equiv.addRight f) fun s => (P.recLaw s : ℂ)).trans ?_
  rw [← Complex.ofReal_sum, P.sum_recLaw, Complex.ofReal_one]

namespace PairTower

variable {Out P : Type} [Fintype P] [DecidableEq P]

/-- **A family of output states delivers `ρ`** with the residual of the tower `Z` (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 449–502): for faults `F` acting on the qubits of their
locations and every noisy record `s'`, the phase-point coefficients of `out F s'` are the
probability of the ideal record `s' + flip F` times the coefficients of `ρ` shifted by the bits
of the frame `fr s'` plus the residual error `Z.res F (s' + flip F)` at the ideal record. -/
def Delivers (Z : PairTower Out P)
    (out : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ) (ρ : Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ) : Prop :=
  ∀ F : Z.out.circ.Loc → Symp Z.out.circ.Q F2,
    (∀ l, Symp.support (F l) ⊆ (Z.out.circ.frag.op l).support) → ∀ s' x z,
      ppCoef (out F s') x z = (Z.out.circ.frag.recLaw (s' + Z.out.circ.frag.flip F) : ℂ) *
        ppCoef ρ (x + ofF (Symp.x (Z.fr s' + Z.res F (s' + Z.out.circ.frag.flip F))))
          (z + ofF (Symp.z (Z.fr s' + Z.res F (s' + Z.out.circ.frag.flip F))))

variable {Z : PairTower Out P}
  {out : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
    Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ} {ρ : Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ}

/-- **Delivery by the circuit is delivery by the tower** when the residual of the tower is the
residual of its circuit. -/
theorem Delivers.of_outCirc (hres : Z.res = Z.out.residual Z.fr)
    (h : Z.out.Delivers out Z.fr ρ) : Z.Delivers out ρ := fun F hF s' x z => by
  rw [h F hF s' x z, hres]

/-- **The trace of a delivered output**: for faults acting on the qubits of their locations, the
trace of the output at the noisy record `s'` is the probability of the ideal record
`s' + flip F` times the trace of `ρ`. -/
theorem Delivers.trace (h : Z.Delivers out ρ) {F : Z.out.circ.Loc → Symp Z.out.circ.Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ (Z.out.circ.frag.op l).support) (s' : Z.out.circ.Loc → F2) :
    (out F s').trace = (Z.out.circ.frag.recLaw (s' + Z.out.circ.frag.flip F) : ℂ) * ρ.trace := by
  rw [trace_eq_sum_ppCoef, trace_eq_sum_ppCoef, Finset.mul_sum]
  simp only [h F hF s', ← Finset.mul_sum]
  rw [sum_sum_add_right (fun x z => ppCoef ρ x z)]

variable (Z ρ) in
/-- **The ideal family of outputs of a tower** for the state `ρ` (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 449–502, and Section 7, line 573): with faults `F` at the noisy record `s'`, the
probability of the ideal record `s' + flip F` times `ρ` conjugated by the Pauli operator of the
frame `fr s'` plus the residual error of the tower at the ideal record. -/
noncomputable def ideal (F : Z.out.circ.Loc → Symp Z.out.circ.Q F2) (s' : Z.out.circ.Loc → F2) :
    Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ :=
  (Z.out.circ.frag.recLaw (s' + Z.out.circ.frag.flip F) : ℂ) •
    (Pauli.toMatrix (GenPauli.ofSymp (Z.fr s' + Z.res F (s' + Z.out.circ.frag.flip F)) :
        Pauli (P ⊕ P)) * ρ *
      (Pauli.toMatrix (GenPauli.ofSymp (Z.fr s' + Z.res F (s' + Z.out.circ.frag.flip F)) :
        Pauli (P ⊕ P)))ᴴ)

variable (Z ρ) in
/-- **The ideal family delivers `ρ`** with the residual of the tower. -/
theorem delivers_ideal : Z.Delivers (Z.ideal ρ) ρ := fun F _ s' x z => by
  rw [ideal, ppCoef_smul, ppCoef_pauli_conj]

variable (ρ) in
/-- **For the default residual the ideal family is the ideal delivered output of the circuit**
(`OutCirc.idealDelivered`). -/
theorem ideal_eq_idealDelivered (hres : Z.res = Z.out.residual Z.fr) :
    Z.ideal ρ = Z.out.idealDelivered Z.fr ρ := by
  funext F s'
  rw [ideal, OutCirc.idealDelivered, hres]

/-- **A family of outputs of a tower**: every output is positive semidefinite, and for faults
acting on the qubits of their locations the traces of the outputs over the noisy records sum to
`1`. -/
structure IsOutput (Z : PairTower Out P)
    (out : (Z.out.circ.Loc → Symp Z.out.circ.Q F2) → (Z.out.circ.Loc → F2) →
      Matrix (P ⊕ P → F2) (P ⊕ P → F2) ℂ) : Prop where
  /-- Every output is positive semidefinite. -/
  psd : ∀ F s', (out F s').PosSemidef
  /-- For faults acting on the qubits of their locations the traces sum to `1`. -/
  sum_trace : ∀ F : Z.out.circ.Loc → Symp Z.out.circ.Q F2,
    (∀ l, Symp.support (F l) ⊆ (Z.out.circ.frag.op l).support) → ∑ s', (out F s').trace = 1

/-- **The ideal family of a density matrix is a family of outputs**: a Pauli conjugate of a
positive semidefinite matrix scaled by a probability is positive semidefinite, and the traces are
the probabilities of the ideal records. -/
theorem isOutput_ideal (hρ : MTower.IsDensity ρ) : Z.IsOutput (Z.ideal ρ) where
  psd F s' := by
    refine (hρ.psd.mul_mul_conjTranspose_same _).smul ?_
    rw [Z.out.circ.frag.recLaw_eq_vecNormSq]
    exact_mod_cast vecNormSq_nonneg _
  sum_trace F hF := by
    simp only [(delivers_ideal Z ρ).trace hF, hρ.trace_eq, mul_one]
    exact Z.out.circ.frag.sum_recLaw_add_right _

/-- **The output state of a circuit that prepares a density matrix is a family of outputs**: the
output at the noisy record `s'`, conjugated by the frame `fr s'`, is the probability of the ideal
record times a Pauli conjugate of `ρ` (`OutCirc.towerOut_of_prepares`), and its trace is that
probability (`OutCirc.Delivers.trace`). -/
theorem isOutput_towerOut (h : Z.out.Prepares Z.fr ρ) (hρ : MTower.IsDensity ρ) :
    Z.IsOutput Z.out.towerOut where
  psd F s' := by
    have e : Z.out.towerOut F s' =
        Pauli.toMatrix (GenPauli.ofSymp (Z.fr s') : Pauli (P ⊕ P))⁻¹ *
          (Pauli.toMatrix (GenPauli.ofSymp (Z.fr s') : Pauli (P ⊕ P)) * Z.out.towerOut F s' *
            (Pauli.toMatrix (GenPauli.ofSymp (Z.fr s') : Pauli (P ⊕ P)))ᴴ) *
          (Pauli.toMatrix (GenPauli.ofSymp (Z.fr s') : Pauli (P ⊕ P))⁻¹)ᴴ := by
      rw [pauli_conj_conj, inv_mul_cancel, map_one]
      simp
    rw [e, Z.out.towerOut_of_prepares h]
    refine PosSemidef.mul_mul_conjTranspose_same ?_ _
    refine (hρ.psd.mul_mul_conjTranspose_same _).smul ?_
    rw [Z.out.circ.frag.recLaw_eq_vecNormSq]
    exact_mod_cast vecNormSq_nonneg _
  sum_trace F hF := by
    simp only [h.delivers.trace hF, hρ.trace_eq, mul_one]
    exact Z.out.circ.frag.sum_recLaw_add_right _

end PairTower

end FTQCLean.Tower
