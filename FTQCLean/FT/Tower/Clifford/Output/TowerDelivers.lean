/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Inputs.Encoded
import FTQCLean.FT.Tower.CSS.Inputs.TowerOutCoef

/-!
# Delivered outputs of a tower

A tower whose tracking rule prepares a state `ρ` leaves on its output qubits, with faults `F` at
the noisy record `s'`, the probability of the ideal record `s' + flip F` times `ρ` conjugated by
the frame `fr s'` plus the residual error at the ideal record (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 449–502; `FTQCLean.Tower.OutCirc.ppCoef_towerOut`). When a CSS circuit is fed by
the tower, only this form of the phase-point coefficients of the output is used.

This file names that form for an arbitrary family of output states: a family `out F s'`
**delivers** `ρ` with the tracking rule `fr` (`FTQCLean.Tower.OutCirc.Delivers`) if, for faults
acting on the qubits of their locations, its coefficients are those above. The output state of
the circuit itself delivers `ρ` when the tracking rule prepares `ρ`
(`FTQCLean.Tower.OutCirc.Prepares.delivers`). The family may also be a state that the circuit
does not compute, such as the output of a circuit whose input contains a supplied state.

## Main definitions

* `FTQCLean.Tower.OutCirc.Delivers`: a family of output states delivers `ρ`.

## Main statements

* `FTQCLean.Tower.OutCirc.Prepares.delivers`: the output of a circuit that prepares `ρ` delivers
  `ρ`.
* `FTQCLean.Tower.OutCirc.Delivers.trace`: the trace of a delivered output is the probability of
  the ideal record times the trace of `ρ`.
-/

open Matrix Finset CSSInput

namespace FTQCLean.Tower.OutCirc

variable {Out O : Type} [Fintype O] [DecidableEq O] {X : OutCirc Out O}

/-- **A family of output states delivers `ρ`** with the tracking rule `fr` (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 449–502): for faults `F` acting on the qubits of their
locations and every noisy record `s'`, the phase-point coefficients of `out F s'` are the
probability of the ideal record `s' + flip F` times the coefficients of `ρ` shifted by the bits
of the frame `fr s'` plus the residual error at the ideal record. -/
def Delivers (X : OutCirc Out O)
    (out : (X.circ.Loc → Symp X.circ.Q F2) → (X.circ.Loc → F2) →
      Matrix (O → F2) (O → F2) ℂ)
    (fr : (X.circ.Loc → F2) → Symp O F2) (ρ : Matrix (O → F2) (O → F2) ℂ) : Prop :=
  ∀ F : X.circ.Loc → Symp X.circ.Q F2,
    (∀ l, Symp.support (F l) ⊆ (X.circ.frag.op l).support) → ∀ s' x z,
      ppCoef (out F s') x z = (X.circ.frag.recLaw (s' + X.circ.frag.flip F) : ℂ) *
        ppCoef ρ (x + ofF (Symp.x (fr s' + X.residual fr F (s' + X.circ.frag.flip F))))
          (z + ofF (Symp.z (fr s' + X.residual fr F (s' + X.circ.frag.flip F))))

/-- **The output of a circuit that prepares `ρ` delivers `ρ`** (Gottesman `arXiv:1310.2984v3`,
Section 6, lines 449–502): the faulted output state of the circuit, at every noisy record. -/
theorem Prepares.delivers {fr : (X.circ.Loc → F2) → Symp O F2}
    {ρ : Matrix (O → F2) (O → F2) ℂ} (h : X.Prepares fr ρ) : X.Delivers X.towerOut fr ρ :=
  fun F _ s' x z => ppCoef_towerOut X h F s' x z

/-- **The trace of a delivered output**: for faults acting on the qubits of their locations, the
trace of the output at the noisy record `s'` is the probability of the ideal record
`s' + flip F` times the trace of `ρ`. -/
theorem Delivers.trace {out : (X.circ.Loc → Symp X.circ.Q F2) → (X.circ.Loc → F2) →
      Matrix (O → F2) (O → F2) ℂ} {fr : (X.circ.Loc → F2) → Symp O F2}
    {ρ : Matrix (O → F2) (O → F2) ℂ} (h : X.Delivers out fr ρ)
    {F : X.circ.Loc → Symp X.circ.Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ (X.circ.frag.op l).support)
    (s' : X.circ.Loc → F2) :
    (out F s').trace = (X.circ.frag.recLaw (s' + X.circ.frag.flip F) : ℂ) * ρ.trace := by
  rw [trace_eq_sum_ppCoef, trace_eq_sum_ppCoef, Finset.mul_sum]
  simp only [h F hF s', ← Finset.mul_sum]
  rw [sum_sum_add_right (fun x z => ppCoef ρ x z)]

end FTQCLean.Tower.OutCirc
