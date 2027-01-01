/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.CNOT.Born

/-!
# Measurement errors as flips of the recorded outcome

Zhou et al., arXiv:2406.17653v2, SI Theorem 10, assume local stochastic noise on every location,
measurements included: a faulty measurement reports the flipped outcome and leaves the state as
the ideal measurement does. The stabilizer circuits of `FT/AlgorithmicFT/Decoder/StabRecord.lean`
have gates, Pauli measurements and Pauli faults. A measurement error is the block
`fault μ Q, meas P, fault μ Q` (`AFT.FOp.measFlip`) for any Pauli `Q` anticommuting with `P`:
when `μ` fires, the outcome is flipped and the state after the block is the state after the ideal
measurement with that outcome.

## Main results

* `AFT.FOp.faultFlip_measFlip`: the block flips exactly its own outcome, by `e μ`.
* `AFT.FOp.simP_measFlip`, `AFT.FOp.probR_measFlip`: **the semantics of a measurement error**:
  the outcome law of the circuit with the block is the outcome law of the circuit with the ideal
  measurement, with the recorded outcome flipped by `e μ`.
* `AFT.LOp.circ_trip`: the labelled readout block `LOp.trip` is such a block.
* `AFT.CNOTCircuit.anti_pivot_Z`, `AFT.CNOTCircuit.anti_pivot_X`: the readout faults of a
  transversal CNOT circuit (`AFT.CNOTCircuit.zRound`, `AFT.CNOTCircuit.xRound`) are such blocks,
  with `Q` the single-qubit Pauli on the pivot; so they are true measurement errors. Every
  Pauli `Q` anticommuting with the check gives the same law.
-/

open Matrix Pauli

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace AFT

namespace FOp

variable {ι Mech : Type*} [Fintype ι] [DecidableEq ι]

/-- **A faulty measurement of `P`** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10, noise on
measurement locations): the Pauli `Q` (anticommuting with `P`) before and after the measurement,
both applied when the mechanism `μ` fires. -/
abbrev measFlip (μ : Mech) (P Q : Pauli ι) : List (FOp ι Mech) :=
  [fault μ Q, meas P, fault μ Q]

/-- **The block flips only its own outcome.** For `Q` anticommuting with `P`, the record flips of
the faults of the block followed by `C` are the flip `e μ` of the outcome of the block and the
record flips of `C`. -/
theorem faultFlip_measFlip (e : Mech → F2) (μ : Mech) {P Q : Pauli ι} (hQ : StabRecord.anti Q P = 1)
    (C : List (FOp ι Mech)) :
    faultFlip e (measFlip μ P Q ++ C) =
      (Fin.cons (e μ) (faultFlip e C) : Fin (nMeas C + 1) → F2) := by
  change e μ • (Fin.cons (StabRecord.anti Q P) (flipVec C Q) : Fin (nMeas C + 1) → F2) +
      Fin.cons 0 (e μ • flipVec C Q + faultFlip e C) = _
  rw [hQ]
  refine Fin.cases ?_ (fun i => ?_) |> funext
  · simp
  · simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
    rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- With no fault, the faults of a block are skipped. -/
theorem simP_zero_measFlip (μ : Mech) (P Q : Pauli ι) (C : List (FOp ι Mech))
    (S : Subgroup (Pauli ι)) (v : Fin (nMeas C + 1) → F2) :
    simP 0 (measFlip μ P Q ++ C) S v = simP 0 (meas P :: C) S v := by
  simp only [simP, toStab, List.cons_append, List.nil_append, Pi.zero_apply, zero_ne_one,
    ↓reduceIte]
  rfl

/-- **The semantics of a measurement error** (Zhou et al., arXiv:2406.17653v2, SI Theorem 10,
noise on measurement locations). For `Q` anticommuting with `P`, the outcome probabilities
computed by the stabilizer simulation of the circuit with the faulty measurement block are those
of the circuit with the ideal measurement of `P`, with the recorded outcome of `P` flipped by
`e μ`: the fault flips the record and nothing else. -/
theorem simP_measFlip (e : Mech → F2) (μ : Mech) {P Q : Pauli ι} (hQ : StabRecord.anti Q P = 1)
    (C : List (FOp ι Mech)) (S : Subgroup (Pauli ι)) (v : Fin (nMeas C + 1) → F2) :
    simP e (measFlip μ P Q ++ C) S v =
      simP e (meas P :: C) S (v + (Fin.cons (e μ) 0 : Fin (nMeas C + 1) → F2)) := by
  refine (simP_eq_simP_zero e (measFlip μ P Q ++ C) S v).trans ?_
  refine Eq.trans ?_ (simP_eq_simP_zero e (meas P :: C) S _).symm
  have h1 := faultFlip_measFlip e μ hQ C
  have h2 : faultFlip e (meas P :: C) =
      (Fin.cons 0 (faultFlip e C) : Fin (nMeas C + 1) → F2) := rfl
  have h3 : (v + Fin.cons (e μ) (faultFlip e C) : Fin (nMeas C + 1) → F2) =
      v + Fin.cons (e μ) 0 + Fin.cons 0 (faultFlip e C) := by
    rw [add_assoc]
    congr 1
    refine funext (Fin.cases ?_ fun i => ?_) <;> simp
  erw [h1, h2, simP_zero_measFlip]
  congr 1

/-- **The Born-rule probability form of a measurement error**: `probR` of the circuit with the
faulty measurement block is `probR` of the circuit with the ideal measurement, at the record with
the outcome flipped by `e μ` (Zhou et al., arXiv:2406.17653v2, SI Theorem 10). -/
theorem probR_measFlip (e : Mech → F2) (μ : Mech) {P Q : Pauli ι} (hQ : StabRecord.anti Q P = 1)
    (C : List (FOp ι Mech)) (S : Subgroup (Pauli ι)) (v : Fin (nMeas C + 1) → F2) :
    probR e (measFlip μ P Q ++ C) S v =
      probR e (meas P :: C) S (v + (Fin.cons (e μ) 0 : Fin (nMeas C + 1) → F2)) := by
  unfold probR
  rw [simP_measFlip e μ hQ]

end FOp

/-- **The labelled readout block is a faulty measurement**: erasing the labels of
`LOp.trip ℓ P μ Q` gives `FOp.measFlip μ P Q` (Zhou et al., arXiv:2406.17653v2, SI Theorem 10). -/
theorem LOp.circ_trip {ι Mech Lbl : Type*} (ℓ : Lbl) (P : Pauli ι) (μ : Mech) (Q : Pauli ι) :
    LOp.circ (LOp.trip ℓ P μ Q) = FOp.measFlip μ P Q :=
  rfl

namespace CNOTCircuit

variable {B : ℕ} {ι κX κZ LX LZ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κX]
  [DecidableEq κX] [Fintype κZ] [DecidableEq κZ] [Fintype LX] [DecidableEq LX] [Fintype LZ]
  [DecidableEq LZ] {C : CNOTCircuit B ι κX κZ LX LZ}

/-- **The readout fault of a `Z` check is a measurement error.** The single-qubit `X` on the
pivot of the check anticommutes with the check, so the readout block of `zRound` is a faulty
measurement in the sense of `AFT.FOp.simP_measFlip` (Zhou et al., arXiv:2406.17653v2, SI
Theorem 10, noise on measurement locations). -/
theorem anti_pivot_Z (π : C.Pivots) (b : Fin B) (j : κZ) :
    StabRecord.anti (GenPauli.X (b, π.pZ j) : Pauli (Fin B × ι))
      (GenPauli.ofZ (blockVec b (C.HZ j))) = 1 := by
  rw [StabRecord.anti, form_X_ofZ_blockVec, π.hZ]

/-- **The readout fault of an `X` check is a measurement error**: the single-qubit `Z` on the
pivot anticommutes with the check (Zhou et al., arXiv:2406.17653v2, SI Theorem 10). -/
theorem anti_pivot_X (π : C.Pivots) (b : Fin B) (k : κX) :
    StabRecord.anti (GenPauli.Z (b, π.pX k) : Pauli (Fin B × ι))
      (GenPauli.ofX (blockVec b (C.HX k))) = 1 := by
  rw [StabRecord.anti, form_Z_ofX_blockVec, π.hX]

end CNOTCircuit

end AFT
