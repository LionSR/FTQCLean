/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.QuantumRecordInstrument
import FTQCLean.FT.Tower.Clifford.PhaseCircuit

/-!
# The Kraus family of a Clifford circuit with Pauli faults

A Clifford circuit `STower.Circuit` with Pauli faults `F` at its locations is one Kraus family on
its qubits, with an operator for every branch of outcomes; its record is the classical record of
the circuit. The Born-rule distributions of `FTQCLean.FT.Tower.Clifford.PhaseCircuit` are the traces
of the recorded outputs of this family on the state `|0…0⟩`.

## Main definitions

* `STower.Circuit.kraus`: the Kraus family of the circuit with the Pauli faults `F`.

## Main results

* `STower.Circuit.isTP_kraus`: it is trace preserving.
* `STower.Circuit.recDist_eq_trace_outcome`: the distribution of the record is the trace of the
  recorded output.
* `STower.Circuit.bornLaw_eq_trace_outcome`: the same for the outcome distribution.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 2.3, 6.1 and 10.1.
-/

open Finset Matrix
open CSSTower HTower
open FTQCLean.RecordedKraus (branch branch_matrixUnit outcome)

/-- The probability of a recorded value is the sum of the probabilities of its branches. -/
theorem FTQCLean.RecordedKraus.trace_outcome {A B R : Type} [Fintype A] [Fintype B]
    [DecidableEq R] (K : KrausFamily A B) (report : K.Index → R) (ρ : Matrix A A ℂ) (f : R) :
    (outcome K report ρ f).trace =
      ∑ k, if report k = f then (branch K ρ k).trace else 0 := by
  rw [outcome, Matrix.trace_sum, Finset.sum_filter]

namespace STower.Circuit

variable {Out : Type} (C : Circuit Out)

/-- **The Kraus family of a Clifford circuit with the Pauli faults `F`**: the operator of every
branch `m` of outcomes. -/
noncomputable def kraus (F : C.L → Fault) : KrausFamily (C.Q → F2) (C.Q → F2) :=
  ⟨C.L → Bool, C.krausOf F⟩

/-- The state `|0…0⟩` in which the qubits start. -/
def zeroState : Matrix (C.Q → F2) (C.Q → F2) ℂ :=
  Matrix.single 0 0 1

/-- The Heisenberg evolution of the identity, without a character on the record, is the
identity. -/
theorem heis_false (F : C.L → Fault) : C.heis F (fun _ => false) = some (0, 0, 0) := by
  have hz : (fun _ => false : C.L → Bool) ⬝ᵥ crec C.basis (frun C.basis C.had C.ph F C.prog 0) +
      spair (frun C.basis C.had C.ph F C.prog 0) ((0, 0, 0) : PV C.Q) = false := by
    simp [spair, dotProduct]
  rw [heis, sback_frame _ _ _ _ _ _ _ C.nodup, sback_one, hz, show sgn4 false = 0 from rfl,
    addPh_zero]

/-- **The Kraus family of a circuit is trace preserving.** -/
theorem isTP_kraus (F : C.L → Fault) : (C.kraus F).IsTP := by
  have h := heis_progS C.basis C.had C.ph C.dg (fun _ => false) F C.prog C.nodup
    (some (0, 0, 0))
  have h0 := C.heis_false F
  rw [heis] at h0
  rw [C.toCircuit.length_prog, h0] at h
  have h' := smul_right_injective _ (pow_ne_zero (Fintype.card C.L) (two_ne_zero : (2 : ℂ) ≠ 0)) h
  have hm : pmatO (some ((0, 0, 0) : PV C.Q)) = 1 := by
    simp only [pmatO, pmat4, AddChar.map_zero_eq_one, one_smul, toF_zero]
    exact C.pmat_zero
  have hc : ∀ r : C.L → Bool, chiR (fun _ => false) r = 1 := fun r => by simp [chiR]
  change ∑ m, (C.krausOf F m)ᴴ * C.krausOf F m = 1
  simpa only [krausOf, hm, hc, Matrix.mul_one, Complex.ofReal_one, one_smul] using h'

/-- The Born probability of a branch is the trace of the output of its Kraus operator. -/
theorem branchProb_eq_trace (F : C.L → Fault) (m : C.L → Bool) :
    (C.branchProb F m : ℂ) = (branch (C.kraus F) C.zeroState m).trace := by
  rw [branchProb, Complex.ofReal_sum, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (Complex.mul_conj _).symm.trans (branch_matrixUnit (C.kraus F) m 0 0 u u).symm

/-- **The distribution of the record is the trace of the recorded output** of the Kraus family on
the state `|0…0⟩`. -/
theorem recDist_eq_trace_outcome (F : C.L → Fault) (r : C.L → Bool) :
    (C.recDist F r : ℂ) =
      (outcome (C.kraus F) (C.qrecord F) C.zeroState r).trace := by
  rw [recDist, Complex.ofReal_sum]
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_)
    (FTQCLean.RecordedKraus.trace_outcome (C.kraus F) (C.qrecord F) C.zeroState r).symm
  split_ifs
  · exact C.branchProb_eq_trace F m
  · exact Complex.ofReal_zero

/-- **The outcome distribution of the circuit is the trace of the output of its Kraus family**
recorded by the readout. -/
theorem bornLaw_eq_trace_outcome [DecidableEq Out] (F : C.L → Fault) (x : Out) :
    (C.bornLaw F x : ℂ) =
      (outcome (C.kraus F) (fun m => C.readout (C.qrecord F m)) C.zeroState x).trace := by
  have h : C.bornLaw F x =
      ∑ m, if C.readout (C.qrecord F m) = x then C.branchProb F m else 0 := by
    rw [bornLaw]
    calc ∑ r, (if C.readout r = x then C.recDist F r else 0)
        = ∑ r, ∑ m, (if C.qrecord F m = r then
            (if C.readout r = x then C.branchProb F m else 0) else 0) :=
          Finset.sum_congr rfl fun r _ => by
          split_ifs with h
          · rfl
          · simp
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => by simp
  rw [h, Complex.ofReal_sum]
  refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_)
    (FTQCLean.RecordedKraus.trace_outcome (C.kraus F) (fun m => C.readout (C.qrecord F m))
      C.zeroState x).symm
  split_ifs
  · exact C.branchProb_eq_trace F m
  · exact Complex.ofReal_zero

end STower.Circuit
