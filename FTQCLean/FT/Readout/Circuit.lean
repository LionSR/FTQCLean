/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Instrument

/-!
# Matrix circuit for parallel Pauli extraction

Registers are indexed by pairs of basis words (data, controls).
The interaction is a product of controlled single-site letters on
the edges of the scheduled graph. The final layer applies the
one-wire Hadamard basis change to every control. We evaluate the
circuit on an arbitrary input tensored with the prepared state.
-/

open Finset Matrix Pauli AncillaMeas
open scoped Kronecker

noncomputable section

namespace PauliReadout.Schedule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r d : ℕ}
  {M : Fin r → Pauli ι} {a : Fin r → ℕ}

/-- Joint computational basis for data and controls. -/
abbrev Basis (ι : Type*) (a : Fin r → ℕ) := (ι → F2) × (Wires a → F2)

/-- A single controlled letter, identity at an unused position. -/
def gate (s : Schedule M a d) (e : Fin r × ι) : Matrix (Basis ι a) (Basis ι a) ℂ :=
  blockDiagonal fun v : Wires a → F2 => toMatrix (select (letter (M e.1) e.2) (v (s.wire e)))

theorem gate_absent (s : Schedule M a d) (e : Fin r × ι) (he : e.2 ∉ (M e.1).support) :
    s.gate e = 1 := by
  rw [gate, letter_of_absent he]
  simp only [select, ite_self, map_one]
  exact blockDiagonal_one

/-- All scheduled interactions, in operator order. -/
def gates (s : Schedule M a d) := ((order s.tick).map s.gate).prod

/-- The data operator on each control basis word is precisely the
ordered product used in `Schedule.run`. -/
theorem gates_eq (s : Schedule M a d) :
    s.gates = blockDiagonal (fun v => toMatrix (s.run v)) := by
  unfold gates run
  induction order s.tick with
  | nil =>
    simp only [List.map_nil, List.prod_nil, map_one]
    exact blockDiagonal_one.symm
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [blockDiagonal_mul, ih]
    rfl

/-- The data-control interaction followed by parallel one-qubit
Hadamards on the control register. -/
def circuit (s : Schedule M a d) :=
  ((1 : Matrix (ι → F2) (ι → F2) ℂ) ⊗ₖ walsh (Wires a)) * s.gates

theorem gates_unitary (s : Schedule M a d) : (s.gates)ᴴ * s.gates = 1 := by
  rw [s.gates_eq, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  simp only [conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one]
  exact blockDiagonal_one

theorem circuit_unitary (s : Schedule M a d) : (s.circuit)ᴴ * s.circuit = 1 := by
  rw [circuit, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, conjTranspose_one,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ _ s.gates, ← Matrix.mul_kronecker_mul,
    walsh_unitary, one_mul, one_kronecker_one, one_mul, gates_unitary]

/-- Input tensored with the prepared resource state. -/
def input (s : Schedule M a d) (ψ : (ι → F2) → ℂ) (p : Basis ι a) :=
  ψ p.1 * s.prepared p.2

theorem gates_input (s : Schedule M a d) (ψ : (ι → F2) → ℂ)
    (i : ι → F2) (v : Wires a → F2) :
    (s.gates *ᵥ s.input ψ) (i, v) = s.prepared v * (toMatrix (s.run v) *ᵥ ψ) i := by
  rw [gates_eq, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single v]
  · simp only [blockDiagonal_apply, ↓reduceIte, input]
    ring
  · intro w _ hne
    simp [blockDiagonal_apply, Ne.symm hne]
  simp

theorem circuit_input (s : Schedule M a d) (ψ : (ι → F2) → ℂ)
    (i : ι → F2) (x : Wires a → F2) :
    (s.circuit *ᵥ s.input ψ) (i, x) = (s.kraus x *ᵥ ψ) i := by
  rw [circuit, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    sum_eq_single i]
  · simp only [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul, gates_input]
    rw [kraus, Matrix.sum_mulVec, Finset.sum_apply]
    refine sum_congr rfl fun v _ => ?_
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  · intro j _ hne
    simp [Matrix.one_apply_ne (Ne.symm hne)]
  simp

/-- **Full circuit identity.** At a definite syndrome there is no
disturbance to the data. In general the output data amplitude at
each raw outcome is given by the corresponding joint projector. -/
theorem extract (s : Schedule M a d) (ha : ∀ j, 0 < a j) (ψ : (ι → F2) → ℂ)
    (i : ι → F2) (x : Wires a → F2) :
    (s.circuit *ᵥ s.input ψ) (i, x) =
      unit (Fintype.card (Wires a) - r) * (synProj M (parity a x) *ᵥ ψ) i := by
  rw [s.circuit_input, s.kraus_eq ha, Matrix.smul_mulVec]
  rfl

end PauliReadout.Schedule
