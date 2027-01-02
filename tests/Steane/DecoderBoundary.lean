/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Wiring.BoundaryOwnership
import FTQCLean.FT.Threshold.Steane.Syndrome.DecoderObstruction
/-!
# Decoder insertion at flagged Steane boundaries
-/

open Matrix Finset Steane713 Steane713.Ancilla Steane713.Syndrome
open Steane713.Syndrome.DecoderBoundary Steane713.Syndrome.HadamardRect
open Steane713.Syndrome.Layout.ThreeRound
open ExRecWiring Steane713.Syndrome.Wiring

namespace SteaneDecoderRegression

/-- All 49 incoming-X / fault-X wire pairs. On distinct wires the residual X
word lies outside the Steane X stabilizers. On the same wire it is trivial. -/
theorem X_pairs (i j : Wire) :
    (disturbance (Pauli.X j) (sector (raw i))).x ∈ S ↔ i = j := by
  rw [← before_mem]
  revert i j
  decide +kernel

private def phaseMatrix : Matrix F2 F2 ℂ := Matrix.diagonal fun x => (-1 : ℂ) ^ x.val

private theorem onWire_phase (i : Wire) :
    (Layout.onWire i phaseMatrix).val = Pauli.toMatrix (Pauli.Z i) := by
  ext t s
  change Qubit.onSite i phaseMatrix t s = _
  rw [Qubit.onSite, Matrix.piKron_update_apply, Pauli.toMatrix_Z_apply]
  have eq : t = s ↔ (∀ j ≠ i, t j = s j) ∧ t i = s i := by
    constructor
    · rintro rfl; simp
    · rintro ⟨hne, hi⟩; ext j; by_cases h : j = i <;> simp_all
  simp only [Matrix.one_apply, prod_ite_zero, prod_const_one, mem_compl, mem_singleton, mul_ite,
    mul_one, mul_zero, phaseMatrix, Matrix.diagonal_apply, eq]
  split_ifs <;> simp_all

/-- A physical Z fault on the same wire as an incoming X gives the anticommutation
sign in the joint syndrome row. Squaring separate amplitudes would lose this sign. -/
theorem phase_wait (x : code.codeSpace) :
    let r := CNOT.repeated { raw 1 with phase.raw := Pi.single 1 1 }
    r.branch (firstWait 1 phaseMatrix) (act (Pauli.X 1) x.val) =
      r.amplitude • act (GenPauli.scalar 2) x.val := by
  let r := CNOT.repeated { raw 1 with phase.raw := Pi.single 1 1 }
  have h := wait_pauli r 1 phaseMatrix (Pauli.Z 1) (onWire_phase 1) (sector (raw 1)) x
  have hx : representative (sector (raw 1)) = Pauli.X 1 := by decide
  have hr : sector r.first = syndromeOf (Pauli.Z 1 * Pauli.X 1) := by decide
  have hm : disturbance (Pauli.Z 1) (sector (raw 1)) = GenPauli.scalar 2 := by decide
  simpa only [hx, hr, ite_true, hm] using h

/-- Two H producers feed different CNOT inputs. Both producers are bad, while
the CNOT has a single faulty input EC and no retained gate or trailing fault. -/
private def forkIn : Schedule (Fin 6) 3 where
  wire := ![.initial 0, .initial 1, .shared 0 2 (by decide), .shared 1 2 (by decide),
    .terminal 2, .terminal 2]
  ports := ![.hadamard 0 2, .hadamard 1 3, .cnot 2 3 4 5 (by decide) (by decide)]
  input_iff := by decide +kernel
  output_iff := by decide +kernel

private abbrev Physical := Wiring.Site (Fin 6) 3
private def waitAt (e : Fin 6) : Physical := .inl (e, .first, .bit, .factoryWait 0 0)
private def gateAt (i : Fin 3) : Physical := .inr (i, 0)

private def controlHit : Finset Physical := {waitAt 2, gateAt 0, waitAt 1, gateAt 1}
private def targetHit : Finset Physical := {waitAt 3, gateAt 1, waitAt 0, gateAt 0}

example : bad forkIn.wire controlHit = {0,1} ∧ bad forkIn.wire targetHit = {0,1} ∧
    faultsIn forkIn.wire controlHit (bad forkIn.wire controlHit) 2 = {waitAt 2} ∧
    faultsIn forkIn.wire targetHit (bad forkIn.wire targetHit) 2 = {waitAt 3} ∧
    owner forkIn.wire (bad forkIn.wire controlHit) (waitAt 2) = 0 ∧
    owner forkIn.wire (bad forkIn.wire targetHit) (waitAt 3) = 1 := by decide +kernel

example : 0 ∈ forkIn.absorptionSources controlHit ∧ 1 ∈ forkIn.absorptionSources targetHit := by
  have left := forkIn.shared_support (Φ := controlHit) (p := 0) (j := 2) (e := 2)
    (a := (.first,.bit,.factoryWait 0 0)) (later := by decide) rfl (by decide +kernel)
    (by decide +kernel)
  have right := forkIn.shared_support (Φ := targetHit) (p := 1) (j := 2) (e := 3)
    (a := (.first,.bit,.factoryWait 0 0)) (later := by decide) rfl (by decide +kernel)
    (by decide +kernel)
  exact ⟨left.2.2.1 (by decide +kernel), right.2.2.1 (by decide +kernel)⟩

/-- A single boundary fault with no other faults leaves both gates good and
there is then no flagged location to which an arbitrary disturbance can be assigned. -/
example : bad forkIn.wire {waitAt 2} = ∅ ∧
    faultsIn forkIn.wire {waitAt 2} ∅ 0 = {waitAt 2} ∧
    faultsIn forkIn.wire {waitAt 2} ∅ 2 = {waitAt 2} := by decide +kernel

end SteaneDecoderRegression
