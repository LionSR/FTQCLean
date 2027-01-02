/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Extraction.Sites
/-! # Physical extraction faults, wrong reports, phases and charged CNOT edges -/

open Matrix Finset ExRecWiring Steane713 Steane713.Ancilla Steane713.Syndrome
open Steane713.Syndrome.PauliHistory Steane713.Syndrome.WaitHistory Steane713.Syndrome.Extraction

namespace ExtractionRegression

private def h : Half := ⟨0,0⟩
private def f := joint 0 (0,1) (1,0) 1
private def raw : HalfRaw := (0,0,Pi.single 0 1,0)
private def residual : Pauli Wire := ⟨0,Pi.single 0 1,1⟩

/-- One physical i(Z ⊗ X) CNOT fault. The reported bit syndrome is nonzero and
the true residual has no X component. Its central i stays on the data branch. -/
theorem joint_syndrome :
    out h f .bit 1 = residual ∧ report (observed h f .bit 1) ≠ report residual.x ∧
    (pull f .bit h.backup raw) = (0,0,0,0) := by decide +kernel

private theorem branch_weight : amp h f .bit 1 raw = scale ^ 3 * (1 / 4) := by
  have measured : measuredWord f .bit h.backup = Pauli.X 0 := by decide +kernel
  have spare : spareWord f h.backup = 1 := by decide +kernel
  have sector : h.report .bit 1 = report 0 := by decide +kernel
  unfold Extraction.amp Extraction.scalar
  rw [measured, spare, joint_syndrome.2.2, halfAmp, sector]
  simp [factor, h, raw, coefficient, verifier, act, show pauli 0 = 1 from rfl, zeroKet_apply]
  ring

theorem impossible_record : amp h f .bit 1 (0,0,0,0) = 0 := by
  by_contra nz
  have eq := Extraction.reported nz
  exact (by decide +kernel : report 0 ≠ report (observed h f .bit 1)) eq

theorem surviving_branch {d : Ket} (hd : d ∈ code.codeSpace) :
    resident h f .bit raw (act 1 d) = (scale ^ 3 * (1 / 4)) • act residual d ∧
    amp h f .bit 1 raw ≠ 0 := by
  rw [resident_eq, transfer _ _ _ _ _ hd, branch_weight, joint_syndrome.1]
  exact ⟨rfl, mul_ne_zero (pow_ne_zero _ scale_ne_zero) (by norm_num)⟩

/-- An XZ error immediately before the X-basis read becomes -XZ in that basis.
Changing the spare lane cannot contribute an X syndrome to data. -/
private def readXZ : Labels where
  value t b := if t = .readout ∧ b = false then (Pi.single 1 1,Pi.single 1 1) else 0

theorem primary_and_backup :
    (halfRecord (0,0,0,0)).port = false ∧
    (halfRecord (Pi.single 0 1,Pi.single 0 1,0,0)).port = true ∧
    accepts (Pi.single 0 1) = false := by decide +kernel

/-- Two verifier flips can reject both nominal attempts. The unconditional
instrument still executes the backup arm with its real unnormalized weight. -/
theorem exhausted_branch :
    let u : Word := Pi.single 0 1
    let h' : Half := ⟨fun _ => (u,0),0⟩
    amp h' f .bit 1 (u,u,u,0) = scale ^ 3 * (1 / 4) := by
  dsimp only
  let u : Word := Pi.single 0 1
  let h' : Half := ⟨fun _ => (u,0),0⟩
  let r : HalfRaw := (u,u,u,0)
  change amp h' f .bit 1 r = _
  have meas : measuredWord f .bit h'.backup = Pauli.X 0 := by decide +kernel
  have sp : spareWord f h'.backup = 1 := by decide +kernel
  have rows : pull f .bit h'.backup r = (u,u,0,0) := by decide +kernel
  have sector : h'.report .bit 1 = report 0 := by decide +kernel
  have ver : verifier (u,0) u = scale := by
    have eq := measured_pauli .bit (pauli (u,0)) zeroKet u
    change verifier (u,0) u = coefficient (pauli (u,0)) u * zeroKet (u-(pauli (u,0)).x) at eq
    rw [eq]
    simp [coefficient, pauli, xz, zeroKet_apply]
  unfold Extraction.amp Extraction.scalar
  rw [meas, sp, rows, halfAmp, sector]
  simp [r, factor, h', ver, coefficient, zeroKet_apply]
  ring

theorem read_phase : (measuredWord readXZ .phase false).phase = 2 ∧
    (measuredWord readXZ .phase false).x = Pi.single 1 1 ∧
    dataWord readXZ .phase false = 1 ∧ measuredWord readXZ .phase true = 1 ∧
    (spareWord readXZ true).x = Pi.single 1 1 := by decide +kernel

/-- The contraction in each basis is the same after pulling the original
two-wire Kraus matrix through a physical measurement row. -/
example (a : Axis) (b : Bool) (m : Word) (x y : Ket) :
    row a m (coupled f a b (GateTeleportation.tensorBlock x y)) =
      afterPair a m 0 (jointMatrix (0,1) (1,0) 1) x y :=
  original_coupling ..

end ExtractionRegression
