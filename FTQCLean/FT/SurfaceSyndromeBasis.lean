/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeRecord

/-!
# Changing the live data basis for the X scan

The two basis changes are tensor products of single-qubit Hadamards. They
use the data wires in parallel with the ancilla endpoints. The first fault
on each such wire acts after H, and the last before H. The latter convention
also allows every output Pauli by exchange of X and Z.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open HierarchyTeleportation (hadamardAll)
open CodeDeformation (hadamardAll_mul_ofX hadamardAll_mul_ofZ hadamardAll_mul_self)

variable {P C : Type} [Fintype P] [Fintype C]

private theorem sqrt_pow_two (n : ℕ) : Real.sqrt (2 ^ n) = Real.sqrt 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

theorem onsite_h :
    (hadamardAll : Matrix (P → F2) (P → F2) ℂ) =
      Matrix.piKronecker (fun _ : P => Qubit.hadamard) := by
  ext x y
  simp only [Matrix.piKronecker_apply, Qubit.hadamard, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Finset.prod_mul_distrib, Finset.prod_const, card_univ,
    Toric.Extraction.prod_character, hadamardAll, inv_pow, ← Complex.ofReal_pow, sqrt_pow_two]
  rfl

variable [DecidableEq P] [DecidableEq C]

private theorem character (A : Matrix C P F2) (s : C → F2) :
    ((2 : ℂ)⁻¹ ^ Fintype.card C) •
      ∑ g : C → F2, F2.sign ℂ (s ⬝ᵥ g) • zph (Aᵀ *ᵥ g) = project A s := by
  ext y x
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, zph_eq, project]
  by_cases h : y = x
  · subst y
    have e (g : C → F2) : F2.sign ℂ (s ⬝ᵥ g) * F2.sign ℂ ((Aᵀ *ᵥ g) ⬝ᵥ x) =
        F2.sign ℂ ((s + A *ᵥ x) ⬝ᵥ g) := by
      rw [add_dotProduct, sign_add, dotProduct_comm (A *ᵥ x),
        Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have z : s + A *ᵥ x = 0 ↔ A *ᵥ x = s := by
      constructor
      · intro k
        rw [← zero_add (A *ᵥ x), ← k, add_assoc, F2.vec_add_self, add_zero]
      · rintro h
        rw [h, F2.vec_add_self]
    simp only [diagonal_apply_eq, e, sum_bitSign_dot, z]
    split_ifs <;> simp
  · simp [diagonal_apply_ne _ h]

theorem hadamard_project (A : Matrix C P F2) (s : C → F2) :
    hadamardAll * project A s = xMeas A s * hadamardAll := by
  have h (v : P → F2) : hadamardAll * zph v = shift v * hadamardAll :=
    hadamardAll_mul_ofZ v
  rw [← character, xMeas]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, h]

namespace Scan

variable (S : Scan P C) (f : Draw P C)

noncomputable def recordX (s : C → F2) : Matrix (P → F2) (P → F2) ℂ :=
  hadamardAll * S.record f s * hadamardAll

theorem recordX_eq (s : C → F2) :
    S.recordX f s = F2.sign ℂ (S.frame f).phase •
      (xMeas S.check (s + (S.frame f).flip) * (shift (S.frame f).z * zph (S.frame f).x)) := by
  have hx (v : P → F2) : hadamardAll * shift v = zph v * hadamardAll :=
    hadamardAll_mul_ofX v
  have hz (v : P → F2) : hadamardAll * zph v = shift v * hadamardAll :=
    hadamardAll_mul_ofZ v
  rw [recordX, record_eq, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hadamard_project,
    Matrix.mul_assoc (xMeas _ _) hadamardAll, ← Matrix.mul_assoc hadamardAll, hz,
    Matrix.mul_assoc (shift _) hadamardAll, hx]
  simp only [Matrix.mul_assoc, hadamardAll_mul_self, Matrix.mul_one]

theorem cleanX (s : C → F2) : S.recordX 0 s = xMeas S.check s := by
  rw [recordX, clean, hadamard_project, Matrix.mul_assoc, hadamardAll_mul_self, Matrix.mul_one]

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
