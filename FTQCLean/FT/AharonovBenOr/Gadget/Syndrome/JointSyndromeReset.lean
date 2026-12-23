/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.TotalSyndromeReset
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Simultaneous coded range for two syndromes

Each reset retains the other syndrome coordinate. In a common joint frame, the two
orders of nonselective reset agree with discarding both syndrome coordinates at once.
We also transport the resulting contract through a unitary basis change.
-/

namespace FTQCLean.AharonovBenOr.JointSyndromeReset

open TotalSyndromeReset
open scoped BigOperators ComplexOrder Matrix Kronecker

section Coordinate

variable {L X Z I : Type*} (e : L × (X × Z) ≃ I)

/-- Treat the second syndrome as part of the retained index. -/
def firstFrame : (L × Z) × X ≃ I where
  toFun x := e (x.1.1, x.2, x.1.2)
  invFun i := (((e.symm i).1, (e.symm i).2.2), (e.symm i).2.1)
  left_inv := by rintro ⟨⟨l, z⟩, x⟩; simp
  right_inv i := e.apply_symm_apply i

/-- Treat the first syndrome as part of the retained index. -/
def secondFrame : (L × X) × Z ≃ I where
  toFun x := e (x.1.1, x.1.2, x.2)
  invFun i := (((e.symm i).1, (e.symm i).2.1), (e.symm i).2.2)
  left_inv := by rintro ⟨⟨l, x⟩, z⟩; simp
  right_inv i := e.apply_symm_apply i

@[simp] theorem firstFrame_apply (l : L) (x : X) (z : Z) :
    firstFrame e ((l, z), x) = e (l, x, z) := rfl

@[simp] theorem secondFrame_apply (l : L) (x : X) (z : Z) :
    secondFrame e ((l, x), z) = e (l, x, z) := rfl

variable [Fintype X] [Fintype Z]

omit [Fintype Z] in
open Classical in
theorem first_apply (ρ : Matrix I I ℂ) (a x y : X) (u v : Z) (i j : L) :
    reset (firstFrame e) a ρ (e (i, x, u)) (e (j, y, v)) =
      if x = a ∧ y = a then ∑ t : X, ρ (e (i, t, u)) (e (j, t, v)) else 0 := by
  change reset (firstFrame e) a ρ (firstFrame e ((i, u), x))
    (firstFrame e ((j, v), y)) = _
  rw [reset, encode_apply, decode_apply]
  rfl

omit [Fintype X] in
open Classical in
theorem second_apply (ρ : Matrix I I ℂ) (b u v : Z) (x y : X) (i j : L) :
    reset (secondFrame e) b ρ (e (i, x, u)) (e (j, y, v)) =
      if u = b ∧ v = b then ∑ t : Z, ρ (e (i, x, t)) (e (j, y, t)) else 0 := by
  change reset (secondFrame e) b ρ (secondFrame e ((i, x), u))
    (secondFrame e ((j, y), v)) = _
  rw [reset, encode_apply, decode_apply]
  rfl

open Classical in
theorem both_apply (ρ : Matrix I I ℂ) (a x y : X) (b u v : Z) (i j : L) :
    reset e (a, b) ρ (e (i, x, u)) (e (j, y, v)) =
      if (x, u) = (a, b) ∧ (y, v) = (a, b) then
        ∑ t : X, ∑ s : Z, ρ (e (i, t, s)) (e (j, t, s)) else 0 := by
  rw [reset, encode_apply, decode_apply]
  congr 1
  exact Fintype.sum_prod_type (fun p : X × Z => ρ (e (i, p)) (e (j, p)))

/-- Resetting the first report and then the second preserves the full
logical block summed over *all* joint reports. No probability factorization is used. -/
theorem second_first (a : X) (b : Z) (ρ : Matrix I I ℂ) :
    reset (secondFrame e) b (reset (firstFrame e) a ρ) = reset e (a, b) ρ := by
  classical
  ext i j
  obtain ⟨⟨i, x, u⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨j, y, v⟩, rfl⟩ := e.surjective j
  rw [second_apply, both_apply]
  simp only [first_apply, Prod.mk.injEq]
  have hcomm : (∑ z : Z, ∑ x : X, ρ (e (i, x, z)) (e (j, x, z))) =
      ∑ x : X, ∑ z : Z, ρ (e (i, x, z)) (e (j, x, z)) := Finset.sum_comm
  by_cases hx : x = a <;> by_cases hy : y = a <;>
    by_cases hu : u = b <;> by_cases hv : v = b <;>
    simp [hx, hy, hu, hv, hcomm]

theorem first_second (a : X) (b : Z) (ρ : Matrix I I ℂ) :
    reset (firstFrame e) a (reset (secondFrame e) b ρ) = reset e (a, b) ρ := by
  classical
  ext i j
  obtain ⟨⟨i, x, u⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨j, y, v⟩, rfl⟩ := e.surjective j
  rw [first_apply, both_apply]
  simp only [second_apply, Prod.mk.injEq]
  by_cases hx : x = a <;> by_cases hy : y = a <;>
    by_cases hu : u = b <;> by_cases hv : v = b <;>
    simp [hx, hy, hu, hv]

theorem commute (a : X) (b : Z) (ρ : Matrix I I ℂ) :
    reset (firstFrame e) a (reset (secondFrame e) b ρ) =
      reset (secondFrame e) b (reset (firstFrame e) a ρ) := by
  rw [first_second, second_first]

/-- In particular, the two-stage result on arbitrary entangled input is a
logical-reference density operator in the joint target sector. -/
theorem joint_codedRange_twoStage {R : Type*} [Fintype L] [Fintype I] [Fintype R]
    (a : X) (b : Z) (ρ : Matrix (I × R) (I × R) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ σ : Matrix (L × R) (L × R) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      reset (secondFrame (withReference e)) b (reset (firstFrame (withReference e)) a ρ) =
        encode (withReference e) (a, b) σ := by
  rw [second_first]
  exact joint_codedRange e (a, b) ρ hp ht

end Coordinate

section Physical

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- An orthonormal frame is allowed to be a genuine basis change, not a
permutation of the computational basis. -/
structure OrthonormalFrame (I : Type*) [Fintype I] [DecidableEq I] where
  matrix : Matrix I I ℂ
  adjoint_mul : matrixᴴ * matrix = 1
  mul_adjoint : matrix * matrixᴴ = 1

namespace OrthonormalFrame

variable (U : OrthonormalFrame I)

def intoCoordinates (ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  U.matrixᴴ * ρ * U.matrix

def fromCoordinates (ρ : Matrix I I ℂ) : Matrix I I ℂ :=
  U.matrix * ρ * U.matrixᴴ

@[simp] theorem into_from (ρ : Matrix I I ℂ) :
    U.intoCoordinates (U.fromCoordinates ρ) = ρ := by
  unfold intoCoordinates fromCoordinates
  calc
    U.matrixᴴ * (U.matrix * ρ * U.matrixᴴ) * U.matrix =
        (U.matrixᴴ * U.matrix) * ρ * (U.matrixᴴ * U.matrix) := by
      simp only [Matrix.mul_assoc]
    _ = ρ := by rw [U.adjoint_mul, Matrix.one_mul, Matrix.mul_one]

@[simp] theorem from_into (ρ : Matrix I I ℂ) :
    U.fromCoordinates (U.intoCoordinates ρ) = ρ := by
  unfold intoCoordinates fromCoordinates
  calc
    U.matrix * (U.matrixᴴ * ρ * U.matrix) * U.matrixᴴ =
        (U.matrix * U.matrixᴴ) * ρ * (U.matrix * U.matrixᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = ρ := by rw [U.mul_adjoint, Matrix.one_mul, Matrix.mul_one]

theorem into_posSemidef {ρ : Matrix I I ℂ} (h : ρ.PosSemidef) :
    (U.intoCoordinates ρ).PosSemidef :=
  h.conjTranspose_mul_mul_same U.matrix

theorem from_posSemidef {ρ : Matrix I I ℂ} (h : ρ.PosSemidef) :
    (U.fromCoordinates ρ).PosSemidef := by
  simpa [fromCoordinates] using h.conjTranspose_mul_mul_same U.matrixᴴ

@[simp] theorem trace_into (ρ : Matrix I I ℂ) : (U.intoCoordinates ρ).trace = ρ.trace := by
  rw [intoCoordinates, Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.mul_adjoint,
    Matrix.one_mul]

@[simp] theorem trace_from (ρ : Matrix I I ℂ) : (U.fromCoordinates ρ).trace = ρ.trace := by
  rw [fromCoordinates, Matrix.trace_mul_comm, ← Matrix.mul_assoc, U.adjoint_mul,
    Matrix.one_mul]

variable {L S X Z : Type*} [Fintype S]

/-- Conjugate the coordinate reset into the physical basis. -/
noncomputable def physicalReset (e : L × S ≃ I) (a : S) (ρ : Matrix I I ℂ) :
    Matrix I I ℂ :=
  U.fromCoordinates (reset e a (U.intoCoordinates ρ))

theorem physical_posSemidef [Finite L] (e : L × S ≃ I) (a : S)
    {ρ : Matrix I I ℂ} (h : ρ.PosSemidef) : (U.physicalReset e a ρ).PosSemidef :=
  U.from_posSemidef (reset_posSemidef e a (U.into_posSemidef h))

@[simp] theorem trace_physical [Finite L] (e : L × S ≃ I) (a : S) (ρ : Matrix I I ℂ) :
    (U.physicalReset e a ρ).trace = ρ.trace := by
  simp [physicalReset]

@[simp] theorem physical_onFrame (e : L × S ≃ I) (a b : S) (ρ : Matrix L L ℂ) :
    U.physicalReset e a (U.fromCoordinates (encode e b ρ)) =
      U.fromCoordinates (encode e a ρ) := by
  simp [physicalReset]

variable [Fintype X] [Fintype Z]

theorem physical_second_first (e : L × (X × Z) ≃ I) (a : X) (b : Z) (ρ : Matrix I I ℂ) :
    U.physicalReset (secondFrame e) b (U.physicalReset (firstFrame e) a ρ) =
      U.physicalReset e (a, b) ρ := by
  simp [physicalReset, second_first]

theorem physical_first_second (e : L × (X × Z) ≃ I) (a : X) (b : Z) (ρ : Matrix I I ℂ) :
    U.physicalReset (firstFrame e) a (U.physicalReset (secondFrame e) b ρ) =
      U.physicalReset e (a, b) ρ := by
  simp [physicalReset, first_second]

theorem physical_codedRange [Fintype L] (e : L × (X × Z) ≃ I) (a : X) (b : Z)
    (ρ : Matrix I I ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ σ : Matrix L L ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      U.physicalReset (secondFrame e) b (U.physicalReset (firstFrame e) a ρ) =
        U.fromCoordinates (encode e (a, b) σ) := by
  refine ⟨decode e (U.intoCoordinates ρ), decode_posSemidef e (U.into_posSemidef hp), ?_, ?_⟩
  · rwa [trace_decode, trace_into]
  · rw [physical_second_first]
    rfl

/-- The same physical basis change with identity on an untouched reference. -/
def onReference (R : Type*) [Fintype R] [DecidableEq R] : OrthonormalFrame (I × R) where
  matrix := U.matrix ⊗ₖ (1 : Matrix R R ℂ)
  adjoint_mul := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, U.adjoint_mul, Matrix.one_mul, Matrix.one_kronecker_one]
  mul_adjoint := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, U.mul_adjoint, Matrix.one_mul, Matrix.one_kronecker_one]

/-- The physical joint-settling contract holds on arbitrary data-reference
states, with the basis change tensored by identity rather than chosen anew. -/
theorem physical_jointReference {R : Type*} [Fintype L] [Fintype R] [DecidableEq R]
    (e : L × (X × Z) ≃ I) (a : X) (b : Z)
    (ρ : Matrix (I × R) (I × R) ℂ) (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ σ : Matrix (L × R) (L × R) ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧
      (U.onReference R).physicalReset (secondFrame (withReference e)) b
        ((U.onReference R).physicalReset (firstFrame (withReference e)) a ρ) =
        (U.onReference R).fromCoordinates (encode (withReference e) (a, b) σ) :=
  (U.onReference R).physical_codedRange (withReference e) a b ρ hp ht

end OrthonormalFrame
end Physical
end FTQCLean.AharonovBenOr.JointSyndromeReset
