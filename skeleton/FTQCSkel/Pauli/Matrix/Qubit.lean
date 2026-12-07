/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Pauli.Hermitian
import FTQCSkel.Pauli.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# The Pauli matrices of qubits

`Pauli.toMatrix` is the representation of the Pauli group on qubits on the functions on bit
strings `ι → F2`, with the phase `k : ZMod 4` going to `i^k`: the element `i^k X^x Z^z` sends the
basis vector `|s⟩` to `i^k (-1)^(z · s) |s + x⟩`. On one qubit `X`, `Y`, `Z` are the Pauli
matrices. It is the instance `GenPauli.toMatrix Pauli.phaseChar` of the general representation,
so the statements of `FTQCSkel.Pauli.Matrix.Basic`, `FTQCSkel.Pauli.Matrix.Trace` and
`FTQCSkel.Pauli.Matrix.Tensor` apply to it as they stand; this file records the forms special to
qubits. These are the bridge theorems between the Pauli group and operators on the Hilbert space
of the qubits.

Source: Gottesman, Section 3.1 (eq. (3.1), Definitions 3.1, 3.2, eqs. (3.2)-(3.4) and the
properties listed on pp. 45-46), Section 3.2 (eq. (3.13)).

## Main definitions

* `Pauli.phaseChar`: the character `k ↦ i^k` of `ZMod 4`.
* `Pauli.toMatrix`: the representation.
* `Pauli.matrixBasis`: the Hermitian Pauli matrices as a basis of the matrix algebra.

## Main statements

* `Pauli.toMatrix_apply`, `Pauli.toMatrix_X_apply`, `Pauli.toMatrix_Y_apply`,
  `Pauli.toMatrix_Z_apply`: the entries.
* `Pauli.toMatrix_injective`, `Pauli.toMatrix_mem_unitaryGroup`, `Pauli.conjTranspose_toMatrix`.
* `Pauli.isHermitian_toMatrix_iff`: the Hermitian elements are those with Hermitian matrix.
* `Pauli.toMatrix_mul_eq_iff`, `Pauli.toMatrix_mul_eq_neg_iff`: commutation and anticommutation.
* `Pauli.trace_toMatrix`: the trace of a Pauli matrix.
* `Pauli.trace_toMatrix_herm_mul`: orthogonality of the Hermitian Pauli matrices.
-/

open Matrix

namespace Pauli

/-- The character `k ↦ i^k` of the phases `ZMod 4`. -/
noncomputable def phaseChar : AddChar (ZMod 4) ℂ :=
  AddChar.zmodChar 4 (ζ := Complex.I) Complex.I_pow_four

theorem phaseChar_apply (k : ZMod 4) : phaseChar k = Complex.I ^ k.val := rfl

@[simp] theorem phaseChar_one : phaseChar 1 = Complex.I := by
  rw [phaseChar_apply, show (1 : ZMod 4).val = 1 from rfl, pow_one]

-- SKEL unit=pauli.matrix.qubit size=S route=check the two values of `a`; `I ^ 2 = -1`
/-- The sign `(-1)^a` of a bit is the phase `i^(2a)`. -/
theorem phaseChar_toPhase (a : F2) : phaseChar (F2.toPhase a) = (-1) ^ a.val := by
  sorry

-- SKEL unit=pauli.matrix.qubit size=S route=the four values `1, i, -1, -i` are distinct
/-- The four phases go to four different complex numbers. -/
theorem phaseChar_injective : Function.Injective phaseChar := by
  sorry

-- SKEL unit=pauli.matrix.qubit size=S route=the only nonzero `a` is `1`; `phaseChar_toPhase` at `1`
/-- The sign character `a ↦ (-1)^a` of `F2` is primitive. -/
theorem isPrimitive_phaseChar_toPhase : (phaseChar.compAddMonoidHom F2.toPhase).IsPrimitive := by
  sorry

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix representation of the Pauli group on qubits, on the functions on bit strings:
`i^k X^x Z^z` goes to the matrix sending `|s⟩` to `i^k (-1)^(z · s) |s + x⟩` (Gottesman,
eq. (3.1), p. 44, and Definition 3.2, p. 45). -/
noncomputable abbrev toMatrix : Pauli ι →* Matrix (ι → F2) (ι → F2) ℂ :=
  GenPauli.toMatrix phaseChar

-- SKEL unit=pauli.matrix.qubit size=S route=`GenPauli.toMatrix_apply`, `phaseChar_toPhase`
/-- The entries of the matrix of a Pauli operator. -/
theorem toMatrix_apply (P : Pauli ι) (t s : ι → F2) :
    toMatrix P t s =
      if t = s + P.x then Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ s).val else 0 := by
  sorry

-- SKEL unit=pauli.matrix.qubit size=S route=`toMatrix_apply`
/-- `X` at the qubit `j` flips the bit `j` (Gottesman, eq. (3.1), p. 44). -/
theorem toMatrix_X_apply (j : ι) (t s : ι → F2) :
    toMatrix (X j) t s = if t = s + Pi.single j 1 then 1 else 0 := by
  sorry

-- SKEL unit=pauli.matrix.qubit size=S route=`toMatrix_apply`
/-- `Z` at the qubit `j` multiplies by the sign of the bit `j` (Gottesman, eq. (3.1), p. 44). -/
theorem toMatrix_Z_apply (j : ι) (t s : ι → F2) :
    toMatrix (Z j) t s = if t = s then (-1) ^ (s j).val else 0 := by
  sorry

-- SKEL unit=pauli.matrix.qubit size=S route=`toMatrix_apply`
/-- `Y` at the qubit `j` flips the bit `j` and multiplies by `i` times its sign: it sends `|0⟩`
to `i |1⟩` and `|1⟩` to `-i |0⟩` (Gottesman, eq. (3.1), p. 44). -/
theorem toMatrix_Y_apply (j : ι) (t s : ι → F2) :
    toMatrix (Y j) t s = if t = s + Pi.single j 1 then Complex.I * (-1) ^ (s j).val else 0 := by
  sorry

/-- The phase `i^k` goes to the scalar matrix `i^k`. -/
theorem toMatrix_scalar (k : ZMod 4) :
    toMatrix (scalar k : Pauli ι) = Complex.I ^ k.val • (1 : Matrix (ι → F2) (ι → F2) ℂ) :=
  GenPauli.toMatrix_scalar phaseChar k

-- SKEL unit=pauli.matrix.qubit size=S route=`neg_eq_scalar_mul`, `toMatrix_scalar`, `I ^ 2 = -1`
/-- The representation sends `-P` to the negative of the matrix of `P`. -/
theorem toMatrix_neg (P : Pauli ι) : toMatrix (-P) = -toMatrix P := by
  sorry

/-- The adjoint of a Pauli matrix is the matrix of the inverse. -/
theorem conjTranspose_toMatrix (P : Pauli ι) : (toMatrix P)ᴴ = toMatrix P⁻¹ :=
  GenPauli.conjTranspose_toMatrix phaseChar P

/-- Pauli matrices are unitary (Gottesman, p. 45). -/
theorem toMatrix_mem_unitaryGroup (P : Pauli ι) :
    toMatrix P ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
  GenPauli.toMatrix_mem_unitaryGroup phaseChar P

/-- The representation of the Pauli group on qubits is faithful. -/
theorem toMatrix_injective : Function.Injective (toMatrix : Pauli ι → _) :=
  GenPauli.toMatrix_injective phaseChar phaseChar_injective isPrimitive_phaseChar_toPhase

/-- An element of the Pauli group is Hermitian exactly when its matrix is Hermitian. -/
theorem isHermitian_toMatrix_iff {P : Pauli ι} : (toMatrix P).IsHermitian ↔ P.IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_toMatrix, toMatrix_injective.eq_iff]
  rfl

/-- A Hermitian Pauli matrix squares to the identity, so its eigenvalues are `±1`.

**Book erratum:** the book says (p. 45) that every element of the Pauli group has eigenvalues
`±1`. This holds for the Hermitian elements only: `i X` has eigenvalues `±i`, and the phases
`± 1`, `± i` have a single eigenvalue each. -/
theorem toMatrix_mul_self_of_isHermitian {P : Pauli ι} (h : P.IsHermitian) :
    toMatrix P * toMatrix P = 1 := by
  rw [← map_mul, GenPauli.isHermitian_iff_mul_self.1 h, map_one]

/-- Two Pauli matrices commute exactly when the symplectic form of their vectors vanishes
(Gottesman, Proposition 3.14, p. 56). -/
theorem toMatrix_mul_eq_iff {P Q : Pauli ι} :
    toMatrix P * toMatrix Q = toMatrix Q * toMatrix P ↔ Symp.form P.toSymp Q.toSymp = 0 := by
  rw [← map_mul, ← map_mul, toMatrix_injective.eq_iff]
  exact commute_iff

/-- Two Pauli matrices anticommute exactly when the symplectic form of their vectors is one
(Gottesman, Proposition 3.14, p. 56). -/
theorem toMatrix_mul_eq_neg_iff {P Q : Pauli ι} :
    toMatrix P * toMatrix Q = -(toMatrix Q * toMatrix P) ↔ Symp.form P.toSymp Q.toSymp = 1 := by
  rw [← map_mul, ← map_mul, ← toMatrix_neg, toMatrix_injective.eq_iff]
  exact mul_eq_neg_mul_iff

-- SKEL unit=pauli.matrix.qubit size=S route=`GenPauli.trace_toMatrix`, `ZMod.card`
/-- The trace of a Pauli matrix is zero unless the operator is a phase `i^k`, in which case it
is `2^n i^k` (Gottesman, p. 49, below eq. (3.13)). -/
theorem trace_toMatrix (P : Pauli ι) :
    (toMatrix P).trace =
      if P.toSymp = 0 then (2 : ℂ) ^ Fintype.card ι * Complex.I ^ P.phase.val else 0 := by
  sorry

-- SKEL unit=pauli.matrix.qubit size=S route=`herm v * herm w` is a phase iff `v = w`
/-- The Hermitian Pauli matrices are orthogonal for the trace inner product, each of squared
norm `2^n`. -/
theorem trace_toMatrix_herm_mul (v w : Symp ι F2) :
    (toMatrix (herm v) * toMatrix (herm w)).trace =
      if v = w then (2 : ℂ) ^ Fintype.card ι else 0 := by
  sorry

-- SKEL unit=pauli.matrix.qubit size=S route=`herm v` is a phase times `ofSymp v`; rescale the basis
/-- The Hermitian Pauli matrices are linearly independent. -/
theorem linearIndependent_toMatrix_herm :
    LinearIndependent ℂ fun v : Symp ι F2 => toMatrix (herm v) := by
  sorry

-- SKEL unit=pauli.matrix.qubit size=S route=`herm v` is a phase times `ofSymp v`; same span
/-- The Hermitian Pauli matrices span all matrices: every operator on `n` qubits is a linear
combination of tensor products of `I`, `X`, `Y`, `Z` (Gottesman, p. 46; the ingredient of
Corollary 2.5, p. 27, for Pauli errors). -/
theorem span_range_toMatrix_herm :
    Submodule.span ℂ (Set.range fun v : Symp ι F2 => toMatrix (herm v)) = ⊤ := by
  sorry

/-- The Hermitian Pauli matrices, the tensor products of `I`, `X`, `Y`, `Z`, as a basis of the
matrix algebra on `n` qubits, indexed by the binary symplectic space. -/
noncomputable def matrixBasis : Module.Basis (Symp ι F2) ℂ (Matrix (ι → F2) (ι → F2) ℂ) :=
  Module.Basis.mk linearIndependent_toMatrix_herm span_range_toMatrix_herm.ge

@[simp] theorem matrixBasis_apply (v : Symp ι F2) :
    matrixBasis v = toMatrix (herm v) := by
  simp [matrixBasis]

-- SKEL unit=pauli.matrix.qubit size=M route=expand in `matrixBasis`; `trace_toMatrix_herm_mul`
/-- The Pauli expansion of a matrix on `n` qubits: the coefficient of the Hermitian Pauli
matrix `σ_v` is `tr (σ_v M) / 2^n`. -/
theorem eq_sum_trace_smul_toMatrix_herm (M : Matrix (ι → F2) (ι → F2) ℂ) :
    M = ∑ v : Symp ι F2,
      (((2 : ℂ) ^ Fintype.card ι)⁻¹ * (toMatrix (herm v) * M).trace) • toMatrix (herm v) := by
  sorry

end Pauli
