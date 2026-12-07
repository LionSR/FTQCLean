/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Pauli.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Traces of Pauli matrices and the Pauli basis of the matrix algebra

In a representation `GenPauli.toMatrix χ` whose character `χ ∘ φ` of `K` is primitive, the trace
of the matrix of an element is zero unless the element is a phase. Hence the matrices
`toMatrix χ (ofSymp v)`, one for each symplectic vector `v`, are orthogonal for the trace inner
product `⟨M, N⟩ = tr (Mᴴ N)`, each of squared norm `|K| ^ |ι|`; there are `|K| ^ (2 |ι|)` of
them, so they form a basis of the matrix algebra. Every matrix is a unique linear combination
of Pauli matrices, with coefficients given by traces.

Source: Gottesman, Section 3.1 (p. 46: the Pauli operators span the operators on `n` qubits),
used with Corollary 2.5 (p. 27); Section 3.2 (eq. (3.13): the trace of a Pauli operator);
Section 8.1 (p. 126) for qudits.

## Main definitions

* `GenPauli.matrixBasis`: the basis of the matrix algebra indexed by the symplectic space.

## Main statements

* `GenPauli.trace_toMatrix`: the trace of the matrix of an element.
* `GenPauli.trace_conjTranspose_mul_toMatrix`: orthogonality for the trace inner product.
* `GenPauli.linearIndependent_toMatrix_ofSymp`, `GenPauli.span_range_toMatrix_ofSymp`.
* `GenPauli.eq_sum_trace_smul_toMatrix`: the expansion of a matrix in Pauli matrices.
-/

open Matrix

namespace GenPauli

variable {ι K A : Type*} [Fintype ι] [DecidableEq ι] [CommRing K] [Fintype K] [DecidableEq K]
  [AddCommGroup A] {φ : K →+ A}

-- SKEL unit=pauli.trace size=M route=diagonal of `toMatrix_apply`; `AddChar.sum_eq_ite`
/-- The trace of the matrix of an element of a Pauli group is zero unless the element is a
phase `ω^k`, in which case it is `|K| ^ |ι|` times the value of the phase (Gottesman, p. 49,
below eq. (3.13), for qubits). -/
theorem trace_toMatrix (χ : AddChar A ℂ) (hψ : (χ.compAddMonoidHom φ).IsPrimitive)
    (P : GenPauli ι φ) :
    (toMatrix χ P).trace =
      if P.toSymp = 0 then (Fintype.card K : ℂ) ^ Fintype.card ι * χ P.phase else 0 := by
  sorry

-- SKEL unit=pauli.trace size=S route=`conjTranspose_toMatrix`, `map_mul`, `trace_toMatrix`
/-- Orthogonality of Pauli matrices for the trace inner product: `tr (Pᴴ Q)` is zero unless `P`
and `Q` have the same symplectic vector, and then it is `|K| ^ |ι|` times the phase of
`P⁻¹ Q`. -/
theorem trace_conjTranspose_mul_toMatrix [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (P Q : GenPauli ι φ) :
    ((toMatrix χ P)ᴴ * toMatrix χ Q).trace =
      if P.toSymp = Q.toSymp then
        (Fintype.card K : ℂ) ^ Fintype.card ι * χ (Q.phase - P.phase) else 0 := by
  sorry

-- SKEL unit=pauli.trace size=M route=pair a vanishing combination with each member by the trace
/-- The Pauli matrices without phase, one for each symplectic vector, are linearly
independent. -/
theorem linearIndependent_toMatrix_ofSymp [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) :
    LinearIndependent ℂ fun v : Symp ι K => toMatrix χ (ofSymp v : GenPauli ι φ) := by
  sorry

-- SKEL unit=pauli.trace size=M route=linear independence and `|Symp ι K| = |K|^(2|ι|) = dim`
/-- The Pauli matrices span the matrix algebra (Gottesman, p. 46, for qubits). -/
theorem span_range_toMatrix_ofSymp [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) :
    Submodule.span ℂ (Set.range fun v : Symp ι K => toMatrix χ (ofSymp v : GenPauli ι φ)) = ⊤ := by
  sorry

/-- The Pauli matrices without phase, one for each symplectic vector, as a basis of the matrix
algebra on the configurations. -/
noncomputable def matrixBasis [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) :
    Module.Basis (Symp ι K) ℂ (Matrix (ι → K) (ι → K) ℂ) :=
  Module.Basis.mk (linearIndependent_toMatrix_ofSymp (φ := φ) χ hψ)
    (span_range_toMatrix_ofSymp χ hψ).ge

@[simp] theorem matrixBasis_apply [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (v : Symp ι K) :
    matrixBasis (φ := φ) χ hψ v = toMatrix χ (ofSymp v : GenPauli ι φ) := by
  simp [matrixBasis]

-- SKEL unit=pauli.trace size=M route=expand in `matrixBasis`; read coefficients by orthogonality
/-- The expansion of a matrix in Pauli matrices: the coefficient of the Pauli matrix `σ_v` is
`tr (σ_vᴴ M) / |K| ^ |ι|`. -/
theorem eq_sum_trace_smul_toMatrix [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (M : Matrix (ι → K) (ι → K) ℂ) :
    M = ∑ v : Symp ι K, (((Fintype.card K : ℂ) ^ Fintype.card ι)⁻¹ *
      ((toMatrix χ (ofSymp v : GenPauli ι φ))ᴴ * M).trace) •
        toMatrix χ (ofSymp v : GenPauli ι φ) := by
  sorry

end GenPauli
