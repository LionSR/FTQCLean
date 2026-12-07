/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Pauli.Matrix.Basic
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

omit [DecidableEq ι] [Fintype K] [DecidableEq K] in
/-- For a primitive character `ψ` of `K`, the character `s ↦ ψ (b ⬝ᵥ s)` of the configurations
is trivial only for `b = 0`. -/
theorem dotChar_eq_one_iff {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) {b : ι → K} :
    dotChar ψ b = 1 ↔ b = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => h ▸ dotChar_zero ψ⟩
  by_contra hb
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
  obtain ⟨a, ha⟩ := AddChar.ne_one_iff.mp (hψ hj)
  apply ha
  have := DFunLike.congr_fun h (Pi.single j a)
  simpa [dotProduct_single] using this

/-- The sum over the configurations of the character `s ↦ ψ (b ⬝ᵥ s)`, for a primitive
character `ψ` of `K`. -/
theorem sum_dotChar {ψ : AddChar K ℂ} (hψ : ψ.IsPrimitive) (b : ι → K) :
    ∑ s : ι → K, dotChar ψ b s =
      if b = 0 then (Fintype.card K : ℂ) ^ Fintype.card ι else 0 := by
  split_ifs with hb
  · simp [hb]
  · exact AddChar.sum_eq_zero_of_ne_one (mt (dotChar_eq_one_iff hψ).mp hb)

/-- The trace of the matrix of an element of a Pauli group is zero unless the element is a
phase `ω^k`, in which case it is `|K| ^ |ι|` times the value of the phase (Gottesman, p. 49,
below eq. (3.13), for qubits). -/
theorem trace_toMatrix (χ : AddChar A ℂ) (hψ : (χ.compAddMonoidHom φ).IsPrimitive)
    (P : GenPauli ι φ) :
    (toMatrix χ P).trace =
      if P.toSymp = 0 then (Fintype.card K : ℂ) ^ Fintype.card ι * χ P.phase else 0 := by
  simp only [Matrix.trace, Matrix.diag, toMatrix_apply, left_eq_add]
  by_cases hx : P.x = 0
  · have h := sum_dotChar hψ P.z
    simp only [dotChar_apply, AddChar.compAddMonoidHom_apply] at h
    simp only [hx, ite_true, ← Finset.mul_sum, h, toSymp, Symp.mk_eq_zero, true_and]
    split_ifs <;> ring
  · simp [hx, toSymp]

/-- Orthogonality of Pauli matrices for the trace inner product: `tr (Pᴴ Q)` is zero unless `P`
and `Q` have the same symplectic vector, and then it is `|K| ^ |ι|` times the phase of
`P⁻¹ Q`. -/
theorem trace_conjTranspose_mul_toMatrix [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (P Q : GenPauli ι φ) :
    ((toMatrix χ P)ᴴ * toMatrix χ Q).trace =
      if P.toSymp = Q.toSymp then
        (Fintype.card K : ℂ) ^ Fintype.card ι * χ (Q.phase - P.phase) else 0 := by
  rw [conjTranspose_toMatrix, ← map_mul, trace_toMatrix χ hψ, toSymp_mul, toSymp_inv]
  simp only [neg_add_eq_zero]
  split_ifs with h
  · have hx : P.x = Q.x := congrArg Symp.x h
    congr 2
    simp only [mul_phase, inv_phase, inv_z, hx, neg_dotProduct, map_neg]
    abel
  · rfl

/-- Trace orthogonality of the Pauli matrices without phase. -/
theorem trace_conjTranspose_mul_toMatrix_ofSymp [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (v w : Symp ι K) :
    ((toMatrix χ (ofSymp v : GenPauli ι φ))ᴴ * toMatrix χ (ofSymp w : GenPauli ι φ)).trace =
      if v = w then (Fintype.card K : ℂ) ^ Fintype.card ι else 0 := by
  simp [trace_conjTranspose_mul_toMatrix χ hψ]

/-- Pairing a combination of Pauli matrices without phase with one of them by the trace reads
off its coefficient, times `|K| ^ |ι|`. -/
theorem trace_conjTranspose_mul_sum_smul_toMatrix [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (g : Symp ι K → ℂ) (v : Symp ι K) :
    ((toMatrix χ (ofSymp v : GenPauli ι φ))ᴴ *
        ∑ w, g w • toMatrix χ (ofSymp w : GenPauli ι φ)).trace =
      (Fintype.card K : ℂ) ^ Fintype.card ι * g v := by
  simp [Matrix.mul_sum, Matrix.trace_sum, trace_conjTranspose_mul_toMatrix_ofSymp χ hψ,
    mul_comm]

/-- The Pauli matrices without phase, one for each symplectic vector, are linearly
independent. -/
theorem linearIndependent_toMatrix_ofSymp [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) :
    LinearIndependent ℂ fun v : Symp ι K => toMatrix χ (ofSymp v : GenPauli ι φ) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg v => ?_
  have h := trace_conjTranspose_mul_sum_smul_toMatrix χ hψ g v
  rw [hg, Matrix.mul_zero, Matrix.trace_zero, eq_comm, mul_eq_zero] at h
  exact h.resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- The Pauli matrices span the matrix algebra (Gottesman, p. 46, for qubits). -/
theorem span_range_toMatrix_ofSymp [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) :
    Submodule.span ℂ (Set.range fun v : Symp ι K => toMatrix χ (ofSymp v : GenPauli ι φ)) = ⊤ := by
  refine (linearIndependent_toMatrix_ofSymp χ hψ).span_eq_top_of_card_eq_finrank' ?_
  simp [Module.finrank_matrix, Fintype.card_sum, pow_add]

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

/-- The expansion of a matrix in Pauli matrices: the coefficient of the Pauli matrix `σ_v` is
`tr (σ_vᴴ M) / |K| ^ |ι|`. -/
theorem eq_sum_trace_smul_toMatrix [Finite A] (χ : AddChar A ℂ)
    (hψ : (χ.compAddMonoidHom φ).IsPrimitive) (M : Matrix (ι → K) (ι → K) ℂ) :
    M = ∑ v : Symp ι K, (((Fintype.card K : ℂ) ^ Fintype.card ι)⁻¹ *
      ((toMatrix χ (ofSymp v : GenPauli ι φ))ᴴ * M).trace) •
        toMatrix χ (ofSymp v : GenPauli ι φ) := by
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp
    ((span_range_toMatrix_ofSymp (φ := φ) χ hψ).ge (Submodule.mem_top (x := M)))
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [trace_conjTranspose_mul_sum_smul_toMatrix χ hψ, inv_mul_cancel_left₀
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]

end GenPauli
