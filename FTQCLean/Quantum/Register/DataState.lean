/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Register.Workspace
import FTQCLean.Quantum.Register.MatrixIdentities
import FTQCLean.ForMathlib.Matrix.EuclideanBridge
import QICLean.Analysis.Norm.MatrixToEuclidean
import QICLean.Algebra.PartialTrace

/-!
# Measurement after discarding a workspace

Express the reduced state on a sum-indexed register using QICLean's
partial trace. Its expectation on a data projector is the squared norm
of the projected joint vector.
-/

open Finset
open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {ι η X : Type*} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
    [Fintype X] [DecidableEq X]

/-- Reindex the joint register into a product and trace out `η`. -/
noncomputable def discardWorkspace (ρ : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ) :
    Matrix (ι → X) (ι → X) ℂ :=
  let e := (Equiv.sumArrowEquivProdArrow ι η X).symm
  (ρ.submatrix e e).partialTraceRight

omit [DecidableEq X] in
theorem trace_discardWorkspace (ρ : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ) :
    ρ.discardWorkspace.trace = ρ.trace := by
  rw [discardWorkspace, trace_partialTraceRight, trace_submatrix_equiv]

theorem trace_mul_discardWorkspace (B : Matrix (ι → X) (ι → X) ℂ)
    (ρ : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ) :
    (B * ρ.discardWorkspace).trace = (dataOp η B * ρ).trace := by
  have he (M : Matrix (ι ⊕ η → X) (ι ⊕ η → X) ℂ) :
      M.discardWorkspace = ∑ u, M.dataBlock u u := by
    ext x y
    rw [Matrix.sum_apply]
    rfl
  rw [← trace_discardWorkspace (dataOp η B * ρ), he, he, Matrix.mul_sum]
  simp_rw [dataBlock_dataOp_mul]

/-- State on the data qubits obtained from a joint vector, with trace
equal to its squared norm. -/
noncomputable def dataState (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) : Matrix (ι → X) (ι → X) ℂ :=
  (vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ))).discardWorkspace

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem dataState_posSemidef [Finite ι] (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) :
    (dataState ψ).PosSemidef :=
  ((posSemidef_vecMulVec_self_star (WithLp.ofLp ψ)).submatrix _).partialTraceRight

omit [DecidableEq X] in
theorem trace_dataState (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) :
    (dataState ψ).trace = (‖ψ‖ : ℂ) ^ 2 := by
  rw [dataState, trace_discardWorkspace, trace_vecMulVec_self_star]

theorem re_trace_projMatrix_mul_dataState (Q : Submodule ℂ ((ι → X) → ℂ))
    (ψ : EuclideanSpace ℂ (ι ⊕ η → X)) :
    (Q.projMatrix * dataState ψ).trace.re =
      ‖toEuclideanLin (dataOp η Q.projMatrix) ψ‖ ^ 2 := by
  let B := dataOp η Q.projMatrix
  have he : Bᴴ * B = B := by
    rw [show B = dataOp η Q.projMatrix from rfl, dataOp_conjTranspose,
      Submodule.conjTranspose_projMatrix, ← dataOp_mul, Submodule.projMatrix_mul_self]
  have hh := Matrix.re_trace_mul_vecMulVec_mul_conjTranspose B (WithLp.ofLp ψ)
  rw [trace_mul_comm _ Bᴴ, ← Matrix.mul_assoc, he] at hh
  rw [dataState, trace_mul_discardWorkspace, EuclideanSpace.norm_sq_eq]
  exact hh

end Matrix
