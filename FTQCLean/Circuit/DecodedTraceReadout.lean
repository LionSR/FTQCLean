/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Complex.BigOperators
import QICLean.Analysis.TraceNorm.Variational

/-!
# Decoded-basis readout is trace-norm contractive

A diagonal sign unitary certifies the absolute mass of the full
decoded readout, for arbitrary complex matrices and any deterministic
postprocessing of a computational-basis measurement.
-/
open Matrix Finset
open scoped BigOperators Matrix

namespace FTQCLean.Readout

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : Nat}

/-- Computational-basis measurement followed by classical postprocessing,
extended real-linearly even to non-Hermitian matrices. -/
noncomputable def decodedDiagonal (decode : Fin n → Out) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] (Out → ℝ) where
  toFun ρ o := ∑ j with decode j = o, (ρ j j).re
  map_add' ρ σ := by
    funext o
    simp [Finset.sum_add_distrib]
  map_smul' c ρ := by
    funext o
    simp [Finset.mul_sum]

omit [Fintype Out] in
@[simp] theorem decodedDiagonal_apply (decode : Fin n → Out)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (o : Out) :
    decodedDiagonal decode ρ o = ∑ j with decode j = o, (ρ j j).re := rfl

theorem decodedDiagonal_sum (decode : Fin n → Out) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    ∑ o, decodedDiagonal decode ρ o = ρ.trace.re := by
  simp only [decodedDiagonal_apply]
  rw [Finset.sum_fiberwise_of_maps_to (g := decode) (fun _ _ => mem_univ _) _]
  simp [Matrix.trace, Matrix.diag, Complex.re_sum]

/-- Classically decoded measurement cannot amplify the signed output
in absolute mass, even when the decoded alphabet has fewer outcomes. -/
theorem sum_abs_decodedDiagonal_le_traceNorm (decode : Fin n → Out)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    ∑ o, |decodedDiagonal decode ρ o| ≤ ρ.traceNorm := by
  let score (o : Out) : ℝ := decodedDiagonal decode ρ o
  let sign (o : Out) : ℂ := if 0 ≤ score o then 1 else -1
  let U := Matrix.diagonal (fun j => sign (decode j))
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, show U = diagonal _ from rfl,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases h : 0 ≤ score (decode j) <;> simp [sign, h]
  have hsum : (ρᴴ * U).trace.re = ∑ o, |score o| := by
    simp only [U, Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum,
      Matrix.conjTranspose_apply]
    rw [← Finset.sum_fiberwise_of_maps_to (g := decode) (fun _ _ => mem_univ _) _]
    apply Finset.sum_congr rfl
    intro o _
    by_cases ho : 0 ≤ score o
    · rw [abs_of_nonneg ho]
      simp only [score, decodedDiagonal_apply]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
      simp [sign, ho]
    · rw [abs_of_neg (not_le.mp ho)]
      simp only [score, decodedDiagonal_apply, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
      simp [sign, ho]
  change (∑ o, |score o|) ≤ ρ.traceNorm
  rw [← hsum]
  exact (Complex.re_le_norm _).trans (Matrix.norm_trace_conjTranspose_mul_unitary_le ρ hU)

end FTQCLean.Readout
