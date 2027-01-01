/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.MatrixScore
import FTQCLean.Machine.Transport.Array.BrokenSites

/-!
# Free Pauli feedforward after the choice of output carriers

Split a Pauli across each cut and use one-sided contraction twice.
This applies to every trajectory, including entangled outputs with
an arbitrary reference.
-/

open Finset Matrix Real Pauli ManyBody
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport

variable {δ I : Type} [Fintype δ] [DecidableEq δ] [Fintype I]
  {C : StabCode δ} {η x : ℝ} {T : Matrix (δ → F2) I ℂ → ℝ}

theorem SiteStep.pauli (F : Pauli δ) (ψ : (δ → F2) → ℂ) :
    SiteStep 0 ψ (toMatrix F *ᵥ ψ) := by
  refine ⟨fun D => ?_, fun _ h => False.elim (h rfl)⟩
  let U := herm (Symp.restrict (D : Set δ) F.toSymp)
  have hu : U.support ⊆ D := by
    rw [GenPauli.support_def, toSymp_herm]
    exact Symp.mem_supported_iff.mp (Symp.restrict_mem_supported _ _)
  have hv : (F * U⁻¹).support ⊆ Dᶜ := by
    rw [GenPauli.support_def, GenPauli.toSymp_mul, GenPauli.toSymp_inv, ← sub_eq_add_neg,
      toSymp_herm]
    have h : F.toSymp ∈ Symp.supported ((D : Set δ) ∪ (D : Set δ)ᶜ) := by simp
    exact fun _ hi =>
      mem_compl.mpr (Symp.mem_supported_iff.mp (Symp.sub_restrict_mem_supported h) hi)
  have he : toMatrix F = toMatrix (F * U⁻¹) * toMatrix U := by
    rw [← map_mul, inv_mul_cancel_right]
  rw [he, ← Matrix.mulVec_mulVec]
  refine (cutRank_mulVec_le_of_mem_supportedOperators (S := Dᶜ)
    ((isSupportedOn_toMatrix _).mono hv) (.inr disjoint_compl_left) _).trans ?_
  exact cutRank_mulVec_le_of_mem_supportedOperators (S := D)
    ((isSupportedOn_toMatrix _).mono hu) (.inl le_rfl) _

/-- Applying a Pauli chosen from the full transcript preserves the
rank certificate and costs no success probability. -/
theorem MatrixScore.pauli (h : MatrixScore C η x T) (F : Pauli δ) :
    MatrixScore C η x (fun Y => T (toMatrix F * Y)) := by
  refine ⟨h.positive, fun _ => h.nonneg _, fun Y D m hm => ?_⟩
  have he : ‖toMatrix F * Y‖ ^ 2 = ‖Y‖ ^ 2 := by
    have ht (X : Matrix (δ → F2) I ℂ) : ((‖X‖ ^ 2 : ℝ) : ℂ) = (Xᴴ * X).trace := by
      rw [Complex.ofReal_pow, trace_mul_comm]
      exact frobenius_norm_sq_eq_trace X
    apply Complex.ofReal_injective
    rw [ht, ht, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (toMatrix F)ᴴ,
      conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  refine (h.cut _ D m ?_).trans_eq (by rw [he])
  intro i
  rw [col_mul_eq_mulVec_col]
  exact ((SiteStep.pauli F _).contracts D).trans (hm i)

end AtomArray.Transport
