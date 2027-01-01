/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.NoiseConverse

/-!
# Exact logical actions on a coherent error ball

An action on the initial code that commutes with the weight-`2*e + q`
compressions lifts uniquely through every error image. On an appropriate
local ground space the converse holds for `q ≥ 1`. Each action on the
ball commuting with the compressed weight-`q` errors is the lift of its
restriction. The action orthogonal to the ball is immaterial.
-/

open Matrix

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {e q : ℕ} {B C : Matrix (ι → X) (ι → X) ℂ}

private theorem gram_noiseBall (hB : B ∈ Q.localCommutant (2 * e + q)) :
    ∀ E ∈ siteErrors (fun _ : ι => X) e, ∀ F ∈ siteErrors (fun _ : ι => X) e,
      Commute B (Q.projMatrix * (Eᴴ * F) * Q.projMatrix) := by
  intro E he F hf
  exact commute_siteErrors hB (siteErrors_mono (by omega)
    (mul_mem_siteErrors (conjTranspose_mem_siteErrors he) hf))

/-- The lift of a protected operator commutes with all allowed transitions. -/
theorem ErrorLift.mem_noiseBall (h : Q.ErrorLift (siteErrors (fun _ : ι => X) e) B C)
    (hB : B ∈ Q.localCommutant (2 * e + q)) :
    C ∈ (Q.noiseBall e).localCommutant q := by
  intro M hm
  apply h.commute (commute_of_mem_localCommutant hB) (gram_noiseBall hB)
  intro E he F hf
  exact commute_siteErrors hB (siteErrors_mono (by omega)
    (mul_mem_siteErrors (mul_mem_siteErrors (conjTranspose_mem_siteErrors he)
      (mem_siteErrors_of_opWeight_le hm)) hf))

/-- **Unique propagation.** The lifted action acts on the codeword
in every error image and satisfies the residual commutation equations. -/
theorem exists_noiseBall_action (hb : B ∈ Q.localCommutant (2 * e + q)) :
    ∃ C ∈ (Q.noiseBall e).localCommutant q,
      Q.ErrorLift (siteErrors (fun _ : ι => X) e) B C ∧
      ∀ E ∈ siteErrors (fun _ : ι => X) e, ∀ v ∈ Q, C *ᵥ (E *ᵥ v) = E *ᵥ (B *ᵥ v) := by
  have hc := commute_of_mem_localCommutant hb
  obtain ⟨C, hl⟩ := exists_errorLift hc (gram_noiseBall hb)
  exact ⟨C, hl.mem_noiseBall hb, hl, fun _ he _ hv => hl.apply hc (gram_noiseBall hb) he hv⟩

/-- **Exact action criterion.** For an output action supported on
the ball, commutation with the compressed weight-`q` errors is equivalent
to commutation at weight `2*e + q` on the original code and the canonical
pullback equations. The latter determine the action from its restriction. -/
theorem LocalGroundSpace.mem_noiseBall_iff (h : Q.LocalGroundSpace (2 * e + q)) (hq : 0 < q)
    (hr : ∀ v, C *ᵥ v ∈ Q.noiseBall e) :
    C ∈ (Q.noiseBall e).localCommutant q ↔ C ∈ Q.localCommutant (2 * e + q) ∧
      Q.ErrorLift (siteErrors (fun _ : ι => X) e) C C := by
  refine ⟨fun hc => ?_, fun ⟨hc, hl⟩ => hl.mem_noiseBall hc⟩
  have hle := Q.le_noiseInterior_noiseBall e
  have hb := localCommutant_le_of_interior hq hle
    (fun _ hd _ => h.preserve_of_le hq hle hd) hc
  refine ⟨hb, hr, ?_⟩
  intro E he v
  refine eq_of_forall_star_dotProduct_eq (Q.projMatrix_mulVec_mem _)
    (mulVec_mem_of_mem_localCommutant hb (Q.projMatrix_mulVec_mem _)) fun u hu => ?_
  have hd := conjTranspose_mem_localCommutant hc
  rw [Q.star_dotProduct_projMatrix_mulVec hu, star_dotProduct_conjTranspose_mulVec,
    Matrix.star_dotProduct_mulVec C, commute_on_noiseBall hd hq hu he,
    Matrix.star_dotProduct_mulVec C u, Q.star_dotProduct_projMatrix_mulVec
      (h.preserve_of_le hq hle hd hu), star_dotProduct_conjTranspose_mulVec]

/-- Two actions commuting with the single-site compressions are identical
on the ball once they agree on the initial code. This injectivity does
not require the code to be a local ground space. -/
theorem eq_on_noiseBall (hB : B ∈ (Q.noiseBall e).localCommutant q)
    (hC : C ∈ (Q.noiseBall e).localCommutant q) (hq : 0 < q)
    (he : ∀ v ∈ Q, B *ᵥ v = C *ᵥ v) : ∀ v ∈ Q.noiseBall e, B *ᵥ v = C *ᵥ v := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨E, hE, u, hu, rfl⟩ := hm
    rw [commute_on_noiseBall hB hq hu hE, commute_on_noiseBall hC hq hu hE, he u hu]
  | zero => rw [mulVec_zero, mulVec_zero]
  | add _ _ _ _ hx hy => rw [mulVec_add, mulVec_add, hx, hy]
  | smul _ _ _ hx => rw [mulVec_smul, mulVec_smul, hx]

end QCode
