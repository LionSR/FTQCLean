/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Locality.LogicalDimension
import FTQCLean.Quantum.Code.Locality.CommutingChecks

/-!
# Averaging local tests on a logical subsystem

The average of tests that reveal no logical information has the same
property after compression to the code. If the average is small outside
an exceptional subspace of dimension less than the logical dimension,
then simultaneous success has small mass on the entire code.
-/

open Finset Matrix Module
open scoped ComplexOrder

namespace QCode

variable {n m ι β : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι] [Fintype ι]
    {Q : QCode n} {L : Set (Matrix n n ℂ)} {K : ℕ}

/-- Upper bound on the mass of simultaneous success by a weighted average
of partial tests that commute with the logical actions after compression.
Only directions in the kernel of the low-rank map `T` need to be bounded. -/
theorem LogicalDimensionGE.mass_le_of_average (h : Q.LogicalDimensionGE L K)
    (P : JointTests ι n) (I : Finset β) (J : β → Finset ι) (w : β → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (h1 : ∑ i ∈ I, w i = 1)
    (hc : ∀ i ∈ I, w i ≠ 0 → ∀ B ∈ L,
      Commute B (Q.projMatrix * P.joint (J i) * Q.projMatrix))
    (T : Matrix m n ℂ) (hr : T.rank < K) {c : ℝ} (h0 : 0 ≤ c)
    (ht : ∀ v, T *ᵥ v = 0 →
      c * (∑ i ∈ I, w i * P.mass v (J i)) ≤ ‖WithLp.toLp 2 v‖ ^ 2)
    (v : n → ℂ) (hv : v ∈ Q) :
    c * P.mass v univ ≤ ‖WithLp.toLp 2 v‖ ^ 2 := by
  let A := 1 - ∑ i ∈ I, ((c * w i : ℝ) : ℂ) • P.joint (J i)
  have ha : A.IsHermitian := by
    simp only [A, IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_sum,
      conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (P.hermitian _).eq]
  have hcomm (B : Matrix n n ℂ) (hb : B ∈ L) :
      Commute B (Q.projMatrix * A * Q.projMatrix) := by
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Submodule.projMatrix_mul_self,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine (h.commute B hb).sub_right (Commute.sum_right _ _ _ fun i hi => ?_)
    by_cases hwi : w i = 0
    · simp [hwi]
    · exact (hc i hi hwi B hb).smul_right _
  have he (x : n → ℂ) : (star x ⬝ᵥ (A *ᵥ x)).re =
      ‖WithLp.toLp 2 x‖ ^ 2 - c * (∑ i ∈ I, w i * P.mass x (J i)) := by
    unfold A
    rw [sub_mulVec, one_mulVec, Matrix.sum_mulVec,
      dotProduct_sub, dotProduct_sum, Complex.sub_re, Complex.re_sum, Finset.mul_sum]
    refine congrArg₂ (· - ·) (re_star_dotProduct_self_eq_norm_sq _) (sum_congr rfl ?_)
    intro i _
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← P.ofReal_mass, ← Complex.ofReal_mul,
      Complex.ofReal_re, mul_assoc]
  have hs := h.posSemidef_compress ha hcomm T hr (fun x hx => by
    rw [he]
    exact sub_nonneg.2 (ht x hx))
  have hu : 0 ≤ (star v ⬝ᵥ ((Q.projMatrix * A * Q.projMatrix) *ᵥ v)).re :=
    hs.re_dotProduct_nonneg _
  rw [star_dotProduct_projMatrix_mul_mul_mulVec, Q.projMatrix_mulVec_of_mem hv, he] at hu
  refine le_trans (mul_le_mul_of_nonneg_left ?_ h0) (sub_nonneg.1 hu)
  calc
    _ = ∑ i ∈ I, w i * P.mass v univ := by rw [← sum_mul, h1, one_mul]
    _ ≤ _ := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (P.mass_antitone v (subset_univ _)) (hw i hi)

/-- A mass bound valid on every codeword bounds the squared overlap with
the whole code of a state that passes all tests. -/
theorem JointTests.mul_projector_le_of_mass_le (P : JointTests ι n)
    {c : ℝ} (h0 : 0 ≤ c)
    (hm : ∀ v ∈ Q, c * P.mass v univ ≤ ‖WithLp.toLp 2 v‖ ^ 2)
    (φ : EuclideanSpace ℂ n) (hφ : P.joint univ *ᵥ φ.ofLp = φ.ofLp) :
    c * ‖toEuclideanLin Q.projMatrix φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
  let ψ := toEuclideanLin Q.projMatrix φ
  change c * ‖ψ‖ ^ 2 ≤ _
  by_cases hψ : ψ = 0
  · simp [hψ]
  have hp := P.normSq_projector_le_mass_mul_normSq Q φ hφ
  have hb := hm ψ.ofLp (Q.projMatrix_mulVec_mem _)
  rw [WithLp.toLp_ofLp] at hb
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < ‖ψ‖ ^ 2)).mp
  calc
    _ = c * (‖ψ‖ ^ 2) ^ 2 := by ring
    _ ≤ c * (P.mass ψ.ofLp univ * ‖φ‖ ^ 2) := mul_le_mul_of_nonneg_left hp h0
    _ ≤ ‖φ‖ ^ 2 * ‖ψ‖ ^ 2 := by
      rw [← mul_assoc, mul_comm (‖φ‖ ^ 2)]
      exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

end QCode
