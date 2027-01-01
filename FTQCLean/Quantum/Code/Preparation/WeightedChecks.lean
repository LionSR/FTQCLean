/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.CheckBand
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Real functions of the outcomes of commuting binary checks

A weighted sum of the joint projectors implements a coherent filter.
To commute with another test it suffices to ignore precisely the
coordinates which that test can disturb.
-/

open Matrix Finset

namespace QCode.CheckBand

variable {n κ Ω : Type*} [Fintype n] [DecidableEq n] [Fintype Ω]
    {V : Ω → QCode n} {F : Ω → Finset κ}
    {M : Matrix n n ℂ}

/-- A real weight on each pattern of failed tests. -/
noncomputable def reweight (V : Ω → QCode n) (F : Ω → Finset κ) (f : Finset κ → ℝ) :
    Matrix n n ℂ :=
  ∑ y, (f (F y) : ℂ) • (V y).projMatrix

theorem reweight_sub (V : Ω → QCode n) (F : Ω → Finset κ) (f g : Finset κ → ℝ) :
    reweight V F f - reweight V F g = reweight V F (f - g) := by
  simp [reweight, sub_smul, sum_sub_distrib]

theorem reweight_mem {Q : QCode n} {f : Finset κ → ℝ}
    (h : ∀ y, f (F y) ≠ 0 → V y ≤ Q) (v : n → ℂ) :
    reweight V F f *ᵥ v ∈ Q := by
  rw [reweight, sum_mulVec]
  refine Submodule.sum_mem _ fun y _ => ?_
  rw [smul_mulVec]
  by_cases he : f (F y) = 0
  · simp [he]
  · exact Q.smul_mem _ (h y he ((V y).projMatrix_mulVec_mem v))

variable [DecidableEq κ] {P : JointTests κ n} (h : (⊤ : QCode n).CheckBand P univ V F)
include h

private theorem complete : ∑ y, (V y).projMatrix = 1 := by
  rw [← h.proj, Submodule.projMatrix_top]

private theorem agree {x y : Ω} (hn : (V x).projMatrix * M * (V y).projMatrix ≠ 0)
    (j : κ) (hc : Commute (P.joint {j}) M) : j ∈ F x ↔ j ∈ F y := by
  have hx := congrArg Matrix.conjTranspose (h.joint_sector (mem_univ x) {j})
  rw [conjTranspose_mul, Submodule.conjTranspose_projMatrix, (P.hermitian _).eq] at hx
  have he : (V x).projMatrix * P.joint {j} * M * (V y).projMatrix =
      (V x).projMatrix * M * (P.joint {j} * (V y).projMatrix) := by
    rw [Matrix.mul_assoc _ _ M, hc.eq, ← Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hx, h.joint_sector (mem_univ y)] at he
  by_cases hx' : j ∈ F x <;> by_cases hy' : j ∈ F y <;> simp_all [Ne.symm hn]

/-- Removing all outcomes that can change makes the weighted
operator commute exactly, even if the original weight was nonlinear. -/
theorem commute_reweight {f : Finset κ → ℝ}
    (hf : ∀ x y, (∀ j, Commute (P.joint {j}) M → (j ∈ F x ↔ j ∈ F y)) →
      f (F x) = f (F y)) : Commute (reweight V F f) M := by
  change _ * _ = _ * _
  calc
    _ = reweight V F f * M * ∑ y, (V y).projMatrix := by rw [h.complete, Matrix.mul_one]
    _ = (∑ x, (V x).projMatrix) * M * reweight V F f := by
      simp only [reweight, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      simp only [Finset.smul_sum]
      refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
      by_cases hn : (V x).projMatrix * M * (V y).projMatrix = 0
      · simp [hn]
      · rw [hf x y (h.agree hn)]
    _ = _ := by rw [h.complete, Matrix.one_mul]

private theorem reweight_sector (f : Finset κ → ℝ) (y : Ω) :
    reweight V F f * (V y).projMatrix = (f (F y) : ℂ) • (V y).projMatrix := by
  conv_rhs => rw [← Matrix.one_mul (V y).projMatrix, ← h.complete]
  rw [reweight, Matrix.sum_mul, Matrix.sum_mul, Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mul]
  by_cases hn : (V x).projMatrix * (V y).projMatrix = 0
  · simp [hn]
  · have he : F x = F y := Finset.ext fun j =>
      h.agree (M := 1) (by rwa [Matrix.mul_one]) j (Commute.one_right _)
    rw [he]

/-- Squared norm after reweighting, with no multiplier for the
number of populated sectors. -/
theorem norm_sq_reweight (f : Finset κ → ℝ) (v : n → ℂ) :
    ‖WithLp.toLp 2 (reweight V F f *ᵥ v)‖ ^ 2 =
      ∑ y, ‖WithLp.toLp 2 ((V y).projMatrix *ᵥ v)‖ ^ 2 * f (F y) ^ 2 := by
  have hs : (reweight V F f)ᴴ = reweight V F f := by
    simp [reweight, conjTranspose_sum]
  have he : (reweight V F f)ᴴ * reweight V F f =
      ∑ y, (f (F y) ^ 2 : ℂ) • (V y).projMatrix := by
    rw [hs]
    conv_lhs => rhs; unfold reweight
    rw [Matrix.mul_sum]
    exact sum_congr rfl fun y _ => by rw [Matrix.mul_smul, h.reweight_sector, smul_smul, pow_two]
  have hv (w : n → ℂ) : (star w ⬝ᵥ w).re = ‖WithLp.toLp 2 w‖ ^ 2 :=
    re_star_dotProduct_self_eq_norm_sq _
  rw [← hv, star_mulVec_dotProduct_mulVec, he, sum_mulVec,
    dotProduct_sum, Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← hv, star_mulVec_dotProduct_mulVec,
    Submodule.conjTranspose_projMatrix, Submodule.projMatrix_mul_self, smul_mulVec,
    dotProduct_smul, smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_comm]

end QCode.CheckBand
