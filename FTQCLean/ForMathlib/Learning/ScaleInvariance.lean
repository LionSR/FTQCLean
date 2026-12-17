/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Scale-invariant losses: normalization layers and gradient descent

A loss `f` on the weights is *scale invariant* if `f (c • w) = f w` for `c > 0`; this is the
case for any network whose weights feed a normalization layer (batch/layer/weight
normalization), e.g. `f w = L (w / ‖w‖)` (`ScaleInvariance.isScaleInvariant_normalize`).

* `ScaleInvariance.inner_grad_self`: the gradient is orthogonal to the weights,
  `⟪∇f(w), w⟫ = 0` (Euler's identity for degree-0 homogeneity).
* `ScaleInvariance.norm_sq_step`: hence a gradient step `w - η ∇f(w)` increases the squared norm
  by exactly `η² ‖∇f(w)‖²`, and along gradient descent
  `‖w_T‖² = ‖w_0‖² + η² ∑_{t<T} ‖∇f(w_t)‖²` (`ScaleInvariance.norm_sq_gd`): the weight norm
  grows monotonically, which automatically decays the effective learning rate `η / ‖w‖²`.

## References

* S. Arora, Z. Li, K. Lyu, *Theoretical analysis of auto rate-tuning by batch normalization*,
  ICLR 2019.
* T. van Laarhoven, *L2 regularization versus batch and weight normalization*,
  arXiv:1706.05350 (2017).
-/

open InnerProductSpace

namespace ScaleInvariance

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `f` is invariant under positive rescaling of its argument. -/
def IsScaleInvariant (f : F → ℝ) : Prop := ∀ c : ℝ, 0 < c → ∀ w, f (c • w) = f w

/-- Any loss of the normalized weights `w / ‖w‖` is scale invariant. -/
theorem isScaleInvariant_normalize (L : F → ℝ) : IsScaleInvariant fun w => L (‖w‖⁻¹ • w) := by
  intro c hc w
  simp only
  congr 1
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_assoc,
    mul_comm ‖w‖⁻¹ c, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

variable [CompleteSpace F]

/-- **The gradient of a scale-invariant loss is orthogonal to the weights.** -/
theorem inner_grad_self {f : F → ℝ} (hf : IsScaleInvariant f) {w g : F}
    (hg : HasGradientAt f g w) : inner ℝ g w = 0 := by
  have hline : HasDerivAt (fun t : ℝ => (1 + t) • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const w
  have hf' : HasFDerivAt f (toDual ℝ F g) ((1 + (0 : ℝ)) • w) := by
    simpa using hasGradientAt_iff_hasFDerivAt.1 hg
  have hcomp := hf'.comp_hasDerivAt (0 : ℝ) hline
  have hconst : HasDerivAt (fun t : ℝ => f ((1 + t) • w)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (f w)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    exact hf (1 + t) (by linarith [Set.mem_Ioi.1 ht]) w
  have := hcomp.unique hconst
  simpa using this

/-- **A gradient step on a scale-invariant loss increases the squared norm** by exactly
`η² ‖∇f(w)‖²`. -/
theorem norm_sq_step {f : F → ℝ} (hf : IsScaleInvariant f) {w g : F} (hg : HasGradientAt f g w)
    (η : ℝ) : ‖w - η • g‖ ^ 2 = ‖w‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, inner_grad_self hf hg, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **Gradient descent on a scale-invariant loss**: `‖w_T‖² = ‖w_0‖² + η² ∑_{t<T} ‖g_t‖²`. -/
theorem norm_sq_gd {f : F → ℝ} (hf : IsScaleInvariant f) (η : ℝ) (w g : ℕ → F)
    (hg : ∀ t, HasGradientAt f (g t) (w t)) (hstep : ∀ t, w (t + 1) = w t - η • g t) (T : ℕ) :
    ‖w T‖ ^ 2 = ‖w 0‖ ^ 2 + η ^ 2 * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [hstep, norm_sq_step hf (hg T), ih, Finset.sum_range_succ]
    ring

/-- The weight norm never decreases along gradient descent. -/
theorem norm_le_gd {f : F → ℝ} (hf : IsScaleInvariant f) (η : ℝ) (w g : ℕ → F)
    (hg : ∀ t, HasGradientAt f (g t) (w t)) (hstep : ∀ t, w (t + 1) = w t - η • g t) (T : ℕ) :
    ‖w 0‖ ≤ ‖w T‖ := by
  have h := norm_sq_gd hf η w g hg hstep T
  have : 0 ≤ η ^ 2 * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [norm_nonneg (w T)]

end ScaleInvariance
