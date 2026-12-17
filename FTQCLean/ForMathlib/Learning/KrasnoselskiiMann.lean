/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.FirmlyNonexpansive

/-!
# The Krasnoselskii–Mann iteration

For a nonexpansive map `R` on a real inner product space and a relaxation parameter
`λ ∈ [0, 1]`, the Krasnoselskii–Mann iteration is `x_{k+1} = (1 - λ) x_k + λ R x_k`.

* `KM.norm_comb_sq`: the convex-combination identity
  `‖(1 - λ) a + λ b‖² = (1 - λ)‖a‖² + λ‖b‖² - λ(1 - λ)‖a - b‖²`.
* `KM.step_dist`: for every fixed point `p` of `R`,
  `‖x_{k+1} - p‖² + λ(1 - λ)‖x_k - R x_k‖² ≤ ‖x_k - p‖²` (Fejér monotonicity).
* `KM.sum_residual_le`: `λ(1 - λ) ∑_{k<K} ‖x_k - R x_k‖² ≤ ‖x₀ - p‖²`.
* `KM.residual_anti`: the residual `‖x_k - R x_k‖` is nonincreasing, so
  `KM.last_residual_le`: `(K + 1) λ(1 - λ) ‖x_K - R x_K‖² ≤ ‖x₀ - p‖²`.
* `KM.reflect_nonexpansive`: if `T` is firmly nonexpansive then the reflection `2T - I` is
  nonexpansive (the converse of `FNE.firmly_half`); hence the Douglas–Rachford iteration is a
  Krasnoselskii–Mann iteration with `λ = 1/2`.

## References

* M. A. Krasnoselskii, *Two remarks on the method of successive approximations*, Uspehi Mat.
  Nauk 10 (1955).
* W. R. Mann, *Mean value methods in iteration*, Proc. AMS 4 (1953).
* H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer (2011), Theorem 5.15.
-/

open Finset

namespace KM

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_comb_sq (t : ℝ) (a b : E) :
    ‖(1 - t) • a + t • b‖ ^ 2 =
      (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - t * (1 - t) * ‖a - b‖ ^ 2 := by
  rw [@norm_add_sq_real, @norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
    real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  ring

variable {R : E → E} {t : ℝ} {p : E}

/-- The Krasnoselskii–Mann iterates. -/
def iter (R : E → E) (t : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => (1 - t) • iter R t x₀ k + t • R (iter R t x₀ k)

theorem iter_succ (x₀ : E) (k : ℕ) :
    iter R t x₀ (k + 1) = (1 - t) • iter R t x₀ k + t • R (iter R t x₀ k) := rfl

/-- One step: `‖x' - p‖² + t(1-t)‖x - Rx‖² ≤ ‖x - p‖²`. -/
theorem step_dist (hR : ∀ x y, ‖R x - R y‖ ≤ ‖x - y‖) (hp : R p = p) (ht0 : 0 ≤ t)
    (x : E) :
    ‖((1 - t) • x + t • R x) - p‖ ^ 2 + t * (1 - t) * ‖x - R x‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
  have e : ((1 - t) • x + t • R x) - p = (1 - t) • (x - p) + t • (R x - p) := by module
  have e2 : (x - p) - (R x - p) = x - R x := by abel
  rw [e, norm_comb_sq, e2]
  have h := hR x p
  rw [hp] at h
  have h2 : ‖R x - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith

/-- **Summable residuals.** -/
theorem sum_residual_le (hR : ∀ x y, ‖R x - R y‖ ≤ ‖x - y‖) (hp : R p = p) (ht0 : 0 ≤ t)
    (x₀ : E) (K : ℕ) :
    t * (1 - t) * ∑ k ∈ range K, ‖iter R t x₀ k - R (iter R t x₀ k)‖ ^ 2 ≤ ‖x₀ - p‖ ^ 2 := by
  have key : ∀ K, t * (1 - t) * ∑ k ∈ range K, ‖iter R t x₀ k - R (iter R t x₀ k)‖ ^ 2 ≤
      ‖x₀ - p‖ ^ 2 - ‖iter R t x₀ K - p‖ ^ 2 := by
    intro K
    induction K with
    | zero => simp [iter]
    | succ K ih =>
      rw [sum_range_succ, mul_add]
      have := step_dist hR hp ht0 (iter R t x₀ K)
      rw [iter_succ]
      linarith
  linarith [key K, sq_nonneg ‖iter R t x₀ K - p‖]

/-- **The residual is nonincreasing.** -/
theorem residual_anti (hR : ∀ x y, ‖R x - R y‖ ≤ ‖x - y‖) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x₀ : E) (k : ℕ) :
    ‖iter R t x₀ (k + 1) - R (iter R t x₀ (k + 1))‖ ≤ ‖iter R t x₀ k - R (iter R t x₀ k)‖ := by
  set x := iter R t x₀ k
  set x' := iter R t x₀ (k + 1)
  have hx' : x' = (1 - t) • x + t • R x := iter_succ x₀ k
  have e : x' - R x' = (1 - t) • (x - R x) + (R x - R x') := by rw [hx']; module
  have e2 : x - x' = t • (x - R x) := by rw [hx']; module
  rw [e]
  calc ‖(1 - t) • (x - R x) + (R x - R x')‖ ≤ ‖(1 - t) • (x - R x)‖ + ‖R x - R x'‖ :=
        norm_add_le _ _
    _ ≤ (1 - t) * ‖x - R x‖ + ‖x - x'‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
        exact add_le_add le_rfl (hR x x')
    _ = ‖x - R x‖ := by
        rw [e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]; ring

theorem residual_anti' (hR : ∀ x y, ‖R x - R y‖ ≤ ‖x - y‖) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (x₀ : E) {j k : ℕ} (hjk : j ≤ k) :
    ‖iter R t x₀ k - R (iter R t x₀ k)‖ ≤ ‖iter R t x₀ j - R (iter R t x₀ j)‖ := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact (residual_anti hR ht0 ht1 x₀ _).trans ih

/-- **Last-iterate rate** `‖x_K - R x_K‖² ≤ ‖x₀ - p‖² / ((K+1) t (1-t))`. -/
theorem last_residual_le (hR : ∀ x y, ‖R x - R y‖ ≤ ‖x - y‖) (hp : R p = p) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (x₀ : E) (K : ℕ) :
    (K + 1 : ℝ) * (t * (1 - t)) * ‖iter R t x₀ K - R (iter R t x₀ K)‖ ^ 2 ≤
      ‖x₀ - p‖ ^ 2 := by
  have hsum := sum_residual_le hR hp ht0 x₀ (K + 1)
  have hle : ∑ _k ∈ range (K + 1), ‖iter R t x₀ K - R (iter R t x₀ K)‖ ^ 2 ≤
      ∑ k ∈ range (K + 1), ‖iter R t x₀ k - R (iter R t x₀ k)‖ ^ 2 :=
    sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _)
      (residual_anti' hR ht0 ht1 x₀ (Nat.lt_succ_iff.1 (mem_range.1 hk))) 2
  rw [sum_const, card_range, nsmul_eq_mul] at hle
  push_cast at hle
  have hc : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  nlinarith

/-- **Reflections of firmly nonexpansive maps are nonexpansive.** -/
theorem reflect_nonexpansive {T : E → E} (hT : FNE.Firmly T) (x y : E) :
    ‖((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y)‖ ≤ ‖x - y‖ := by
  have e : ((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y) = (2 : ℝ) • (T x - T y) - (x - y) := by
    module
  have h := hT x y
  have hsq : ‖((2 : ℝ) • T x - x) - ((2 : ℝ) • T y - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [e, @norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_comm]
    norm_num
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

end KM
