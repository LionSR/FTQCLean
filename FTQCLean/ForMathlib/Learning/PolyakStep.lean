/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The subgradient method with Polyak's step size

Let `f` be convex on a real inner product space with subgradients `g x`
(`f y ≥ f x + ⟨g x, y - x⟩`), minimized at `x⋆` with value `f⋆`. Polyak's step size uses the
optimal value: `x_{t+1} = x_t - ((f x_t - f⋆) / ‖g x_t‖²) g x_t`.

* `PolyakStep.step_dist`: `‖x_{t+1} - x⋆‖² ≤ ‖x_t - x⋆‖² - (f x_t - f⋆)² / ‖g x_t‖²`; the
  distance to every minimizer decreases monotonically.
* `PolyakStep.sum_sq_gap_le`: if `‖g‖ ≤ G`, then `∑_{t < T} (f x_t - f⋆)² ≤ G² ‖x₀ - x⋆‖²`.
* `PolyakStep.exists_good` (**rate**): some `t < T` has `(f x_t - f⋆)² ≤ G² ‖x₀ - x⋆‖² / T`,
  i.e. `min_t f x_t - f⋆ ≤ G ‖x₀ - x⋆‖ / √T`, with no step size to tune.

## References

* B. T. Polyak, *Minimization of unsmooth functionals*, USSR Comput. Math. Math. Phys. 9
  (1969), 14–29.
* E. Hazan, S. Kakade, *Revisiting the Polyak step size*, arXiv:1905.00313.
-/

open Finset

namespace PolyakStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One Polyak step. -/
noncomputable def step (f : E → ℝ) (g : E → E) (fstar : ℝ) (x : E) : E :=
  x - ((f x - fstar) / ‖g x‖ ^ 2) • g x

/-- The iterates. -/
noncomputable def iter (f : E → ℝ) (g : E → E) (fstar : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => step f g fstar (iter f g fstar x₀ t)

variable {f : E → ℝ} {g : E → E} {xstar : E}

/-- At a point with zero subgradient the gap vanishes. -/
theorem gap_eq_zero (hsub : ∀ x y, f x + inner ℝ (g x) (y - x) ≤ f y)
    (hmin : ∀ y, f xstar ≤ f y) {x : E} (hg : g x = 0) : f x - f xstar = 0 := by
  have := hsub x xstar
  rw [hg, inner_zero_left, add_zero] at this
  linarith [hmin x]

/-- **One step of Polyak's method.** -/
theorem step_dist (hsub : ∀ x y, f x + inner ℝ (g x) (y - x) ≤ f y)
    (hmin : ∀ y, f xstar ≤ f y) (x : E) :
    ‖step f g (f xstar) x - xstar‖ ^ 2 ≤
      ‖x - xstar‖ ^ 2 - (f x - f xstar) ^ 2 / ‖g x‖ ^ 2 := by
  set η := (f x - f xstar) / ‖g x‖ ^ 2
  have hlin : f x - f xstar ≤ inner ℝ (g x) (x - xstar) := by
    have := hsub x xstar
    rw [← neg_sub x xstar, inner_neg_right] at this
    linarith
  have e : step f g (f xstar) x - xstar = (x - xstar) - η • g x := by
    simp only [step, η]; abel
  rw [e, @norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rcases eq_or_ne ‖g x‖ 0 with h0 | h0
  · simp [η, h0]
  have hg2 : 0 < ‖g x‖ ^ 2 := by positivity
  have hη : η * ‖g x‖ ^ 2 = f x - f xstar := div_mul_cancel₀ _ hg2.ne'
  have hpos : 0 ≤ f x - f xstar := sub_nonneg.2 (hmin x)
  have key : (f x - f xstar) ^ 2 / ‖g x‖ ^ 2 = η * (f x - f xstar) := by
    rw [← hη]; field_simp
  rw [key, real_inner_comm]
  have hη0 : 0 ≤ η := div_nonneg hpos hg2.le
  nlinarith [mul_le_mul_of_nonneg_left hlin hη0]

/-- **Monotone progress** with bounded subgradients. -/
theorem step_dist' (hsub : ∀ x y, f x + inner ℝ (g x) (y - x) ≤ f y)
    (hmin : ∀ y, f xstar ≤ f y) {G : ℝ} (hgG : ∀ x, ‖g x‖ ≤ G) (x : E) :
    ‖step f g (f xstar) x - xstar‖ ^ 2 ≤ ‖x - xstar‖ ^ 2 - (f x - f xstar) ^ 2 / G ^ 2 := by
  refine (step_dist hsub hmin x).trans ?_
  rcases eq_or_ne (g x) 0 with h0 | h0
  · rw [gap_eq_zero hsub hmin h0]; simp
  · have hpos : 0 < ‖g x‖ := norm_pos_iff.2 h0
    have : (f x - f xstar) ^ 2 / G ^ 2 ≤ (f x - f xstar) ^ 2 / ‖g x‖ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hpos.le (hgG x) 2)
    linarith

/-- **The squared gaps are summable.** -/
theorem sum_sq_gap_le (hsub : ∀ x y, f x + inner ℝ (g x) (y - x) ≤ f y)
    (hmin : ∀ y, f xstar ≤ f y) {G : ℝ} (hG : 0 < G) (hgG : ∀ x, ‖g x‖ ≤ G) (x₀ : E) (T : ℕ) :
    ∑ t ∈ range T, (f (iter f g (f xstar) x₀ t) - f xstar) ^ 2 ≤ G ^ 2 * ‖x₀ - xstar‖ ^ 2 := by
  have key : ∀ T, ∑ t ∈ range T, (f (iter f g (f xstar) x₀ t) - f xstar) ^ 2 / G ^ 2 ≤
      ‖x₀ - xstar‖ ^ 2 - ‖iter f g (f xstar) x₀ T - xstar‖ ^ 2 := by
    intro T
    induction T with
    | zero => simp [iter]
    | succ T ih =>
      rw [sum_range_succ]
      have := step_dist' hsub hmin hgG (iter f g (f xstar) x₀ T)
      simp only [iter] at this ⊢
      linarith
  have h := key T
  rw [← sum_div, div_le_iff₀ (by positivity)] at h
  nlinarith [sq_nonneg ‖iter f g (f xstar) x₀ T - xstar‖, sq_nonneg G]

/-- **The `G D / √T` rate**, in squared form. -/
theorem exists_good (hsub : ∀ x y, f x + inner ℝ (g x) (y - x) ≤ f y)
    (hmin : ∀ y, f xstar ≤ f y) {G : ℝ} (hG : 0 < G) (hgG : ∀ x, ‖g x‖ ≤ G) (x₀ : E) {T : ℕ}
    (hT : 0 < T) : ∃ t < T, (f (iter f g (f xstar) x₀ t) - f xstar) ^ 2 ≤
      G ^ 2 * ‖x₀ - xstar‖ ^ 2 / T := by
  by_contra hno
  push Not at hno
  have hsum := sum_sq_gap_le hsub hmin hG hgG x₀ T
  have hlt : ∑ _t ∈ range T, G ^ 2 * ‖x₀ - xstar‖ ^ 2 / T <
      ∑ t ∈ range T, (f (iter f g (f xstar) x₀ t) - f xstar) ^ 2 :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.2 hT.ne') fun t ht => hno t (mem_range.1 ht)
  rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)] at hlt
  linarith

end PolyakStep
