/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Gradient clipping is the projection onto a ball

Clipping a gradient `g` at threshold `c > 0` rescales it to norm `c` when it is longer:
`clip c g = min(1, c / ‖g‖) · g`.

* `Clipping.norm_clip_le`: `‖clip c g‖ ≤ c`; `Clipping.clip_of_norm_le`: short gradients are
  untouched; `Clipping.inner_clip_nonneg`: clipping preserves the direction, so a descent
  direction stays a descent direction.
* `Clipping.clip_variational`: the projection inequality `⟨g - clip g, y - clip g⟩ ≤ 0` for
  every `y` in the closed ball of radius `c`; hence clipping is the Euclidean projection onto the
  ball (`Clipping.clip_isClosest`).
* `Clipping.firmly_nonexpansive`, `Clipping.nonexpansive`: like every projection onto a convex
  set, clipping is firmly nonexpansive: `‖clip g - clip h‖² ≤ ⟨g - h, clip g - clip h⟩`, so
  `‖clip g - clip h‖ ≤ ‖g - h‖`.

## References

* R. Pascanu, T. Mikolov, Y. Bengio, *On the difficulty of training recurrent neural networks*,
  ICML (2013).
-/

open RealInnerProductSpace

namespace Clipping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Gradient clipping at threshold `c`. -/
noncomputable def clip (c : ℝ) (g : E) : E := if ‖g‖ ≤ c then g else (c / ‖g‖) • g

theorem clip_of_norm_le {c : ℝ} {g : E} (h : ‖g‖ ≤ c) : clip c g = g := by simp [clip, h]

theorem clip_of_lt {c : ℝ} {g : E} (h : c < ‖g‖) : clip c g = (c / ‖g‖) • g := by
  simp [clip, not_le.2 h]

/-- **Clipped gradients have norm at most `c`.** -/
theorem norm_clip_le {c : ℝ} (hc : 0 ≤ c) (g : E) : ‖clip c g‖ ≤ c := by
  rcases le_or_gt ‖g‖ c with h | h
  · rwa [clip_of_norm_le h]
  · have hg : 0 < ‖g‖ := hc.trans_lt h
    rw [clip_of_lt h, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hc hg.le),
      div_mul_cancel₀ _ hg.ne']

/-- **Clipping preserves the direction.** -/
theorem inner_clip_nonneg {c : ℝ} (hc : 0 ≤ c) (g : E) : 0 ≤ ⟪clip c g, g⟫ := by
  rcases le_or_gt ‖g‖ c with h | h
  · rw [clip_of_norm_le h, real_inner_self_eq_norm_sq]; positivity
  · have hg : 0 < ‖g‖ := hc.trans_lt h
    rw [clip_of_lt h, real_inner_smul_left, real_inner_self_eq_norm_sq]
    positivity

/-- **The projection inequality.** -/
theorem clip_variational {c : ℝ} (hc : 0 ≤ c) (g : E) {y : E} (hy : ‖y‖ ≤ c) :
    ⟪g - clip c g, y - clip c g⟫ ≤ 0 := by
  rcases le_or_gt ‖g‖ c with h | h
  · rw [clip_of_norm_le h, sub_self, inner_zero_left]
  · have hg : 0 < ‖g‖ := hc.trans_lt h
    rw [clip_of_lt h]
    have e1 : g - (c / ‖g‖) • g = (1 - c / ‖g‖) • g := by rw [sub_smul, one_smul]
    rw [e1, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    have h1 : 0 ≤ 1 - c / ‖g‖ := by
      rw [sub_nonneg, div_le_one hg]; exact h.le
    have h2 : ⟪g, y⟫ ≤ ‖g‖ * c :=
      (real_inner_le_norm g y).trans (mul_le_mul_of_nonneg_left hy hg.le)
    have h3 : c / ‖g‖ * ‖g‖ ^ 2 = c * ‖g‖ := by field_simp
    rw [h3]
    have : ⟪g, y⟫ - c * ‖g‖ ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos h1 this

/-- **Clipping is the nearest point of the ball.** -/
theorem clip_isClosest {c : ℝ} (hc : 0 ≤ c) (g : E) {y : E} (hy : ‖y‖ ≤ c) :
    ‖g - clip c g‖ ≤ ‖g - y‖ := by
  have hv := clip_variational hc g hy
  have key : ‖g - y‖ ^ 2 = ‖g - clip c g‖ ^ 2 + ‖clip c g - y‖ ^ 2 -
      2 * ⟪g - clip c g, y - clip c g⟫ := by
    have : g - y = (g - clip c g) - (y - clip c g) := by abel
    rw [this, norm_sub_sq_real, ← norm_neg (y - clip c g), neg_sub]
    ring
  have : ‖g - clip c g‖ ^ 2 ≤ ‖g - y‖ ^ 2 := by nlinarith [sq_nonneg ‖clip c g - y‖]
  nlinarith [norm_nonneg (g - clip c g), norm_nonneg (g - y)]

/-- **Clipping is firmly nonexpansive.** -/
theorem firmly_nonexpansive {c : ℝ} (hc : 0 ≤ c) (g h : E) :
    ‖clip c g - clip c h‖ ^ 2 ≤ ⟪g - h, clip c g - clip c h⟫ := by
  have h1 := clip_variational hc g (norm_clip_le hc h)
  have h2 := clip_variational hc h (norm_clip_le hc g)
  have e : g - h = (g - clip c g) - (h - clip c h) + (clip c g - clip c h) := by abel
  rw [e, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
  have h1' : ⟪g - clip c g, clip c g - clip c h⟫ ≥ 0 := by
    rw [← neg_sub (clip c h) (clip c g), inner_neg_right]; linarith
  have h2' : ⟪h - clip c h, clip c g - clip c h⟫ ≤ 0 := h2
  linarith

/-- **Clipping is `1`-Lipschitz.** -/
theorem nonexpansive {c : ℝ} (hc : 0 ≤ c) (g h : E) : ‖clip c g - clip c h‖ ≤ ‖g - h‖ := by
  have h1 := firmly_nonexpansive hc g h
  have h2 := real_inner_le_norm (g - h) (clip c g - clip c h)
  rcases (norm_nonneg (clip c g - clip c h)).eq_or_lt with h0 | h0
  · rw [← h0]; exact norm_nonneg _
  · nlinarith

end Clipping
