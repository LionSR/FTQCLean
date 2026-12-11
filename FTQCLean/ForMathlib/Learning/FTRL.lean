/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Follow the regularized leader: regret `≤ R(u) - R(x₀) + ∑ ‖gₜ‖²/σ`

Online linear optimization over a convex set `C` in a real inner product space: at round `t`
the learner plays `xₜ ∈ C`, then sees the loss vector `gₜ` and pays `⟪gₜ, xₜ⟫`.
*Follow the regularized leader* (FTRL) with regularizer `R` plays a minimizer over `C` of
`Fₜ(y) = R(y) + ⟪∑_{s<t} g_s, y⟫`.

* `FTRL.be_the_leader` (Kalai–Vempala): `R(x₀) + ∑_{t<T} ⟪gₜ, xₜ₊₁⟫ ≤ F_T(u)` for every
  `u ∈ C`; this uses only that each `xₜ` minimizes `Fₜ`.
* `FTRL.regret_le_stability`: hence the regret against `u` is at most
  `R(u) - R(x₀) + ∑_{t<T} ⟪gₜ, xₜ - xₜ₊₁⟫`.
* `FTRL.growth`: a minimizer `x` over `C` of a `σ`-strongly convex function `G` satisfies the
  quadratic growth bound `G(x) + σ/2 ‖y - x‖² ≤ G(y)` for `y ∈ C`.
* `FTRL.stability_le`: if `R` is `σ`-strongly convex (`StrongConvexOn C σ R`), consecutive
  leaders are close, `⟪gₜ, xₜ - xₜ₊₁⟫ ≤ ‖gₜ‖²/σ`.

**Theorem** (`FTRL.regret_le`). For `σ`-strongly convex `R` and `u ∈ C`,
`∑_{t<T} ⟪gₜ, xₜ - u⟫ ≤ R(u) - R(x₀) + ∑_{t<T} ‖gₜ‖² / σ`.

With `R = ‖·‖²/(2η)` this recovers lazy projected online gradient descent; with negative
entropy on the simplex it is Hedge.

## References

* S. Shalev-Shwartz, *Online learning and online convex optimization*, Found. Trends Mach.
  Learn. 4 (2012), Thm. 2.11 and Lemma 2.3.
* E. Hazan, *Introduction to Online Convex Optimization* (2nd ed., 2022), §5.3.
* A. Kalai and S. Vempala, *Efficient algorithms for online decision problems*, J. Comput.
  System Sci. 71 (2005).
-/

open Finset

namespace FTRL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The regularized cumulative loss after `t` rounds. -/
def F (R : E → ℝ) (g : ℕ → E) (t : ℕ) (y : E) : ℝ := R y + inner ℝ (∑ s ∈ range t, g s) y

theorem F_succ (R : E → ℝ) (g : ℕ → E) (t : ℕ) (y : E) :
    F R g (t + 1) y = F R g t y + inner ℝ (g t) y := by
  simp only [F, sum_range_succ, inner_add_left]; ring

/-- **Be-the-leader lemma**: playing tomorrow's leader is at least as good as any fixed point
(including the regularizer). -/
theorem be_the_leader (R : E → ℝ) (g : ℕ → E) (C : Set E) (x : ℕ → E) (hxC : ∀ t, x t ∈ C)
    (hmin : ∀ t, ∀ y ∈ C, F R g t (x t) ≤ F R g t y) (T : ℕ) {u : E} (hu : u ∈ C) :
    R (x 0) + ∑ t ∈ range T, inner ℝ (g t) (x (t + 1)) ≤ F R g T u := by
  suffices h : R (x 0) + ∑ t ∈ range T, inner ℝ (g t) (x (t + 1)) ≤ F R g T (x T) from
    h.trans (hmin T u hu)
  induction T with
  | zero => simp [F]
  | succ T ih =>
    rw [sum_range_succ, F_succ, ← add_assoc]
    have := hmin T (x (T + 1)) (hxC _)
    linarith

/-- The regret is at most the regularizer range plus the stability terms. -/
theorem regret_le_stability (R : E → ℝ) (g : ℕ → E) (C : Set E) (x : ℕ → E)
    (hxC : ∀ t, x t ∈ C) (hmin : ∀ t, ∀ y ∈ C, F R g t (x t) ≤ F R g t y) (T : ℕ) {u : E}
    (hu : u ∈ C) :
    ∑ t ∈ range T, inner ℝ (g t) (x t - u) ≤
      R u - R (x 0) + ∑ t ∈ range T, inner ℝ (g t) (x t - x (t + 1)) := by
  have h := be_the_leader R g C x hxC hmin T hu
  simp only [F, sum_inner] at h
  simp only [inner_sub_right, sum_sub_distrib]
  linarith

/-- **Quadratic growth at a minimizer** of a strongly convex function. -/
theorem growth {C : Set E} {σ : ℝ} {G : E → ℝ} (hG : StrongConvexOn C σ G) {x : E} (hx : x ∈ C)
    (hmin : ∀ y ∈ C, G x ≤ G y) {y : E} (hy : y ∈ C) : G x + σ / 2 * ‖y - x‖ ^ 2 ≤ G y := by
  set D := ‖y - x‖ ^ 2
  -- for `θ ∈ (0, 1]`, `G y - G x ≥ σ/2 (1 - θ) D`
  have key : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → σ / 2 * (1 - θ) * D ≤ G y - G x := by
    intro θ h0 h1
    have hc := hG.2 hx hy (show (0 : ℝ) ≤ 1 - θ by linarith) h0.le (show 1 - θ + θ = 1 by ring)
    have hm := hmin _ (hG.1 hx hy (show (0 : ℝ) ≤ 1 - θ by linarith) h0.le
      (show 1 - θ + θ = 1 by ring))
    rw [smul_eq_mul, smul_eq_mul, norm_sub_rev] at hc
    have : θ * (σ / 2 * (1 - θ) * D) ≤ θ * (G y - G x) := by nlinarith
    exact le_of_mul_le_mul_left this h0
  have hlim : Filter.Tendsto (fun θ : ℝ => σ / 2 * (1 - θ) * D) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (σ / 2 * (1 - 0) * D)) :=
    ((continuous_const.mul (continuous_const.sub continuous_id)).mul
      continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), σ / 2 * (1 - θ) * D ≤ G y - G x := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
    exact key θ hθ.1 hθ.2.le
  have := le_of_tendsto hlim hev
  simp only [sub_zero, mul_one] at this
  linarith

/-- Adding a linear function preserves strong convexity. -/
theorem strongConvexOn_add_inner {C : Set E} {σ : ℝ} {R : E → ℝ} (hR : StrongConvexOn C σ R)
    (v : E) : StrongConvexOn C σ fun y => R y + inner ℝ v y := by
  refine ⟨hR.1, fun x hx y hy a b ha hb hab => ?_⟩
  have h := hR.2 hx hy ha hb hab
  simp only [smul_eq_mul, inner_add_right, inner_smul_right] at h ⊢
  nlinarith

/-- **Stability of FTRL**: with a `σ`-strongly convex regularizer, consecutive leaders satisfy
`⟪gₜ, xₜ - xₜ₊₁⟫ ≤ ‖gₜ‖²/σ`. -/
theorem stability_le {C : Set E} {σ : ℝ} (hσ : 0 < σ) {R : E → ℝ} (hR : StrongConvexOn C σ R)
    (g : ℕ → E) (x : ℕ → E) (hxC : ∀ t, x t ∈ C)
    (hmin : ∀ t, ∀ y ∈ C, F R g t (x t) ≤ F R g t y) (t : ℕ) :
    inner ℝ (g t) (x t - x (t + 1)) ≤ ‖g t‖ ^ 2 / σ := by
  have h1 := growth (strongConvexOn_add_inner hR (∑ s ∈ range t, g s)) (hxC t) (hmin t)
    (hxC (t + 1))
  have h2 := growth (strongConvexOn_add_inner hR (∑ s ∈ range (t + 1), g s)) (hxC (t + 1))
    (hmin (t + 1)) (hxC t)
  change F R g t (x t) + _ ≤ F R g t (x (t + 1)) at h1
  change F R g (t + 1) (x (t + 1)) + _ ≤ F R g (t + 1) (x t) at h2
  rw [F_succ, F_succ] at h2
  set n := ‖x t - x (t + 1)‖
  have hn : ‖x (t + 1) - x t‖ = n := norm_sub_rev _ _
  rw [hn] at h1
  set a := inner ℝ (g t) (x t - x (t + 1))
  have ha : a = inner ℝ (g t) (x t) - inner ℝ (g t) (x (t + 1)) := inner_sub_right _ _ _
  have hσn : σ * n ^ 2 ≤ a := by linarith
  have hcs : a ≤ ‖g t‖ * n := real_inner_le_norm _ _
  have hn0 : 0 ≤ n := norm_nonneg _
  have hg0 : 0 ≤ ‖g t‖ := norm_nonneg _
  have hsn : σ * n ≤ ‖g t‖ := by
    rcases hn0.lt_or_eq with hpos | hzero
    · nlinarith
    · rw [← hzero]; simp [hg0]
  rw [le_div_iff₀ hσ]
  nlinarith

/-- **FTRL regret bound**: for a `σ`-strongly convex regularizer `R` and any comparator
`u ∈ C`, `∑_{t<T} ⟪gₜ, xₜ - u⟫ ≤ R(u) - R(x₀) + ∑_{t<T} ‖gₜ‖²/σ`. -/
theorem regret_le {C : Set E} {σ : ℝ} (hσ : 0 < σ) {R : E → ℝ} (hR : StrongConvexOn C σ R)
    (g : ℕ → E) (x : ℕ → E) (hxC : ∀ t, x t ∈ C)
    (hmin : ∀ t, ∀ y ∈ C, F R g t (x t) ≤ F R g t y) (T : ℕ) {u : E} (hu : u ∈ C) :
    ∑ t ∈ range T, inner ℝ (g t) (x t - u) ≤ R u - R (x 0) + ∑ t ∈ range T, ‖g t‖ ^ 2 / σ :=
  (regret_le_stability R g C x hxC hmin T hu).trans (add_le_add_right
    (sum_le_sum fun t _ => stability_le hσ hR g x hxC hmin t) _)

end FTRL
