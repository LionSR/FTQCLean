/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.GradientDescent

/-!
# The subgradient method for strongly convex functions: an `O(1/T)` rate

Let `f` be `μ`-strongly convex (not necessarily smooth) on a convex set `C`, with subgradients
`gₜ` bounded by `G`. Projected subgradient descent with step sizes `ηₜ = 2/(μ(t + 1))`,
`x_{t+1} = P_C(xₜ - ηₜ gₜ)` for `t ≥ 1`, satisfies

`∑_{t=1}^T t (f(xₜ) - f(u)) ≤ T G² / μ`   (`SCSubgradient.weighted_sum_le`)

for every `u ∈ C`. Dividing by `∑ t = T(T+1)/2`, the `t`-weighted average of the
suboptimalities, and by convexity the value at the `t`-weighted average iterate, is at most
`2G² / (μ(T + 1))` (`SCSubgradient.weighted_avg_le`). This removes the `log T` factor of the
uniform average and matches the lower bound for this class.

The projection enters only through `‖P y - u‖ ≤ ‖y - u‖` for `u ∈ C`, which holds for metric
projections onto closed convex sets; with `C = E` take `P = id`.

## References

* S. Lacoste-Julien, M. Schmidt and F. Bach, *A simpler approach to obtaining an O(1/t)
  convergence rate for the projected stochastic subgradient method*, arXiv:1212.2002 (2012).
* S. Bubeck, *Convex Optimization: Algorithms and Complexity*, Theorem 3.9.
-/

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace SCSubgradient

variable {f : E → ℝ} {μ G : ℝ}

/-- The step sizes `ηₜ = 2/(μ(t+1))`. -/
noncomputable def η (μ : ℝ) (t : ℕ) : ℝ := 2 / (μ * (t + 1))

/-- **One step**: for `t ≥ 1`,
`t (f(xₜ) - f(u)) ≤ μ/4 (t(t-1) ‖xₜ - u‖² - (t+1)t ‖x_{t+1} - u‖²) + G²/μ`. -/
theorem step_le (hμ : 0 < μ) {x x' g u : E} {t : ℕ} (ht : 1 ≤ t)
    (hsc : f x - f u ≤ inner ℝ g (x - u) - μ / 2 * ‖x - u‖ ^ 2) (hG : ‖g‖ ≤ G)
    (hP : ‖x' - u‖ ≤ ‖x - η μ t • g - u‖) :
    (t : ℝ) * (f x - f u) ≤
      μ / 4 * ((t : ℝ) * (t - 1) * ‖x - u‖ ^ 2 - ((t : ℝ) + 1) * t * ‖x' - u‖ ^ 2) +
        G ^ 2 / μ := by
  set e := η μ t
  have he : e = 2 / (μ * (t + 1)) := rfl
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hpos : 0 < μ * ((t : ℝ) + 1) := by positivity
  -- the descent inequality for the projected step
  have hP2 : ‖x' - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 - 2 * e * inner ℝ (x - u) g + e ^ 2 * ‖g‖ ^ 2 := by
    have : x - e • g - u = (x - u) - e • g := by abel
    rw [this] at hP
    have := pow_le_pow_left₀ (norm_nonneg _) hP 2
    rwa [norm_sub_smul_sq] at this
  have hG2 : ‖g‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hG 2
  rw [real_inner_comm] at hsc
  -- multiply the descent inequality by `μ (t+1) t / 4 = t / (2e)`
  have hk : μ / 4 * (((t : ℝ) + 1) * t) * e = t / 2 := by
    rw [he]; field_simp; ring
  have hk2 : μ / 4 * (((t : ℝ) + 1) * t) * e ^ 2 = t / (μ * (t + 1)) := by
    rw [he]; field_simp; ring
  have hfrac : (t : ℝ) / (μ * (t + 1)) * G ^ 2 ≤ G ^ 2 / μ := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hpos hμ]
    nlinarith [sq_nonneg G, mul_pos hμ hμ]
  have hc : 0 ≤ μ / 4 * (((t : ℝ) + 1) * t) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hP2 hc
  have h2 : μ / 4 * (((t : ℝ) + 1) * t) * (e ^ 2 * ‖g‖ ^ 2) ≤ t / (μ * (t + 1)) * G ^ 2 := by
    rw [← mul_assoc, hk2]
    exact mul_le_mul_of_nonneg_left hG2 (by positivity)
  have h3 : μ / 4 * (((t : ℝ) + 1) * t) * (2 * e * inner ℝ (x - u) g) =
      t * inner ℝ (x - u) g := by
    have : μ / 4 * (((t : ℝ) + 1) * t) * (2 * e * inner ℝ (x - u) g) =
        2 * (μ / 4 * (((t : ℝ) + 1) * t) * e) * inner ℝ (x - u) g := by ring
    rw [this, hk]; ring
  have h4 := mul_le_mul_of_nonneg_left hsc (by positivity : (0 : ℝ) ≤ t)
  nlinarith

/-- The projected subgradient iterates from `x₁` (indexed from `1`; `x₀ = x₁`). -/
noncomputable def iter (P : E → E) (μ : ℝ) (g : ℕ → E) (x₁ : E) : ℕ → E
  | 0 => x₁
  | 1 => x₁
  | t + 2 => P (iter P μ g x₁ (t + 1) - η μ (t + 1) • g (t + 1))

/-- **Weighted regret bound**: `∑_{t=1}^T t (f(xₜ) - f(u)) ≤ T G²/μ`. -/
theorem weighted_sum_le (hμ : 0 < μ) (P : E → E) (g : ℕ → E) (x₁ u : E)
    (hsc : ∀ t, f (iter P μ g x₁ t) - f u ≤
      inner ℝ (g t) (iter P μ g x₁ t - u) - μ / 2 * ‖iter P μ g x₁ t - u‖ ^ 2)
    (hG : ∀ t, ‖g t‖ ≤ G) (hP : ∀ y, ‖P y - u‖ ≤ ‖y - u‖) (T : ℕ) :
    ∑ t ∈ range T, ((t : ℝ) + 1) * (f (iter P μ g x₁ (t + 1)) - f u) ≤ T * G ^ 2 / μ := by
  -- telescoping with potential `Φ_t = μ/4 · t(t+1) ‖x_{t+1} - u‖²`
  have key : ∀ T, ∑ t ∈ range T, ((t : ℝ) + 1) * (f (iter P μ g x₁ (t + 1)) - f u) +
      μ / 4 * (((T : ℝ) + 1) * T * ‖iter P μ g x₁ (T + 1) - u‖ ^ 2) ≤ T * G ^ 2 / μ := by
    intro T
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ]
      have hs := step_le (t := T + 1) hμ (by omega) (hsc (T + 1)) (hG (T + 1))
        (x' := iter P μ g x₁ (T + 2)) (hP _)
      push_cast at hs ⊢
      have : ((T : ℝ) + 1) * ((T : ℝ) + 1 - 1) = ((T : ℝ) + 1) * T := by ring
      rw [this] at hs
      have hdiv : ((T : ℝ) + 1) * G ^ 2 / μ = T * G ^ 2 / μ + G ^ 2 / μ := by ring
      rw [hdiv]
      linarith
  have hpot : 0 ≤ μ / 4 * (((T : ℝ) + 1) * T * ‖iter P μ g x₁ (T + 1) - u‖ ^ 2) := by
    positivity
  linarith [key T]

/-- **The `O(1/T)` rate**: the `t`-weighted average suboptimality is at most
`2G² / (μ(T + 1))`. -/
theorem weighted_avg_le (hμ : 0 < μ) (P : E → E) (g : ℕ → E) (x₁ u : E)
    (hsc : ∀ t, f (iter P μ g x₁ t) - f u ≤
      inner ℝ (g t) (iter P μ g x₁ t - u) - μ / 2 * ‖iter P μ g x₁ t - u‖ ^ 2)
    (hG : ∀ t, ‖g t‖ ≤ G) (hP : ∀ y, ‖P y - u‖ ≤ ‖y - u‖) {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ range T, (2 * ((t : ℝ) + 1) / (T * (T + 1))) * (f (iter P μ g x₁ (t + 1)) - f u) ≤
      2 * G ^ 2 / (μ * (T + 1)) := by
  have h := weighted_sum_le hμ P g x₁ u hsc hG hP T
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : (0 : ℝ) < T * (T + 1) := by positivity
  have : ∑ t ∈ range T, (2 * ((t : ℝ) + 1) / (T * (T + 1))) *
      (f (iter P μ g x₁ (t + 1)) - f u) = 2 / (T * (T + 1)) *
        ∑ t ∈ range T, ((t : ℝ) + 1) * (f (iter P μ g x₁ (t + 1)) - f u) := by
    rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  rw [this]
  calc 2 / (T * (T + 1)) * ∑ t ∈ range T, ((t : ℝ) + 1) * (f (iter P μ g x₁ (t + 1)) - f u)
      ≤ 2 / (T * (T + 1)) * (T * G ^ 2 / μ) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2 * G ^ 2 / (μ * (T + 1)) := by field_simp

/-- The weights `2t / (T(T+1))`, `t = 1, …, T`, form a probability vector. -/
theorem sum_weights {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ range T, (2 * ((t : ℝ) + 1) / (T * (T + 1))) = 1 := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h : ∀ T : ℕ, ∑ t ∈ range T, 2 * ((t : ℝ) + 1) = T * (T + 1) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [← sum_div, h, div_self (by positivity)]

end SCSubgradient
