/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.GradientDescent

/-!
# Frank–Wolfe, nonconvex gradient descent and the Polyak–Łojasiewicz condition

We use the first-order setup of `FTQCLean.ForMathlib.Learning.GradientDescent`: a function
`f : E → ℝ` with gradient field `g`, `L`-smooth in the sense of the descent lemma.

**Theorem** (`FrankWolfe.sub_le`, Frank and Wolfe 1956). Let `f` be convex and `L`-smooth, and
let `u` be a point of a convex set `C` of diameter `D`. The conditional gradient method moves
`x_{t+1} = x_t + γ_t (s_t - x_t)` with `γ_t = 2/(t+2)`, towards a minimizer `s_t ∈ C` of the
linear function `⟪g(x_t), ·⟫` over `C`. Then `f(x_t) - f(u) ≤ 2 L D² / (t + 2)` for `t ≥ 1`.
The method is projection-free: it only needs a linear minimization oracle. We record the
oracle only through what the proof uses: `⟪g(x_t), s_t - u⟫ ≤ 0` and `‖s_t - x_t‖ ≤ D`.

**Theorem** (`NonconvexGD.min_grad_le`). For `L`-smooth `f` bounded below by `m` (no convexity),
gradient descent with step `1/L` finds within `T` steps a point with
`‖g(x_t)‖² ≤ 2L (f(x₀) - m) / T`.

**Theorem** (`NonconvexGD.pl_rate`, Polyak 1963, Łojasiewicz 1963). If moreover `f` satisfies
the Polyak–Łojasiewicz inequality `‖g(x)‖² ≥ 2μ (f(x) - m)`, then gradient descent converges
linearly: `f(x_T) - m ≤ (1 - μ/L)^T (f(x₀) - m)`. PL functions need not be convex.

## References

* M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Res. Logist. Quart. 3
  (1956).
* M. Jaggi, *Revisiting Frank–Wolfe: projection-free sparse convex optimization*, ICML 2013.
* B. T. Polyak, *Gradient methods for minimizing functionals*, Zh. Vychisl. Mat. Mat. Fiz. 3
  (1963).
* H. Karimi, J. Nutini and M. Schmidt, *Linear convergence of gradient and proximal-gradient
  methods under the Polyak–Łojasiewicz condition*, ECML PKDD 2016.
-/

open Finset GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace FrankWolfe

variable {f : E → ℝ} {g : E → E} {L D : ℝ}

/-- The step sizes `γ_t = 2/(t+2)`. -/
noncomputable def γ (t : ℕ) : ℝ := 2 / (t + 2)

/-- The Frank–Wolfe iterates for a sequence of oracle answers `s`. -/
noncomputable def iter (s : ℕ → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => iter s x₀ t + γ t • (s t - iter s x₀ t)

/-- **One step**: `h_{t+1} ≤ (1 - γ) h_t + γ² L D²/2` for `h_t = f(x_t) - f(u)`. -/
theorem step_le (hc : Convex1 f g) (hs : Smooth1 f g L) (hL : 0 ≤ L) {x s u : E} {c : ℝ}
    (hc0 : 0 ≤ c) (horacle : inner ℝ (g x) (s - u) ≤ 0) (hD : ‖s - x‖ ≤ D) :
    f (x + c • (s - x)) - f u ≤ (1 - c) * (f x - f u) + c ^ 2 * (L * D ^ 2 / 2) := by
  have h1 := hs x (x + c • (s - x))
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    at h1
  have h2 := hc x u
  have hlin : inner ℝ (g x) (s - x) ≤ inner ℝ (g x) (u - x) := by
    have : s - x = (s - u) + (u - x) := by abel
    rw [this, inner_add_right]
    linarith
  have hn : ‖s - x‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
  have h3 : L / 2 * (c * ‖s - x‖) ^ 2 ≤ c ^ 2 * (L * D ^ 2 / 2) := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ L / 2 * c ^ 2)
    nlinarith
  have h4 : c * inner ℝ (g x) (s - x) ≤ c * (f u - f x) :=
    mul_le_mul_of_nonneg_left (by linarith) hc0
  nlinarith

/-- **Frank–Wolfe convergence**: `f(x_{t+1}) - f(u) ≤ 2 L D² / (t + 3)`. -/
theorem sub_le (hc : Convex1 f g) (hs : Smooth1 f g L) (hL : 0 ≤ L) (s : ℕ → E) (x₀ u : E)
    (horacle : ∀ t, inner ℝ (g (iter s x₀ t)) (s t - u) ≤ 0)
    (hD : ∀ t, ‖s t - iter s x₀ t‖ ≤ D) (t : ℕ) :
    f (iter s x₀ (t + 1)) - f u ≤ 2 * L * D ^ 2 / (t + 3) := by
  have hK : 0 ≤ L * D ^ 2 := by positivity
  induction t with
  | zero =>
    have := step_le hc hs hL (by norm_num [γ] : (0 : ℝ) ≤ γ 0) (horacle 0) (hD 0)
    simp only [iter] at this ⊢
    have hγ : γ 0 = 1 := by norm_num [γ]
    rw [hγ] at this ⊢
    push_cast
    nlinarith
  | succ t ih =>
    have hγ0 : (0 : ℝ) ≤ γ (t + 1) := by unfold γ; positivity
    have := step_le hc hs hL hγ0 (horacle (t + 1)) (hD (t + 1))
    change f (iter s x₀ (t + 1) + γ (t + 1) • (s (t + 1) - iter s x₀ (t + 1))) - f u ≤ _
    refine this.trans ?_
    have hγ : γ (t + 1) = 2 / ((t : ℝ) + 3) := by
      unfold γ; push_cast; ring
    rw [hγ]
    push_cast
    have ht : (0 : ℝ) < t + 3 := by positivity
    have h1m : 0 ≤ 1 - 2 / ((t : ℝ) + 3) := by
      rw [sub_nonneg, div_le_one ht]; linarith
    calc (1 - 2 / ((t : ℝ) + 3)) * (f (iter s x₀ (t + 1)) - f u) +
          (2 / ((t : ℝ) + 3)) ^ 2 * (L * D ^ 2 / 2)
        ≤ (1 - 2 / ((t : ℝ) + 3)) * (2 * L * D ^ 2 / ((t : ℝ) + 3)) +
          (2 / ((t : ℝ) + 3)) ^ 2 * (L * D ^ 2 / 2) := by
          gcongr
      _ = 2 * (L * D ^ 2) * ((t : ℝ) + 2) / ((t : ℝ) + 3) ^ 2 := by
          field_simp; ring
      _ ≤ 2 * L * D ^ 2 / ((t : ℝ) + 1 + 3) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hK (by positivity : (0 : ℝ) ≤ (t : ℝ) + 3)]

end FrankWolfe

namespace NonconvexGD

variable {f : E → ℝ} {g : E → E} {L μ m : ℝ}

/-- **Telescoping sufficient decrease**: `∑_{t<T} ‖g(x_t)‖² ≤ 2L (f(x₀) - f(x_T))`. -/
theorem sum_grad_le (hL : 0 < L) (hs : Smooth1 f g L) (x₀ : E) (T : ℕ) :
    ∑ t ∈ range T, ‖g (iter g L x₀ t)‖ ^ 2 ≤ 2 * L * (f x₀ - f (iter g L x₀ T)) := by
  induction T with
  | zero => simp [iter]
  | succ T ih =>
    rw [sum_range_succ]
    have := descent hL hs (iter g L x₀ T)
    have h : f (iter g L x₀ (T + 1)) ≤ f (iter g L x₀ T) - ‖g (iter g L x₀ T)‖ ^ 2 / (2 * L) :=
      this
    have : ‖g (iter g L x₀ T)‖ ^ 2 ≤ 2 * L * (f (iter g L x₀ T) - f (iter g L x₀ (T + 1))) := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)] at h
      linarith
    linarith

/-- **Nonconvex gradient descent finds approximate stationary points**: if `f ≥ m` then some
`t < T` has `‖g(x_t)‖² ≤ 2L (f(x₀) - m) / T`. -/
theorem min_grad_le (hL : 0 < L) (hs : Smooth1 f g L) (hm : ∀ x, m ≤ f x) (x₀ : E) {T : ℕ}
    (hT : 0 < T) : ∃ t < T, ‖g (iter g L x₀ t)‖ ^ 2 ≤ 2 * L * (f x₀ - m) / T := by
  by_contra h
  push Not at h
  have hsum := sum_grad_le hL hs x₀ T
  have hlt : ∑ _t ∈ range T, 2 * L * (f x₀ - m) / T < ∑ t ∈ range T, ‖g (iter g L x₀ t)‖ ^ 2 :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hT.ne') fun t ht => h t (mem_range.mp ht)
  rw [sum_const, card_range, nsmul_eq_mul] at hlt
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  rw [mul_div_cancel₀ _ hTr.ne'] at hlt
  have := hm (iter g L x₀ T)
  nlinarith

/-- The Polyak–Łojasiewicz inequality with constant `μ` and lower value `m`. -/
def PL (f : E → ℝ) (g : E → E) (μ m : ℝ) : Prop := ∀ x, 2 * μ * (f x - m) ≤ ‖g x‖ ^ 2

/-- **Linear convergence under PL**: `f(x_T) - m ≤ (1 - μ/L)^T (f(x₀) - m)`. -/
theorem pl_rate (hL : 0 < L) (hs : Smooth1 f g L) (hpl : PL f g μ m) (hm : ∀ x, m ≤ f x)
    (x₀ : E) (T : ℕ) :
    f (iter g L x₀ T) - m ≤ (1 - μ / L) ^ T * (f x₀ - m) := by
  induction T with
  | zero => simp [iter]
  | succ T ih =>
    have h1 := descent hL hs (iter g L x₀ T)
    have h2 := hpl (iter g L x₀ T)
    have h3 : f (iter g L x₀ (T + 1)) - m ≤ (1 - μ / L) * (f (iter g L x₀ T) - m) := by
      change f (iter g L x₀ T - (1 / L) • g (iter g L x₀ T)) - m ≤ _
      have : ‖g (iter g L x₀ T)‖ ^ 2 / (2 * L) ≥ μ / L * (f (iter g L x₀ T) - m) := by
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        calc μ / L * (f (iter g L x₀ T) - m) * (2 * L) = 2 * μ * (f (iter g L x₀ T) - m) := by
              field_simp
          _ ≤ _ := h2
      nlinarith
    -- split on the sign of `1 - μ/L`
    rcases le_or_gt 0 (1 - μ / L) with hc | hc
    · calc f (iter g L x₀ (T + 1)) - m ≤ (1 - μ / L) * (f (iter g L x₀ T) - m) := h3
        _ ≤ (1 - μ / L) * ((1 - μ / L) ^ T * (f x₀ - m)) := mul_le_mul_of_nonneg_left ih hc
        _ = _ := by ring
    · -- `μ > L`: then PL and smoothness force `f ≡ m`
      have hflat : ∀ y, f y = m := fun y => by
        have d1 := descent hL hs y
        have d2 := hpl y
        have d3 := hm (y - (1 / L) • g y)
        have : μ / L * (f y - m) ≤ ‖g y‖ ^ 2 / (2 * L) := by
          rw [le_div_iff₀ (by positivity)]
          calc μ / L * (f y - m) * (2 * L) = 2 * μ * (f y - m) := by field_simp
            _ ≤ _ := d2
        have : (1 - μ / L) * (f y - m) ≥ 0 := by nlinarith
        have := hm y
        nlinarith
      rw [hflat, hflat x₀]
      simp

end NonconvexGD
