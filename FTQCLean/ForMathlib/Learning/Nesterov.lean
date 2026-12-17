/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.GradientDescent

/-!
# Nesterov's accelerated gradient method

We use the first-order setup of `FTQCLean.ForMathlib.Learning.GradientDescent`: a convex,
`L`-smooth function `f` with gradient field `g`. The accelerated method (in Tseng's
three-sequence form) keeps two points `xₜ, zₜ`, starting from `x₀ = z₀`. With
`θₜ = 2 / (t + 2)` it sets
* `yₜ = (1 - θₜ) xₜ + θₜ zₜ`,
* `xₜ₊₁ = yₜ - (1/L) g(yₜ)` (a gradient step),
* `zₜ₊₁ = zₜ - (1/(θₜ L)) g(yₜ)` (an aggressive dual step).

**Theorem** (`Nesterov.sub_le`, Nesterov 1983). If `u` minimizes `f`, then for `T ≥ 1`
`f(x_T) - f(u) ≤ 2 L ‖x₀ - u‖² / (T + 1)²`. This is the optimal `O(1/T²)` rate for first-order
methods, against `O(1/T)` for plain gradient descent.

**Proof.** Since `xₜ₊₁ = (1 - θ) xₜ + θ zₜ₊₁`, smoothness at `yₜ` and convexity at `xₜ` and `u`
give the one-step inequality
`f(xₜ₊₁) - f(u) ≤ (1 - θ)(f(xₜ) - f(u)) + θ² L/2 (‖zₜ - u‖² - ‖zₜ₊₁ - u‖²)`
(`Nesterov.step_le`). Divide by `θₜ²` and use `(1 - θₜ₊₁)/θₜ₊₁² ≤ 1/θₜ²`. Then the potential
`(t + 1)²/4 · (f(xₜ) - f(u)) + L/2 ‖zₜ - u‖²` is nonincreasing for `t ≥ 1`, and at `t = 1` it is
at most `L/2 ‖x₀ - u‖²`.

## References

* Y. Nesterov, *A method of solving a convex programming problem with convergence rate
  O(1/k²)*, Soviet Math. Dokl. 27 (1983).
* P. Tseng, *On accelerated proximal gradient methods for convex-concave optimization* (2008).
* S. Bubeck, *Convex Optimization: Algorithms and Complexity*, §3.7.
-/

open GradientDescent

namespace Nesterov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {L : ℝ}

/-- **The one-step inequality** of the accelerated method. -/
theorem step_le (hL : 0 < L) (hc : Convex1 f g) (hs : Smooth1 f g L) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (x z u : E) :
    f (((1 - θ) • x + θ • z) - (1 / L) • g ((1 - θ) • x + θ • z)) - f u ≤
      (1 - θ) * (f x - f u) + θ ^ 2 * L / 2 *
        (‖z - u‖ ^ 2 - ‖z - (1 / (θ * L)) • g ((1 - θ) • x + θ • z) - u‖ ^ 2) := by
  set y := (1 - θ) • x + θ • z
  set G := g y
  have h1 := descent hL hs y
  have h2 := hc y x
  have h3 := hc y u
  rw [inner_sub_right] at h2 h3
  have hGy : inner ℝ G y = (1 - θ) * inner ℝ G x + θ * inner ℝ G z := by
    simp only [y, inner_add_right, inner_smul_right]
  have hz : z - (1 / (θ * L)) • G - u = (z - u) - (1 / (θ * L)) • G := by abel
  rw [hz, norm_sub_smul_sq, inner_sub_left, real_inner_comm G z, real_inner_comm G u]
  have key : θ ^ 2 * L / 2 * (‖z - u‖ ^ 2 - (‖z - u‖ ^ 2 -
      2 * (1 / (θ * L)) * (inner ℝ G z - inner ℝ G u) + (1 / (θ * L)) ^ 2 * ‖G‖ ^ 2)) =
      θ * (inner ℝ G z - inner ℝ G u) - ‖G‖ ^ 2 / (2 * L) := by
    field_simp
    ring
  rw [key]
  have h2' := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hθ1)
  have h3' := mul_le_mul_of_nonneg_left h3 hθ0.le
  rw [hGy] at h2' h3'
  nlinarith

/-- The accelerated iterates `(xₜ, zₜ)`. -/
noncomputable def iter (g : E → E) (L : ℝ) (x₀ : E) : ℕ → E × E
  | 0 => (x₀, x₀)
  | t + 1 =>
    let p := iter g L x₀ t
    let θ : ℝ := 2 / ((t : ℝ) + 2)
    ((((1 - θ) • p.1 + θ • p.2) - (1 / L) • g ((1 - θ) • p.1 + θ • p.2)),
      p.2 - (1 / (θ * L)) • g ((1 - θ) • p.1 + θ • p.2))

/-- **The potential bound**: for every `T`,
`(T + 2)²/4 · (f(x_{T+1}) - f(u)) + L/2 ‖z_{T+1} - u‖² ≤ L/2 ‖x₀ - u‖²`. -/
theorem potential_le (hL : 0 < L) (hc : Convex1 f g) (hs : Smooth1 f g L) {u : E}
    (hu : ∀ y, f u ≤ f y) (x₀ : E) (T : ℕ) :
    ((T : ℝ) + 2) ^ 2 / 4 * (f (iter g L x₀ (T + 1)).1 - f u) +
      L / 2 * ‖(iter g L x₀ (T + 1)).2 - u‖ ^ 2 ≤ L / 2 * ‖x₀ - u‖ ^ 2 := by
  induction T with
  | zero =>
    have h := step_le hL hc hs (θ := 2 / ((0 : ℕ) + 2 : ℝ)) (by norm_num) (by norm_num) x₀ x₀ u
    simp only [iter] at h ⊢
    norm_num at h ⊢
    linarith
  | succ T ih =>
    set θ : ℝ := 2 / (((T + 1 : ℕ) : ℝ) + 2)
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast
      linarith
    have h := step_le hL hc hs hθ0 hθ1 (iter g L x₀ (T + 1)).1 (iter g L x₀ (T + 1)).2 u
    have hx : (iter g L x₀ (T + 1 + 1)).1 = ((1 - θ) • (iter g L x₀ (T + 1)).1 +
        θ • (iter g L x₀ (T + 1)).2) - (1 / L) • g ((1 - θ) • (iter g L x₀ (T + 1)).1 +
        θ • (iter g L x₀ (T + 1)).2) := rfl
    have hz : (iter g L x₀ (T + 1 + 1)).2 = (iter g L x₀ (T + 1)).2 - (1 / (θ * L)) •
        g ((1 - θ) • (iter g L x₀ (T + 1)).1 + θ • (iter g L x₀ (T + 1)).2) := rfl
    rw [← hx, ← hz] at h
    set a := f (iter g L x₀ (T + 1)).1 - f u
    set b := f (iter g L x₀ (T + 1 + 1)).1 - f u
    set p := ‖(iter g L x₀ (T + 1)).2 - u‖ ^ 2
    set q := ‖(iter g L x₀ (T + 1 + 1)).2 - u‖ ^ 2
    have ha : 0 ≤ a := sub_nonneg.2 (hu _)
    have hθ : θ * ((T : ℝ) + 3) = 2 := by
      simp only [θ]
      push_cast
      field_simp
      ring
    -- multiply the one-step inequality by `(T + 3)² / 4 = 1/θ²`
    have hmul : ((T : ℝ) + 3) ^ 2 / 4 * b + L / 2 * q ≤
        ((T : ℝ) + 3) ^ 2 / 4 * ((1 - θ) * a) + L / 2 * p := by
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ ((T : ℝ) + 3) ^ 2 / 4)
      have e : ((T : ℝ) + 3) ^ 2 / 4 * (θ ^ 2 * L / 2 * (p - q)) = L / 2 * (p - q) := by
        have : ((T : ℝ) + 3) ^ 2 * θ ^ 2 = 4 := by rw [← mul_pow, mul_comm, hθ]; norm_num
        linear_combination (L / 8 * (p - q)) * this
      rw [mul_add, e] at h'
      linarith
    have hcoef : ((T : ℝ) + 3) ^ 2 / 4 * (1 - θ) ≤ ((T : ℝ) + 2) ^ 2 / 4 := by
      have : ((T : ℝ) + 3) ^ 2 / 4 * (1 - θ) = ((T : ℝ) + 3) * ((T : ℝ) + 1) / 4 := by
        have h3 : ((T : ℝ) + 3) * θ = 2 := by linarith [hθ]
        linear_combination (-((T : ℝ) + 3) / 4) * h3
      rw [this]
      nlinarith
    have : ((T : ℝ) + 3) ^ 2 / 4 * ((1 - θ) * a) ≤ ((T : ℝ) + 2) ^ 2 / 4 * a := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef ha
    push_cast
    rw [show (T : ℝ) + 1 + 2 = T + 3 by ring]
    linarith

/-- **Nesterov's `O(1/T²)` rate**: if `u` minimizes `f`, then for `T ≥ 1`
`f(x_T) - f(u) ≤ 2 L ‖x₀ - u‖² / (T + 1)²`. -/
theorem sub_le (hL : 0 < L) (hc : Convex1 f g) (hs : Smooth1 f g L) {u : E}
    (hu : ∀ y, f u ≤ f y) (x₀ : E) {T : ℕ} (hT : 1 ≤ T) :
    f (iter g L x₀ T).1 - f u ≤ 2 * L * ‖x₀ - u‖ ^ 2 / ((T : ℝ) + 1) ^ 2 := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have h := potential_le hL hc hs hu x₀ S
  have hq : 0 ≤ L / 2 * ‖(iter g L x₀ (S + 1)).2 - u‖ ^ 2 := by positivity
  rw [le_div_iff₀ (by positivity)]
  push_cast
  rw [show (S : ℝ) + 1 + 1 = S + 2 by ring]
  nlinarith

end Nesterov
