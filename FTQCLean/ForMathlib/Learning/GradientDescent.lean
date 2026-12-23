/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Convergence of gradient descent and online gradient descent

We work in a real inner product space `E`. A function `f : E → ℝ` comes with a gradient field
`g : E → E`, and is described by first-order inequalities:
* *convexity*: `f x + ⟪g x, y - x⟫ ≤ f y`;
* *`μ`-strong convexity*: `f x + ⟪g x, y - x⟫ + μ/2 ‖y - x‖² ≤ f y`;
* *`L`-smoothness* (descent lemma): `f y ≤ f x + ⟪g x, y - x⟫ + L/2 ‖y - x‖²`.

Gradient descent with step `1/L` is `x_{t+1} = x_t - (1/L) g(x_t)`.

**Theorem** (`GradientDescent.sub_le`). For convex `L`-smooth `f`, every point `u` and `T ≥ 1`,
`f(x_T) - f(u) ≤ L ‖x₀ - u‖² / (2T)`.

**Theorem** (`GradientDescent.dist_sq_le`). For `μ`-strongly convex `L`-smooth `f` with minimizer
`u`, `‖x_T - u‖² ≤ (1 - μ/L)^T ‖x₀ - u‖²`.

**Theorem** (`OnlineGradientDescent.regret_le`, Zinkevich 2003). For arbitrary vectors `gₜ`,
online gradient descent `w_{t+1} = wₜ - η gₜ` satisfies, for every comparator `u`,
`∑_{t<T} ⟪gₜ, wₜ - u⟫ ≤ ‖w₀ - u‖² / (2η) + (η/2) ∑_{t<T} ‖gₜ‖²`. For convex losses with
subgradients `gₜ`, the left side bounds the regret. Tuned, the regret is at most `D G √T`
(`OnlineGradientDescent.regret_le_sqrt`).

## References

* Y. Nesterov, *Introductory Lectures on Convex Optimization*, Theorems 2.1.14 and 2.1.15.
* M. Zinkevich, *Online convex programming and generalized infinitesimal gradient ascent*,
  ICML (2003).
* S. Bubeck, *Convex Optimization: Algorithms and Complexity*, §3.2.
-/

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖a - c • v‖² = ‖a‖² - 2c ⟪a, v⟫ + c² ‖v‖²`. -/
theorem norm_sub_smul_sq (a v : E) (c : ℝ) :
    ‖a - c • v‖ ^ 2 = ‖a‖ ^ 2 - 2 * c * inner ℝ a v + c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

namespace GradientDescent

variable {f : E → ℝ} {g : E → E} {L μ : ℝ}

/-- First-order convexity. -/
def Convex1 (f : E → ℝ) (g : E → E) : Prop := ∀ x y, f x + inner ℝ (g x) (y - x) ≤ f y

/-- First-order `μ`-strong convexity. -/
def StrongConvex1 (f : E → ℝ) (g : E → E) (μ : ℝ) : Prop :=
  ∀ x y, f x + inner ℝ (g x) (y - x) + μ / 2 * ‖y - x‖ ^ 2 ≤ f y

/-- `L`-smoothness, in the form of the descent lemma. -/
def Smooth1 (f : E → ℝ) (g : E → E) (L : ℝ) : Prop :=
  ∀ x y, f y ≤ f x + inner ℝ (g x) (y - x) + L / 2 * ‖y - x‖ ^ 2

/-- The gradient descent iterates with step `1/L`. -/
noncomputable def iter (g : E → E) (L : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => iter g L x₀ t - (1 / L) • g (iter g L x₀ t)

/-- **Sufficient decrease**: `f(x - g(x)/L) ≤ f(x) - ‖g(x)‖² / (2L)`. -/
theorem descent (hL : 0 < L) (hs : Smooth1 f g L) (x : E) :
    f (x - (1 / L) • g x) ≤ f x - ‖g x‖ ^ 2 / (2 * L) := by
  have h := hs x (x - (1 / L) • g x)
  rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  have : -(1 / L * ‖g x‖ ^ 2) + L / 2 * ((1 / L) ^ 2 * ‖g x‖ ^ 2) = -(‖g x‖ ^ 2 / (2 * L)) := by
    field_simp
    ring
  linarith

/-- **One-step inequality**: with `x' = x - g(x)/L` and any `u`, strong convexity gives
`f(x') - f(u) ≤ L/2 (‖x - u‖² - ‖x' - u‖²) - μ/2 ‖x - u‖²`. -/
theorem step_le (hL : 0 < L) (hc : StrongConvex1 f g μ) (hs : Smooth1 f g L) (x u : E) :
    f (x - (1 / L) • g x) - f u ≤
      L / 2 * (‖x - u‖ ^ 2 - ‖x - (1 / L) • g x - u‖ ^ 2) - μ / 2 * ‖x - u‖ ^ 2 := by
  have h1 := descent hL hs x
  have h2 := hc x u
  have hxu : x - (1 / L) • g x - u = (x - u) - (1 / L) • g x := by abel
  have hux : u - x = -(x - u) := by abel
  rw [hxu, norm_sub_smul_sq]
  rw [hux, inner_neg_right, real_inner_comm, norm_neg] at h2
  have : L / 2 * (‖x - u‖ ^ 2 - (‖x - u‖ ^ 2 - 2 * (1 / L) * inner ℝ (x - u) (g x) +
      (1 / L) ^ 2 * ‖g x‖ ^ 2)) = inner ℝ (x - u) (g x) - ‖g x‖ ^ 2 / (2 * L) := by
    field_simp
    ring
  linarith

theorem convex1_of_strong (hc : StrongConvex1 f g 0) : Convex1 f g := fun x y => by
  simpa using hc x y

theorem strong_zero_of_convex1 (hc : Convex1 f g) : StrongConvex1 f g 0 := fun x y => by
  simpa using hc x y

/-- The values `f(x_t)` are nonincreasing. -/
theorem iter_antitone (hL : 0 < L) (hs : Smooth1 f g L) (x₀ : E) :
    Antitone fun t => f (iter g L x₀ t) := by
  refine antitone_nat_of_succ_le fun t => ?_
  have := descent hL hs (iter g L x₀ t)
  simp only [iter]
  have : 0 ≤ ‖g (iter g L x₀ t)‖ ^ 2 / (2 * L) := by positivity
  linarith

/-- **Gradient descent on smooth convex functions**: `f(x_T) - f(u) ≤ L ‖x₀ - u‖² / (2T)`. -/
theorem sub_le (hL : 0 < L) (hc : Convex1 f g) (hs : Smooth1 f g L) (x₀ u : E) {T : ℕ}
    (hT : 0 < T) : f (iter g L x₀ T) - f u ≤ L * ‖x₀ - u‖ ^ 2 / (2 * T) := by
  have hstep : ∀ t, f (iter g L x₀ (t + 1)) - f u ≤
      L / 2 * (‖iter g L x₀ t - u‖ ^ 2 - ‖iter g L x₀ (t + 1) - u‖ ^ 2) := by
    intro t
    have := step_le hL (strong_zero_of_convex1 hc) hs (iter g L x₀ t) u
    simp only [iter]
    linarith
  have htel : ∀ n, ∑ t ∈ range n, (f (iter g L x₀ (t + 1)) - f u) ≤
      L / 2 * (‖x₀ - u‖ ^ 2 - ‖iter g L x₀ n - u‖ ^ 2) := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      rw [sum_range_succ]
      linarith [hstep n]
  have hmono : ∑ t ∈ range T, (f (iter g L x₀ T) - f u) ≤
      ∑ t ∈ range T, (f (iter g L x₀ (t + 1)) - f u) :=
    sum_le_sum fun t ht => by
      have := iter_antitone hL hs x₀ (Nat.succ_le_of_lt (mem_range.1 ht))
      simp only at this
      linarith
  rw [sum_const, card_range, nsmul_eq_mul] at hmono
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [le_div_iff₀ (by positivity)]
  have h0 : 0 ≤ ‖iter g L x₀ T - u‖ ^ 2 := sq_nonneg _
  nlinarith [htel T]

/-- Strong convexity and smoothness force `μ ≤ L` on a nontrivial space. -/
theorem mu_le (hc : StrongConvex1 f g μ) (hs : Smooth1 f g L) (hE : ∃ v : E, v ≠ 0) :
    μ ≤ L := by
  obtain ⟨v, hv⟩ := hE
  have a := hc 0 v
  have b := hs 0 v
  simp only [sub_zero] at a b
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  nlinarith

/-- **Linear convergence under strong convexity**: if `u` minimizes `f`, then
`‖x_T - u‖² ≤ (1 - μ/L)^T ‖x₀ - u‖²`. -/
theorem dist_sq_le (hL : 0 < L) (hc : StrongConvex1 f g μ) (hs : Smooth1 f g L) {u : E}
    (hu : ∀ y, f u ≤ f y) (x₀ : E) (T : ℕ) :
    ‖iter g L x₀ T - u‖ ^ 2 ≤ (1 - μ / L) ^ T * ‖x₀ - u‖ ^ 2 := by
  by_cases hE : ∃ v : E, v ≠ 0
  swap
  · push Not at hE
    simp [hE (iter g L x₀ T - u), hE (x₀ - u)]
  induction T with
  | zero => simp [iter]
  | succ T ih =>
    have h := step_le hL hc hs (iter g L x₀ T) u
    have hmin := hu (iter g L x₀ (T + 1))
    simp only [iter] at hmin
    have key : ‖iter g L x₀ (T + 1) - u‖ ^ 2 ≤ (1 - μ / L) * ‖iter g L x₀ T - u‖ ^ 2 := by
      simp only [iter]
      have h' : 0 ≤ L / 2 * (‖iter g L x₀ T - u‖ ^ 2 -
          ‖iter g L x₀ T - (1 / L) • g (iter g L x₀ T) - u‖ ^ 2) -
          μ / 2 * ‖iter g L x₀ T - u‖ ^ 2 := by linarith
      have h'' : 0 ≤ L * ((1 - μ / L) * ‖iter g L x₀ T - u‖ ^ 2 -
          ‖iter g L x₀ T - (1 / L) • g (iter g L x₀ T) - u‖ ^ 2) := by
        have : L * ((1 - μ / L) * ‖iter g L x₀ T - u‖ ^ 2 -
            ‖iter g L x₀ T - (1 / L) • g (iter g L x₀ T) - u‖ ^ 2) =
            2 * (L / 2 * (‖iter g L x₀ T - u‖ ^ 2 -
            ‖iter g L x₀ T - (1 / L) • g (iter g L x₀ T) - u‖ ^ 2) -
            μ / 2 * ‖iter g L x₀ T - u‖ ^ 2) := by field_simp; ring
        rw [this]
        linarith
      linarith [(mul_nonneg_iff_of_pos_left hL).1 h'']
    have hμ : 0 ≤ 1 - μ / L := by
      rw [sub_nonneg, div_le_one hL]
      exact mu_le hc hs hE
    calc ‖iter g L x₀ (T + 1) - u‖ ^ 2 ≤ (1 - μ / L) * ‖iter g L x₀ T - u‖ ^ 2 := key
      _ ≤ (1 - μ / L) * ((1 - μ / L) ^ T * ‖x₀ - u‖ ^ 2) := mul_le_mul_of_nonneg_left ih hμ
      _ = (1 - μ / L) ^ (T + 1) * ‖x₀ - u‖ ^ 2 := by ring

end GradientDescent

namespace OnlineGradientDescent

/-- Online gradient descent with step `η` on the gradient sequence `g`. -/
def iter (η : ℝ) (g : ℕ → E) (w₀ : E) : ℕ → E
  | 0 => w₀
  | t + 1 => iter η g w₀ t - η • g t

/-- **The online gradient descent regret bound** (linearized form). -/
theorem regret_le {η : ℝ} (hη : 0 < η) (g : ℕ → E) (w₀ u : E) (T : ℕ) :
    ∑ t ∈ range T, inner ℝ (g t) (iter η g w₀ t - u) ≤
      ‖w₀ - u‖ ^ 2 / (2 * η) + η / 2 * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  have hstep : ∀ t, inner ℝ (g t) (iter η g w₀ t - u) =
      (‖iter η g w₀ t - u‖ ^ 2 - ‖iter η g w₀ (t + 1) - u‖ ^ 2) / (2 * η) +
        η / 2 * ‖g t‖ ^ 2 := by
    intro t
    have hw : iter η g w₀ (t + 1) - u = (iter η g w₀ t - u) - η • g t := by
      simp only [iter]; abel
    rw [hw, norm_sub_smul_sq, real_inner_comm]
    field_simp
    ring
  have htel : ∀ n, ∑ t ∈ range n, inner ℝ (g t) (iter η g w₀ t - u) =
      (‖w₀ - u‖ ^ 2 - ‖iter η g w₀ n - u‖ ^ 2) / (2 * η) +
        η / 2 * ∑ t ∈ range n, ‖g t‖ ^ 2 := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      rw [sum_range_succ, ih, hstep, sum_range_succ]
      field_simp
      ring
  rw [htel]
  have : 0 ≤ ‖iter η g w₀ T - u‖ ^ 2 / (2 * η) := by positivity
  rw [sub_div]
  linarith

/-- **Regret of online convex optimization**: if each loss `ℓₜ` is convex with subgradient
`gₜ` at `wₜ`, `‖gₜ‖ ≤ G`, `‖w₀ - u‖ ≤ D`, and `η = D / (G √T)`, then
`∑_{t<T} (ℓₜ(wₜ) - ℓₜ(u)) ≤ D G √T`. -/
theorem regret_le_sqrt {ℓ : ℕ → E → ℝ} {g : ℕ → E} {w₀ u : E} {D G : ℝ} (hD : 0 < D)
    (hG : 0 < G) {T : ℕ} (hT : 0 < T) (hg : ∀ t, ‖g t‖ ≤ G) (hw : ‖w₀ - u‖ ≤ D)
    (hsub : ∀ t, ℓ t (iter (D / (G * √T)) g w₀ t) - ℓ t u ≤
      inner ℝ (g t) (iter (D / (G * √T)) g w₀ t - u)) :
    ∑ t ∈ range T, (ℓ t (iter (D / (G * √T)) g w₀ t) - ℓ t u) ≤ D * G * √T := by
  set η := D / (G * √T)
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hs : 0 < √(T : ℝ) := Real.sqrt_pos.2 hT'
  have hss : √(T : ℝ) ^ 2 = T := Real.sq_sqrt hT'.le
  have hη : 0 < η := by positivity
  refine (sum_le_sum fun t _ => hsub t).trans ((regret_le hη g w₀ u T).trans ?_)
  have h1 : ‖w₀ - u‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw 2
  have h2 : ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ T * G ^ 2 := by
    calc ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ ∑ _t ∈ range T, G ^ 2 :=
          sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hg t) 2
      _ = T * G ^ 2 := by simp
  calc ‖w₀ - u‖ ^ 2 / (2 * η) + η / 2 * ∑ t ∈ range T, ‖g t‖ ^ 2
      ≤ D ^ 2 / (2 * η) + η / 2 * (T * G ^ 2) := by
        gcongr
    _ = D * G * √T := by
        simp only [η]
        field_simp
        rw [hss]
        ring

end OnlineGradientDescent
