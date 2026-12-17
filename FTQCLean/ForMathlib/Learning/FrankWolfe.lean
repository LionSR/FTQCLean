/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.GradientDescent
import Mathlib.Analysis.Convex.Basic

/-!
# The Frank–Wolfe (conditional gradient) method

Let `K` be a convex set of diameter at most `D` in a real inner product space, and `f` a convex,
`L`-smooth function with gradient field `g` (in the first-order sense of
`GradientDescent.Convex1` / `GradientDescent.Smooth1`). A **linear minimisation oracle** returns,
for each `x`, a point `s x ∈ K` minimising `⟪g x, ·⟫` over `K`. The **Frank–Wolfe iterates** are
`x_{t+1} = x_t + γ_t (s x_t - x_t)` with `γ_t = 2 / (t + 2)`.

* `FrankWolfe.iter_mem`: the iterates stay in `K` (no projection needed).
* `FrankWolfe.gap_ge`: the Frank–Wolfe gap `⟪g x, x - s x⟫` bounds `f x - f u` for every `u ∈ K`.
* `FrankWolfe.step_le`: `h_{t+1} ≤ (1 - γ_t) h_t + γ_t² L D² / 2`, where `h_t = f x_t - f u`.
* `FrankWolfe.sub_le`: for `t ≥ 1`, `f x_t - f u ≤ 2 L D² / (t + 2)`.

## References

* M. Frank, P. Wolfe, *An algorithm for quadratic programming*, Naval Res. Logist. Q. 3 (1956).
* M. Jaggi, *Revisiting Frank–Wolfe: projection-free sparse convex optimization*, ICML (2013).
-/

open GradientDescent

namespace FrankWolfe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {g : E → E} {L D : ℝ} {K : Set E}

/-- The step size `γ_t = 2 / (t + 2)`. -/
noncomputable def γ (t : ℕ) : ℝ := 2 / (t + 2)

/-- A linear minimisation oracle for `g` over `K`. -/
def IsLMO (K : Set E) (g : E → E) (s : E → E) : Prop :=
  ∀ x, s x ∈ K ∧ ∀ y ∈ K, inner ℝ (g x) (s x) ≤ inner ℝ (g x) y

/-- The Frank–Wolfe iterates. -/
noncomputable def iter (s : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => iter s x₀ t + γ t • (s (iter s x₀ t) - iter s x₀ t)

lemma γ_nonneg (t : ℕ) : 0 ≤ γ t := by unfold γ; positivity

lemma γ_le_one (t : ℕ) : γ t ≤ 1 := by
  unfold γ
  rw [div_le_one (by positivity)]
  linarith [(t.cast_nonneg : (0 : ℝ) ≤ t)]

theorem iter_mem (hK : Convex ℝ K) {s : E → E} (hs : IsLMO K g s) {x₀ : E} (h₀ : x₀ ∈ K)
    (t : ℕ) : iter s x₀ t ∈ K := by
  induction t with
  | zero => exact h₀
  | succ t ih =>
    have := hK ih (hs (iter s x₀ t)).1 (sub_nonneg.mpr (γ_le_one t)) (γ_nonneg t)
      (by ring)
    change iter s x₀ t + γ t • (s (iter s x₀ t) - iter s x₀ t) ∈ K
    convert this using 1
    rw [smul_sub, sub_smul, one_smul]
    abel

/-- **The Frank–Wolfe gap is a certificate**: `f x - f u ≤ ⟪g x, x - s x⟫` for `u ∈ K`. -/
theorem gap_ge (hc : Convex1 f g) {s : E → E} (hs : IsLMO K g s) (x : E) {u : E} (hu : u ∈ K) :
    f x - f u ≤ inner ℝ (g x) (x - s x) := by
  have h1 := hc x u
  have h2 := (hs x).2 u hu
  rw [inner_sub_right] at h1 ⊢
  linarith

/-- **One step.** With `h = f x - f u`, the Frank–Wolfe step with size `γ ∈ [0, 1]` gives
`f x' - f u ≤ (1 - γ) h + γ² L D² / 2`. -/
theorem step_le (hc : Convex1 f g) (hsm : Smooth1 f g L) (hL : 0 ≤ L)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) {s : E → E} (hs : IsLMO K g s) {x u : E}
    (hx : x ∈ K) (hu : u ∈ K) {c : ℝ} (hc0 : 0 ≤ c) :
    f (x + c • (s x - x)) - f u ≤ (1 - c) * (f x - f u) + c ^ 2 * (L * D ^ 2) / 2 := by
  have h1 := hsm x (x + c • (s x - x))
  rw [add_sub_cancel_left, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0,
    mul_pow] at h1
  have h2 : inner ℝ (g x) (s x - x) ≤ f u - f x := by
    have := (hs x).2 u hu
    have := hc x u
    rw [inner_sub_right] at *
    linarith
  have h3 : ‖s x - x‖ ^ 2 ≤ D ^ 2 := by
    have := hD _ (hs x).1 _ hx
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have h4 := mul_le_mul_of_nonneg_left h2 hc0
  have h5 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (by positivity : (0:ℝ) ≤ L / 2)
    (sq_nonneg c))
  nlinarith

/-- **Frank–Wolfe convergence.** For `t ≥ 1`, `f x_t - f u ≤ 2 L D² / (t + 2)` for every `u ∈ K`.
-/
theorem sub_le (hK : Convex ℝ K) (hc : Convex1 f g) (hsm : Smooth1 f g L) (hL : 0 ≤ L)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ D) {s : E → E} (hs : IsLMO K g s) {x₀ u : E}
    (h₀ : x₀ ∈ K) (hu : u ∈ K) {t : ℕ} (ht : 1 ≤ t) :
    f (iter s x₀ t) - f u ≤ 2 * (L * D ^ 2) / (t + 2) := by
  set C := L * D ^ 2 with hC
  have hC0 : 0 ≤ C := mul_nonneg hL (sq_nonneg D)
  have step : ∀ n, f (iter s x₀ (n + 1)) - f u ≤
      (1 - γ n) * (f (iter s x₀ n) - f u) + γ n ^ 2 * C / 2 := fun n =>
    step_le hc hsm hL hD hs (iter_mem hK hs h₀ n) hu (γ_nonneg n)
  induction t, ht using Nat.le_induction with
  | base =>
    have := step 0
    simp only [γ, Nat.cast_zero, zero_add, div_self (two_ne_zero' ℝ), sub_self,
      zero_mul] at this
    norm_num at this ⊢
    linarith
  | succ n hn ih =>
    have h := step n
    have hγ : γ n = 2 / (n + 2) := rfl
    have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have h1 : 1 - γ n = n / (n + 2) := by rw [hγ]; field_simp; ring
    rw [h1, hγ] at h
    have h2 := mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ n / (n + 2))
    have key : (n : ℝ) / (n + 2) * (2 * C / (n + 2)) + (2 / (n + 2)) ^ 2 * C / 2 ≤
        2 * C / ((n + 1 : ℕ) + 2) := by
      push_cast
      have eq : (n : ℝ) / (n + 2) * (2 * C / (n + 2)) + (2 / (n + 2)) ^ 2 * C / 2 =
          2 * C * (n + 1) / (n + 2) ^ 2 := by
        field_simp
      rw [eq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hC0]
    linarith

end FrankWolfe
