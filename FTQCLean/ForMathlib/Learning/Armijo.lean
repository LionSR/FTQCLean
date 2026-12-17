/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gradient descent with Armijo backtracking line search

Let `f` be `L`-smooth on a real inner product space, in the form of the descent lemma
`f y ≤ f x + ⟨∇f x, y - x⟩ + (L/2) ‖y - x‖²`. The Armijo condition for a step `η` at `x` is
`f (x - η ∇f x) ≤ f x - (η/2) ‖∇f x‖²`. Backtracking tries `η₀, βη₀, β²η₀, …` (`0 < β < 1`) and
accepts the first step satisfying it.

* `Armijo.armijo_of_le`: every `η ∈ [0, 1/L]` satisfies the Armijo condition.
* `Armijo.exists_accept`: backtracking terminates.
* `Armijo.step_ge`: the accepted step is at least `min η₀ (β / L)`.
* `Armijo.decrease`: each step decreases `f` by at least `(min η₀ (β/L) / 2) ‖∇f x‖²`.
* `Armijo.sum_grad_sq_le` (**nonconvex rate**): along the iterates,
  `∑_{t < T} ‖∇f x_t‖² ≤ 2 (f x₀ - f⋆) / min η₀ (β/L)`, so `min_t ‖∇f x_t‖² = O(1/T)` without
  knowing `L`.

## References

* L. Armijo, *Minimization of functions having Lipschitz continuous first partial derivatives*,
  Pacific J. Math. 16 (1966), 1–3.
* J. Nocedal, S. Wright, *Numerical Optimization*, §3.1.
-/

open Finset

namespace Armijo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {grad : E → E} {L : ℝ}

/-- The Armijo sufficient decrease condition. -/
def Accept (f : E → ℝ) (grad : E → E) (x : E) (η : ℝ) : Prop :=
  f (x - η • grad x) ≤ f x - η / 2 * ‖grad x‖ ^ 2

/-- **Short steps are accepted.** -/
theorem armijo_of_le (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (x : E) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / L) : Accept f grad x η := by
  have h := hsmooth x (x - η • grad x)
  rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη0, mul_pow] at h
  have hLη : L * η ≤ 1 := by rwa [le_div_iff₀ hL, mul_comm] at hη
  have hg := sq_nonneg ‖grad x‖
  unfold Accept
  nlinarith [mul_le_mul_of_nonneg_left hLη (mul_nonneg hη0 hg)]

/-- **Backtracking terminates.** -/
theorem exists_accept (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (x : E) {η₀ β : ℝ} (hη₀ : 0 < η₀) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ k : ℕ, Accept f grad x (η₀ * β ^ k) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (L * η₀) by positivity) hβ1
  refine ⟨k, armijo_of_le hL hsmooth x (by positivity) ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hk
  rw [le_div_iff₀ hL]
  nlinarith

open Classical in
/-- The accepted backtracking exponent. -/
noncomputable def kAcc (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (x : E) {η₀ β : ℝ} (hη₀ : 0 < η₀) (hβ0 : 0 < β) (hβ1 : β < 1) : ℕ :=
  Nat.find (exists_accept hL hsmooth x hη₀ hβ0 hβ1)

/-- **The accepted step is not too short.** -/
theorem step_ge (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (x : E) {η₀ β : ℝ} (hη₀ : 0 < η₀) (hβ0 : 0 < β) (hβ1 : β < 1) :
    min η₀ (β / L) ≤ η₀ * β ^ kAcc hL hsmooth x hη₀ hβ0 hβ1 := by
  classical
  set k := kAcc hL hsmooth x hη₀ hβ0 hβ1
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero, mul_one]; exact min_le_left _ _
  · have hprev : ¬ Accept f grad x (η₀ * β ^ (k - 1)) :=
      Nat.find_min (exists_accept hL hsmooth x hη₀ hβ0 hβ1) (Nat.sub_lt hk one_pos)
    have hbig : 1 / L < η₀ * β ^ (k - 1) := by
      by_contra hle
      exact hprev (armijo_of_le hL hsmooth x (by positivity) (not_lt.1 hle))
    have e : η₀ * β ^ k = (η₀ * β ^ (k - 1)) * β := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    refine (min_le_right _ _).trans ?_
    rw [e, div_eq_mul_inv, mul_comm β, ← one_div]
    exact mul_le_mul_of_nonneg_right hbig.le hβ0.le

/-- The accepted step satisfies the Armijo condition. -/
theorem accept (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    (x : E) {η₀ β : ℝ} (hη₀ : 0 < η₀) (hβ0 : 0 < β) (hβ1 : β < 1) :
    Accept f grad x (η₀ * β ^ kAcc hL hsmooth x hη₀ hβ0 hβ1) := by
  classical
  exact Nat.find_spec (exists_accept hL hsmooth x hη₀ hβ0 hβ1)

/-- The backtracking step. -/
noncomputable def step (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    {η₀ β : ℝ} (hη₀ : 0 < η₀) (hβ0 : 0 < β) (hβ1 : β < 1) (x : E) : E :=
  x - (η₀ * β ^ kAcc hL hsmooth x hη₀ hβ0 hβ1) • grad x

/-- **Guaranteed decrease.** -/
theorem decrease (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    {η₀ β : ℝ} (hη₀ : 0 < η₀) (hβ0 : 0 < β) (hβ1 : β < 1) (x : E) :
    f (step hL hsmooth hη₀ hβ0 hβ1 x) ≤ f x - min η₀ (β / L) / 2 * ‖grad x‖ ^ 2 := by
  have h1 := accept hL hsmooth x hη₀ hβ0 hβ1
  have h2 := step_ge hL hsmooth x hη₀ hβ0 hβ1
  unfold Accept at h1
  unfold step
  nlinarith [sq_nonneg ‖grad x‖]

/-- The iterates. -/
noncomputable def iter (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    {η₀ β : ℝ} (hη₀ : 0 < η₀) (hβ0 : 0 < β) (hβ1 : β < 1) (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => step hL hsmooth hη₀ hβ0 hβ1 (iter hL hsmooth hη₀ hβ0 hβ1 x₀ t)

/-- **The nonconvex rate.** -/
theorem sum_grad_sq_le (hL : 0 < L)
    (hsmooth : ∀ x y, f y ≤ f x + inner ℝ (grad x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    {η₀ β : ℝ} (hη₀ : 0 < η₀) (hβ0 : 0 < β) (hβ1 : β < 1) (x₀ : E) {fstar : ℝ}
    (hlow : ∀ x, fstar ≤ f x) (T : ℕ) :
    min η₀ (β / L) / 2 * ∑ t ∈ range T, ‖grad (iter hL hsmooth hη₀ hβ0 hβ1 x₀ t)‖ ^ 2 ≤
      f x₀ - fstar := by
  have key : ∀ T, min η₀ (β / L) / 2 *
      ∑ t ∈ range T, ‖grad (iter hL hsmooth hη₀ hβ0 hβ1 x₀ t)‖ ^ 2 ≤
      f x₀ - f (iter hL hsmooth hη₀ hβ0 hβ1 x₀ T) := by
    intro T
    induction T with
    | zero => simp [iter]
    | succ T ih =>
      rw [sum_range_succ, mul_add]
      have := decrease hL hsmooth hη₀ hβ0 hβ1 (iter hL hsmooth hη₀ hβ0 hβ1 x₀ T)
      simp only [iter] at this ⊢
      linarith
  linarith [key T, hlow (iter hL hsmooth hη₀ hβ0 hβ1 x₀ T)]

end Armijo
