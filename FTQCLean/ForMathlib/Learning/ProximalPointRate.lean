/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MoreauEnvelope

/-!
# Function-value rate of the proximal point method

For a function `f` with proximal map `p` of the scaled function `γ f` (so
`p x = argmin_z γ f z + ½‖z - x‖²`), the proximal point method iterates `x_{k+1} = p x_k`.

* `ProxRate.descent`: `f (p x) ≤ f x`; the function values decrease.
* `ProxRate.step`: for every `z`, `γ (f (p x) - f z) ≤ ½‖x - z‖² - ½‖p x - z‖²`.
* `ProxRate.rate` (**Güler 1991**): `γ K (f x_K - f z) ≤ ½‖x₀ - z‖²` for every `z` and every
  `K`; with `z` a minimiser, `f x_K - f* ≤ ‖x₀ - x*‖² / (2γK)`.

No convexity is assumed beyond the existence of a proximal map in the sense of
`Moreau.IsProx` (its optimality condition is a subgradient inequality).

## References

* O. Güler, *On the convergence of the proximal point algorithm for convex minimization*,
  SIAM J. Control Optim. 29 (1991).
-/

open Finset Moreau

namespace ProxRate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {γ : ℝ} {p : E → E}

theorem step (hp : IsProx (fun z => γ * f z) p) (x z : E) :
    γ * (f (p x) - f z) ≤ ‖x - z‖ ^ 2 / 2 - ‖p x - z‖ ^ 2 / 2 := by
  have h := prox_min hp x z
  have e1 : ‖z - x‖ = ‖x - z‖ := norm_sub_rev _ _
  have e2 : ‖z - p x‖ = ‖p x - z‖ := norm_sub_rev _ _
  rw [e1, e2] at h
  nlinarith [sq_nonneg ‖x - p x‖]

theorem descent (hγ : 0 < γ) (hp : IsProx (fun z => γ * f z) p) (x : E) : f (p x) ≤ f x := by
  have h := step hp x x
  rw [sub_self, norm_zero] at h
  have : γ * (f (p x) - f x) ≤ 0 := by nlinarith [sq_nonneg ‖p x - x‖]
  by_contra hc
  push Not at hc
  nlinarith

/-- The proximal point iterates. -/
def iter (p : E → E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => p (iter p x₀ k)

/-- **Güler's rate.** -/
theorem rate (hγ : 0 < γ) (hp : IsProx (fun z => γ * f z) p) (x₀ z : E) (K : ℕ) :
    γ * K * (f (iter p x₀ K) - f z) ≤ ‖x₀ - z‖ ^ 2 / 2 := by
  -- telescoping the one-step inequality
  have hsum : ∀ K, γ * ∑ k ∈ range K, (f (iter p x₀ (k + 1)) - f z) ≤
      ‖x₀ - z‖ ^ 2 / 2 - ‖iter p x₀ K - z‖ ^ 2 / 2 := by
    intro K
    induction K with
    | zero => simp [iter]
    | succ K ih =>
      rw [sum_range_succ, mul_add]
      have := step hp (iter p x₀ K) z
      have hx : iter p x₀ (K + 1) = p (iter p x₀ K) := rfl
      rw [hx]
      linarith
  -- the values decrease, so each term dominates the last one
  have hmono : ∀ k ≤ K, f (iter p x₀ K) ≤ f (iter p x₀ k) := by
    intro k hk
    induction hk with
    | refl => exact le_rfl
    | step _ ih => exact (descent hγ hp _).trans ih
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [CharP.cast_eq_zero, mul_zero, zero_mul]; positivity
  · have hle : ∑ _k ∈ range K, (f (iter p x₀ K) - f z) ≤
        ∑ k ∈ range K, (f (iter p x₀ (k + 1)) - f z) :=
      sum_le_sum fun k hk => by linarith [hmono (k + 1) (mem_range.1 hk)]
    rw [sum_const, card_range, nsmul_eq_mul] at hle
    have := hsum K
    have h2 := sq_nonneg ‖iter p x₀ K - z‖
    have h3 := mul_le_mul_of_nonneg_left hle hγ.le
    nlinarith

end ProxRate
