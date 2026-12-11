/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Weight decay versus `L²` regularization

* `WeightDecay.l2Step_eq`: for plain gradient descent, a step on the `L²`-regularized loss
  `f + (λ/2)‖x‖²` is exactly a *decoupled weight decay* step
  `x ↦ (1 - ηλ) x - η ∇f(x)`; unrolled, `WeightDecay.iter_eq` gives
  `x_T = (1 - ηλ)^T x_0 - η ∑_{t<T} (1 - ηλ)^{T-1-t} g_t`.
* `WeightDecay.adam_eq_iff` (**Loshchilov–Hutter**): with a diagonal preconditioner `p` (as in
  Adam), the two are *not* equivalent: the `L²` step and the decoupled (AdamW) step agree iff
  `p_i = 1` on every nonzero coordinate. The `L²` version decays coordinate `i` at rate
  `ηλ p_i`, so weights with large gradient history are regularized less.
* `WeightDecay.norm_sq_step`: for a scale-invariant loss (gradient orthogonal to the weights,
  cf. `ScaleInvariance.inner_grad_self`), weight decay gives
  `‖x⁺‖² = (1 - ηλ)²‖x‖² + η²‖g‖²`, and with constant gradient norm the squared weight norm
  converges geometrically to the equilibrium `η² G / (1 - (1 - ηλ)²)`
  (`WeightDecay.affine_iter`).

## References

* I. Loshchilov, F. Hutter, *Decoupled weight decay regularization*, ICLR 2019.
* T. van Laarhoven, *L2 regularization versus batch and weight normalization*,
  arXiv:1706.05350 (2017).
* Z. Li, S. Arora, *An exponential learning rate schedule for deep learning*, ICLR 2020.
-/

open Finset

namespace WeightDecay

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A gradient step on `f + (λ/2)‖x‖²`, where `g = ∇f(x)`. -/
def l2Step (η lam : ℝ) (g x : F) : F := x - η • (g + lam • x)

/-- A decoupled weight-decay step. -/
def wdStep (η lam : ℝ) (g x : F) : F := (1 - η * lam) • x - η • g

/-- **For SGD, `L²` regularization is weight decay.** -/
theorem l2Step_eq (η lam : ℝ) (g x : F) : l2Step η lam g x = wdStep η lam g x := by
  simp only [l2Step, wdStep]; module

/-- The weight-decay trajectory driven by gradients `g`. -/
def iter (η lam : ℝ) (g : ℕ → F) (x₀ : F) : ℕ → F
  | 0 => x₀
  | t + 1 => wdStep η lam (g t) (iter η lam g x₀ t)

/-- **Unrolled weight decay**: past gradients are exponentially forgotten. -/
theorem iter_eq (η lam : ℝ) (g : ℕ → F) (x₀ : F) (T : ℕ) :
    iter η lam g x₀ T = (1 - η * lam) ^ T • x₀ -
      η • ∑ t ∈ range T, (1 - η * lam) ^ (T - 1 - t) • g t := by
  induction T with
  | zero => simp [iter]
  | succ T ih =>
    have : ∀ t ∈ range T, (1 - η * lam) ^ (T + 1 - 1 - t) • g t =
        (1 - η * lam) • (1 - η * lam) ^ (T - 1 - t) • g t := by
      intro t ht
      rw [smul_smul, ← pow_succ']
      congr 2
      have := mem_range.1 ht
      omega
    rw [iter, ih, wdStep, sum_range_succ, sum_congr rfl this, ← smul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul, pow_succ']
    module

/-! ### Preconditioned (Adam-type) updates -/

variable {n : ℕ}

/-- The `L²`-regularized preconditioned step (Adam + `L²`). -/
def adamL2 (η lam : ℝ) (p g x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x i - η * p i * (g i + lam * x i)

/-- The decoupled preconditioned step (AdamW). -/
def adamW (η lam : ℝ) (p g x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (1 - η * lam) * x i - η * p i * g i

theorem adamL2_sub_adamW (η lam : ℝ) (p g x : Fin n → ℝ) (i : Fin n) :
    adamL2 η lam p g x i - adamW η lam p g x i = η * lam * (1 - p i) * x i := by
  simp only [adamL2, adamW]; ring

/-- The effective per-coordinate decay of Adam + `L²` is `ηλ p_i`. -/
theorem adamL2_eq (η lam : ℝ) (p g x : Fin n → ℝ) (i : Fin n) :
    adamL2 η lam p g x i = (1 - η * lam * p i) * x i - η * p i * g i := by
  simp only [adamL2]; ring

/-- **Loshchilov–Hutter**: Adam + `L²` coincides with AdamW iff the preconditioner is trivial
on the support of the weights. -/
theorem adam_eq_iff {η lam : ℝ} (hη : η ≠ 0) (hlam : lam ≠ 0) (p g x : Fin n → ℝ) :
    adamL2 η lam p g x = adamW η lam p g x ↔ ∀ i, x i ≠ 0 → p i = 1 := by
  constructor
  · intro h i hx
    have h' := adamL2_sub_adamW η lam p g x i
    rw [h, sub_self] at h'
    have := mul_ne_zero hη hlam
    have h2 : (1 - p i) * x i = 0 := by
      have : η * lam * ((1 - p i) * x i) = 0 := by rw [← mul_assoc]; exact h'.symm
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hη hlam)
    linarith [(mul_eq_zero.1 h2).resolve_right hx]
  · intro h
    funext i
    rw [← sub_eq_zero, adamL2_sub_adamW]
    by_cases hx : x i = 0
    · simp [hx]
    · simp [h i hx]

/-! ### Scale-invariant losses: the equilibrium norm -/

/-- **Weight decay on a scale-invariant loss.** If the gradient is orthogonal to the weights,
`‖(1 - ηλ) x - η g‖² = (1 - ηλ)² ‖x‖² + η² ‖g‖²`. -/
theorem norm_sq_step (η lam : ℝ) {g x : F} (h : inner ℝ g x = 0) :
    ‖wdStep η lam g x‖ ^ 2 = (1 - η * lam) ^ 2 * ‖x‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2 := by
  rw [wdStep, @norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
    real_inner_comm, h, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  simp

/-- The affine recursion `r_{t+1} = a r_t + c` converges geometrically to `c / (1 - a)`. -/
theorem affine_iter {a c : ℝ} (ha : a ≠ 1) (r : ℕ → ℝ) (hr : ∀ t, r (t + 1) = a * r t + c)
    (t : ℕ) : r t = c / (1 - a) + a ^ t * (r 0 - c / (1 - a)) := by
  have h1 : 1 - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hr, ih, pow_succ]
    field_simp
    ring

/-- **Equilibrium norm.** Along weight decay with orthogonal gradients of constant squared norm
`G`, `‖x_t‖² = r* + (1 - ηλ)^{2t} (‖x_0‖² - r*)` with `r* = η² G / (1 - (1 - ηλ)²)`. -/
theorem norm_sq_iter {η lam G : ℝ} (hne : (1 - η * lam) ^ 2 ≠ 1) (g : ℕ → F) (x₀ : F)
    (horth : ∀ t, inner ℝ (g t) (iter η lam g x₀ t) = 0) (hG : ∀ t, ‖g t‖ ^ 2 = G) (t : ℕ) :
    ‖iter η lam g x₀ t‖ ^ 2 = η ^ 2 * G / (1 - (1 - η * lam) ^ 2) +
      ((1 - η * lam) ^ 2) ^ t * (‖x₀‖ ^ 2 - η ^ 2 * G / (1 - (1 - η * lam) ^ 2)) :=
  affine_iter hne (fun t => ‖iter η lam g x₀ t‖ ^ 2)
    (fun t => by simp only [iter]; rw [norm_sq_step _ _ (horth t), hG]) t

end WeightDecay
