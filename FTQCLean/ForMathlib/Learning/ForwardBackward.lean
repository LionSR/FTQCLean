/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MonotoneOperator

/-!
# Forward–backward splitting with a cocoercive operator

To find a zero of `A + C`, where `A` is monotone (with resolvent `J = (I + γA)⁻¹`) and `C` is
`β`-cocoercive (`β‖C x - C y‖² ≤ ⟨x - y, C x - C y⟩`, e.g. `C = ∇f` for `f` convex and
`1/β`-smooth), forward–backward splitting iterates `T x = J (x - γ C x)`. With `A = ∂g` this is the
proximal gradient method.

* `FB.forward_bound`: `‖(x - γCx) - (y - γCy)‖² ≤ ‖x - y‖² - γ(2β - γ)‖Cx - Cy‖²`, so the
  forward step is nonexpansive for `0 ≤ γ ≤ 2β`.
* `FB.fixed_iff`: fixed points of `T` are exactly the zeros of `A + C`: `-C x ∈ A x`.
* `FB.step`: for a zero `x*`,
  `‖T x - x*‖² + γ(2β - γ)‖C x - C x*‖² + ‖(x - T x) - γ(C x - C x*)‖² ≤ ‖x - x*‖²`.
* `FB.sum_residual_le`: for `0 < γ < 2β`, the fixed-point residuals are square-summable:
  `(2β - γ) ∑_{k<K} ‖x_k - T x_k‖² ≤ 4β ‖x₀ - x*‖²`.

## References

* P. L. Combettes, V. R. Wajs, *Signal recovery by proximal forward-backward splitting*,
  Multiscale Model. Simul. 4 (2005).
* H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, Springer (2011), §26.5.
-/

open Finset MonoOp

namespace FB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → Set E} {C : E → E} {J : E → E} {β γ : ℝ}

/-- `β`-cocoercivity. -/
def Cocoercive (β : ℝ) (C : E → E) : Prop :=
  ∀ x y, β * ‖C x - C y‖ ^ 2 ≤ inner ℝ (x - y) (C x - C y)

/-- **The forward step.** -/
theorem forward_bound (hC : Cocoercive β C) (hγ : 0 ≤ γ) (x y : E) :
    ‖(x - γ • C x) - (y - γ • C y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 - γ * (2 * β - γ) * ‖C x - C y‖ ^ 2 := by
  have e : (x - γ • C x) - (y - γ • C y) = (x - y) - γ • (C x - C y) := by module
  rw [e, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [hC x y]

/-- The forward–backward operator. -/
def T (J C : E → E) (γ : ℝ) (x : E) : E := J (x - γ • C x)

/-- **Fixed points are zeros of `A + C`.** -/
theorem fixed_iff (hA : MonoOp.Monotone A) (hγ : 0 < γ) (hJ : IsResolvent A γ J) (x : E) :
    T J C γ x = x ↔ -C x ∈ A x := by
  unfold T
  constructor
  · intro h
    obtain ⟨a, ha, hx⟩ := hJ (x - γ • C x)
    rw [h] at ha hx
    have : γ • (a + C x) = 0 := by
      rw [smul_add]
      have := congrArg (· - x) hx
      simp only [sub_sub_cancel_left, add_sub_cancel_left] at this
      rw [← this]; abel
    rcases smul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hγ.ne'
    · rwa [← eq_neg_of_add_eq_zero_left h0]
  · intro h
    obtain ⟨a, ha, hx⟩ := hJ (x - γ • C x)
    exact resolvent_unique hA hγ ha h (by rw [← hx, smul_neg, ← sub_eq_add_neg])

/-- **One forward–backward step.** -/
theorem step (hA : MonoOp.Monotone A) (hC : Cocoercive β C) (hγ : 0 < γ)
    (hJ : IsResolvent A γ J) {xs : E} (hxs : -C xs ∈ A xs) (x : E) :
    ‖T J C γ x - xs‖ ^ 2 + γ * (2 * β - γ) * ‖C x - C xs‖ ^ 2 +
      ‖(x - T J C γ x) - γ • (C x - C xs)‖ ^ 2 ≤ ‖x - xs‖ ^ 2 := by
  have hfix := (fixed_iff (C := C) hA hγ hJ xs).2 hxs
  have hF := (FNE.firmly_iff J).1 (resolvent_firmly hA hγ.le hJ) (x - γ • C x) (xs - γ • C xs)
  have hJs : J (xs - γ • C xs) = xs := hfix
  rw [hJs] at hF
  have e : (x - γ • C x - J (x - γ • C x)) - (xs - γ • C xs - xs) =
      (x - T J C γ x) - γ • (C x - C xs) := by unfold T; module
  rw [e] at hF
  have := forward_bound hC hγ.le x xs
  change ‖T J C γ x - xs‖ ^ 2 + _ ≤ _ at hF
  linarith

/-- The forward–backward iterates. -/
def iter (J C : E → E) (γ : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => T J C γ (iter J C γ x₀ k)

/-- **Square-summable residuals.** -/
theorem sum_residual_le (hA : MonoOp.Monotone A) (hC : Cocoercive β C) (hγ : 0 < γ)
    (hγβ : γ < 2 * β) (hJ : IsResolvent A γ J) {xs : E} (hxs : -C xs ∈ A xs) (x₀ : E)
    (K : ℕ) :
    (2 * β - γ) * ∑ k ∈ range K, ‖iter J C γ x₀ k - T J C γ (iter J C γ x₀ k)‖ ^ 2 ≤
      4 * β * ‖x₀ - xs‖ ^ 2 := by
  set x := iter J C γ x₀
  set S := ∑ k ∈ range K, ‖C (x k) - C xs‖ ^ 2
  set R := ∑ k ∈ range K, ‖(x k - T J C γ (x k)) - γ • (C (x k) - C xs)‖ ^ 2
  have key : ∀ K, γ * (2 * β - γ) * ∑ k ∈ range K, ‖C (x k) - C xs‖ ^ 2 +
      ∑ k ∈ range K, ‖(x k - T J C γ (x k)) - γ • (C (x k) - C xs)‖ ^ 2 ≤
      ‖x₀ - xs‖ ^ 2 - ‖x K - xs‖ ^ 2 := by
    intro K
    induction K with
    | zero => simp [x, iter]
    | succ K ih =>
      rw [sum_range_succ, sum_range_succ]
      have := step hA hC hγ hJ hxs (x K)
      have hx : x (K + 1) = T J C γ (x K) := rfl
      rw [hx]
      nlinarith
  have hV := key K
  have hc : 0 < γ * (2 * β - γ) := mul_pos hγ (by linarith)
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
  have hpt : ∀ k, ‖x k - T J C γ (x k)‖ ^ 2 ≤
      2 * ‖(x k - T J C γ (x k)) - γ • (C (x k) - C xs)‖ ^ 2 +
        2 * γ ^ 2 * ‖C (x k) - C xs‖ ^ 2 := by
    intro k
    have e : x k - T J C γ (x k) =
        ((x k - T J C γ (x k)) - γ • (C (x k) - C xs)) + γ • (C (x k) - C xs) := by abel
    have h2 : ∀ a b : E, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
      nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
    calc ‖x k - T J C γ (x k)‖ ^ 2
        = ‖((x k - T J C γ (x k)) - γ • (C (x k) - C xs)) + γ • (C (x k) - C xs)‖ ^ 2 :=
          congrArg (fun v => ‖v‖ ^ 2) e
      _ ≤ _ := h2 _ _
      _ = _ := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  have hsum : ∑ k ∈ range K, ‖x k - T J C γ (x k)‖ ^ 2 ≤ 2 * R + 2 * γ ^ 2 * S := by
    calc _ ≤ ∑ k ∈ range K, (2 * ‖(x k - T J C γ (x k)) - γ • (C (x k) - C xs)‖ ^ 2 +
          2 * γ ^ 2 * ‖C (x k) - C xs‖ ^ 2) := sum_le_sum fun k _ => hpt k
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hxK := sq_nonneg ‖x K - xs‖
  -- `R ≤ V - c S` and `S ≤ V / c`
  have hS : γ * (2 * β - γ) * S ≤ ‖x₀ - xs‖ ^ 2 := by linarith
  have hR : R ≤ ‖x₀ - xs‖ ^ 2 := by nlinarith
  have h2 : (2 * β - γ) * (2 * γ ^ 2 * S) ≤ 2 * γ * ‖x₀ - xs‖ ^ 2 := by nlinarith
  have hb : 0 < 2 * β - γ := by linarith
  calc (2 * β - γ) * ∑ k ∈ range K, ‖x k - T J C γ (x k)‖ ^ 2
      ≤ (2 * β - γ) * (2 * R + 2 * γ ^ 2 * S) := mul_le_mul_of_nonneg_left hsum hb.le
    _ ≤ (2 * β - γ) * (2 * ‖x₀ - xs‖ ^ 2) + 2 * γ * ‖x₀ - xs‖ ^ 2 := by nlinarith
    _ = 4 * β * ‖x₀ - xs‖ ^ 2 := by ring

end FB
