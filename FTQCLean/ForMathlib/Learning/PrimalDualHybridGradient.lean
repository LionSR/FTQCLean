/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.MonotoneOperator

/-!
# The Chambolle–Pock primal–dual hybrid gradient method

To solve the saddle-point problem `min_x max_y f x + ⟨K x, y⟩ - g* y`, or equivalently the
monotone inclusion `0 ∈ A x + Kᵀ y`, `0 ∈ B y - K x` with `A = ∂f`, `B = ∂g*`, the
primal–dual hybrid gradient method with steps `τ, σ > 0` iterates
`x⁺ = J_{τA}(x - τ Kᵀ y)`, `y⁺ = J_{σB}(y + σ K (2x⁺ - x))`.
We only use the resolvent inclusions `(x - x⁺)/τ - Kᵀ y ∈ A x⁺` and
`(y - y⁺)/σ + K(2x⁺ - x) ∈ B y⁺`, and monotonicity of `A`, `B`.

With the (preconditioned) energy `V(a, b) = ‖a‖²/τ + ‖b‖²/σ - 2⟨K a, b⟩`:

* `PDHG.V_nonneg`, `PDHG.V_ge_left`, `PDHG.V_ge_right`: if `‖K‖ ≤ L` and `θ = 1 - τσL² ≥ 0`,
  then `V(a, b) ≥ θ ‖a‖²/τ` and `V(a, b) ≥ θ ‖b‖²/σ`.
* `PDHG.step` (**Chambolle–Pock 2011**): for a saddle point `(x*, y*)`,
  `V(x⁺ - x*, y⁺ - y*) + V(x - x⁺, y - y⁺) ≤ V(x - x*, y - y*)`.
* `PDHG.sum_le`: along the iterates,
  `∑_{k<K} V(x_k - x_{k+1}, y_k - y_{k+1}) ≤ V(x₀ - x*, y₀ - y*)`,
  so for `τσL² < 1` the successive differences are square-summable.

## References

* A. Chambolle, T. Pock, *A first-order primal-dual algorithm for convex problems with
  applications to imaging*, J. Math. Imaging Vision 40 (2011).
* B. He, X. Yuan, *Convergence analysis of primal-dual algorithms for a saddle-point problem:
  from contraction perspective*, SIAM J. Imaging Sci. 5 (2012).
-/

open Finset MonoOp

namespace PDHG

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (K : E →ₗ[ℝ] F) (τ σ : ℝ)

/-- The primal–dual energy. -/
noncomputable def V (a : E) (b : F) : ℝ := ‖a‖ ^ 2 / τ + ‖b‖ ^ 2 / σ - 2 * inner ℝ (K a) b

variable {K τ σ}

theorem V_ge_left {L : ℝ} (hK : ∀ x, ‖K x‖ ≤ L * ‖x‖) (hτ : 0 < τ) (hσ : 0 < σ)
    (a : E) (b : F) : (1 - τ * σ * L ^ 2) * ‖a‖ ^ 2 / τ ≤ V K τ σ a b := by
  unfold V
  have h1 : inner ℝ (K a) b ≤ L * ‖a‖ * ‖b‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hK a) (norm_nonneg _))
  have key : (1 - τ * σ * L ^ 2) * ‖a‖ ^ 2 * σ ≤ ‖a‖ ^ 2 * σ + ‖b‖ ^ 2 * τ -
      2 * (L * ‖a‖ * ‖b‖) * τ * σ := by
    nlinarith [sq_nonneg (‖b‖ - L * σ * ‖a‖), mul_pos hτ hσ]
  rw [div_le_iff₀ hτ]
  have e : (‖a‖ ^ 2 / τ + ‖b‖ ^ 2 / σ - 2 * inner ℝ (K a) b) * τ =
      (‖a‖ ^ 2 * σ + ‖b‖ ^ 2 * τ - 2 * inner ℝ (K a) b * τ * σ) / σ := by
    field_simp
  rw [e, le_div_iff₀ hσ]
  nlinarith [mul_pos hτ hσ]

theorem V_ge_right {L : ℝ} (hK : ∀ x, ‖K x‖ ≤ L * ‖x‖) (hτ : 0 < τ)
    (hσ : 0 < σ) (a : E) (b : F) : (1 - τ * σ * L ^ 2) * ‖b‖ ^ 2 / σ ≤ V K τ σ a b := by
  unfold V
  have h1 : inner ℝ (K a) b ≤ L * ‖a‖ * ‖b‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hK a) (norm_nonneg _))
  have key : (1 - τ * σ * L ^ 2) * ‖b‖ ^ 2 * τ ≤ ‖a‖ ^ 2 * σ + ‖b‖ ^ 2 * τ -
      2 * (L * ‖a‖ * ‖b‖) * τ * σ := by
    nlinarith [sq_nonneg (‖a‖ - L * τ * ‖b‖), mul_pos hτ hσ]
  rw [div_le_iff₀ hσ]
  have e : (‖a‖ ^ 2 / τ + ‖b‖ ^ 2 / σ - 2 * inner ℝ (K a) b) * σ =
      (‖a‖ ^ 2 * σ + ‖b‖ ^ 2 * τ - 2 * inner ℝ (K a) b * τ * σ) / τ := by
    field_simp
  rw [e, le_div_iff₀ hτ]
  nlinarith [mul_pos hτ hσ]

theorem V_nonneg {L : ℝ} (hK : ∀ x, ‖K x‖ ≤ L * ‖x‖) (hτ : 0 < τ) (hσ : 0 < σ)
    (hθ : τ * σ * L ^ 2 ≤ 1) (a : E) (b : F) : 0 ≤ V K τ σ a b :=
  (div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hτ.le).trans
    (V_ge_left hK hτ hσ a b)

/-- **One PDHG step.** -/
theorem step {A : E → Set E} {B : F → Set F} (hA : MonoOp.Monotone A)
    (hB : MonoOp.Monotone B) {Kt : F →ₗ[ℝ] E}
    (hadj : ∀ x y, inner ℝ (K x) y = inner ℝ x (Kt y)) {x x' xs : E} {y y' ys : F}
    (ha : τ⁻¹ • (x - x') - Kt y ∈ A x') (hb : σ⁻¹ • (y - y') + K ((2 : ℝ) • x' - x) ∈ B y')
    (has : -Kt ys ∈ A xs) (hbs : K xs ∈ B ys) :
    V K τ σ (x' - xs) (y' - ys) + V K τ σ (x - x') (y - y') ≤ V K τ σ (x - xs) (y - ys) := by
  have m1 := hA x' xs _ _ ha has
  have m2 := hB y' ys _ _ hb hbs
  have e1 : τ⁻¹ • (x - x') - Kt y - -Kt ys = τ⁻¹ • (x - x') - Kt ((y' - ys) + (y - y')) := by
    rw [map_add, map_sub, map_sub]; abel
  have e2 : σ⁻¹ • (y - y') + K ((2 : ℝ) • x' - x) - K xs =
      σ⁻¹ • (y - y') + K ((x' - xs) - (x - x')) := by
    rw [map_sub, map_sub, map_sub, map_sub, map_smul, two_smul]; abel
  rw [e1] at m1
  rw [e2] at m2
  have e3 : x - xs = (x' - xs) + (x - x') := by abel
  have e4 : y - ys = (y' - ys) + (y - y') := by abel
  rw [e3, e4]
  generalize x' - xs = u at m1 m2 ⊢
  generalize x - x' = dx at m1 m2 ⊢
  generalize y' - ys = v at m1 m2 ⊢
  generalize y - y' = dy at m1 m2 ⊢
  rw [inner_sub_right, real_inner_smul_right, ← hadj, inner_add_right] at m1
  rw [inner_add_right, real_inner_smul_right, map_sub, inner_sub_right,
    real_inner_comm (K u) v, real_inner_comm (K dx) v] at m2
  unfold V
  rw [map_add, norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_add_right,
    inner_add_right]
  simp only [div_eq_mul_inv]
  nlinarith

/-- The PDHG iterates, given resolvent maps `JA` (for `τA`) and `JB` (for `σB`). -/
def iter (Kt : F →ₗ[ℝ] E) (JA : E → E) (JB : F → F) (x₀ : E) (y₀ : F) : ℕ → E × F
  | 0 => (x₀, y₀)
  | k + 1 =>
    let xy := iter Kt JA JB x₀ y₀ k
    let x' := JA (xy.1 - τ • Kt xy.2)
    (x', JB (xy.2 + σ • K ((2 : ℝ) • x' - xy.1)))

/-- **Summable energy decrease along the iterates.** -/
theorem sum_le {A : E → Set E} {B : F → Set F} (hA : MonoOp.Monotone A)
    (hB : MonoOp.Monotone B) {Kt : F →ₗ[ℝ] E}
    (hadj : ∀ x y, inner ℝ (K x) y = inner ℝ x (Kt y)) (hτ : 0 < τ) (hσ : 0 < σ)
    {L : ℝ} (hK : ∀ x, ‖K x‖ ≤ L * ‖x‖) (hθ : τ * σ * L ^ 2 ≤ 1)
    {JA : E → E} {JB : F → F} (hJA : IsResolvent A τ JA) (hJB : IsResolvent B σ JB)
    {xs : E} {ys : F} (has : -Kt ys ∈ A xs) (hbs : K xs ∈ B ys) (x₀ : E) (y₀ : F) (N : ℕ) :
    ∑ k ∈ range N, V K τ σ ((iter (K := K) (τ := τ) (σ := σ) Kt JA JB x₀ y₀ k).1 -
        (iter (K := K) (τ := τ) (σ := σ) Kt JA JB x₀ y₀ (k + 1)).1)
      ((iter (K := K) (τ := τ) (σ := σ) Kt JA JB x₀ y₀ k).2 -
        (iter (K := K) (τ := τ) (σ := σ) Kt JA JB x₀ y₀ (k + 1)).2) ≤
      V K τ σ (x₀ - xs) (y₀ - ys) := by
  set z := iter (K := K) (τ := τ) (σ := σ) Kt JA JB x₀ y₀
  -- resolvent inclusions for each step
  have hstep : ∀ k, V K τ σ ((z (k + 1)).1 - xs) ((z (k + 1)).2 - ys) +
      V K τ σ ((z k).1 - (z (k + 1)).1) ((z k).2 - (z (k + 1)).2) ≤
      V K τ σ ((z k).1 - xs) ((z k).2 - ys) := by
    intro k
    obtain ⟨a, ha, hxa⟩ := hJA ((z k).1 - τ • Kt (z k).2)
    obtain ⟨b, hb, hyb⟩ := hJB ((z k).2 + σ • K ((2 : ℝ) • (z (k + 1)).1 - (z k).1))
    have hx1 : (z (k + 1)).1 = JA ((z k).1 - τ • Kt (z k).2) := rfl
    have hy1 : (z (k + 1)).2 = JB ((z k).2 + σ • K ((2 : ℝ) • (z (k + 1)).1 - (z k).1)) := rfl
    have ha' : τ⁻¹ • ((z k).1 - (z (k + 1)).1) - Kt (z k).2 ∈ A (z (k + 1)).1 := by
      rw [hx1]
      convert ha using 1
      generalize JA ((z k).1 - τ • Kt (z k).2) = j at hxa ⊢
      have h1 : (z k).1 - j = τ • (a + Kt (z k).2) := by
        rw [smul_add]; rw [← sub_eq_zero] at hxa ⊢; rw [← hxa]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul, add_sub_cancel_right]
    have hb' : σ⁻¹ • ((z k).2 - (z (k + 1)).2) + K ((2 : ℝ) • (z (k + 1)).1 - (z k).1) ∈
        B (z (k + 1)).2 := by
      rw [hy1]
      convert hb using 1
      generalize JB ((z k).2 + σ • K ((2 : ℝ) • (z (k + 1)).1 - (z k).1)) = j at hyb ⊢
      have h1 : (z k).2 - j = σ • (b - K ((2 : ℝ) • (z (k + 1)).1 - (z k).1)) := by
        rw [smul_sub]; rw [← sub_eq_zero] at hyb ⊢; rw [← hyb]; abel
      rw [h1, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, sub_add_cancel]
    exact step hA hB hadj ha' hb' has hbs
  have key : ∀ N, ∑ k ∈ range N, V K τ σ ((z k).1 - (z (k + 1)).1) ((z k).2 - (z (k + 1)).2) ≤
      V K τ σ (x₀ - xs) (y₀ - ys) - V K τ σ ((z N).1 - xs) ((z N).2 - ys) := by
    intro N
    induction N with
    | zero => simp [z, iter]
    | succ N ih =>
      rw [sum_range_succ]
      linarith [hstep N]
  linarith [key N, V_nonneg hK hτ hσ hθ ((z N).1 - xs) ((z N).2 - ys)]

end PDHG
