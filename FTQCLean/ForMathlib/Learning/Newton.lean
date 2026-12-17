/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Newton's method converges quadratically

Let `f : ℝ → ℝ` have derivative `f'` everywhere, with `f'` being `M`-Lipschitz and bounded
away from zero, `m ≤ |f'|`. Newton's iteration is `N(x) = x - f(x)/f'(x)`.

* `Newton.taylor_le`: a Lipschitz derivative gives the second-order Taylor bound
  `|f(y) - f(x) - f'(x)(y - x)| ≤ M/2 · (y - x)²`.
* `Newton.step_le`: if `f(z) = 0`, then `|N(x) - z| ≤ M/(2m) · |x - z|²`.

**Theorem** (`Newton.iter_le`). With `q = M/(2m)`, the iterates `x_t = Nᵗ(x₀)` satisfy
`q |x_t - z| ≤ (q |x₀ - z|)^(2^t)`; so if `q |x₀ - z| < 1` the error decays doubly
exponentially (`Newton.tendsto`).

Uniqueness of the root (`Newton.root_unique`) follows from `m > 0` and the mean value theorem.

## References

* Y. Nesterov, *Lectures on Convex Optimization* (2nd ed., 2018), §1.2.4.
* J. M. Ortega and W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables* (1970), §10.2.
-/

open Filter Topology

namespace Newton

/-- A function with nonnegative derivative to the right of `x` and nonpositive derivative to the
left of `x` is minimized at `x`. -/
theorem le_of_deriv_sign {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t) (x : ℝ)
    (hr : ∀ t, x ≤ t → 0 ≤ h' t) (hl : ∀ t, t ≤ x → h' t ≤ 0) (y : ℝ) : h x ≤ h y := by
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hdiff : ∀ D, DifferentiableOn ℝ h D := fun D t _ =>
    (hd t).differentiableAt.differentiableWithinAt
  rcases le_total x y with hxy | hxy
  · refine monotoneOn_of_deriv_nonneg (convex_Ici x) hc.continuousOn (hdiff _) (fun t ht => ?_)
      Set.self_mem_Ici hxy hxy
    rw [interior_Ici] at ht
    rw [(hd t).deriv]; exact hr t (le_of_lt ht)
  · refine antitoneOn_of_deriv_nonpos (convex_Iic x) hc.continuousOn (hdiff _) (fun t ht => ?_)
      hxy Set.self_mem_Iic hxy
    rw [interior_Iic] at ht
    rw [(hd t).deriv]; exact hl t (le_of_lt ht)

variable {f f' : ℝ → ℝ} {M m : ℝ}

/-- **Second-order Taylor bound** for a function with `M`-Lipschitz derivative. -/
theorem taylor_le (hf : ∀ x, HasDerivAt f (f' x) x) (hL : ∀ x y, |f' x - f' y| ≤ M * |x - y|)
    (x y : ℝ) : |f y - f x - f' x * (y - x)| ≤ M / 2 * (y - x) ^ 2 := by
  -- `g(t) = f(t) - f(x) - f'(x)(t - x)` has `|g'(t)| ≤ M |t - x|`
  have hg : ∀ (s : ℝ) t,
      HasDerivAt (fun t => M / 2 * (t - x) ^ 2 - s * (f t - f x - f' x * (t - x)))
      (M * (t - x) - s * (f' t - f' x)) t := by
    intro s t
    have h1 : HasDerivAt (fun t => (t - x) ^ 2) (2 * (t - x)) t := by
      simpa using ((hasDerivAt_id' t).sub_const x).fun_pow 2
    have h2 : HasDerivAt (fun t => f t - f x - f' x * (t - x)) (f' t - f' x) t := by
      simpa using ((hf t).sub_const (f x)).fun_sub
        (((hasDerivAt_id' t).sub_const x).const_mul (f' x))
    convert (h1.const_mul (M / 2)).sub (h2.const_mul s) using 1; ring
  have key : ∀ s : ℝ, |s| ≤ 1 → s * (f y - f x - f' x * (y - x)) ≤ M / 2 * (y - x) ^ 2 := by
    intro s hs
    have := le_of_deriv_sign (hg s) x (fun t ht => ?_) (fun t ht => ?_) y
    · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero] at this
      linarith
    · have h := hL t x
      rw [abs_of_nonneg (sub_nonneg.mpr ht)] at h
      have : s * (f' t - f' x) ≤ |s * (f' t - f' x)| := le_abs_self _
      rw [abs_mul] at this
      nlinarith [abs_nonneg (f' t - f' x), abs_nonneg s]
    · have h := hL t x
      rw [abs_of_nonpos (sub_nonpos.mpr ht)] at h
      have : -(s * (f' t - f' x)) ≤ |s * (f' t - f' x)| := neg_le_abs _
      rw [abs_mul] at this
      nlinarith [abs_nonneg (f' t - f' x), abs_nonneg s]
  rw [abs_le]
  constructor
  · have := key (-1) (by norm_num); linarith
  · have := key 1 (by norm_num); linarith

/-- One Newton step. -/
noncomputable def N (f f' : ℝ → ℝ) (x : ℝ) : ℝ := x - f x / f' x

/-- **Quadratic error reduction** of one Newton step. -/
theorem step_le (hf : ∀ x, HasDerivAt f (f' x) x) (hL : ∀ x y, |f' x - f' y| ≤ M * |x - y|)
    (hm : 0 < m) (hlow : ∀ x, m ≤ |f' x|) {z : ℝ} (hz : f z = 0) (x : ℝ) :
    |N f f' x - z| ≤ M / (2 * m) * |x - z| ^ 2 := by
  have hne : f' x ≠ 0 := fun h => by have := hlow x; rw [h, abs_zero] at this; linarith
  have heq : N f f' x - z = (f z - f x - f' x * (z - x)) / f' x := by
    rw [N, hz]; field_simp; ring
  have hT := taylor_le hf hL x z
  rw [heq, abs_div, div_le_iff₀ (abs_pos.mpr hne), sq_abs, show (z - x) ^ 2 = (x - z) ^ 2 by ring]
    at *
  have hM : 0 ≤ M := by
    have := hL 0 1; norm_num at this; linarith [abs_nonneg (f' 0 - f' 1)]
  calc |f z - f x - f' x * (z - x)| ≤ M / 2 * (x - z) ^ 2 := hT
    _ = M / (2 * m) * (x - z) ^ 2 * m := by field_simp
    _ ≤ M / (2 * m) * (x - z) ^ 2 * |f' x| := by
        apply mul_le_mul_of_nonneg_left (hlow x); positivity

/-- **Newton's method converges quadratically**: `q |x_t - z| ≤ (q |x₀ - z|)^(2^t)` with
`q = M/(2m)`. -/
theorem iter_le (hf : ∀ x, HasDerivAt f (f' x) x) (hL : ∀ x y, |f' x - f' y| ≤ M * |x - y|)
    (hm : 0 < m) (hlow : ∀ x, m ≤ |f' x|) {z : ℝ} (hz : f z = 0) (x₀ : ℝ) (t : ℕ) :
    M / (2 * m) * |(N f f')^[t] x₀ - z| ≤ (M / (2 * m) * |x₀ - z|) ^ (2 ^ t) := by
  have hM : 0 ≤ M := by
    have := hL 0 1; norm_num at this; linarith [abs_nonneg (f' 0 - f' 1)]
  have hq : 0 ≤ M / (2 * m) := by positivity
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    calc M / (2 * m) * |N f f' ((N f f')^[t] x₀) - z|
        ≤ M / (2 * m) * (M / (2 * m) * |(N f f')^[t] x₀ - z| ^ 2) :=
          mul_le_mul_of_nonneg_left (step_le hf hL hm hlow hz _) hq
      _ = (M / (2 * m) * |(N f f')^[t] x₀ - z|) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) ih 2

/-- If `q |x₀ - z| < 1` (with `q = M/(2m) > 0`), the Newton iterates converge to `z`. -/
theorem tendsto (hf : ∀ x, HasDerivAt f (f' x) x) (hL : ∀ x y, |f' x - f' y| ≤ M * |x - y|)
    (hm : 0 < m) (hlow : ∀ x, m ≤ |f' x|) {z : ℝ} (hz : f z = 0) (hM : 0 < M) {x₀ : ℝ}
    (h0 : M / (2 * m) * |x₀ - z| < 1) :
    Tendsto (fun t => (N f f')^[t] x₀) atTop (𝓝 z) := by
  set q := M / (2 * m)
  have hq : 0 < q := by positivity
  set r := q * |x₀ - z|
  have hr0 : 0 ≤ r := by positivity
  -- `|x_t - z| ≤ r^(2^t)/q ≤ r^t/q → 0`
  have hbound : ∀ t : ℕ, |(N f f')^[t] x₀ - z| ≤ r ^ t / q := by
    intro t
    rw [le_div_iff₀ hq, mul_comm]
    refine (iter_le hf hL hm hlow hz x₀ t).trans ?_
    exact pow_le_pow_of_le_one hr0 h0.le (Nat.lt_two_pow_self).le
  have hlim : Tendsto (fun t : ℕ => r ^ t / q) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 h0).div_const q
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun t => norm_nonneg _) hbound hlim

/-- The root is unique when `|f'| ≥ m > 0`. -/
theorem root_unique (hf : ∀ x, HasDerivAt f (f' x) x) (hm : 0 < m) (hlow : ∀ x, m ≤ |f' x|)
    {z w : ℝ} (hz : f z = 0) (hw : f w = 0) : z = w := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f f' h
      (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
      (fun t _ => hf t)
    rw [hz, hw, sub_self, zero_div] at hc
    have := hlow c; rw [hc, abs_zero] at this; linarith
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope f f' h
      (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
      (fun t _ => hf t)
    rw [hz, hw, sub_self, zero_div] at hc
    have := hlow c; rw [hc, abs_zero] at this; linarith

end Newton
