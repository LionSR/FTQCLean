/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Phase.Info

/-!
# One-sided concentration for a phase bit

Tilting toward the more probable symbol decreases the variance of a
binary information density. This gives a quadratic upper bound on the
log moment with the exact variance, for every nonnegative tilt.
-/

open Real Set

namespace KrausFamily

variable {p t : ℝ}

private theorem compare {f g f' g' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (h0 : f 0 ≤ g 0)
    (h : ∀ x, 0 ≤ x → f' x ≤ g' x) (ht : 0 ≤ t) : f t ≤ g t := by
  have hd (x : ℝ) : HasDerivAt (f - g) (f' x - g' x) x := (hf x).sub (hg x)
  have ha := antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => f' x - g' x)
    (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => sub_nonpos.mpr (h x (interior_subset hx)))
  exact sub_nonpos.mp ((ha (mem_Ici.mpr le_rfl) ht ht).trans (sub_nonpos.mpr h0))

private theorem quadratic {f g h : ℝ → ℝ} {V : ℝ}
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hh : ∀ x, 0 ≤ x → h x ≤ V) (ht : 0 ≤ t) :
    f t ≤ f 0 + t * g 0 + t ^ 2 * V / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun y => g 0 + y * V) V x := by
    simpa using ((hasDerivAt_id' x).mul_const V).const_add (g 0)
  have hb (x : ℝ) : HasDerivAt (fun y => f 0 + y * g 0 + y ^ 2 * V / 2) (g 0 + x * V) x := by
    convert (((hasDerivAt_id' x).mul_const (g 0)).const_add (f 0)).add
      ((((hasDerivAt_id' x).pow 2).mul_const V).div_const 2) using 1
    norm_num
    ring
  exact compare hf hb (by simp) (fun x hx =>
    compare hg (g' := fun _ => V) hd (by simp) hh hx) ht

private theorem binary {a b : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1 / 2)
    (hab : b ≤ a) (ht : 0 ≤ t) :
    log ((1 - p) * exp (t * a) + p * exp (t * b)) ≤
      t * ((1 - p) * a + p * b) + t ^ 2 * ((1 - p) * p * (a - b) ^ 2) / 2 := by
  let D := fun x => (1 - p) * exp (x * a) + p * exp (x * b)
  let N := fun x => (1 - p) * exp (x * a) * a + p * exp (x * b) * b
  let V := (1 - p) * p * (a - b) ^ 2
  have hp' : 0 < 1 - p := by linarith
  have hd (x : ℝ) : 0 < D x := by unfold D; positivity
  have hD (x : ℝ) : HasDerivAt D (N x) x := by
    unfold N D
    simpa only [one_mul, mul_assoc] using!
      ((((hasDerivAt_id' x).mul_const a).exp).const_mul (1 - p)).add
        ((((hasDerivAt_id' x).mul_const b).exp).const_mul p)
  have hN (x : ℝ) : HasDerivAt N
      ((1 - p) * exp (x * a) * a * a + p * exp (x * b) * b * b) x := by
    unfold N
    simpa only [one_mul, mul_assoc] using!
      (((((hasDerivAt_id' x).mul_const a).exp).const_mul (1 - p)).mul_const a).add
        (((((hasDerivAt_id' x).mul_const b).exp).const_mul p).mul_const b)
  have hf (x : ℝ) : HasDerivAt (fun y => log (D y)) ((N / D) x) x :=
    (hD x).log (hd x).ne'
  have hg (x : ℝ) : HasDerivAt (N / D) (V * (exp (x * a) * exp (x * b)) / D x ^ 2) x := by
    convert (hN x).div (hD x) (hd x).ne' using 1
    unfold V D N
    ring
  have hv (x : ℝ) (hx : 0 ≤ x) : V * (exp (x * a) * exp (x * b)) / D x ^ 2 ≤ V := by
    rw [div_le_iff₀ (by have := hd x; positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold V; positivity)
    have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hab hx)
    have hu : (exp (x * a) + exp (x * b)) / 2 ≤ D x := by
      unfold D
      nlinarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr he)]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hu 2)
    linarith only [sq_nonneg (exp (x * a) - exp (x * b))]
  have hz : D 0 = 1 := by simp [D]
  simpa only [hz, log_one, zero_add, Pi.div_apply, div_one, N, zero_mul, exp_zero, mul_one, V]
    using quadratic hf hg hv ht

/-- A Bernoulli information density has a sub-Gaussian upper tail
with its actual variance. This includes deterministic and fair bits. -/
theorem phaseMoment_le (hp : 0 ≤ p) (hq : p ≤ 1 / 2) (ht : 0 ≤ t) :
    phaseMoment p t ≤ t * phaseInfo p + t ^ 2 * phaseVariance p / 2 := by
  refine binary hp hq ?_ ht
  rcases hp.eq_or_lt with rfl | hp
  · rw [mul_zero, log_zero]
    exact log_nonneg (by norm_num)
  exact log_le_log (by positivity) (by linarith)

end KrausFamily
