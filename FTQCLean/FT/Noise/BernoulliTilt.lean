/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

/-!
# One-sided variance in the Bernoulli exponential moment

In a downward tilt the success probability decreases. When the initial
rate is at most one half, this decreases the variance too. Thus the actual
variance, instead of the worst-case one quarter from Hoeffding's lemma,
suffices in the lower tail.
-/

open Real

namespace BernoulliLaplace

private theorem mono_nonneg {f g : ℝ → ℝ} (hd : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y, 0 ≤ y → 0 ≤ g y) {x : ℝ} (hx : 0 ≤ x) : f 0 ≤ f x :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => hg y (interior_subset hy))
    (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx

private theorem quadratic {f g h : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    (hg : ∀ x, HasDerivAt g (h x) x) {V : ℝ} (hv : ∀ x, 0 ≤ x → h x ≤ V)
    {x : ℝ} (hx : 0 ≤ x) : f x ≤ f 0 + g 0 * x + V * x ^ 2 / 2 := by
  have hd (y : ℝ) : HasDerivAt (fun z => V * z - g z) (V - h y) y := by
    simpa using! ((hasDerivAt_id' y).const_mul V).sub (hg y)
  have hl (y : ℝ) (hy : 0 ≤ y) : 0 ≤ g 0 + V * y - g y := by
    have hw := mono_nonneg hd (fun z hz => sub_nonneg.2 (hv z hz)) hy
    linarith
  have he (y : ℝ) : HasDerivAt (fun z => g 0 * z + V * z ^ 2 / 2 - f z)
      (g 0 + V * y - g y) y := by
    convert (((hasDerivAt_id' y).const_mul (g 0)).add
      ((((hasDerivAt_id' y).pow 2).const_mul V).div_const 2)).sub (hf y) using 1
    norm_num
    ring
  have hw := mono_nonneg he hl hx
  linarith

private theorem lower_aux {p V x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ x)
    (hv : ∀ a, 0 ≤ a → a ≤ p → a * (1 - a) ≤ V) :
    log (1 - p + p * exp (-x)) ≤ -p * x + V * x ^ 2 / 2 := by
  let u (y : ℝ) := p * exp (-y)
  let z (y : ℝ) := 1 - p + u y
  let a (y : ℝ) := u y / z y
  have hu (y) : 0 ≤ u y := mul_nonneg hp (exp_pos _).le
  have hz (y) : 0 < z y := by
    rcases hp'.eq_or_lt with rfl | he
    · simp [z, u, exp_pos]
    exact add_pos_of_pos_of_nonneg (sub_pos.2 he) (hu _)
  have hder (y : ℝ) : HasDerivAt u (-u y) y := by
    simpa [u] using ((hasDerivAt_id' y).neg.exp.const_mul p)
  have hd (y) : HasDerivAt z (-u y) y := (hder y).const_add (1 - p)
  have hl (y) : HasDerivAt (fun w => log (z w)) (-a y) y := by
    simpa only [a, neg_div] using (hd y).log (hz y).ne'
  have ha (y) : HasDerivAt (fun w => -a w) (a y * (1 - a y)) y := by
    convert ((hder y).div (hd y) (hz y).ne').neg using 1
    unfold a
    field_simp [(hz y).ne']
    ring
  have hv' (y) (hy : 0 ≤ y) : a y * (1 - a y) ≤ V := by
    refine hv _ (div_nonneg (hu _) (hz _).le) ((div_le_iff₀ (hz y)).2 ?_)
    have h : u y ≤ p := mul_le_of_le_one_right hp (exp_le_one_iff.2 (neg_nonpos.2 hy))
    unfold z
    nlinarith
  have h := quadratic hl ha hv' hx
  simpa [a, z, u] using h

/-- A one-sided variance bound for erasure rates up to one half. -/
theorem log_neg_le_variance {p x : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1 / 2) (hx : 0 ≤ x) :
    log (1 - p + p * exp (-x)) ≤ -p * x + p * (1 - p) * x ^ 2 / 2 :=
  lower_aux hp (by linarith) hx fun a _ ha => by
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (show 0 ≤ 1 - p - a by linarith)]

/-- Hoeffding's lemma for one Bernoulli variable. -/
theorem log_le_quarter {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : ℝ) :
    log (1 - p + p * exp x) ≤ p * x + x ^ 2 / 8 := by
  have hv (a : ℝ) : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  rcases le_total 0 x with hx | hx
  · have h := lower_aux (sub_nonneg.2 hp') (sub_le_self _ hp) hx (fun a _ _ => hv a)
    rw [sub_sub_cancel] at h
    have hz : 0 < p + (1 - p) * exp (-x) := by
      rcases hp.eq_or_lt with he | he
      · simp [← he, exp_pos]
      exact add_pos_of_pos_of_nonneg he (mul_nonneg (sub_nonneg.2 hp') (exp_pos _).le)
    rw [show 1 - p + p * exp x = (p + (1 - p) * exp (-x)) * exp x by
      rw [add_mul, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one, add_comm],
      log_mul hz.ne' (exp_pos _).ne', log_exp]
    linarith
  · have h := lower_aux hp hp' (neg_nonneg.2 hx) (fun a _ _ => hv a)
    rw [neg_neg] at h
    linarith

end BernoulliLaplace
