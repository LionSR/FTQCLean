/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.CountConcentration
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A variance-sensitive count bound without independence

The binomial moment is bounded by that of a shifted Poisson law with
variance parameter `n p(1-p)`. The explicit inversion retains the correct
variance in the square-root term. This bound on a tail does not assert
that the actual count variance is at most that of the binomial law.
-/

open Finset Real

namespace IsLocalStochastic

variable {X : Type*} [Fintype X] [DecidableEq X] {w : Finset X → ℝ} {q a x : ℝ}

/-- A Bernoulli moment compared with a shifted Poisson moment. -/
theorem log_variance (hq : 0 ≤ q) (hq' : q ≤ 1) (ha : 0 ≤ a) :
    log (1 + q * a) ≤ q * (1 - q) * a + q ^ 2 * log (1 + a) := by
  let f (t : ℝ) := q * (1 - q) * t + q ^ 2 * log (1 + t) - log (1 + q * t)
  let g (t : ℝ) := q * (1 - q) + q ^ 2 * (1 / (1+t)) - q / (1+q*t)
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f (g t) t := by
    have h := hasDerivAt_id' t
    have h₁ := (h.const_add 1).log (by dsimp; positivity)
    have h₂ := ((h.const_mul q).const_add 1).log (by dsimp; positivity)
    simpa only [f,g,mul_one] using (((h.const_mul (q * (1-q))).fun_add
      (h₁.const_mul (q^2))).fun_sub h₂)
  have hg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t := by
    have he : g t = q^2 * (1-q) * t^2 / ((1+t)*(1+q*t)) := by
      unfold g
      field_simp
      ring
    rw [he]
    have := sub_nonneg.mpr hq'
    positivity
  have hm : MonotoneOn f (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Ici _) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hg t (interior_subset ht))
  have hh := hm (show (0 : ℝ) ∈ Set.Ici 0 by simp) (show a ∈ Set.Ici 0 from ha) ha
  simpa [f,sub_nonneg] using hh

/-- Count allowance for a uniform local-stochastic rate, with natural
logarithmic failure budget `x`. -/
noncomputable def varianceAllowance (n q x : ℝ) :=
  n * q + √(2 * n * q * (1 - q) * x) + x / 2

/-- **Variance-sensitive concentration.** This uses only the upper
bounds on joint inclusion probabilities. -/
theorem count_variance (hw : IsLocalStochastic w (fun _ => q))
    (hn : 0 < Fintype.card X) (hq : 0 < q) (hq' : q < 1) (hx : 0 < x) :
    ∑ S with varianceAllowance (Fintype.card X) q x ≤ (S.card : ℝ), w S ≤ exp (-x) := by
  let n := (Fintype.card X : ℝ)
  have hn' : 0 < n := Nat.cast_pos.mpr hn
  have hm : 0 < n * q * (1-q) := mul_pos (by positivity) (sub_pos.mpr hq')
  obtain ⟨a,ha,he⟩ := allowance_tilt hm hx
  have hl := mul_le_mul_of_nonneg_left (log_variance hq.le hq'.le ha.le) hn'.le
  have hu : varianceAllowance n q x = n*q^2 + allowance (n*q*(1-q)) x := by
    unfold varianceAllowance allowance
    rw [show 2 * n * q * (1-q) * x = 2 * (n*q*(1-q)) * x by ring]
    ring
  refine (hw.count_chernoff ha.le).trans ?_
  rw [← exp_log (by positivity : 0 < (1 + q*a) ^ Fintype.card X),log_pow,← exp_sub,
    Real.exp_le_exp]
  change n * log (1+q*a) - varianceAllowance n q x * _ ≤ _
  rw [hu]
  linarith only [hl,he]

end IsLocalStochastic
