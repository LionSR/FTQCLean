/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Classification-calibrated surrogate losses

For a label `Y ∈ {±1}` with `P(Y = 1 | x) = η` and a real score `f`, a margin loss `φ` has
conditional risk `C_η(f) = η φ(f) + (1 - η) φ(-f)`. The Bayes classifier is `sign(2η - 1)`,
with conditional `0-1` risk `min(η, 1-η)`, and predicting the wrong sign costs `|2η - 1|`
extra.

* **Hinge loss** `φ(f) = max(0, 1 - f)`: `SurrogateLoss.hinge_risk_ge` gives
  `C_η(f) ≥ 1 - |2η - 1| = 2 min(η, 1 - η)`, attained at `f = sign(2η - 1)`
  (`SurrogateLoss.hinge_risk_opt`); so the hinge risk minimizer *is* the Bayes classifier.
  `SurrogateLoss.zhang` (**Zhang's inequality**): a score of the wrong sign has excess hinge
  risk at least `|2η - 1|`, its excess `0-1` risk, so
  `excess 0-1 risk ≤ excess hinge risk` (`SurrogateLoss.excess_le`).
* **Exponential loss** `φ(f) = e^{-f}` (AdaBoost): `C_η(f) ≥ 2√(η(1-η))`
  (`SurrogateLoss.exp_risk_ge`), while every score of the wrong sign has risk at least `1`
  (`SurrogateLoss.exp_risk_wrong`); since `2√(η(1-η)) < 1` for `η ≠ 1/2`, the exponential
  loss is classification-calibrated (`SurrogateLoss.exp_calibrated`).

## References

* T. Zhang, *Statistical behavior and consistency of classification methods based on convex
  risk minimization*, Ann. Statist. 32 (2004), 56–85.
* P. L. Bartlett, M. I. Jordan, J. D. McAuliffe, *Convexity, classification, and risk bounds*,
  J. Amer. Statist. Assoc. 101 (2006), 138–156.
* Y. Lin, *Support vector machines and the Bayes rule in classification*, Data Min. Knowl.
  Discov. 6 (2002), 259–275.
-/

open Real

namespace SurrogateLoss

/-- The conditional risk of a margin loss `φ`. -/
noncomputable def risk (φ : ℝ → ℝ) (η f : ℝ) : ℝ := η * φ f + (1 - η) * φ (-f)

/-- The hinge loss. -/
noncomputable def hinge (f : ℝ) : ℝ := max 0 (1 - f)

/-- **The minimal hinge risk is `1 - |2η - 1|`.** -/
theorem hinge_risk_ge {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (f : ℝ) :
    1 - |2 * η - 1| ≤ risk hinge η f := by
  rw [risk, hinge, hinge]
  have a1 := le_max_left 0 (1 - f)
  have a2 := le_max_right 0 (1 - f)
  have b1 := le_max_left 0 (1 - -f)
  have b2 := le_max_right 0 (1 - -f)
  rcases le_total 0 (2 * η - 1) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_le_mul_of_nonneg_left a2 h0,
      mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 1 - η),
      mul_le_mul_of_nonneg_left b1 (by linarith : (0 : ℝ) ≤ 2 * η - 1)]
  · rw [abs_of_nonpos h]
    nlinarith [mul_le_mul_of_nonneg_left a2 h0,
      mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 1 - η),
      mul_le_mul_of_nonneg_left a1 (by linarith : (0 : ℝ) ≤ 1 - 2 * η)]

/-- The minimum is attained at the Bayes classifier `sign(2η - 1)`. -/
theorem hinge_risk_opt (η : ℝ) :
    risk hinge η (if 1 ≤ 2 * η then 1 else -1) = 1 - |2 * η - 1| := by
  rw [risk, hinge, hinge]
  split_ifs with h
  · rw [abs_of_nonneg (by linarith)]; norm_num; ring
  · rw [abs_of_neg (by linarith)]; norm_num; ring

/-- **Zhang's inequality**: a score with the wrong sign has excess hinge risk at least
`|2η - 1|`. -/
theorem zhang {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {f : ℝ} (hf : f * (2 * η - 1) ≤ 0) :
    |2 * η - 1| ≤ risk hinge η f - (1 - |2 * η - 1|) := by
  rw [risk, hinge, hinge]
  have a2 := le_max_right 0 (1 - f)
  have b1 := le_max_left 0 (1 - -f)
  have b2 := le_max_right 0 (1 - -f)
  have a1 := le_max_left 0 (1 - f)
  rcases le_total 0 (2 * η - 1) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [mul_le_mul_of_nonneg_left a2 h0,
      mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 1 - η)]
  · rw [abs_of_nonpos h]
    nlinarith [mul_le_mul_of_nonneg_left a2 h0,
      mul_le_mul_of_nonneg_left b2 (by linarith : 0 ≤ 1 - η)]

/-- The conditional `0-1` risk of predicting `sign f` (ties broken towards `+1`). -/
noncomputable def risk01 (η f : ℝ) : ℝ := if 0 ≤ f then 1 - η else η

/-- **Excess `0-1` risk is bounded by excess hinge risk.** -/
theorem excess_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (f : ℝ) :
    risk01 η f - min η (1 - η) ≤ risk hinge η f - (1 - |2 * η - 1|) := by
  have hge := hinge_risk_ge h0 h1 f
  have hmin : min η (1 - η) = (1 - |2 * η - 1|) / 2 := by
    rcases le_total η (1 - η) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [hmin, risk01]
  split_ifs with hf
  · rcases le_total (2 * η - 1) 0 with h | h
    · have := zhang h0 h1 (f := f) (mul_nonpos_of_nonneg_of_nonpos hf h)
      rw [abs_of_nonpos h] at this ⊢
      linarith
    · rw [abs_of_nonneg h] at hge ⊢
      linarith
  · rcases le_total 0 (2 * η - 1) with h | h
    · have := zhang h0 h1 (f := f) (mul_nonpos_of_nonpos_of_nonneg (by linarith) h)
      rw [abs_of_nonneg h] at this ⊢
      linarith
    · rw [abs_of_nonpos h] at hge ⊢
      linarith

/-! ### The exponential loss -/

/-- **The minimal exponential risk is at least `2√(η(1-η))`.** -/
theorem exp_risk_ge {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (f : ℝ) :
    2 * √(η * (1 - η)) ≤ risk (fun f => exp (-f)) η f := by
  rw [risk, neg_neg]
  set a := η * exp (-f)
  set b := (1 - η) * exp f
  have ha : 0 ≤ a := mul_nonneg h0 (exp_pos _).le
  have hb : 0 ≤ b := mul_nonneg (by linarith) (exp_pos _).le
  have hab : a * b = η * (1 - η) := by
    simp only [a, b]
    rw [show η * exp (-f) * ((1 - η) * exp f) = η * (1 - η) * (exp (-f) * exp f) by ring,
      ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [← hab, show 2 * √(a * b) = √(4 * (a * b)) by
    rw [sqrt_mul' _ (mul_nonneg ha hb), show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]]
  calc √(4 * (a * b)) ≤ √((a + b) ^ 2) := sqrt_le_sqrt (by nlinarith [sq_nonneg (a - b)])
    _ = a + b := sqrt_sq (add_nonneg ha hb)

/-- A score of the wrong sign has exponential risk at least `1`. -/
theorem exp_risk_wrong {η : ℝ} {f : ℝ} (hf : f * (2 * η - 1) ≤ 0) :
    1 ≤ risk (fun f => exp (-f)) η f := by
  rw [risk, neg_neg]
  have hc : 2 ≤ exp (-f) + exp f := by
    have := add_one_le_exp f
    have := add_one_le_exp (-f)
    linarith
  have hd : 0 ≤ (2 * η - 1) * (exp (-f) - exp f) := by
    rcases lt_trichotomy f 0 with h | h | h
    · have : exp f ≤ exp (-f) := exp_le_exp.2 (by linarith)
      have : 0 ≤ 2 * η - 1 := by nlinarith
      nlinarith
    · simp [h]
    · have : exp (-f) ≤ exp f := exp_le_exp.2 (by linarith)
      have : 2 * η - 1 ≤ 0 := by nlinarith
      nlinarith
  nlinarith

/-- **The exponential loss is classification-calibrated**: for `η ≠ 1/2` every score of the
wrong sign has risk strictly above the optimal risk bound. -/
theorem exp_calibrated {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (hη : η ≠ 1 / 2) :
    2 * √(η * (1 - η)) < 1 := by
  have h : η * (1 - η) < 1 / 4 := by
    have : 2 * η - 1 ≠ 0 := fun h => hη (by linarith)
    nlinarith [sq_pos_of_ne_zero this]
  have : √(η * (1 - η)) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = √((1 / 2) ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (mul_nonneg h0 (by linarith)) (by linarith)
  linarith

end SurrogateLoss
