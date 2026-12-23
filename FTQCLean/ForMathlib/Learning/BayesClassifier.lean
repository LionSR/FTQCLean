/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Bayes classifier and the Cover–Hart inequality

Binary classification on a finite feature space `X`: features have marginal `p` and the label
is `1` with conditional probability `η x`. A classifier `h : X → Bool` errs with probability
`risk h = ∑ₓ p x · (if h x then 1 - η x else η x)`.

* `BayesClassifier.risk_bayes`, `BayesClassifier.bayes_optimal`: the **Bayes classifier**
  `h*(x) = [η x ≥ 1/2]` has the least risk, the **Bayes risk** `R* = ∑ₓ p x · min(η x, 1 - η x)`.
* `BayesClassifier.excess_risk`: `risk h - R* = ∑_{h x ≠ h* x} p x · |2 η x - 1|`.
* `BayesClassifier.cover_hart` (Cover–Hart 1967): the asymptotic risk of the nearest-neighbour
  rule, `R_NN = ∑ₓ p x · 2 η x (1 - η x)` (the test label and the label of a neighbour at the
  same point are independent), satisfies `R* ≤ R_NN ≤ 2 R* (1 - R*)`: one nearest neighbour
  carries at least half the classification information.

## References

* T. M. Cover and P. E. Hart, *Nearest neighbor pattern classification*, IEEE Trans. Inform.
  Theory 13 (1967).
* L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, §2, §5.
-/

open Finset

namespace BayesClassifier

variable {X : Type*} [Fintype X] (p η : X → ℝ)

/-- Misclassification probability of `h`. -/
def risk (h : X → Bool) : ℝ := ∑ x, p x * (if h x then 1 - η x else η x)

/-- The Bayes classifier. -/
noncomputable def bayes (x : X) : Bool := decide (1 - η x ≤ η x)

/-- The Bayes risk. -/
noncomputable def bayesRisk : ℝ := ∑ x, p x * min (η x) (1 - η x)

/-- Asymptotic risk of the nearest-neighbour rule. -/
def nnRisk : ℝ := ∑ x, p x * (2 * η x * (1 - η x))

variable {p η}

theorem risk_bayes : risk p η (bayes η) = bayesRisk p η := by
  refine sum_congr rfl fun x _ => ?_
  by_cases h : 1 - η x ≤ η x
  · simp [bayes, h]
  · simp [bayes, h, min_eq_left (not_le.1 h).le]

/-- **The Bayes classifier is optimal.** -/
theorem bayes_optimal (hp : ∀ x, 0 ≤ p x) (h : X → Bool) : bayesRisk p η ≤ risk p η h :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _) (hp x)

/-- **Excess risk.** -/
theorem excess_risk (h : X → Bool) :
    risk p η h - bayesRisk p η =
      ∑ x ∈ univ.filter (fun x => h x ≠ bayes η x), p x * |2 * η x - 1| := by
  rw [← risk_bayes, risk, risk, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hb : 1 - η x ≤ η x
  · have : |2 * η x - 1| = 2 * η x - 1 := abs_of_nonneg (by linarith)
    cases hx : h x
    · simp only [bayes, hb, this]
      simp; ring
    · simp [bayes, hb]
  · have : |2 * η x - 1| = 1 - 2 * η x := by rw [abs_of_neg (by linarith)]; ring
    cases hx : h x
    · simp [bayes, hb]
    · simp only [bayes, hb, this]
      simp; ring

/-- **Cover–Hart inequality.** -/
theorem cover_hart (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) :
    bayesRisk p η ≤ nnRisk p η ∧ nnRisk p η ≤ 2 * bayesRisk p η * (1 - bayesRisk p η) := by
  set m : X → ℝ := fun x => min (η x) (1 - η x)
  have hm : ∀ x, η x * (1 - η x) = m x * (1 - m x) := fun x => by
    simp only [m]
    rcases le_total (η x) (1 - η x) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; ring
  have hm2 : ∀ x, 0 ≤ m x ∧ m x ≤ 1 / 2 := fun x => by
    simp only [m]
    refine ⟨le_min (hη x).1 (by linarith [(hη x).2]), ?_⟩
    rcases le_total (η x) (1 - η x) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hnn : nnRisk p η = 2 * bayesRisk p η - 2 * ∑ x, p x * m x ^ 2 := by
    simp only [nnRisk, bayesRisk, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc 2, hm x]; simp only [m]; ring
  refine ⟨?_, ?_⟩
  · rw [hnn]
    have : ∑ x, p x * m x ^ 2 ≤ ∑ x, p x * m x / 2 := sum_le_sum fun x _ => by
      have h2 := hm2 x
      have := mul_nonneg (hp x) (mul_nonneg h2.1 (sub_nonneg.2 h2.2))
      nlinarith
    have e : ∑ x, p x * m x / 2 = bayesRisk p η / 2 := by rw [← sum_div]; rfl
    linarith
  · rw [hnn]
    set R := bayesRisk p η
    have hR : R = ∑ x, p x * m x := rfl
    have hvar : 0 ≤ ∑ x, p x * (m x - R) ^ 2 :=
      sum_nonneg fun x _ => mul_nonneg (hp x) (sq_nonneg _)
    have e : ∑ x, p x * (m x - R) ^ 2 = ∑ x, p x * m x ^ 2 - R ^ 2 := by
      have : ∑ x, p x * (m x - R) ^ 2 =
          ∑ x, p x * m x ^ 2 - 2 * R * ∑ x, p x * m x + R ^ 2 * ∑ x, p x := by
        simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by ring
      rw [this, ← hR, hp1]; ring
    nlinarith

end BayesClassifier
