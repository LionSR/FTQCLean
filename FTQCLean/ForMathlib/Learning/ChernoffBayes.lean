/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators

/-!
# The Chernoff bound on the Bayes error of hypothesis testing

Test `P` (prior weight `w`) against `Q` (prior `1 - w`) on a finite alphabet. A test `T : α → Bool`
(`true` = "decide `P`") errs with probability
`ChernoffBayes.testErr w P Q T = ∑_{T x} (1 - w) Q x + ∑_{¬T x} w P x`.

* `ChernoffBayes.bayesErr_le_testErr`, `ChernoffBayes.testErr_map`: the least error over all
  tests is the *Bayes error* `∑ₓ min (w P x) ((1 - w) Q x)`, attained by the MAP test.
* `ChernoffBayes.bayesErr_le`: **Chernoff's bound** — for `0 ≤ λ ≤ 1`,
  `bayesErr ≤ w^λ (1 - w)^{1-λ} c(λ)`, `c(λ) = ∑ₓ P(x)^λ Q(x)^{1-λ}` (from
  `min a b ≤ a^λ b^{1-λ}`), and `c(λ) ≤ 1` (`ChernoffBayes.coeff_le_one`, weighted AM–GM).
* `ChernoffBayes.coeff_iid`, `ChernoffBayes.bayesErr_iid_le`: for `n` i.i.d. samples
  `c(λ)` tensorizes, so the Bayes error is at most `w^λ (1 - w)^{1-λ} c(λ)ⁿ`: it decays at
  rate at least the *Chernoff information* `max_λ (-log c(λ))`.

## References

* H. Chernoff, *A measure of asymptotic efficiency for tests of a hypothesis based on the sum
  of observations*, Ann. Math. Statist. 23 (1952), 493–507.
* T. M. Cover, J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley (2006), §11.9.
-/

open Finset Real

namespace ChernoffBayes

variable {α : Type*} [Fintype α]

/-- The error probability of the test `T` (`true` = decide `P`). -/
noncomputable def testErr (w : ℝ) (P Q : α → ℝ) (T : α → Bool) : ℝ :=
  ∑ x, if T x then (1 - w) * Q x else w * P x

/-- The Bayes error `∑ₓ min (w P x) ((1 - w) Q x)`. -/
noncomputable def bayesErr (w : ℝ) (P Q : α → ℝ) : ℝ := ∑ x, min (w * P x) ((1 - w) * Q x)

/-- The maximum a posteriori test. -/
noncomputable def map (w : ℝ) (P Q : α → ℝ) (x : α) : Bool := decide ((1 - w) * Q x ≤ w * P x)

/-- Every test errs at least the Bayes error. -/
theorem bayesErr_le_testErr (w : ℝ) (P Q : α → ℝ) (T : α → Bool) :
    bayesErr w P Q ≤ testErr w P Q T := by
  refine sum_le_sum fun x _ => ?_
  split_ifs
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- The MAP test attains the Bayes error. -/
theorem testErr_map (w : ℝ) (P Q : α → ℝ) : testErr w P Q (map w P Q) = bayesErr w P Q := by
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (1 - w) * Q x ≤ w * P x
  · simp [map, h]
  · simp only [map, h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact (min_eq_left (not_le.1 h).le).symm

/-- `min a b ≤ a^λ b^{1-λ}`. -/
theorem min_le_rpow {a b l : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    min a b ≤ a ^ l * b ^ (1 - l) := by
  have hl : l + (1 - l) ≠ 0 := by rw [add_sub_cancel]; exact one_ne_zero
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab]
    calc a = a ^ l * a ^ (1 - l) := by rw [← rpow_add' ha hl, add_sub_cancel, rpow_one]
      _ ≤ a ^ l * b ^ (1 - l) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow ha hab (by linarith)) (rpow_nonneg ha l)
  · rw [min_eq_right hab]
    calc b = b ^ l * b ^ (1 - l) := by rw [← rpow_add' hb hl, add_sub_cancel, rpow_one]
      _ ≤ a ^ l * b ^ (1 - l) :=
        mul_le_mul_of_nonneg_right (rpow_le_rpow hb hab h0) (rpow_nonneg hb _)

/-- The Chernoff coefficient `c(λ) = ∑ₓ P(x)^λ Q(x)^{1-λ}`. -/
noncomputable def coeff (l : ℝ) (P Q : α → ℝ) : ℝ := ∑ x, P x ^ l * Q x ^ (1 - l)

/-- **Chernoff's bound on the Bayes error.** -/
theorem bayesErr_le {w l : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (h0 : 0 ≤ l) (h1 : l ≤ 1)
    {P Q : α → ℝ} (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) :
    bayesErr w P Q ≤ w ^ l * (1 - w) ^ (1 - l) * coeff l P Q := by
  rw [coeff, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hw' : 0 ≤ 1 - w := by linarith
  calc min (w * P x) ((1 - w) * Q x)
      ≤ (w * P x) ^ l * ((1 - w) * Q x) ^ (1 - l) :=
        min_le_rpow (mul_nonneg hw0 (hP x)) (mul_nonneg hw' (hQ x)) h0 h1
    _ = w ^ l * (1 - w) ^ (1 - l) * (P x ^ l * Q x ^ (1 - l)) := by
        rw [mul_rpow hw0 (hP x), mul_rpow hw' (hQ x)]
        ring

/-- `c(λ) ≤ 1` for probability distributions. -/
theorem coeff_le_one {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) {P Q : α → ℝ} (hP : ∀ x, 0 ≤ P x)
    (hQ : ∀ x, 0 ≤ Q x) (hP1 : ∑ x, P x = 1) (hQ1 : ∑ x, Q x = 1) : coeff l P Q ≤ 1 := by
  calc coeff l P Q ≤ ∑ x, (l * P x + (1 - l) * Q x) :=
        sum_le_sum fun x _ => geom_mean_le_arith_mean2_weighted h0 (by linarith) (hP x) (hQ x)
          (by ring)
    _ = 1 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, hP1, hQ1]; ring

/-- The `n`-fold product distribution. -/
def iid (P : α → ℝ) (n : ℕ) (x : Fin n → α) : ℝ := ∏ i, P (x i)

omit [Fintype α] in
theorem iid_nonneg {P : α → ℝ} (hP : ∀ x, 0 ≤ P x) (n : ℕ) (x : Fin n → α) : 0 ≤ iid P n x :=
  prod_nonneg fun _ _ => hP _

/-- **Tensorization**: `c(λ)` of the `n`-fold products is `c(λ)ⁿ`. -/
theorem coeff_iid {P Q : α → ℝ} (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) (l : ℝ) (n : ℕ) :
    coeff l (iid P n) (iid Q n) = coeff l P Q ^ n := by
  have h : ∀ x : Fin n → α, iid P n x ^ l * iid Q n x ^ (1 - l) =
      ∏ i, (P (x i) ^ l * Q (x i) ^ (1 - l)) := by
    intro x
    rw [iid, iid, ← Real.finsetProd_rpow _ _ (fun _ _ => hP _),
      ← Real.finsetProd_rpow _ _ (fun _ _ => hQ _), ← prod_mul_distrib]
  simp only [coeff, h]
  rw [← Fintype.prod_sum (fun (_ : Fin n) a => P a ^ l * Q a ^ (1 - l))]
  simp

/-- **The Bayes error with `n` i.i.d. samples decays exponentially**:
`bayesErr ≤ w^λ (1 - w)^{1-λ} c(λ)ⁿ`. -/
theorem bayesErr_iid_le {w l : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (h0 : 0 ≤ l) (h1 : l ≤ 1)
    {P Q : α → ℝ} (hP : ∀ x, 0 ≤ P x) (hQ : ∀ x, 0 ≤ Q x) (n : ℕ) :
    bayesErr w (iid P n) (iid Q n) ≤ w ^ l * (1 - w) ^ (1 - l) * coeff l P Q ^ n := by
  rw [← coeff_iid hP hQ]
  exact bayesErr_le hw0 hw1 h0 h1 (iid_nonneg hP n) (iid_nonneg hQ n)

end ChernoffBayes
