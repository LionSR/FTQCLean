/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error and growth of the label in a reversible memory

A finite experiment has a state, a random outcome at each step, and an event
to be avoided. Its probability of at least one such event in b steps is
estimated by a moment of a nonnegative function of the state. Only states
below the specified cutoff have to satisfy the one-step estimates.
-/

namespace Reliability.Storage

open Finset

/-- A transition with a recorded outcome and a bad event. -/
structure Trial (I Y : Type*) [Fintype Y] where
  law : I → Y → ℝ
  nonneg : ∀ i y, 0 ≤ law i y
  total : ∀ i, ∑ y, law i y = 1
  next : I → Y → I
  bad : I → Y → Bool

namespace Trial

variable {I Y : Type*} [Fintype Y] (T : Trial I Y)

/-- Probability of at least one bad event in the next b trials. -/
noncomputable def risk : ℕ → I → ℝ
  | 0, _ => 0
  | b + 1, i => ∑ y, T.law i y * (if T.bad i y then 1 else risk b (T.next i y))

theorem risk_le_one (b : ℕ) (i : I) : T.risk b i ≤ 1 := by
  induction b generalizing i with
  | zero => simp [risk]
  | succ b ih =>
    rw [risk]
    refine le_trans (sum_le_sum (s := univ) (g := T.law i) fun y _ ↦ ?_) (T.total i).le
    apply mul_le_of_le_one_right (T.nonneg i y)
    split
    · exact le_rfl
    · exact ih _

/-- The probability of a bad outcome in the next trial. -/
noncomputable def error (i : I) : ℝ :=
  ∑ y, T.law i y * (if T.bad i y then 1 else 0)

private theorem risk_succ_le {b : ℕ} {u : I → ℝ} (hu : ∀ i, T.risk b i ≤ u i)
    (hu0 : ∀ i, 0 ≤ u i) (i : I) :
    T.risk (b + 1) i ≤ T.error i + ∑ y, T.law i y * u (T.next i y) := by
  rw [risk, error, ← sum_add_distrib]
  refine sum_le_sum fun y _ ↦ ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (T.nonneg i y)
  split
  · exact le_add_of_nonneg_right (hu0 _)
  · rw [zero_add]
    exact hu _

/-- If the moment has multiplicative cost h and additive allowance r, the error is
at most the sum of b one-step costs and the final moment bound divided by B.
Above B the argument uses only the trivial upper bound of one. -/
theorem risk_le (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) {B h r δ : ℝ}
    (hB : 0 < B) (hh : 1 ≤ h) (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (he : ∀ i, m i ≤ B → T.error i ≤ δ)
    (hg : ∀ i, m i ≤ B → (∑ y, T.law i y * m (T.next i y)) ≤ h * (m i + r))
    (b : ℕ) (i : I) :
    T.risk b i ≤ b * δ + (m i + b * r) * h ^ b / B := by
  have hh0 : 0 ≤ h := zero_le_one.trans hh
  induction b generalizing i with
  | zero =>
    simp only [risk, Nat.cast_zero, zero_mul, add_zero, zero_add, pow_zero, mul_one]
    exact div_nonneg (hm i) hB.le
  | succ b ih =>
    by_cases hi : m i ≤ B
    · have hp (j : I) : 0 ≤ b * δ + (m j + b * r) * h ^ b / B := by
        have := hm j
        positivity
      refine (T.risk_succ_le ih hp i).trans ?_
      let G := ∑ y, T.law i y * m (T.next i y)
      have hdistr :
          (∑ y, T.law i y * (b * δ + (m (T.next i y) + b * r) * h ^ b / B)) =
          b * δ + (G + b * r) * h ^ b / B := by
        simp_rw [mul_add, ← mul_div_assoc, ← mul_assoc, mul_add]
        simp only [div_eq_mul_inv, sum_add_distrib, ← sum_mul, T.total, one_mul, G]
      rw [hdistr, Nat.cast_succ, pow_succ]
      have haux : G + b * r ≤ (m i + ((b : ℝ) + 1) * r) * h := by
        have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ (b : ℝ) * r by positivity)
        have h2 : G ≤ h * (m i + r) := hg i hi
        linarith
      have h2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right haux (pow_nonneg hh0 b)) hB.le
      rw [mul_assoc, mul_comm h (h ^ b)] at h2
      linarith only [h2, he i hi]
    · refine (T.risk_le_one _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      rw [le_div_iff₀ hB, one_mul]
      have hb : B ≤ m i + (↑(b+1 : ℕ) : ℝ) * r :=
        (le_of_not_ge hi).trans (le_add_of_nonneg_right (by positivity))
      exact hb.trans (le_mul_of_one_le_right (hB.le.trans hb) (one_le_pow₀ hh))

end Trial

end Reliability.Storage
