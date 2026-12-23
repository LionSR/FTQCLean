/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Rounding error of Horner's rule

A polynomial `p(x) = a₀ + a₁ x + ⋯ + aₙ xⁿ` is given by its coefficient list `[a₀, …, aₙ]`.
Horner's rule evaluates it as `a₀ + x (a₁ + x (a₂ + ⋯))`.  In floating point every
multiplication and addition commits a relative error of at most `u`:

`q̂ = (q̂' · x · (1 + ε) + a)(1 + δ)`,  `|ε|, |δ| ≤ u`.

**Theorem** (`error_le`, Higham, *Accuracy and Stability of Numerical Algorithms*, §5.1).

`|p̂(x) - p(x)| ≤ ((1 + u)^{2n} - 1) · ∑ᵢ |aᵢ| |x|ⁱ`.

Relative to `|p(x)|`, the error is therefore governed by the condition number
`∑ |aᵢ||x|ⁱ / |p(x)|`.  This is large near roots of `p`.
-/

namespace HornerError

/-- Exact evaluation by Horner's rule. -/
def eval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: as, x => a + x * eval as x

/-- Horner's rule in floating point; the rounding errors at a step are indexed by the number of
remaining coefficients. -/
def comp (ε δ : ℕ → ℝ) : List ℝ → ℝ → ℝ
  | [], _ => 0
  | [a], _ => a
  | a :: b :: cs, x => (comp ε δ (b :: cs) x * x * (1 + ε cs.length) + a) * (1 + δ cs.length)

/-- `∑ |aᵢ| |x|ⁱ`. -/
def absEval : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: as, x => |a| + |x| * absEval as x

lemma absEval_nonneg : ∀ (l : List ℝ) (x : ℝ), 0 ≤ absEval l x
  | [], _ => le_rfl
  | a :: as, x => add_nonneg (abs_nonneg a) (mul_nonneg (abs_nonneg x) (absEval_nonneg as x))

lemma abs_eval_le : ∀ (l : List ℝ) (x : ℝ), |eval l x| ≤ absEval l x
  | [], _ => by simp [eval, absEval]
  | a :: as, x => by
    simp only [eval, absEval]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_eval_le as x) (abs_nonneg x)

/-- **Rounding error of Horner's rule.** -/
theorem error_le {u : ℝ} (hu : 0 ≤ u) (ε δ : ℕ → ℝ) (hε : ∀ k, |ε k| ≤ u) (hδ : ∀ k, |δ k| ≤ u)
    (x : ℝ) : ∀ l : List ℝ,
      |comp ε δ l x - eval l x| ≤ ((1 + u) ^ (2 * (l.length - 1)) - 1) * absEval l x
  | [] => by simp [comp, eval, absEval]
  | [a] => by simp [comp, eval, absEval]
  | a :: b :: cs => by
    have ih := error_le hu ε δ hε hδ x (b :: cs)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    set q := comp ε δ (b :: cs) x
    set p := eval (b :: cs) x
    set P := absEval (b :: cs) x
    set e := ε cs.length
    set d := δ cs.length
    set G := (1 + u) ^ (2 * cs.length)
    have hP : 0 ≤ P := absEval_nonneg _ _
    have hp : |p| ≤ P := abs_eval_le _ _
    have hG : 1 ≤ G := one_le_pow₀ (by linarith)
    have he : |1 + e| ≤ 1 + u := by rw [abs_le]; constructor <;> linarith [abs_le.1 (hε cs.length)]
    have hd : |1 + d| ≤ 1 + u := by rw [abs_le]; constructor <;> linarith [abs_le.1 (hδ cs.length)]
    have hed : |(1 + e) * (1 + d) - 1| ≤ (1 + u) ^ 2 - 1 := by
      have h1 := abs_le.1 (hε cs.length)
      have h2 := abs_le.1 (hδ cs.length)
      rw [abs_le]; constructor <;> nlinarith [abs_nonneg e, abs_nonneg d]
    have hexp : (1 + u) ^ (2 * (cs.length + 1)) = (1 + u) ^ 2 * G := by
      rw [show 2 * (cs.length + 1) = 2 + 2 * cs.length by ring, pow_add]
    have hdecomp : comp ε δ (a :: b :: cs) x - eval (a :: b :: cs) x =
        x * ((q - p) * ((1 + e) * (1 + d)) + p * ((1 + e) * (1 + d) - 1)) + a * d := by
      simp only [comp, eval, q, p, e, d]; ring
    rw [hdecomp, hexp]
    simp only [absEval]
    have hu2 : u ≤ (1 + u) ^ 2 * G - 1 := by nlinarith
    calc |x * ((q - p) * ((1 + e) * (1 + d)) + p * ((1 + e) * (1 + d) - 1)) + a * d|
        ≤ |x| * (|q - p| * (1 + u) ^ 2 + |p| * ((1 + u) ^ 2 - 1)) + |a| * u := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_))
              (abs_nonneg x)
            · rw [abs_mul, abs_mul, sq]
              exact mul_le_mul_of_nonneg_left (mul_le_mul he hd (abs_nonneg _) (by linarith))
                (abs_nonneg _)
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hed (abs_nonneg _)
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hδ _) (abs_nonneg _)
      _ ≤ |x| * ((G - 1) * P * (1 + u) ^ 2 + P * ((1 + u) ^ 2 - 1)) + |a| * u := by
          gcongr
          nlinarith
      _ = |x| * P * ((1 + u) ^ 2 * G - 1) + |a| * u := by ring
      _ ≤ ((1 + u) ^ 2 * G - 1) * (|a| + |x| * P) := by
          nlinarith [abs_nonneg a, abs_nonneg x, mul_nonneg (abs_nonneg x) hP]

end HornerError
