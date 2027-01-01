/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Phase.Law

/-!
# Rényi tests of a phase word

A tangent inequality suffices for the classical Rényi testing bound
(data processing followed by dropping the rejection term). We work with
the log moment directly so all real orders greater than one, including
laws with zero probabilities, use a common product formula.
-/

open Finset Real

namespace KrausFamily

variable {A : Type} [Fintype A] [DecidableEq A] {d η t : ℝ}

private theorem tangent {p q z : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (ht : 0 ≤ t)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    (1 + t) * (p * z) ≤ p * exp (t * log (p / q)) + t * q * z := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [zero_mul, mul_zero, zero_add]
    positivity
  have hl := log_le_sub_one_of_pos (div_pos hq hp)
  rw [← inv_div, log_inv, inv_div] at hl
  have ha := add_one_le_exp (t * log (p / q))
  have he : p * (q / p) = q := mul_div_cancel₀ q hp.ne'
  have h : (1 + t) * p ≤ p * exp (t * log (p / q)) + t * q := by
    linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hp.le ht),
      mul_le_mul_of_nonneg_left ha hp.le, congrArg (t * ·) he]
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h hz).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_of_le_one_right (by positivity) hz') le_rfl

/-- The classical test bound of order `1 + t` for an arbitrary law `p`.
The reference mass `B` need only bound `d` times the total acceptance. -/
theorem HasTestBudget.renyi {I : Type} [Fintype I] {B : ℝ} {g : I → ℝ}
    (h : HasTestBudget d B g) (hd : 0 < d) (hB : 0 < B)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : 0 ≤ t)
    (hη : 0 < η) (hs : η ≤ ∑ x, p x * g x) :
    exp (t * log d + (1 + t) * log η) ≤ ∑ x, p x * exp (t * log (B * p x)) := by
  let q := d * η / B
  have hq : 0 < q := by unfold q; positivity
  have ha := sum_le_sum (s := univ) (fun i _ =>
    tangent (hp i) hq ht (h.nonneg i) (h.le_one i))
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at ha
  have hb : q * ∑ i, g i ≤ η := by
    unfold q
    rw [div_mul_eq_mul_div, div_le_iff₀ hB, mul_comm d, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.budget hη.le
  have hc : η ≤ ∑ i, p i * exp (t * log (p i / q)) := by
    linarith only [ha, mul_le_mul_of_nonneg_left hb ht, mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 1 + t by positivity)]
  rw [show t * log d + (1 + t) * log η = log η + t * log (d * η) by
    rw [log_mul hd.ne' hη.ne']
    ring, exp_add, exp_log hη]
  refine (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans_eq ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rcases (hp i).eq_or_lt with he | hi
  · simp [← he]
  rw [mul_assoc, ← exp_add, ← mul_add, ← log_mul (div_pos hi hq).ne' (mul_pos hd hη).ne',
    show p i / q * (d * η) = B * p i by unfold q; field_simp]

/-- Log moment of the information density for a single phase flip with
probability `p`, relative to a fair bit. -/
noncomputable def phaseMoment (p t : ℝ) : ℝ :=
  log ((1 - p) * exp (t * log (2 * (1 - p))) + p * exp (t * log (2 * p)))

/-- Product-law Rényi converse at any order `1 + t`. At `t = 1` it
reduces to the uncentered collision bound. -/
theorem HasTestBudget.phase_renyi {g : (A → F2) → ℝ}
    (h : HasTestBudget d (2 ^ Fintype.card A) g) (hd : 0 < d)
    (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, p i ≤ 1) (ht : 0 ≤ t)
    (hη : 0 < η) (hs : η ≤ ∑ x, phaseLaw p x * g x) :
    t * log d + (1 + t) * log η ≤ ∑ i, phaseMoment (p i) t := by
  let w := fun i (b : F2) => if b = 0 then 1 - p i else p i
  let m := fun i b => w i b * exp (t * log (2 * w i b))
  have hi (i : A) : 0 < ∑ b, m i b := by
    rw [show (∑ b, m i b) = m i 0 + m i 1 from Fin.sum_univ_two _]
    simp only [m, w, ↓reduceIte, one_ne_zero]
    rcases (hp i).eq_or_lt with h0 | h0
    · rw [← h0]
      norm_num
      positivity
    have h1 := sub_nonneg.mpr (hq i)
    positivity
  have he (i : A) : phaseMoment (p i) t = log (∑ b, m i b) := by
    rw [show (∑ b, m i b) = m i 0 + m i 1 from Fin.sum_univ_two _]
    simp only [m, w, phaseMoment, ↓reduceIte, one_ne_zero]
  apply exp_le_exp.mp
  simp_rw [he, exp_sum, exp_log (hi _)]
  rw [Fintype.prod_sum]
  refine (h.renyi hd (by positivity) _ (phaseLaw_nonneg hp hq) ht hη hs).trans_eq ?_
  refine sum_congr rfl fun x _ => ?_
  change (∏ i, w i (x i)) * exp (t * log (2 ^ Fintype.card A * ∏ i, w i (x i))) =
    ∏ i, w i (x i) * exp (t * log (2 * w i (x i)))
  rw [prod_mul_distrib]
  by_cases hx : ∏ i, w i (x i) = 0
  · simp [hx]
  have hn (i : A) (_ : i ∈ univ) : 2 * w i (x i) ≠ 0 :=
    mul_ne_zero two_ne_zero ((prod_ne_zero_iff.mp hx) i (mem_univ i))
  rw [← card_univ, ← prod_const, ← prod_mul_distrib, log_prod hn, Finset.mul_sum, exp_sum]

end KrausFamily
