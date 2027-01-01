/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Comparing exponential moments by positive association

Let f and g − f both be increasing functions of independent flags.
Their exponentials at any common parameter are positively correlated.
Jensen's inequality on the second factor then compares the centered
exponential moments of f and g, in both tails.
-/

open Finset Real

namespace BernoulliLaplace

variable {β : Type*} [Fintype β] [DecidableEq β] {p : β → ℝ}

private theorem modular (p : β → ℝ) (A C : Finset β) :
    faultWeight p A * faultWeight p C =
      faultWeight p (A ∩ C) * faultWeight p (A ∪ C) := by
  unfold faultWeight
  rw [compl_inter, compl_union, mul_mul_mul_comm, mul_mul_mul_comm (∏ j ∈ A ∩ C, p j),
    mul_comm (∏ j ∈ A ∩ C, p j), prod_union_inter, prod_union_inter]

/-- Under product flags, two increasing events are positively correlated. -/
theorem prob_inter_ge (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (P Q : Finset β → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : Monotone P) (hQ : Monotone Q) :
    (∑ A with P A, faultWeight p A) * (∑ A with Q A, faultWeight p A) ≤
      ∑ A with P A ∧ Q A, faultWeight p A := by
  let F (A : Finset β) := if P A then (1 : ℝ) else 0
  let G (A : Finset β) := if Q A then (1 : ℝ) else 0
  have hm (R : Finset β → Prop) [DecidablePred R] (hR : Monotone R) :
      Monotone fun A => if R A then (1 : ℝ) else 0 := by
    intro A C h
    by_cases ha : R A
    · simp [ha, hR h ha]
    simp [ha]
    split <;> norm_num
  have h := fkg F G (faultWeight p) (faultWeight_nonneg hp hp')
    (fun _ => by unfold F; split <;> norm_num) (fun _ => by unfold G; split <;> norm_num)
    (hm P hP) (hm Q hQ) (fun A C => (modular p A C).le)
  have he (A) : F A * G A = if P A ∧ Q A then (1 : ℝ) else 0 := by
    by_cases ha : P A <;> simp [ha, F, G]
  simp only [he, sum_faultWeight, one_mul, F, G, mul_ite, mul_one, mul_zero,
    ← sum_filter] at h
  exact h

/-- Harris's inequality for exponentials of two increasing observables,
including negative parameters. -/
theorem exp_assoc_le (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    {f g : Finset β → ℝ} (hf : Monotone f) (hg : Monotone g) (t : ℝ) :
    (∑ A, faultWeight p A * exp (t * f A)) * (∑ A, faultWeight p A * exp (t * g A)) ≤
      ∑ A, faultWeight p A * exp (t * (f A + g A)) := by
  let F A := exp (t * f A)
  let G A := exp (t * g A)
  have h : (∑ A, faultWeight p A * F A) * (∑ A, faultWeight p A * G A) ≤
      (∑ A, faultWeight p A) * ∑ A, faultWeight p A * (F A * G A) := by
    rcases le_total 0 t with ht | ht
    · exact fkg F G (faultWeight p) (faultWeight_nonneg hp hp')
        (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
        (fun _ _ h => exp_le_exp.2 (mul_le_mul_of_nonneg_left (hf h) ht))
        (fun _ _ h => exp_le_exp.2 (mul_le_mul_of_nonneg_left (hg h) ht))
        (fun A C => (modular p A C).le)
    · exact fkg (α := (Finset β)ᵒᵈ) F G (faultWeight p) (faultWeight_nonneg hp hp')
        (fun _ => (exp_pos _).le) (fun _ => (exp_pos _).le)
        (fun _ _ h => exp_le_exp.2 (mul_le_mul_of_nonpos_left (hf h) ht))
        (fun _ _ h => exp_le_exp.2 (mul_le_mul_of_nonpos_left (hg h) ht))
        (fun A C => ((modular p A C).trans (mul_comm _ _)).le)
  simpa only [sum_faultWeight, one_mul, mul_add, exp_add, F, G] using h

/-- If g increases at least as fast as f, its centered exponential
moment is larger, independently of the sign of t. -/
theorem centered_le (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    {f g : Finset β → ℝ} (hf : Monotone f) (hg : Monotone (fun A => g A - f A)) (t : ℝ) :
    ∑ A, faultWeight p A * exp (t * f A) ≤
      exp (t * ((∑ A, faultWeight p A * f A) - ∑ A, faultWeight p A * g A)) *
        ∑ A, faultWeight p A * exp (t * g A) := by
  have h := exp_assoc_le hp hp' hf hg t
  simp only [add_sub_cancel] at h
  have hj := convexOn_exp.map_sum_le (p := fun A => t * (g A - f A))
    (fun A _ => faultWeight_nonneg hp hp' A) (sum_faultWeight p)
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, mul_left_comm (faultWeight p _) t, ← mul_sum] at hj
  have h₀ := mul_le_mul_of_nonneg_left hj
    (sum_nonneg (s := univ) fun A _ =>
      mul_nonneg (faultWeight_nonneg hp hp' A) (exp_pos (t * f A)).le)
  rw [show (∑ A, faultWeight p A * f A) - ∑ A, faultWeight p A * g A =
      -(∑ A, faultWeight p A * (g A - f A)) by simp [mul_sub, sum_sub_distrib],
    mul_neg, exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _)]
  exact h₀.trans h

end BernoulliLaplace
