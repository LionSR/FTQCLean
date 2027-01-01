/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Analysis.CouplingDecay

/-!
# Exponential bounds for additive costs of independent letters

A finite sum version of the upper Chernoff bound, valid also for
letters of probability zero. The second form bounds the mean of any
function bounded by one, given a sharper bound on the low-cost set.
-/

open Finset Real

namespace ProductCoupling

noncomputable section

variable {A : Type*} [Fintype A] {μ : A → ℝ} {R : ℝ} {c : A → ℝ}

def independent (hμ : ∀ a, 0 ≤ μ a) (ht : ∑ a, μ a = 1) : Joint μ where
  mass a b := μ a * μ b
  nonneg a b := mul_nonneg (hμ a) (hμ b)
  left a := by rw [← mul_sum,ht,mul_one]
  right b := by rw [← sum_mul,ht,one_mul]
  total := ht

/-- Exponential tilt for a finite alphabet. -/
theorem iid_tilt (hμ : ∀ a, 0 ≤ μ a) (ht : ∑ a, μ a = 1)
    (hr : ∑ a, μ a * c a < R) :
    ∃ s b : ℝ, 0 < s ∧ 0 < b ∧ ∑ a, μ a * exp (s * (c a - R)) ≤ exp (-b) := by
  let J := independent hμ ht
  have h : ∑ a, ∑ b, J.mass a b * c a < R := by simp only [← sum_mul,J.left,hr]
  obtain ⟨s,w,b,hs,_,hw,_,hb,he⟩ := parameters J (fun a _ => c a) h
  refine ⟨s,b,hs,hb,?_⟩
  have hj (a : A) : ∑ b, mix J (1-w) a b = μ a := by
    unfold mix
    rw [sum_add_distrib,← mul_sum,← mul_sum,ht,J.left]
    ring
  simpa only [moment,← sum_mul,hj] using
    he (1-w) ⟨by linarith,le_rfl⟩

theorem iid_exp_sum (n : ℕ) (s : ℝ) (c : A → ℝ) (μ : A → ℝ) (R : ℝ) :
    ∑ x : Fin n → A, DiscreteEntropy.iid μ x * exp (s * (∑ i, c (x i) - n * R)) =
      (∑ a, μ a * exp (s * (c a - R))) ^ n := by
  have h := Fintype.prod_sum (fun _ : Fin n => fun a => μ a * exp (s * (c a - R)))
  simpa only [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,← Real.exp_sum,
    ← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,DiscreteEntropy.iid] using h.symm

/-- A strict gap above the one-letter mean yields an exponential
upper bound for the total mass of strings meeting the threshold. -/
theorem iid_tail (hμ : ∀ a, 0 ≤ μ a) (ht : ∑ a, μ a = 1)
    (hr : ∑ a, μ a * c a < R) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, ∑ x : Fin n → A,
      (if n * R ≤ ∑ i, c (x i) then DiscreteEntropy.iid μ x else 0) ≤ exp (-(b * n)) := by
  obtain ⟨s,b,hs,hb,h⟩ := iid_tilt hμ ht hr
  refine ⟨b,hb,fun n => ?_⟩
  calc
    _ ≤ ∑ x : Fin n → A, DiscreteEntropy.iid μ x * exp (s * (∑ i, c (x i) - n * R)) := by
      refine sum_le_sum fun x _ => ?_
      have hw : 0 ≤ DiscreteEntropy.iid μ x := prod_nonneg fun _ _ => hμ _
      split
      · rename_i hh
        exact le_mul_of_one_le_right hw
          (Real.one_le_exp_iff.mpr (mul_nonneg hs.le (sub_nonneg.mpr hh)))
      · positivity
    _ ≤ exp (-b) ^ n := by
      rw [iid_exp_sum]
      exact pow_le_pow_left₀
        (sum_nonneg fun _ _ => mul_nonneg (hμ _) (exp_pos _).le) h _
    _ = _ := by rw [← Real.exp_natCast_mul,mul_neg,mul_comm]

/-- Control the expectation by bounding a lower level set. -/
theorem iid_mean_le (hμ : ∀ a, 0 ≤ μ a) (ht : ∑ a, μ a = 1)
    (hr : ∑ a, μ a * c a < R) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (f : (Fin n → A) → ℝ) (B : ℝ), 0 ≤ B →
      (∀ x, f x ≤ 1) → (∀ x, ∑ i, c (x i) ≤ n * R → f x ≤ B) →
      ∑ x, DiscreteEntropy.iid μ x * f x ≤ B + exp (-(b * n)) := by
  obtain ⟨b,hb,h⟩ := iid_tail hμ ht hr
  refine ⟨b,hb,?_⟩
  intro n f B hB h1 h2
  calc
    _ ≤ ∑ x : Fin n → A, (DiscreteEntropy.iid μ x * B +
        if n * R ≤ ∑ i, c (x i) then DiscreteEntropy.iid μ x else 0) := by
      refine sum_le_sum fun x _ => ?_
      have hw : 0 ≤ DiscreteEntropy.iid μ x := prod_nonneg fun _ _ => hμ _
      split
      · exact (mul_le_of_le_one_right hw (h1 x)).trans
          (le_add_of_nonneg_left (mul_nonneg hw hB))
      · rename_i hn
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left (h2 x (le_of_not_ge hn)) hw
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,DiscreteEntropy.sum_iid ht,one_mul]
      exact add_le_add_right (h n) B

end

end ProductCoupling
