/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.BernoulliLaplace
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-!
# Finner's inequality for independent Bernoulli triggers

This is the finite Bernoulli case of Finner's inequality, in logarithmic
coordinates. Each input is read by a specified set of outputs. Nonnegative
weights on the outputs must sum to at most one on each such set. Averaging
one input at a time reduces the result to convexity of the exponential.

Source: Pelekis, Ramon and Wang, arXiv:1511.07204, Theorem 2.1 (Finner).
-/

open Finset Real

namespace BernoulliLaplace

variable {ι β : Type*} [Fintype ι] {d : ι → ℝ}

private theorem exp_weighted_le (hd : ∀ i, 0 ≤ d i) (s : Finset ι) (hs : ∑ i ∈ s, d i ≤ 1)
    (u : ι → ℝ) (hu : ∀ i ∉ s, u i = 0) :
    exp (∑ i, d i * u i) ≤ 1 + ∑ i, d i * (exp (u i) - 1) := by
  have hsum : ∑ i ∈ s, d i * u i = ∑ i, d i * u i :=
    sum_subset (subset_univ _) fun i _ hi => by rw [hu i hi, mul_zero]
  have hsum' : ∑ i ∈ s, d i * (exp (u i) - 1) = ∑ i, d i * (exp (u i) - 1) :=
    sum_subset (subset_univ _) fun i _ hi => by simp [hu i hi]
  rw [← hsum, ← hsum']
  have h := convexOn_exp.map_add_sum_le (p := u)
    (fun i _ => hd i) (sub_add_cancel 1 (∑ i ∈ s, d i)) (fun _ _ => Set.mem_univ _)
    (sub_nonneg.2 hs) (Set.mem_univ (0 : ℝ))
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  simp only [mul_sub, mul_one, sum_sub_distrib]
  linarith only [h]

private noncomputable def mix (p x y : ℝ) := log (p * exp x + (1 - p) * exp y)

private theorem exp_mix {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : ℝ) :
    exp (mix p x y) = p * exp x + (1 - p) * exp y := by
  apply exp_log
  rcases hp.eq_or_lt with he | h
  · rw [← he]; simp [exp_pos]
  exact add_pos_of_pos_of_nonneg (mul_pos h (exp_pos _))
    (mul_nonneg (sub_nonneg.2 hp') (exp_pos _).le)

private theorem mix_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hd : ∀ i, 0 ≤ d i)
    (s : Finset ι) (hs : ∑ i ∈ s, d i ≤ 1) (x y : ι → ℝ) (he : ∀ i ∉ s, x i = y i) :
    p * exp (∑ i, d i * x i) + (1 - p) * exp (∑ i, d i * y i) ≤
      exp (∑ i, d i * mix p (x i) (y i)) := by
  let m (i) := mix p (x i) (y i)
  have hm (i) (hi : i ∉ s) : m i = y i := by
    apply exp_injective
    unfold m
    rw [exp_mix hp hp', he i hi]
    ring
  have h₁ := exp_weighted_le hd s hs (fun i => x i - m i)
    (fun i hi => sub_eq_zero.2 ((he i hi).trans (hm i hi).symm))
  have h₀ := exp_weighted_le hd s hs (fun i => y i - m i)
    (fun i hi => sub_eq_zero.2 (hm i hi).symm)
  simp only [mul_sub, sum_sub_distrib, exp_sub, mul_one] at h₁ h₀
  have h : p * exp (∑ i, d i * x i) / exp (∑ i, d i * m i) +
      (1 - p) * exp (∑ i, d i * y i) / exp (∑ i, d i * m i) ≤ 1 := by
    rw [mul_div_assoc, mul_div_assoc]
    apply (add_le_add (mul_le_mul_of_nonneg_left h₁ hp)
      (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 hp'))).trans
    have hi (i) :
        p * (d i * (exp (x i) / exp (m i))) + (1 - p) * (d i * (exp (y i) / exp (m i))) =
          d i := by
      have hx : exp (m i) = _ := exp_mix hp hp' (x i) (y i)
      field_simp
      rw [hx]
    have hh := sum_congr (s₁ := univ) rfl (fun i _ => hi i)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
    linarith only [hh]
  rw [← add_div, div_le_iff₀ (exp_pos _), one_mul] at h
  exact h

variable [Fintype β] [DecidableEq β] {p : β → ℝ}

/-- An expectation is unchanged when the indicated
coordinate is resampled with its own rate. -/
private theorem resample (p : β → ℝ) (j : β) (f : Finset β → ℝ) :
    ∑ A, faultWeight p A * f A = ∑ A, faultWeight p A *
      (p j * f (insert j A) + (1 - p j) * f (A.erase j)) := by
  rw [sum_faultWeight_resample p j f]
  simp_rw [mul_add, sum_add_distrib, mul_sum, mul_left_comm (p j) (faultWeight p _),
    mul_left_comm (1 - p j) (faultWeight p _)]

private theorem finner_aux (H : β → Finset ι) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (hd : ∀ i, 0 ≤ d i) (hpack : ∀ j, ∑ i ∈ H j, d i ≤ 1)
    (s : Finset β) (f : ι → Finset β → ℝ)
    (hs : ∀ i A C, (∀ j ∈ s, j ∈ A ↔ j ∈ C) → f i A = f i C)
    (hf : ∀ j i, i ∉ H j → ∀ A, f i (insert j A) = f i A) :
    ∑ A, faultWeight p A * exp (∑ i, d i * f i A) ≤
      exp (∑ i, d i * log (∑ A, faultWeight p A * exp (f i A))) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have h (i A) : f i A = f i ∅ := hs i A ∅ (by simp)
    simp only [h, ← sum_mul, sum_faultWeight, one_mul, log_exp, le_refl]
  | @insert j s hj ih =>
    let g (i : ι) (A : Finset β) := mix (p j) (f i (insert j A)) (f i (A.erase j))
    have hgs : ∀ i A C, (∀ l ∈ s, l ∈ A ↔ l ∈ C) → g i A = g i C := by
      intro i A C he
      unfold g
      congr 1
      · apply hs
        intro l hl
        rcases mem_insert.1 hl with rfl | hl
        · simp
        · simp [he l hl]
      · apply hs
        intro l hl
        rcases mem_insert.1 hl with rfl | hl
        · simp
        · simp [he l hl]
    have hgf : ∀ l i, i ∉ H l → ∀ A, g i (insert l A) = g i A := by
      intro l i hi A
      unfold g
      rw [insert_comm, hf l i hi]
      by_cases h : l = j
      · subst l
        rw [erase_insert_eq_erase]
      · rw [erase_insert_of_ne h, hf l i hi]
    have hm (i) : ∑ A, faultWeight p A * exp (f i A) = ∑ A, faultWeight p A * exp (g i A) := by
      rw [resample p j (fun A => exp (f i A))]
      exact sum_congr rfl fun A _ => by unfold g; rw [exp_mix (hp j) (hp' j)]
    simp_rw [hm]
    refine le_trans ?_ (ih g hgs hgf)
    rw [resample p j (fun A => exp (∑ i, d i * f i A))]
    refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left ?_ (faultWeight_nonneg hp hp' _)
    exact mix_le (hp j) (hp' j) hd (H j) (hpack j) (fun i => f i (insert j A))
      (fun i => f i (A.erase j)) fun i hi => by
        simpa only [insert_erase_eq_insert] using hf j i hi (A.erase j)

/-- **Finner's inequality**, finite Bernoulli case, applied to exp(f i).
Pelekis, Ramon and Wang, Theorem 2.1. Each input j is read only by outputs
in H j. Their fractional weights sum to at most one. -/
theorem finner (H : β → Finset ι) (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)
    (hd : ∀ i, 0 ≤ d i) (hpack : ∀ j, ∑ i ∈ H j, d i ≤ 1)
    (f : ι → Finset β → ℝ) (hf : ∀ j i, i ∉ H j → ∀ A, f i (insert j A) = f i A) :
    ∑ A, faultWeight p A * exp (∑ i, d i * f i A) ≤
      exp (∑ i, d i * log (∑ A, faultWeight p A * exp (f i A))) :=
  finner_aux H hp hp' hd hpack univ f
    (fun _ _ _ h => congrArg _ (Finset.ext fun j => h j (mem_univ _))) hf

end BernoulliLaplace
