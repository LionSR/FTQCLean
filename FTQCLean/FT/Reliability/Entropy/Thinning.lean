/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.Retention
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The variance retained on a smaller random set

First choose a set by including each site with probability y. Complete
it by adding each site with probability z, independently, to obtain
inclusion probability x = y + (1 - y) z. Given the smaller set, average
a function of the completed set over the remaining choices.

We prove the sharp variance bound for this average and for finite lists
of real coordinates. The proof proceeds one site at a time.
-/

open Finset

namespace Reliability.Retention

noncomputable section

variable {α : Type*} [DecidableEq α]

/-- Variance under the same successive inclusions as the average. -/
def variance (p : ℝ) (l : List α) (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  avg p l (fun t ↦ f t ^ 2) s - (avg p l f s) ^ 2

theorem variance_cons (p : ℝ) (l : List α) (f : Finset α → ℝ) (s : Finset α) (i : α) :
    variance p (i :: l) f s = (1 - p) * variance p l f s +
      p * variance p l f (insert i s) +
        p * (1 - p) * (avg p l f s - avg p l f (insert i s)) ^ 2 := by
  simp only [variance, avg]
  ring

variable {p x y z : ℝ} {f : Finset α → ℝ}

theorem variance_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (l : List α)
    (f : Finset α → ℝ) (s : Finset α) : 0 ≤ variance p l f s := by
  induction l generalizing s with
  | nil => simp [variance, avg]
  | cons i l ih =>
    rw [variance_cons]
    have h := ih s
    have h' := ih (insert i s)
    have h₀ := sub_nonneg.mpr hp'
    positivity

private theorem avg_mix (p z : ℝ) (l : List α) (f g : Finset α → ℝ) (s : Finset α) :
    avg p l (fun t ↦ (1 - z) * f t + z * g t) s =
      (1 - z) * avg p l f s + z * avg p l g s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [avg, ih]
    ring

private theorem avg_insert (p : ℝ) (l : List α) (f : Finset α → ℝ) (s : Finset α)
    (i : α) : avg p l (fun t ↦ f (insert i t)) s = avg p l f (insert i s) := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    simp only [avg, ih]
    rw [insert_comm]

private theorem variance_mix (p z : ℝ) (l : List α) (f g : Finset α → ℝ)
    (s : Finset α) :
    variance p l (fun t ↦ (1 - z) * f t + z * g t) s =
      (1 - z) * variance p l f s + z * variance p l g s -
        z * (1 - z) * variance p l (fun t ↦ f t - g t) s := by
  induction l generalizing s with
  | nil => simp [variance, avg]
  | cons i l ih =>
    have H (t : Finset α) :
        avg p l (fun u ↦ f u - g u) t = avg p l f t - avg p l g t := by
      clear ih
      induction l generalizing t with
      | nil => rfl
      | cons j l ih =>
        simp only [avg, ih]
        ring
    simp only [variance_cons, ih, H, avg_mix]
    ring

private theorem variance_insert (p : ℝ) (l : List α) (f : Finset α → ℝ)
    (s : Finset α) (i : α) :
    variance p l (fun t ↦ f (insert i t)) s = variance p l f (insert i s) := by
  rw [variance, variance, avg_insert p l f s i,
    avg_insert p l (fun t ↦ f t ^ 2) s i]

private theorem avg_fill (z : ℝ) (l : List α) (f : Finset α → ℝ) (i : α) :
    avg z (i :: l) f =
      avg z l (fun t ↦ (1 - z) * f t + z * f (insert i t)) := by
  ext s
  rw [avg, avg_mix, avg_insert]

theorem avg_complete (h : x = y + (1 - y) * z) (l : List α)
    (f : Finset α → ℝ) (s : Finset α) :
    avg y l (avg z l f) s = avg x l f s := by
  induction l generalizing f s with
  | nil => rfl
  | cons i l ih =>
    rw [avg, avg_fill, ih, ih, avg, avg_mix, avg_mix, avg_insert, avg_insert,
      insert_idem, h]
    ring


/-- The factor on the variance is y (1 - z) / x. At x = 0 the
undivided assertion still makes sense. -/
theorem thinning (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h : x = y + (1 - y) * z) (l : List α) (f : Finset α → ℝ) (s : Finset α) :
    x * variance y l (avg z l f) s ≤ y * (1 - z) * variance x l f s := by
  have ha := sub_nonneg.mpr hy'
  have hb := sub_nonneg.mpr hz'
  have hx : 0 ≤ x := by rw [h]; positivity
  have hx' : x ≤ 1 := by linarith only [h, mul_nonneg ha hb]
  induction l generalizing f s with
  | nil => simp [avg, variance]
  | cons i l ih =>
    let g : Finset α → ℝ := fun t ↦ (1 - z) * f t + z * f (insert i t)
    have h₀ := ih g s
    have h₁ := ih g (insert i s)
    have he (t : Finset α) : variance x l g t =
        (1 - z) * variance x l f t + z * variance x l f (insert i t) -
        z * (1 - z) * variance x l (fun u ↦ f u - f (insert i u)) t := by
      unfold g
      rw [variance_mix, variance_insert]
    have hi (t : Finset α) :
        variance x l g t ≤ (1 - z) * variance x l f t + z * variance x l f (insert i t) :=
      (he t).le.trans (sub_le_self _ (mul_nonneg (mul_nonneg hz hb)
        (variance_nonneg hx hx' _ _ _)))
    have hh := mul_nonneg hy hb
    have h₂ := mul_le_mul_of_nonneg_left (h₀.trans
      (mul_le_mul_of_nonneg_left (hi s) hh)) ha
    have h₃ := mul_le_mul_of_nonneg_left (h₁.trans
      (mul_le_mul_of_nonneg_left (hi (insert i s)) hh)) hy
    rw [insert_idem] at h₃
    rw [variance_cons, variance_cons, avg_fill]
    change x * ((1 - y) * variance y l (avg z l g) s +
      y * variance y l (avg z l g) (insert i s) +
        y * (1 - y) * (avg y l (avg z l g) s - avg y l (avg z l g) (insert i s)) ^ 2)
          ≤ _
    have ha' (t : Finset α) : avg x l g t =
        (1 - z) * avg x l f t + z * avg x l f (insert i t) := by
      unfold g
      rw [avg_mix, avg_insert]
    rw [avg_complete h, avg_complete h, ha', ha', insert_idem]
    rw [h] at h₂ h₃ ⊢
    linarith only [h₂, h₃]

/-- The variance factor is attained already by the membership of one site. -/
theorem thinning_one (h : x = y + (1 - y) * z) (i : α) :
    let f : Finset α → ℝ := fun t ↦ if i ∈ t then 1 else 0
    variance x [i] f ∅ = x * (1 - x) ∧
      x * variance y [i] (avg z [i] f) ∅ = y * (1 - z) * variance x [i] f ∅ := by
  simp [variance, avg, h]
  constructor <;> ring

/-- Finite vectors with squared Euclidean norm, written by coordinates.
Real and imaginary parts may be listed separately. -/
theorem thinning_sum {ι : Type*} (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (h : x = y + (1 - y) * z) (l : List α) (s : Finset α)
    (f : ι → Finset α → ℝ) (u : Finset ι) :
    x * ∑ i ∈ u, variance y l (avg z l (f i)) s ≤
      y * (1 - z) * ∑ i ∈ u, variance x l (f i) s := by
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun i _ ↦ thinning hy hy' hz hz' h l (f i) s


end

end Reliability.Retention
