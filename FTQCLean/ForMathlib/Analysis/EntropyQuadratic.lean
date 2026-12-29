/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic comparison for the relative entropy integrand

Normalize the Kullback-Leibler integrand by squared distance to one.
The quotient decreases, so on a prescribed spectral interval both
comparison constants can be taken at the endpoints.
-/

open Real Set

namespace InformationTheory

variable {x y : ℝ}

/-- The quadratic coefficient of x log x + 1 − x, extended at one. -/
noncomputable def klSlope (x : ℝ) : ℝ := if x = 1 then 1 / 2 else klFun x / (x - 1) ^ 2

@[simp] theorem klSlope_one : klSlope 1 = 1 / 2 := by simp [klSlope]

theorem klSlope_mul_sq (x : ℝ) : klSlope x * (x - 1) ^ 2 = klFun x := by
  by_cases h : x = 1
  · simp [h, klFun_one]
  rw [klSlope, ite_eq_right h, div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]

private theorem log_compare_right (hx : 1 ≤ x) : 2 * (x - 1) ≤ log x * (x + 1) := by
  have h := le_log_one_add_of_nonneg (sub_nonneg.mpr hx)
  rw [show 1 + (x - 1) = x by ring, show x - 1 + 2 = x + 1 by ring] at h
  exact (div_le_iff₀ (by linarith : 0 < x + 1)).mp h

private theorem log_compare_left (hx : 0 < x) (hx' : x ≤ 1) :
    log x * (x + 1) ≤ 2 * (x - 1) := by
  have h := log_compare_right (one_le_inv₀ hx |>.mpr hx')
  rw [log_inv] at h
  field_simp at h
  linarith only [h]

private theorem centered_antitone :
    AntitoneOn (fun x => klFun x - (x - 1) ^ 2 / 2) (Ici 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (f' := fun x => log x - (x - 1))
    (by fun_prop) ?_ ?_
  · intro x hx
    have hx' : 0 < x := by simpa only [interior_Ici, mem_Ioi] using hx
    apply HasDerivAt.hasDerivWithinAt
    convert (hasDerivAt_klFun hx'.ne').sub
      ((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 2) using 1
    ring
  intro x hx
  exact sub_nonpos.mpr (log_le_sub_one_of_pos (by simpa only [interior_Ici, mem_Ioi] using hx))

/-- Useful rational estimates on the high side of the spectrum. -/
theorem klSlope_right (hx : 1 ≤ x) : 1 / (1 + x) ≤ klSlope x ∧ klSlope x ≤ 1 / 2 := by
  rcases hx.eq_or_lt with rfl | h
  · norm_num
  have h₀ := centered_antitone (show 1 ∈ Ici (0 : ℝ) by simp)
    (show x ∈ Ici (0 : ℝ) from zero_le_one.trans hx) hx
  simp only [klFun_one] at h₀
  have hsq := sq_pos_of_pos (sub_pos.mpr h)
  constructor
  · rw [div_le_iff₀ (by linarith : 0 < 1 + x)]
    apply le_of_mul_le_mul_right _ hsq
    rw [mul_right_comm, klSlope_mul_sq, klFun_apply]
    linarith only [mul_le_mul_of_nonneg_left (log_compare_right hx) (show 0 ≤ x by linarith)]
  apply le_of_mul_le_mul_right _ hsq
  rw [klSlope_mul_sq]
  linarith only [h₀]

/-- Useful rational estimates on the low side, including zero. -/
theorem klSlope_left (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1 / 2 ≤ klSlope x ∧ klSlope x ≤ 1 / (1 + x) := by
  rcases hx.eq_or_lt with rfl | h
  · norm_num [klSlope, klFun_zero]
  rcases hx'.eq_or_lt with rfl | h'
  · norm_num
  have h₀ := centered_antitone (show x ∈ Ici (0 : ℝ) from hx)
    (show 1 ∈ Ici (0 : ℝ) by simp) hx'
  simp only [klFun_one] at h₀
  have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h'.ne)
  constructor
  · apply le_of_mul_le_mul_right _ hsq
    rw [klSlope_mul_sq]
    linarith only [h₀]
  rw [le_div_iff₀ (by linarith : 0 < 1 + x)]
  apply le_of_mul_le_mul_right _ hsq
  rw [mul_right_comm, klSlope_mul_sq, klFun_apply]
  linarith only [mul_le_mul_of_nonneg_left (log_compare_left h hx') hx]

private theorem slope_antitone {D : Set ℝ} (hc : Convex ℝ D)
    (hl : ∀ x ∈ interior D, 0 < x) (hh : ∀ x ∈ D, x ≠ 1) : AntitoneOn klSlope D := by
  have he : Set.EqOn (fun t => klFun t / (t - 1) ^ 2) klSlope D :=
    fun t ht => (ite_eq_right (hh t ht)).symm
  have hne (t) (ht : t ∈ D) : (t - 1) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (hh t ht))
  have hcont : ContinuousOn klSlope D :=
    (continuous_klFun.continuousOn.div (by fun_prop) hne).congr he.symm
  refine antitoneOn_of_hasDerivWithinAt_nonpos hc
    (f' := fun t => ((t - 1) * (2 * (t - 1) - log t * (t + 1))) / ((t - 1) ^ 2) ^ 2)
    hcont ?_ ?_
  · intro t ht
    have hd := (hasDerivAt_klFun (hl t ht).ne').div
      (((hasDerivAt_id' t).sub_const 1).pow 2) (hne t (interior_subset ht))
    refine HasDerivWithinAt.congr ?_ (fun _ hu => (he (interior_subset hu)).symm)
      (he (interior_subset ht)).symm
    apply HasDerivAt.hasDerivWithinAt
    convert hd using 1
    simp only [klFun_apply, Pi.pow_apply]
    ring
  intro t ht
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rcases le_total t 1 with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
      (sub_nonneg.mpr (log_compare_left (hl t ht) h))
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (log_compare_right h))

/-- The normalized relative entropy integrand decreases on the whole
nonnegative half-line, including the removable singularity at one. -/
theorem klSlope_antitone : AntitoneOn klSlope (Ici 0) := by
  intro x hx y hy hxy
  rcases lt_or_ge y 1 with h | h
  · have hmono := slope_antitone (convex_Ico (0 : ℝ) 1)
      (fun t ht => by rw [interior_Ico] at ht; exact ht.1) (fun _ ht => ht.2.ne)
    exact hmono ⟨hx, hxy.trans_lt h⟩ ⟨hy, h⟩ hxy
  rcases le_or_gt x 1 with h' | h'
  · exact (klSlope_right h).2.trans (klSlope_left hx h').1
  exact slope_antitone (convex_Ioi (1 : ℝ))
    (fun t ht => zero_lt_one.trans (interior_subset ht : 1 < t))
    (fun _ ht => ne_of_gt ht) h' (h'.trans_le hxy) hxy

theorem klSlope_pos (hx : 0 ≤ x) : 0 < klSlope x := by
  rcases le_total x 1 with h | h
  · exact lt_of_lt_of_le (by norm_num) (klSlope_left hx h).1
  exact lt_of_lt_of_le (by positivity) (klSlope_right h).1

end InformationTheory
