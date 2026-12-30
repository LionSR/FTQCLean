/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith

/-!
# Analytic continuation from an interval of filters

An entire function is bounded on a disk and small on a short real
interval around one. The change of variable by the hyperbolic cosine
and the three-lines theorem give an explicit estimate at zero, uniform
in the degree when the function is a polynomial.
-/

open Complex HadamardThreeLines

namespace Reliability.FilterInterval

noncomputable section

/-- The left boundary of the strip maps into the real interval.
The point with real coordinate a and zero imaginary part maps to zero. -/
def point (a : ℝ) (z : ℂ) : ℂ :=
  1 - cosh z / (Real.cosh a : ℂ)

theorem at_real (a : ℝ) : point a a = 0 := by
  have hn : (Real.cosh a : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.cosh_pos a).ne'
  simp only [point, ← ofReal_cosh, div_self hn, sub_self]

private theorem norm_cosh (z : ℂ) : ‖cosh z‖ ≤ Real.cosh z.re := by
  have he := norm_add_le (exp z) (exp (-z))
  rw [← two_cosh, norm_mul, norm_ofNat, norm_exp, norm_exp, neg_re] at he
  rw [Real.cosh_eq]
  linarith

theorem in_disk {a : ℝ} {z : ℂ} (h : z ∈ verticalClosedStrip 0 (a + Real.log 2)) :
    ‖point a z‖ ≤ 3 := by
  have hz : Real.cosh z.re ≤ Real.cosh (a + Real.log 2) :=
    Real.cosh_strictMonoOn.monotoneOn h.1 (h.1.trans h.2) h.2
  have hd : Real.cosh (a + Real.log 2) ≤ 2 * Real.cosh a := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add, Real.exp_log (by norm_num)]
    have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hneg : Real.exp (-(a + Real.log 2)) ≤ Real.exp (-a) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_pos (-a)]
  apply (norm_sub_le _ _).trans
  rw [norm_one, norm_div, norm_real, Real.norm_of_nonneg (Real.cosh_pos a).le]
  have hdiv := (div_le_iff₀ (Real.cosh_pos a)).mpr ((norm_cosh z).trans (hz.trans hd))
  linarith

theorem on_left {a h : ℝ} (ha : 1 / Real.cosh a ≤ h)
    {z : ℂ} (hz : z.re = 0) : ∃ t : ℝ, |t - 1| ≤ h ∧ point a z = t := by
  refine ⟨1 - Real.cos z.im / Real.cosh a, ?_, ?_⟩
  · rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_div,
      abs_of_pos (Real.cosh_pos a)]
    exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (Real.cosh_pos a).le).trans ha
  · have hi : z = z.im * I := by
      simpa only [hz, ofReal_zero, zero_add] using (re_add_im z).symm
    unfold point
    nth_rw 1 [hi]
    rw [cosh_mul_I, ofReal_sub, ofReal_one, ofReal_div, ofReal_cos]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Three lines after a change of variable. Neither the scale of the
function nor a bound for its polynomial degree enters the exponent. -/
theorem estimate {f : ℂ → E} (hf : Differentiable ℂ f)
    {a h u v : ℝ} (ha : 0 < a) (hh : 1 / Real.cosh a ≤ h)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 3 → ‖f z‖ ≤ v)
    (hi : ∀ t : ℝ, |t - 1| ≤ h → ‖f t‖ ≤ u) :
    ‖f 0‖ ≤ u ^ (1 - a / (a + Real.log 2)) * v ^ (a / (a + Real.log 2)) := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ht : 0 < a + Real.log 2 := by linarith
  have hz : (a : ℂ) ∈ verticalClosedStrip 0 (a + Real.log 2) :=
    ⟨ha.le, le_add_of_nonneg_right hl.le⟩
  have hg : Differentiable ℂ (f ∘ point a) :=
    hf.comp (differentiable_const _ |>.sub (differentiable_cosh.div_const _))
  have hb : BddAbove ((norm ∘ (f ∘ point a)) '' verticalClosedStrip 0 (a + Real.log 2)) := by
    refine ⟨v, ?_⟩
    rintro _ ⟨z, h, rfl⟩
    exact hd _ (in_disk h)
  have ha' (z : ℂ) (h : z ∈ re ⁻¹' ({0} : Set ℝ)) : ‖(f ∘ point a) z‖ ≤ u := by
    obtain ⟨t, ht, he⟩ := on_left (z := z) hh h
    rw [Function.comp_apply, he]
    exact hi _ ht
  have hb' (z : ℂ) (h : z ∈ re ⁻¹' ({a + Real.log 2} : Set ℝ)) : ‖(f ∘ point a) z‖ ≤ v := by
    change z.re = a + Real.log 2 at h
    exact hd _ (in_disk (a := a) (z := z) ⟨by linarith, h.le⟩)
  have hn := norm_le_interp_of_mem_verticalClosedStrip' ht hz hg.diffContOnCl hb ha' hb'
  simpa only [Function.comp_apply, at_real, ofReal_re, sub_zero, ofReal_zero] using hn

/-- An exponent determined solely by the width of the real interval. -/
def exponent (h : ℝ) : ℝ :=
  1 - Real.log (2 / h) / (Real.log (2 / h) + Real.log 2)

/-- The exponent is strictly positive even on a very short interval. -/
theorem exponent_mem {h : ℝ} (hp : 0 < h) (hh : h ≤ 1) :
    exponent h ∈ Set.Ioo 0 1 := by
  have ha := Real.log_pos (show 1 < 2 / h from (lt_div_iff₀ hp).mpr (by linarith))
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have he : 0 < Real.log (2 / h) + Real.log 2 := add_pos ha hl
  exact ⟨sub_pos.mpr ((div_lt_one he).mpr (lt_add_of_pos_right _ hl)),
    sub_lt_self 1 (div_pos ha he)⟩

/-- The interval bound for any prescribed radius between zero and one. -/
theorem interval {f : ℂ → E} (hf : Differentiable ℂ f)
    {h u v : ℝ} (hp : 0 < h) (hh : h ≤ 1)
    (hd : ∀ z : ℂ, ‖z‖ ≤ 3 → ‖f z‖ ≤ v)
    (hi : ∀ t : ℝ, |t - 1| ≤ h → ‖f t‖ ≤ u) :
    ‖f 0‖ ≤ u ^ exponent h * v ^ (1 - exponent h) := by
  have ha := Real.log_pos (show 1 < 2 / h from (lt_div_iff₀ hp).mpr (by linarith))
  have hw : 1 / Real.cosh (Real.log (2 / h)) ≤ h := by
    rw [div_le_iff₀ (Real.cosh_pos _), Real.cosh_eq, Real.exp_log (by positivity)]
    have he := Real.exp_pos (-Real.log (2 / h))
    have hj : h * (2 / h) = 2 := mul_div_cancel₀ _ hp.ne'
    nlinarith
  unfold exponent
  rw [sub_sub_cancel]
  exact estimate hf ha hw hd hi


end

end Reliability.FilterInterval
