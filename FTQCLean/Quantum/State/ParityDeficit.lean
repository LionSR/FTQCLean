/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.State.DepolarizedFlat

/-!
# Entropy of weak parity constraints

The linear combination of deficits associated to three nonidentity
checks of rank two has no quadratic term. Its sign changes through
maximal mixing. The following bounds quantify that change with no
asymptotic remainder.
-/

open Real Set InformationTheory

namespace Matrix

variable {t : ℝ}

private theorem log_ratio_lower {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    2 * (x - y) / (x + y) ≤ log (x / y) := by
  have hx := hy.trans_le hxy
  have h := le_log_one_add_of_nonneg (show 0 ≤ x / y - 1 by
    rw [sub_nonneg, le_div_iff₀ hy, one_mul]
    exact hxy)
  rw [show 1 + (x / y - 1) = x / y by ring] at h
  refine le_trans (le_of_eq ?_) h
  rw [show x / y - 1 + 2 = (x + y) / y by field_simp; ring]
  field_simp

private theorem deriv_deficit (r : ℝ)
    (h₀ : 0 < 1 - t) (h₁ : 0 < 1 - t + r * t) :
    HasDerivAt (flatDeficit r) ((r - 1) / r * log ((1 - t + r * t) / (1 - t))) t := by
  have h := (hasDerivAt_id' t).const_sub 1
  have hg := h.add ((hasDerivAt_id' t).const_mul r)
  have hf := (hasDerivAt_klFun h₁.ne').comp t hg
  have he := (hasDerivAt_klFun h₀.ne').comp t h
  rw [log_div h₁.ne' h₀.ne']
  convert (hf.add (he.const_mul (r - 1))).div_const r using 1
  · rfl
  ring

theorem flatDeficit_two_lower (ht : t ∈ Icc (0 : ℝ) 1) : t ^ 2 / 2 ≤ flatDeficit 2 t := by
  have hm : MonotoneOn (fun x => flatDeficit 2 x - x ^ 2 / 2) (Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun x => 1 / 2 * log ((1 + x) / (1 - x)) - x)
      (by unfold flatDeficit; fun_prop) ?_ ?_
    · intro x hx
      rw [interior_Icc, mem_Ioo] at hx
      apply HasDerivAt.hasDerivWithinAt
      have h := deriv_deficit (t := x) 2 (by linarith) (by linarith)
      rw [show 1 - x + 2 * x = 1 + x by ring] at h
      convert h.sub (((hasDerivAt_id' x).pow 2).div_const 2) using 1
      ring
    intro x hx
    rw [interior_Icc, mem_Ioo] at hx
    have h := log_ratio_lower (x := 1 + x) (y := 1 - x) (by linarith) (by linarith)
    rw [show 1 + x + (1 - x) = 2 by ring] at h
    linarith
  simpa [sub_nonneg] using hm (left_mem_Icc.mpr zero_le_one) ht ht.1

/-- The amount by which three single-check deficits exceed the
two-generator deficit on the common support. -/
noncomputable def parityInteraction (t : ℝ) : ℝ := 3 * flatDeficit 2 t - flatDeficit 4 t

@[simp] theorem parityInteraction_zero : parityInteraction 0 = 0 := by
  simp [parityInteraction]

private theorem deriv_interaction (ht : t ∈ Ioo (-(1 / 3) : ℝ) 1) :
    HasDerivAt parityInteraction (3 / 4 * log ((1 + t) ^ 2 / ((1 + 3 * t) * (1 - t)))) t := by
  have h₂ := deriv_deficit (t := t) 2 (by linarith [ht.2]) (by linarith [ht.1])
  have h₄ := deriv_deficit (t := t) 4 (by linarith [ht.2]) (by linarith [ht.1])
  have ha : 0 < 1 + t := by linarith [ht.1]
  have hb : 0 < 1 + 3 * t := by linarith [ht.1]
  have hc : 0 < 1 - t := by linarith [ht.2]
  rw [show 1 - t + 2 * t = 1 + t by ring, log_div ha.ne' hc.ne'] at h₂
  rw [show 1 - t + 4 * t = 1 + 3 * t by ring, log_div hb.ne' hc.ne'] at h₄
  rw [log_div (by positivity) (by positivity), log_pow, log_mul hb.ne' hc.ne']
  convert (h₂.const_mul 3).sub h₄ using 1
  · rfl
  norm_num
  ring

private theorem interaction_lower :
    MonotoneOn (fun x => parityInteraction x - x ^ 3 / 2) (Icc (-(1 / 3) : ℝ) 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun x => 3 / 4 * log ((1 + x) ^ 2 / ((1 + 3 * x) * (1 - x))) - 3 * x ^ 2 / 2)
    (by unfold parityInteraction flatDeficit; fun_prop) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    apply HasDerivAt.hasDerivWithinAt
    convert (deriv_interaction hx).sub (((hasDerivAt_id' x).pow 3).div_const 2) using 1
    ring
  intro x hx
  rw [interior_Icc, mem_Ioo] at hx
  have hp : 0 < (1 + 3 * x) * (1 - x) := mul_pos (by linarith) (by linarith)
  have h := log_ratio_lower (x := (1 + x) ^ 2) hp (by nlinarith [sq_nonneg x])
  have he : 2 * x ^ 2 ≤
      2 * ((1 + x) ^ 2 - (1 + 3 * x) * (1 - x)) /
        ((1 + x) ^ 2 + (1 + 3 * x) * (1 - x)) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg (1 - x))]
  linarith only [he.trans h]

theorem parityInteraction_lower (ht : t ∈ Icc (0 : ℝ) 1) : t ^ 3 / 2 ≤ parityInteraction t := by
  simpa [sub_nonneg] using interaction_lower (show (0 : ℝ) ∈ Icc (-(1 / 3)) 1 by norm_num)
    ⟨by linarith [ht.1], ht.2⟩ ht.1

theorem parityInteraction_upper (ht : t ∈ Icc (-(1 / 3) : ℝ) 0) :
    parityInteraction t ≤ t ^ 3 / 2 := by
  simpa [sub_nonpos] using interaction_lower ⟨ht.1, by linarith [ht.2]⟩
    (show (0 : ℝ) ∈ Icc (-(1 / 3)) 1 by norm_num) ht.2

end Matrix
