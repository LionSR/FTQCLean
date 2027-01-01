/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.TriangleIsolation
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An extremal sublist for binary triangle counting

We maximize a logarithmic objective rather than iterating
degree thresholds. Deleting a single row of an extremizer
shows that its largest incident count is at most 28 times
the edge-to-row ratio. This gives an alternative regularization
step for Fox–Lovász, Theorem 3 (arXiv:1606.01230).
-/

open Real Finset

namespace F2.Triangles

/-- The constant `c₂ = 1 - H₂(1/3)` of Fox–Lovász. -/
noncomputable def gap := 1 - Tricolor.rate / log 2

theorem gap_log : gap * log 2 = log 2 - Tricolor.rate := by
  rw [gap, sub_mul, one_mul, div_mul_cancel₀ _ (by linarith [log_two_gt_d9])]

theorem gap_lower : 1 / 13 < gap := by
  rw [gap, lt_sub_comm, div_lt_iff₀ (by linarith [log_two_gt_d9]), Tricolor.rate_eq]
  linarith [log_two_gt_d9, log_three_lt_d9]

theorem gap_upper : gap < 1 / 12 := by
  rw [gap, sub_lt_comm, lt_div_iff₀ (by linarith [log_two_gt_d9]), Tricolor.rate_eq]
  linarith [log_two_lt_d9, log_three_gt_d9]

theorem gap_pos : 0 < gap := by linarith [gap_lower]

theorem gap_lt : gap < 1 := by linarith [gap_upper]

/-- The two-variable objective has degree one in the size scale. -/
noncomputable def score (m w : ℕ) : ℝ := (1 + gap) * log m - gap * log w

private theorem decreasing {a b w v : ℝ} (hb : 0 < b) (ha : a = b + 1) (hab : a ≤ 2 * b)
    (hv : 0 < v) (hw : 0 < w)
    (h : (1 + gap) * log b - gap * log v ≤ (1 + gap) * log a - gap * log w) :
    a * (w - v) ≤ 28 * w := by
  have h₁ : log a - log b ≤ 1 / b := by
    have hp : 0 < a := by linarith
    have := log_le_sub_one_of_pos (div_pos hp hb)
    rw [log_div hp.ne' hb.ne', ha, add_div, div_self hb.ne'] at this
    rw [ha]
    linarith
  have h₂ : (w - v) / w ≤ log w - log v := by
    have := log_le_sub_one_of_pos (div_pos hv hw)
    rw [log_div hv.ne' hw.ne'] at this
    rw [sub_div, div_self hw.ne']
    linarith
  have hp := gap_pos
  have h₃ : gap * ((w - v) / w) ≤ (1 + gap) * (1 / b) := by
    linarith [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ 1 + gap),
      mul_le_mul_of_nonneg_left h₂ hp.le]
  rw [← mul_div_assoc, ← mul_div_assoc, mul_one, div_le_div_iff₀ hw hb] at h₃
  apply le_of_mul_le_mul_left _ (show 0 < gap * b by positivity)
  have h₄ : a * (1 + gap) ≤ b * (28 * gap) :=
    (mul_le_mul_of_nonneg_right hab (by positivity : 0 ≤ 1 + gap)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left gap_lower.le hb.le])
  linarith only [mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ a),
    mul_le_mul_of_nonneg_right h₄ hw.le]

variable {I ρ : Type*} [Fintype ρ] {x y z : I → ρ → F2}

private theorem degree [DecidableEq I] (h : Triangles x y z)
    (S : Finset I) (i : I) (hi : i ∈ S)
    (hmax : (S.erase i).Nonempty →
      score #(S.erase i) #(edges x y z (S.erase i)) ≤ score #S #(edges x y z S)) :
    #S * #(touch (edges x y z S) i) ≤ 28 * #(edges x y z S) := by
  have he : #(touch (edges x y z S) i) + #(edges x y z (S.erase i)) =
      #(edges x y z S) := by
    rw [edges_erase, touch]
    exact card_filter_add_card_filter_not _
  have hc : #(S.erase i) + 1 = #S := card_erase_add_one hi
  by_cases hb : #(S.erase i) = 0
  · rw [show #S = 1 by omega, one_mul]
    omega
  have hp := Nat.pos_of_ne_zero hb
  have hw := hp.trans_le (h.card_le (S.erase i))
  have hh := decreasing (a := #S) (b := #(S.erase i)) (w := #(edges x y z S))
    (v := #(edges x y z (S.erase i))) (by positivity)
    (by exact_mod_cast hc.symm) (by exact_mod_cast (by omega : #S ≤ 2 * #(S.erase i)))
    (by positivity) (by exact_mod_cast (by omega : 0 < #(edges x y z S)))
    (hmax (card_pos.mp hp))
  rw [show (#(edges x y z S) : ℝ) - #(edges x y z (S.erase i)) =
    #(touch (edges x y z S) i) from sub_eq_iff_eq_add.mpr (by exact_mod_cast he.symm)] at hh
  exact_mod_cast hh

/-- Pass to bounded degree without losing anything in the objective. -/
theorem sublist [DecidableEq I] [Fintype I] [Nonempty I] (h : Triangles x y z) :
    ∃ S : Finset I, S.Nonempty ∧
      score (Fintype.card I) (count x y z) ≤ score #S #(edges x y z S) ∧
      ∀ i ∈ S, #S * #(touch (edges x y z S) i) ≤ 28 * #(edges x y z S) := by
  classical
  let C := (univ : Finset I).powerset.filter (·.Nonempty)
  have hu : univ ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), univ_nonempty⟩
  obtain ⟨S, hs, hmax⟩ := exists_max_image C
    (fun S => score #S #(edges x y z S)) ⟨_, hu⟩
  refine ⟨S, (mem_filter.mp hs).2, ?_, fun i hi => h.degree S i hi fun hne =>
    hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hne⟩)⟩
  simpa only [card_univ, count] using hmax univ hu

end F2.Triangles
