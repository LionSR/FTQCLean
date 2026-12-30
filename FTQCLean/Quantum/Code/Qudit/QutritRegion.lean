/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritBridge

/-!
# Coefficient bounds for the qutrit filter

The quadratic filter of Zhang–Chen (arXiv:2606.22538v2, eq. (9)) acts
on five consecutive intersection numbers. We give convenient formulas
for its five coefficients and bounds throughout the remaining lengths.
-/

namespace QuditBridge

/-- The range remaining after the long-code and four-site volume bounds. -/
structure Middle (t n : ℕ) : Prop where
  radius : 48 ≤ t
  lower : 72 * t + 68 ≤ 17 * n
  upper : 84 * n ≤ 373 * t + 84

namespace Middle

variable {t n s : ℕ}

theorem four (h : Middle t n) : 4 * t + 1 ≤ n := by have := h.lower; omega

theorem length_bound (h : Middle t n) : 2 * n ≤ 9 * t := by
  have := h.upper
  have := h.radius
  omega

theorem size (h : Middle t n) : 100 ≤ n := by have := h.four; have := h.radius; omega

theorem filter_range (h : Middle t n) : 8 * n ≤ 7 * t ^ 2 + 23 * t + 8 := by
  nlinarith [h.length_bound,h.radius]

theorem qa_m2 (t n s : ℕ) : qa t n s (-2) = -9 * s * ((s : ℚ) - 1) := by
  norm_num [qa]

theorem qa_m1 (t n s : ℕ) :
    qa t n s (-1) = 9 * s * (8 * n - 14 * s + 7 * t + 6 : ℚ) := by
  norm_num [qa]; ring

theorem qa_0 (t n s : ℕ) : qa t n s 0 =
    9 * (9 * (n : ℚ) ^ 2 + 40 * n * s + 7 * n * t + 49 * s * t -
      33 * s ^ 2 - 9 * n - 7 * s) := by
  norm_num [qa]; ring

theorem qa_p1 (t n s : ℕ) :
    qa t n s 1 = 72 * ((n : ℚ) - s) * (8 * n - 14 * s + 7 * t - 8 : ℚ) := by
  norm_num [qa]; ring

theorem qa_p2 (t n s : ℕ) :
    qa t n s 2 = -576 * ((n : ℚ) - s) * ((n : ℚ) - s - 1) := by
  norm_num [qa]; ring

theorem qa_total (t n s : ℕ) :
    qa t n s (-2) + qa t n s (-1) + qa t n s 0 + qa t n s 1 + qa t n s 2 =
      81 * n * (n + 7 * t - 1 : ℚ) := by
  rw [qa_m2,qa_m1,qa_0,qa_p1,qa_p2]
  ring

theorem qa_m1_nonneg (h : Middle t n) (hs : s ≤ 2 * t) : 0 ≤ qa t n s (-1) := by
  have ha : 14 * (s : ℚ) ≤ 8 * n + 7 * t := by
    exact_mod_cast (by have := h.four; omega : 14 * s ≤ 8 * n + 7 * t)
  rw [qa_m1]
  exact mul_nonneg (by positivity) (by linarith)

theorem qa_0_nonneg (h : Middle t n) (hs : s ≤ 2 * t) : 0 ≤ qa t n s 0 := by
  have hn : (1 : ℚ) ≤ n := by exact_mod_cast (by have := h.four; omega : 1 ≤ n)
  have hv : 33 * (s : ℚ) + 7 ≤ 40 * n := by
    exact_mod_cast (by have := h.four; omega : 33 * s + 7 ≤ 40 * n)
  rw [qa_0]
  nlinarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℚ) s),
    show (0 : ℚ) ≤ (s : ℚ) * t by positivity,show (0 : ℚ) ≤ (n : ℚ) * t by positivity]

theorem qa_p1_nonneg (h : Middle t n) (hs : s ≤ 2 * t) : 0 ≤ qa t n s 1 := by
  have hn : (s : ℚ) ≤ n := by exact_mod_cast (by have := h.four; omega : s ≤ n)
  have hu : 14 * (s : ℚ) + 8 ≤ 8 * n + 7 * t := by
    exact_mod_cast (by have := h.four; omega : 14 * s + 8 ≤ 8 * n + 7 * t)
  rw [qa_p1]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hn)) (by linarith)

/-- At least four fifths of the positive forward coefficient is
cancelled on the intersection two steps ahead. -/
theorem qa_cancel (h : Middle t n) (hs : s ≤ 2 * t) :
    qa t n s 2 ≤ -(4 / 5) * qa t n s 1 := by
  have hn : (s : ℚ) ≤ n := by exact_mod_cast (by have := h.four; omega : s ≤ n)
  have hv : 7 * (t : ℚ) + 2 ≤ 2 * n + 4 * s := by
    exact_mod_cast (by have := h.four; omega : 7 * t + 2 ≤ 2 * n + 4 * s)
  rw [qa_p2,qa_p1]
  linarith only [mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hn)]

end Middle

end QuditBridge
