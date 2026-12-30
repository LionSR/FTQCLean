/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritRegion

/-!
# The inner-shell coefficient inequality

New bound for Zhang–Chen's filter (arXiv:2606.22538v2, eq. (9)).
With the same squared ratio `z` on either side of a shell, multiplying
the required inequality by `z` gives a convex quadratic. We need only
the two endpoints, plus a separate inequality for the first shell.
-/

namespace QuditBridge.Middle

variable {t n s : ℕ}

/-- Remaining positive terms after using the two-thirds drop bound. -/
def weighted (t n s : ℕ) (u z : ℚ) : ℚ :=
  qa t n s (-1) * u + qa t n s 0 + (11 / 15) * qa t n s 1 * z

private theorem endpoints (h : Middle t n) (hs : 1 ≤ s) (hs' : s ≤ 2 * t) :
    weighted t n s (100 / 9) (9 / 100) ≤ 9 / 5 * 81 * hf t n s ∧
    weighted t n s (50 / 27) (27 / 50) ≤ 9 / 5 * 81 * hf t n s ∧
    weighted t n s 4 (3 / 5) ≤ 2 * 81 * hf t n s := by
  have ha : (0 : ℚ) ≤ n - 2 * (s : ℚ) :=
    sub_nonneg.mpr (by exact_mod_cast (by have := h.four; omega : 2 * s ≤ n))
  have hb : (0 : ℚ) ≤ 9 * (t : ℚ) - 2 * n := sub_nonneg.mpr (by exact_mod_cast h.length_bound)
  have hc : (0 : ℚ) ≤ n - 4 * (t : ℚ) :=
    sub_nonneg.mpr (by exact_mod_cast (by have := h.four; omega : 4 * t ≤ n))
  have hd : (0 : ℚ) ≤ (s : ℚ) - 1 := sub_nonneg.mpr (by exact_mod_cast hs)
  have he : 0 ≤ (s : ℚ) := by positivity
  simp only [weighted,qa_m1,qa_0,qa_p1,hf]
  push_cast
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [ha,he,mul_nonneg ha hb,mul_nonneg ha hc,mul_nonneg hb he,
      mul_nonneg hc he,mul_nonneg hd ha,mul_nonneg hd he,sq_nonneg ((n : ℚ) - 2 * s),
      sq_nonneg (s : ℚ),mul_nonneg ha he]

private theorem interpolate {a b c F z : ℚ} (hc : 0 ≤ c)
    (hz : 9 / 100 ≤ z) (hz' : z ≤ 27 / 50)
    (hl : a * (100 / 9) + b + c * (9 / 100) ≤ F)
    (hr : a * (50 / 27) + b + c * (27 / 50) ≤ F) :
    a * (1 / z) + b + c * z ≤ F := by
  have hp : 0 < z := by linarith
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [mul_add,mul_add,show z * (a * (1 / z)) = a by field_simp]
  have h1 := sub_nonneg.mpr hz
  have h2 := sub_nonneg.mpr hz'
  linarith only [mul_le_mul_of_nonneg_right hl h2,mul_le_mul_of_nonneg_right hr h1,
    mul_nonneg hc (mul_nonneg h1 h2)]

theorem envelope (h : Middle t n) (hs : 1 ≤ s) (hs' : s ≤ 2 * t) {z : ℚ}
    (hz : 9 / 100 ≤ z) (hz' : z ≤ 27 / 50) :
    5 / 9 * weighted t n s (1 / z) z ≤ 81 * hf t n s := by
  obtain ⟨h1,h2,-⟩ := h.endpoints hs hs'
  have hc := mul_nonneg (by norm_num : (0 : ℚ) ≤ 11 / 15) (h.qa_p1_nonneg hs')
  have hh : weighted t n s (1 / z) z ≤ 9 / 5 * 81 * hf t n s :=
    interpolate hc hz hz' h1 h2
  linarith only [hh]

theorem envelope_first (h : Middle t n) :
    1 / 2 * weighted t n 1 4 (3 / 5) ≤ 81 * hf t n 1 := by
  have ht := h.radius
  linarith only [(h.endpoints (s := 1) le_rfl (by omega)).2.2]

end QuditBridge.Middle
