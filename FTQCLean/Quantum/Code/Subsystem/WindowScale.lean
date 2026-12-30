/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.ChebyshevWindow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Size of the extrapolation factor

Express the Chebyshev bound in terms of the square root of the relative
distance. The first term of the power series for the inverse hyperbolic
tangent already gives a convenient bound at all distances.
-/

open Real

namespace Reliability.Window

variable {n d : ℕ}

private theorem root_lt (hd : d < n) : √((d : ℝ) / n) < 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one hn]
  exact_mod_cast hd

theorem angle_eq (hd : d < n) :
    angle n d = 2 * artanh √((d : ℝ) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (d : ℝ) < n := by exact_mod_cast hd
  have hm : √((d : ℝ) / n) ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (sqrt_nonneg _), root_lt hd⟩
  have hc : cosh (2 * artanh √((d : ℝ) / n)) = ((n : ℝ) + d) / (n - (d : ℝ)) := by
    have hh := sub_pos.mpr ((div_lt_one hn).mpr he)
    rw [cosh_two_mul, cosh_artanh hm, sinh_artanh hm, div_pow, div_pow,
      sq_sqrt (by positivity : 0 ≤ (d : ℝ) / n), sq_sqrt hh.le]
    field_simp
  exact (congrArg arcosh hc.symm).trans
    (arcosh_cosh (mul_nonneg (by norm_num) (artanh_nonneg (sqrt_nonneg _))))

theorem angle_lower (hd : d < n) :
    2 * √((d : ℝ) / n) ≤ angle n d := by
  rw [angle_eq hd]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa using sum_range_le_artanh (sqrt_nonneg _) (root_lt hd) 1

/-- An elementary finite estimate for a squared hyperbolic cosine. -/
theorem square_lower {x : ℝ} (hx : 0 ≤ x) : 1 + x ^ 2 ≤ cosh x ^ 2 := by
  have hs := pow_le_pow_left₀ hx (self_le_sinh_iff.mpr hx) 2
  linarith only [hs, cosh_sq_sub_sinh_sq x]

/-- The factor 4 is independent of the width and duration. -/
theorem log_lower {a b x : ℝ} (ha : 0 < a) (h : cosh x ^ 2 * a ≤ b) :
    2 * x ≤ log (4 * b / a) := by
  have hb : 0 < b := lt_of_lt_of_le (mul_pos (pow_pos (cosh_pos x) _) ha) h
  have hs : exp x ≤ 2 * cosh x := by rw [cosh_eq]; linarith [exp_pos (-x)]
  rw [le_log_iff_exp_le (by positivity), two_mul, exp_add, le_div_iff₀ ha, ← sq]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos x).le hs 2) ha.le).trans
    (by linarith only [h])

theorem lower_argument (hd : 1 ≤ d) (hn : d < n) :
    ((d : ℝ) - 1) * √((d : ℝ) / n) ≤ ((d : ℝ) - 1) * angle n d / 2 := by
  have hh := mul_le_mul_of_nonneg_left (angle_lower hn)
    (sub_nonneg.mpr (show (1 : ℝ) ≤ d by exact_mod_cast hd))
  linarith only [hh]

/-- The extrapolation factor must fit within a single doubling. -/
theorem cubic (hd' : 1 ≤ d) (hn : d < n)
    (hc : cosh (((d : ℝ) - 1) * angle n d / 2) ^ 2 ≤ 2) : d * (d - 1) ^ 2 ≤ n := by
  have hpos : (0 : ℝ) ≤ d - (1 : ℝ) := sub_nonneg.mpr (by exact_mod_cast hd')
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl := lower_argument hd' hn
  have hq := pow_le_pow_left₀ (by positivity) hl 2
  have hs := square_lower ((by positivity : 0 ≤ ((d : ℝ) - 1) *
    √((d : ℝ) / n)).trans hl)
  have h₁ : (((d : ℝ) - 1) * √((d : ℝ) / n)) ^ 2 ≤ 1 := by
    linarith only [hq, hc, hs]
  rw [mul_pow, sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hp, one_mul, mul_comm] at h₁
  exact_mod_cast (by rwa [Nat.cast_sub hd', Nat.cast_one] :
    (d : ℝ) * ((↑(d - 1) : ℝ) ^ 2) ≤ (n : ℝ))

end Reliability.Window
