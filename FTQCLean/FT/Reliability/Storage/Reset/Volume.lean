/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Reset.Price
import FTQCLean.Quantum.Code.Subsystem.BallRadius

/-!
# Decreasing the radius of a Hamming ball

Suppose a reset permits a reduction of volume by a factor at most 2^k.
At radii strictly below half the width the smallest entropy cost for
a given displacement occurs at the upper end of the range. Comparing
successive logarithmic increments with entropy tangents gives a bound
with no additive logarithm of the width.
-/

open Real

noncomputable section

namespace Reliability.ExactMemory.LocalFaults.Supply

open Harper

variable {n j d k : ℕ} {p : ℝ}

private theorem pos (n r : ℕ) : (0 : ℝ) < hammingBallCard 2 n r := by
  exact_mod_cast hammingBallCard_pos 2 n r

/-- A ball increment dominates the entropy derivative at the
corresponding fraction with denominator n+1. -/
theorem increment (hj : j < n) :
    negLogit (((j : ℝ) + 1) / (n + 1)) ≤
      log (hammingBallCard 2 n (j + 1)) - log (hammingBallCard 2 n j) := by
  have hn : (j : ℝ) < n := by exact_mod_cast hj
  have hl : 0 < (j + (1 : ℝ)) / (n + 1) := by positivity
  have hu : 0 < 1 - (j + (1 : ℝ)) / (n + 1) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  unfold negLogit
  rw [← log_div hu.ne' hl.ne', ← log_div (pos n (j + 1)).ne' (pos n j).ne']
  refine log_le_log (div_pos hu hl) ?_
  have h₀ : (n - (j : ℝ)) * hammingBallCard 2 n j ≤
      (j + (1 : ℝ)) * hammingBallCard 2 n (j + 1) := by
    have hh := Nat.cast_le (α := ℝ) |>.mpr (ball_ratio n j)
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj.le, Nat.cast_add, Nat.cast_one] at hh
  have hb := pos n j
  field_simp
  linarith only [h₀]

/-- At a distance d from half filling. -/
def bias (n d : ℕ) : ℝ := 1 / 2 - (d : ℝ) / (n + 1)

theorem bias_pos (hd : 2 * d < n) : 0 < bias n d := by
  have hh : 2 * (d : ℝ) < n := by exact_mod_cast hd
  unfold bias
  field_simp
  linarith

theorem bias_lt (n d : ℕ) : bias n d < 1 := by
  unfold bias
  linarith [show 0 ≤ (d : ℝ) / (n + 1) by positivity]

private theorem single (h : 2 * (j + (d + 1)) < n) :
    ((n : ℝ) + 1) * (binEntropy (bias n d) - binEntropy (bias n (d + 1))) ≤
      log (hammingBallCard 2 n (j + 1)) - log (hammingBallCard 2 n j) := by
  have ha := bias_pos (show 2 * (d + 1) < n by omega)
  have hb := bias_pos (show 2 * d < n by omega)
  have hc : ((j : ℝ) + 1) / (n + 1) ≤ bias n (d + 1) := by
    have hh : 2 * ((j : ℝ) + (d + 1)) + 1 ≤ n := by
      exact_mod_cast h
    unfold bias
    push_cast
    field_simp
    linarith
  refine le_trans ?_ ((negLogit_anti (by positivity) hc (bias_lt _ _)).trans (increment (by omega)))
  have he := tangent ha (bias_lt _ _) hb (bias_lt _ _)
  have hf : bias n d - bias n (d + 1) = 1 / ((n : ℝ) + 1) := by
    unfold bias
    push_cast
    ring
  rw [hf, div_mul_eq_mul_div, one_mul] at he
  rw [mul_comm, ← le_div_iff₀ (by positivity)]
  linarith only [he]

/-- A reduction by d complete shells costs at least the entropy
deficit of the ball ending d units below the midpoint of n+1 sites. -/
theorem displacement (h : 2 * (j + d) < n) :
    ((n : ℝ) + 1) * (log 2 - binEntropy (bias n d)) ≤
      log (hammingBallCard 2 n (j + d)) - log (hammingBallCard 2 n j) := by
  induction d generalizing j with
  | zero => simp [bias, one_div]
  | succ d ih =>
    have hh := ih (j := j + 1) (by omega)
    rw [show j + 1 + d = j + (d + 1) by omega] at hh
    linarith only [hh, single h]

/-- A linear form of the displacement estimate, valid at every
positive bias below a half. It can be summed across different resets. -/
theorem price (h : 2 * (j + d) < n)
    (hk : hammingBallCard 2 n (j + d) ≤ hammingBallCard 2 n j * 2 ^ k)
    (hp : 0 < p) (hp' : p < 1) :
    negLogit p * d ≤ (k : ℝ) * log 2 + (n + 1) * intercept p := by
  have hh := log_le_log (pos n (j + d)) (show (hammingBallCard 2 n (j + d) : ℝ) ≤
    hammingBallCard 2 n j * 2 ^ k by exact_mod_cast hk)
  rw [log_mul (pos n j).ne' (by positivity), log_pow] at hh
  have ht := tangent hp hp' (bias_pos (show 2 * d < n by omega)) (bias_lt _ _)
  have he : ((n : ℝ) + 1) * (bias n d - p) =
      (n + 1) * (1 / 2 - p) - d := by
    unfold bias
    field_simp
    ring
  have hu := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ n + 1 by positivity)
  rw [mul_add, ← mul_assoc, he] at hu
  unfold intercept
  linarith only [displacement h, hh, hu]

private theorem gradient (hp : 0 < p) (hp' : p ≤ 1 / 2) :
    2 * (1 - 2 * p) ≤ negLogit p := by
  have hn : 0 ≤ (1 - 2 * p) / p := div_nonneg (by linarith) hp.le
  have hh := le_log_one_add_of_nonneg hn
  have he : 1 + (1 - 2 * p) / p = (1 - p) / p := by field_simp; ring
  rw [he, log_div (by linarith) hp.ne'] at hh
  refine le_trans ?_ hh
  rw [le_div_iff₀ (by linarith)]
  field_simp
  linarith

/-- A quadratic version retaining the first discrete correction. -/
theorem square_displacement (h : 2 * (j + d) < n) :
    2 * (d : ℝ) * (d + 1) ≤ ((n : ℝ) + 1) *
      (log (hammingBallCard 2 n (j + d)) - log (hammingBallCard 2 n j)) := by
  induction d generalizing j with
  | zero => simp
  | succ d ih =>
    have hh := ih (j := j + 1) (by omega)
    rw [show j + 1 + d = j + (d + 1) by omega] at hh
    have hu : 4 * (d + (1 : ℝ)) ≤ ((n : ℝ) + 1) *
        (log (hammingBallCard 2 n (j + 1)) - log (hammingBallCard 2 n j)) := by
      have hn : 2 * ((j : ℝ) + (d + 1)) + 1 ≤ n := by exact_mod_cast h
      have hx : ((j : ℝ) + 1) / (n + 1) ≤ 1 / 2 := by field_simp; linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((gradient (by positivity) hx).trans
        (increment (by omega))) (by positivity))
      field_simp
      linarith
    push_cast
    linarith only [hu, hh]

theorem square_price (h : 2 * (j + d) < n)
    (hk : hammingBallCard 2 n (j + d) ≤ hammingBallCard 2 n j * 2 ^ k) :
    2 * (d : ℝ) * (d + 1) ≤ ((n : ℝ) + 1) * (k * log 2) := by
  have hh := log_le_log (pos n (j + d)) (show (hammingBallCard 2 n (j + d) : ℝ) ≤
    hammingBallCard 2 n j * 2 ^ k by exact_mod_cast hk)
  rw [log_mul (pos n j).ne' (by positivity), log_pow] at hh
  exact (square_displacement h).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end Reliability.ExactMemory.LocalFaults.Supply

end
