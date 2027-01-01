/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Noise.TailBounds.BernoulliTilt
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Comparing a Hamming ball with a biased coin

A fair coin may give very little mass to a Hamming ball. Change the
bias until the ball has mass at least one half. Cauchy-Schwarz then
bounds the fair mass from below. The second moment of the change of
measure is explicit. No polynomial in the width is lost.
-/

open Real Finset

noncomputable section

namespace Reliability.ExactMemory.LocalFaults.Ball

variable {n s : ℕ} {p u : ℝ}

/-- The probability of at most s successes in n independent trials. -/
def mass (n s : ℕ) (p : ℝ) : ℝ :=
  ∑ j ∈ range (s + 1), p ^ j * (1 - p) ^ (n - j) * n.choose j

private theorem tilted (hs : s ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) (hu : 0 ≤ u) :
    1 ≤ mass n s p + exp (-u * s) * (1 - p + p * exp u) ^ n := by
  let f (j : ℕ) := p ^ j * (1 - p) ^ (n - j) * n.choose j
  have hf (j : ℕ) : 0 ≤ f j :=
    mul_nonneg (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))
      (Nat.cast_nonneg _)
  have he : ∑ j ∈ range (n + 1), f j = 1 := by
    unfold f
    rw [← add_pow, add_sub_cancel, one_pow]
  conv_lhs => rw [← he]
  have hm : mass n s p = ∑ j ∈ range (n + 1), if j ≤ s then f j else 0 := by
    rw [← sum_filter]
    have hset : (range (n + 1)).filter (fun j ↦ j ≤ s) = range (s + 1) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [hset]
    rfl
  rw [hm, add_comm (1 - p), add_pow, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  have htilt : exp (-u * s) * ((p * exp u) ^ j * (1 - p) ^ (n - j) * n.choose j) =
      exp (u * (j - (s : ℝ))) * f j := by
    unfold f
    rw [mul_pow, ← exp_natCast_mul, show u * (j - (s : ℝ)) = -u * s + j * u by ring,
      exp_add]
    ring
  rw [htilt]
  split
  · exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (hf _))
  rename_i hj
  rw [zero_add]
  exact le_mul_of_one_le_left (hf _) (one_le_exp_iff.mpr (mul_nonneg hu
    (sub_nonneg.mpr (by exact_mod_cast (show s ≤ j by omega)))))

/-- A one-sided Chernoff estimate, using the Bernoulli form of
Hoeffding's lemma. -/
theorem half_mass (hs : s ≤ n) (hp : 0 ≤ p) (hp' : p < 1) (hu : 0 ≤ u)
    (ht : n * (p * u + u ^ 2 / 8) + 1 ≤ u * s) :
    1 / 2 ≤ mass n s p := by
  have h := tilted hs hp hp'.le hu
  have hpos : 0 < 1 - p + p * exp u :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr hp') (mul_nonneg hp (exp_pos _).le)
  have hu' := mul_le_mul_of_nonneg_left (BernoulliLaplace.log_le_quarter hp hp'.le u)
    (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have he : exp (-u * s) * (1 - p + p * exp u) ^ n ≤ exp (-1) := by
    rw [← exp_log hpos, ← exp_natCast_mul, ← exp_add, exp_le_exp]
    linarith only [hu', ht]
  have hh : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  linarith only [h, he, hh]

/-- The fair probability times the second moment of the density
dominates the square of the biased probability. -/
theorem mass_sq (hs : s ≤ n) (p : ℝ) :
    mass n s p ^ 2 ≤ (hammingBallCard 2 n s : ℝ) * (p ^ 2 + (1 - p) ^ 2) ^ n := by
  let a (j : ℕ) := √(n.choose j : ℝ)
  let b (j : ℕ) := p ^ j * (1 - p) ^ (n - j) * a j
  have ha (j : ℕ) : a j ^ 2 = (n.choose j : ℝ) := sq_sqrt (Nat.cast_nonneg _)
  have hm : mass n s p = ∑ j ∈ range (s + 1), a j * b j := by
    refine sum_congr rfl fun j _ ↦ ?_
    unfold b
    rw [← ha j]
    ring
  have h₁ : ∑ j ∈ range (s + 1), a j ^ 2 = (hammingBallCard 2 n s : ℝ) := by
    simp [ha, hammingBallCard]
  have h₂ : ∑ j ∈ range (n + 1), b j ^ 2 = (p ^ 2 + (1 - p) ^ 2) ^ n := by
    rw [add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    unfold b
    rw [mul_pow, ha, mul_pow, ← pow_mul, ← pow_mul,
      Nat.mul_comm j 2, Nat.mul_comm (n - j) 2, pow_mul, pow_mul]
  rw [hm, ← h₁, ← h₂]
  refine (sum_mul_sq_le_sq_mul_sq _ a b).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hs)) fun _ _ _ ↦ sq_nonneg _

end Reliability.ExactMemory.LocalFaults.Ball

end
