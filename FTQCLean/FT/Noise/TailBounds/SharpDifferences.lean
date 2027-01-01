/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.BoundedDifferences
import FTQCLean.FT.Noise.TailBounds.BernoulliTilt

/-!
# Bounded differences with the sharp McDiarmid constant

Interpolate each value of a one-coordinate conditional expectation
between its minimum and that minimum plus the coordinate oscillation.
Bernoulli Hoeffding then gives the factor 1/8 in the log moment.
-/

open Real Finset DiscreteEntropy

namespace BoundedDifferences

variable {α : Type*} [Fintype α] {r : α → ℝ}

/-- Hoeffding's lemma in terms of the range of a finite random variable. -/
theorem mgf_le_range (hr : ∀ a, 0 ≤ r a) (hu : ∑ a, r a = 1) (g : α → ℝ)
    {c : ℝ} (hg : ∀ a b, g a - g b ≤ c) (l : ℝ) :
    ∑ a, r a * exp (l * (g a - ∑ b, r b * g b)) ≤ exp (l ^ 2 * c ^ 2 / 8) := by
  have hn : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hu
  obtain ⟨b, _, hb⟩ := exists_min_image univ g univ_nonempty
  have hc : 0 ≤ c := by simpa using hg b b
  rcases hc.eq_or_lt with hc | hc
  · have he (a) : g a = g b := le_antisymm (by linarith [hg a b]) (hb a (mem_univ _))
    simp only [he, ← sum_mul, hu, one_mul, sub_self, mul_zero, exp_zero, ← hc, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_div, le_refl]
  let q (a : α) := (g a - g b) / c
  have hq (a) : 0 ≤ q a := div_nonneg (sub_nonneg.mpr (hb a (mem_univ _))) hc.le
  have hq' (a) : q a ≤ 1 := (div_le_one hc).mpr (hg a b)
  let p := ∑ a, r a * q a
  have hp : 0 ≤ p := sum_nonneg fun a _ => mul_nonneg (hr _) (hq a)
  have hp' : p ≤ 1 := (sum_le_sum fun a _ =>
    mul_le_of_le_one_right (hr a) (hq' a)).trans_eq hu
  have he (a) : g a = g b + q a * c := by
    unfold q
    rw [div_mul_cancel₀ _ hc.ne']
    ring
  have hm : ∑ a, r a * g a = g b + p * c := by
    conv_lhs => enter [2, a]; rw [he a]
    simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, hu, one_mul, p]
  have hstep (a : α) : exp (q a * (l * c)) ≤ 1 - q a + q a * exp (l * c) := by
    simpa [smul_eq_mul] using convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (l * c))
      (sub_nonneg.mpr (hq' a)) (hq a) (by ring)
  let z := 1 - p + p * exp (l * c)
  have hz : 0 < z := by
    rcases hp'.eq_or_lt with he' | he'
    · simp [z, he', exp_pos]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr he') (mul_nonneg hp (exp_pos _).le)
  calc
    _ = exp (-(p * (l * c))) * ∑ a, r a * exp (q a * (l * c)) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [hm, he a, mul_left_comm (exp _), ← exp_add]
      ring_nf
    _ ≤ exp (-(p * (l * c))) * z := by
      gcongr
      refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hstep a) (hr a)).trans_eq ?_
      simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← mul_assoc,
        ← sum_mul, hu, z, p]
    _ ≤ _ := by
      rw [← exp_log hz, ← exp_add, exp_le_exp]
      linarith [show log z ≤ p * (l * c) + (l * c) ^ 2 / 8 from
        BernoulliLaplace.log_le_quarter hp hp' _]

/-- The exponential moment estimate behind McDiarmid's inequality,
with the full factor 1/8 for bounded coordinate oscillations. -/
theorem mgf_le_sharp (hr : ∀ a, 0 ≤ r a) (hu : ∑ a, r a = 1)
    {n : ℕ} {c : Fin n → ℝ} {f : (Fin n → α) → ℝ} (hf : BD c f) (l : ℝ) :
    ∑ x, iid r x * exp (l * (f x - ∑ y, iid r y * f y)) ≤
      exp (l ^ 2 * (∑ i, c i ^ 2) / 8) := by
  rw [mul_sum, sum_div]
  exact mgf_le_of hr hu n (fun i _ _ => c i) _ f
    (fun x y i hxy => (le_abs_self _).trans (hf _ _ _ hxy)) l
    fun _ g hg => mgf_le_range hr hu g hg l

end BoundedDifferences
