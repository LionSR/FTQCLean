/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.CountEntropy
import FTQCLean.FT.Noise.Models.UniformLayer

/-!
# The cost of crossing one more error layer

The exact factorial-moment tail changes by at most a controlled
factor at one extra site. Combining this with the entropy sandwich
keeps the leading exponent even when the allowed fault fraction is
only a constant multiple of the physical noise rate.
-/

open Real BernoulliShift

namespace IsLocalStochastic.Count

variable {n t j g : ℕ} {p a : ℝ}

private theorem shift (ht : t < n) (hj : j ≤ t) (p : ℝ) :
    bound n (t + 1) (j + 1) p * (t + (1 : ℝ)) =
      bound n t j p * (p * (n - (j : ℝ))) := by
  have h1 : (0 : ℝ) < (t + 1).choose (j + 1) := by
    exact_mod_cast Nat.choose_pos (Nat.succ_le_succ hj)
  have h2 : (0 : ℝ) < t.choose j := by exact_mod_cast Nat.choose_pos hj
  have he : ((t : ℝ) + 1) * t.choose j = (t + 1).choose (j + 1) * ((j : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq t j
  have hn : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = n.choose j * (n - (j : ℝ)) := by
    rw [← Nat.cast_sub (hj.trans ht.le)]
    exact_mod_cast Nat.choose_succ_right_eq n j
  rw [bound,bound,div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_div_iff h1.ne' h2.ne']
  calc
    _ = (n.choose (j + 1) : ℝ) * p^(j + 1) * (((t : ℝ)+1) * t.choose j) := by ring
    _ = (t + 1).choose (j + 1) * p^(j + 1) * ((n.choose (j + 1) : ℝ) * ((j : ℝ)+1)) := by
      rw [he]; ring
    _ = _ := by rw [hn,pow_succ]; ring

/-- Pay a factor of at most `(t + 1)/(p(n-t))` when the mean is below
the count threshold. -/
theorem sharp_succ (ht : t < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hm : a * (t + (1 : ℝ)) ≤ p * (n - (t : ℝ))) :
    sharp n t p * a ≤ sharp n (t + 1) p := by
  have hu := order_le (show t + 1 ≤ n from ht) hp hp'
  conv_rhs => unfold sharp
  cases h : order n (t + 1) p with
  | zero =>
    have h0 : sharp n t p ≤ 1 := by
      simpa [sharp,bound] using minimum ht.le hp hp' 0 (Nat.zero_le _)
    simpa [bound] using (mul_le_of_le_one_left ha h0).trans ha'
  | succ j =>
    have hj : j ≤ t := by omega
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (t : ℝ)+1)
    rw [shift ht hj,mul_assoc]
    refine mul_le_mul (minimum ht.le hp hp' j hj) (hm.trans ?_) (by positivity) (bound_nonneg hp)
    gcongr

/-- Below the mean threshold, the tail one site above `t` retains
the Chernoff exponent, with a prefactor independent of `t`. -/
theorem sharp_grid_lower_of_step (hg : 2 ≤ g) (ht : 1 ≤ t) (hp : 0 < p)
    (ha : g * p ≤ 1) (hx : 0 ≤ a) (hx' : a ≤ 1)
    (hs : a * (t + (1 : ℝ)) ≤ p * (g * (t : ℝ) - t)) :
    g * p * a * exp (-(t * ((g : ℝ) * divergence p (g : ℝ)⁻¹))) ≤
      sharp (g * t) (t + 1) p := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hn : t < g * t := lt_mul_of_one_lt_left ht (by omega)
  have hp' : p ≤ 1 := (le_mul_of_one_le_left hp.le (by linarith : (1 : ℝ) ≤ g)).trans ha
  have hm : (↑(g * t) : ℝ) * p ≤ t := by
    rw [Nat.cast_mul,mul_right_comm]
    exact mul_le_of_le_one_left (by positivity) ha
  have h := (entropy_sandwich ht hn hp hm).1
  rw [Nat.cast_mul,show (t : ℝ) / (g * (t : ℝ)) = (g : ℝ)⁻¹ by field_simp,
    mul_right_comm _ _ p,mul_div_cancel_right₀ _ (by positivity : (t : ℝ) ≠ 0)] at h
  have hu := sharp_succ hn hp.le hp' hx hx' (by simpa only [Nat.cast_mul] using hs)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h (by positivity)).trans hu)
  ring_nf

/-- A simple uniform prefactor covering even the first step. -/
theorem sharp_grid_lower (hg : 2 ≤ g) (ht : 1 ≤ t) (hp : 0 < p)
    (ha : g * p ≤ 1) :
    (g * p)^2 / 4 * exp (-(t * ((g : ℝ) * divergence p (g : ℝ)⁻¹))) ≤
      sharp (g * t) (t + 1) p := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hs := sharp_grid_lower_of_step hg ht hp ha (by positivity : 0 ≤ g * p / 4)
    (by linarith) (by
      have h₁ : (g : ℝ) * ((t : ℝ) + 1) ≤ 4 * (g * (t : ℝ) - t) := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left h₁ hp.le])
  rwa [show (g * p) ^ 2 / 4 = g * p * (g * p / 4) by ring]

/-- At or above the threshold, failure of this count test has at
least constant probability under a suitable local-stochastic law. -/
theorem sharp_grid_large (hg : 2 ≤ g) (ht : 1 ≤ t) (hp : 0 ≤ p)
    (hp' : p ≤ 1) (ha : 1 ≤ g * p) : 1 / 4 ≤ sharp (g * t) (t + 1) p := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hn : t < g * t := lt_mul_of_one_lt_left ht (by omega)
  have h : 1 ≤ sharp (g * t) t p := by
    have h' := pow_le_of_mean hn.le hp hp' zero_le_one le_rfl (by
      rw [Nat.cast_mul,mul_one,mul_right_comm]
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) ha)
    rwa [one_pow] at h'
  refine le_trans (le_mul_of_one_le_left (by norm_num : (0 : ℝ) ≤ 1 / 4) h)
    (sharp_succ hn hp hp' (by norm_num) (by norm_num) ?_)
  rw [Nat.cast_mul]
  have hh : (g : ℝ) * ((t : ℝ) + 1) ≤ 4 * (g * (t : ℝ) - t) := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (t : ℝ) + 1)
  linarith only [h₁, mul_le_mul_of_nonneg_left hh hp]

end IsLocalStochastic.Count
