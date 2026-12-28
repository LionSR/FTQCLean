/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritShort
import FTQCLean.Quantum.Code.Qudit.Chain

/-!
# A short-code estimate with four extra sites

New extension of the short range of Zhang–Chen (arXiv:2606.22538v2,
eq. (8)). We keep four adjacent terms of the tilted binomial expansion,
which buys four sites in the length inequality. A small integer test
also covers the whole middle range for error radius below 48.
-/

open Finset QuditChain

namespace QuditShort

theorem vol_top (t n : ℕ) (hn : 4 * t ≤ n) :
    vol 8 t n ≤ (8 : ℚ) ^ t * n.choose t * (24 / 23) := by
  unfold vol
  push_cast
  rw [show (23 : ℚ) = 24 - 1 by norm_num]
  refine QuditChain.geom_le (fun i => (8 : ℚ) ^ i * n.choose i) 24 (by norm_num)
    (fun _ => by positivity) t ?_
  intro k hk
  have he : (n.choose (k + 1) : ℚ) * (k + 1) = n.choose k * ((n - k : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have hk' : 3 * ((k : ℚ) + 1) ≤ ((n - k : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 3 * (k + 1) ≤ n - k)
  have hle : (3 : ℚ) * n.choose k ≤ n.choose (k + 1) := by
    rw [← mul_le_mul_iff_left₀ (by positivity : 0 < (k : ℚ) + 1),he]
    linarith only [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg (α := ℚ) (n.choose k))]
  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ (8 : ℚ) ^ k by positivity)]

private def small (j : Fin 47) : Prop :=
  let t := j.val + 1
  let n := (373 * t + 83) / 84
  24 * 8 ^ t * n.descFactorial t ≤ 23 * 81 ^ t * t.factorial

private instance (j : Fin 47) : Decidable (small j) := by unfold small; infer_instance

private theorem small_cases : ∀ j, small j := by decide +kernel

theorem vol_small (t n : ℕ) (ht : 1 ≤ t) (ht' : t < 48) (hn : 4 * t ≤ n)
    (hu : 84 * n < 373 * t + 84) : vol 8 t n ≤ 81 ^ t := by
  let m := (373 * t + 83) / 84
  have h : 24 * 8 ^ t * m.descFactorial t ≤ 23 * 81 ^ t * t.factorial := by
    have h0 := small_cases ⟨t - 1,by omega⟩
    simpa only [small, Nat.sub_add_cancel ht] using h0
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_comm (Nat.factorial t),← mul_assoc] at h
  have he := (Nat.mul_le_mul_right_iff (Nat.factorial_pos t)).mp h
  have he' : 24 * 8 ^ t * n.choose t ≤ 23 * 81 ^ t :=
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (show n ≤ m by unfold m; omega))).trans he
  have hq : (24 : ℚ) * 8 ^ t * n.choose t ≤ 23 * 81 ^ t := by exact_mod_cast he'
  exact (vol_top t n hn).trans (by linarith only [hq])

private def mass (n k : ℕ) := (17 / 55 : ℚ) ^ k * n.choose k

private theorem mass_nonneg (n k : ℕ) : 0 ≤ mass n k := by unfold mass; positivity

private theorem mass_next (n k : ℕ) :
    mass n (k + 1) * (k + 1) = mass n k * (17 / 55) * ((n - k : ℕ) : ℚ) := by
  have h : (n.choose (k + 1) : ℚ) * (k + 1) = n.choose k * ((n - k : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  rw [mass,mass,pow_succ]
  linear_combination (17 / 55 : ℚ) ^ k * (17 / 55) * h

private theorem mass_right (t n k : ℕ) (ht : 48 ≤ t) (hn : 72 * t ≤ 17 * n) (hk : k ≤ t + 1) :
    9 / 10 * mass n k ≤ mass n (k + 1) := by
  have he : 495 * ((k : ℚ) + 1) ≤ 170 * ((n - k : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 495 * (k + 1) ≤ 170 * (n - k))
  rw [← mul_le_mul_iff_left₀ (by positivity : 0 < (k : ℚ) + 1),mass_next]
  linarith only [mul_le_mul_of_nonneg_left he (mass_nonneg n k)]

private theorem mass_left (t n : ℕ) (ht : 48 ≤ t) (hu : 17 * n ≤ 72 * t + 68) :
    9 / 10 * mass n t ≤ mass n (t - 1) := by
  have he : 153 * ((n - (t - 1) : ℕ) : ℚ) ≤ 550 * (t : ℚ) := by
    exact_mod_cast (by omega : 153 * (n - (t - 1)) ≤ 550 * t)
  have ht' : 0 < (t : ℚ) := by exact_mod_cast (by omega : 0 < t)
  have hr := mass_next n (t - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ t),← Nat.cast_succ,Nat.succ_eq_add_one,
    Nat.sub_add_cancel (by omega : 1 ≤ t)] at hr
  rw [← mul_le_mul_iff_left₀ ht']
  linarith only [hr, mul_le_mul_of_nonneg_left he (mass_nonneg n (t - 1))]

private theorem four_terms (t n : ℕ) (ht : 48 ≤ t) (hn : 72 * t ≤ 17 * n)
    (hu : 17 * n ≤ 72 * t + 68) : 16 / 5 * mass n t ≤ (72 / 55) ^ n := by
  have hs : (72 / 55 : ℚ) ^ n = ∑ j ∈ range (n + 1), mass n j := by
    rw [show (72 / 55 : ℚ) = 17 / 55 + 1 by norm_num, add_pow]
    simp [mass]
  rw [hs]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show Ico (t - 1) (t + 3) ⊆ range (n + 1) from fun i hi =>
      mem_range.mpr (by have := mem_Ico.mp hi; omega)) (fun _ _ _ => mass_nonneg _ _))
  rw [sum_Ico_succ_top (by omega),sum_Ico_succ_top (by omega),sum_Ico_succ_top (by omega),
    show Ico (t - 1) t = {t - 1} by ext i; simp; omega, sum_singleton]
  linarith only [mass_nonneg n t,mass_left t n ht hu,
    mass_right t n t ht hn (by omega),mass_right t n (t + 1) ht hn le_rfl]

/-- The volume inequality persists four sites past the old endpoint
for `t ≥ 48`. -/
theorem vol_four (t n : ℕ) (ht : 48 ≤ t) (hn : 72 * t ≤ 17 * n)
    (hu : 17 * n ≤ 72 * t + 68) : vol 8 t n ≤ 81 ^ t := by
  have hv : vol 8 t n * (17 / 440 : ℚ) ^ t * (72 / 55) ^ 4 ≤ (72 / 55) ^ n := by
    refine le_trans ?_ (four_terms t n ht hn hu)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (vol_top t n (by omega)) (by positivity)) (by positivity)).trans ?_
    rw [mass,show (17 / 55 : ℚ) ^ t = 8 ^ t * (17 / 440) ^ t by rw [← mul_pow]; norm_num]
    linarith only [show 0 ≤ (8 : ℚ) ^ t * n.choose t * (17 / 440) ^ t by positivity]
  have hpow : ((72 / 55 : ℚ) ^ n) ^ 17 ≤ (81 ^ t * (17 / 440) ^ t * (72 / 55) ^ 4) ^ 17 := by
    have hc : (72 / 55 : ℚ) ^ 72 ≤ (81 * (17 / 440)) ^ 17 := by norm_num
    rw [← pow_mul,mul_comm n]
    calc
      _ ≤ (72 / 55 : ℚ) ^ (72 * t + 68) := pow_le_pow_right₀ (by norm_num) hu
      _ = ((72 / 55 : ℚ) ^ 72) ^ t * (72 / 55) ^ 68 := by rw [pow_add,pow_mul]
      _ ≤ ((81 * (17 / 440 : ℚ)) ^ 17) ^ t * (72 / 55) ^ 68 := by gcongr
      _ = _ := by rw [← pow_mul,mul_comm 17 t,pow_mul,mul_pow,← mul_pow]; ring
  have hm := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
  exact (mul_le_mul_iff_left₀ (by positivity : (0 : ℚ) < (17 / 440) ^ t)).mp
    ((mul_le_mul_iff_left₀ (by positivity : (0 : ℚ) < (72 / 55) ^ 4)).mp (hv.trans hm))

end QuditShort
