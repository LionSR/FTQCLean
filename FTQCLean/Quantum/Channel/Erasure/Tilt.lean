/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.FiniteConverse
import FTQCLean.Quantum.Channel.Erasure.Capacity
import FTQCLean.ForMathlib.Analysis.BernoulliShift

/-!
# A lower tail at the moderate deviation scale

The finite Singleton converse charges at least a quarter of the probability
of exceeding half the redundancy. Tilt the loss probability from `p` to `r`
and charge a whole central band under `r`. This avoids any power of `n` in
the prefactor, including when log-precision grows more slowly than `log n`.
-/

open Finset Real BernoulliShift

namespace Capacity

variable {p r a : ℝ} {n k l : ℕ}

private theorem quarter (hn : 0 < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 < a) (ha' : 4 * n * p * (1 - p) ≤ a ^ 2) :
    ∑ S : Finset (Fin n) with n * p + a ≤ (S.card : ℝ), erasureWeight p S ≤ 1 / 4 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have h := sum_erasureWeight_filter_le (ι := Fin n) hp hp' (δ := a / n)
    (by positivity) (by simpa using hn)
  rw [Fintype.card_fin,add_mul,div_mul_cancel₀ _ hn'.ne',mul_comm p,div_pow] at h
  refine h.trans ?_
  field_simp
  linarith only [ha']

/-- At least half of the mass is within `a` of the mean. -/
theorem erasure_central (hn : 0 < n) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : 0 < a) (ha' : 4 * n * p * (1 - p) ≤ a ^ 2) :
    1 / 2 ≤ ∑ S : Finset (Fin n) with n * p - a ≤ (S.card : ℝ) ∧
      (S.card : ℝ) ≤ n * p + a, erasureWeight p S := by
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨fun S => Sᶜ,fun S => Sᶜ,compl_compl,compl_compl⟩
  have h₁ := quarter hn hp hp' ha ha'
  have h₂ := quarter hn (sub_nonneg.mpr hp') (sub_le_self 1 hp) ha
    (by rw [sub_sub_cancel]; linarith only [ha'])
  rw [sum_filter,← Equiv.sum_comp e] at h₂
  rw [sum_filter] at h₁ ⊢
  have h : 1 ≤ (∑ S : Finset (Fin n), if n * p - a ≤ (S.card : ℝ) ∧
        (S.card : ℝ) ≤ n * p + a then erasureWeight p S else 0) +
      (∑ S : Finset (Fin n), if n * p + a ≤ (S.card : ℝ) then erasureWeight p S else 0) +
      ∑ S : Finset (Fin n), if n * (1 - p) + a ≤ ((e S).card : ℝ)
        then erasureWeight (1 - p) (e S) else 0 := by
    conv_lhs => rw [← sum_erasureWeight (ι := Fin n) p]
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    have ht : S.card ≤ n := by simpa using S.card_le_univ
    have he : (e S).card = n - S.card := by simp [e,card_compl]
    have hw : erasureWeight (1 - p) (e S) = erasureWeight p S := by
      rw [erasureWeight_eq,erasureWeight_eq,Fintype.card_fin,he,
        Nat.sub_sub_self ht,sub_sub_cancel,mul_comm]
    rw [hw,he,Nat.cast_sub ht]
    have hw' := erasureWeight_nonneg hp hp' S
    split_ifs <;> grind
  linarith only [h,h₁,h₂]

/-- Lower bound with no length-dependent prefactor. Compare to a fair
central event under the new rate, then change the measure back. -/
theorem erasure_lower_band (hn : 0 < n) (hp : 0 < p) (hpr : p ≤ r) (hr : r < 1)
    (ha : 0 < a) (ha' : 4 * n * r * (1 - r) ≤ a ^ 2)
    (hb : (n : ℝ) < 2 * (n * r - a) + k) :
    1 / 2 ≤ exp (n * divergence p r + a * slope p r) *
      ∑ S : Finset (Fin n) with n < 2 * S.card + k, erasureWeight p S := by
  refine (erasure_central hn (hp.le.trans hpr) hr.le ha ha').trans ?_
  rw [mul_sum]
  refine le_trans (sum_le_sum fun S hS => show erasureWeight r S ≤
      exp (n * divergence p r + a * slope p r) * erasureWeight p S from ?_) ?_
  · rw [erasureWeight_eq,erasureWeight_eq,Fintype.card_fin]
    exact likelihood hp hpr hr (by simpa using S.card_le_univ)
      (mem_filter.mp hS).2.2
  refine sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => mul_nonneg (exp_pos _).le
    (erasureWeight_nonneg hp.le (hpr.trans hr.le) S)
  intro S hS
  have he : (n : ℝ) < 2 * S.card + k := by linarith only [hb,(mem_filter.mp hS).2.1]
  exact mem_filter.mpr ⟨mem_univ _,by exact_mod_cast he⟩

/-- **Finite necessary redundancy.** Every auxiliary rate that fits the
likelihood budget gives a lower bound for every quantum code. -/
theorem CapacityCode.erasure_redundancy
    (C : CapacityCode (erasureChannel F2 p) n (2 ^ k)) (hC : 1 - C.fidelity ≤ 1 / 2 ^ l)
    (hn : 0 < n) (hk : 1 ≤ k) (hp : 0 < p) (hpr : p ≤ r) (hr : r < 1)
    (ha : 0 < a) (ha' : 4 * n * r * (1 - r) ≤ a ^ 2)
    (hb : cost n p r a + log 8 < l * log 2) :
    2 * (n * r - a) ≤ n - (k : ℝ) := by
  by_contra! h
  have hlo := erasure_lower_band (k := k) hn hp hpr hr ha ha' (by linarith)
  have he := (C.erasure_tail_le hp.le (hpr.trans hr.le) hk).trans
    (mul_le_mul_of_nonneg_left hC (by norm_num))
  have hx := hlo.trans (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  have hb' := lt_of_le_of_lt
    (add_le_add_left (tilt_cost_le hp hpr hr (Nat.cast_nonneg n) ha.le) _) hb
  have hh := Real.exp_lt_exp.mpr hb'
  rw [Real.exp_add,exp_log (by norm_num),exp_natCast_mul,exp_log (by norm_num)] at hh
  field_simp at hx
  linarith only [hx,hh]

/-- The log error after paying a factor eight in the finite converse. -/
noncomputable def logDemand (l : ℕ) := l * log 2 - log 8

theorem logDemand_pos (hl : 4 ≤ l) : 0 < logDemand l := by
  have h : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num,log_pow]
    norm_num
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hl' : (3 : ℝ) < l := by exact_mod_cast hl
  rw [logDemand,h]
  exact sub_pos.mpr (mul_lt_mul_of_pos_right hl' h₂)

/-- Binomial count variance. -/
noncomputable def countVariance (n : ℕ) (p : ℝ) := n * p * (1 - p)

/-- Radius large enough for the tilted law, even at very low noise. -/
noncomputable def tiltRadius (n l : ℕ) (p : ℝ) :=
  2 * √(countVariance n p + √(2 * n * p * (1 - p) * logDemand l))

/-- A closed necessary budget with the binomial variance in the square root. -/
noncomputable def erasureNecessary (n l : ℕ) (p : ℝ) :=
  2 * n * p + 2 * √(2 * n * p * (1 - p) * logDemand l) -
    4 * tiltRadius n l p - 2 * p * logDemand l

/-- **Necessary redundancy in closed form.** The leading term and
the first fluctuation term agree with the sufficient budget. -/
theorem CapacityCode.erasure_necessary
    (C : CapacityCode (erasureChannel F2 p) n (2 ^ k)) (hC : 1 - C.fidelity ≤ 1 / 2 ^ l)
    (hn : 0 < n) (hk : 1 ≤ k) (hl : 4 ≤ l) (hp : 0 < p) (hp' : p < 1) :
    erasureNecessary n l p ≤ n - (k : ℝ) := by
  have hm : 0 < countVariance n p := mul_pos (by positivity) (sub_pos.mpr hp')
  have ha : 0 < tiltRadius n l p := by unfold tiltRadius; positivity
  obtain ⟨r,hpr,hr,hx,he,he'⟩ := affordable (n := (n : ℝ))
    (by positivity) hp hp' ha.le (logDemand_pos hl)
  have ha' : 4 * n * r * (1 - r) ≤ tiltRadius n l p ^ 2 := by
    rw [tiltRadius,mul_pow,sq_sqrt (by positivity)]
    unfold countVariance
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hp.le hpr 2) (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hh,he']
  have hb := C.erasure_redundancy hC hn hk hp hpr hr ha ha' (lt_sub_iff_add_lt.mp hx)
  unfold erasureNecessary
  linarith only [hb,he]

end Capacity
