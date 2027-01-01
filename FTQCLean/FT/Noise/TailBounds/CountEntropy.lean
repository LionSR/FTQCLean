/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.SharpCount
import FTQCLean.FT.Noise.TailBounds.CountConcentration
import FTQCLean.ForMathlib.Analysis.BernoulliBounds

/-!
# An entropy sandwich for the exact local-stochastic count tail

New finite estimate. The Chernoff bound at `r = t/n ≥ p` is too large
by a factor of at most `r/p`. The factor tends to one even at fixed
standardized deviations from a growing mean. The proof telescopes the
factorial moments against supporting lines of binary relative entropy.
-/

open Real BernoulliShift Finset

namespace IsLocalStochastic.Count

variable {n t j : ℕ} {p r : ℝ}

/-- Any intermediate tilt between the mean and the target works. -/
theorem sharp_le_exp (ht : 1 ≤ t) (hn : t ≤ n) (hp : 0 < p) (hr : p ≤ r)
    (hr' : r < 1) (hb : (n : ℝ) * r ≤ t) :
    sharp n t p ≤ exp (-(n * divergence p r)) := by
  have hp' := hr.trans_lt hr'
  have hr₀ := hp.trans_le hr
  have h₁ := sub_pos.mpr hp'
  have h₂ := sub_pos.mpr hr'
  let a := (r-p) / (p*(1-r))
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr) (by positivity)
  have h₃ : 1 + p * a = (1-p)/(1-r) := by unfold a; field_simp; ring
  have h₄ : 1 + a = r / p / ((1-r)/(1-p)) := by unfold a; field_simp; ring
  obtain ⟨w,hw,he⟩ := (greatest_tail (X := Fin n) (by simpa) ht hp.le hp'.le).1
  have h := hw.count_chernoff (r := t) ha
  simp only [Nat.cast_le, Fintype.card_fin] at h he
  rw [he, ← exp_log (by positivity : 0 < (1 + p*a)^n), ← exp_sub, log_pow] at h
  refine h.trans (exp_le_exp.mpr ?_)
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_right hb
    (log_nonneg (show 1 ≤ 1 + a by linarith))) _).trans_eq ?_
  rw [h₃,h₄,log_div h₁.ne' h₂.ne',log_div (by positivity) (by positivity),
    log_div hr₀.ne' hp.ne',log_div h₂.ne' h₁.ne',divergence]
  ring

/-- Log likelihood cost after `j` successes have been removed. -/
private noncomputable def remaining (n t j : ℕ) (p : ℝ) :=
  ((n : ℝ) - j) * divergence p (((t : ℝ) - j) / (n - (j : ℝ)))

private theorem remaining_step (hn : t < n) (hj : j + 1 < t) (p : ℝ) :
    let r := ((t : ℝ) - (j + 1)) / (n - ((j : ℝ) + 1))
    remaining n t (j+1) p + (log r - log p) ≤ remaining n t j p := by
  intro r
  have hn' : (t : ℝ) < n := by exact_mod_cast hn
  have hj' : (j : ℝ) + 1 < t := by exact_mod_cast hj
  have h₁ : 0 < (n : ℝ) - j := by linarith
  have h₂ : 0 < (n : ℝ) - (j+1) := by linarith
  have hr : 0 < r := div_pos (by linarith) h₂
  have hr' : r < 1 := (div_lt_one h₂).mpr (by linarith)
  have hq : 0 < ((t : ℝ) - j) / (n - (j : ℝ)) := div_pos (by linarith) h₁
  have hq' : ((t : ℝ) - j) / (n - (j : ℝ)) < 1 := (div_lt_one h₁).mpr (by linarith)
  have h := tangent p hq hq' hr hr' h₁.le (mul_div_cancel₀ _ h₁.ne')
  have h₃ : ((n : ℝ) - (j+1)) * r = (t : ℝ) - (j+1) := mul_div_cancel₀ _ h₂.ne'
  simp only [remaining,Nat.cast_add,Nat.cast_one]
  change ((n : ℝ) - (j+1)) * divergence p r + _ ≤ _
  rw [divergence,mul_add,← mul_assoc,← mul_assoc,h₃,mul_sub _ 1 r,mul_one,h₃]
  linarith only [h]

/-- Pay the first factor just once. All the others telescope. -/
private theorem telescope (hn : t < n) (hj : j < t) (hp : 0 < p) :
    exp (remaining n t j p) * ((n : ℝ) * p / t) ≤
      bound n t (j+1) p * exp (n * divergence p ((t : ℝ) / n)) := by
  induction j with
  | zero =>
    simp [bound,remaining,mul_comm]
  | succ j ih =>
    have hn' : (t : ℝ) < n := by exact_mod_cast hn
    have hj' : (↑(j+1) : ℝ) < t := by exact_mod_cast hj
    have ht := sub_pos.mpr hj'
    have hc : 0 < (n : ℝ) - ↑(j+1) := sub_pos.mpr (hj'.trans hn')
    have hu := exp_le_exp.mpr (remaining_step hn hj p)
    rw [exp_add,exp_sub,exp_log (by push_cast at ht hc; exact div_pos ht hc),exp_log hp] at hu
    have hm := (mul_le_mul_of_nonneg_right hu
      (show 0 ≤ (n : ℝ) * p / t by positivity)).trans (ih (by omega))
    have he := step (q := p) hn.le hj
    push_cast at he ht hc
    apply le_of_mul_le_mul_right _ ht
    rw [mul_right_comm _ (exp _ : ℝ),he]
    have hk := mul_le_mul_of_nonneg_right hm (mul_pos hp hc).le
    convert hk using 1
    · field_simp
    · ring

/-- No power of the block length is lost compared with the optimized
Chernoff estimate. In particular the ratio tends to one at moderate
deviations from a growing mean. -/
theorem entropy_sandwich (ht : 1 ≤ t) (hn : t < n) (hp : 0 < p)
    (hb : (n : ℝ) * p ≤ t) :
    let e := exp (-(n * divergence p ((t : ℝ) / n)))
    (n * p / (t : ℝ)) * e ≤ sharp n t p ∧ sharp n t p ≤ e := by
  intro e
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hr : (t : ℝ) / n < 1 := (div_lt_one hn').mpr (by exact_mod_cast hn)
  have hr₀ : p ≤ (t : ℝ) / n := (le_div_iff₀ hn').mpr (by rwa [mul_comm])
  have hp' := hr₀.trans_lt hr
  refine ⟨?_, sharp_le_exp ht hn.le hp hr₀ hr (mul_div_cancel₀ _ hn'.ne').le⟩
  have hu := order_le hn.le hp.le hp'.le
  rw [sharp]
  cases he : order n t p with
  | zero =>
    have he' : e ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hn'.le
      (divergence_nonneg hp hp' (hp.trans_le hr₀) hr)))
    simpa [bound] using
      ((mul_le_of_le_one_left (show 0 ≤ e from (exp_pos _).le) ((div_le_one ht').mpr hb)).trans he')
  | succ j =>
    have hj : j < t := by omega
    have htj : 0 < (t : ℝ) - j := sub_pos.mpr (by exact_mod_cast hj)
    have hnj : 0 < (n : ℝ) - j := sub_pos.mpr (by exact_mod_cast hj.trans hn)
    have hrem : 1 ≤ exp (remaining n t j p) := one_le_exp (mul_nonneg hnj.le
      (divergence_nonneg hp hp' (div_pos htj hnj)
        ((div_lt_one hnj).mpr (sub_lt_sub_right (by exact_mod_cast hn) _))))
    rw [show e = _ from exp_neg _, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    exact (le_mul_of_one_le_left (by positivity) hrem).trans (telescope hn hj hp)

/-- Extra sites and a lower threshold can only increase the exact tail. -/
theorem sharp_mono {N T : ℕ} (hn : n ≤ N) (ht : t ≤ T) (hT : T ≤ n)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : sharp n T p ≤ sharp N t p := by
  let j := order N t p
  have hj : j ≤ t := order_le (ht.trans (hT.trans hn)) hp hp'
  refine (minimum hT hp hp' j (hj.trans ht)).trans ?_
  change bound n T j p ≤ bound N t j p
  have h0 : (0 : ℝ) < t.choose j := by exact_mod_cast Nat.choose_pos hj
  have h1 : (0 : ℝ) < T.choose j := by exact_mod_cast Nat.choose_pos (hj.trans ht)
  unfold bound
  gcongr

/-- A simpler upper estimate for numerical certificates. -/
theorem sharp_le_choose (ht : t ≤ n) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    sharp n t p ≤ n.choose t * p ^ t := by
  simpa [sharp,bound] using minimum ht hp hp' t le_rfl

end IsLocalStochastic.Count
