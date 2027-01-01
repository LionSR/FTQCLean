/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.SharpCount
import FTQCLean.FT.Noise.TailBounds.CountConcentration

/-!
# Two-sided deviations for the number of reports

Write `F(m,y) = y log(y/m) − y + m`. The usual exponential tilt gives
`exp(-F(nq,t))` as an upper bound on the probability of at least `t`
reports. For a converse, compare consecutive factorial moments to
increments of `F`. The sharp law puts at least `exp(-F((n−t)q,t+1))`
on the shell. The proof works even at a vanishing mean.
-/

open Real Finset

namespace IsLocalStochastic.Count

noncomputable section

variable {m y z q : ℝ} {n t j : ℕ}

/-- The Poisson large-deviation function. No Poisson assumption is made. -/
def deviation (m y : ℝ) := y * log (y / m) - y + m

theorem deviation_nonneg (hm : 0 < m) (hy : 0 < y) : 0 ≤ deviation m y := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < m / y)
  rw [← inv_div, log_inv, inv_div] at h
  have he := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub, mul_div_cancel₀ _ hy.ne'] at he
  unfold deviation
  linarith

theorem deviation_scale {c : ℝ} (hc : 0 < c) (m y : ℝ) :
    deviation (c*m) (c*y) = c * deviation m y := by
  unfold deviation
  rw [mul_div_mul_left _ _ hc.ne']
  ring

/-- A quadratic remainder below an increment of the rate function. -/
theorem deviation_incr (hm : 0 < m) (hy : 0 < y) (hz : y ≤ z) :
    deviation m y + (z-y) * log (y/m) + (z-y)^2 / (z+y) ≤ deviation m z := by
  have hz' := hy.trans_le hz
  have hl : 2 * (z-y) / (z+y) ≤ log (z/y) := by
    have h := le_log_one_add_of_nonneg (div_nonneg (sub_nonneg.mpr hz) hy.le)
    rw [show 1 + (z-y)/y = z/y by field_simp; ring] at h
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring
  have he := mul_le_mul_of_nonneg_left hl hz'.le
  have ht : log (z/m) = log (z/y) + log (y/m) := by
    rw [← log_mul (by positivity) (by positivity), div_mul_div_cancel₀ hy.ne']
  unfold deviation
  rw [ht]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < z+y)
  have hh := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ z+y)
  rw [mul_assoc, div_mul_cancel₀ _ (by positivity)] at hh
  rw [add_mul, div_mul_cancel₀ _ (by positivity)]
  linarith only [hh]

/-- Count tail by exponential tilting at the desired size. -/
theorem deviation_upper {X : Type*} [Fintype X] [DecidableEq X]
    {w : Finset X → ℝ} (hw : IsLocalStochastic w (fun _ => q))
    (hm : 0 < Fintype.card X * q) (hy : Fintype.card X * q ≤ y) :
    ∑ S with y ≤ (S.card : ℝ), w S ≤ exp (-deviation (Fintype.card X * q) y) := by
  have hq : 0 < q := pos_of_mul_pos_right hm (Nat.cast_nonneg _)
  have ha : 0 ≤ y / (Fintype.card X * q) - 1 := sub_nonneg.mpr ((one_le_div hm).mpr hy)
  refine (hw.count_exponential hq.le ha).trans_eq ?_
  rw [add_sub_cancel, mul_sub, mul_div_cancel₀ _ hm.ne']
  unfold deviation
  congr 1
  ring

private theorem telescope (hm : 0 < m) (ht : t ≤ n) (hq : 0 ≤ q)
    (hl : m ≤ ((n : ℝ) - t) * q) (hj : j ≤ t) :
    exp (deviation m ((t : ℝ) + 1 - j) - deviation m (t+1)) ≤ bound n t j q := by
  induction j with
  | zero => simp [bound]
  | succ j ih =>
    have h : (j : ℝ) < t := by exact_mod_cast (show j < t from hj)
    have hy : 0 < (t : ℝ) - j := sub_pos.mpr h
    have ha := deviation_incr hm hy (le_add_of_nonneg_right zero_le_one)
    rw [add_sub_cancel_left, one_mul, show (t : ℝ) - j + 1 = t+1-(j : ℝ) by ring] at ha
    have he : deviation m (t - (j : ℝ)) - deviation m (t+1) + log ((t-j)/m) ≤
        deviation m ((t : ℝ) + 1 - j) - deviation m (t+1) := by
      have hd : 0 ≤ ((t : ℝ)+1-j + (t-j)) := by linarith
      have ha' := ha.trans' (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hd))
      linarith only [ha']
    have hb := (Real.exp_le_exp.mpr he).trans (ih (by omega))
    rw [exp_add, exp_log (by positivity), ← mul_div_assoc, div_le_iff₀ hm] at hb
    rw [Nat.cast_succ, add_sub_add_right_eq_sub]
    apply le_of_mul_le_mul_right _ hy
    rw [step ht hj]
    exact hb.trans (mul_le_mul_of_nonneg_left (hl.trans (by
      rw [mul_comm q]
      gcongr)) (bound_nonneg hq))

/-- A uniform lower bound on every factorial moment certificate. -/
theorem deviation_lower (hm : 0 < m) (ht : t ≤ n) (hq : 0 ≤ q)
    (hl : m ≤ ((n : ℝ) - t) * q) (hj : j ≤ t) :
    exp (-deviation m (t+1)) ≤ bound n t j q := by
  refine le_trans ?_ (telescope hm ht hq hl hj)
  apply Real.exp_le_exp.mpr
  have hy : 0 < (t : ℝ) + 1 - j := by linarith [(Nat.cast_le.mpr hj : (j : ℝ) ≤ t)]
  linarith only [deviation_nonneg hm hy]

/-- The sharp count tail lies between two explicit Poisson-rate expressions. -/
theorem deviation_band (ht : 1 ≤ t) (ht' : t < n) (hq : 0 < q)
    (hq' : q ≤ 1) (hm : n * q ≤ t) :
    exp (-deviation (((n : ℝ)-t)*q) (t+1)) ≤ sharp n t q ∧
      sharp n t q ≤ exp (-deviation (n*q) t) := by
  have hh : (t : ℝ) < n := by exact_mod_cast ht'
  refine ⟨deviation_lower (mul_pos (sub_pos.mpr hh) hq) ht'.le hq.le le_rfl
    (order_le ht'.le hq.le hq'), ?_⟩
  have htn : t ≤ Fintype.card (Fin n) := by simpa using ht'.le
  have ha := sharp_local htn hq.le hq'
  have hp : 0 < Fintype.card (Fin n) * q :=
    mul_pos (by exact_mod_cast lt_of_lt_of_le ht htn) hq
  have he := deviation_upper ha hp (by simpa using hm : Fintype.card (Fin n) * q ≤ (t : ℝ))
  have eq (S : Finset (Fin n)) : ((t : ℝ) ≤ S.card) = (t ≤ S.card) := by simp
  simp_rw [eq] at he
  rw [spike_tail htn ht, Fintype.card_fin] at he
  exact he

end

end IsLocalStochastic.Count
