/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Phase.MGF
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# A finite Shannon converse for independent phase noise

The usual strong converse for the dephasing channel is known
(Tomamichel, Wilde and Winter, arXiv:1406.2946). Here we give a
closed score bound for nonidentical phase bits under a test budget,
including the endpoint of perfect success. All logarithms are natural.
-/

open Finset Real

namespace KrausFamily

variable {A : Type} [Fintype A] [DecidableEq A] {d η : ℝ} {g : (A → F2) → ℝ}

/-- Shannon information required by a test with success `η`
against a uniform acceptance budget `1 / d`. -/
noncomputable def shannonDemand (d η : ℝ) : ℝ :=
  (max 0 (√(log d) - √(-log η))) ^ 2

/-- Optimize the tilt, including a vanishing quadratic coefficient. -/
theorem tilt_bound {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ t → t * a ≤ b + t ^ 2 * c) : a ≤ 2 * √b * √c := by
  rcases le_total a 0 with ha | ha
  · exact ha.trans (by positivity)
  have hd : discrim c (-a) b ≤ 0 := by
    refine discrim_le_zero fun x => ?_
    rcases le_total 0 x with hx | hx
    · linarith only [h x hx]
    exact add_nonneg (add_nonneg (mul_nonneg hc (mul_self_nonneg x))
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha) hx)) hb
  unfold discrim at hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt hb, sq_sqrt hc]
  linarith only [hd]

/-- Every order can be bounded using the exact variance of each bit. -/
theorem HasTestBudget.phase_dispersion (h : HasTestBudget d (2 ^ Fintype.card A) g)
    (hd : 0 < d) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, p i ≤ 1 / 2)
    (hη : 0 < η) (hs : η ≤ ∑ x, phaseLaw p x * g x) :
    log d + log η ≤ (∑ i, phaseInfo (p i)) +
      2 * √(-log η) * √((∑ i, phaseVariance (p i)) / 2) := by
  have hq' (i : A) : p i ≤ 1 := (hq i).trans (by norm_num)
  have he (t : ℝ) (ht : 0 ≤ t) := (h.phase_renyi hd p hp hq' ht hη hs).trans
    (sum_le_sum fun i _ => phaseMoment_le (hp i) (hq i) ht)
  have hl : log η ≤ 0 := by simpa using he 0 le_rfl
  have hv : 0 ≤ ∑ i, phaseVariance (p i) := by
    exact sum_nonneg fun i _ => mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (hq' i)) (hp i)) (sq_nonneg _)
  rw [← sub_le_iff_le_add']
  apply tilt_bound (neg_nonneg.mpr hl) (by positivity)
  intro t ht
  have ht' := he t ht
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum] at ht'
  linarith only [ht']

/-- A single closed strong converse. If the total capacity falls
a fixed fraction short of `log d`, success is exponentially small
in `log d`, even for nonidentical phase bits. -/
theorem HasTestBudget.shannon (h : HasTestBudget d (2 ^ Fintype.card A) g)
    (hd : 0 < d) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, p i ≤ 1 / 2)
    (hη : 0 < η) (hs : η ≤ ∑ x, phaseLaw p x * g x) :
    shannonDemand d η ≤ ∑ i, phaseInfo (p i) := by
  have hq' (i : A) : p i ≤ 1 := (hq i).trans (by norm_num)
  have hw (i : A) := visibility_le_info (hp i) (hq' i)
  have hw' : 0 ≤ ∑ i, phaseInfo (p i) := sum_nonneg fun i _ => by
    linarith only [hw i, sq_nonneg (1 - 2 * p i)]
  have hv : (∑ i, phaseVariance (p i)) / 2 ≤ ∑ i, phaseInfo (p i) := by
    rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2), Finset.mul_sum]
    exact sum_le_sum fun i _ => (variance_le_visibility (hp i) (hq i)).trans (hw i)
  have hl : log η ≤ 0 := by
    apply log_nonpos hη.le
    refine hs.trans ((sum_le_sum fun x _ => mul_le_of_le_one_right
      (phaseLaw_nonneg hp hq' x) (h.le_one x)).trans_eq (sum_phaseLaw p))
  have hb := (h.phase_dispersion hd p hp hq hη hs).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hv) (by positivity)))
  unfold shannonDemand
  refine (pow_le_pow_left₀ (le_max_left _ _) (max_le (sqrt_nonneg _)
    (sub_le_iff_le_add.mpr (sqrt_le_iff.mpr ⟨by positivity, ?_⟩))) 2).trans_eq (sq_sqrt hw')
  rw [add_sq, sq_sqrt hw', sq_sqrt (neg_nonneg.mpr hl)]
  linarith only [hb]

end KrausFamily
