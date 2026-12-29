/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss
import FTQCLean.FT.Noise.BernoulliLaplace

/-!
# Exponential decay from logical leakage

Changing one loss flag can expose at most twice its group size in logical Pauli bits.
A negative Laplace transform therefore converts a mean leakage lower bound `L` into the
finite-length upper bound `exp(-L² / (8 ∑ rⱼ bⱼ²))` on the mean inverse number of
erased logical classes. This estimate charges a common loss event once at its actual
group size `bⱼ` and its rate `rⱼ`.
-/

open Finset Real

namespace GroupLoss

variable {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β] (b : ι → β)

/-- Squared group sizes weighted by the probabilities of common loss. -/
noncomputable def cost (r : β → ℝ) : ℝ :=
  ∑ j, r j * ((sites b {j}).card : ℝ) ^ 2

theorem sum_rate_sites (r : β → ℝ) :
    ∑ j, r j * ((sites b {j}).card : ℝ) = ∑ i, r (b i) := by
  rw [← sum_fiberwise univ b (fun i => r (b i))]
  refine sum_congr rfl fun j _ => ?_
  simp only [sites, mem_singleton]
  symm
  calc
    _ = ∑ _i ∈ univ.filter (fun i => b i = j), r j :=
      sum_congr rfl fun i hi => congrArg r (mem_filter.1 hi).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Uniform rates and group sizes at most `B` imply a cost at most `p B n`. -/
theorem cost_le {p : ℝ} (hp : 0 ≤ p) {B : ℕ} (hB : ∀ j, (sites b {j}).card ≤ B) :
    cost b (fun _ => p) ≤ p * B * Fintype.card ι := by
  calc
    _ ≤ ∑ j, (B : ℝ) * (p * (sites b {j}).card) := by
      refine sum_le_sum fun j _ => ?_
      rw [sq, ← mul_assoc, mul_comm (B : ℝ)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hB j)) (by positivity)
    _ = _ := by
      rw [← mul_sum, sum_rate_sites b (fun _ => p), sum_const, card_univ, nsmul_eq_mul]
      ring

@[simp] theorem cost_id [DecidableEq ι] (p : ℝ) :
    cost (id : ι → ι) (fun _ => p) = p * Fintype.card ι := by
  simp [cost, mul_comm]

variable (S : StabCode ι)

/-- The expected inverse of the number of indistinguishable logical Pauli classes. -/
noncomputable def inverseClasses (r : β → ℝ) : ℝ :=
  ∑ E, faultWeight r E * ((2 : ℝ) ^ S.logicalCount (sites b E))⁻¹

theorem meanLogical_le_cost {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    meanLogical b S r ≤ 2 * cost b r := by
  calc
    _ ≤ ∑ E, faultWeight r E * (2 * (sites b E).card : ℝ) :=
      sum_le_sum fun E _ => mul_le_mul_of_nonneg_left
        (by exact_mod_cast S.logicalCount_le (sites b E)) (faultWeight_nonneg hr hr' E)
    _ = 2 * ∑ i, r (b i) := by
      rw [← expected_card b r, mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := by
      rw [← sum_rate_sites]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hr j)
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (sites b {j}).card

omit [Fintype β] in
private theorem logical_step (j : β) (E : Finset β) :
    0 ≤ (S.logicalCount (sites b (insert j E)) : ℝ) - S.logicalCount (sites b E) ∧
      (S.logicalCount (sites b (insert j E)) : ℝ) - S.logicalCount (sites b E) ≤
        2 * (sites b {j}).card := by
  classical
  have h := sites_mono b (subset_insert j E)
  have hc : (sites b (insert j E)).card ≤ (sites b {j}).card + (sites b E).card := by
    rw [← singleton_union, sites_union]
    exact card_union_le _ _
  refine ⟨sub_nonneg.2 (Nat.cast_le.2 (S.logicalCount_mono h)), sub_le_iff_le_add'.2 ?_⟩
  have h' := S.logicalCount_le_add_of_subset h
  exact_mod_cast (show S.logicalCount (sites b (insert j E)) ≤
    S.logicalCount (sites b E) + 2 * (sites b {j}).card by omega)

private theorem inv_le_exp {t : ℝ} (ht : t ≤ log 2) (d : ℕ) :
    ((2 : ℝ) ^ d)⁻¹ ≤ exp (-t * d) := by
  rw [show ((2 : ℝ) ^ d)⁻¹ = exp (-log 2 * d) by
    rw [neg_mul, exp_neg, mul_comm, exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg ht) (by positivity))

/-- An exact product of the individual Bernoulli factors. The parameter `t` is free
up to `log 2` so one may optimize for a particular set of group sizes and rates. -/
theorem inverseClasses_le_product {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ log 2) :
    inverseClasses b S r ≤ exp (-t * meanLogical b S r) *
      ∏ j, BernoulliLaplace.factor (r j) (t * (2 * (sites b {j}).card)) := by
  apply le_trans _ (BernoulliLaplace.sum_exp_le hr hr' (f := fun E =>
    (S.logicalCount (sites b E) : ℝ)) (logical_step b S) ht)
  exact sum_le_sum fun E _ => mul_le_mul_of_nonneg_left (inv_le_exp ht' _)
    (faultWeight_nonneg hr hr' E)

/-- **Exponential converse.** Any certified nonnegative lower bound on mean leakage
gives an exponentially small upper bound when its square dominates the cost. -/
theorem inverseClasses_le_exp {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hl : L ≤ meanLogical b S r) :
    inverseClasses b S r ≤ exp (-(L ^ 2) / (8 * cost b r)) := by
  let t := L / (4 * cost b r)
  have hc : 0 ≤ cost b r := sum_nonneg fun j _ => mul_nonneg (hr j) (sq_nonneg _)
  have ht : 0 ≤ t := div_nonneg hL (by positivity)
  have ht' : t ≤ log 2 := by
    apply le_trans (b := 1 - (2 : ℝ)⁻¹) _ (one_sub_inv_le_log_of_pos (by norm_num))
    rcases hc.eq_or_lt with h | h
    · simp [t, ← h]
      norm_num
    · apply (div_le_iff₀ (by positivity : 0 < 4 * cost b r)).2
      linarith [meanLogical_le_cost b S hr hr']
  have hm := BernoulliLaplace.sum_exp_le_quadratic hr hr'
    (f := fun E => (S.logicalCount (sites b E) : ℝ)) (logical_step b S) ht
  have hs : ∑ j, r j * (2 * (sites b {j}).card : ℝ) ^ 2 = 4 * cost b r := by
    rw [cost, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hs] at hm
  apply le_trans _ (hm.trans (exp_le_exp.2 ?_))
  · exact sum_le_sum fun E _ => mul_le_mul_of_nonneg_left (inv_le_exp ht' _)
      (faultWeight_nonneg hr hr' E)
  · apply le_trans (add_le_add_left (mul_le_mul_of_nonpos_left hl (neg_nonpos.2 ht)) _)
    rcases hc.eq_or_lt with h | h
    · simp [t, ← h]
    · unfold t
      apply le_of_eq
      field_simp
      ring

end GroupLoss
