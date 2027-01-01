/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.GroupLoss.Independent
import FTQCLean.FT.Erasure.Pattern.Moment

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
  ∑ j, r j * ((Fintype.preimage b {j}).card : ℝ) ^ 2

theorem sum_rate_sites (r : β → ℝ) :
    ∑ j, r j * ((Fintype.preimage b {j}).card : ℝ) = ∑ i, r (b i) := by
  rw [← sum_fiberwise univ b (fun i => r (b i))]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fintype.preimage, mem_singleton]
  symm
  calc
    _ = ∑ _i ∈ univ.filter (fun i => b i = j), r j :=
      sum_congr rfl fun i hi => congrArg r (mem_filter.1 hi).2
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Uniform rates and group sizes at most `B` imply a cost at most `p B n`. -/
theorem cost_le {p : ℝ} (hp : 0 ≤ p) {B : ℕ} (hB : ∀ j, (Fintype.preimage b {j}).card ≤ B) :
    cost b (fun _ => p) ≤ p * B * Fintype.card ι := by
  calc
    _ ≤ ∑ j, (B : ℝ) * (p * (Fintype.preimage b {j}).card) := by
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
  ∑ E, faultWeight r E * ((2 : ℝ) ^ S.logicalCount (Fintype.preimage b E))⁻¹

omit [Fintype β] in
theorem sites_bounded : PatternLoss.Bounded (Fintype.preimage b) (fun j => (Fintype.preimage b
    {j}).card) where
  empty := sites_empty b
  mono := sites_mono b
  step j E := by
    classical
    rw [← singleton_union, sites_union]
    exact card_union_le _ _

theorem meanLogical_le_cost {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    meanLogical b S r ≤ 2 * cost b r :=
  (sites_bounded b).meanLogical_le_cost S hr hr'

/-- An exact product of the individual Bernoulli factors. The parameter `t` is free
up to `log 2` so one may optimize for a particular set of group sizes and rates. -/
theorem inverseClasses_le_product {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ log 2) :
    inverseClasses b S r ≤ exp (-t * meanLogical b S r) *
      ∏ j, BernoulliLaplace.factor (r j) (t * (2 * (Fintype.preimage b {j}).card)) :=
  (sites_bounded b).inverseClasses_le_product S hr hr' ht ht'

/-- **Exponential converse.** Any certified nonnegative lower bound on mean leakage
gives an exponentially small upper bound when its square dominates the cost. -/
theorem inverseClasses_le_exp {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hl : L ≤ meanLogical b S r) :
    inverseClasses b S r ≤ exp (-(L ^ 2) / (8 * cost b r)) :=
  (sites_bounded b).inverseClasses_le_exp S hr hr' hL hl

end GroupLoss
