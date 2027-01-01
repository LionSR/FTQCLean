/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Pattern.Rank
import FTQCLean.FT.Noise.TailBounds.BernoulliLaplace

/-!
# Exponential bounds for monotone flagged losses

Adding a trigger that increases the loss set by at most b sites can
expose at most 2b further logical Pauli bits. A negative Laplace
transform then translates mean leakage into an upper bound on the
average inverse number of logical classes.
-/

open Finset Real

namespace PatternLoss

/-- Mean inverse number of logical Pauli classes, for an arbitrary law. -/
noncomputable def inverseClasses {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (loss : Ω → Finset ι) (S : StabCode ι) (p : Ω → ℝ) : ℝ :=
  ∑ a, p a * ((2 : ℝ) ^ S.logicalCount (loss a))⁻¹

private theorem inv_le_exp {t : ℝ} (ht : t ≤ log 2) (d : ℕ) :
    ((2 : ℝ) ^ d)⁻¹ ≤ exp (-t * d) := by
  rw [show ((2 : ℝ) ^ d)⁻¹ = exp (-log 2 * d) by
    rw [neg_mul, exp_neg, mul_comm, exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)]]
  exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg ht) (by positivity))

/-- The negative exponential transform bounds the inverse number of
classes at every parameter up to log 2. -/
theorem inverseClasses_le_laplace {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (loss : Ω → Finset ι) (S : StabCode ι) {w : Ω → ℝ} (hw : ∀ a, 0 ≤ w a)
    {t : ℝ} (ht : t ≤ log 2) :
    inverseClasses loss S w ≤ ∑ a, w a * exp (-t * S.logicalCount (loss a)) :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (inv_le_exp ht _) (hw a)

variable {ι β : Type*} [DecidableEq β] {loss : Finset β → Finset ι} {b : β → ℕ}

/-- A deterministic growth bound for each trigger. -/
structure Bounded (loss : Finset β → Finset ι) (b : β → ℕ) : Prop where
  empty : loss ∅ = ∅
  mono : Monotone loss
  step : ∀ j E, (loss (insert j E)).card ≤ b j + (loss E).card

/-- Sum of squared trigger sizes weighted by their individual rates. -/
noncomputable def cost [Fintype β] (b : β → ℕ) (r : β → ℝ) : ℝ :=
  ∑ j, r j * (b j : ℝ) ^ 2

namespace Bounded

variable (h : Bounded loss b)

include h in
theorem card_le (E : Finset β) : (loss E).card ≤ ∑ j ∈ E, b j := by
  induction E using Finset.induction_on with
  | empty => simp [h.empty]
  | @insert i E hi ih =>
    rw [sum_insert hi]
    exact (h.step i E).trans (Nat.add_le_add_left ih _)

variable [Fintype β]

include h in
theorem expected_card_le {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    ∑ E, faultWeight r E * (loss E).card ≤ ∑ j, r j * b j := by
  calc
    _ ≤ ∑ E, faultWeight r E * ∑ j ∈ E, (b j : ℝ) := by
      exact sum_le_sum fun E _ => mul_le_mul_of_nonneg_left
        (by exact_mod_cast h.card_le E) (faultWeight_nonneg hr hr' E)
    _ = _ := by
      have he (E : Finset β) : ∑ j ∈ E, (b j : ℝ) =
          ∑ j, if j ∈ E then (b j : ℝ) else 0 := by simp
      simp_rw [he, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp_rw [mul_ite, mul_zero, ← sum_filter, ← sum_mul]
      congr 1
      simpa only [singleton_subset_iff, prod_singleton] using sum_faultWeight_superset r {j}

variable [Fintype ι] (S : StabCode ι)

include h in
theorem meanLogical_le_cost {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1) :
    meanLogical loss S (faultWeight r) ≤ 2 * cost b r := by
  calc
    _ ≤ 2 * ∑ E, faultWeight r E * (loss E).card := by
      rw [mul_sum]
      refine sum_le_sum fun E _ => ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast S.logicalCount_le (loss E))
        (faultWeight_nonneg hr hr' E)
    _ ≤ 2 * ∑ j, r j * b j := mul_le_mul_of_nonneg_left (h.expected_card_le hr hr') (by norm_num)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hr j)
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (b j)

include h in
omit [Fintype β] in
private theorem logical_step (j : β) (E : Finset β) :
    0 ≤ (S.logicalCount (loss (insert j E)) : ℝ) - S.logicalCount (loss E) ∧
      (S.logicalCount (loss (insert j E)) : ℝ) - S.logicalCount (loss E) ≤ 2 * b j := by
  have he := h.mono (subset_insert j E)
  have hc := h.step j E
  refine ⟨sub_nonneg.2 (Nat.cast_le.2 (S.logicalCount_mono he)), sub_le_iff_le_add'.2 ?_⟩
  have h' := S.logicalCount_le_add_of_subset he
  exact_mod_cast (show S.logicalCount (loss (insert j E)) ≤
    S.logicalCount (loss E) + 2 * b j by omega)

include h in
/-- An exact product of the individual Bernoulli factors. The parameter `t` is free
up to `log 2` so one may optimize for a particular set of group sizes and rates. -/
theorem inverseClasses_le_product {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ log 2) :
    inverseClasses loss S (faultWeight r) ≤
      exp (-t * meanLogical loss S (faultWeight r)) *
      ∏ j, BernoulliLaplace.factor (r j) (t * (2 * b j)) := by
  apply le_trans _ (BernoulliLaplace.sum_exp_le hr hr' (f := fun E =>
    (S.logicalCount (loss E) : ℝ)) (h.logical_step S) ht)
  exact inverseClasses_le_laplace loss S (faultWeight_nonneg hr hr') ht'

include h in
/-- **Exponential converse.** Any certified nonnegative lower bound on mean leakage
gives an exponentially small upper bound when its square dominates the cost. -/
theorem inverseClasses_le_exp {r : β → ℝ} (hr : ∀ j, 0 ≤ r j) (hr' : ∀ j, r j ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hl : L ≤ meanLogical loss S (faultWeight r)) :
    inverseClasses loss S (faultWeight r) ≤
      exp (-(L ^ 2) / (8 * cost b r)) := by
  let t := L / (4 * cost b r)
  have hc : 0 ≤ cost b r := sum_nonneg fun j _ => mul_nonneg (hr j) (sq_nonneg _)
  have ht : 0 ≤ t := div_nonneg hL (by positivity)
  have ht' : t ≤ log 2 := by
    apply le_trans (b := 1 - (2 : ℝ)⁻¹) _ (one_sub_inv_le_log_of_pos (by norm_num))
    rcases hc.eq_or_lt with h₀ | h₁
    · simp [t, ← h₀]
      norm_num
    · apply (div_le_iff₀ (by positivity : 0 < 4 * cost b r)).2
      linarith [h.meanLogical_le_cost S hr hr']
  have hm := BernoulliLaplace.sum_exp_le_quadratic hr hr'
    (f := fun E => (S.logicalCount (loss E) : ℝ)) (h.logical_step S) ht
  have hs : ∑ j, r j * (2 * b j : ℝ) ^ 2 = 4 * cost b r := by
    rw [cost, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [hs] at hm
  apply le_trans _ (hm.trans (exp_le_exp.2 ?_))
  · exact inverseClasses_le_laplace loss S (faultWeight_nonneg hr hr') ht'
  · apply le_trans (add_le_add_left (mul_le_mul_of_nonpos_left hl (neg_nonpos.2 ht)) _)
    rcases hc.eq_or_lt with h₀ | h₁
    · simp [t, ← h₀]
    · unfold t
      apply le_of_eq
      field_simp
      ring

end Bounded

end PatternLoss
