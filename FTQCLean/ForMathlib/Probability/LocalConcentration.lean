/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.LocalAvoidance
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Charging reliable tests and averaging joint success

For locally dependent tests, requiring all the reliable ones to pass
costs at most a product of factors linear in their failure probabilities.
The corresponding average over subsets factors over remote coordinates.
-/

open Finset

namespace Finset.LocalAvoidance

variable {ι : Type*} [DecidableEq ι]
    {F : Finset ι → ℝ} {N : ι → Finset ι} {p : ι → ℝ} {D : ℕ}

theorem marginal_mem (h : LocalAvoidance F N p) (h0 : F ∅ = 1) (i : ι) :
    0 ≤ p i ∧ p i ≤ 1 := by
  have he := h.remote i ∅ (by simp)
  rw [h0, mul_one] at he
  rw [← he, ← h0]
  exact ⟨h.nonneg _, h.antitone (empty_subset _)⟩

/-- The joint cost of requiring all reliable tests, charged according
to their individual failure rates. -/
theorem reliable_cost (h : LocalAvoidance F N p) (h0 : F ∅ = 1)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (S : Finset ι)
    (hl : ∀ i ∈ S, 4 * (D : ℝ) * (1 - p i) ≤ 1) :
    1 ≤ F S * ∏ i ∈ S, (1 + 4 * (1 - p i)) := by
  have hD : (1 : ℝ) ≤ D := by exact_mod_cast hd
  have hp (i : ι) : 0 ≤ 1 - p i := sub_nonneg.2 (h.marginal_mem h0 i).2
  induction S using Finset.induction_on with
  | empty => simp [h0]
  | insert i S hi ih =>
    have hs := subset_insert i S
    have hf := h.conditional_le h0 hd hn hl S hs i
    have hle : 4 * (1 - p i) ≤ 1 := by
      linarith [hl i (mem_insert_self _ _), mul_le_mul_of_nonneg_right hD (hp i)]
    have he : F S ≤ F (insert i S) * (1 + 4 * (1 - p i)) := by
      have h1 := mul_le_mul_of_nonneg_left hf
        (show 0 ≤ 1 + 4 * (1 - p i) by linarith [hp i])
      have h2 := mul_le_mul_of_nonneg_right hle
        (mul_nonneg (hp i) (h.nonneg S))
      linarith
    rw [prod_insert hi, ← mul_assoc]
    exact (ih (fun j hj => hl j (hs hj))).trans (mul_le_mul_of_nonneg_right he
      (prod_nonneg fun j _ => by linarith [hp j]))

/-- Average joint success over uniformly sampled subsets. For binary outcomes
this is the generating function of the number of failures evaluated at `1/2`. -/
noncomputable def halfMoment (F : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  (∑ T ∈ S.powerset, F T) / 2 ^ S.card

theorem halfMoment_remote (h : LocalAvoidance F N p)
    (i : ι) (S : Finset ι) (hi : i ∉ S) (hs : Disjoint S (N i)) :
    halfMoment F (insert i S) = (1 + p i) / 2 * halfMoment F S := by
  have he (T : Finset ι) (ht : T ∈ S.powerset) : F (insert i T) = p i * F T :=
    h.remote i T (hs.mono_left (mem_powerset.1 ht))
  rw [halfMoment, halfMoment, sum_powerset_insert hi, card_insert_of_notMem hi, pow_succ,
    sum_congr rfl he, ← Finset.mul_sum]
  ring

end Finset.LocalAvoidance
