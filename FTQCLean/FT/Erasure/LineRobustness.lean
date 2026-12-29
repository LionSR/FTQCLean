/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.LineSparse
import FTQCLean.FT.Erasure.LineUpper

/-!
# Stability of the optimized stabilizer rate under increasing losses

For two ordered laws the change in the optimal finite net logical
count is at most twice the change in expected erasure count. On a line
the per-site loss is at most twice the increase in trigger density wp,
independently of the width and the length of the array.
-/

open Finset PatternLoss Filter
open scoped Topology

namespace PatternLoss

/-- Increasing the loss law costs at most two logical bits per extra
erased qubit. Only the stochastic order of the laws is required. -/
theorem stabilizerOptimum_order {ι Ω Ξ : Type} [Fintype ι] [Fintype Ω] [Fintype Ξ]
    {X : Ω → Finset ι} {Y : Ξ → Finset ι} {u : Ω → ℝ} {v : Ξ → ℝ}
    (ho : ∀ f : Finset ι → ℝ, Monotone f →
      ∑ a, u a * f (X a) ≤ ∑ b, v b * f (Y b)) :
    stabilizerOptimum Y v ≤ stabilizerOptimum X u ∧
    stabilizerOptimum X u - stabilizerOptimum Y v ≤
      2 * (∑ b, v b * (#(Y b) : ℝ) - ∑ a, u a * (#(X a) : ℝ)) := by
  constructor
  · obtain ⟨S, hs⟩ := exists_optimum Y v
    rw [← hs]
    refine le_trans ?_ (le_stabilizerOptimum X u S)
    exact sub_le_sub_left (ho (fun E => (S.logicalCount E : ℝ))
      (fun _ _ h => Nat.cast_le.mpr (S.logicalCount_mono h))) _
  obtain ⟨S, hs⟩ := exists_optimum X u
  have hm : Monotone fun E => 2 * (E.card : ℝ) - S.logicalCount E := by
    intro A B h
    have hl := S.logicalCount_le_add_of_subset h
    have hc := card_le_card h
    have he : 2 * (A.card : ℝ) + S.logicalCount B ≤ 2 * (B.card : ℝ) + S.logicalCount A := by
      exact_mod_cast (show 2 * A.card + S.logicalCount B ≤ 2 * B.card + S.logicalCount A by omega)
    linarith only [he]
  have h := ho _ hm
  simp only [mul_sub, mul_left_comm _ (2 : ℝ), sum_sub_distrib, ← mul_sum] at h
  rw [← hs]
  refine le_trans (sub_le_sub_left (le_stabilizerOptimum Y v S) _) ?_
  unfold netLogical meanLogical
  linarith only [h]

/-- Any common-survivor bound controls the finite stabilizer optimum
without an error term. The optimized net logical count supplies a
feasible test for the common-survivor dual. -/
theorem CommonBound.stabilizerOptimum_le {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {X : Ω → Finset ι} {u : Ω → ℝ} {b : ℝ} (h : CommonBound X u b)
    (h₁ : ∑ a, u a = 1) : stabilizerOptimum X u ≤ b := by
  obtain ⟨S, hs⟩ := exists_optimum X u
  let f (E : Finset ι) : ℝ := S.numLogical - (S.logicalCount E : ℝ)
  have htest (A B) : f A + f B ≤ 2 * (#(A ∪ B)ᶜ : ℝ) * 1 := by
    have ht : Aᶜ ⊆ B ∪ (A ∪ B)ᶜ := by
      intro i hi
      simp only [mem_union, mem_compl] at hi ⊢
      tauto
    have hm := S.logicalCount_mono ht
    have ha := S.logicalCount_add_logicalCount_compl A
    have hb := S.logicalCount_le_add_of_subset (subset_union_left (s₁ := B) (s₂ := (A ∪ B)ᶜ))
    have hc := card_union_le B (A ∪ B)ᶜ
    have he : 2 * (S.numLogical : ℝ) ≤ S.logicalCount A + S.logicalCount B +
        2 * (#(A ∪ B)ᶜ : ℝ) := by
      exact_mod_cast (show 2 * S.numLogical ≤ S.logicalCount A + S.logicalCount B +
        2 * #(A ∪ B)ᶜ by omega)
    unfold f
    linarith only [he]
  rw [← hs]
  simpa only [f, mul_sub, sum_sub_distrib, ← sum_mul, h₁, one_mul, mul_one,
    netLogical, meanLogical] using h f 1 zero_le_one htest

end PatternLoss

namespace HazardLoss.Line

variable {w : ℕ} {p u : ℝ}

/-- Above the covering threshold, only the end strips can contribute
to the finite score. This also controls subsequences of good samples. -/
theorem score_at_coverage (n : ℕ) (hw : 0 < w) (hp' : p ≤ 1)
    (h : 1 ≤ (w + 1 : ℝ) * p) : score n w p ≤ 2 * ((w : ℝ) / n) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine ((commonBound n hw hp' h).stabilizerOptimum_le (sum_faultWeight _)).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) zero_le_two

theorem score_order (n w : ℕ) (hp : 0 ≤ p) (hu : p ≤ u) (hu' : u ≤ 1) :
    score n w u ≤ score n w p ∧ score n w p - score n w u ≤ 2 * (u - p) * w := by
  have ho (f : Finset (Fin n) → ℝ) (hf : Monotone f) :=
    sum_faultWeight_mono (hf.comp (lost_mono (window n w)))
      (fun _ => hp) (fun _ => hu) (fun _ => hu')
  obtain ⟨h₁, h₂⟩ := stabilizerOptimum_order (X := lost (window n w))
    (Y := lost (window n w)) (u := faultWeight fun _ => p) (v := faultWeight fun _ => u) ho
  refine ⟨div_le_div_of_nonneg_right h₁ (by positivity), ?_⟩
  have hδ := sub_nonneg.mpr hu
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [score, Nat.cast_zero, div_zero, sub_self]
    positivity
  rw [expected_card, expected_card, ← sum_sub_distrib] at h₂
  have hd (i : Fin n) :
      rate (window n w) (fun _ => u) i - rate (window n w) (fun _ => p) i ≤ (u - p) * w := by
    rw [rate_uniform _ u rfl, rate_uniform _ p rfl, sub_sub_sub_cancel_left]
    exact (power_cost hu hu' _).trans ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (sub_nonneg.mpr (hu.trans hu')) (sub_le_self _ hp))).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_incident i)) hδ))
  have ht := sum_le_sum (s := univ) fun i _ => hd i
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at ht
  rw [score, score, ← sub_div, div_le_iff₀ (by positivity)]
  linarith only [h₂, ht]

/-- Continuity and monotonicity of the fixed-width capacity, uniformly
in the normalized trigger density. -/
theorem stabilizerRate_order (hw : 0 < w) (hp : 0 ≤ p) (hu : p ≤ u) (hu' : u ≤ 1) :
    stabilizerRate w u ≤ stabilizerRate w p ∧
    stabilizerRate w p - stabilizerRate w u ≤ 2 * (u - p) * w := by
  have h₁ := (stabilizer_limit hw hp (hu.trans hu')).1
  have h₂ := (stabilizer_limit hw (hp.trans hu) hu').1
  exact ⟨le_of_tendsto_of_tendsto h₂ h₁
    (Eventually.of_forall fun n => (score_order n w hp hu hu').1),
    le_of_tendsto (h₁.sub h₂) (Eventually.of_forall fun n => (score_order n w hp hu hu').2)⟩

end HazardLoss.Line
