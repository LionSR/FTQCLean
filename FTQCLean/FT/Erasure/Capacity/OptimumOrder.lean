/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.RestrictionFidelity
import FTQCLean.Quantum.Channel.Erasure.Overlap

/-!
# Comparison principles for finite stabilizer optima

Increasing losses costs at most twice the difference in mean erasure
counts. The net logical count itself supplies a feasible dual test for
the common-survivor converse.
-/

open Finset

namespace PatternLoss

/-- The difference between two bits per erased site and the erased
logical dimension is monotone, even for a degenerate code. -/
theorem logicalSlack_mono {ι : Type*} [Fintype ι] (S : StabCode ι) :
    Monotone fun E => 2 * (E.card : ℝ) - S.logicalCount E := by
  intro A B h
  have hl := S.logicalCount_le_add_of_subset h
  have hc := card_le_card h
  have he : 2 * (A.card : ℝ) + S.logicalCount B ≤ 2 * (B.card : ℝ) + S.logicalCount A := by
    exact_mod_cast (show 2 * A.card + S.logicalCount B ≤ 2 * B.card + S.logicalCount A by omega)
  linarith only [he]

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
  have h := ho _ (logicalSlack_mono S)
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
