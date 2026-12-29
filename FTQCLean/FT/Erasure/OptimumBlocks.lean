/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.OptimumOrder
import FTQCLean.Stabilizer.LogicalCopies
import FTQCLean.Stabilizer.LDPC.Padding

/-!
# Lifting an advantage over the bare erasure rate

Ignore any losses crossing between blocks. If each remaining block has
the reference distribution then repeated use of a reference code loses
at most two logical bits per additional erasure. This controls all the
extra losses simultaneously, with no independence assumption.
-/

open Finset

namespace PatternLoss

variable {ι κ ν Ω Ξ : Type} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype Ω] [Fintype Ξ]
    {X : Ω → Finset ι} {Y : Ξ → Finset ν} {u : Ω → ℝ} {v : Ξ → ℝ}

private theorem sum_slices (A : Finset (ι × κ)) [DecidableEq ι] [DecidableEq κ] :
    ∑ k : κ, #{i | (i, k) ∈ A} = A.card := by
  have h : A = univ.filter fun x => x ∈ A := by simp
  conv_rhs => rw [h]
  simp only [card_filter, Fintype.sum_prod_type_right]

/-- Pack identical reference laws into a larger array. Their marginals
are exact, but the joint law may be arbitrarily correlated. The price
of crossing the block boundaries is at most twice the increase in mean
erased sites, including losses outside the packed region. -/
theorem stabilizerOptimum_blocks (e : ι × κ ↪ ν) (B : κ → Ξ → Finset ι)
    (hv : ∀ a, 0 ≤ v a)
    (hsub : ∀ k a i, i ∈ B k a → e (i, k) ∈ Y a)
    (hmarg : ∀ k (f : Finset ι → ℝ), ∑ a, v a * f (B k a) = ∑ b, u b * f (X b)) :
    Fintype.card κ * (stabilizerOptimum X u + 2 * ∑ b, u b * (#(X b) : ℝ)) ≤
      stabilizerOptimum Y v + 2 * ∑ a, v a * (#(Y a) : ℝ) := by
  classical
  obtain ⟨S, hs⟩ := exists_optimum X u
  obtain ⟨T, _, _, ht, he⟩ := StabCode.Padding.exists_placement e
    (S.copies κ).boundedChecks_of_rank (S.copies κ).distGE_one
  let f (E : Finset ι) := 2 * (E.card : ℝ) - S.logicalCount E
  have hpoint (a) : ∑ k, f (B k a) ≤ 2 * (#(Y a) : ℝ) - T.logicalCount (Y a) := by
    let A := (Y a).preimage e e.injective.injOn
    have hle : A.card ≤ (Y a).card := by
      unfold A
      rw [card_preimage]
      exact card_filter_le _ _
    have hsub' (k) : B k a ⊆ ({i | (i, k) ∈ A} : Finset ι) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, mem_preimage.mpr (hsub k a i hi)⟩
    refine (sum_le_sum (s := univ) fun k _ => logicalSlack_mono S (hsub' k)).trans ?_
    rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_slices, ← Nat.cast_sum,
      he, StabCode.logicalCount_copies]
    exact sub_le_sub (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) zero_le_two) le_rfl
  have h : ∑ k, ∑ a, v a * f (B k a) ≤
      ∑ a, v a * (2 * (#(Y a) : ℝ) - T.logicalCount (Y a)) := by
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hpoint a) (hv a)
  simp only [hmarg _ f, sum_const, nsmul_eq_mul, card_univ] at h
  simp only [f, mul_sub, sum_sub_distrib,
    mul_left_comm _ (2 : ℝ), ← mul_sum] at h
  rw [StabCode.numLogical_copies] at ht
  have hk : (T.numLogical : ℝ) = Fintype.card κ * (S.numLogical : ℝ) := by exact_mod_cast ht
  have hopt := le_stabilizerOptimum Y v T
  rw [← hs]
  unfold netLogical meanLogical at hopt ⊢
  linarith only [h, hk, hopt]

end PatternLoss
