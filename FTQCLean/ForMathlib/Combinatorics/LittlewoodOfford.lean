/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Littlewood–Offord problem

**Theorem** (`LittlewoodOfford.card_le`, Erdős 1945). Let `a₁, …, aₙ` be reals with `|aᵢ| ≥ 1`.
Then for every open interval `(x, x + 2)` at most `C(n, ⌊n/2⌋)` of the `2ⁿ` signed sums
`∑ ±aᵢ` lie in it. The bound is attained by `aᵢ = 1`.

**Proof.** Encode a choice of signs by the set `I` of plus signs, so that the signed sum is
`S(I) = ∑_{i ∈ I} aᵢ - ∑_{i ∉ I} aᵢ`. Flipping the membership of the indices with `aᵢ < 0`
reduces to `aᵢ ≥ 1` (`LittlewoodOfford.signedSum_flip`). Then `I ⊊ J` gives
`S(J) - S(I) = 2 ∑_{J \ I} aᵢ ≥ 2`, so the sets with `S(I) ∈ (x, x + 2)` form an antichain, and
Sperner's theorem applies.

## References

* P. Erdős, *On a lemma of Littlewood and Offord*, Bull. Amer. Math. Soc. 51 (1945).
-/

open Finset

namespace LittlewoodOfford

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed sum with plus signs on `I`. -/
def signedSum (a : ι → ℝ) (I : Finset ι) : ℝ := ∑ i ∈ I, a i - ∑ i ∈ Iᶜ, a i

theorem signedSum_eq (a : ι → ℝ) (I : Finset ι) :
    signedSum a I = ∑ i, (if i ∈ I then a i else -a i) := by
  rw [signedSum, sum_ite, sum_neg_distrib, ← sub_eq_add_neg]
  congr 1 <;> congr 1 <;> ext i <;> simp

/-- Flipping the indices with negative weight. -/
noncomputable def flip (a : ι → ℝ) (I : Finset ι) : Finset ι :=
  univ.filter fun i => (i ∈ I ↔ 0 ≤ a i)

theorem signedSum_flip (a : ι → ℝ) (I : Finset ι) :
    signedSum (fun i => |a i|) (flip a I) = signedSum a I := by
  rw [signedSum_eq, signedSum_eq]
  refine sum_congr rfl fun i _ => ?_
  simp only [flip, mem_filter, mem_univ, true_and]
  by_cases hi : i ∈ I <;> by_cases ha : 0 ≤ a i <;>
    simp [hi, ha, abs_of_nonneg, abs_of_neg, not_le.mp]

theorem flip_injective (a : ι → ℝ) : Function.Injective (flip a) := by
  intro I J h
  ext i
  have := congrArg (i ∈ ·) h
  simp only [flip, mem_filter, mem_univ, true_and, eq_iff_iff] at this
  tauto

/-- With weights at least `1`, the sums of nested sets differ by at least `2`. -/
theorem add_two_le {b : ι → ℝ} (hb : ∀ i, 1 ≤ b i) {I J : Finset ι} (hIJ : I ⊆ J) (hne : I ≠ J) :
    signedSum b I + 2 ≤ signedSum b J := by
  obtain ⟨j, hjJ, hjI⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hIJ, hne⟩)
  have key : signedSum b J - signedSum b I = 2 * ∑ i ∈ J \ I, b i := by
    rw [signedSum_eq, signedSum_eq, ← sum_sub_distrib, mul_sum]
    rw [← sum_subset (subset_univ (J \ I))]
    · refine sum_congr rfl fun i hi => ?_
      obtain ⟨hiJ, hiI⟩ := mem_sdiff.mp hi
      simp [hiJ, hiI]; ring
    · intro i _ hi
      rw [mem_sdiff, not_and, not_not] at hi
      by_cases hiJ : i ∈ J
      · simp [hiJ, hi hiJ]
      · have hiI : i ∉ I := fun h => hiJ (hIJ h)
        simp [hiJ, hiI]
  have : 1 ≤ ∑ i ∈ J \ I, b i :=
    (hb j).trans (single_le_sum (fun i _ => (zero_le_one.trans (hb i))) (mem_sdiff.mpr ⟨hjJ, hjI⟩))
  linarith

/-- **Erdős's Littlewood–Offord theorem.** -/
theorem card_le (a : ι → ℝ) (ha : ∀ i, 1 ≤ |a i|) (x : ℝ) :
    #(univ.filter fun I : Finset ι => x < signedSum a I ∧ signedSum a I < x + 2) ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) := by
  set 𝒜 := univ.filter fun I : Finset ι => x < signedSum a I ∧ signedSum a I < x + 2
  rw [← card_image_of_injective 𝒜 (flip_injective a)]
  refine IsAntichain.sperner fun I hI J hJ hne hIJ => ?_
  simp only [coe_image, Set.mem_image, mem_coe, 𝒜, mem_filter, mem_univ, true_and] at hI hJ
  obtain ⟨I, ⟨hI1, hI2⟩, rfl⟩ := hI
  obtain ⟨J, ⟨hJ1, hJ2⟩, rfl⟩ := hJ
  have := add_two_le (b := fun i => |a i|) ha hIJ hne
  rw [signedSum_flip, signedSum_flip] at this
  linarith

end LittlewoodOfford
