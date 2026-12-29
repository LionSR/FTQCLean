/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.IndependentSampling
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fintype.Pi

/-!
# Sampling the coordinates that distinguish two words

For each coordinate of an outcome, specify a set of sites that can
disturb it. For a pair of outcomes, count each site only once, even if
it can disturb several of the differing coordinates. The hard-core law
avoids the union with probability at least exponential in this count.
Thus average collision probabilities on the disturbed coordinates control
a Laplace transform of the distance between two independent outcomes.
-/

namespace Finset

variable {ι κ X : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq X]

/-- Sites incident to at least one differing coordinate. -/
def diffSites (F : κ → Finset ι) (y z : κ → X) : Finset ι :=
  (univ.filter fun a => y a ≠ z a).biUnion F

theorem card_diffSites_le {F : κ → Finset ι} {b : ℕ} (h : ∀ a, (F a).card ≤ b)
    (y z : κ → X) : (diffSites F y z).card ≤ b * hammingDist y z := by
  refine card_biUnion_le.trans ((sum_le_sum fun a _ => h a).trans ?_)
  rw [sum_const, smul_eq_mul, mul_comm]
  exact le_rfl

theorem diffSites_triangle (F : κ → Finset ι) (x y z : κ → X) :
    diffSites F y z ⊆ diffSites F x y ∪ diffSites F x z := by
  intro i hi
  obtain ⟨a, ha, hi'⟩ := mem_biUnion.1 hi
  have hne := (mem_filter.1 ha).2
  by_cases h : x a = y a
  · exact mem_union_right _ (mem_biUnion.2
      ⟨a, mem_filter.2 ⟨mem_univ _, h.symm ▸ hne⟩, hi'⟩)
  · exact mem_union_left _ (mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ _, h⟩, hi'⟩)

namespace CompatibleSampling

variable [Fintype ι] {R : ι → ι → Prop} {D : ℕ} {w : Finset ι → ℝ}

/-- A lower bound for avoiding an arbitrary set under the same sampling
law that controls the probability of matching a partial test. -/
theorem exp_le_miss (h : CompatibleSampling univ R D w) (F : Finset ι) :
    Real.exp (-(F.card : ℝ) / D) ≤
      ∑ I ∈ (univ : Finset ι).powerset with Disjoint I F, w I := by
  have he : (univ.powerset.filter fun I => Disjoint I F) = Fᶜ.powerset := by
    ext I
    simp [disjoint_left, subset_iff]
  have hh := h.avoid_lower Fᶜ (subset_univ _)
  rw [card_univ, card_compl, Nat.sub_sub_self F.card_le_univ] at hh
  rw [he, neg_div, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _),
    mul_comm _ (Real.exp _)]
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun I _ => h.nonneg I))
  rw [div_eq_mul_inv, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) ((add_comm _ _).le.trans (Real.add_one_le_exp _)) _

/-- Average collision mass for independent words, reading just the
coordinates touched by the sampled sites. Weights need not sum to one. -/
theorem pair_exp_le (h : CompatibleSampling univ R D w)
    {μ : (κ → X) → ℝ} [Fintype X] [DecidableEq κ] (hμ : ∀ y, 0 ≤ μ y) (F : κ → Finset ι) :
    (∑ y, μ y * ∑ z, μ z * Real.exp (-((diffSites F y z).card : ℝ) / D)) ≤
      ∑ I ∈ (univ : Finset ι).powerset, w I *
        (∑ y, μ y * ∑ z with Disjoint I (diffSites F y z), μ z) := by
  simp only [Finset.mul_sum, sum_filter]
  rw [sum_comm (s := (univ : Finset ι).powerset)]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm (s := (univ : Finset ι).powerset)]
  refine sum_le_sum fun z _ => ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.exp_le_miss (diffSites F y z)) (hμ z)) (hμ y)).trans_eq ?_
  rw [sum_filter, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun I _ => ?_
  split <;> ring

end CompatibleSampling
end Finset
