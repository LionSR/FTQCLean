/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.CollisionBound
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

open Real

/-- The sum of pairwise incidences is at most twice the number of
incidences with a fixed center. The mean estimate pays only for the
sites hit per erroneous coordinate. The tail estimate pays the conflict
degree on the probability exponent. -/
theorem CollisionBound.hamming [DecidableEq κ] [Fintype X] {D p g k : ℕ}
    {F : κ → Finset ι} {μ : (κ → X) → ℝ}
    (h : CollisionBound μ (fun y z => ((diffSites F y z).card : ℝ) / D)
      (2 ^ k) (3 * D * p))
    (hμ : ∀ y, 0 ≤ μ y) (h1 : ∑ y, μ y = 1) (hD : 0 < D) (hp : 0 < p)
    (hF : ∀ j, (F j).card ≤ g) (x : κ → X) :
    k * log 2 ≤ 6 * (p : ℝ) * g * (∑ y, μ y * hammingDist x y) ∧
      ∀ r b : ℕ, 3 * p * (D * r + 3 * g * b) ≤ k →
        2 ^ r * (∑ y with hammingDist x y ≤ b, μ y) ≤ 1 := by
  have hs (y z) : (diffSites F y z).card ≤ g * hammingDist x y + g * hammingDist x z :=
    ((card_le_card (diffSites_triangle F x y z)).trans (card_union_le _ _)).trans
      (Nat.add_le_add (card_diffSites_le hF x y) (card_diffSites_le hF x z))
  have hD' : 0 < (D : ℝ) := by positivity
  constructor
  · have he := h.log_le_mean hμ (by positivity) h1
    rw [Real.log_pow] at he
    have hmean : (∑ y, μ y * ∑ z, μ z * ((diffSites F y z).card / (D : ℝ))) ≤
        2 * g / (D : ℝ) * ∑ y, μ y * hammingDist x y := by
      let c (y) := ((g : ℝ) / D) * hammingDist x y
      have hle (y z) : (diffSites F y z).card / (D : ℝ) ≤ c y + c z := by
        have hh : ((diffSites F y z).card : ℝ) ≤
            (g : ℝ) * hammingDist x y + g * hammingDist x z := by exact_mod_cast hs y z
        refine (div_le_div_of_nonneg_right hh hD'.le).trans_eq ?_
        unfold c
        ring
      refine (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_left (hle y z) (hμ z)) (hμ y)).trans_eq ?_
      simp only [mul_add, sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
      simp only [c, mul_left_comm (μ _), ← Finset.mul_sum]
      ring
    refine he.trans ((mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)).trans_eq ?_)
    push_cast
    field_simp
    ring
  · intro r b hk
    have hr : ((3 * D * p : ℕ) : ℝ) *
        (r * log 2 + (2 * (g : ℝ) * b) / D) ≤ log (2 ^ k) := by
      have hk' : 3 * (p : ℝ) * (D * r + 3 * (g : ℝ) * b) ≤ k := by exact_mod_cast hk
      have hlog : (2 : ℝ) ≤ 3 * log 2 := by linarith [Real.log_two_gt_d9]
      rw [log_pow]
      push_cast
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hk' (by linarith : 0 ≤ log 2))
      rw [mul_add, ← mul_div_assoc,
        show 3 * (D : ℝ) * p * (2 * g * b) / D = 3 * p * (g : ℝ) * b * 2 by
          field_simp]
      linarith [mul_le_mul_of_nonneg_left hlog
        (by positivity : (0 : ℝ) ≤ 3 * (p : ℝ) * g * b)]
    have ht (y) (hy : hammingDist x y ≤ b) (z) (hz : hammingDist x z ≤ b) :
        ((diffSites F y z).card : ℝ) / D ≤ 2 * g * (b : ℝ) / D := by
      refine div_le_div_of_nonneg_right ?_ hD'.le
      exact_mod_cast (hs y z).trans ((Nat.add_le_add (Nat.mul_le_mul_left g hy)
        (Nat.mul_le_mul_left g hz)).trans_eq (by ring))
    have hh := h.mul_mass_le hμ (by positivity) (by positivity)
      (univ.filter fun y => hammingDist x y ≤ b)
      (fun y hy z hz => ht y (mem_filter.1 hy).2 z (mem_filter.1 hz).2) hr
    rwa [exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2)] at hh

end Finset
