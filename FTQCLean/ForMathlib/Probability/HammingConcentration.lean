/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.LocalConcentration
import Mathlib.Algebra.BigOperators.Field
import Mathlib.InformationTheory.Hamming
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Local dependence, min-entropy and Hamming distance

For a binary word with closed dependency neighborhoods of size at most `D`,
a point-mass bound `2^k μ(y)^a ≤ 1` implies an expected distance at least
`k log(2) / (4Da)` from every center. It also gives an exponential lower
tail without counting the volume of the ball. The length of the word does
not enter either estimate.
-/

open Finset

namespace Finset.LocalAvoidance

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {μ : (ι → X) → ℝ} {z : ι → X} {N : ι → Finset ι} {p : ι → ℝ} {D k a : ℕ}

/-- Mass of the words agreeing with `z` on every coordinate of `S`. -/
noncomputable def agreementMass (μ : (ι → X) → ℝ) (z : ι → X) (S : Finset ι) : ℝ :=
  ∑ y with ∀ i ∈ S, z i = y i, μ y

@[simp]
theorem agreementMass_empty (μ : (ι → X) → ℝ) (z : ι → X) :
    agreementMass μ z ∅ = ∑ y, μ y := by simp [agreementMass]

private theorem cylinder_bound (hX : Fintype.card X ≤ 2) (hμ : ∀ y, 0 ≤ μ y)
    (hmax : ∀ y, 2 ^ k * μ y ^ a ≤ 1) (L : Finset ι) :
    2 ^ k * agreementMass μ z L ^ a ≤ ((2 : ℝ) ^ ((univ : Finset ι).card - L.card)) ^ a := by
  let B := univ.filter fun y : ι → X => ∀ i ∈ L, z i = y i
  let r (y : ι → X) (i : ↥(Lᶜ)) := y i
  have hc : B.card ≤ 2 ^ ((univ : Finset ι).card - L.card) := by
    have hr : Set.InjOn r B := by
      intro y hy w hw he
      funext i
      by_cases hi : i ∈ L
      · exact ((mem_filter.1 hy).2 i hi).symm.trans ((mem_filter.1 hw).2 i hi)
      · exact congrFun he ⟨i, mem_compl.2 hi⟩
    have hle := card_le_card_of_injOn (t := univ) r (fun _ _ => mem_univ _) hr
    rw [card_univ, Fintype.card_fun, Fintype.card_coe, card_compl] at hle
    exact hle.trans (by rw [card_univ]; exact Nat.pow_le_pow_left hX _)
  obtain ⟨y, _, hy⟩ := exists_max_image univ μ ⟨z, mem_univ _⟩
  have hm : agreementMass μ z L ≤ (B.card : ℝ) * μ y := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun w _ => hy w (mem_univ _)
  calc
    _ ≤ 2 ^ k * ((B.card : ℝ) * μ y) ^ a := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun w _ => hμ w) hm a) (by positivity)
    _ = (B.card : ℝ) ^ a * (2 ^ k * μ y ^ a) := by rw [mul_pow, mul_left_comm]
    _ ≤ (B.card : ℝ) ^ a := mul_le_of_le_one_right (by positivity) (hmax y)
    _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hc) _

/-- Average joint success over a random subset of the selected coordinates.
Each disagreement on those coordinates must be untested. -/
theorem halfMoment_agreementMass_on (μ : (ι → X) → ℝ) (z : ι → X) (I : Finset ι) :
    halfMoment (agreementMass μ z) I = ∑ y, μ y / 2 ^ #{i ∈ I | z i ≠ y i} := by
  unfold halfMoment agreementMass
  simp only [sum_filter]
  rw [Finset.sum_comm, Finset.sum_div]
  refine sum_congr rfl fun y _ => ?_
  let A := I.filter fun i => z i = y i
  have hA : A.card + #{i ∈ I | z i ≠ y i} = I.card :=
    card_filter_add_card_filter_not (fun i => z i = y i)
  have hs : I.powerset.filter (fun T => ∀ i ∈ T, z i = y i) = A.powerset := by
    ext T
    simp only [mem_filter, mem_powerset, Finset.subset_iff, A]
    exact ⟨fun h i hi => ⟨h.1 hi, h.2 i hi⟩, fun h => ⟨fun i hi => (h hi).1,
      fun i hi => (h hi).2⟩⟩
  rw [← sum_filter, hs, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← hA, pow_add, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ A.card ≠ 0)]

/-- With all coordinates available for sampling this is the probability
generating function of the Hamming distance evaluated at one half. -/
theorem halfMoment_agreementMass (μ : (ι → X) → ℝ) (z : ι → X) :
    halfMoment (agreementMass μ z) univ = ∑ y, μ y / 2 ^ hammingDist z y :=
  halfMoment_agreementMass_on μ z univ

/-- **Length-free Hamming tail from small atoms.** The tolerated radius is
paid once in the exponent, without a logarithmic factor in the word length. -/
theorem hammingBall_le (h : LocalAvoidance (agreementMass μ z) N p)
    (hX : Fintype.card X ≤ 2) (hμ : ∀ y, 0 ≤ μ y) (h0 : ∑ y, μ y = 1)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (hi : ∀ i, i ∈ N i)
    (hmax : ∀ y, 2 ^ k * μ y ^ a ≤ 1) (b : ℕ) :
    2 ^ k * ((∑ y with hammingDist z y ≤ b, μ y) / 2 ^ b) ^ (D * (8 * D) * a) ≤ 1 := by
  have hm := h.mul_halfMoment_pow_le ((agreementMass_empty _ _).trans h0) hd hn hi univ
    (fun L _ => cylinder_bound hX hμ hmax L)
  rw [halfMoment_agreementMass] at hm
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (sum_nonneg fun y _ => hμ y) (by positivity)) ?_ _) (by positivity)) hm
  rw [sum_div, sum_filter]
  refine sum_le_sum fun y _ => ?_
  split
  · rename_i hy
    exact div_le_div_of_nonneg_left (hμ _) (by positivity) (pow_le_pow_right₀ (by norm_num) hy)
  · exact div_nonneg (hμ _) (by positivity)

/-- The mean number of failed coordinates is the sum of their marginal
failure probabilities. -/
theorem sum_hammingDist_eq (h : LocalAvoidance (agreementMass μ z) N p)
    (h0 : ∑ y, μ y = 1) :
    ∑ y, μ y * (hammingDist z y : ℝ) = ∑ i, (1 - p i) := by
  simp only [hammingDist, ← sum_boole, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he := h.remote i ∅ (by simp)
  rw [agreementMass_empty, h0, mul_one] at he
  rw [← he, ← h0]
  simp only [agreementMass, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hi : z i = y i <;> simp [hi, h0]

/-- **Mean Hamming distance from min-entropy.** The dependence on closed
neighborhood size is linear. In particular the lower bound has no dependence
on the size of the ambient register. -/
theorem log_two_mul_le_mean (h : LocalAvoidance (agreementMass μ z) N p)
    (hX : Fintype.card X ≤ 2) (hμ : ∀ y, 0 ≤ μ y) (h0 : ∑ y, μ y = 1)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D)
    (hmax : ∀ y, 2 ^ k * μ y ^ a ≤ 1) :
    k * Real.log 2 ≤ 4 * (D : ℝ) * a * ∑ y, μ y * (hammingDist z y : ℝ) := by
  have hm := (agreementMass_empty μ z).trans h0
  have hl := h.le_prod_pow hm hd hn univ (fun L _ => cylinder_bound hX hμ hmax L)
  rw [← Real.log_pow, Real.log_le_iff_le_exp (by positivity), h.sum_hammingDist_eq h0]
  have he : 4 * (D : ℝ) * a * ∑ i, (1 - p i) =
      a * ∑ i, 4 * (D : ℝ) * (1 - p i) := by rw [← Finset.mul_sum]; ring
  rw [he, Real.exp_natCast_mul, Real.exp_sum]
  refine hl.trans (pow_le_pow_left₀ (prod_nonneg fun i _ => ?_)
    (prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)) _)
  · have := sub_nonneg.2 (h.marginal_mem hm i).2
    positivity
  · have := sub_nonneg.2 (h.marginal_mem hm i).2
    positivity
  · rw [add_comm]
    exact Real.add_one_le_exp _

end Finset.LocalAvoidance
