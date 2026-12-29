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
# Joint success for Hamming tests

Restricting the sampled tests to a set of coordinates gives the moment
of the restricted Hamming distance. Summing all marginals recovers
the global mean.
-/

open Finset

namespace Finset.LocalAvoidance

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {μ : (ι → X) → ℝ} {z : ι → X} {N : ι → Finset ι} {p : ι → ℝ}

/-- Mass of the words agreeing with `z` on every coordinate of `S`. -/
noncomputable def agreementMass (μ : (ι → X) → ℝ) (z : ι → X) (S : Finset ι) : ℝ :=
  ∑ y with ∀ i ∈ S, z i = y i, μ y

@[simp]
theorem agreementMass_empty (μ : (ι → X) → ℝ) (z : ι → X) :
    agreementMass μ z ∅ = ∑ y, μ y := by simp [agreementMass]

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

end Finset.LocalAvoidance
