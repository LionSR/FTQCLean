/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import QICLean.Channel.POVM.Helstrom
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Total variation distance of finite probability distributions

A probability distribution on a finite type `α` is a function `α → ℝ` with nonnegative values
that sum to one (`IsProbDist`). The distance between two such distributions is QICLean's
`totalVariationDistance` (`QICLean/Channel/POVM/Helstrom.lean`), half the `ℓ¹` distance; QICLean
also has its symmetry, nonnegativity and the event bound
`abs_eventDifference_le_totalVariationDistance`. This file adds the lemmas FTQCLean needs that
QICLean does not have yet; they are to move upstream to QICLean, next to the definition
(`QICLean/Channel/POVM/Helstrom.lean`, or a new `QICLean/Probability/TotalVariation.lean`
together with `IsProbDist`).

**Convention.** The factor `1 / 2` is the one of Gottesman, eq. (14.59) (the statistical
distance). Mathlib's `MeasureTheory.tvDist` of two finite measures carries no such factor: on
two probability measures with disjoint supports it takes the value `2`, where
`totalVariationDistance` takes the value `1`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3.2
(eq. (14.59)).

## Main definitions

* `IsProbDist d`: the function `d` on a finite type is a probability distribution.

## Main statements

* `totalVariationDistance_triangle`, `totalVariationDistance_le_one`: metric properties.
* `totalVariationDistance_map_le`: taking the image under a map of the outcomes does not
  increase the distance.
* `totalVariationDistance_mixture_le`: a mixture whose components agree with `e` outside a bad
  set of indices is within the weight of the bad set of `e`.
-/

open Finset

variable {α β ι : Type*} [Fintype α]

/-- A real function on a finite type is a probability distribution: its values are nonnegative
and sum to one. -/
structure IsProbDist (d : α → ℝ) : Prop where
  /-- The values are nonnegative. -/
  nonneg : ∀ x, 0 ≤ d x
  /-- The values sum to one. -/
  sum_eq_one : ∑ x, d x = 1

/-- The total variation distance is half the `ℓ¹` distance, written as a product
(Gottesman, eq. (14.59), p. 272). -/
theorem totalVariationDistance_eq_half_mul (d d' : α → ℝ) :
    totalVariationDistance d d' = (1 / 2) * ∑ x, |d x - d' x| := by
  rw [totalVariationDistance]
  ring

@[simp]
theorem totalVariationDistance_self (d : α → ℝ) : totalVariationDistance d d = 0 := by
  simp [totalVariationDistance]

theorem totalVariationDistance_triangle (d₁ d₂ d₃ : α → ℝ) :
    totalVariationDistance d₁ d₃ ≤
      totalVariationDistance d₁ d₂ + totalVariationDistance d₂ d₃ := by
  simp only [totalVariationDistance_eq_half_mul]
  rw [← mul_add, ← sum_add_distrib]
  gcongr with x
  exact abs_sub_le _ _ _

/-- The `ℓ¹` distance of two probability distributions is at most `2`. -/
theorem sum_abs_sub_le_two {d d' : α → ℝ} (hd : IsProbDist d) (hd' : IsProbDist d') :
    ∑ x, |d x - d' x| ≤ 2 := by
  calc ∑ x, |d x - d' x| ≤ ∑ x, (d x + d' x) := by
        refine sum_le_sum fun x _ => ?_
        have h1 := hd.nonneg x
        have h2 := hd'.nonneg x
        rw [abs_le]
        constructor <;> linarith
    _ = 2 := by rw [sum_add_distrib, hd.sum_eq_one, hd'.sum_eq_one]; norm_num

/-- The total variation distance of two probability distributions is at most `1`. -/
theorem totalVariationDistance_le_one {d d' : α → ℝ} (hd : IsProbDist d) (hd' : IsProbDist d') :
    totalVariationDistance d d' ≤ 1 := by
  have h := sum_abs_sub_le_two hd hd'
  rw [totalVariationDistance_eq_half_mul]
  linarith

/-- Coarse-graining the outcomes along a map `g` does not increase the total variation distance. -/
theorem totalVariationDistance_map_le [Fintype β] [DecidableEq β] (g : α → β) (d d' : α → ℝ) :
    totalVariationDistance (fun y => ∑ x with g x = y, d x) (fun y => ∑ x with g x = y, d' x)
      ≤ totalVariationDistance d d' := by
  simp only [totalVariationDistance_eq_half_mul]
  gcongr
  calc ∑ y, |∑ x with g x = y, d x - ∑ x with g x = y, d' x|
      ≤ ∑ y, ∑ x with g x = y, |d x - d' x| := by
        refine sum_le_sum fun y _ => ?_
        rw [← sum_sub_distrib]
        exact abs_sum_le_sum_abs _ _
    _ = ∑ x, |d x - d' x| :=
        sum_fiberwise_of_maps_to (g := g) (fun x _ => mem_univ _) _

/-- A mixture of probability distributions, all of whose components outside a set of bad indices
are equal to `e`, is within the total weight of the bad indices of `e` (Gottesman, eq. (14.59),
p. 272: the total variation distance is at most the probability of the bad event). -/
theorem totalVariationDistance_mixture_le [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i, w i = 1)
    {d : ι → α → ℝ} (hd : ∀ i, IsProbDist (d i)) {e : α → ℝ} (he : IsProbDist e)
    (bad : ι → Prop) [DecidablePred bad] (hgood : ∀ i, ¬ bad i → d i = e) :
    totalVariationDistance (fun x => ∑ i, w i * d i x) e ≤ ∑ i with bad i, w i := by
  have hdiff : ∀ x, ∑ i, w i * d i x - e x = ∑ i with bad i, w i * (d i x - e x) := by
    intro x
    have h1 : ∑ i, w i * e x = e x := by rw [← sum_mul, hw1, one_mul]
    rw [sum_filter]
    calc ∑ i, w i * d i x - e x = ∑ i, (w i * d i x - w i * e x) := by
          rw [sum_sub_distrib, h1]
      _ = ∑ i, if bad i then w i * (d i x - e x) else 0 := by
          refine sum_congr rfl fun i _ => ?_
          by_cases h : bad i
          · simp [h, mul_sub]
          · simp [h, hgood i h]
  rw [totalVariationDistance_eq_half_mul]
  calc (1 / 2) * ∑ x, |∑ i, w i * d i x - e x|
      ≤ (1 / 2) * ∑ x, ∑ i with bad i, w i * |d i x - e x| := by
        gcongr with x
        rw [hdiff x]
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        refine sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hw i)]
    _ = (1 / 2) * ∑ i with bad i, w i * ∑ x, |d i x - e x| := by
        rw [sum_comm]
        simp_rw [mul_sum]
    _ ≤ (1 / 2) * ∑ i with bad i, w i * 2 := by
        gcongr with i
        · exact hw i
        · exact sum_abs_sub_le_two (hd i) he
    _ = ∑ i with bad i, w i := by
        rw [← sum_mul]
        ring
