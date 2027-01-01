/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Statistical distance of finite probability distributions

A probability distribution on a finite type `α` is a function `α → ℝ` with nonnegative values
that sum to one (`IsProbDist`). The statistical distance of two real functions on `α` is half the
`ℓ¹` distance. For probability distributions it lies in `[0, 1]` and bounds the difference of the
probabilities of every event.

**Convention.** The factor `1 / 2` is the one of Gottesman, eq. (14.59). Mathlib's
`MeasureTheory.tvDist` of two finite measures carries no such factor: on two probability
measures with disjoint supports it takes the value `2`, where `statDist` takes the value `1`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.3.2
(eq. (14.59)).

## Main definitions

* `IsProbDist d`: the function `d` on a finite type is a probability distribution.
* `pointDistOn a`: the point distribution at `a`.
* `statDist d d'`: half the sum of `|d x - d' x|`.

## Main statements

* `statDist_triangle`, `statDist_le_one`: metric properties.
* `abs_sum_sub_le_statDist`: the probabilities of any event differ by at most the distance.
* `statDist_map_le`: taking the image under a map of the outcomes does not increase the distance.
* `statDist_mixture_le`: a mixture whose components agree with `e` outside a bad set of indices
  is within the weight of the bad set of `e`.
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

/-- The point distribution at `a`. -/
def pointDistOn [DecidableEq α] (a x : α) : ℝ :=
  if x = a then 1 else 0

omit [Fintype α] in
@[simp]
theorem pointDistOn_self [DecidableEq α] (a : α) : pointDistOn a a = 1 :=
  ite_eq_left rfl

omit [Fintype α] in
theorem pointDistOn_of_ne [DecidableEq α] {a x : α} (h : x ≠ a) : pointDistOn a x = 0 :=
  ite_eq_right h

theorem isProbDist_pointDistOn [DecidableEq α] (a : α) : IsProbDist (pointDistOn a) where
  nonneg x := by
    unfold pointDistOn
    split_ifs <;> norm_num
  sum_eq_one := by simp [pointDistOn]

/-- The statistical distance of two real functions on a finite type: half of their `ℓ¹`
distance. On probability distributions this is the total variation distance with values in
`[0, 1]` (Gottesman, eq. (14.59), p. 272). -/
noncomputable def statDist (d d' : α → ℝ) : ℝ :=
  (1 / 2) * ∑ x, |d x - d' x|

theorem statDist_nonneg (d d' : α → ℝ) : 0 ≤ statDist d d' :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _)

@[simp]
theorem statDist_self (d : α → ℝ) : statDist d d = 0 := by
  simp [statDist]

theorem statDist_comm (d d' : α → ℝ) : statDist d d' = statDist d' d := by
  simp only [statDist, abs_sub_comm]

theorem statDist_triangle (d₁ d₂ d₃ : α → ℝ) :
    statDist d₁ d₃ ≤ statDist d₁ d₂ + statDist d₂ d₃ := by
  unfold statDist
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

/-- The statistical distance of two probability distributions is at most `1`. -/
theorem statDist_le_one {d d' : α → ℝ} (hd : IsProbDist d) (hd' : IsProbDist d') :
    statDist d d' ≤ 1 := by
  have h := sum_abs_sub_le_two hd hd'
  unfold statDist
  linarith

/-- The probabilities that two distributions of the same total mass give to an event differ by
at most their statistical distance. -/
theorem abs_sum_sub_le_statDist {d d' : α → ℝ} (h : ∑ x, d x = ∑ x, d' x) (s : Finset α) :
    |∑ x ∈ s, d x - ∑ x ∈ s, d' x| ≤ statDist d d' := by
  classical
  have hs : ∑ x ∈ s, d x - ∑ x ∈ s, d' x = ∑ x ∈ s, (d x - d' x) := by
    rw [sum_sub_distrib]
  have hc : ∑ x ∈ sᶜ, (d x - d' x) = -∑ x ∈ s, (d x - d' x) := by
    have h0 : ∑ x, (d x - d' x) = 0 := by rw [sum_sub_distrib, h, sub_self]
    rw [← sum_add_sum_compl s] at h0
    linarith
  have h1 : |∑ x ∈ s, (d x - d' x)| ≤ ∑ x ∈ s, |d x - d' x| := abs_sum_le_sum_abs _ _
  have h2 : |∑ x ∈ s, (d x - d' x)| ≤ ∑ x ∈ sᶜ, |d x - d' x| := by
    rw [← abs_neg, ← hc]
    exact abs_sum_le_sum_abs _ _
  have h3 : ∑ x ∈ s, |d x - d' x| + ∑ x ∈ sᶜ, |d x - d' x| = ∑ x, |d x - d' x| :=
    sum_add_sum_compl s _
  rw [hs]
  unfold statDist
  linarith

/-- Coarse-graining the outcomes along a map `g` does not increase the statistical distance. -/
theorem statDist_map_le [Fintype β] [DecidableEq β] (g : α → β) (d d' : α → ℝ) :
    statDist (fun y => ∑ x with g x = y, d x) (fun y => ∑ x with g x = y, d' x)
      ≤ statDist d d' := by
  unfold statDist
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
p. 272: the statistical distance is at most the probability of the bad event). -/
theorem statDist_mixture_le [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    {d : ι → α → ℝ} (hd : ∀ i, IsProbDist (d i)) {e : α → ℝ} (he : IsProbDist e)
    (bad : ι → Prop) [DecidablePred bad] (hgood : ∀ i, ¬ bad i → d i = e) :
    statDist (fun x => ∑ i, w i * d i x) e ≤ ∑ i with bad i, w i := by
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
  unfold statDist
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
