/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Entropy.Retention
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp

/-!
# Passing from a sum of marginal gains to a single inclusion probability

In the subset estimate for a quantum memory, selecting a site here means
omitting it from a reduced state. The trace power increases on omission.
We assume monotonicity only of the output function. The random set is sampled with
independent coordinates and a common inclusion probability.

We prove the derivative formula, a sharp comparison with two sampling
probabilities, and an example attaining equality. Applying this comparison
to matrices requires a separate pointwise estimate.
-/

open Finset

namespace Reliability.Retention

noncomputable section

variable {α : Type*} [DecidableEq α]

private theorem avg_diff_insert (p : ℝ) (i : α) (l : List α)
    (f : Finset α → ℝ) (s : Finset α) :
    avg p l (fun t => f (insert i t) - f t) s =
      avg p l f (insert i s) - avg p l f s := by
  induction l generalizing s with
  | nil => rfl
  | cons j l ih =>
    simp only [avg, ih, insert_comm i j]
    ring

private theorem slope_cons_aux (p : ℝ) (i : α) (l : List α)
    (f : Finset α → ℝ) (s : Finset α) (v : List α) (hi : i ∉ v) :
    (v.map fun j =>
      avg p ((i :: l).erase j) (fun t => f (insert j t) - f t) s).sum =
      (1 - p) * (v.map fun j =>
        avg p (l.erase j) (fun t => f (insert j t) - f t) s).sum +
      p * (v.map fun j =>
        avg p (l.erase j) (fun t => f (insert j t) - f t) (insert i s)).sum := by
  induction v with
  | nil => simp
  | cons j v ih =>
    simp only [List.mem_cons, not_or] at hi
    have hji : ¬(i == j) = true := by simpa using hi.1
    rw [List.map_cons, List.sum_cons, List.erase_cons_tail hji, avg, ih hi.2]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem slope_cons (p : ℝ) (i : α) (l : List α) (hi : i ∉ l)
    (f : Finset α → ℝ) (s : Finset α) :
    slope p (i :: l) f s = avg p l f (insert i s) - avg p l f s +
      ((1 - p) * slope p l f s + p * slope p l f (insert i s)) := by
  unfold slope
  rw [List.map_cons, List.sum_cons, List.erase_cons_head, avg_diff_insert,
    slope_cons_aux p i l f s l hi]

/-- Differentiation of the multilinear average along its diagonal. -/
theorem avg_hasDerivAt (p : ℝ) {l : List α} (hl : l.Nodup)
    (f : Finset α → ℝ) (s : Finset α) :
    HasDerivAt (fun t : ℝ => avg t l f s) (slope p l f s) p := by
  induction l generalizing s with
  | nil =>
    simp only [slope, List.map_nil, List.sum_nil, avg]
    exact hasDerivAt_const _ _
  | cons i l ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hl
    have ha := ((hasDerivAt_id' p).const_sub 1).mul (ih hd s)
    have hb := (hasDerivAt_id' p).mul (ih hd (insert i s))
    rw [slope_cons _ _ _ hi]
    convert ha.add hb using 1
    · rfl
    · ring

/-- The factor on the derivative is the probability of missing a site. -/
theorem avg_missed_deriv (p : ℝ) {l : List α} (hl : l.Nodup)
    (f : Finset α → ℝ) (s : Finset α) :
    avg p l (missed l f) s =
      (1 - p) * deriv (fun t : ℝ => avg t l f s) p := by
  rw [(avg_hasDerivAt p hl f s).deriv, avg_missed]

variable {f g : Finset α → ℝ} {x y : ℝ}

/-- The expectation of a monotone function grows with the sampling probability. -/
theorem avg_prob_mono (l : List α) (s : Finset α) (hf : Monotone f)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    avg x l f s ≤ avg y l f s := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons i l ih =>
    have h := avg_mono (hx.trans hxy) hy hf l (subset_insert i s)
    rw [avg, avg]
    linarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left (ih s) (sub_nonneg.mpr (hxy.trans hy)),
      mul_le_mul_of_nonneg_left (ih (insert i s)) hx]

private theorem avg_affine {l : List α} {v c e : ℝ} (s : Finset α)
    (h : ∀ t, g t ≤ c * (f t + v * missed l f t) + e)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    avg x l g s ≤ c * (avg x l f s + v * ((1 - x) * slope x l f s)) + e := by
  rw [← avg_missed]
  generalize missed l f = m at *
  induction l generalizing s with
  | nil => exact h s
  | cons i l ih =>
    simp only [avg]
    linarith only [mul_le_mul_of_nonneg_left (ih s) (sub_nonneg.mpr hx'),
      mul_le_mul_of_nonneg_left (ih (insert i s)) hx]

private theorem integrate_slope {a b : ℝ → ℝ} {v : ℝ}
    (hv : 0 < v) (hxy : x ≤ y) (hy : y < 1)
    (hd : ∀ t, HasDerivAt a (b t) t)
    (h : ∀ t ∈ Set.Icc x y, 0 ≤ a t + v * (1 - t) * b t) :
    a x * (1 - y) ^ v⁻¹ ≤ a y * (1 - x) ^ v⁻¹ := by
  let k := fun t : ℝ => a t / (1 - t) ^ v⁻¹
  have dk : ∀ t ∈ Set.Icc x y,
      HasDerivAt k ((a t + v * (1 - t) * b t) / (v * (1 - t) * (1 - t) ^ v⁻¹)) t := by
    intro t ht
    have hu : 0 < 1-t := sub_pos.mpr (ht.2.trans_lt hy)
    have hw := Real.rpow_pos_of_pos hu v⁻¹
    have hf := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := v⁻¹) (Or.inl hu.ne')
    convert (hd t).div hf hw.ne' using 1
    rw [Real.rpow_sub_one hu.ne']
    field_simp
    ring
  have mk : MonotoneOn k (Set.Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
    · exact fun t ht => (dk t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (dk t (interior_subset ht)).differentiableAt.differentiableWithinAt
    intro t ht
    have ht' : t ∈ Set.Icc x y := interior_subset ht
    rw [(dk t ht').deriv]
    have hu := sub_pos.mpr (ht'.2.trans_lt hy)
    exact div_nonneg (h t ht') (by positivity)
  have he := mk (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  exact (div_le_div_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr (hxy.trans_lt hy)) v⁻¹)
    (Real.rpow_pos_of_pos (sub_pos.mpr hy) v⁻¹)).mp he

/-- The expected output at sampling probability x is bounded by the
input at probabilities x and y. No inequality between the different
marginal gains of f is required. With e zero, the coefficient is sharp
if the reciprocal of v is a positive integer no larger than the list. -/
theorem omission {l : List α} (hl : l.Nodup) (s : Finset α)
    {v c e : ℝ} (hv : 0 < v) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1)
    (hg : Monotone g)
    (h : ∀ t, g t ≤ c * (f t + v * missed l f t) + e) :
    (avg x l g s - (c * avg y l f s + e)) * (1 - x) ^ v⁻¹ ≤
      (avg x l g s - (c * avg x l f s + e)) * (1 - y) ^ v⁻¹ := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun z : ℝ => c * avg z l f s + e - avg x l g s) (c * slope t l f s) t := by
    intro t
    exact (((avg_hasDerivAt t hl f s).const_mul c).add_const e).sub_const _
  have hf : ∀ t ∈ Set.Icc x y,
      0 ≤ (c * avg t l f s + e - avg x l g s) + v * (1 - t) * (c * slope t l f s) := by
    intro t ht
    have ht' : t ≤ 1 := ht.2.trans hy.le
    have h₀ := avg_prob_mono l s hg hx ht.1 ht'
    have h₁ := avg_affine s h (hx.trans ht.1) ht'
    linarith only [h₀, h₁]
  linarith only [integrate_slope hv hxy hy hd hf]

/-- Indicator that the sampled set contains at least one site. -/
def occupied (s : Finset α) : ℝ := if s = ∅ then 0 else 1

private theorem avg_occupied_nonempty (l : List α) (s : Finset α)
    (hs : s ≠ ∅) (p : ℝ) : avg p l occupied s = 1 := by
  induction l generalizing s with
  | nil => simp [avg, occupied, hs]
  | cons i l ih =>
    rw [avg, ih s hs, ih (insert i s) (by simp)]
    ring

theorem avg_occupied (l : List α) (p : ℝ) :
    avg p l occupied ∅ = 1 - (1 - p)^l.length := by
  induction l with
  | nil => simp [avg, occupied]
  | cons i l ih =>
    rw [avg, ih, avg_occupied_nonempty l (insert i ∅) (by simp), List.length_cons, pow_succ]
    ring

private theorem missed_occupied (l : List α) (s : Finset α) :
    missed l occupied s = if s = ∅ then (l.length : ℝ) else 0 := by
  induction l with
  | nil => simp [missed]
  | cons i l ih =>
    have h : missed (i :: l) occupied s =
        (occupied (insert i s) - occupied s) + missed l occupied s := by
      simp only [missed, List.map_cons, List.sum_cons]
    rw [h, ih]
    by_cases hs : s = ∅ <;> simp [occupied, hs, add_comm]

/-- At v equal to the reciprocal of the number of sites, the constant
output one saturates the local inequality for the occupancy indicator. -/
theorem occupied_local {l : List α} (hl : 0 < l.length) (s : Finset α) :
    occupied s + (l.length : ℝ)⁻¹ * missed l occupied s = 1 := by
  have hn : (l.length : ℝ) ≠ 0 := by positivity
  rw [missed_occupied]
  by_cases hs : s = ∅ <;> simp [occupied, hs, hn]

/-- The expected deficits in the two samples satisfy the comparison
with equality for this nonconstant set function. -/
theorem occupied_sharp (l : List α) (x y : ℝ) :
    let v := (l.length : ℝ)⁻¹
    (1 - avg y l occupied ∅) * (1 - x) ^ v⁻¹ =
      (1 - avg x l occupied ∅) * (1 - y) ^ v⁻¹ := by
  simp only [avg_occupied, inv_inv, Real.rpow_natCast]
  ring

end

end Reliability.Retention
