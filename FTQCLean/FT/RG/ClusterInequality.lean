/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-!
# The inequality behind the exponent `log_6 3` of hierarchical clustering

Let `β = log_3 6`. A cluster of size `u` has diameter at most `u ^ β`. When two clusters of sizes
`x ≥ y` and further ones of sizes `r ≤ y` are linked in one scale of the renormalization group
decoder, the diameters add up to at most `x ^ β + 2 y ^ β + 3 ∑ r ^ β`: the link of the second
cluster is not longer than the cluster, and the link of a small one is at most twice as long.

* `rgExp_sum_le`: this is at most `(x + y + ∑ r) ^ β`. There is equality for three equal clusters,
  as `3 ^ β = 6`.
* `rgExp_three_sum_le`: `x ^ β + 3 ∑ r ^ β ≤ 3 (x + ∑ r) ^ β`.
-/

namespace RGDecoder

/-- The exponent `β = log_3 6`. -/
noncomputable def rgExp : ℝ := Real.logb 3 6

theorem three_rpow_rgExp : (3 : ℝ) ^ rgExp = 6 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

theorem le_rgExp : 13 / 8 ≤ rgExp := by
  rw [rgExp, Real.logb, div_le_div_iff₀ (by norm_num) (Real.log_pos (by norm_num))]
  have h : Real.log ((3 : ℝ) ^ 13) ≤ Real.log ((6 : ℝ) ^ 8) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

theorem rgExp_le : rgExp ≤ 33 / 20 := by
  rw [rgExp, Real.logb, div_le_div_iff₀ (Real.log_pos (by norm_num)) (by norm_num)]
  have h : Real.log ((6 : ℝ) ^ 20) ≤ Real.log ((3 : ℝ) ^ 33) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

theorem one_le_rgExp : 1 ≤ rgExp := by linarith [le_rgExp]

theorem rgExp_pos : 0 < rgExp := by linarith [le_rgExp]

theorem le_two_rpow_rgExp : 77 / 25 ≤ (2 : ℝ) ^ rgExp := by
  have h1 : (77 / 25 : ℝ) ≤ 2 ^ (13 / 8 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (13 / 8 : ℝ)), ← Real.rpow_mul (by norm_num)]
    norm_num
  exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) le_rgExp)

/-- The increments of `x ^ β` increase. -/
theorem rgExp_increment {u v h : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hh : 0 ≤ h) :
    (u + h) ^ rgExp + v ^ rgExp ≤ (v + h) ^ rgExp + u ^ rgExp := by
  rcases hh.eq_or_lt with rfl | hh
  · simp [add_comm]
  have hc := convexOn_rpow one_le_rgExp
  have hD : 0 < v + h - u := by linarith
  set t := h / (v + h - u) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg, div_le_one hD]; linarith
  have hu' : u ∈ Set.Ici (0 : ℝ) := hu
  have hv' : v + h ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
  have h1 := hc.2 hu' hv' ht1 ht0 (by ring)
  have h2 := hc.2 hu' hv' ht0 ht1 (by ring)
  simp only [smul_eq_mul] at h1 h2
  have htD : t * (v + h - u) = h := div_mul_cancel₀ h hD.ne'
  have e1 : (1 - t) * u + t * (v + h) = u + h := by linarith
  have e2 : t * u + (1 - t) * (v + h) = v := by linarith
  rw [e1] at h1
  rw [e2] at h2
  linarith

/-- The one-variable inequality: `3 + 3 s ^ β ≤ (2 + s) ^ β` for `0 ≤ s ≤ 1`. -/
theorem rgExp_unit {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    3 + 3 * s ^ rgExp ≤ (2 + s) ^ rgExp := by
  have hb1 := le_rgExp
  have hb2 := rgExp_le
  rcases le_total (2 / 13) s with hs | hs
  · have h1 : 6 * (1 + rgExp * ((s - 1) / 3)) ≤ (2 + s) ^ rgExp := by
      have h := one_add_mul_self_le_rpow_one_add (s := (s - 1) / 3) (by linarith) one_le_rgExp
      have e : 2 + s = 3 * (1 + (s - 1) / 3) := by ring
      rw [e, Real.mul_rpow (by norm_num) (by linarith), three_rpow_rgExp]
      linarith
    have h2 : s ^ rgExp ≤ s * (1 + (rgExp - 1) * (s - 1)) := by
      have h := rpow_one_add_le_one_add_mul_self (s := s - 1) (by linarith)
        (p := rgExp - 1) (by linarith) (by linarith)
      have e : s ^ rgExp = s * s ^ (rgExp - 1) := by
        rw [Real.rpow_sub_one (by linarith)]
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ hs0
      rwa [add_sub_cancel] at h
    have h3 : 0 ≤ (1 - s) * (3 - 2 * rgExp + 3 * (rgExp - 1) * s) := by
      refine mul_nonneg (by linarith) ?_
      have := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ 3 * (rgExp - 1))
      linarith
    nlinarith
  · have h1 : 77 / 25 * (1 + rgExp * (s / 2)) ≤ (2 + s) ^ rgExp := by
      have h := one_add_mul_self_le_rpow_one_add (s := s / 2) (by linarith) one_le_rgExp
      have e : 2 + s = 2 * (1 + s / 2) := by ring
      rw [e, Real.mul_rpow (by norm_num) (by linarith)]
      exact mul_le_mul le_two_rpow_rgExp h (by positivity) (by positivity)
    have h2 : s ^ rgExp ≤ s := by
      calc s ^ rgExp ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hs0 hs1 (by norm_num)
            one_le_rgExp
        _ = s := Real.rpow_one s
    have h3 := mul_le_mul_of_nonneg_right hb1 hs0
    linarith

/-- Three clusters: `x ^ β + 2 y ^ β + 3 s ^ β ≤ (x + y + s) ^ β` for `s ≤ y ≤ x`. -/
theorem rgExp_three {x y s : ℝ} (hs : 0 ≤ s) (hsy : s ≤ y) (hyx : y ≤ x) :
    x ^ rgExp + 2 * y ^ rgExp + 3 * s ^ rgExp ≤ (x + y + s) ^ rgExp := by
  have hy : 0 ≤ y := hs.trans hsy
  have h1 := rgExp_increment hy hyx (h := y + s) (by linarith)
  have h2 : 3 * y ^ rgExp + 3 * s ^ rgExp ≤ (y + (y + s)) ^ rgExp := by
    rcases hy.eq_or_lt with rfl | hy
    · obtain rfl : s = 0 := le_antisymm hsy hs
      simp [Real.zero_rpow rgExp_pos.ne']
    have h := rgExp_unit (s := s / y) (by positivity) ((div_le_one hy).2 hsy)
    have e1 : y + (y + s) = y * (2 + s / y) := by field_simp; ring
    have e2 : s ^ rgExp = y ^ rgExp * (s / y) ^ rgExp := by
      rw [← Real.mul_rpow hy.le (by positivity)]
      congr 1
      field_simp
    rw [e1, Real.mul_rpow hy.le (by positivity), e2]
    have := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hy.le rgExp)
    linarith
  rw [add_assoc x y s]
  linarith

/-- One more small cluster: `n ^ β + 3 s ^ β ≤ (n + s) ^ β` for `3 s ≤ n`. -/
theorem rgExp_add_small {n s : ℝ} (hs : 0 ≤ s) (hn : 3 * s ≤ n) :
    n ^ rgExp + 3 * s ^ rgExp ≤ (n + s) ^ rgExp := by
  have h1 := rgExp_increment (by linarith : 0 ≤ 3 * s) hn hs
  have h4 : (9 : ℝ) ≤ 4 ^ rgExp := by
    have e : (4 : ℝ) = 2 * 2 := by norm_num
    rw [e, Real.mul_rpow (by norm_num) (by norm_num)]
    nlinarith [le_two_rpow_rgExp]
  have e1 : (3 * s + s) ^ rgExp = 4 ^ rgExp * s ^ rgExp := by
    rw [← Real.mul_rpow (by norm_num) hs]
    congr 1
    ring
  have e2 : (3 * s) ^ rgExp = 6 * s ^ rgExp := by
    rw [Real.mul_rpow (by norm_num) hs, three_rpow_rgExp]
  rw [e1, e2] at h1
  have := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hs rgExp)
  linarith

/-- **The cluster inequality**: `x ^ β + 2 y ^ β + 3 ∑ r ^ β ≤ (x + y + ∑ r) ^ β` if all `r` are at
most `y ≤ x`. -/
theorem rgExp_sum_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) {R : Multiset ℝ}
    (hR : ∀ r ∈ R, 0 ≤ r ∧ r ≤ y) :
    x ^ rgExp + 2 * y ^ rgExp + 3 * (R.map (· ^ rgExp)).sum ≤ (x + y + R.sum) ^ rgExp := by
  rcases R.empty_or_exists_mem with rfl | hne
  · have := rgExp_three le_rfl hy hyx
    simpa [Real.zero_rpow rgExp_pos.ne'] using this
  obtain ⟨s, hs, hmax⟩ : ∃ s ∈ R, ∀ r ∈ R, r ≤ s := by
    obtain ⟨s, hs, h⟩ := R.toFinset.exists_max_image id
      (by obtain ⟨a, ha⟩ := hne; exact ⟨a, Multiset.mem_toFinset.2 ha⟩)
    exact ⟨s, Multiset.mem_toFinset.1 hs, fun r hr => h r (Multiset.mem_toFinset.2 hr)⟩
  obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem hs
  have hs0 := (hR s hs).1
  have hsy := (hR s hs).2
  have key : ∀ R' : Multiset ℝ, (∀ r ∈ R', 0 ≤ r ∧ r ≤ s) →
      0 ≤ R'.sum ∧ (x + y + s) ^ rgExp + 3 * (R'.map (· ^ rgExp)).sum ≤
        (x + y + s + R'.sum) ^ rgExp := by
    intro R'
    induction R' using Multiset.induction_on with
    | empty => simp
    | cons r R' ih =>
      intro h
      obtain ⟨h0, h1⟩ := ih fun r' hr' => h r' (Multiset.mem_cons_of_mem hr')
      have hr := h r (Multiset.mem_cons_self r R')
      have h2 := rgExp_add_small (n := x + y + s + R'.sum) hr.1 (by linarith)
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
      refine ⟨by linarith, ?_⟩
      rw [show x + y + s + (r + R'.sum) = x + y + s + R'.sum + r by ring]
      linarith
  have h1 := (key R' fun r hr => ⟨(hR r (Multiset.mem_cons_of_mem hr)).1,
    hmax r (Multiset.mem_cons_of_mem hr)⟩).2
  have h2 := rgExp_three hs0 hsy hyx
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ← add_assoc]
  linarith

theorem rgExp_superadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ rgExp + y ^ rgExp ≤ (x + y) ^ rgExp := by
  have := rgExp_increment le_rfl hx hy
  rwa [zero_add, Real.zero_rpow rgExp_pos.ne', add_zero, add_comm] at this

/-- `x ^ β + 3 ∑ r ^ β ≤ 3 (x + ∑ r) ^ β`. -/
theorem rgExp_three_sum_le {x : ℝ} (hx : 0 ≤ x) {R : Multiset ℝ} (hR : ∀ r ∈ R, 0 ≤ r) :
    x ^ rgExp + 3 * (R.map (· ^ rgExp)).sum ≤ 3 * (x + R.sum) ^ rgExp := by
  have key : 0 ≤ R.sum ∧ x ^ rgExp + (R.map (· ^ rgExp)).sum ≤ (x + R.sum) ^ rgExp := by
    induction R using Multiset.induction_on with
    | empty => simp
    | cons r R ih =>
      obtain ⟨h0, h1⟩ := ih fun r' hr' => hR r' (Multiset.mem_cons_of_mem hr')
      have hr := hR r (Multiset.mem_cons_self r R)
      have h2 := rgExp_superadd (add_nonneg hx h0) hr
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons]
      refine ⟨by linarith, ?_⟩
      rw [show x + (r + R.sum) = x + R.sum + r by ring]
      linarith
  linarith [key.2, Real.rpow_nonneg hx rgExp]

end RGDecoder
