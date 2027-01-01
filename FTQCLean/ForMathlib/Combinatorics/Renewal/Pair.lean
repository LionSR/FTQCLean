/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Renewal.Order
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max

/-!
# Pairing two runs of a prescribed total cycle length

Orient one cycle with its run at the left and the other at the
right. The two runs cover the entire cycle when their lengths sum
to at least the cycle length. The cumulative order of the renewal
weights then gives a bound on any pair of additive payoffs.
-/

open Finset

namespace Renewal

variable {m r w : ℕ} {t L : ℝ}

private theorem telescope (v : ℕ → ℝ) {j : ℕ} (hj : j ≤ m) :
    v j = v m + ∑ i ∈ range m, if j ≤ i then v i - v (i + 1) else 0 := by
  have he (i : ℕ) : (if j ≤ i then v i - v (i + 1) else 0) =
      v (max j i) - v (max j (i + 1)) := by
    split_ifs with h
    · rw [max_eq_right h, max_eq_right (by omega : j ≤ i + 1)]
    rw [max_eq_left (by omega : i ≤ j), max_eq_left (by omega : i + 1 ≤ j), sub_self]
  simp_rw [he]
  rw [sum_range_sub' (fun i => v (max j i)), max_eq_right hj, Nat.max_zero]
  ring

private theorem integrate (a v φ : ℕ → ℝ) (σ : ℕ → ℕ) (hσ : ∀ j < m, σ j ≤ m)
    (hφ : ∀ i < m, φ i = ∑ j ∈ range m, if σ j ≤ i then a j else 0) :
    ∑ j ∈ range m, a j * v (σ j) = (∑ j ∈ range m, a j) * v m +
      ∑ i ∈ range m, φ i * (v i - v (i + 1)) := by
  have he (j) (hj : j ∈ range m) : a j * v (σ j) = a j * v m +
      ∑ i ∈ range m, (if σ j ≤ i then a j else 0) * (v i - v (i + 1)) := by
    rw [telescope v (hσ j (mem_range.1 hj)), mul_add, mul_sum]
    simp only [mul_ite, ite_mul, zero_mul, mul_zero]
  rw [sum_congr rfl he, sum_add_distrib, sum_comm (f := fun j i =>
    (if σ j ≤ i then a j else 0) * (v i - v (i + 1))), ← sum_mul]
  congr 1
  exact sum_congr rfl fun i hi => by rw [← sum_mul, hφ i (mem_range.1 hi)]

/-- The distribution of the run length dominates that of the gap
within a cycle, expressed in cumulative weights. -/
def Dominates (w r : ℕ) (a : ℕ → ℝ) : Prop :=
  ∀ i < r - w, (∑ j ∈ range (i + 1), a j) +
    (∑ j ∈ range (r - 2 * w - i), a j) ≤ ∑ j ∈ range (r - w), a j

private theorem first_order {a : ℕ → ℝ} (hs : Dominates w r a)
    (v : ℕ → ℝ) (hv : ∀ i < r - w, v (i + 1) ≤ v i) :
    ∑ i ∈ range (r - w), a i * v i ≤
      ∑ i ∈ range (r - w), a i * v (r - 2 * w - i) := by
  let m := r - w
  let l := r - 2 * w
  have h₁ (i : ℕ) (hi : i < m) :
      (∑ k ∈ range (i + 1), a k) = ∑ j ∈ range m, if j ≤ i then a j else 0 := by
    rw [← sum_filter]
    have he : (range m).filter (fun j => j ≤ i) = range (i + 1) := by
      ext j
      simp only [mem_filter, mem_range]
      omega
    rw [he]
  have hl : l ≤ m := by unfold l m; omega
  have h₂ (i : ℕ) (_hi : i < m) : (∑ k ∈ range m, a k) - (∑ k ∈ range (l - i), a k) =
      ∑ j ∈ range m, if l - j ≤ i then a j else 0 := by
    rw [← sum_filter, ← sum_Ico_eq_sub a (show l - i ≤ m by omega)]
    congr 1
    ext j
    simp only [mem_filter, mem_Ico, mem_range]
    omega
  have ha := integrate a v (fun i => (∑ k ∈ range (i + 1), a k)) id (fun _ h => h.le) h₁
  have b := integrate a v (fun i => (∑ k ∈ range m, a k) - (∑ k ∈ range (l - i), a k))
    (fun i => l - i) (fun _ _ => by omega) h₂
  refine le_trans ha.le (le_trans ?_ b.ge)
  refine add_le_add_right (sum_le_sum fun i hi => ?_) _
  have hi' : i < r - w := mem_range.1 hi
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (hv i hi'))
  exact le_sub_iff_add_le.2 (hs i hi')

/-- Compare two sets of payoffs using any nonnegative weights
with the prefix domination property. -/
theorem pair_of_dominates (hw : 0 < w) {a : ℕ → ℝ} (ha : ∀ i < r - w, 0 ≤ a i)
    (hs : Dominates w r a) (f g : ℕ → ℝ)
    (hfg : ∀ i < r - w, ∀ j < r - w, r ≤ w + i + (w + j) → f i + g j ≤ L) :
    ∑ i ∈ range (r - w), a i * (f i + g i) ≤ (∑ i ∈ range (r - w), a i) * L := by
  by_cases he : r ≤ w
  · simp [Nat.sub_eq_zero_of_le he]
  let m := r - w
  let S (i : ℕ) := Ico (min i (m - 1)) m
  have hn (i) : (S i).Nonempty := ⟨m - 1, mem_Ico.2 ⟨min_le_right _ _, by unfold m; omega⟩⟩
  choose k hk hmax using fun i => exists_max_image _ f (hn i)
  let v (i) := f (k i)
  have hv (i) (_hi : i < m) : v (i + 1) ≤ v i := by
    obtain ⟨h₁, h₂⟩ := mem_Ico.1 (hk (i + 1))
    exact hmax _ _ (mem_Ico.2 ⟨by omega, h₂⟩)
  have hf (i) (hi : i < m) : f i ≤ v i := hmax _ _ (mem_Ico.2 ⟨min_le_left _ _, hi⟩)
  have hg (i) (hi : i < m) : v (r - 2 * w - i) + g i ≤ L := by
    obtain ⟨h₁, h₂⟩ := mem_Ico.1 (hk (r - 2 * w - i))
    refine hfg _ h₂ i hi ?_
    unfold m at *
    omega
  simp_rw [mul_add, sum_add_distrib]
  refine le_trans (add_le_add_left (le_trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (hf _ (mem_range.1 hi)) (ha _ (mem_range.1 hi)))
    (first_order hs v hv)) _) ?_
  rw [← sum_add_distrib, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (hg i (mem_range.1 hi)) (ha _ (mem_range.1 hi))

/-- **Short cycles admit complete coverage.** Two opposite orientations
with the same length r can be compared using only pairs of runs that
cover the entire cycle. The two functions can be arbitrary. -/
theorem pair (hw : 2 ≤ w) (ht : 0 ≤ t) (h : w * t ≤ 1)
    (hs : 24 * (1 - w * t) * (r : ℝ) ^ 2 ≤ (w : ℝ) ^ 2)
    (f g : ℕ → ℝ)
    (hfg : ∀ i < r - w, ∀ j < r - w, r ≤ w + i + (w + j) → f i + g j ≤ L) :
    ∑ i ∈ range (r - w), count w t i * (f i + g i) ≤ mass w t (r - w) * L := by
  refine pair_of_dominates (a := count w t) (by omega) (fun _ _ => count_nonneg ht _ _) ?_ f g hfg
  intro i hi
  have hh := order hw ht h hs (i + w) (by omega)
  rw [show i + w + 1 - w = i + 1 by omega,
    show r - (i + w) - w = r - 2 * w - i by omega] at hh
  exact hh

end Renewal
