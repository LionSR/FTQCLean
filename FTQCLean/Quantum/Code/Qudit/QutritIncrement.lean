/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.QutritRegion

/-!
# Bounding the drop of the qutrit intersection numbers

New estimate for the filtered Hamming bound of Zhang–Chen (arXiv:2606.22538v2,
eq. (8)). In the increment formula, each row of the crude count pays at least
twice the increment, except possibly at the unique row where every position
on the support is of the third type. The next row pays twice this exception.
This allows us to use part of the negative coefficient of the last shell.
-/

open Finset QuditCrude

namespace QuditBridge

variable {t n k j : ℕ}

theorem Cq_bounds (t : ℕ) (hk : k ≤ n) : 0 ≤ Cq t n k ∧ Cq t n k ≤ Bq 8 t n k := by
  obtain ⟨u, hu⟩ := QuditPauli.exists_weight_eq (d := 3) (ι := Fin n) (by norm_num)
    (l := k) (by simpa)
  have e := card_twoCentre_eq_Cnt t u
  have h := QuditPauli.card_twoCentre_le_Bq t u
  norm_num only [Fintype.card_fin, hu, Nat.reducePow, Nat.reduceSub, Int.reducePow,
    Int.reduceSub] at h e
  rw [Cq, ← e]
  exact ⟨by positivity, by exact_mod_cast h⟩

namespace Middle

private def row (t n k j : ℕ) : ℕ :=
  ∑ r ∈ range (k + 1), (n - k).choose j * k.choose r *
    (if k + r + 2 * j ≤ 2 * t then 7 ^ r * 2 ^ (k - r) * 8 ^ j else 0)

private def inc (t n k j : ℕ) : ℕ :=
  if 2 * j + k ≤ 2 * t then
    (n - k - 1).choose j * 8 ^ j * k.choose (t - j) * (t - j).choose (2 * t - 2 * j - k) *
      7 ^ (2 * t - 2 * j - k) else 0

private def exc (t n k j : ℕ) : ℕ :=
  if j + k = t then (n - k).choose j * 7 ^ k * 8 ^ j else 0

private theorem row_ge {r : ℕ} (hr : r ≤ k) (he : k + r + 2 * j ≤ 2 * t) :
    (n - k).choose j * k.choose r * (7 ^ r * 2 ^ (k - r) * 8 ^ j) ≤ row t n k j := by
  unfold row
  refine le_trans ?_ (single_le_sum (f := fun r => (n - k).choose j * k.choose r *
    (if k + r + 2 * j ≤ 2 * t then 7 ^ r * 2 ^ (k - r) * 8 ^ j else 0))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hr)))
  rw [ite_eq_left he]

private theorem row_exc (h : j + k = t) : (n - k).choose j * 7 ^ k * 8 ^ j ≤ row t n k j := by
  simpa [mul_assoc] using row_ge (n := n) (k := k) (j := j) (t := t) le_rfl (by omega)

private theorem choose_half {a b : ℕ} (h₁ : 1 ≤ b) (h₂ : b < a) :
    2 * a.choose b ≤ 2 ^ a := by
  obtain _ | a := a
  · omega
  obtain _ | b := b
  · omega
  have hs : ({b, b + 1} : Finset ℕ) ⊆ range (a + 1) := by
    simp only [insert_subset_iff, mem_range, singleton_subset_iff]
    omega
  have ht := sum_le_sum_of_subset hs (f := a.choose)
  rw [sum_pair (by omega : b ≠ b + 1), Nat.sum_range_choose, ← Nat.choose_succ_succ'] at ht
  rw [pow_succ]
  omega

private theorem inc_le (t n k j : ℕ) : 2 * inc t n k j ≤ row t n k j + exc t n k j := by
  unfold inc exc
  have hm := Nat.choose_le_choose j (Nat.sub_le (n - k) 1)
  by_cases hj : 2 * j + k ≤ 2 * t
  case neg => simp [hj]
  rw [ite_eq_left hj]
  by_cases h : j + k = t
  · rw [ite_eq_left h, show t - j = k by omega, show 2 * t - 2 * j - k = k by omega,
      Nat.choose_self, mul_one, mul_one]
    have hh : (n - k - 1).choose j * 8 ^ j * 7 ^ k ≤ (n - k).choose j * 7 ^ k * 8 ^ j := by
      rw [mul_right_comm]
      gcongr ?_ * _ * _
    have := row_exc (n := n) h
    omega
  rw [ite_eq_right h, add_zero]
  by_cases hjk : t - j ≤ k
  · let r := 2 * t - 2 * j - k
    have hr : r < t - j := by unfold r; omega
    have ha := choose_half (a := k - r) (b := t - j - r) (by omega) (by omega)
    rw [mul_assoc _ (k.choose _) _, Nat.choose_mul hr.le]
    refine le_trans ?_ (row_ge (r := r) (by omega) (by unfold r; omega))
    calc
      _ = (n - k - 1).choose j * k.choose r * (7 ^ r *
          (2 * (k - r).choose (t - j - r)) * 8 ^ j) := by unfold r; ring
      _ ≤ _ := by gcongr ?_ * _ * (_ * ?_ * _)
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < t - j)]

private theorem row_next (h : Middle t n) (hk : 2 ≤ k) (hj : j + k = t) :
    2 * ((n - k).choose j * 7 ^ k * 8 ^ j) ≤ row t n k (j + 1) := by
  have ht : 49 * (j + 1) ≤ 16 * (n - k - j) := by have := h.lower; omega
  have hc : 49 * (n - k).choose j ≤ 16 * (n - k).choose (j + 1) := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < j + 1)).mp
    rw [mul_assoc 16, Nat.choose_succ_right_eq, mul_assoc, mul_left_comm 49, mul_left_comm 16]
    exact Nat.mul_le_mul_left _ ht
  have kp : 1 ≤ k.choose (k - 2) := Nat.choose_pos (by omega)
  refine le_trans ?_ (row_ge (r := k - 2) (by omega) (by omega))
  rw [show k - (k - 2) = 2 by omega, show (7 : ℕ) ^ k = 7 ^ (k - 2) * 49 by
    rw [show 49 = (7 : ℕ) ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hk], pow_succ]
  calc
    _ = 49 * (n - k).choose j * 1 * (2 * 7 ^ (k - 2) * 8 ^ j) := by ring
    _ ≤ 16 * (n - k).choose (j + 1) * k.choose (k - 2) * (2 * 7 ^ (k - 2) * 8 ^ j) := by
      gcongr ?_ * ?_ * _
    _ = _ := by ring

private theorem exc_sum (h : Middle t n) (hk : 2 ≤ k) :
    3 * ∑ j ∈ range (t + 1), exc t n k j ≤ Bq 8 t n k := by
  by_cases he : t < k
  · rw [sum_eq_zero fun j _ => by simp [exc, show j + k ≠ t by omega]]
    simp
  let i := t - k
  have hi : i + k = t := by unfold i; omega
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)) (fun b _ hb => by
    simp [exc, show b + k ≠ t by omega]), exc, ite_eq_left hi]
  have hs : ({i, i + 1} : Finset ℕ) ⊆ range (n - k + 1) := by
    simp only [insert_subset_iff, mem_range, singleton_subset_iff]
    have := h.four
    omega
  have ht := sum_le_sum_of_subset hs (f := row t n k)
  rw [sum_pair (by omega : i ≠ i + 1)] at ht
  refine le_trans ?_ ht
  have := row_exc (n := n) hi
  have := h.row_next hk hi
  omega

/-- The drop from shell `k` to `k + 1` is at most two thirds of the
crude count at `k`. This is stronger than discarding the latter shell. -/
theorem drop_le (h : Middle t n) (hk : 2 ≤ k) (hu : k ≤ 2 * t) :
    3 * (Cq t n k - Cq t n (k + 1)) ≤ 2 * (Bq 8 t n k : ℤ) := by
  have hn := h.four
  have hsum := sum_le_sum (s := range (t + 1)) fun j _ => inc_le t n k j
  rw [← mul_sum, sum_add_distrib] at hsum
  have hrow : ∑ j ∈ range (t + 1), row t n k j ≤ Bq 8 t n k :=
    sum_le_sum_of_subset (f := row t n k) (range_mono (by omega : t + 1 ≤ n - k + 1))
  have he := h.exc_sum hk
  have htot : 3 * ∑ j ∈ range (t + 1), inc t n k j ≤ 2 * Bq 8 t n k := by omega
  have hi : Isum 8 t k (n - k - 1) = (↑(∑ j ∈ range (t + 1), inc t n k j) : ℤ) := by
    simp [Isum, inc]
  rw [Cq_sub_succ _ _ _ (by omega), hi]
  exact_mod_cast htot

end Middle
end QuditBridge
