/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Renewal.Bounds
import FTQCLean.ForMathlib.Combinatorics.Renewal.Pair

/-!
# Setting aside pairs of nearly full cycles

Take two equal shares from the shortest gaps in each cycle of length
r between 2w and Dw. Each share has total weight t/16. A cycle with
a longer gap may exchange weight (t/16)² with two such cycles. The
remaining weights still admit the one-cycle comparison, now on the
longer scale D proportional to 1/(1-wt).
-/

open Finset

namespace Renewal

variable {w r i j : ℕ} {t D : ℝ}

/-- One share of cycles with gap at most w. -/
noncomputable def reserve (w : ℕ) (t D : ℝ) (r i : ℕ) : ℝ :=
  if 2 * w ≤ r ∧ (r : ℝ) ≤ D * w ∧ r - 2 * w ≤ i then t / (16 * w) else 0

/-- A long gap that can be covered by a pair with lengths i and r-i. -/
noncomputable def exchange (w : ℕ) (t D : ℝ) (r i : ℕ) : ℝ :=
  if (r : ℝ) ≤ D * w ∧ 2 * w ≤ i ∧ 2 * i < r - 2 * w then (t / 16) ^ 2 else 0

/-- Weight left for the ordinary single-cycle comparison. -/
noncomputable def rest (w : ℕ) (t D : ℝ) (r i : ℕ) : ℝ :=
  t * count w t i - 2 * reserve w t D r i - exchange w t D r i

theorem reserve_nonneg (ht : 0 ≤ t) (w : ℕ) (D : ℝ) (r i : ℕ) :
    0 ≤ reserve w t D r i := by
  unfold reserve
  split <;> positivity

theorem reserve_support (h : reserve w t D r i ≠ 0) :
    2 * w ≤ r ∧ (r : ℝ) ≤ D * w ∧ r - 2 * w ≤ i := by
  by_contra hh
  exact h (ite_eq_right hh)

theorem exchange_support (h : exchange w t D r i ≠ 0) :
    (r : ℝ) ≤ D * w ∧ 2 * w ≤ i ∧ 2 * i < r - 2 * w := by
  by_contra hh
  exact h (ite_eq_right hh)

theorem reserve_sum (hw : 0 < w) (hr : 2 * w ≤ r) (hd : (r : ℝ) ≤ D * w) (t : ℝ) :
    ∑ i ∈ range (r - w), reserve w t D r i = t / 16 := by
  simp only [reserve, hr, hd, true_and, ← sum_filter]
  have he : (range (r - w)).filter (fun i => r - 2 * w ≤ i) =
      Ico (r - 2 * w) (r - w) := by ext; simp [and_comm]
  rw [he, sum_const, Nat.card_Ico, nsmul_eq_mul, show r - w - (r - 2 * w) = w by omega]
  field_simp

private theorem length_cost (hu : w * t ≤ 1) (ht : 0 ≤ t) (n : ℕ) :
    (↑(n * w) : ℝ) * (t / 16) ^ 2 ≤ n * t / 256 := by
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ n * t by positivity)]

theorem rest_nonneg (hw : 2 ≤ w) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hD : 2 ≤ D) (hd : 2048 * (1 - w * t) * D ≤ 1) (hi : i < r - w) :
    0 ≤ rest w t D r i := by
  unfold rest
  by_cases hr : (r : ℝ) ≤ D * w
  swap
  · simpa [reserve, exchange, hr] using mul_nonneg ht (count_nonneg ht w i)
  have hw₀ : 0 < w := by omega
  have hw' : 0 < (w : ℝ) := by positivity
  have hc : 1 ≤ w * count w (1 / w) i := by
    obtain _ | i := i
    · rw [count_zero, mul_one]; exact_mod_cast hw₀
    exact (critical_count hw₀ i).1
  have he := count_close hw₀ ht hu hD hd
    ((show (i : ℝ) ≤ r by exact_mod_cast (show i ≤ r by omega)).trans hr)
  have h₁ : w * reserve w t D r i ≤ t / 16 := by
    unfold reserve
    split
    · exact le_of_eq (by field_simp)
    rw [mul_zero]; positivity
  have h₂ : w * exchange w t D r i ≤ t / 256 := by
    unfold exchange
    split
    · simpa using length_cost hu ht 1
    rw [mul_zero]; positivity
  apply le_of_mul_le_mul_left _ hw'
  linarith only [ht, h₁, h₂, mul_le_mul_of_nonneg_left hc ht,
    mul_le_mul_of_nonneg_left he (mul_nonneg hw'.le ht),
    mul_le_mul_of_nonneg_right hu ht]

private theorem prefix_le (ht : 0 ≤ t) (hr : (r : ℝ) ≤ D * w)
    (hj : 2 * j < r - 2 * w) :
    ∑ i ∈ range (j + 1), rest w t D r i ≤
      t * mass w t (j + 1) - (↑(j + 1 - 2 * w) : ℝ) * (t / 16) ^ 2 := by
  have he (i) (hi : i ∈ range (j + 1)) :
      exchange w t D r i = if 2 * w ≤ i then (t / 16) ^ 2 else 0 := by
    have := mem_range.1 hi
    simp [exchange, hr, show 2 * i < r - 2 * w by omega]
  have hf : (range (j + 1)).filter (fun i => 2 * w ≤ i) = Ico (2 * w) (j + 1) := by
    ext i
    simp [and_comm]
  unfold rest
  rw [sum_sub_distrib, sum_sub_distrib, sum_congr rfl he, ← sum_filter, hf,
    sum_const, Nat.card_Ico, nsmul_eq_mul, ← mul_sum]
  exact sub_le_sub (sub_le_self _ (sum_nonneg fun i _ =>
    mul_nonneg (by norm_num) (reserve_nonneg ht _ _ _ _))) le_rfl

private theorem suffix (hw : 0 < w) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hD : 2 ≤ D) (hd : 2048 * (1 - w * t) * D ≤ 1)
    (hr : (r : ℝ) ≤ D * w) (hj : 2 * j < r - 2 * w) :
    t * (∑ i ∈ Ico (r - 2 * w - j) (r - w), count w (1 / w) i) ≤
      (∑ i ∈ Ico (r - 2 * w - j) (r - w), rest w t D r i) +
        t / 8 + (↑(w + j) : ℝ) * (t / 16) ^ 2 := by
  let I := Ico (r - 2 * w - j) (r - w)
  have hb (i) (hi : i ∈ I) : t * count w (1 / w) i ≤
      rest w t D r i + 2 * reserve w t D r i + (t / 16) ^ 2 := by
    have := mem_Ico.1 hi
    have he : exchange w t D r i = 0 := by simp [exchange, show ¬2 * i < r - 2 * w by omega]
    have h₁ := count_close hw ht hu hD hd
      ((show (i : ℝ) ≤ r by exact_mod_cast (show i ≤ r by omega)).trans hr)
    rw [rest, he]
    linarith only [mul_le_mul_of_nonneg_left h₁ ht]
  have hs : ∑ i ∈ I, reserve w t D r i ≤ t / 16 := by
    rw [← reserve_sum hw (by omega : 2 * w ≤ r) hr t]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.2 (mem_Ico.1 hi).2)
      (fun _ _ _ => reserve_nonneg ht _ _ _ _)
  have hc := sum_le_sum hb
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const,
    nsmul_eq_mul, show I.card = w + j by unfold I; rw [Nat.card_Ico]; omega] at hc
  exact hc.trans (add_le_add_left (add_le_add_right (by linarith only [hs]) _) _)

/-- The loss of mass in the suffix scales with its length. Removing
the exchange weight from the corresponding prefix cancels this term.
The residual cost of at most three widths fits in the critical slack. -/
private theorem balanced (hw : 2 ≤ w) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hD : 2 ≤ D) (hd : 2048 * (1 - w * t) * D ≤ 1)
    (hr : (r : ℝ) ≤ D * w) (hj : 2 * j < r - 2 * w) :
    (∑ i ∈ range (j + 1), rest w t D r i) +
      (∑ i ∈ range (r - 2 * w - j), rest w t D r i) ≤
      ∑ i ∈ range (r - w), rest w t D r i := by
  rw [← le_sub_iff_add_le, ← sum_Ico_eq_sub _ (by omega : r - 2 * w - j ≤ r - w)]
  have h₁ := prefix_le ht hr hj
  have h₂ := suffix (by omega : 0 < w) ht hu hD hd hr hj
  have h₃ := mul_le_mul_of_nonneg_left (tail_slack hw ht hu (by omega : j < r - 2 * w)) ht
  have h₄ : (↑(w + j) : ℝ) ≤ ↑(j + 1 - 2 * w) + ↑(3 * w : ℕ) := by
    exact_mod_cast (show w + j ≤ j + 1 - 2 * w + 3 * w by omega)
  linarith only [h₁, h₂, h₃, ht, mul_le_mul_of_nonneg_right h₄ (sq_nonneg (t / 16)),
    length_cost hu ht 3]

theorem rest_dominates (hw : 2 ≤ w) (ht : 0 ≤ t) (hu : w * t ≤ 1)
    (hD : 2 ≤ D) (hd : 2048 * (1 - w * t) * D ≤ 1)
    (hr : (r : ℝ) ≤ D * w) : Dominates w r (rest w t D r) := by
  intro j hj
  rcases le_or_gt (r - 2 * w) j with h | h
  · rw [Nat.sub_eq_zero_of_le h, sum_range_zero, add_zero]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hj) fun i hi _ =>
      rest_nonneg hw ht hu hD hd (mem_range.1 hi)
  by_cases hh : 2 * j < r - 2 * w
  · exact balanced hw ht hu hD hd hr hh
  have he := balanced hw ht hu hD hd hr
    (by omega : 2 * (r - 2 * w - j - 1) < r - 2 * w)
  rw [show r - 2 * w - j - 1 + 1 = r - 2 * w - j by omega,
    show r - 2 * w - (r - 2 * w - j - 1) = j + 1 by omega, add_comm] at he
  exact he

end Renewal
