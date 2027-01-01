/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Renewal.Reserve

/-!
# An exact exchange between one cycle and two

For a given total length r, a single cycle of span k borrows the
configurations containing two reserved cycles of lengths k and r-k.
The reverse order contributes too. A three-way comparison suffices
because the two reserved lengths can be used in either order. The
identity of the total weights makes this a comparison without error.
-/

open Finset

namespace Renewal

variable {w r k : ℕ} {t D : ℝ}

/-- Contribution of ordered pairs with first length k. -/
noncomputable def twins (w : ℕ) (t D : ℝ) (r : ℕ) (g : ℕ → ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k - w), ∑ j ∈ range (r - k - w),
    reserve w t D k i * reserve w t D (r - k) j * g k i j

private theorem total_exchange (hw : 0 < w) (hk : exchange w t D r k ≠ 0) (z : ℝ) :
    exchange w t D r k * z = ∑ i ∈ range (k - w), ∑ j ∈ range (r - k - w),
      reserve w t D k i * reserve w t D (r - k) j * z := by
  have hh := exchange_support hk
  obtain ⟨hr, h₁, h₂⟩ := hh
  have ha := reserve_sum hw h₁
    ((show (k : ℝ) ≤ r by exact_mod_cast (show k ≤ r by omega)).trans hr) t
  have hb := reserve_sum hw (by omega : 2 * w ≤ r - k)
    ((show (↑(r - k) : ℝ) ≤ r by exact_mod_cast (Nat.sub_le r k)).trans hr) t
  simp only [← sum_mul, ← mul_sum, ha, hb, exchange, ite_eq_left (exchange_support hk), sq]

private theorem twins_nonpos (ht : 0 ≤ t) {g : ℕ → ℕ → ℕ → ℝ}
    (hg : ∀ i < k - w, ∀ j < r - k - w, reserve w t D k i ≠ 0 →
      reserve w t D (r - k) j ≠ 0 → g k i j ≤ 0) :
    twins w t D r g k ≤ 0 := by
  refine sum_nonpos fun i hi => sum_nonpos fun j hj => ?_
  rcases (reserve_nonneg ht w D k i).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  rcases (reserve_nonneg ht w D (r - k) j).eq_or_lt with hb | hb
  · rw [← hb, mul_zero, zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hb).le
    (hg i (mem_range.1 hi) j (mem_range.1 hj) ha.ne' hb.ne')

private theorem swap (hw : 0 < w) (ht : 0 ≤ t) {f : ℕ → ℝ} {g : ℕ → ℕ → ℕ → ℝ}
    (hk : exchange w t D r k ≠ 0)
    (hg : ∀ i < k - w, ∀ j < r - k - w, reserve w t D k i ≠ 0 →
      reserve w t D (r - k) j ≠ 0 → f k + g k i j + g (r - k) j i ≤ 0) :
    exchange w t D r k * f k + twins w t D r g k +
      (exchange w t D r (r - k) * f (r - k) + twins w t D r g (r - k)) ≤ 0 := by
  have hs := exchange_support hk
  have h₀ : exchange w t D r (r - k) = 0 := by
    unfold exchange
    split
    · omega
    rfl
  rw [h₀, zero_mul, zero_add, total_exchange hw hk, twins, twins, show r - (r - k) = k by omega,
    sum_comm (s := range (r - k - w)), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_nonpos fun i hi => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_nonpos fun j hj => ?_
  rw [mul_comm (reserve _ _ _ (r - k) j), ← mul_add, ← mul_add]
  rcases (reserve_nonneg ht w D k i).eq_or_lt with ha | ha
  · rw [← ha, zero_mul, zero_mul]
  rcases (reserve_nonneg ht w D (r - k) j).eq_or_lt with hb | hb
  · rw [← hb, mul_zero, zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos ha hb).le
    (hg i (mem_range.1 hi) j (mem_range.1 hj) ha.ne' hb.ne')

/-- A three-way exchange preserves both single-cycle and double-cycle
weights. The hypothesis compares one single cycle and both possible
orders of the two reserved cycles. -/
theorem exchange_le (hw : 0 < w) (ht : 0 ≤ t) (f : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℝ)
    (h₀ : ∀ k ≤ r, ∀ i < k - w, ∀ j < r - k - w, reserve w t D k i ≠ 0 →
      reserve w t D (r - k) j ≠ 0 → g k i j ≤ 0)
    (h₃ : ∀ k ≤ r, exchange w t D r k ≠ 0 →
      ∀ i < k - w, ∀ j < r - k - w, reserve w t D k i ≠ 0 →
      reserve w t D (r - k) j ≠ 0 → f k + g k i j + g (r - k) j i ≤ 0) :
    (∑ k ∈ range (r - w), exchange w t D r k * f k) +
      (∑ k ∈ range (r + 1), twins w t D r g k) ≤ 0 := by
  let a (k : ℕ) := exchange w t D r k * f k + twins w t D r g k
  have h (k : ℕ) (hk : k ∈ range (r + 1)) : a k + a (r - k) ≤ 0 := by
    have hk' := Nat.le_of_lt_succ (mem_range.1 hk)
    by_cases he : exchange w t D r k = 0
    swap
    · exact swap hw ht he (h₃ _ hk' he)
    by_cases he' : exchange w t D r (r - k) = 0
    swap
    · rw [add_comm]
      have hs := swap hw ht he' (h₃ _ (Nat.sub_le _ _) he')
      rw [Nat.sub_sub_self hk'] at hs
      exact hs
    unfold a
    rw [he, he', zero_mul, zero_mul, zero_add, zero_add]
    exact add_nonpos (twins_nonpos ht (h₀ _ hk')) (twins_nonpos ht (h₀ _ (Nat.sub_le _ _)))
  have hs := sum_nonpos h
  have he := sum_range_reflect a (r + 1)
  rw [Nat.add_sub_cancel] at he
  rw [sum_add_distrib, he] at hs
  have hh : ∑ k ∈ range (r + 1), a k ≤ 0 := by linarith only [hs]
  unfold a at hh
  rw [sum_add_distrib] at hh
  rw [sum_subset (range_mono (by omega : r - w ≤ r + 1)) (by
    intro k _ hk
    have := mem_range.not.1 hk
    rw [show exchange w t D r k = 0 by
      by_contra h'
      have := exchange_support h'
      omega, zero_mul])]
  exact hh

/-- One reserved first cycle followed by an arbitrary payoff. -/
noncomputable def reserved (w : ℕ) (t D : ℝ) (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), ∑ i ∈ range (k - w), reserve w t D k i * f k i

private theorem lengths (n : ℕ) (P : ℕ → ℕ → ℝ) :
    (∑ k ∈ range (n + 1), ∑ l ∈ range (n - k + 1), P k l) =
      ∑ r ∈ range (n + 1), ∑ k ∈ range (r + 1), P k (r - k) := by
  refine Eq.trans (b := ∑ k ∈ range (n + 1), ∑ r ∈ range (n + 1),
    if k ≤ r then P k (r - k) else 0) ?_ ?_
  · refine sum_congr rfl fun k hk => ?_
    have he : (range (n + 1)).filter (fun r => k ≤ r) = Ico k (n + 1) := by
      ext i
      simp [and_comm]
    rw [← sum_filter, he, sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by
      have := mem_range.1 hk; omega]
    simp only [Nat.add_sub_cancel_left]
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  have he : (range (n + 1)).filter (fun k => k ≤ r) = range (r + 1) := by
    ext i
    simp only [mem_range, mem_filter] at hr ⊢
    omega
  rw [← sum_filter, he]

/-- Read two consecutive reserved cycles by their total length. -/
theorem reserved_twice (w : ℕ) (t D : ℝ) (n : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    reserved w t D n (fun k i => reserved w t D (n - k) (F k i)) =
      ∑ r ∈ range (n + 1), ∑ k ∈ range (r + 1),
        twins w t D r (fun k i j => F k i (r - k) j) k := by
  simp only [reserved, twins, mul_sum, ← mul_assoc]
  rw [sum_congr rfl fun _ _ => sum_comm, lengths]

theorem reserved_nonpos (ht : 0 ≤ t) {n : ℕ} {f : ℕ → ℕ → ℝ}
    (h : ∀ k ≤ n, ∀ i < k - w, reserve w t D k i ≠ 0 → f k i ≤ 0) :
    reserved w t D n f ≤ 0 := by
  refine sum_nonpos fun k hk => sum_nonpos fun i hi => ?_
  rcases (reserve_nonneg ht w D k i).eq_or_lt with he | he
  · rw [← he, zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos he.le
    (h k (Nat.le_of_lt_succ (mem_range.1 hk)) i (mem_range.1 hi) he.ne')

end Renewal
