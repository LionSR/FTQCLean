/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The symmetric equilibrium of the first-price auction

In a sealed-bid first-price auction the highest bidder wins and pays their bid. With `k + 1`
bidders whose values are independent and uniform on `[0, 1]`, the strategy
`β(v) = k v / (k + 1)` (shade the bid by a factor `k / (k + 1)`) is a symmetric Bayes–Nash
equilibrium (Vickrey 1961).

If the `k` opponents bid `β(wᵢ)`, a bid `b ≥ 0` beats a single opponent with probability
`min 1 ((k + 1) b / k)` (`FirstPriceAuction.volume_beat`), so it wins with probability
`winProb k b = min 1 ((k + 1) b / k) ^ k` and earns `(v - b) · winProb k b`.

* `FirstPriceAuction.amgm`: `(k + 1) v tᵏ - k tᵏ⁺¹ ≤ vᵏ⁺¹` for `v, t ≥ 0`, from Bernoulli's
  inequality.
* `FirstPriceAuction.utility_bid`: bidding `β(v)` earns `vᵏ⁺¹ / (k + 1)`.
* `FirstPriceAuction.best_response`: no bid `b ≥ 0` does better, so `β` is an equilibrium.

## References

* W. Vickrey, *Counterspeculation, auctions, and competitive sealed tenders*, J. Finance 16
  (1961).
* V. Krishna, *Auction Theory*, §2.3.
-/

open MeasureTheory Set

namespace FirstPriceAuction

/-- **Weighted AM–GM** in the form needed: `(k + 1) v tᵏ - k tᵏ⁺¹ ≤ vᵏ⁺¹` for `v, t ≥ 0`. -/
theorem amgm (k : ℕ) {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    (k + 1) * v * t ^ k - k * t ^ (k + 1) ≤ v ^ (k + 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · rcases k with _ | k
    · simp
    · simp only [ne_eq, Nat.add_one_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_self]
      positivity
  · have h := one_add_mul_le_pow (a := v / t - 1)
      (by have : 0 ≤ v / t := by positivity
          linarith) (k + 1)
    rw [add_sub_cancel, div_pow, le_div_iff₀ (by positivity)] at h
    push_cast at h
    have e : v / t * t = v := div_mul_cancel₀ v ht.ne'
    calc (k + 1) * v * t ^ k - k * t ^ (k + 1)
        = (1 + ((k : ℝ) + 1) * (v / t - 1)) * t ^ (k + 1) := by
          rw [pow_succ]; linear_combination (-((k : ℝ) + 1) * t ^ k) * e
      _ ≤ v ^ (k + 1) := h

/-- The equilibrium bid `β(v) = k v / (k + 1)`. -/
noncomputable def bid (k : ℕ) (v : ℝ) : ℝ := k * v / (k + 1)

/-- Probability that a bid `b ≥ 0` beats all `k` independent opponents bidding `β(wᵢ)`. -/
noncomputable def winProb (k : ℕ) (b : ℝ) : ℝ := min 1 ((k + 1) * b / k) ^ k

/-- Expected utility of a bidder with value `v` bidding `b`. -/
noncomputable def utility (k : ℕ) (v b : ℝ) : ℝ := (v - b) * winProb k b

/-- A bid `b ≥ 0` beats one opponent of uniform value `w ∈ [0, 1]` bidding `β(w)` with
probability `min 1 ((k + 1) b / k)`. -/
theorem volume_beat {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb : 0 ≤ b) :
    (volume {w ∈ Icc (0 : ℝ) 1 | bid k w < b}).toReal = min 1 ((k + 1) * b / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set x := (k + 1) * b / k
  have hx : 0 ≤ x := by positivity
  have hiff : ∀ w : ℝ, bid k w < b ↔ w < x := fun w => by
    simp only [bid, x]
    rw [div_lt_iff₀ (by positivity), lt_div_iff₀ hk']
    constructor <;> intro h <;> linarith
  rcases le_or_gt x 1 with h1 | h1
  · have : {w ∈ Icc (0 : ℝ) 1 | bid k w < b} = Ico 0 x := by
      ext w; simp only [mem_ofPred_eq, mem_Icc, mem_Ico, hiff]
      constructor
      · rintro ⟨⟨h0, -⟩, h⟩; exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩; exact ⟨⟨h0, by linarith⟩, h⟩
    rw [this, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), min_eq_right h1, sub_zero]
  · have : {w ∈ Icc (0 : ℝ) 1 | bid k w < b} = Icc 0 1 := by
      ext w; simp only [mem_ofPred_eq, mem_Icc, hiff]
      constructor
      · rintro ⟨h, -⟩; exact h
      · rintro ⟨h0, h⟩; exact ⟨⟨h0, h⟩, by linarith⟩
    rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), min_eq_left h1.le]
    norm_num

/-- Bidding `β(v)` earns `vᵏ⁺¹ / (k + 1)`. -/
theorem utility_bid {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv1 : v ≤ 1) :
    utility k v (bid k v) = v ^ (k + 1) / (k + 1) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : (k + 1) * bid k v / k = v := by
    simp only [bid]; field_simp
  simp only [utility, winProb]
  rw [e, min_eq_right hv1]
  simp only [bid]
  field_simp
  ring

/-- **`β` is a best response** to opponents playing `β`: the symmetric Bayes–Nash equilibrium of
the first-price auction with uniform values. -/
theorem best_response {k : ℕ} (hk : 1 ≤ k) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {b : ℝ}
    (hb : 0 ≤ b) : utility k v b ≤ utility k v (bid k v) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [utility_bid hk hv1]
  set x := (k + 1) * b / k with hxdef
  have hbx : b = k * x / (k + 1) := by rw [hxdef]; field_simp
  have hx : 0 ≤ x := by positivity
  simp only [utility, winProb, ← hxdef]
  rcases le_or_gt x 1 with h1 | h1
  · rw [min_eq_right h1, le_div_iff₀ (by positivity), hbx]
    have := amgm k hv0 hx
    have e : (v - k * x / (k + 1)) * x ^ k * (k + 1) = (k + 1) * v * x ^ k - k * x ^ (k + 1) := by
      field_simp; ring
    rw [e]; exact this
  · rw [min_eq_left h1.le, one_pow, mul_one, le_div_iff₀ (by positivity)]
    have h := one_add_mul_le_pow (a := v - 1) (by linarith) (k + 1)
    rw [add_sub_cancel] at h
    push_cast at h
    have hb' : (k : ℝ) / (k + 1) ≤ b := by
      rw [hbx, div_le_div_iff_of_pos_right (by positivity)]; nlinarith
    rw [div_le_iff₀ (by positivity)] at hb'
    nlinarith

/-- Bids are shaded: `β(v) < v` for `v > 0`. -/
theorem bid_lt {k : ℕ} {v : ℝ} (hv : 0 < v) : bid k v < v := by
  simp only [bid]
  rw [div_lt_iff₀ (by positivity)]
  linarith

end FirstPriceAuction
