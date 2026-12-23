/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.FirstPriceAuction
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The all-pay auction and revenue equivalence

In an all-pay auction every bidder pays their bid and the highest bid wins. With `k + 1`
bidders whose values are independent and uniform on `[0, 1]`, the strategy
`β(v) = k vᵏ⁺¹ / (k + 1)` is a symmetric Bayes–Nash equilibrium.

* `AllPayAuction.volume_beat`: bidding `β(x)` beats one opponent with probability `x`, hence
  wins with probability `xᵏ`;
* `AllPayAuction.best_response`: imitating any other type `x ≥ 0` does not help, and
  `AllPayAuction.overbid`: bids above `β(1)` are dominated;
* `AllPayAuction.revenue_equivalence`: the interim expected payment of type `v` is
  `k vᵏ⁺¹ / (k + 1)` in the all-pay, first-price and second-price auctions alike;
* `AllPayAuction.revenue`: the expected revenue is `k / (k + 2)` (the expected second-highest
  of `k + 1` uniform values).
-/

open MeasureTheory Set intervalIntegral

namespace AllPayAuction

/-- The equilibrium bid. -/
noncomputable def bid (k : ℕ) (v : ℝ) : ℝ := k * v ^ (k + 1) / (k + 1)

theorem bid_lt_bid_iff {k : ℕ} (hk : 1 ≤ k) {w x : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x) :
    bid k w < bid k x ↔ w < x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [bid]
  rw [div_lt_div_iff_of_pos_right (by positivity), mul_lt_mul_iff_right₀ hk']
  exact pow_lt_pow_iff_left₀ hw hx (by omega)

/-- Bidding `β(x)` beats an opponent of uniform value `w` bidding `β(w)` with probability `x`. -/
theorem volume_beat {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (volume {w ∈ Icc (0 : ℝ) 1 | bid k w < bid k x}).toReal = x := by
  have : {w ∈ Icc (0 : ℝ) 1 | bid k w < bid k x} = Ico 0 x := by
    ext w
    simp only [mem_ofPred_eq, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩; exact ⟨h0, (bid_lt_bid_iff hk h0 hx0).mp h⟩
    · rintro ⟨h0, h⟩; exact ⟨⟨h0, by linarith⟩, (bid_lt_bid_iff hk h0 hx0).mpr h⟩
  rw [this, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), sub_zero]

/-- Expected utility of type `v` bidding like type `x`: it wins with probability `xᵏ` and
always pays `β(x)`. -/
noncomputable def utility (k : ℕ) (v x : ℝ) : ℝ := v * x ^ k - bid k x

/-- Truthful imitation earns `vᵏ⁺¹ / (k + 1)`. -/
theorem utility_self (k : ℕ) (v : ℝ) : utility k v v = v ^ (k + 1) / (k + 1) := by
  simp only [utility, bid]
  field_simp
  ring

/-- **`β` is a best response**: imitating any type `x ≥ 0` does no better. -/
theorem best_response (k : ℕ) {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    utility k v x ≤ utility k v v := by
  rw [utility_self, le_div_iff₀ (by positivity)]
  have := FirstPriceAuction.amgm k hv hx
  have e : utility k v x * (k + 1) = (k + 1) * v * x ^ k - k * x ^ (k + 1) := by
    simp only [utility, bid]; field_simp
  rw [e]; exact this

/-- **Overbidding is dominated**: a bid `b ≥ β(1)` wins at most surely and costs at least
`β(1)`, so it earns at most `utility k v 1 ≤ utility k v v`. -/
theorem overbid (k : ℕ) {v b : ℝ} (hv : 0 ≤ v) (hb : bid k 1 ≤ b) :
    v - b ≤ utility k v v := by
  have h := best_response k hv zero_le_one
  simp only [utility, one_pow, mul_one] at h ⊢
  linarith

/-- The interim expected payment in the second-price auction: the winner pays the highest
opposing value, whose density is `k wᵏ⁻¹` on `[0, 1]`. -/
noncomputable def secondPricePayment (k : ℕ) (v : ℝ) : ℝ := ∫ w in (0 : ℝ)..v, k * w ^ k

/-- **Revenue equivalence**: the interim expected payment of type `v` is `k vᵏ⁺¹ / (k + 1)` in
the all-pay, the first-price (`β_FP(v) · vᵏ`) and the second-price auction. -/
theorem revenue_equivalence (k : ℕ) (v : ℝ) :
    bid k v = FirstPriceAuction.bid k v * v ^ k ∧ bid k v = secondPricePayment k v := by
  constructor
  · simp only [bid, FirstPriceAuction.bid]; ring
  · simp only [bid, secondPricePayment, intervalIntegral.integral_const_mul, integral_pow]
    ring

/-- **Expected revenue** `k / (k + 2)` from `k + 1` bidders. -/
theorem revenue (k : ℕ) : (k + 1) * ∫ v in (0 : ℝ)..1, bid k v = k / (k + 2) := by
  simp only [bid, div_eq_mul_inv, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  push_cast
  ring

end AllPayAuction
