/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Allocation

/-!
# The price of the main panel

The active constraint changes at `k = b² + 2b/3`. Below that
threshold the panel can be close to the proportions `3 : 3 : 2`.
Above it the triangles impose a larger minimum third part.
The bounds retain the dependence on position between squares.
-/

namespace Symp.Checks.TripartiteLatin

/-- Contribution of the main panel to three times the premium,
up to a bounded additive term. -/
def tariff (k b : ℕ) : ℕ :=
  if quota k b ≤ 6 * b then (7 * area k b).sqrt
  else
    let y := (quota k b / 3).sqrt
    8 * y - 2 * b / y

/-- Total premium including all rounding and both corrections. -/
def price (k b : ℕ) := (23 * b + tariff k b) / 3 + 24 * b.sqrt.sqrt + 129

variable {k b x l w z m c g d : ℕ}

namespace Allocation

variable (h : Allocation k b x l w z m c g d)
include h

private theorem balanced_price (hq : quota k b ≤ 6 * b) :
    5 * x + 6 * (z + c) ≤ (7 * area k b).sqrt + 85 := by
  have ha : area k b < 7 * (x + 12) ^ 2 := by
    rcases h.high with hi | hi
    · have := h.eqns.2.1
      omega
    exact hi
  have hx : 7 * x ≤ (7 * area k b).sqrt := Nat.le_sqrt'.mpr (by nlinarith only [h.balanced, h.size])
  have hp : 5 * x + 6 * (z + c) ≤ 7 * x + 85 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x by have := h.size; omega)
    nlinarith only [ha, h.account, h.space, h.reserve]
  omega

private theorem full_price (hq : 6 * b < quota k b) :
    let y := (quota k b / 3).sqrt
    5 * x + 6 * (z + c) ≤ 8 * y - 2 * b / y + 109 := by
  intro y
  have ha : quota k b < 3 * (x + 12) ^ 2 := by
    rcases h.high with hi | hi
    · exact hi
    have := h.eqns.2.1
    omega
  have hx : x ≤ y := Nat.le_sqrt'.mpr (by
    have : 3 * x ^ 2 ≤ quota k b := by nlinarith only [h.low, h.size]
    omega)
  have hu := Nat.mul_le_mul_right (2 * b / y) hx
  have ht := Nat.mul_div_le (2 * b) y
  have hp : 5 * x + 6 * (z + c) + 2 * b / y ≤ 8 * x + 109 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < x by have := h.size; omega)
    nlinarith only [ha, h.account, h.space, h.reserve, h.eqns.2.1, hu, ht]
  omega

/-- Price of the entire width after accounting for the
single endpoints saved on the two even classes. -/
theorem cost : 5 * x + 6 * (z + c) ≤ tariff k b + 109 := by
  unfold tariff
  split
  · rename_i hh
    have := h.balanced_price hh
    omega
  exact h.full_price (by omega)

end Allocation

namespace Range

variable (h : Range k b)
include h

theorem scale : 256 ≤ b.sqrt ∧ 16 ≤ b.sqrt.sqrt ∧ 16 * b.sqrt.sqrt ≤ b.sqrt ∧
    256 * b.sqrt ≤ b := by
  have hu : 256 ≤ b.sqrt := Nat.le_sqrt.mpr h.large
  have hp : 16 ≤ b.sqrt.sqrt := Nat.le_sqrt.mpr hu
  exact ⟨hu, hp, (Nat.mul_le_mul_right _ hp).trans (Nat.sqrt_le _),
    (Nat.mul_le_mul_right _ hu).trans (Nat.sqrt_le _)⟩

theorem small_tariff (hq : quota k b ≤ 6 * b) : tariff k b ≤ 10 * b.sqrt := by
  rw [tariff, ite_eq_left hq]
  have ht := Nat.sqrt_le' (7 * area k b)
  by_contra! hh
  have hp := Nat.pow_le_pow_left hh.le 2
  have hl := h.scale.1
  nlinarith only [ht, hp, h.eqns.2.1, hq, Nat.lt_succ_sqrt' b, hl, Nat.mul_le_mul_right b.sqrt hl]

omit h in
private theorem div_bound {u y : ℕ} (hy : 0 < y) (hu : 3 * y ^ 2 ≤ u * b) :
    6 * y ≤ u * (2 * b / y + 1) := by
  have hr := Nat.mod_lt (2 * b) hy
  have hm := Nat.div_add_mod (2 * b) y
  have ht : 2 * b ≤ y * (2 * b / y + 1) := by rw [Nat.mul_add]; omega
  apply Nat.le_of_mul_le_mul_left _ hy
  nlinarith only [hu, Nat.mul_le_mul_left u ht]

private theorem root (hq : 6 * b < quota k b) :
    let y := (quota k b / 3).sqrt
    0 < y ∧ 3 * y ^ 2 ≤ quota k b := by
  intro y
  have hb := h.large
  refine ⟨Nat.le_sqrt.mpr (by omega), ?_⟩
  have : y ^ 2 ≤ quota k b / 3 := Nat.sqrt_le' _
  omega

/-- Keep the precise squared constants for both intervals. -/
theorem tariff_sq :
    15 * (tariff k b - 1) ^ 2 ≤ 2738 * b ∧
    (quota k b ≤ 8 * b → 6 * (tariff k b - 1) ^ 2 ≤ 841 * b) := by
  by_cases hq : quota k b ≤ 6 * b
  · have hl := Nat.pow_le_pow_left
      ((Nat.sub_le (tariff k b) 1).trans (h.small_tariff hq)) 2
    constructor
    · nlinarith only [hl, Nat.sqrt_le' b, Nat.zero_le b]
    intro _
    nlinarith only [hl, Nat.sqrt_le' b, Nat.zero_le b]
  rw [tariff, ite_eq_right hq]
  dsimp only
  let y := (quota k b / 3).sqrt
  obtain ⟨hp, hh⟩ := h.root (by omega)
  constructor
  · have hy := hh.trans h.eqns.2.2
    have hi := div_bound hp hy
    have hz : 5 * (8 * y - 2 * b / y - 1) ≤ 37 * y := by unfold y; omega
    nlinarith only [Nat.pow_le_pow_left hz 2, hy]
  intro hn
  have hy := hh.trans hn
  have hi := div_bound hp hy
  have hz : 4 * (8 * y - 2 * b / y - 1) ≤ 29 * y := by unfold y; omega
  nlinarith only [Nat.pow_le_pow_left hz 2, hy]

theorem tariff_bound : tariff k b ≤ 14 * b.sqrt := by
  by_contra! hn
  have hu := h.scale.1
  have hl : 14 * b.sqrt ≤ tariff k b - 1 := by omega
  nlinarith only [h.tariff_sq.1, Nat.lt_succ_sqrt' b, hu, Nat.mul_le_mul_right b.sqrt hu,
    Nat.pow_le_pow_left hl 2]

theorem near_tariff (hu : quota k b ≤ 8 * b) : tariff k b ≤ 12 * b.sqrt := by
  by_contra! hn
  have ht := h.scale.1
  have hl : 12 * b.sqrt ≤ tariff k b - 1 := by omega
  nlinarith only [h.tariff_sq.2 hu, Nat.lt_succ_sqrt' b, ht, Nat.mul_le_mul_right b.sqrt ht,
    Nat.pow_le_pow_left hl 2]

end Range

end Symp.Checks.TripartiteLatin
