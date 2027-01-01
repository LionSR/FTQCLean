/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.ExactClocks

/-!
# Productive layers in a fast readout

Using `T` in the denominator of a gate or control estimate loses
the cost of the doubling prefix. Charging `r` instead would ignore
the time saved by making fewer copies at looser deadlines. The
effective length `T - max(0,r-2-⌈log₂ T⌉)` resolves the difference
to within two ticks simultaneously at all feasible deadlines.
-/

open StabCode

namespace PauliReadout

variable {n r w T c : ℕ}

/-- Productive part of the clock up to a bounded rounding error. -/
def productive (r T : ℕ) := T - (r - 2 - Nat.clog 2 T)

theorem weight_bits (hp : PackedWeight n r w) (hr : 8 ≤ r) : Nat.clog 2 w = r - 2 := by
  obtain ⟨hu, hl⟩ := near_weight hp
  refine (Nat.clog_le_of_le_pow hu).antisymm ?_
  have hh : 4 ≤ 2 ^ (r - 3) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ r - 3)
  rw [show r - 2 = r - 3 + 1 by omega, pow_succ] at hl
  have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (show 2 ^ (r - 3) < w by omega)
  omega

theorem growth_half (hr : 8 ≤ r) :
    2 * (growth r + 1) ≤ firstClock r ∧ r ≤ firstClock r := by
  have := degree_bounds r
  have := growth_ge hr
  have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (show 2 ^ 1 < packedDegree r by omega)
  unfold firstClock growth at *
  omega

/-- Integer capacity envelope for an optimal row, valid at any
deadline admitting an unrestricted number of copies. -/
theorem width_envelope (ht : Nat.clog 2 w < T) (hc : copiesNeeded w T = c)
    (hj : Nat.clog 2 c < T) :
    (T - Nat.clog 2 c) * (c - 1) ≤ w ∧ w ≤ (T - Nat.clog 2 c + 1) * c := by
  have hp : 0 < c := hc ▸ copies_pos w T
  constructor
  · by_cases hl : 1 < c
    · have hr : Requires w c T := hc ▸ requires_needed w T
      have hh := Nat.clog_mono_right 2 (Nat.sub_le c 1)
      have hu := hr.throughput_lt hl (hh.trans_lt hj)
      exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hh _)).trans
        ((startup_cost (by omega) (hh.trans_lt hj)).1.trans hu.le)
    simp [show c = 1 by omega]
  have hh : w ≤ throughput c T := hc ▸ needed_sufficient ht
  exact hh.trans ((startup_cost hp hj).2.trans (Nat.mul_le_mul_right _ (by omega)))

/-- Uniform height estimate. It includes the serial endpoint,
where both height bounds eventually become zero. -/
theorem copies_height (hp : PackedWeight n r w) (hr : 8 ≤ r) (ht : firstClock r ≤ T)
    (hc : copiesNeeded w T = c) :
    r - 2 - Nat.clog 2 T ≤ Nat.clog 2 c ∧ Nat.clog 2 c ≤ r - Nat.clog 2 T := by
  have hh := growth_half hr
  obtain ⟨hT, hj⟩ := growth_suffices hp hr ht
  rw [hc] at hj
  have ht' : Nat.clog 2 c < T := by omega
  have hw := weight_bits hp hr
  have hu : w ≤ T * c := by
    have hf : w ≤ throughput c T := hc ▸ needed_sufficient hT
    have hk : 0 < c := hc ▸ copies_pos w T
    have he := hf.trans (throughput_le_cut hk ht' 0)
    have hm := Nat.mul_le_mul_right c (by omega : T - (0 + 1) + 1 ≤ T)
    rw [add_mul, one_mul] at hm
    rw [pow_zero] at he
    omega
  constructor
  · have hv := hu.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) T)
      (Nat.le_pow_clog (by decide : 1 < 2) c))
    rw [← pow_add] at hv
    have := Nat.clog_le_of_le_pow hv
    omega
  by_cases ha : Nat.clog 2 c = 0
  · omega
  have hc' : 1 < c := Nat.pow_lt_of_lt_clog (show 0 < Nat.clog 2 c by omega)
  have hq : 1 < T := by omega
  have hl : T * (c - 1) ≤ 2 * w := by
    have hv := (width_envelope hT hc ht').1
    have hh := Nat.mul_le_mul_right (c - 1) (by omega : T ≤ 2 * (T - Nat.clog 2 c))
    rw [mul_assoc] at hh
    omega
  have h₁ := Nat.pow_pred_clog_lt_self (b := 2) hq
  have h₂ := Nat.pow_pred_clog_lt_self (b := 2) hc'
  rw [Nat.pred_eq_sub_one] at h₁ h₂
  have hx := Nat.mul_lt_mul_of_lt_of_le h₁ (show 2 ^ (Nat.clog 2 c - 1) ≤ c - 1 by omega)
    (by omega)
  have hy := hx.trans_le (hl.trans (Nat.mul_le_mul_left 2 (near_weight hp).1))
  rw [← pow_add, ← pow_succ'] at hy
  have ht'' := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hy
  have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (show 2 ^ 0 < T from hq)
  omega

/-- The exact minimum allocation is sandwiched by two demands
whose denominators differ by just three ticks. -/
theorem productive_bound (hp : PackedWeight n r w) (hr : 8 ≤ r) (ht : firstClock r ≤ T) :
    (productive r T - 2) * (copiesNeeded w T - 1) ≤ w ∧
      w ≤ (productive r T + 1) * copiesNeeded w T := by
  have hh := growth_half hr
  obtain ⟨hT, hj⟩ := growth_suffices hp hr ht
  obtain ⟨h₁, h₂⟩ := copies_height hp hr ht rfl
  obtain ⟨hl, hu⟩ := width_envelope hT rfl (by omega)
  unfold productive
  exact ⟨(Nat.mul_le_mul_right _ (by omega)).trans hl, hu.trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- Readout prices including integer rounding. Every additional
control costs exactly one additional two-qubit gate. -/
theorem productive_prices (hp : PackedWeight n r w) (hr : 16 ≤ r) (ht : firstClock r ≤ T) :
    let A := leastControls n (n - r) T
    let G := leastGatesAt n (n - r) T
    (productive r T - 2) * (A - r) ≤ r * w ∧
    r * w ≤ (productive r T + 1) * A ∧ G = r * w + (A - r) := by
  obtain ⟨ha, hg⟩ := exact_prices hp hr ht
  obtain ⟨hl, hu⟩ := productive_bound hp (by omega) ht
  dsimp only
  rw [ha, hg]
  have he : (rowPrice r w T).1 - r = r * (copiesNeeded w T - 1) := by
    rw [Nat.mul_sub, mul_one]
    rfl
  rw [he]
  refine ⟨?_, ?_, (mul_add r w _ : r * (w + (copiesNeeded w T - 1)) = _)⟩
  · rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hl
  change _ ≤ _ * (r * copiesNeeded w T)
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ hu

end PauliReadout
