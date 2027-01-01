/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.FirstClock
import FTQCLean.Binary.WeightFloor.SavingBounds

/-!
# Uniform estimates for packed blocks

The load tests for the three tightest scheduling steps need just
two exponential moments and the peak counts of the constructed
bases. The same inequalities hold for all ranks from 64 onwards.
-/

open StabCode F2.WeightFloor

namespace PauliReadout

variable {n r w : ℕ}

/-- A fixed threshold for all the early steps. -/
def upperLayer (r : ℕ) := 2 * r / 3 - 3

/-- Sufficient numerical scale for a uniform proof. -/
structure ClockScale (n r w : ℕ) : Prop where
  rank : 64 ≤ r
  room : 64 * r ^ 3 ≤ w
  low : saving r 12 ≤ w
  high : TailCap n r w (r - 3) (upperLayer r) (w / 2)
  peak : 2 * r * packedTail r ≤ w

namespace ClockScale

private theorem room_pow (hr : 64 ≤ r) : 64 * r ^ 3 ≤ 2 ^ (r - 3) := by
  induction r, hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    have ht := Nat.pow_le_pow_left (by omega : 4 * (r + 1) ≤ 5 * r) 3
    rw [mul_pow, mul_pow] at ht
    rw [show r + 1 - 3 = r - 3 + 1 by omega, pow_succ 2]
    norm_num at ht
    omega

/-- Increasing the rank by three multiplies the numerator
by 27 and the available denominator by 32. -/
private theorem tilted (hr : 64 ≤ r) : 3 ^ r ≤ 2 ^ upperLayer r * 2 ^ (r - 1) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hl : r < 67
    · interval_cases r <;> decide +kernel
    have hh := ih (r - 3) (by omega) (by omega)
    have he : upperLayer r = upperLayer (r - 3) + 2 := by unfold upperLayer; omega
    calc
      _ = 3 ^ (r - 3) * 27 := by
        rw [show 27 = 3 ^ 3 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ 2 ^ upperLayer (r - 3) * 2 ^ (r - 3 - 1) * 32 :=
        Nat.mul_le_mul hh (by decide)
      _ = _ := by
        rw [he, show r - 1 = r - 3 - 1 + 3 by omega, pow_add, pow_add]
        ring

private theorem peak_pow {s : ℕ} (hs : 29 ≤ s) : 13 * (s + 3) * 3 ^ s ≤ 4 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide +kernel
  | succ s hs ih =>
    rw [pow_succ, pow_succ]
    have ht := Nat.mul_le_mul_right (3 ^ s) (show 3 * (s + 1 + 3) ≤ 4 * (s + 3) by omega)
    linarith only [ht, ih]

private theorem peak_bound (hr : 64 ≤ r) : 2 * r * packedTail r ≤ 2 ^ (r - 3) := by
  let s := (r - 5) / 2
  have hs : 29 ≤ s ∧ r ≤ 2 * (s + 3) ∧ 2 * s + 2 ≤ r - 3 := by unfold s; omega
  have ht : packedTail r ≤ 13 * 3 ^ s := by
    have hh := Nat.pow_le_pow_left (by decide : 2 ≤ 3) s
    unfold packedTail
    split
    · refine (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show (r - 2) / 2 ≤ s + 2 by unfold s; omega)).trans ?_
      rw [pow_add]
      omega
    change 3 ^ s + 6 * (2 ^ (s + 1) - 1) ≤ 13 * 3 ^ s
    rw [pow_succ]
    omega
  calc
    _ ≤ 2 * (2 * (s + 3)) * (13 * 3 ^ s) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hs.2.1) ht
    _ ≤ 4 ^ s * 4 := by linarith only [peak_pow hs.1]
    _ = 2 ^ (2 * s + 2) := by rw [pow_add, pow_mul]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hs.2.2

private theorem low_bound (hr : 64 ≤ r) : saving r 12 ≤ 2 ^ (r - 3) := by
  have hh := (saving_small (by omega : 12 ≤ r)).trans (tilted hr)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 * 2 ^ (r - 12))
  refine hh.trans ?_
  rw [← pow_add, ← pow_succ', ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold upperLayer; omega)

private theorem high_bound (hp : PackedWeight n r w) (hr : 64 ≤ r) :
    TailCap n r w (r - 3) (upperLayer r) (w / 2) := by
  let s := upperLayer r
  have hs : s ≤ r ∧ 3 ≤ 2 * (r - 3) - 3 * s := by unfold s upperLayer; omega
  have hh : r * 2 ^ (r - 1) + saving r s ≤ 2 ^ r * s + 2 ^ (r - 2) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 * 2 ^ s)
    refine (saving_large hs.1).trans ?_
    rw [mul_add (2 * 2 ^ s) (2 ^ r * s)]
    refine Nat.add_le_add_left ((tilted hr).trans_eq ?_) _
    rw [show r - 1 = r - 2 + 1 by omega, pow_succ]
    ring
  have hw : 2 * (r * w) ≤ r * 2 ^ (r - 1) := by
    rw [show r - 1 = r - 2 + 1 by omega, pow_succ, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (near_weight hp).1)
  have hn : 2 ^ r ≤ 3 * n + 1 + 7 := by have := hp.size; omega
  have he := Nat.mul_le_mul_right s hn
  have hu := (near_weight hp).2
  have hl : 64 * s ≤ w := by
    have hs' := hs.1.trans (Nat.le_self_pow (by decide : 3 ≠ 0) r)
    have := (Nat.mul_le_mul_left 64 hs').trans (room_pow hr)
    rw [show r - 2 = r - 3 + 1 by omega, pow_succ] at hu
    have hh : 2 ≤ 2 ^ (r - 3) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 1 ≤ r - 3)
    omega
  refine ⟨by unfold upperLayer; omega, ?_⟩
  change 2 * (r * w) + saving r s ≤ (3 * n + 1) * s + (2 * (r - 3) - 3 * s) * (w / 2)
  have ht := Nat.mul_le_mul_right (w / 2) hs.2
  rw [add_mul (3 * n + 1)] at he
  have : 1 ≤ s := by unfold s upperLayer; omega
  omega

/-- No rank-dependent testing is required above this cutoff. -/
theorem of_rank (hp : PackedWeight n r w) (hr : 64 ≤ r) : ClockScale n r w := by
  have hw : 2 ^ (r - 3) ≤ w := by
    have hu := (near_weight hp).2
    rw [show r - 2 = r - 3 + 1 by omega, pow_succ] at hu
    have : 2 ≤ 2 ^ (r - 3) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r - 3)
    omega
  exact ⟨hr, (room_pow hr).trans hw, (low_bound hr).trans hw, high_bound hp hr,
    (peak_bound hr).trans hw⟩

end ClockScale
end PauliReadout
