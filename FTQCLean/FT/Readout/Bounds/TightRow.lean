/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.Scale

/-!
# Minimum-width row at an early deadline

Keep the last doubling cut fixed even when decreasing the width
by one. On the whole closed dyadic interval its capacity is affine,
including both endpoints. Thus integrality costs strictly less
than one full row of ticks in the lower bound for the workload.
-/

open StabCode

namespace PauliReadout

variable {n r w T a c D h : ℕ}

/-- Exact capacity on a closed dyadic interval. -/
theorem throughput_interval (hl : 2 ^ h ≤ a) (hu : a ≤ 2 ^ (h + 1)) (D : ℕ) :
    throughput a (D + (h + 1) + 2) = 2 ^ (h + 1) + (D + 1) * a := by
  rcases hl.eq_or_lt with he | he
  · subst a
    rw [throughput, Nat.clog_pow _ _ (by decide), pow_succ,
      show D + (h + 1) + 2 - (h + 1) = D + 2 by omega]
    ring
  have hh : Nat.clog 2 a = h + 1 := by
    have := Nat.clog_le_of_le_pow hu
    have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr he
    omega
  rw [throughput, hh, show D + (h + 1) + 2 - (h + 1 + 1) = D + 1 by omega]

theorem Requires.throughput_lt (hr : Requires w c T) (hc : 1 < c)
    (ht : Nat.clog 2 (c - 1) < T) : throughput (c - 1) T < w := by
  rcases hr with hh | ⟨q, hq⟩
  · omega
  exact (throughput_le_cut (by omega) ht q).trans_lt hq

/-- Integer bracket for the minimum width of one measured check. -/
structure TightRow (r w c D h : ℕ) : Prop where
  rank : 64 ≤ r
  many : 16 * r ^ 2 ≤ c
  start : firstClock r ≤ D + (h + 1) + 2
  early : h ≤ growth r
  lower : 2 ^ h < c
  upper : c ≤ 2 ^ (h + 1)
  fits : w ≤ 2 ^ (h + 1) + (D + 1) * c
  minimal : 2 ^ (h + 1) + (D + 1) * (c - 1) < w

namespace TightRow

theorem of_clock (hp : PackedWeight n r w) (hs : ClockScale n r w)
    (hl : firstClock r ≤ T) (hu : T ≤ firstClock r + 5) :
    ∃ D h, T = D + (h + 1) + 2 ∧ TightRow r w (copiesNeeded w T) D h := by
  let c := copiesNeeded w T
  let h := Nat.clog 2 c - 1
  let D := T - (h + 3)
  have hr := hs.rank
  have hd := degree_bounds r
  obtain ⟨hT, hj⟩ := growth_suffices hp (by omega) hl
  have hh : h ≤ growth r := by change Nat.clog 2 c ≤ _ at hj; unfold h; omega
  have he : T = D + (h + 1) + 2 := by unfold firstClock at hl; unfold D; omega
  have ht : T ≤ 3 * r := by unfold firstClock growth at hu; omega
  have hw : w ≤ throughput c T := needed_sufficient hT
  have hc : 0 < c := copies_pos _ _
  have hm : 16 * r ^ 2 ≤ c := by
    have hq : w ≤ 1 + (T - 1) * c :=
      hw.trans (throughput_le_cut hc (by omega) 0)
    have hv : w ≤ 3 * r * c := by
      have hh' := Nat.mul_le_mul_right c (by omega : T - 1 + 1 ≤ 3 * r)
      rw [add_mul, one_mul] at hh'
      omega
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 3 * r)
    linarith only [hs.room, hv, show 0 ≤ r ^ 3 from Nat.zero_le _]
  have hc' : 1 < c := by have := Nat.le_self_pow (by decide : 2 ≠ 0) r; omega
  have hj' : Nat.clog 2 c = h + 1 := by
    have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (show 2 ^ 0 < c from hc')
    unfold h
    omega
  have hl' : 2 ^ h < c := Nat.pow_lt_of_lt_clog (by omega)
  have hu' : c ≤ 2 ^ (h + 1) := by rw [← hj']; exact Nat.le_pow_clog (by decide) _
  have hm' : throughput (c - 1) T < w :=
    (requires_needed w T).throughput_lt hc' (by
      change Nat.clog 2 (c - 1) < T
      have : Nat.clog 2 (c - 1) ≤ Nat.clog 2 c :=
        Nat.clog_mono_right _ (Nat.sub_le _ _)
      omega)
  rw [he, throughput_interval hl'.le hu'] at hw
  rw [he, throughput_interval (by omega : 2 ^ h ≤ c - 1) ((Nat.sub_le _ _).trans hu')] at hm'
  exact ⟨D, h, he, hr, hm, hl.trans_eq he, hh, hl', hu', hw, hm'⟩

variable (p : TightRow r w c D h)
include p

theorem degree : packedDegree r ≤ D + 3 := by
  have := p.start
  unfold firstClock at this
  have := p.early
  omega

theorem middle : r - 4 ≤ D := by have := p.degree; have := degree_bounds r; omega

theorem size : 16 * r ≤ c ∧ 2 * r + 2 * r ^ 2 ≤ c := by
  have := p.many
  have := Nat.le_self_pow (by decide : 2 ≠ 0) r
  omega

theorem ports : slots c h + c = 2 ^ (h + 1) := by
  have ht := p.lower
  have hu := p.upper
  unfold slots
  rw [pow_succ] at hu ⊢
  omega

theorem capacity : w ≤ (D + 2) * c + slots c h := by
  have := p.ports
  have := p.fits
  rw [add_mul] at this
  rw [add_mul]
  omega

/-- Loads at a minimum-width group cannot be arbitrarily small. -/
theorem cost {j : ℕ} (hj : j ≤ D + 1) : 2 ^ (h + 1) + j * c ≤ w + j := by
  have hh := p.minimal
  have ht := Nat.mul_le_mul_right (c - 1) hj
  have hc : 1 ≤ c := by have := p.size; have := p.rank; omega
  have he : j * c = j * (c - 1) + j := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hc]
  omega

end TightRow
end PauliReadout
