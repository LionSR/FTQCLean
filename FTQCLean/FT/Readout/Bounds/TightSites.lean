/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Bounds.TightRow

/-!
# Fitting all site constraints at the independent row minimum

Leave the last doubling tick and two final full ticks out of the
ordinary service interval. A row lower bound gives expansion for
the three matchings. The upper bound gives space for the busiest
sites even if all of them require one port before the tree finishes.
-/

open StabCode

namespace PauliReadout

variable {n r w c D h : ℕ}

theorem TailCap.mono {d s z d' z' : ℕ} (ht : TailCap n r w d s z)
    (hd : d ≤ d') (hz : z ≤ z') : TailCap n r w d' s z' :=
  ⟨lt_of_lt_of_le ht.1 (by omega), ht.2.trans (Nat.add_le_add_left
    (Nat.mul_le_mul (by omega) hz) _)⟩

theorem ClockScale.square (hs : ClockScale n r w) : 64 * r ^ 2 ≤ w :=
  (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by have := hs.rank; omega)
    (by decide : 2 ≤ 3))).trans hs.room

/-- Even after allowing for every busiest site, enough distinct
anticommuting sites remain to choose the sign switches. -/
theorem ClockScale.clashes (hs : ClockScale n r w) (hp : PackedWeight n r w) :
    2 * n + 2 * r ^ 2 + packedTail r ≤ 3 * w := by
  have hr := hs.rank
  have ht := (Nat.mul_le_mul_right (packedTail r) (show 8 ≤ 2 * r by omega)).trans hs.peak
  have := hp.weight
  have := hs.square
  have := Nat.le_self_pow (by decide : 2 ≠ 0) r
  omega

namespace TightRow

variable (p : TightRow r w c D h)
include p

/-- A row has room to support almost the full matching demand
on its own, even after losing a full and a partial tick. -/
theorem reserve : (r - 4) * c + (2 * r + slots c h + c + 2 * r ^ 2) ≤ w := by
  have hr := p.rank
  have hd := p.middle
  have hh := p.cost (by omega : r - 4 + 1 ≤ D + 1)
  rw [add_mul, one_mul] at hh
  have := p.ports
  have := p.many
  have := Nat.le_self_pow (by decide : 2 ≠ 0) r
  omega

theorem width : 12 * (r * c) ≤ 13 * w := by
  have hr := p.rank
  have ht := p.reserve
  have he : r * c = (r - 4) * c + 4 * c := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have := Nat.mul_le_mul_right c (by omega : 48 ≤ r - 4)
  omega

theorem broad (hp : PackedWeight n r w) (hs : ClockScale n r w) :
    Broad n r w c (2 * r + slots c h + c + 2 * r ^ 2) 12 := by
  have hw := p.width
  have h₁ := hp.weight
  have h₂ := hs.square
  have h₃ := hs.low
  have h₄ := hs.rank
  have h₅ := Nat.le_self_pow (by decide : 2 ≠ 0) r
  have hx : r * (2 * r + slots c h + c + 2 * r ^ 2) ≤ 3 * w := by
    have hy := Nat.mul_le_mul_left r (min_le_left c (2 ^ (h + 1) - c))
    change r * slots c h ≤ r * c at hy
    linarith only [hw, hy, h₂, hs.room]
  refine ⟨by omega, p.reserve, by decide, ?_⟩
  dsimp only
  omega

/-- Even the smaller full service quota can absorb half the
row weight in critical sites. -/
theorem half : w / 2 ≤ (D + 1) * (c - r) := by
  have hr := p.rank
  have hd := p.middle
  have hh := p.fits
  have hl := p.lower
  have hu := p.size.1
  have h₁ : w ≤ (D + 1) * c + 2 * c := by
    rw [pow_succ] at hh
    omega
  have h₂ : 4 * c ≤ (D + 1) * c := Nat.mul_le_mul_right c (by omega)
  have h₃ := Nat.mul_le_mul_left (D + 1) hu
  rw [mul_left_comm] at h₃
  rw [Nat.mul_sub]
  omega

/-- When every tick after the delay is essential, the leftover
ports still suffice to serve the whole maximum-load layer. -/
theorem first_ports (hp : PackedWeight n r w) (hs : ClockScale n r w)
    (he : packedDegree r = D + 3) : packedTail r ≤ (D + 3) * slots c h := by
  have hr := p.rank
  have ht := p.start
  unfold firstClock at ht
  have hl := p.early
  have hh : h = growth r := by omega
  have hw := (growth_bounds hp (by omega)).2
  rw [he, ← hh, show D + 3 - 2 = D + 1 by omega] at hw
  have h₀ : 2 * packedTail r ≤ 2 ^ (h + 1) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < r)
    rw [mul_left_comm, ← mul_assoc]
    have := degree_bounds r
    exact hs.peak.trans (hw.trans (Nat.mul_le_mul_right _ (by omega)))
  have h₁ := p.cost (show D + 1 ≤ D + 1 from le_rfl)
  have h₂ : (D + 1) * slots c h + (D + 1) * c = (D + 1) * 2 ^ (h + 1) := by
    rw [← mul_add, p.ports]
  have := p.size.1
  have := p.upper
  have := degree_bounds r
  have := Nat.mul_le_mul_right (slots c h) (show D + 1 ≤ D + 3 by omega)
  omega

/-- All three matching steps fit, including the partial tick. -/
theorem window (hp : PackedWeight n r w) (hs : ClockScale n r w) :
    PivotWindow n r w c D h 12 (upperLayer r) (upperLayer r) := by
  have hr := p.rank
  have hd := p.middle
  have hc := p.size.1
  have hw := hs.square
  have hh := hs.clashes hp
  refine ⟨p.degree, ?_, by omega, by omega, p.upper, p.capacity, by omega,
    by omega, p.broad hp hs, Or.inr (hs.high.mono (by omega) p.half), ?_⟩
  · rcases p.degree.eq_or_lt with he | he
    · exact Or.inr (le_min (p.first_ports hp hs he) (by omega))
    exact Or.inl he
  exact Or.inr (hs.high.mono (by omega) (le_min
    (p.half.trans (Nat.mul_le_mul_right _ (by omega))) (by omega)))

end TightRow
end PauliReadout
