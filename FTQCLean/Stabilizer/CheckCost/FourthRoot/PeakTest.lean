/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Profile

/-!
# A finite test for a proposed cap on the busiest qubit

Use `t = ⌊√k⌋`, cap `U = 3t+1-ρ` and total charge
`X = J + 6(r-ℓ)`. The cut bounds the largest class by
`t + δ + (U-ℓ)`. This in turn bounds `X` by `Y + 18(U-ℓ)`.
In both comparisons the loss due to moving away from the cap
is controlled by a linear inequality on the relevant interval.
-/

namespace StabCode.Work

/-- Sufficient conditions for the edge count at the proposed
peak cap. All conditions are integer inequalities. -/
structure PeakTest (k e ρ δ Y : ℕ) : Prop where
  high : 11 * slack k e ≤ k.sqrt
  charge : 6 * e + 22 + 2 * (k.sqrt + δ) ≤ 16 * (3 * k.sqrt + 1 - ρ) + Y
  cut : 84 * (k - k.sqrt ^ 2 + 2 * k.sqrt + 2 * δ) +
      21 * (5 * δ ^ 2 + 6 * δ * ρ + ρ ^ 2) + 336 * e + (Y + 132) ^ 2 + 1008 + 840 * ρ ≤
    168 * k.sqrt * δ + 2520 * k.sqrt
  width : 576 * (2 * slack k e + 291) + 21 * (16 * δ + 8 * ρ) + 36 * (Y + 132) + 1008 <
    168 * k.sqrt
  load : 352 * (slack k e + 1) + 36 * Y + 2496 ≤ 56 * (3 * k.sqrt + 1 - ρ)

/-- The edge count that a candidate budget must pass. -/
def HasEdges (k e ρ Y : ℕ) : Prop :=
  let U := 3 * k.sqrt + 1 - ρ
  252 * k + 1848 * U ≤ 28 * U ^ 2 + Y ^ 2 + 36 * Y + 672 * e + 8668

/-- A shift away from the proposed peak by `d` may increase
the available premium by `g * d`. Use `g = 0` at fixed premium
and `g = 1` at fixed total work. The bounds `M,N` control the
range over which the two quadratic estimates must increase. -/
structure PeakShift (k e ρ δ Y g M N : ℕ) : Prop where
  charge : 6 * e + 22 + 2 * (k.sqrt + δ) ≤ 16 * (3 * k.sqrt + 1 - ρ) + Y
  cut : 84 * (k - k.sqrt ^ 2 + 2 * k.sqrt + 2 * δ) +
      21 * (5 * δ ^ 2 + 6 * δ * ρ + ρ ^ 2) + 336 * e + (Y + 132) ^ 2 + 1008 + 840 * ρ ≤
    168 * k.sqrt * δ + 2520 * k.sqrt
  width : (252 + (18 + 6 * g) ^ 2) * M + 21 * (16 * δ + 8 * ρ) +
    (2 * (18 + 6 * g)) * (Y + 132) + (1008 + 336 * g) < 168 * k.sqrt
  load : (28 + (18 + 6 * g) ^ 2) * N + (2 * (18 + 6 * g)) * Y + (2496 + 888 * g) ≤
    56 * (3 * k.sqrt + 1 - ρ)

namespace PeakShift

variable {t k e ρ δ Y r q L B z l J a X g M N E : ℕ}

private theorem shift_cut {x η : ℕ}
    (hu : l ≤ 3 * t + 1) (hl : 3 * t ≤ l + (ρ + η)) (hp : 1 ≤ η)
    (ht : t ^ 2 ≤ k)
    (hc : 126 * (t + x) * l + 840 * l ≤ 21 * (5 * (t + x) ^ 2 + l ^ 2) +
      84 * (k + 2 * (t + x)) + 336 * e + X ^ 2 + 1008) :
    168 * t * x + 2520 * t ≤ 84 * (k - t ^ 2 + 2 * t + 2 * x) +
      21 * (5 * x ^ 2 + 6 * x * (ρ + η) + (ρ + η) ^ 2) + 336 * e +
      X ^ 2 + 1008 + 840 * (ρ + η) := by
  have hh := mul_nonneg (show 0 ≤ (ρ : ℤ) + η + l - 3 * t by omega)
    (show 0 ≤ (ρ : ℤ) + η + 3 * t - l by omega)
  nlinarith only [hc, hh, hl, Nat.mul_le_mul_left x hl, Nat.sub_add_cancel ht]

variable (p : PeakShift k e ρ δ Y g M N)
include p

private theorem no_growth {η : ℕ} (hp : 0 < η) (hs : η ≤ M) (he : E ≤ e + g * η)
    (hc : 168 * k.sqrt * (δ + η) + 2520 * k.sqrt ≤
      84 * (k - k.sqrt ^ 2 + 2 * k.sqrt + 2 * (δ + η)) +
      21 * (5 * (δ + η) ^ 2 + 6 * (δ + η) * (ρ + η) + (ρ + η) ^ 2) +
      336 * E + (Y + (18 + 6 * g) * η + 132) ^ 2 + 1008 + 840 * (ρ + η)) : False := by
  linarith only [hc, p.cut, he, Nat.mul_le_mul_left ((252 + (18 + 6 * g) ^ 2) * η) hs,
    Nat.mul_lt_mul_of_pos_left p.width hp]

private theorem total (h : PeakProfile k E r q L B z l J) (hl : l ≤ 3 * k.sqrt + 1 - ρ)
    (hwid : l ≤ 2 * z + k.sqrt + δ + M) (he : E ≤ e + g * (3 * k.sqrt + 1 - ρ - l)) :
    J + 6 * (r - l) ≤ Y + (18 + 6 * g) * (3 * k.sqrt + 1 - ρ - l) := by
  obtain ⟨w, hw, hz, hc⟩ := h.peak_cut
  have hd := p.charge
  have hr := h.rows
  have hv := h.visible_peak
  have hh {d : ℕ} (hlt : 3 * k.sqrt + 1 - ρ - l ≤ d) (hw' : w ≤ k.sqrt + δ + d) :
      J + 6 * (r - l) ≤ Y + (18 + 6 * g) * d := by
    have := Nat.mul_le_mul_left g hlt
    rw [add_mul, mul_assoc]
    omega
  by_cases hn : w ≤ k.sqrt + δ + (3 * k.sqrt + 1 - ρ - l)
  · exact hh le_rfl hn
  let η := w - k.sqrt - δ
  have hw' : w = k.sqrt + (δ + η) := by unfold η; omega
  have ht := hh (d := η) (by omega) (by omega)
  have hj : J ^ 2 + 528 * B + 1464 * (r - l) ≤ (Y + (18 + 6 * g) * η + 132) ^ 2 := by
    have hb := Nat.pow_le_pow_left (Nat.add_le_add_right ht 132) 2
    nlinarith only [hb, h.net, Nat.zero_le (J * (r - l)), Nat.zero_le ((r - l) ^ 2),
      Nat.zero_le (r - l)]
  exfalso
  have he' : E ≤ e + g * η := he.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  apply p.no_growth (by omega) (by omega) he'
  refine shift_cut (l := l) (by omega) (by omega) (by omega) (Nat.sqrt_le' k) ?_
  rw [hw'] at hc
  omega

theorem edges (h : PeakProfile k E r q L B z l J) (hl : l ≤ 3 * k.sqrt + 1 - ρ)
    (hwid : l ≤ 2 * z + k.sqrt + δ + M) (hd : 3 * k.sqrt + 1 - ρ - l ≤ N)
    (hg : E ≤ e + g * (3 * k.sqrt + 1 - ρ - l)) :
    HasEdges k e ρ Y := by
  let U := 3 * k.sqrt + 1 - ρ
  let d := U - l
  let X := J + 6 * (r - l)
  have hx : X ≤ Y + (18 + 6 * g) * d := p.total h hl hwid hg
  have he : d + l = U := Nat.sub_add_cancel hl
  have hs : (28 + (18 + 6 * g) ^ 2) * d + (2 * (18 + 6 * g)) * Y + (2496 + 888 * g) ≤
      56 * U :=
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _) _).trans p.load
  have hc := h.census
  change 252 * k + 1848 * l ≤ 28 * l ^ 2 + X ^ 2 + 36 * X + 672 * E + 8668 at hc
  change 252 * k + 1848 * U ≤ 28 * U ^ 2 + Y ^ 2 + 36 * Y + 672 * e + 8668
  change E ≤ e + g * d at hg
  rw [← he] at hs ⊢
  linarith only [hc, hx, hg, Nat.pow_le_pow_left hx 2, Nat.mul_le_mul_left d hs]

end PeakShift

theorem PeakTest.edges {k e ρ δ Y r q L B z l J : ℕ} (p : PeakTest k e ρ δ Y)
    (h : CappedProfile k e r q L B z l J) (hl : l ≤ 3 * k.sqrt + 1 - ρ) :
    HasEdges k e ρ Y := by
  have hs : PeakShift k e ρ δ Y 0 (2 * slack k e + 291) (slack k e + 1) :=
    ⟨p.charge, p.cut, p.width, p.load⟩
  have hf := h.full
  have hr := h.rigidity h.high
  have hu := h.class_charge h.high
  exact hs.edges h.toPeakProfile hl (by omega) (by omega) (by simp)

end StabCode.Work
