/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Critical

/-!
# Where a whole-unit saving becomes unaffordable

Write `k = t² + v`. The squared demand at saving `ρ` is
`(56 + 42ρ)t + 63v`. Twice the product of the fourth-root
budget and the rounding error suffices on the construction
side. On the converse side there is only a constant error
before squaring, for fixed coefficient and saving.
-/

open Real StabCode.Work Symp.Checks.TripartiteLatin

namespace PauliReadout.Critical

/-- Squared budget left after the cost at the preceding square. -/
def balance (c : ℝ) (ρ : ℕ) := 9 * c ^ 2 - (56 + 42 * (ρ : ℝ))

/-- Rounding in three times the premium. -/
def rounding (ρ t : ℕ) := 60 * (reducedSpan t ρ).sqrt.sqrt.sqrt.sqrt + 181

/-- Converse error including the possible gain from shortening. -/
def loss (c : ℝ) (ρ : ℕ) := 80 + 13 * (ρ : ℝ) + 3 * c

variable {c : ℝ} {k ρ : ℕ}

private theorem squared (c : ℝ) (ρ k : ℕ) :
    (3 * c * √(k.sqrt : ℝ)) ^ 2 - (peakDemand k ρ : ℝ) =
      balance c ρ * k.sqrt - 63 * ((k - k.sqrt ^ 2 : ℕ) : ℝ) := by
  rw [mul_pow, Real.sq_sqrt (by positivity), peakDemand, balance]
  push_cast
  ring

private theorem root_bound {d y z : ℝ} (hd : 0 ≤ d) (hy : 0 ≤ y)
    (hh : 2 * y * z < y ^ 2 - d) : √d + z ≤ y := by
  have hh' : z ≤ y := by
    by_contra! hn
    nlinarith only [mul_le_mul_of_nonneg_left hn.le hy, hh, hd, sq_nonneg y]
  rw [← le_sub_iff_add_le, Real.sqrt_le_iff]
  exact ⟨sub_nonneg.mpr hh', by nlinarith only [hh, sq_nonneg z]⟩

theorem joint_of_offset (hc : 0 ≤ c) (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt)
    (ht : 172000 ≤ k.sqrt)
    (hv : 63 * ((k - k.sqrt ^ 2 : ℕ) : ℝ) + 6 * c * √(k.sqrt : ℝ) * rounding ρ k.sqrt <
      balance c ρ * k.sqrt) : Joint c ρ k := by
  have hm : 3 * panelPrice k ρ ≤ 23 * k.sqrt + (peakDemand k ρ).sqrt + rounding ρ k.sqrt := by
    have := panelPrice_bound hρ hk ht
    have := Offset.small hk
    unfold rounding
    omega
  have hm' : 3 * (panelPrice k ρ : ℝ) ≤
      23 * k.sqrt + ((peakDemand k ρ).sqrt : ℝ) + rounding ρ k.sqrt := by exact_mod_cast hm
  have h : √(peakDemand k ρ : ℝ) + rounding ρ k.sqrt ≤ 3 * c * √(k.sqrt : ℝ) := by
    apply root_bound (by positivity) (by positivity)
    rw [squared]
    linarith only [hv]
  apply panel_test hc hρ hk
  linarith only [hm', h, Real.nat_sqrt_le_real_sqrt (a := peakDemand k ρ)]

theorem Possible.offset (h : Possible c ρ k) (hc : 0 ≤ c)
    (hk : 65536 + 5500 * ρ ≤ k.sqrt) :
    63 * ((k - k.sqrt ^ 2 : ℕ) : ℝ) ≤ balance c ρ * k.sqrt +
      (6 * c * √(k.sqrt : ℝ) + loss c ρ) * loss c ρ := by
  have hh : √(peakDemand k ρ : ℝ) ≤ 3 * c * √(k.sqrt : ℝ) + loss c ρ := h.lower hc hk
  have hy := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
  rw [Real.sq_sqrt (by positivity)] at hy
  linarith only [hy, squared c ρ k]

end PauliReadout.Critical
