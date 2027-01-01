/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.InverseClock
import FTQCLean.FT.Readout.Productive

/-!
# How many layers does a fixed budget buy?

New results. A single ceiling of the data work per available
copy, plus the doubling time, gives the fastest possible clock
within one tick. A second, smoother envelope controls the error
regardless of how the budget varies with the rank.
-/

open StabCode

namespace PauliReadout

variable {n r w b T : ℕ}

/-- Elementary estimate based on useful controls per row. -/
def roundedLayers (r w b : ℕ) :=
  max (firstClock r) (Nat.clog 2 (min b w) + w ⌈/⌉ b)

/-- Time at a fixed allocation, within one tick uniformly in
all three parameters. The width may exceed the number of gates. -/
theorem roundedLayers_spec (hp : PackedWeight n r w) (hr : 8 ≤ r) (hb : 0 < b) :
    layersAt r w b ≤ roundedLayers r w b ∧
      roundedLayers r w b ≤ layersAt r w b + 1 := by
  let a := min b w
  let j := Nat.clog 2 a
  have hw : 0 < w := by have := hp.length; have := hp.weight; omega
  have ha : 0 < a := lt_min hb hw
  have hj : j ≤ Nat.clog 2 w := Nat.clog_mono_right _ (min_le_right _ _)
  have hx : w ⌈/⌉ a = w ⌈/⌉ b := by
    rcases le_total b w with hh | hh
    · rw [show a = b from min_eq_left hh]
    rw [show a = w from min_eq_right hh]
    have h (c : ℕ) (hc : w ≤ c) : w ⌈/⌉ c = 1 := by
      have ht : 0 < c := hw.trans_le hc
      have hu : w ⌈/⌉ c ≤ 1 := (ceilDiv_le_iff_le_mul ht).mpr (by simpa)
      have hl : ¬ w ⌈/⌉ c ≤ 0 := by rw [ceilDiv_le_iff_le_mul ht]; simp [hw.ne']
      omega
    rw [h _ le_rfl, h _ hh]
  have hl := (growth_suffices hp hr le_rfl).1
  have hi : ∀ t, firstClock r ≤ t → copiesNeeded w t ≤ w := by
    intro t ht
    have ht' := hl.trans_le ht
    have hv : w ≤ 2 ^ (t - 1) := (Nat.clog_le_iff_le_pow (by decide)).mp (by omega)
    refine (copies_le_iff hv).mpr ⟨hw, fun q => ?_⟩
    exact (Nat.le_pow_clog (by decide) w).trans
      ((Nat.le_add_right _ _).trans (throughput_le_cut hw ht' q))
  change layersAt r w b ≤ max (firstClock r) (j + w ⌈/⌉ b) ∧
    max (firstClock r) (j + w ⌈/⌉ b) ≤ layersAt r w b + 1
  rw [← hx]
  constructor
  · let t := max (firstClock r) (j + w ⌈/⌉ a)
    have ht : firstClock r ≤ t := le_max_left _ _
    have he : j + w ⌈/⌉ a ≤ t := le_max_right _ _
    have ht' := hl.trans_le ht
    have hv : w ≤ 2 ^ (t - 1) := (Nat.clog_le_iff_le_pow (by decide)).mp (by omega)
    apply (layersAt_iff hp hr hb).mpr
    refine ⟨ht, le_trans ((copies_le_iff hv).mpr ⟨ha, fun q => ?_⟩) (min_le_left b w)⟩
    have hy := (ceilDiv_le_iff_le_mul ha).mp (show w ⌈/⌉ a ≤ t - j by omega)
    rw [mul_comm] at hy
    have hh : Nat.clog 2 a < t := hj.trans_lt ht'
    exact hy.trans ((startup_cost ha hh).1.trans (throughput_le_cut ha hh q))
  let t := layersAt r w b
  obtain ⟨ht, hc⟩ := (layersAt_iff hp hr hb).mp (le_refl t)
  obtain ⟨ht', hk⟩ := growth_suffices hp hr ht
  have hh : Nat.clog 2 (copiesNeeded w t) < t := by have := growth_half hr; omega
  have hu := (needed_sufficient ht').trans (throughput_mono (copies_pos _ _)
    (show copiesNeeded w t ≤ a from le_min hc (hi _ ht)) hh)
  have hd := hu.trans (startup_cost ha (hj.trans_lt ht')).2
  rw [mul_comm] at hd
  have he := (ceilDiv_le_iff_le_mul ha).mpr hd
  change max (firstClock r) (j + w ⌈/⌉ a) ≤ t + 1
  unfold j at *
  omega

/-- A rank-based estimate with no logarithm of the supplied
budget. Its additive error is logarithmic in the optimal depth. -/
theorem layersAt_envelope (hp : PackedWeight n r w) (hr : 8 ≤ r) (hb : 0 < b) :
    let t := layersAt r w b
    t ≤ max (firstClock r) (r + w ⌈/⌉ b) ∧
      max (firstClock r) (r + w ⌈/⌉ b) ≤ t + Nat.clog 2 t + 3 := by
  let t := layersAt r w b
  obtain ⟨ht, hc⟩ := (layersAt_iff hp hr hb).mp (le_refl t)
  have hu := (productive_bound hp hr ht).2.trans (Nat.mul_le_mul_left _ hc)
  rw [mul_comm] at hu
  have hh := (ceilDiv_le_iff_le_mul hb).mpr hu
  have hi := (roundedLayers_spec hp hr hb).1
  have hj := Nat.clog_mono_right 2 (min_le_right b w)
  rw [weight_bits hp hr] at hj
  unfold roundedLayers at hi
  unfold productive at hh
  change t ≤ max (firstClock r) (r + w ⌈/⌉ b) ∧ _ ≤ t + Nat.clog 2 t + 3
  have := (growth_half hr).2.trans ht
  omega

private theorem work_ceil (w : ℕ) (hb : 0 < b) :
    w ≤ b * (w ⌈/⌉ b) ∧ b * (w ⌈/⌉ b) ≤ w + b := by
  refine ⟨(ceilDiv_le_iff_le_mul hb).mp le_rfl, ?_⟩
  by_cases hu : w ⌈/⌉ b = 0
  · simp [hu]
  have hl : b * (w ⌈/⌉ b - 1) < w := by
    by_contra! hh
    have := (ceilDiv_le_iff_le_mul hb).mpr hh
    omega
  rw [Nat.mul_sub, mul_one] at hl
  omega

/-- No ceiling or division in the two main terms. -/
theorem layer_work (hp : PackedWeight n r w) (hr : 8 ≤ r) (hb : 0 < b) :
    let t := layersAt r w b
    let v := max (firstClock r * b) (r * b + w)
    t * b ≤ v + b ∧ v ≤ (t + Nat.clog 2 (t + 1) + 3) * b := by
  obtain ⟨hu, hl⟩ := layersAt_envelope hp hr hb
  obtain ⟨hw, hx⟩ := work_ceil w hb
  have h₁ := Nat.mul_le_mul_right b hu
  have h₂ := Nat.mul_le_mul_right b hl
  rw [max_mul_of_nonneg _ _ (by omega), Nat.add_mul, mul_comm (w ⌈/⌉ b)] at h₁ h₂
  have h₃ := Nat.mul_le_mul_right b (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.le_add_right (layersAt r w b) 1))
      (layersAt r w b)) 3)
  dsimp only
  omega

end PauliReadout
