/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Thirds
import FTQCLean.Stabilizer.CheckCost.TotalGates.Minimum
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.Envelope

/-!
# The three peaks in the total gate count

Even a register shorter than `k+3t+2` cannot evade the
position-dependent correction. Such a register is subject to
the peak test at `3t+1`. Longer ones pay the premium directly.
-/

open Symp.Checks.TripartiteLatin

namespace StabCode.Work

variable {k n G : ℕ}

/-- Any length. No assumption on the resources of a minimizer. -/
theorem thirds_lower (h : Work n k 3 G) (hk : 65536 ≤ k.sqrt) :
    9 * k + 32 * k.sqrt + positionRoot k ≤ 3 * G + 174 := by
  by_cases hl : n - k ≤ 3 * k.sqrt + 1
  · have hp := h.peak_work.total_peak_price (ρ := 0) hk hl
    have hd : (positionDemand k - 1) / 4 ≤ peakDemand k 0 - 1 := by
      have := (demand_bounds k).2
      unfold peakDemand
      omega
    have := Nat.sqrt_le_sqrt hd
    unfold positionRoot
    omega
  have := h.lower
  have := premium_thirds_lower hk
  omega

theorem totalWork_thirds (hk : 65536 ≤ k.sqrt) :
    9 * k + 32 * k.sqrt + positionRoot k ≤ 3 * totalWork k + 174 := by
  obtain ⟨_, h⟩ := totalWork_spec k
  exact h.thirds_lower hk

end StabCode.Work

open StabCode.Work

namespace Symp.Checks.TripartiteLatin.Sharp

variable {v : ℕ} (hv : 23 ≤ v)
include hv

private theorem position :
    65536 ≤ (logical v).sqrt ∧ positionRoot (logical v) = 42 * v + 3 := by
  have hw : 65537 ≤ width v := by
    have := Nat.pow_le_pow_left hv 2
    unfold width
    omega
  have ht : (logical v).sqrt + 1 = width v := by
    have hh : (logical v).sqrt < width v := Nat.sqrt_lt'.mpr (by
      have := logical_eq v
      omega)
    have := width_le (by omega : 1 ≤ v)
    omega
  have he : logical v = (logical v).sqrt ^ 2 + 168 * v ^ 2 + 12 * v := by
    have hh := logical_eq v
    rw [← ht, add_sq] at hh
    unfold width at ht
    omega
  have hx : (logical v).sqrt + 1 = 126 * v ^ 2 + 12 * v := ht
  have hd := demand_third (k := logical v) (j := 1) (u := 252 * v ^ 2 + 12 * v + 2)
    rfl (by omega) (by omega)
  have hp : positionDemand (logical v) + 168 = 7056 * v ^ 2 + 1008 * v := by omega
  refine ⟨by omega, ?_⟩
  apply le_antisymm
  · exact root_le (by omega) (by nlinarith only [hp])
  have := root_square (logical v)
  by_contra! hn
  nlinarith only [this, hp, hv, Nat.pow_le_pow_left
    (show positionRoot (logical v) ≤ 42 * v + 2 by omega) 2]

/-- The premium of the single-panel family is within 64 gates
of optimal from parameter 23 onwards. -/
theorem premium_gap : cost v ≤ StabCode.Work.premium (logical v) + 64 := by
  obtain ⟨hk, he⟩ := position hv
  have := premium_thirds_lower hk
  have := width_le (by omega : 1 ≤ v)
  have := cost_eq (by omega : 1 ≤ v)
  omega

/-- Including the price of the register, the same construction
comes within 66 interactions of the absolute minimum. -/
theorem total_gap :
    3 * logical v + (3 * width v + 1) + cost v ≤ totalWork (logical v) + 66 := by
  obtain ⟨hk, he⟩ := position hv
  have := totalWork_thirds hk
  have := width_le (by omega : 1 ≤ v)
  have := cost_eq (by omega : 1 ≤ v)
  omega

end Symp.Checks.TripartiteLatin.Sharp
