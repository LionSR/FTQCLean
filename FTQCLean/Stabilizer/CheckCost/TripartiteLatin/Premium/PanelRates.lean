/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Premium.PanelPrice
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.Defs

/-!
# The thirty-second-root error in terms of payload

The integer bound on the correction can be used for a changing
deadline. For each fixed positive saving it gives a big-O estimate
with exponent `1/32`.
-/

open Asymptotics Filter

namespace Symp.Checks.TripartiteLatin

variable {k ρ : ℕ}

theorem panel_power (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt) :
    (reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt ^ 32 ≤ (1 + 3 * ρ) ^ 2 * k := by
  let B := reducedSpan k.sqrt ρ
  have he := sixteenth_le B
  have hb : B ≤ (1 + 3 * ρ) * k.sqrt :=
    (Offset.reducedSpan_le hρ hk).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hh := Nat.pow_le_pow_left (he.trans hb) 2
  rw [← pow_mul, mul_pow] at hh
  exact hh.trans (Nat.mul_le_mul_left _ (Nat.sqrt_le' k))

theorem panel_scale (hρ : 1 ≤ ρ) (hk : 65536 + 5500 * ρ ≤ k.sqrt) :
    ((reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt : ℝ) ≤
      (1 + 3 * (ρ : ℝ)) ^ (1 / 16 : ℝ) * (k : ℝ) ^ (1 / 32 : ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : 32 ≠ 0) (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_mul_natCast (by positivity)]
  norm_num
  exact_mod_cast panel_power hρ hk

/-- Apply to a cost optimum lying between the reduced obstruction
and the unequal-panel construction. -/
theorem panel_gap_rate {f : ℕ → ℕ} (hρ : 1 ≤ ρ)
    (h : ∀ᶠ k in atTop, ReducedWindow k ρ (f k) ∧ f k ≤ panelPrice k ρ) :
    (fun k => (panelPrice k ρ : ℝ) - f k) =O[atTop] fun k => (k : ℝ) ^ (1 / 32 : ℝ) := by
  refine IsBigO.of_bound (20 * (1 + 3 * (ρ : ℝ)) ^ (1 / 16 : ℝ) + 77 + 23 * ρ / 40) ?_
  filter_upwards [h, eventually_ge_atTop (172000 ^ 2)] with k ⟨p, he⟩ hk
  have ht : 172000 ≤ k.sqrt := Nat.le_sqrt'.mpr hk
  have hw := Nat.sqrt_le_self k
  have hu : (panelPrice k ρ : ℝ) ≤ f k +
      20 * ((reducedSpan k.sqrt ρ).sqrt.sqrt.sqrt.sqrt : ℝ) + 77 + ((23 * ρ / 40 : ℕ) : ℝ) :=
    by exact_mod_cast p.panel_gap ht
  have hc : 40 * ((23 * ρ / 40 : ℕ) : ℝ) ≤ 23 * (ρ : ℝ) :=
    by exact_mod_cast Nat.mul_div_le (23 * ρ) 40
  have hp : 1 ≤ (k : ℝ) ^ (1 / 32 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast show 1 ≤ k by omega) (by norm_num)
  have ha : (f k : ℝ) ≤ panelPrice k ρ := by exact_mod_cast he
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ha), Real.norm_of_nonneg (by positivity)]
  linarith only [hu, hc, hp, panel_scale hρ p.room, mul_le_mul_of_nonneg_left hp
    (Nat.cast_nonneg (α := ℝ) ρ)]

end Symp.Checks.TripartiteLatin
