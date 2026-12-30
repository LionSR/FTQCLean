/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.TotalGates.Frequency

/-!
# Three equally frequent optimal savings

Select any three consecutive positive integers `q,q+1,q+2`.
One gate coefficient makes them the exact savings, each on
one third of the payloads in the limit. Their union has
density one, so the exceptional payloads have density zero.
-/

open Real Filter Topology

namespace PauliReadout.Critical

/-- Surcharge coefficient making the first saving affordable
up to the end of a square interval in the limiting test. -/
noncomputable def coefficient (q : ℕ) := √(182 + 42 * (q : ℝ)) / 3

variable {q ρ σ k : ℕ} {c : ℝ}

theorem coefficient_nonneg (q : ℕ) : 0 ≤ coefficient q := by
  unfold coefficient
  positivity

theorem coefficient_square (q : ℕ) : 9 * coefficient q ^ 2 = 182 + 42 * (q : ℝ) := by
  rw [coefficient, div_pow, Real.sq_sqrt (by positivity)]
  ring

theorem mass_third (hl : q ≤ ρ) (hu : ρ ≤ q + 2) :
    mass (coefficient q) ρ = 1 / 3 := by
  have he {r : ℕ} (ha : q ≤ r) (hb : r ≤ q + 3) :
      share (coefficient q) r = (126 + 42 * q - 42 * (r : ℝ)) / 126 := by
    have ha' : (q : ℝ) ≤ r := by exact_mod_cast ha
    have hb' : (r : ℝ) ≤ q + 3 := by exact_mod_cast hb
    rw [share, balance, coefficient_square, max_eq_right (by linarith),
      min_eq_right (by linarith)]
    ring
  rw [mass, he hl (by omega), he (r := ρ + 1) (by omega) (by omega)]
  push_cast
  ring

theorem density_third (hq : 1 ≤ q) (hl : q ≤ ρ) (hu : ρ ≤ q + 2) :
    Tendsto (fraction (ExactSaving (coefficient q) ρ)) atTop (𝓝 (1 / 3)) := by
  rw [← mass_third hl hu]
  exact ExactSaving.density (coefficient_nonneg q) (hq.trans hl)

theorem ExactSaving.excludes (h : ExactSaving c ρ k) (hl : ρ < σ) : ¬ ExactSaving c σ k :=
  fun h' => h.2 (h'.1.possible.mono hl)

/-- Almost every payload has one of the three simultaneous optima. -/
theorem density_three (hq : 1 ≤ q) :
    let c := coefficient q
    Tendsto (fraction fun k => ExactSaving c q k ∨ ExactSaving c (q + 1) k ∨
      ExactSaving c (q + 2) k) atTop (𝓝 1) := by
  intro c
  have h := (density_third hq le_rfl (by omega)).add
    ((density_third hq (ρ := q + 1) (by omega) (by omega)).add
      (density_third hq (by omega) le_rfl))
  rw [show (1 / 3 : ℝ) + (1 / 3 + 1 / 3) = 1 by norm_num] at h
  apply h.congr'
  filter_upwards with N
  rw [fraction_or (fun _ (hx : ExactSaving c q _) h' =>
    h'.elim (hx.excludes (by omega)) (hx.excludes (by omega))),
    fraction_or (fun _ hx => hx.excludes (by omega))]

end PauliReadout.Critical
