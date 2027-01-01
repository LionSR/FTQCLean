/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Register
import FTQCLean.FT.Surface.Factory.Distillation.ConcreteRound
import FTQCLean.FT.Surface.Factory.OnDemand
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A uniform adaptive surface-code threshold with an explicit noise rate

At most one site is used at each register step. The address count
includes the complete raw-state preparation and retry trees, noisy
surgery, readout and register memory sweeps. Choose distance and
distillation level before the source circuit, input and joint noise law.
Rates may vary by location. Unused sites are counted.

This counts reserved locations in the model of `Sweep.threshold`.
It assumes encoded input, ideal stabilizer resets and final checks,
instantaneous noiseless classical control and arbitrary patch pairs.
Every factory candidate sweeps its six patches between instructions.
Each waiting child undergoes noisy recovery until its injection.
`Grid.round_execution` realizes Protocol 13.2 and its node failure
bound on the same recorded attempts and replacement states.
The same law results if a supply is prepared only at each T load,
by `Sweep.onDemand_eq`. Extra time spent waiting for a preparation
or for a stored final supply is not charged here. For additional
register sweeps before each T load see `SurfaceCodeWaitingThreshold`.
There is no claim about planar routing or the number of clock cycles.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Sweep

open SurfaceDelivery

/-- An explicit sufficient rate, with margin below the analytic cutoff. -/
theorem rate_lt_cutoff : 1 / (10 : ℝ) ^ 16 < cutoff 10 := by
  have he : Real.exp 1 ≤ 11 / 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have ep := Real.exp_pos 1
  have inj : injWeight 10 1 = 10 + 92160 * Real.exp 1 := by
    unfold injWeight
    field_simp
    ring
  unfold cutoff SurfaceComputation.thresholdRate
  rw [inj, Nat.cast_ofNat]
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))
  · unfold Parallel.threshold
    calc
      _ < (((2 * (11 / 4 : ℝ) * 10) ^ 2)⁻¹) ^ 4 / 75 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ < ((2 * (11 / 4 : ℝ) * 80) ^ 2)⁻¹ := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ < ((80 * (11 / 4 : ℝ)) ^ 2)⁻¹ := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ < 1 / (244 * (10 + 92160 * (11 / 4 : ℝ))) := by norm_num
      _ ≤ _ := by gcongr

/-- A linear function of a nonnegative variable is at most a multiple of `1 + x`. -/
theorem linear_le_mul_one_add {a b x : ℝ} (hx : 0 ≤ x) :
    a * x + b ≤ (|a| + |b| + 1) * (1 + x) := by
  have ha := le_abs_self a
  have hb := le_abs_self b
  have hax := mul_le_mul_of_nonneg_right ha hx
  have hbx := mul_nonneg (abs_nonneg b) hx
  linarith [abs_nonneg a]

private theorem volume_bound {K r N : ℕ} {T : ℝ} (ht : 1 ≤ T)
    (hd : ((K + 2 : ℕ) : ℝ) ≤ T) (hr : (3 : ℝ) ^ r ≤ T) :
    ((N * ((3 ^ r) ^ 4 * (10 + 190012 * (K + 2) ^ 4)) : ℕ) : ℝ) ≤
      190022 * N * T ^ 8 := by
  push_cast at hd ⊢
  have h : 10 + 190012 * ((K : ℝ) + 2) ^ 4 ≤ 190022 * T ^ 4 := by
    linarith [one_le_pow₀ ht (n := 4), pow_le_pow_left₀ (by positivity) hd 4]
  calc
    _ ≤ (N : ℝ) * (T ^ 4 * (190022 * T ^ 4)) := by gcongr
    _ = _ := by ring

/-- A single compiler for all adaptive circuits of a given width and
depth. The physical location budget is quasi-linear in the swept site
count. Zero depth is allowed. No hypothesis is imposed on the factory
outcomes, their success probabilities or the circuit's measurement law. -/
theorem uniform_threshold :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (n k : ℕ) (hn : 0 < n) (ε : ℝ), 0 < ε → ε ≤ 1 →
      let N := max 1 (steps n k)
      let t := 1 + Real.log (N / ε)
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ L * t ∧ (3 : ℝ) ^ r ≤ L * t ∧
        (Fintype.card (Locations K r n k 1) : ℝ) ≤ 190022 * L ^ 8 * N * t ^ 8 ∧
        ∀ {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          [DecidableEq (Locations K r n k 1)]
          (P : Logical.Circuit n Y k) (path : Ω → Finset (Locations K r n k 1))
          (marks : Raw.Marks Ω (Locations K r n k 1) (K + 1)) (μ : Ω → ℝ)
          (p : Locations K r n k 1 → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) p →
          (∀ l, p l ≤ 1 / (10 : ℝ) ^ 16) →
          ∀ ψ : Logical.State n, mass ψ = 1 →
            let actual := output hn P (fun _ => (0 : Fin 1)) path marks μ ψ
            IsProbDist actual ∧ IsProbDist (P.law ψ) ∧ statDist actual (P.law ψ) ≤ ε := by
  obtain ⟨a, b, h⟩ := threshold (by norm_num) rate_lt_cutoff
  let L := |a| + |b| + 1
  have hL : 1 ≤ L := by unfold L; linarith [abs_nonneg a, abs_nonneg b]
  refine ⟨L, hL, ?_⟩
  intro n k hn ε hε he N t
  have hN : 1 ≤ N := le_max_left _ _
  have hlog : 0 ≤ Real.log (N / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr (he.trans (by exact_mod_cast hN)))
  have ht : 1 ≤ t := le_add_of_nonneg_right hlog
  have size : steps n k * 1 ≤ N := by rw [mul_one]; exact le_max_right _ _
  obtain ⟨K, r, hd, hr, all⟩ := h N ε hN hε he
  have hd' := hd.trans (linear_le_mul_one_add hlog)
  have hr' := hr.trans (linear_le_mul_one_add hlog)
  refine ⟨K, r, hd', hr', ?_, ?_⟩
  · have hv := (Layout.volume 9 K r (steps n k) 1).trans (Nat.mul_le_mul_right _ size)
    calc
      _ ≤ 190022 * N * (L * t) ^ 8 :=
        (Nat.cast_le.mpr hv).trans (volume_bound (one_le_mul_of_one_le_of_one_le hL ht) hd' hr')
      _ = _ := by ring
  · intro Ω Y _ _ _ _ P path marks μ p hμ noise hp ψ unit
    exact (all (Ω := Ω) hn P (fun _ => (0 : Fin 1)) size).2 path marks μ hμ
      (noise.mono hp) ψ unit

end Sweep

end LatticeSurgery.Seam.Parallel.Register.Factory
