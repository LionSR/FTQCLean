/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Budget

/-!
# Uniform output threshold for the adaptive register

Below an explicit positive physical rate, logarithmic distance and
logarithmically bounded `3^r` suffice uniformly over the adaptive
controller, input, and joint fault law. The register reserves a factory
slot even at sites that never request magic.

The theorem is conditional on the grown factory model, including the
logical round law, the witnessed round failures and liveness of realized
good outputs. Stabilizer resets, relabellings, classical control, terminal
syndromes and untouched patches are ideal. The bound is on the output
distribution, with no postselection on acceptance.
-/

open Finset SurfaceComputation SurfaceDelivery

namespace LatticeSurgery.Seam.Parallel.Register

variable {N₀ cR p : ℝ}

/-- Use the growth criterion at degree 80 to obtain the required
quarter-rate margin for degree 20. -/
noncomputable def cutoff (N₀ : ℝ) : ℝ :=
  min threshold (SurfaceComputation.thresholdRate 80 (injWeight N₀ 1))

theorem cutoff_pos (hN₀ : 0 ≤ N₀) : 0 < cutoff N₀ :=
  lt_min threshold_pos
    (SurfaceComputation.thresholdRate_pos (by decide) (injWeight_pos hN₀ one_pos))

theorem below (hN₀ : 0 ≤ N₀) (hp : 0 ≤ p) (small : p < cutoff N₀) :
    p < threshold ∧ 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4 ∧
      4 * 14865 * injWeight N₀ p ^ 2 < 1 := by
  obtain ⟨hs, h⟩ := lt_min_iff.mp small
  refine ⟨hs, ?_⟩
  rcases hp.eq_or_lt with eq | pos
  · subst p
    norm_num [injWeight]
  obtain ⟨hr, -, hq⟩ :=
    SurfaceComputation.rates_of_lt_thresholdRate (by decide) (injWeight_pos hN₀ one_pos) pos h
  push_cast at hr
  exact ⟨by linarith, by simpa [injWeight] using hq⟩

noncomputable def cost (p : ℝ) (d : ℕ) : ℝ := uniformBound 58 10 (effectiveRate p) d

/-- One numerical choice for all schedules with at most `N` sites.
The case `p = 0` needs neither a noisy growth margin nor distillation. -/
theorem choose (hN₀ : 0 ≤ N₀) (hcR : 0 ≤ cR) (hp : 0 ≤ p) (small : p < cutoff N₀) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 2 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ M : ℕ, M ≤ N →
          M * (cost p d + factoryBound 15 3 3 (injWeight N₀ p) (cR * cost p d) r) ≤ ε := by
  rcases hp.eq_or_lt with eq | pos
  · subst p
    refine ⟨0, 2, fun N ε _ hε _ => ⟨2, 0, by decide, by simp, by norm_num, ?_⟩⟩
    intro M _
    simpa [cost, uniformBound, effectiveRate, factoryBound, injWeight] using hε.le
  obtain ⟨hs, -, hq⟩ := below hN₀ pos.le small
  have hr : 0 < effectiveRate p := by unfold effectiveRate; positivity
  obtain ⟨a, b, h⟩ := threshold_choice (Δ := 10) (c := 58) (cG := 1) (cR := cR)
    (by decide) (by norm_num) zero_le_one hcR hr (by exact_mod_cast rate_lt_one pos.le hs)
    (injWeight_pos hN₀ pos) hq
  refine ⟨a, b, fun N ε hN hε he => ?_⟩
  obtain ⟨d, r, hd, hd', hr', hall⟩ := h N ε hN hε he
  refine ⟨d, r, hd, hd', hr', fun M hM => ?_⟩
  rw [mul_add]
  exact hall M M (by simpa using (Nat.cast_le.mpr hM : (M : ℝ) ≤ N)) hM

/-- Adaptive register threshold with normalized, unconditioned output laws. -/
theorem output_threshold (hN₀ : 0 ≤ N₀) (hcR : 0 ≤ cR) (hp : 0 ≤ p) (small : p < cutoff N₀) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 2 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {n k s : ℕ} {Loc Ω Y : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          [Fintype Y] [DecidableEq Y] (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) (fun _ => p) →
          ∀ (P : Controller n s Y k)
            (D : Table path p N₀ (cR * cost p d) (d - 1) r k s),
            k * s ≤ N → Table.Live D μ →
            ∀ ψ ∈ surfRegCode n (d - 1), mass ψ = 1 →
              IsProbDist (P.physical (Table.schedule D) μ ψ) ∧ IsProbDist (P.ideal ψ) ∧
                statDist (P.physical (Table.schedule D) μ ψ) (P.ideal ψ) ≤ ε := by
  obtain ⟨hs, hg, -⟩ := below hN₀ hp small
  obtain ⟨a, b, h⟩ := choose hN₀ hcR hp small
  refine ⟨a, b, fun N ε hN hε he => ?_⟩
  obtain ⟨d, r, hd, hd', hr', hall⟩ := h N ε hN hε he
  refine ⟨d, r, hd, hd', hr', ?_⟩
  intro n k s Loc Ω Y _ _ _ _ _ path μ hμ noise P D size live ψ enc unit
  obtain ⟨act, ideal, bound⟩ := output_bound (by omega : 1 ≤ d) hp hs hg hμ noise P D live enc unit
  refine ⟨act, ideal, bound.trans ?_⟩
  simpa only [Nat.cast_mul, cost] using hall (k * s) size

end LatticeSurgery.Seam.Parallel.Register
