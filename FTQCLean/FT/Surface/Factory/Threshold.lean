/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Schedule
import FTQCLean.FT.Surface.Register.Thresholds.CliffordT

/-!
# Adaptive surface-code threshold with a physical 15-to-1 factory

The compiler, growth stages, distillation instruments and selector
induce the output law. The threshold has no premise on the logical
action, success, liveness or probability law of a distillation round.
The candidate reserves 1,146 active ports and 3,438 further ports for
memory on all six patches before each active instruction, together
with 17,190 ports for recovery on waiting children.

The model starts with encoded data. A distance-two injection is a
bounded primitive, with arbitrary state on encoder faults. Stabilizer
preparations and terminal code tests, duality, relabelling, classical
processing and untouched idles are ideal. Gates may pair arbitrary
patches. Fault labels for all alternatives are fixed before measurements.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


open SurfaceDelivery

variable {Ω Loc : Type} [DecidableEq Loc] {path : Ω → Finset Loc}
  {K m r : ℕ} {p N₀ : ℝ}
variable {n k s : ℕ} {Y : Type} [DecidableEq Y] [Fintype Ω]

/-- The actual output, including all private records and failed preparations. -/
noncomputable def physical (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s)
    (D : Grid path N₀ K r (8 * k) s) (μ : Ω → ℝ) (ψ : Logical.State n) : Y → ℝ :=
  P.physical sel (Grid.schedule D) (Draw.law (Grid.supplies D) μ) ψ

variable [Fintype Y] [Fintype Loc] {μ : Ω → ℝ}

/-- The two contributions to the output bound are a data instruction
and one complete grown and distilled supply for each reserved site. -/
theorem output_bound (hp : 0 ≤ p) (small : p < threshold)
    (hr : 2 * Real.exp 1 * 20 * Real.sqrt p ≤ 1 / 4) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p))
    (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s)
    (D : Grid path N₀ K r (8 * k) s) {ψ : Logical.State n} (unit : mass ψ = 1) :
    IsProbDist (physical P sel D μ ψ) ∧ IsProbDist (P.law ψ) ∧
      statDist (physical P sel D μ ψ) (P.law ψ) ≤
        ((8 * k * s : ℕ) : ℝ) * (cost p (K + 2) +
          factoryBound 15 3 3 (injWeight N₀ p) (21774 * cost p (K + 2)) r) := by
  classical
  have seed := prob_seed hμ noise
  have joint := Draw.dist (Grid.supplies D) seed
  have norm := (encode_mass (K + 1) ψ).trans unit
  have each (i : Fin (8 * k)) (j : Fin s) := (D i j).witnessed hp small hr
  have rows (i : Fin (8 * k)) := Witnessed.composite (fun _ => hp) (each i)
  have w := Witnessed.composite (fun _ => hp) rows
  rw [← P.compile_correct sel (K + 1)]
  refine ⟨(P.compile sel).physical_dist (Grid.schedule D) joint norm,
    (P.compile sel).ideal_dist norm, ?_⟩
  refine ((P.compile sel).statDist_le (Grid.schedule D) joint norm (encode_mem _ _)
    (fun t => Grid.Bad D t.1) (Grid.good D)).trans ?_
  rw [Draw.marginal, Nat.cast_mul, mul_assoc]
  exact Witnessed.prob_le hμ noise w

/-- One logarithmic distance bound and one distillation depth work
uniformly for all physical layouts, fault laws and adaptive inputs.
The code distance is `K + 2` after `K` growth stages. -/
theorem physical_threshold (hN₀ : 0 ≤ N₀) (hp : 0 ≤ p) (small : p < cutoff N₀) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {n k s : ℕ} {Loc Ω Y : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω]
          [Fintype Y] [DecidableEq Y] (path : Ω → Finset Loc) (μ : Ω → ℝ),
          (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) (fun _ => p) →
          ∀ (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s)
            (D : Grid path N₀ K r (8 * k) s), 8 * k * s ≤ N →
            ∀ ψ : Logical.State n, mass ψ = 1 →
              IsProbDist (physical P sel D μ ψ) ∧ IsProbDist (P.law ψ) ∧
                statDist (physical P sel D μ ψ) (P.law ψ) ≤ ε := by
  obtain ⟨hs, hg, -⟩ := below hN₀ hp small
  obtain ⟨a, b, h⟩ := Register.choose (cR := 21774) hN₀ (by norm_num) hp small
  refine ⟨a, b, fun N ε hN hε he => ?_⟩
  obtain ⟨d, r, hd, hd', hr', hall⟩ := h N ε hN hε he
  obtain ⟨K, rfl⟩ : ∃ K, d = K + 2 := ⟨d - 2, by omega⟩
  refine ⟨K, r, hd', hr', ?_⟩
  intro n k s Loc Ω Y _ _ _ _ _ path μ hμ noise P sel D size ψ unit
  obtain ⟨act, ideal, tv⟩ := output_bound hp hs hg hμ noise P sel D unit
  exact ⟨act, ideal, tv.trans (hall _ size)⟩

end LatticeSurgery.Seam.Parallel.Register.Factory
