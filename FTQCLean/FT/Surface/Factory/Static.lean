/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Volume

/-!
# Adaptive Clifford+T output threshold on explicit physical addresses

The address type, factory tree, faulty circuits, private tape law and
output distribution are all constructed here or in the imported
modules. The initial distance-two encoder has B + 1 locations. Marks
specify what faulty locations do, including the arbitrary damaged
state of a hit encoder. There is no correctness premise on the marks.

The assumptions and ideal operations are those of SurfaceFactoryThreshold.
The volume bound charges every reserved alternative, including all three
attempts in every round. Candidate sweeps and queued child storage
are included. At this level, register storage outside active gadgets
is ideal. See `SurfaceCodeWaitingThreshold` for a swept register.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical


namespace Layout

open SurfaceGrowth

variable {B K r n k s : ℕ} {Ω Y : Type} [Fintype Ω] [DecidableEq Y]

/-- Compile the source, reserve the supplies and sum the full private tapes. -/
noncomputable def output [DecidableEq (Locations B K r (8 * k) s)]
    (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s)
    (path : Ω → Finset (Locations B K r (8 * k) s))
    (marks : Marks Ω (Locations B K r (8 * k) s) (K + 1) B)
    (μ : Ω → ℝ) (ψ : Logical.State n) : Y → ℝ :=
  physical P sel (grid path marks) μ ψ

/-- One choice of code distance and factory depth for all circuits and
physical local-stochastic laws of the given size. The positive cutoff
is independent of the circuit, error tolerance and noise law. -/
theorem threshold (B : ℕ) {p : ℝ} (hp : 0 ≤ p) (small : p < cutoff (B + 1 : ℕ)) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {n k s : ℕ} {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          [DecidableEq (Locations B K r (8 * k) s)]
          (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s), 8 * k * s ≤ N →
          Fintype.card (Locations B K r (8 * k) s) ≤
            N * ((3 ^ r) ^ 4 * (B + 1 + 190012 * (K + 2) ^ 4)) ∧
          ∀ (path : Ω → Finset (Locations B K r (8 * k) s))
            (marks : Marks Ω (Locations B K r (8 * k) s) (K + 1) B) (μ : Ω → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) (fun _ => p) →
            ∀ ψ : Logical.State n, mass ψ = 1 →
              IsProbDist (output P sel path marks μ ψ) ∧ IsProbDist (P.law ψ) ∧
                statDist (output P sel path marks μ ψ) (P.law ψ) ≤ ε := by
  obtain ⟨a, b, h⟩ := physical_threshold (Nat.cast_nonneg _) hp small
  refine ⟨a, b, fun N ε hN hε he => ?_⟩
  obtain ⟨K, r, hd, hr, hall⟩ := h N ε hN hε he
  refine ⟨K, r, hd, hr, ?_⟩
  intro n k s Ω Y _ _ _ _ P sel size
  refine ⟨(volume B K r (8 * k) s).trans (Nat.mul_le_mul_right _ size), ?_⟩
  intro path marks μ hμ noise ψ unit
  exact hall path μ hμ noise P sel (grid path marks) size ψ unit


end Layout

end LatticeSurgery.Seam.Parallel.Register.Factory
