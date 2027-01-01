/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Source.Raw

/-!
# Output threshold starting from raw single-qubit T states

Every injection begins with five one-qubit preparations and five CNOTs
at the physical addresses of Raw.Location, as proved by Raw.sample_eq.
The model allows joint two-output Pauli marks there. No encoded magic
state, round bound or factory success law is supplied to the compiler.

As in the register theorem, input data arrive encoded. Stabilizer
resets, terminal code tests and terminal syndrome reads, duality,
classical processing and unaddressed spectators are ideal. Patch pairs
are unrestricted. The bound is on total reserved addresses.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Raw

open SurfaceGrowth SurfaceDelivery CodeGrowth GateTeleportation

variable {K r n k s : ℕ} {Ω Y : Type} [Fintype Ω] [DecidableEq Y]

abbrev Locations (K r k s : ℕ) := Layout.Locations 9 K r k s

noncomputable def output [DecidableEq (Locations K r (8 * k) s)]
    (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s)
    (path : Ω → Finset (Locations K r (8 * k) s))
    (marks : Marks Ω (Locations K r (8 * k) s) (K + 1))
    (μ : Ω → ℝ) (ψ : Logical.State n) : Y → ℝ :=
  Layout.output P sel path (values path marks) μ ψ

theorem threshold_pos : 0 < cutoff 10 := cutoff_pos (by norm_num)

/-- A uniform rate and a total location bound for the compiler with
the five-CNOT physical encoder and the recursive 15-to-1 factory. -/
theorem threshold {p : ℝ} (hp : 0 ≤ p) (small : p < cutoff 10) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ K r : ℕ, ((K + 2 : ℕ) : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {n k s : ℕ} {Ω Y : Type} [Fintype Ω] [Fintype Y] [DecidableEq Y]
          [DecidableEq (Locations K r (8 * k) s)]
          (P : Logical.Circuit n Y k) (sel : Act (n + 1) → Fin s), 8 * k * s ≤ N →
          Fintype.card (Locations K r (8 * k) s) ≤
            N * ((3 ^ r) ^ 4 * (10 + 190012 * (K + 2) ^ 4)) ∧
          ∀ (path : Ω → Finset (Locations K r (8 * k) s))
            (marks : Marks Ω (Locations K r (8 * k) s) (K + 1)) (μ : Ω → ℝ),
            (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (fiberWeight path μ) (fun _ => p) →
            ∀ ψ : Logical.State n, mass ψ = 1 →
              IsProbDist (output P sel path marks μ ψ) ∧ IsProbDist (P.law ψ) ∧
                statDist (output P sel path marks μ ψ) (P.law ψ) ≤ ε := by
  obtain ⟨a, b, h⟩ := Layout.threshold 9 hp (by norm_num; exact small)
  refine ⟨a, b, fun N ε hN hε he => ?_⟩
  obtain ⟨K, r, hd, hr, hall⟩ := h N ε hN hε he
  refine ⟨K, r, hd, hr, ?_⟩
  intro n k s Ω Y _ _ _ _ P sel size
  obtain ⟨vol, bound⟩ := hall (Ω := Ω) P sel size
  exact ⟨vol, fun path marks => bound path (values path marks)⟩

end Raw

end LatticeSurgery.Seam.Parallel.Register.Factory
