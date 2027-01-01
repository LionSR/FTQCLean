/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Program

/-!
# Unconditional statistical distance after physical preparations

Trace preservation on every physical draw retains the original
noise marginal. The bad-event charge includes every preparation,
factory and storage location and allows correlated Pauli labels
on both outputs of a joint gate.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet PortIndex RowIndex Roots)
open Relay (Seeds)
open Route (origins history comparison)
open Sweep.Latency (compile steps compile_correct)
open Sweep.Latency.Concurrent (group)
open Relay (RegisterKet)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

variable {Y : Type} [DecidableEq Y] (hn : 0 < n) (P : Logical.Circuit n Y k)

variable [Fintype Ω] [Fintype Y] {μ : Ω → ℝ} {ρ : Location K r n k → ℝ}

open scoped Classical in
omit [Fintype Y] [DecidableEq Y] in
theorem bad_bound (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) ρ) (hp : ∀ l, ρ l ≤ rate) :
    (∑ ω with Bad path L ω, μ ω) ≤ budget K r n k :=
  Witnessed.prob_le hμ noise (witnessed path L noise.rate_nonneg hp)

theorem output_bound (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) ρ) (hp : ∀ l, ρ l ≤ rate)
    {ψ : Logical.State n} (unit : mass ψ = 1) :
    IsProbDist (output path L hn P μ ψ) ∧ IsProbDist (P.law ψ) ∧
      statDist (output path L hn P μ ψ) (P.law ψ) ≤ budget K r n k := by
  classical
  have law := prob_seed hμ (noise.mono hp)
  have norm := (encode_mass (K + 1) ψ).trans unit
  have each := fun ω => evaluate_dist path L hn P ω unit
  have ideal : IsProbDist (P.law ψ) := by
    rw [← compile_correct hn (Timing.ticks K r) P (K + 1)]
    exact Controller.ideal_dist _ norm
  refine ⟨⟨fun y => sum_nonneg fun ω _ => mul_nonneg (hμ ω) ((each ω).nonneg y), ?_⟩,
    ideal, ?_⟩
  · unfold output
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, fun ω => (each ω).sum_eq_one, mul_one]
    exact law.sum_eq_one
  exact (statDist_mixture_le hμ law.sum_eq_one each ideal (Bad path L)
    (fun _ h => evaluate_eq path L hn P h ψ)).trans (bad_bound path L hμ noise hp)

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
