/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.BasisInput.Records

/-!
# Unconditional accuracy for the classical input experiment

Use the original preallocated failure event and a probability mixture
over the physical seed. Per-seed trace preservation applies on every
path, including the ones charged to that event.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Basis

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (compile steps compile_correct)
open Sweep.Latency.Concurrent (group)
open Initialization (Block Square)

variable {K r n k : ℕ}
variable {Ω : Type} (path : Ω → Finset (Location K r n k))
    (L : FaultLabels Ω K r n k) (x : Logical.Bits n)

variable (hn : 0 < n) (hk : 0 < k) {Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k)

theorem unit (x : Logical.Bits n) : mass (Logical.ket x) = 1 := by
  simp [mass, Logical.ket, Pi.single_apply]

variable [Fintype Ω] [Fintype Y] {μ : Ω → ℝ} {ρ : Location K r n k → ℝ}

theorem output_bound (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) ρ) (hp : ∀ l, ρ l ≤ rate) :
    IsProbDist (output path L x hn hk P μ) ∧ IsProbDist (P.law (Logical.ket x)) ∧
      statDist (output path L x hn hk P μ) (P.law (Logical.ket x)) ≤ budget K r n k := by
  classical
  have law := prob_seed hμ (noise.mono hp)
  have each := evaluate_dist path L x hn hk P
  have ideal := P.law_dist (unit x)
  refine ⟨⟨fun y => sum_nonneg fun ω _ => mul_nonneg (hμ ω) ((each ω).nonneg y), ?_⟩,
    ideal, ?_⟩
  · unfold output
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, fun ω => (each ω).sum_eq_one, mul_one]
    exact law.sum_eq_one
  exact (statDist_mixture_le hμ law.sum_eq_one each ideal (Bad path L)
    (fun _ h => evaluate_eq path L x hn hk P h)).trans (bad_bound path L hμ noise hp)

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
