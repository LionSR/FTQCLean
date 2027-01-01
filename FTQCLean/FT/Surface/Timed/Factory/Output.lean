/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Records

/-!
# Unconditional error for the synchronized controller

The previous bad event charged every row and every input frame.
The new pair assignment uses a subset of those rows. No conditional
noise estimate is used after choosing the instruction.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (steps selectSite)
open Initialization (Block Square)

variable {K r n k : ℕ}
variable {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n)
variable (fit : Fits n) (hk : 0 < k) {Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k)

variable [Fintype Ω] [Fintype Y] {μ : Ω → ℝ} {ρ : Location K r n k → ℝ}

theorem output_bound (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) ρ) (hp : ∀ l, ρ l ≤ rate) :
    IsProbDist (output path L x fit hk P μ) ∧ IsProbDist (P.law (Logical.ket x)) ∧
      statDist (output path L x fit hk P μ) (P.law (Logical.ket x)) ≤ budget K r n k := by
  classical
  have law := prob_seed hμ (noise.mono hp)
  have each := evaluate_dist path L x fit hk P
  have ideal := P.law_dist (Basis.unit x)
  refine ⟨⟨fun y => sum_nonneg fun ω _ => mul_nonneg (hμ ω) ((each ω).nonneg y), ?_⟩,
    ideal, ?_⟩
  · unfold output
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, fun ω => (each ω).sum_eq_one, mul_one]
    exact law.sum_eq_one
  exact (statDist_mixture_le hμ law.sum_eq_one each ideal (Bad path L)
    (fun _ h => evaluate_eq path L x fit hk P h)).trans (bad_bound path L hμ noise hp)

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
