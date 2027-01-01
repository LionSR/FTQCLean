/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Ticket

/-!
# Output law of the physical online controller

The only outer average at a fixed seed is over private preparation
outcomes. Factory production is used at the possible load and every
live data step executes a simultaneous physical layer. The equalities
hold on all seeds, with no postselection.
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

noncomputable def physical (ω : Ω) (y : Y) :=
  (Basis.sample path (fuse L) x ω).expect fun v =>
    Clock.controllerRun path L fit P ω v (Basis.input hk v) y

noncomputable def distribution [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ ω, μ ω * physical path L x fit hk P ω y

theorem reduce_batch (ω : Ω) (y : Y) :
    evaluate path L x fit hk P ω y =
      (Basis.sample path L x ω).expect fun v =>
        (roots path L ω v).expect fun R =>
          (P.compile selectSite).eval (program path L fit ω v R) (Basis.input hk v) y := by
  unfold evaluate batch Draw.expect
  simp only [Draw.bind, Draw.map, Function.comp_apply, Finset.mul_sum, mul_assoc, run]
  exact Fintype.sum_sigma _

theorem physical_eq (ω : Ω) :
    physical path L x fit hk P ω = evaluate path (fuse L) x fit hk P ω := by
  funext y
  rw [physical, reduce_batch]
  exact congrArg (Basis.sample path (fuse L) x ω).expect
    (funext fun v => (Clock.all_steps path L fit P ω v (Basis.input hk v) y).symm)

theorem distribution_eq [Fintype Ω] (μ : Ω → ℝ) :
    distribution path L x fit hk P μ = output path (fuse L) x fit hk P μ := by
  funext y
  simp only [distribution, physical_eq, output]

theorem physical_prob [Fintype Y] (ω : Ω) : IsProbDist (physical path L x fit hk P ω) := by
  rw [physical_eq]
  exact evaluate_dist _ _ _ _ _ _ _

theorem faithful {ω : Ω} (ok : ¬ Bad path (fuse L) ω) :
    physical path L x fit hk P ω = P.law (Logical.ket x) :=
  (physical_eq path L x fit hk P ω).trans (evaluate_eq path (fuse L) x fit hk P ok)

theorem distribution_bound [Fintype Ω] [Fintype Y] {μ : Ω → ℝ} {ρ : Location K r n k → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (noise : IsLocalStochastic (fiberWeight path μ) ρ) (hp : ∀ l, ρ l ≤ rate) :
    IsProbDist (distribution path L x fit hk P μ) ∧ IsProbDist (P.law (Logical.ket x)) ∧
      statDist (distribution path L x fit hk P μ) (P.law (Logical.ket x)) ≤ budget K r n k := by
  rw [distribution_eq]
  exact output_bound path (fuse L) x fit hk P hμ noise hp

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
