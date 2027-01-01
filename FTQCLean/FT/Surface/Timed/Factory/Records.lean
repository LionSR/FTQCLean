/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Batch

/-!
# No selection through hidden factory tapes

Summing all private tapes and outputs recovers the physical fault
marginal. The visible law agrees with the ideal computation on
each positive tape of a good seed.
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

variable [Fintype Ω] [Fintype Y] (μ : Ω → ℝ)

noncomputable def joint (t : Draw.Joint (batch path L x)) (y : Y) :=
  Draw.law (batch path L x) μ t * run path L fit hk P t.1 y ((batch path L x t.1).value t.2)

omit [Fintype Ω] [Fintype Y] in
theorem nonnegative (pos : ∀ ω, 0 ≤ μ ω) (t : Draw.Joint (batch path L x)) (y : Y) :
    0 ≤ joint path L x fit hk P μ t y :=
  mul_nonneg (mul_nonneg (pos _) ((batch path L x t.1).nonneg _))
    (Controller.eval_nonneg _ _ _ _)

omit [Fintype Ω] in
theorem summed (t : Draw.Joint (batch path L x)) :
    (∑ y, joint path L x fit hk P μ t y) = Draw.law (batch path L x) μ t := by
  unfold joint run
  rw [← Finset.mul_sum, Controller.sum_eval, Basis.input_mass, mul_one]

open scoped Classical in
theorem marginal (E : Ω → Prop) :
    (∑ t : Draw.Joint (batch path L x) with E t.1, ∑ y, joint path L x fit hk P μ t y) =
      ∑ ω with E ω, μ ω := by
  simp_rw [summed path L x fit hk P μ]
  exact Draw.marginal _ _ _

omit [Fintype Y] in
theorem visible (y : Y) :
    (∑ t, joint path L x fit hk P μ t y) = output path L x fit hk P μ y := by
  rw [Fintype.sum_sigma]
  simp only [joint, Draw.law, output, evaluate, Draw.expect, Finset.mul_sum, mul_assoc]

omit [Fintype Ω] [Fintype Y] in
theorem branch (t : Draw.Joint (batch path L x)) (ok : ¬ Bad path L t.1)
    (pos : 0 < Draw.law (batch path L x) μ t) (y : Y) :
    joint path L x fit hk P μ t y = Draw.law (batch path L x) μ t * P.law (Logical.ket x) y := by
  unfold joint
  rw [program_eq path L x fit hk P ok (ready path L x ok _ (Draw.positive _ t pos))]

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
