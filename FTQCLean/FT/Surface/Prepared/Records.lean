/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Sites

/-!
# Marginals of the physical and private records

A record contains the physical draw, every preparation and factory
tape, and the visible output. The Kraus run sums all remaining
register records. Summing over the visible output retains the
actual weight of each private tape. Summing those weights on any
physical event recovers its original probability.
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

variable [Fintype Ω] [Fintype Y] (μ : Ω → ℝ) (ψ : Logical.State n)

noncomputable def joint (t : Draw.Joint (batch path L)) (y : Y) :=
  Draw.law (batch path L) μ t * run path L hn P t.1 ψ y ((batch path L t.1).value t.2)

omit [Fintype Ω] [Fintype Y] in
theorem nonnegative (pos : ∀ ω, 0 ≤ μ ω) (t : Draw.Joint (batch path L)) (y : Y) :
    0 ≤ joint path L hn P μ ψ t y :=
  mul_nonneg (mul_nonneg (pos _) ((batch path L t.1).nonneg _))
    (Controller.eval_nonneg _ _ _ _)

omit [Fintype Ω] in
theorem summed (unit : mass ψ = 1) (t : Draw.Joint (batch path L)) :
    (∑ y, joint path L hn P μ ψ t y) = Draw.law (batch path L) μ t := by
  unfold joint run
  rw [← Finset.mul_sum, Controller.sum_eval, input_mass, unit, mul_one]

open scoped Classical in
theorem marginal (unit : mass ψ = 1) (E : Ω → Prop) :
    (∑ t : Draw.Joint (batch path L) with E t.1, ∑ y, joint path L hn P μ ψ t y) =
      ∑ ω with E ω, μ ω := by
  simp_rw [summed path L hn P μ ψ unit]
  exact Draw.marginal _ _ _

omit [Fintype Y] in
theorem visible (y : Y) :
    (∑ t, joint path L hn P μ ψ t y) = output path L hn P μ ψ y := by
  rw [Fintype.sum_sigma]
  simp only [joint, Draw.law, output, evaluate, Draw.expect, Finset.mul_sum, mul_assoc]

omit [Fintype Ω] [Fintype Y] in
theorem branch (t : Draw.Joint (batch path L)) (ok : ¬ Bad path L t.1)
    (pos : 0 < Draw.law (batch path L) μ t) (y : Y) :
    joint path L hn P μ ψ t y = Draw.law (batch path L) μ t * P.law ψ y := by
  unfold joint
  rw [program_eq path L hn P ok (ready ok _ (Draw.positive _ t pos))]

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
