/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Expect
import FTQCLean.FT.Surface.Timed.Factory.Model

/-!
# The adaptive physical law with streaming initialization

At a fixed original physical seed, the timed adaptive controller
consumes the stock prepared by the new ports. Failures, rejected
attempts and early stops retain their original weights. One
unconditional charge suffices at the full-record physical rate.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

variable {Ω Y : Type} {K r n k : ℕ} [DecidableEq Y]

section

variable (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k)

noncomputable def physical (fit : Timed.Fits n) (ω : Ω) (y : Y) : ℝ :=
  (sample path (Timed.fuse L) x ω).expect fun v =>
    Timed.Clock.controllerRun path L fit P ω v (Basis.input hk v) y

theorem faithful (fit : Timed.Fits n) {ω : Ω} (ok : ¬ Bad path (Timed.fuse L) ω) :
    physical path L x hk P fit ω = P.law (Logical.ket x) := by
  funext y
  apply constant_on_support
  intro t pos
  rw [← Timed.Clock.all_steps]
  exact root_ideal path (Timed.fuse L) x fit hk P ω _ ok
    (lands path (Timed.fuse L) x ω t pos) y

theorem normalized [Fintype Y] (fit : Timed.Fits n) (ω : Ω) :
    IsProbDist (physical path L x hk P fit ω) :=
  average (sample path (Timed.fuse L) x ω)
    (fun v => Timed.Clock.controllerRun path L fit P ω v (Basis.input hk v))
    (fun v => root_law path L fit hk P ω v)

end

variable (path : Ω → Finset (Timed.Space K r n k)) (L : Timed.Marks Ω K r n k)
    (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k)

noncomputable def simulate (ω : Ω) :=
  physical path L ((Timed.Pad.choose n).bits x) hk
    ((Timed.Pad.choose n).source P) (Timed.Pad.fits n) ω

theorem ideal {ω : Ω} (ok : ¬ Bad path (Timed.fuse L) ω) :
    simulate path L x hk P ω = P.law (Logical.ket x) :=
  (faithful _ _ _ _ _ _ ok).trans ((Timed.Pad.choose n).correct P x)

theorem prob [Fintype Y] (ω : Ω) : IsProbDist (simulate path L x hk P ω) :=
  normalized _ _ _ _ _ _ _

noncomputable def outputLaw [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ ω, μ ω * simulate path L x hk P ω y

theorem bound [Fintype Ω] [Fintype Y] {μ : Ω → ℝ} {ρ : Timed.Space K r n k → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (noise : IsLocalStochastic (fiberWeight path μ) ρ)
    (hp : ∀ e, ρ e ≤ Prepared.rate) :
    IsProbDist (outputLaw path L x hk P μ) ∧ IsProbDist (P.law (Logical.ket x)) ∧
      statDist (outputLaw path L x hk P μ) (P.law (Logical.ket x)) ≤
        Prepared.budget K r (Timed.Pad.width n) k := by
  classical
  have law := prob_seed hμ (noise.mono hp)
  have each := prob path L x hk P
  have target := P.law_dist (Basis.unit x)
  refine ⟨⟨fun y => sum_nonneg fun ω _ => mul_nonneg (hμ ω) ((each ω).nonneg y), ?_⟩,
    target, ?_⟩
  · unfold outputLaw
    rw [sum_comm]
    simp_rw [← Finset.mul_sum, fun ω => (each ω).sum_eq_one, mul_one]
    exact law.sum_eq_one
  exact (statDist_mixture_le hμ law.sum_eq_one each target (Bad path (Timed.fuse L))
    (fun _ h => ideal path L x hk P h)).trans
    (Witnessed.prob_le hμ noise (witnessed path (Timed.fuse L) noise.rate_nonneg hp))

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
