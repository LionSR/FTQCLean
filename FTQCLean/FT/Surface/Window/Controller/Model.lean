/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Dispatch
import FTQCLean.FT.Surface.Timed.Factory.Model

/-!
# Buffered simulation at every input width

Pad with a spectator when needed to cover the whole register by
physical pairs. This also includes a width-zero source program.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

variable {K r n k : ℕ} {Ω Y : Type} [DecidableEq Y]
    (path : Ω → Finset (Timed.Space K r n k)) (L : Timed.Marks Ω K r n k) (x : Logical.Bits n)
    (hk : 0 < k) (P : Logical.Circuit n Y k)

noncomputable def simulate (ω : Ω) : Y → ℝ :=
  physical path L ((Timed.Pad.choose n).bits x) (Timed.Pad.fits n) hk
    ((Timed.Pad.choose n).source P) ω

noncomputable def outputLaw [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ ω, μ ω * simulate path L x hk P ω y

abbrev Implements (ω : Ω) :=
  Dispatch path L ((Timed.Pad.choose n).bits x) (Timed.Pad.fits n) hk
    ((Timed.Pad.choose n).source P) ω

theorem implements (ω : Ω) : Implements path L x hk P ω :=
  dispatch _ _ _ _ _ _ _

theorem prob [Fintype Y] (ω : Ω) : IsProbDist (simulate path L x hk P ω) :=
  physical_prob _ _ _ _ _ _ _

theorem ideal {ω : Ω} (h : ¬ Bad path (Timed.fuse L) ω) :
    simulate path L x hk P ω = P.law (Logical.ket x) :=
  (faithful path L _ _ hk _ h).trans ((Timed.Pad.choose n).correct P x)

theorem bound [Fintype Ω] [Fintype Y] {μ : Ω → ℝ} {ρ : Timed.Space K r n k → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (noise : IsLocalStochastic (fiberWeight path μ) ρ) (hp : ∀ l, ρ l ≤ rate) :
    IsProbDist (outputLaw path L x hk P μ) ∧ IsProbDist (P.law (Logical.ket x)) ∧
      statDist (outputLaw path L x hk P μ) (P.law (Logical.ket x)) ≤
        budget K r (Timed.Pad.width n) k := by
  have h := distribution_bound path L ((Timed.Pad.choose n).bits x) (Timed.Pad.fits n) hk
    ((Timed.Pad.choose n).source P) hμ noise hp
  rw [Timed.Pad.Shift.correct] at h
  exact h

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
