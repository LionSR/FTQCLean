/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Schedule
import FTQCLean.FT.Surface.Timed.Pairs.Width
import FTQCLean.FT.Surface.Timed.Pairs.Orient

/-!
# The public physical model on every input width

At most one zero patch is added to complete the matching with the
work patch. Its preparation, storage and destructive readout, if
used, are charged at the physical rate. No branch needs an
unpaired wait.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

abbrev Space (K r n k : ℕ) := Location K r (Pad.width n) k
abbrev Marks (Ω : Type) (K r n k : ℕ) := FaultLabels Ω K r (Pad.width n) k

variable {K r n k : ℕ} {Ω Y : Type} [DecidableEq Y]
    (path : Ω → Finset (Space K r n k)) (L : Marks Ω K r n k) (x : Logical.Bits n)
    (hk : 0 < k) (P : Logical.Circuit n Y k)

noncomputable def simulate (ω : Ω) : Y → ℝ :=
  physical path L ((Pad.choose n).bits x) (Pad.fits n) hk ((Pad.choose n).source P) ω

noncomputable def outputLaw [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ ω, μ ω * simulate path L x hk P ω y

abbrev Implements (ω : Ω) :=
  Scheduled path L ((Pad.choose n).bits x) (Pad.fits n) hk ((Pad.choose n).source P) ω

theorem implements (ω : Ω) : Implements path L x hk P ω :=
  scheduled _ _ _ _ _ _ _

theorem prob [Fintype Y] (ω : Ω) : IsProbDist (simulate path L x hk P ω) :=
  physical_prob _ _ _ _ _ _ _

theorem ideal {ω : Ω} (h : ¬ Bad path (fuse L) ω) :
    simulate path L x hk P ω = P.law (Logical.ket x) :=
  (faithful path L _ _ hk _ h).trans ((Pad.choose n).correct P x)

theorem bound [Fintype Ω] [Fintype Y] {μ : Ω → ℝ} {ρ : Space K r n k → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (noise : IsLocalStochastic (fiberWeight path μ) ρ) (hp : ∀ l, ρ l ≤ rate) :
    IsProbDist (outputLaw path L x hk P μ) ∧ IsProbDist (P.law (Logical.ket x)) ∧
      statDist (outputLaw path L x hk P μ) (P.law (Logical.ket x)) ≤
        budget K r (Pad.width n) k := by
  have h := distribution_bound path L ((Pad.choose n).bits x) (Pad.fits n) hk
    ((Pad.choose n).source P) hμ noise hp
  rw [Pad.Shift.correct] at h
  exact h

theorem bounded_support (n k d : ℕ) (hk : 0 < k) :
    ∃ K r, ∀ {Ω Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k)
      (path : Ω → Finset (Space K r n k)) (L : Marks Ω K r n k) (ω : Ω),
      #(path ω) ≤ d → ∀ x, Implements path L x hk P ω ∧
        simulate path L x hk P ω = P.law (Logical.ket x) := by
  obtain ⟨K, r, ok⟩ := choose_clear (Pad.width n) k d
  refine ⟨K, r, ?_⟩
  intro Ω Y _ P path L ω limit x
  exact ⟨implements path L x hk P ω, ideal path L x hk P (ok path (fuse L) ω limit)⟩

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
