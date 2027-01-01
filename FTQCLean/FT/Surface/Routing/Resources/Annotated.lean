/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Report

/-!
# Forgetting the physical wiring preserves the exact output law

All location and Kraus variables are those of the same draw.
The annotation only exposes routing. It supplies neither a new
random variable nor a failure test to the physical simulation.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace PatchWire

open Calendar (Key)

namespace RunLog

open Sweep.Latency (selectSite)
open Transcript (Log)

variable {A : ℕ → Type} [Supply A]
variable {Ω Y : Type} (path : Ω → Finset (Space K r n k)) (L : Marks Ω K r n k)
    (x : A n) (hk : 0 < k) (P : Logical.Circuit n Y k)

noncomputable def branches (ω : Ω) :=
  sample path L (Supply.pad x) (Pad.fits n) hk ((Pad.choose n).source P) ω

abbrev Tape (ω : Ω) := (branches path L x hk P ω).Tape

variable (ω : Ω) (v : Tape path L x hk P ω)

noncomputable def network : Network K r (Pad.width n) k :=
  net path L (Supply.pad x) (Pad.fits n) hk ((Pad.choose n).source P) ω v

noncomputable def instructions := (branches path L x hk P ω).value v

theorem valid :
    Transcript.Follows (((Pad.choose n).source P).compile selectSite)
      (instructions path L x hk P ω v) :=
  follows path L (Supply.pad x) (Pad.fits n) hk ((Pad.choose n).source P) ω v

noncomputable def annotated : Draw (Network K r (Pad.width n) k × Y) :=
  let S := branches path L x hk P ω
  ⟨S.Tape, S.weight, fun t => (network path L x hk P ω t, (S.value t).2), S.nonneg, S.total⟩

theorem same_mass :
    (annotated path L x hk P ω).weight v = (branches path L x hk P ω).weight v := rfl

variable [DecidableEq Y]

noncomputable def visible :=
  observe path L (Supply.pad x) (Pad.fits n) hk ((Pad.choose n).source P) ω

theorem conditional (y : Y) :
    (annotated path L x hk P ω).expect (fun t => if y = t.2 then 1 else 0) =
      visible path L x hk P ω y :=
  marginal path L (Supply.pad x) (Pad.fits n) hk ((Pad.choose n).source P) ω y

noncomputable def law [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ w, μ w * (annotated path L x hk P w).expect (fun t => if y = t.2 then 1 else 0)

theorem forget [Fintype Ω] (μ : Ω → ℝ) :
    law path L x hk P μ = (fun y => ∑ w, μ w * visible path L x hk P w y) := by
  funext y
  simp only [law, conditional]

end RunLog

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
