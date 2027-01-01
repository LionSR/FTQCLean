/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Law
import FTQCLean.FT.Surface.Window.Controller.Layout

/-!
# Joint physical layout and visible output

The shared physical calendar uses the new preparation draw.
Forgetting its branch-specific wire assignments gives exactly
the online adaptive law, including on bad seeds.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Timed.SpaceTime (Allocation Resources Bounded bounded)
open Timed.SpaceTime.PatchWire
open Timed (startupTime)

variable {K r n k : ℕ}

/-- The supply policy used by the shared layout and transcript proof. -/
structure Input (n : ℕ) where
  bits : Logical.Bits n

noncomputable instance : RunLog.Supply Input where
  draw path L x := sample path L x.bits
  pad {n} x := ⟨(Timed.Pad.choose n).bits x.bits⟩

variable {Ω Y : Type} (path : Ω → Finset (Timed.Space K r n k)) (L : Timed.Marks Ω K r n k)
    (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k)
    (ω : Ω)

noncomputable def execute : Draw (Allocation K r n k × Y) :=
  let S := RunLog.branches path L (Input.mk x) hk P ω
  ⟨S.Tape, S.weight, fun v => ((RunLog.plan path L (Input.mk x) hk P ω v).layout, (S.value v).2),
    S.nonneg, S.total⟩

theorem branch_weight (v : RunLog.Tape path L (Input.mk x) hk P ω) :
    (execute path L x hk P ω).weight v =
    (RunLog.branches path L (Input.mk x) hk P ω).weight v := rfl

theorem result (v : RunLog.Tape path L (Input.mk x) hk P ω) :
    (execute path L x hk P ω).value v =
      ((RunLog.plan path L (Input.mk x) hk P ω v).layout,
       (RunLog.instructions path L (Input.mk x) hk P ω v).2) := rfl

variable [DecidableEq Y]

theorem conditional (y : Y) :
    (execute path L x hk P ω).expect (fun t => if y = t.2 then 1 else 0) =
      simulate path L x hk P ω y :=
  RunLog.conditional path L (Input.mk x) hk P ω y

noncomputable def layoutLaw [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ w, μ w * (execute path L x hk P w).expect (fun t => if y = t.2 then 1 else 0)

theorem forget [Fintype Ω] (μ : Ω → ℝ) :
    layoutLaw path L x hk P μ = outputLaw path L x hk P μ :=
  RunLog.forget path L (Input.mk x) hk P μ

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
