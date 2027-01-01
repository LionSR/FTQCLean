/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Layout
import FTQCLean.FT.Surface.Window.Controller.Running

/-!
# Branchwise realization for the buffered compiler

The selected root is handed to the subsequent surgery on the same
wire and retired at its Bell measurement. The online and capacity
conditions are properties of the actual measured branches.
The classical register bank covers all preparation reservations,
including those of unselected alternatives.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Timed.SpaceTime (Allocation Resources Bounded bounded)
open Timed.SpaceTime.PatchWire
open Timed (startupTime)

variable {K r n k : ℕ}

variable {Ω Y : Type} (path : Ω → Finset (Timed.Space K r n k)) (L : Timed.Marks Ω K r n k)
    (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k)
    (ω : Ω)

variable [DecidableEq Y]

structure Realized (T : ℝ) : Prop where
  physical : Implements path L x hk P ω
  jobs : Appointments path L ((Timed.Pad.choose n).bits x) hk ω
  feedback : Feedback.Shared K r n k T
  bank : ∃ C, Feedback.Running path L ((Timed.Pad.choose n).bits x) C
  wiring : ∀ v, RunLog.Routed path L (Input.mk x) hk P ω v
  causal : ∀ v, RunLog.Online path L (Input.mk x) hk P ω v
  initial : ∀ v ψ w a, Timed.SpaceTime.Epoch.time a ≤ startupTime K →
    (RunLog.plan path L (Input.mk x) hk P ω v).layout.qubits a =
      (RunLog.plan path L (Input.mk x) hk P ψ w).layout.qubits a
  transfer : ∀ v ⦃j l : Fin (8 * k)⦄ (g : Pair (Timed.Pad.width n + 1)), j.val + 1 = l.val →
    (RunLog.instructions path L (Input.mk x) hk P ω v).1 j = some (.read g.i .t) →
    (RunLog.instructions path L (Input.mk x) hk P ω v).1 l = some (.merge g) → ∀ q,
      let c := (RunLog.register path L (Input.mk x) hk P ω v).route.contact (l, g.i)
      let a := emit (RunLog.device path L (Input.mk x) hk P ω v j).parcel.source q
      let C := RunLog.plan path L (Input.mk x) hk P ω v
      let z := Timed.SpaceTime.Wiring.Global.pulse c.dst (c.rename q) .readX
      c.surgery = true ∧ C.link a (inlet c.dst true (c.rename q)) ∧
        C.Chain a z ∧ C.retires z
  budget : ∀ v, Bounded n (RunLog.plan path L (Input.mk x) hk P ω v) T
  tape : ∀ v, (execute path L x hk P ω).weight v =
    (RunLog.branches path L (Input.mk x) hk P ω).weight v
  branch : ∀ v, (execute path L x hk P ω).value v =
    ((RunLog.plan path L (Input.mk x) hk P ω v).layout,
       (RunLog.instructions path L (Input.mk x) hk P ω v).2)
  visible : ∀ y, (execute path L x hk P ω).expect (fun t => if y = t.2 then 1 else 0) =
    simulate path L x hk P ω y

theorem realized {T : ℝ} (h : Resources K r n k T) :
    Realized path L x hk P ω T where
  physical := implements path L x hk P ω
  jobs := appointments path L ((Timed.Pad.choose n).bits x) hk ω
  feedback := Feedback.shared h
  bank := Feedback.running path L ((Timed.Pad.choose n).bits x)
  wiring := RunLog.routed path L (Input.mk x) hk P ω
  causal := RunLog.online_plan path L (Input.mk x) hk P ω
  initial := RunLog.common path L (Input.mk x) hk P ω
  transfer v _ _ := RunLog.loaded path L (Input.mk x) hk P ω v
  budget v := bounded h hk (RunLog.plan path L (Input.mk x) hk P ω v)
  tape := branch_weight path L x hk P ω
  branch := result path L x hk P ω
  visible := conditional path L x hk P ω

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
