/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.Handoff
import FTQCLean.FT.Surface.Routing.Wiring.Silent

/-!
# Joint draw of a physical layout and the visible output

The measured branch is unchanged, including hidden Kraus indices,
all three attempts at each factory, their rejection events and
the complete register tape. Forgetting the layout gives precisely
the simultaneous controller law before averaging over faults.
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

open PatchWire
open Calendar (Key)

abbrev Allocation (K r n k : ℕ) :=
  CircuitLayout (Key K r (Pad.width n) k) (Wire K r (Pad.width n))

variable {Ω Y : Type} (path : Ω → Finset (Space K r n k)) (L : Marks Ω K r n k)
    (x : Logical.Bits n) (hk : 0 < k) (P : Logical.Circuit n Y k)
    (ω : Ω)

noncomputable def execute : Draw (Allocation K r n k × Y) :=
  let S := RunLog.branches path L x hk P ω
  ⟨S.Tape, S.weight, fun v => ((RunLog.plan path L x hk P ω v).layout, (S.value v).2),
    S.nonneg, S.total⟩

theorem weight (v : RunLog.Tape path L x hk P ω) :
    (execute path L x hk P ω).weight v = (RunLog.branches path L x hk P ω).weight v := rfl

theorem result (v : RunLog.Tape path L x hk P ω) :
    (execute path L x hk P ω).value v =
      ((RunLog.plan path L x hk P ω v).layout, (RunLog.instructions path L x hk P ω v).2) := rfl

variable [DecidableEq Y]

theorem conditional (y : Y) :
    (execute path L x hk P ω).expect (fun t => if y = t.2 then 1 else 0) =
      simulate path L x hk P ω y :=
  RunLog.conditional path L x hk P ω y

noncomputable def outputLaw [Fintype Ω] (μ : Ω → ℝ) (y : Y) :=
  ∑ w, μ w * (execute path L x hk P w).expect (fun t => if y = t.2 then 1 else 0)

theorem forget [Fintype Ω] (μ : Ω → ℝ) :
    outputLaw path L x hk P μ = Timed.outputLaw path L x hk P μ :=
  RunLog.forget path L x hk P μ

structure Realized (T : ℝ) : Prop where
  physical : Timed.Implements path L x hk P ω
  jobs : Epoch.Appointments path L ((Pad.choose n).bits x) hk ω
  wiring : ∀ v, RunLog.Routed path L x hk P ω v
  causal : ∀ v, RunLog.Online path L x hk P ω v
  initial : ∀ v ψ w a, Epoch.time a ≤ startupTime K →
    (RunLog.plan path L x hk P ω v).layout.qubits a =
      (RunLog.plan path L x hk P ψ w).layout.qubits a
  transfer : ∀ v ⦃j l : Fin (8 * k)⦄ (g : Pair (Pad.width n + 1)), j.val + 1 = l.val →
    (RunLog.instructions path L x hk P ω v).1 j = some (.read g.i .t) →
    (RunLog.instructions path L x hk P ω v).1 l = some (.merge g) → ∀ q,
      let c := (RunLog.register path L x hk P ω v).route.contact (l, g.i)
      let a := emit (RunLog.device path L x hk P ω v j).parcel.source q
      let C := RunLog.plan path L x hk P ω v
      let z := Wiring.Global.pulse c.dst (c.rename q) .readX
      c.surgery = true ∧ C.link a (inlet c.dst true (c.rename q)) ∧
        C.Chain a z ∧ C.retires z
  budget : ∀ v, Bounded n (RunLog.plan path L x hk P ω v) T
  tape : ∀ v, (execute path L x hk P ω).weight v = (RunLog.branches path L x hk P ω).weight v
  branch : ∀ v, (execute path L x hk P ω).value v =
    ((RunLog.plan path L x hk P ω v).layout, (RunLog.instructions path L x hk P ω v).2)
  visible : ∀ y, (execute path L x hk P ω).expect (fun t => if y = t.2 then 1 else 0) =
    simulate path L x hk P ω y

theorem realized {T : ℝ} (h : Resources K r n k T) :
    Realized path L x hk P ω T where
  physical := implements path L x hk P ω
  jobs := Epoch.appointments path L ((Pad.choose n).bits x) hk ω
  wiring := RunLog.routed path L x hk P ω
  causal := RunLog.online_plan path L x hk P ω
  initial := RunLog.common path L x hk P ω
  transfer v _ _ := RunLog.loaded path L x hk P ω v
  budget v := bounded h hk (RunLog.plan path L x hk P ω v)
  tape := weight path L x hk P ω
  branch := result path L x hk P ω
  visible := conditional path L x hk P ω

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
