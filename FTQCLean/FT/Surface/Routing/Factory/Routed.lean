/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Installed
import FTQCLean.FT.Surface.Routing.Resources.Clocks

/-!
# Wiring on the measured, padded register

The controller uses all eight slots per instruction, reserving
the unused suffix even after an early return. Every installed T
packet comes from the selected recursive factory on this tape.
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
    (ω : Ω) (v : Tape path L x hk P ω)

noncomputable def register :=
  lane path L (Supply.pad x) (Pad.fits n) hk ((Pad.choose n).source P) ω v

noncomputable def device (j : Fin (8 * k)) :=
  outlet path L (Supply.pad x) (Pad.fits n) hk ((Pad.choose n).source P) ω v j

structure Routed : Prop where
  measured : Transcript.Follows (((Pad.choose n).source P).compile selectSite)
    (instructions path L x hk P ω v)
  gates : Wiring.Global.Installed (network path L x hk P ω v) (plan path L x hk P ω v)
  factories : ∀ j, (device path L x hk P ω v j).parcel.net.board ⊆
    (network path L x hk P ω v).board
  data : ∀ j i, (register path L x hk P ω v).route.contact (j, i) ∈
    (network path L x hk P ω v).board
  magic : ∀ ⦃j l : Fin (8 * k)⦄ ⦃i⦄, j.val + 1 = l.val →
    (instructions path L x hk P ω v).1 j = some (.read i .t) →
    (register path L x hk P ω v).route.fromPatch (l, i) =
      (device path L x hk P ω v j).parcel.source

theorem routed : Routed path L x hk P ω v where
  measured := valid path L x hk P ω v
  gates := Wiring.Global.installed _
  factories := includes path L (Supply.pad x) (Pad.fits n) hk
    ((Pad.choose n).source P) ω v
  data := step path L (Supply.pad x) (Pad.fits n) hk ((Pad.choose n).source P) ω v
  magic _ _ _ := installed path L (Supply.pad x) (Pad.fits n) hk
    ((Pad.choose n).source P) ω v

structure Online : Prop where
  fixed : ∀ ψ w a, (plan path L x hk P ω v).used a ↔ (plan path L x hk P ψ w).used a
  atWire : ∀ ψ w b, History path L x hk P ω v ψ w b →
    ∀ a, instant a ≤ b → (plan path L x hk P ω v).wire a = (plan path L x hk P ψ w).wire a
  atGate : ∀ ψ w b, History path L x hk P ω v ψ w b →
    ∀ a, Epoch.time a ≤ b → (plan path L x hk P ω v).layout.qubits a =
      (plan path L x hk P ψ w).layout.qubits a

theorem online_plan : Online path L x hk P ω v where
  fixed := stable path L x hk P ω v
  atWire ψ w _ := causal path L x hk P ω v ψ w
  atGate ψ w _ := online path L x hk P ω v ψ w

end RunLog

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
