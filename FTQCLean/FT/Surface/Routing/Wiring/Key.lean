/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Map

/-!
# A bijection on occurrences, including every private preparation

Each epoch contains exactly one copy of the one-instruction
reservation. Actions on the two outputs of a joint gate are never
split across epochs.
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

namespace Epoch

open Calendar (Key)

def collect (X Y : Type) (F : Y → Type) :
    (Σ i : X × Y, F i.2) ≃ X × Σ j, F j where
  toFun a := (a.1.1, ⟨a.1.2, a.2⟩)
  invFun a := ⟨(a.1, a.2.1), a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def event (K r n k : ℕ) :
    Events K r n k ≃ Fin k × Events K r n 1 :=
  (Equiv.sigmaCongr (β₂ := fun i => (Job.circuit i.2).Event) (job K r n k)
    transport).trans (collect _ _ fun j => (Job.circuit j).Event)

noncomputable def key (K r n k : ℕ) : Key K r n k ≃ Fin k × Key K r n 1 :=
  joint (carry (port K r n k) _) (joint (carry (seed r k) _) (event K r n k))

theorem at_port (a : PortIndex K r n k) (e : Local K) :
    key K r n k (.inl (a, e)) = ((port K r n k a).1, .inl ((port K r n k a).2, e)) := rfl

theorem at_seed (n : ℕ) (b : Seeds r k) (e : Seed.Sites K) :
    key K r n k (.inr (.inl (b, e))) =
      ((seed r k b).1, .inr (.inl ((seed r k b).2, e))) := rfl

theorem at_job (j : Basis.Slot K r n k) (e : (Job.circuit j).Event) :
    key K r n k (.inr (.inr ⟨j, e⟩)) =
      ((job K r n k j).1, .inr (.inr ⟨(job K r n k j).2, transport j e⟩)) := rfl

/-- The slot labels are a partition even on unexecuted alternatives. -/
noncomputable def owner (x : Key K r n k) := (key K r n k x).1

noncomputable def cell (x : Key K r n k) : Location K r n 1 :=
  Calendar.idOf (key K r n k x).2

theorem identified (x y : Key K r n k) (a : owner x = owner y) (b : cell x = cell y) :
    x = y := (key K r n k).injective (Prod.ext a (Calendar.idOf.injective b))

end Epoch

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
