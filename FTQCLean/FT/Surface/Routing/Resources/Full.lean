/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Operations.JobCover
import FTQCLean.FT.Surface.Routing.Factory.Machine

/-!
# Occupancy of the entire physical ledger

Every reservation receives a first wire, including unused
alternatives. A live second pin has a different wire in the
same layer and does not create a second fault location.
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

namespace Wiring

namespace Global

open PatchWire (Q Product side emit inlet)
open Calendar (Key)

open PatchWire (Network Cable)

variable (G : Network K r n k)

theorem local_live {a : Leg K r n k} (h : (base (mode G)).live a) : (flow G).used a :=
  Or.inr ((h.add (valid (mode G))).add (open_pins G))

theorem row_live {i : PatchWire.Port K r n k} {a : Pin (Local K)}
    (h : (Row.edges K (mode G i)).live a) : (flow G).used (rowPin i a) :=
  local_live G (Part.live _ (separate (mode G)) (i := .inl i) (a := a) h)

theorem seed_live {i : Seeds r k} {a : Pin (Seed.Sites K)}
    (h : (Growing.edges K).live a) : (flow G).used (seedPin n i a) :=
  local_live G (Part.live _ (separate (mode G)) (i := .inr (.inl i)) (a := a) h)

theorem job_live {j : Basis.Slot K r n k} {a : Pin (Job.circuit j).Event}
    (h : (Preparation.edges j).live a) : (flow G).used (jobPin j a) :=
  local_live G (Part.live _ (separate (mode G)) (i := .inr (.inr j)) (a := a) h)

theorem occupied (x : Key K r n k) : (flow G).used (x, false) := by
  rcases x with ⟨i, e⟩|⟨i, e⟩|⟨j, e⟩
  · exact row_live G (i := i) (Row.cover (mode G i) e)
  · exact seed_live G (i := i) (Growing.cover e)
  exact job_live G (j := j) (Preparation.cover j e)

theorem contains (x : Key K r n k) :
    (flow G).wire (x, false) ∈ (flow G).layout.qubits x :=
  ((flow G).uses _ _).mpr ⟨false, occupied G x, rfl⟩

theorem size (x : Key K r n k) : 1 ≤ #((flow G).layout.qubits x) ∧
    #((flow G).layout.qubits x) ≤ 2 :=
  ⟨card_pos.mpr ⟨_, contains G x⟩, (flow G).arity x⟩

theorem joint (x : Key K r n k) (h : (flow G).used (x, true)) :
    #((flow G).layout.qubits x) = 2 := by
  refine le_antisymm ((flow G).arity x) (one_lt_card.mpr
    ⟨_, contains G x, _, ((flow G).uses _ _).mpr ⟨true, h, rfl⟩, ?_⟩)
  intro e
  have p := (flow G).distinct (a := (x, false)) (b := (x, true)) rfl e
  exact Bool.false_ne_true (Prod.mk.inj p).2

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
