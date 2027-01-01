/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Contacts
import FTQCLean.FT.Surface.Routing.Operations.Jobs
import FTQCLean.FT.Surface.Routing.Operations.RowEnds
import FTQCLean.FT.Surface.Routing.Operations.GrowthSupply

/-!
# The global reservation blocks

Partition the original ledger by register or factory port,
raw seed, and preparation job. Internal wiring stays in its
own region and keeps every original elementary timestamp.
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

abbrev UnitId (K r n k : ℕ) :=
  PatchWire.Port K r n k ⊕ Seeds r k ⊕ Basis.Slot K r n k

def rowPin (a : PatchWire.Port K r n k) : Pin (Local K) ↪ Leg K r n k :=
  pins ((Layout.fix a).trans (Layout.left _ _))

def seedPin (n : ℕ) (b : Seeds r k) : Pin (Seed.Sites K) ↪ Leg K r n k :=
  pins (((Layout.fix b).trans (Layout.left _ _)).trans (Layout.right _ _))

def jobPin (j : Basis.Slot K r n k) : Pin (Job.circuit j).Event ↪ Leg K r n k :=
  pins ⟨fun x => .inr (.inr ⟨j, x⟩), fun _ _ h => eq_of_heq
    (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj h))).2⟩

def tag : Leg K r n k → UnitId K r n k
  | (.inl (a, _), _) => .inl a
  | (.inr (.inl (b, _)), _) => .inr (.inl b)
  | (.inr (.inr ⟨j, _⟩), _) => .inr (.inr j)

variable (mode : PatchWire.Port K r n k → Bool)

noncomputable def sectionAt : UnitId K r n k → Part (Leg K r n k)
  | .inl a => ⟨_, rowPin a, Row.edges K (mode a)⟩
  | .inr (.inl b) => ⟨_, seedPin n b, Growing.edges K⟩
  | .inr (.inr j) => ⟨_, jobPin j, Preparation.edges j⟩

theorem tag_eq (i : UnitId K r n k) (x : (sectionAt mode i).Port) :
    tag ((sectionAt mode i).atPort x) = i := by
  rcases i with _|_|_ <;> rfl

theorem separate : Part.separate (sectionAt mode) := by
  intro i j a b e
  exact (tag_eq mode i a).symm.trans ((congrArg tag e).trans (tag_eq mode j b))

noncomputable def base := Part.parallel (sectionAt mode) (separate mode)

theorem timed : (base mode).timed instant := by
  apply Part.timed
  rintro (a|⟨j, u⟩|s)
  · exact (Row.timed K (mode a)).shift (Epoch.begins a) fun x => Epoch.port_time a x.1
  · exact (Growing.timed K).shift (launch K j) fun x => Epoch.seed_time n j u x.1
  exact (Preparation.timed s).shift (Epoch.beginAt s) fun x => Epoch.job_time s x.1

end Global

end Wiring

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
