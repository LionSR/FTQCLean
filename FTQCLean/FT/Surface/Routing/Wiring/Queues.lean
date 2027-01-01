/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Prefix

/-!
# Prefix stability for waiting packets and parallel regions

The first memory step needs the child's actual delivery. Every
subsequent step takes its own preceding feedback. The whole queue
uses a fixed physical address and frame at its output time.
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

variable {b p w t d : ℕ} {I : Type}

theorem Pool.seen {atTime : I → ℕ} {Z : I → Region K r n k}
    (F G : Pool K r n k I atTime Z)
    (p : ∀ i, Seen b (F.make i).net.board (G.make i).net.board) :
    Seen b F.all.board G.all.board :=
  Seen.parallel (G := fun i => (F.make i).net.board) (H := fun i => (G.make i).net.board) p

namespace Standby

variable (P : Plant K r n k t (d + 1)) (c : Retry) (u : QRM15Point)
    (A B : Parcel K r n k (t + duration K d)) (e : Parcel.Same b A B)
    (h : A.net.region ⊆ (P.sub c u).region) (g : B.net.region ⊆ (P.sub c u).region)

include e

theorem same (i : Fin (Hold.delay u)) (s : Bool)
    (a : cut K (t + duration K d) (Hold.delay u) i ≤ b) :
    (links P c u A h).contact (i, s) = (links P c u B g).contact (i, s) := by
  have f := e.result ((Nat.le_add_right _ _).trans a)
  refine Cable.same ?_ rfl rfl ?_
  · change give P c u A i s = give P c u B i s
    rcases i with ⟨_|j, l⟩
    · cases s
      · rfl
      exact f.1
    rfl
  change label u A i s = label u B i s
  rw [label, label, f.2]

theorem seen : Seen b (links P c u A h).board (links P c u B g).board :=
  Seen.contacts _ _ (fun j => cut K (t + duration K d) (Hold.delay u) j.1)
    (fun j => start P c u j.1) (fun j => start P c u j.1)
    (fun j => same P c u A B e h g j.1 j.2)

theorem kept_same : Parcel.Same b (held P c u A h) (held P c u B g) :=
  ⟨e.seen.union (seen P c u A B e h g), fun _ => ⟨rfl, rfl⟩⟩

end Standby

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
