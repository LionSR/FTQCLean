/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Wiring.Stored

/-!
# The exact standby output passed to the round

Every clocked pair in the wait is attached to the chosen child.
The stored right output is free for its unique load, even when
the child was a physical fallback.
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

open Relay.Tree (slot child)

variable {d t : ℕ}

namespace Standby

variable (P : Plant K r n k t (d + 1)) (c : Retry) (u : QRM15Point)
    (Q₀ : Parcel K r n k (t + duration K d))

noncomputable def held (h : Q₀.net.region ⊆ (P.sub c u).region) :
    Parcel K r n k (t + duration K d + Hold.delay u * span (K + 1)) where
  net := (fits P c u Q₀ h).join
  source := kept P c u
  release := arrival P c u
  label := Equiv.refl _
  free := by
    refine (fits P c u Q₀ h).release (Or.inl (reserve P c u (last u))) ?_
    rintro ⟨j, b⟩
    change ready (give P c u Q₀ j b) < ready (kept P c u)
    rw [when_ready, arrival]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right j.isLt (nonempty _)) _

theorem inside (h : Q₀.net.region ⊆ (P.sub c u).region) :
    (held P c u Q₀ h).net.region ⊆ P.area c (some u) :=
  Set.union_subset (h.trans (P.inside c u)) (P.store_area c u)

theorem earlier (h : Q₀.net.region ⊆ (P.sub c u).region) :
    Q₀.net.board ⊆ (held P c u Q₀ h).net.board := fun _ a => Or.inl a

theorem waiting (h : Q₀.net.region ⊆ (P.sub c u).region)
    (i : Fin (Hold.delay u)) (b : Bool) :
    (links P c u Q₀ h).contact (i, b) ∈ (held P c u Q₀ h).net.board :=
  Or.inr ⟨(i, b), rfl⟩

end Standby

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
