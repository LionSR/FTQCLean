/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Initial

/-!
# The physical register driven by a bank of T factories

Each index uses the same row embedding and simultaneous controller
as the timed output law. The proof covers every instruction
sequence. Unused suffixes may be assigned padding.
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

namespace Chip

def due (K r : ℕ) (j : Fin (8 * k)) := boundary K r j + span (K + 1)

abbrev Roots (K r n k : ℕ) :=
  Pool K r n k (Fin (8 * k)) (due K r) (factory K r n)

def row (K r n : ℕ) (j : Fin (8 * k)) : Fin (n / 2 + 2) ↪ Port K r n k :=
  ((Layout.fix j).trans (reserve K r n k)).trans (Layout.left _ _)

variable (F : Roots K r n k) (fit : Fits n) (hk : 0 < k) (a : Fin (8 * k) → Step (n + 1))

def rack (j : Fin (8 * k)) : Rack K r n k (n / 2) (cut K (start K r) (8 * k) j) where
  port := row K r n j
  begins := Epoch.step K r n j
  packet := (F.make j).source
  packetLabel := (F.make j).label
  release := (F.make j).release
  fresh i := Parcel.outside ((private_bank K r n j).mono_left (F.inside j))
    (a := row K r n j i) rfl

def pipeline : Pipeline K r n k (n + 1) (n / 2) (start K r) (8 * k) where
  size := fit
  input := initial K r n hk
  rack := rack F
  step := a

theorem proper : (pipeline F fit hk a).FitsIn F.all (own K r n k) where
  fresh := F.apart_from (private_bank K r n)
  input _ := Or.inl rfl
  wires _ _ := rfl
  supplies j := Or.inr (F.free j)

noncomputable def network := (Pipeline.fits (proper F fit hk a)).join

theorem attached (j : Fin (8 * k)) (i : Fin (n + 1)) :
    (pipeline F fit hk a).route.contact (j, i) ∈ (network F fit hk a).board :=
  Or.inr ⟨(j, i), rfl⟩

theorem included (j : Fin (8 * k)) :
    (F.make j).net.board ⊆ (network F fit hk a).board :=
  fun _ h => Or.inl (Set.mem_iUnion.mpr ⟨j, h⟩)

end Chip

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
