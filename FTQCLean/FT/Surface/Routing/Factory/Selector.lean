/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Load

/-!
# Selecting the live output of the actual three-way retry

Keep all three physical retry regions. The first success gives
one unconsumed target. On three rejections the auxiliary zero
from the setup anchor is used instead, with no new sample.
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

namespace Bench

def pick (ok : Retry → Bool) : Option Retry :=
  if ok 0 then some 0 else if ok 1 then some 1 else if ok 2 then some 2 else none

theorem selection {m : ℕ} (z : Relay.Packet m) (s : Retry → Option (Relay.Packet m)) :
    Prepared.first z s =
      match pick (fun i => (s i).isSome) with
      | some c => (s c).getD z
      | none => z := by
  cases h : s 0 with
  | some p => simp [Prepared.first, pick, h]
  | none =>
    cases g : s 1 with
    | some p => simp [Prepared.first, pick, h, g]
    | none => cases l : s 2 <;> simp [Prepared.first, pick, h, g, l]

theorem chosen (ok : Retry → Bool) {c : Retry} (h : pick ok = some c) : ok c := by
  unfold pick at h
  split at h
  · cases h
    assumption
  split at h
  · cases h
    assumption
  split at h
  · cases h
    assumption
  contradiction

variable (P : Plant K r n k t (d + 1))
    (F : ∀ c, Stored P c) (a : Retry → Fin 1146 → Step 6)

noncomputable def bank : Pool K r n k Retry (fun _ => t + duration K (d + 1)) P.attempt where
  make c := result P c (F c) (a c)
  inside c := inside P c (F c) (a c)
  disjoint := P.retries

theorem unused : (bank P F a).all.free (fallback P) :=
  Network.available (bank P F a).apart (i := 0) (backup P (a 0) (F 0))

noncomputable def select : Option Retry → Parcel K r n k (t + duration K (d + 1))
  | some c =>
    let B := bank P F a
    ⟨B.all, (B.make c).source, (B.make c).label, (B.make c).release, B.free c⟩
  | none =>
    ⟨(bank P F a).all, fallback P, Equiv.refl _, fallback_time P, unused P F a⟩

theorem unchanged (x : Option Retry) : (select P F a x).net = (bank P F a).all := by
  cases x <;> rfl

noncomputable def issue (ok : Retry → Bool) : Outlet P where
  parcel := select P F a (pick ok)
  inside := by rw [unchanged]; exact (bank P F a).bounded P.within_plant

theorem retained (ok : Retry → Bool) (c : Retry) :
    (result P c (F c) (a c)).net.board ⊆ (issue P F a ok).parcel.net.board := by
  change _ ⊆ (select P F a (pick ok)).net.board
  rw [unchanged]
  exact fun _ h => Set.mem_iUnion.mpr ⟨c, h⟩

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
