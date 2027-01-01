/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Factory.Model

/-!
# A physical fault at the actual destructive detector

Use the same slot and corner before the branch is chosen. Its X
mark flips precisely one raw bit, on every private tape. A T load
installs the packet at this instant, with the partner still live.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (RowIndex Packet PortIndex)
open Bell (MemTape)
open Route (marks corner)
open Calendar (instant idOf)

namespace Detected

variable {K r n k : ℕ}

def slot (K r n : ℕ) (j : Fin (8 * k)) : PortIndex K r n k :=
  .inl (reserve K r n k (j, Fin.succ 0))

def point (K : ℕ) : Local K := .inr (.inr (.inl (corner K), .feedback))

def key (K r n : ℕ) (j : Fin (8 * k)) : Calendar.Key K r n k :=
  .inl (slot K r n j, point K)

noncomputable def path (K r n : ℕ) (j : Fin (8 * k)) :=
  Bell.LastPulse.path (idOf (key K r n j))

theorem last (K r n : ℕ) (hk : 0 < k) (j : Fin (8 * k)) :
    instant hk (key K r n j) + 1 = boundary K r (j.val + 1) := by
  rw [contiguous, key, point, Calendar.detector_time, slot, Calendar.row_begins]

open scoped Classical in
theorem label (K r n : ℕ) (j : Fin (8 * k)) (e : Local K) :
    strike (path K r n j) marks true (slot K r n j) e =
      if e = point K then Memory.Extraction.xStamp else 0 := by
  rw [strike, path, Bell.LastPulse.path, ite_eq_left rfl]
  refine if_congr ?_ rfl rfl
  rw [mem_singleton]
  change address (slot K r n j, e) = address (slot K r n j, point K) ↔ _
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and]

variable (v : Stock K r n k) (j : Fin (8 * k))

noncomputable def lines := bank (path K r n j) (fuse marks) true v j

theorem hit (q : SurfaceQubit (K + 1)) :
    (lines v j (Fin.succ 0)).station.base.feedback.1 (.inl q) =
      if q = corner K then 1 else 0 := by
  have h := (assigned (path K r n j) marks true v (slot K r n j)).terminal
  change (Route.port (path K r n j) (fuse marks) true v (slot K r n j)).station.base.feedback.1
    (.inl q) = _
  rw [h, Bell.packet]
  simp only [label, point, Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq, and_true]
  split_ifs <;> rfl

theorem flip (y : PatchWord (K + 1)) :
    word y (lines v j (Fin.succ 0)).station.base.feedback =
      y + Pi.single (corner K) 1 := by
  funext q
  change y q + (lines v j (Fin.succ 0)).station.base.feedback.1 (.inl q) =
    y q + (Pi.single (corner K) 1 : PatchWord (K + 1)) q
  rw [hit, Pi.single_apply]

end Detected

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
