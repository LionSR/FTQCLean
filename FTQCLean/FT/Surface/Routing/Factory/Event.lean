/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Children

/-!
# Matching the precise load slot on every branch

The chronological instruction list has no repeated child tags.
Each child reaches its load at the end of the last standby step.
The following slot exists and can therefore receive the result.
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

noncomputable def event (j : Fin 1146) : Timing.Slot :=
  Timing.schedule[j.val]'(Timing.length.symm ▸ j.isLt)

theorem index_event (j : Fin 1146) : Calendar.index (event j).1 = j := by
  let i := j.cast Calendar.length.symm
  have h : (event j).1 = Calendar.slots i := by
    change (Timing.schedule[j.val]'_).1 = (Timing.schedule.map Prod.fst)[i.val]
    rw [List.getElem_map]
    rfl
  rw [h, Calendar.index, Equiv.symm_apply_apply]
  rfl

theorem event_mem (j : Fin 1146) : event j ∈ Timing.schedule := List.getElem_mem _

private theorem single {x y : Timing.Slot} (a : x ∈ Timing.schedule)
    (b : y ∈ Timing.schedule) {u : QRM15Point} (hx : x.2 = some u) (hy : y.2 = some u) :
    x = y := by
  have h : (Timing.schedule.filterMap Prod.snd).Nodup := by
    rw [Timing.children, List.nodup_reverse]
    exact Finset.nodup_toList _
  let R (x y : Timing.Slot) := ∀ v, x.2 = some v → y.2 = some v → x = y
  have w := List.pairwise_filterMap.mp h
  have r : Timing.schedule.Pairwise R :=
    w.imp fun {x y} e v g l => (e v g v l rfl).elim
  have s : Timing.schedule.Pairwise (fun x y => R y x) :=
    r.imp fun {_ _} e v g l => (e v l g).symm
  exact (List.Pairwise.forall_of_forall_of_flip (fun _ _ _ _ _ => rfl) r s a b) u hx hy

noncomputable def loadIndex (u : QRM15Point) := Calendar.index (Timing.loadPort u)

theorem loaded (u : QRM15Point) : event (loadIndex u) = (Timing.loadPort u, some u) := by
  obtain ⟨l, r, e, _⟩ := Timing.release_at u
  have h : (Timing.loadPort u, some u) ∈ Timing.schedule := by rw [e]; simp
  exact List.inj_on_of_nodup_map Timing.nodup (event_mem _) h
    (Calendar.index_unique (index_event _))

theorem unique_load {j : Fin 1146} {u : QRM15Point} (h : (event j).2 = some u) :
    j = loadIndex u := by
  have e := single (event_mem j) (event_mem (loadIndex u)) h (by rw [loaded])
  exact (index_event j).symm.trans ((congrArg (fun x => Calendar.index x.1) e).trans
    (index_event _))

theorem after_load (u : QRM15Point) : (loadIndex u).val + 1 < 1146 :=
  (Calendar.release u).trans_lt (lt_of_le_of_lt (Hold.delay_bounds u).2 (by decide))

theorem synchronized (K d t : ℕ) {j : Fin 1146} {u : QRM15Point} (h : (event j).2 = some u) :
    deadline K d t u = cut K (t + duration K d) 1146 j + span (K + 1) := by
  rw [unique_load h, deadline, ← Calendar.release, Nat.succ_mul, ← add_assoc]
  rfl

end Bench

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
