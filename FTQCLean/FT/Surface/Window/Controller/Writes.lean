/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Bank

/-!
# Updating the shared bank in place

Within one layer the active jobs may run in any order. Each
reads and updates its own fixed addresses. When an address is
reused the new job starts from its prescribed initial state,
regardless of the last contents of the retired job.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

namespace Buffered

open Timed.SpaceTime Timed.SpaceTime.Epoch
open Initialization.Patch (Slots)

namespace Feedback

variable {K r n k : ℕ}

abbrev Slice (j : Basis.Slot K r n k) := Job.Shape j → Slots (K + 2)

abbrev Batch (K r n k : ℕ) :=
  ∀ j : Basis.Slot K r n k, Initialization.Patch.Controller (Job.Shape j) (K + 2)

variable (d : Batch K r n k)

noncomputable def update (t : ℕ) (j : Basis.Slot K r n k) (s : Slice j) :=
  (d j).next (t - beginAt j) (if t = beginAt j then (d j).start else s)

open scoped Classical in
noncomputable def visit (t : ℕ) (a : Storage K r n) (j : Basis.Slot K r n k) :=
  if active j t then store a j (update d t j (load a j)) else a

theorem untouched (a : Storage K r n) {t : ℕ} {j : Basis.Slot K r n k}
    (hj : active j t) (l : List (Basis.Slot K r n k)) (h : j ∉ l) :
    load (l.foldl (visit d t) a) j = load a j := by
  induction l generalizing a with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2, visit]
    split
    · next hi => exact unchanged a hi hj (Ne.symm h.1) _
    rfl

theorem sweep (a : Storage K r n) {t : ℕ} {j : Basis.Slot K r n k}
    (hj : active j t) (l : List (Basis.Slot K r n k)) (nd : l.Nodup) (h : j ∈ l) :
    load (l.foldl (visit d t) a) j = update d t j (load a j) := by
  induction l generalizing a with
  | nil => contradiction
  | cons i l ih =>
    obtain ⟨nm, tail⟩ := List.nodup_cons.mp nd
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | m
    · rw [untouched _ _ hj _ nm, visit, ite_eq_left hj, read_back _ hj]
    rw [ih _ tail m, visit]
    split
    · next hi => rw [unchanged _ hi hj (fun e => nm (e.symm ▸ m))]
    rfl

noncomputable def bank : ℕ → Storage K r n
  | 0 => 0
  | t + 1 => univ.toList.foldl (visit d t) (bank t)

theorem write {t : ℕ} {j : Basis.Slot K r n k} (h : active j t) :
    load (bank d (t + 1)) j = update d t j (load (bank d t) j) :=
  sweep d (bank d t) h _ (nodup_toList _) (by simp)

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
