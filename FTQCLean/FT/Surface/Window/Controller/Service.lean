/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Writes

/-!
# From first use to retirement

An entire history of in-place updates simulates each local
program on its active interval. The result holds for arbitrary
private outcomes, including jobs in unused alternatives.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

namespace Buffered

open Timed.SpaceTime Timed.SpaceTime.Epoch
open Initialization.Patch (Slots)

namespace Feedback

variable {K r n k : ℕ}

theorem serves (d : Batch K r n k) (j : Basis.Slot K r n k) (i : ℕ)
    (hi : i < Timed.Calendar.cost j) :
    load (bank d (beginAt j + i + 1)) j = (d j).run (i + 1) := by
  have h (u : ℕ) (hu : u < Timed.Calendar.cost j) : active j (beginAt j + u) := by
    have := (Epoch.ready j).1
    unfold active
    omega
  induction i with
  | zero =>
    rw [write d (h _ hi), update]
    simp [Initialization.Patch.Controller.run]
  | succ i ih =>
    rw [write d (h _ hi), update, Nat.add_sub_cancel_left, ite_eq_right (by omega),
      ← Nat.add_assoc, ih (by omega)]
    rfl

structure Shared (K r n k : ℕ) (T : ℝ) : Prop where
  size : (bits K r (Timed.Pad.width n) : ℝ) ≤ (12 * T + 28) * ((n + 1) * unitSpace T)
  in_place : ∀ (d : Batch K r (Timed.Pad.width n) k) j i, i < Timed.Calendar.cost j →
    load (bank d (beginAt j + i + 1)) j = (d j).run (i + 1)
  states : Fintype.card (Storage K r (Timed.Pad.width n)) = 2 ^ bits K r (Timed.Pad.width n)
  shape : ∀ j : Basis.Slot K r (Timed.Pad.width n) k, Nonempty (Job.Shape j)
  ready : ∀ t (x : ∀ j : Basis.Slot K r (Timed.Pad.width n) k,
      Job.Shape j → Slots (K + 2)), ∃ a : Storage K r (Timed.Pad.width n),
        ∀ j, active j t → load a j = x j
  same : ∀ (a : Storage K r (Timed.Pad.width n))
    {j : Basis.Slot K r (Timed.Pad.width n) k} {t}, active j t →
      ∀ x, load (store a j x) j = x
  other : ∀ (a : Storage K r (Timed.Pad.width n))
    {j l : Basis.Slot K r (Timed.Pad.width n) k} {t}, active j t → active l t →
      j ≠ l → ∀ x, load (store a j x) l = load a l

theorem shared {T : ℝ} (h : Resources K r n k T) : Shared K r n k T where
  size := bound h
  in_place := serves
  states := capacity _ _ _
  shape := nonempty
  ready := snapshot
  same := read_back
  other := unchanged

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
