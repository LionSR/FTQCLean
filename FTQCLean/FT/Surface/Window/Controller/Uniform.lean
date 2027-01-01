/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Offsets

/-!
# Static drivers for square patches and growth strips

Only the folded output uses a physical location after the
correction. Both orientations of a strip use the same buffer
parameter as the finished patch.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Timed.SpaceTime Timed.SpaceTime.Epoch
open Timed.Calendar (Wired supply signal)
open Initialization.Patch (Slots Controller)

namespace Feedback

variable {K r n k m : ℕ} {Ω : Type}

theorem linked_kind (m : ℕ) (x : Kind)
    (p : Ω → Finset (x.prepare m).Event) (l : Ω → (x.prepare m).Event → Stamp) :
    ∃ C, Linked (m + 1) (fun a => (Timed.Calendar.kindTime m x a).val)
      (signal p l) (Job.squareDraw m x p l) C := by
  have q : Nonempty (SurfaceQubit m) := ⟨.inl (0, 0)⟩
  cases x with
  | basis b =>
    obtain ⟨e⟩ := (square m).pack b (m + 1) q
    exact ⟨_, .plain (square m) b _ e ((square m).draw p l) _ (timing _) _
      ((square m).occurs p l)⟩
  | y =>
    change Ω → Finset (Fold.Event m) at p
    change Ω → Fold.Event m → Stamp at l
    obtain ⟨e⟩ := (square m).pack true (m + 1) q
    have eq : Job.squareDraw m .y p l = (fun ω =>
        ((square m).buffered true (m + 1) (Fold.input p l ω)).map
          (Fold.finish (signal p l ω ∘ Sum.inr))) := by
      funext ω
      have hx : Fold.after p l ω = signal p l ω ∘ Sum.inr := by
        funext a
        simp [Fold.after, signal]
      change ((square m).buffered true (m + 1) (Fold.input p l ω)).map
        (Fold.finish (Fold.after p l ω)) = _
      rw [hx]
    rw [eq]
    refine ⟨_, .y e (Fold.input p l) _ (timing _) (signal p l) ?_⟩
    intro ω a
    refine ((square m).occurs (restrict (Layout.left _ _) p)
      (fun z => l z ∘ Sum.inl) ω a).trans ?_
    simp [signal, Layout.left]

theorem linked_job {A B : Type} (j : Job K A B) (p : Ω → Finset (Job.circuit j).Event)
    (l : Ω → (Job.circuit j).Event → Stamp) :
    ∃ C, Linked (K + 2) (fun a => (Timed.Calendar.jobTime j a).val)
      (signal p l) (Job.perform j p l) C := by
  rcases j with ⟨_, x⟩ | ⟨_, i, t, _|_⟩
  · exact linked_kind _ (purpose x) p l
  · obtain ⟨e⟩ := (Job.wide i).pack t (K + 2) ⟨.inl (0, 0)⟩
    exact ⟨_, .plain (Job.wide i) t _ e ((Job.wide i).draw p l) _ (timing _) _
      ((Job.wide i).occurs p l)⟩
  obtain ⟨e⟩ := (Job.tall i).pack t (K + 2) ⟨.inl (0, 0)⟩
  exact ⟨_, .plain (Job.tall i) t _ e ((Job.tall i).draw p l) _ (timing _) _
      ((Job.tall i).occurs p l)⟩

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
