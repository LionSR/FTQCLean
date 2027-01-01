/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Installed
import FTQCLean.FT.Surface.Trellis.Controller.Source
import FTQCLean.FT.Surface.Timed.Clock.Supplied

/-!
# One static decoder for each reservation

The two streams are wired to the gate indices of the reservation.
The data sources, folded jobs and both geometries of growth strips
are included, before any adaptive branch selection.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Initialization (Block)
open Timed.Calendar (signal supply)
open Buffered.Feedback (timing)

variable {K r n k : ℕ} {Ω : Type}

theorem linked_kind (m : ℕ) (x : Kind)
    (p : Ω → Finset (x.prepare m).Event) (l : Ω → (x.prepare m).Event → Stamp) :
    ∃ C, Linked (fun a => (Timed.Calendar.kindTime m x a).val)
      (signal p l) (Job.onlineSquare m x p l) C := by
  cases x with
  | basis b =>
    exact ⟨_, .plain (square m) b ((square m).draw p l) _ (timing _) _
      ((square m).occurs p l)⟩
  | y =>
    change Ω → Finset (Fold.Event m) at p
    change Ω → Fold.Event m → Stamp at l
    have eq : Job.onlineSquare m .y p l = (fun ω =>
        ((square m).onlineDraw true (Fold.input p l ω)).map
          (Fold.finish (signal p l ω ∘ Sum.inr))) := by
      funext ω
      have hx : Fold.after p l ω = signal p l ω ∘ Sum.inr := by
        funext a
        simp [Fold.after, signal]
      change ((square m).onlineDraw true (Fold.input p l ω)).map
        (Fold.finish (Fold.after p l ω)) = _
      rw [hx]
    rw [eq]
    refine ⟨_, .y (Fold.input p l) _ (timing _) (signal p l) ?_⟩
    intro ω a
    refine ((square m).occurs (restrict (Layout.left _ _) p)
      (fun z => l z ∘ Sum.inl) ω a).trans ?_
    simp [signal, Layout.left]

theorem linked_job {A B : Type} (j : Job K A B) (p : Ω → Finset (Job.circuit j).Event)
    (l : Ω → (Job.circuit j).Event → Stamp) :
    ∃ C, Linked (fun a => (Timed.Calendar.jobTime j a).val)
      (signal p l) (Job.onlineJob j p l) C := by
  rcases j with ⟨_, x⟩ | ⟨_, i, t, _|_⟩
  · exact linked_kind _ (purpose x) p l
  · exact ⟨_, .plain (Job.wide i) t ((Job.wide i).draw p l) _ (timing _) _
      ((Job.wide i).occurs p l)⟩
  exact ⟨_, .plain (Job.tall i) t ((Job.tall i).draw p l) _ (timing _) _
      ((Job.tall i).occurs p l)⟩

variable (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n)

theorem at_slot (j : Basis.Slot K r n k) :
    ∃ C, Linked (fun a => (Timed.Calendar.jobTime j a).val)
      (fun ω => supply path L ω j)
      (fun ω => source path (Timed.fuse L) x ω j) C := by
  rw [show (fun ω => supply path L ω j) =
    signal (Lots.sub Job.circuit (Route.fresh path) j)
      (Lots.marks Job.circuit (Route.freshMarks (Timed.fuse L)) j)
      from funext (fun ω => Timed.Calendar.connected path L ω j)]
  by_cases h : ∃ i, j = Basis.site i
  · obtain ⟨i, rfl⟩ := h
    exact ⟨_, .input (Basis.value x i) (fun ω => Basis.pulses path (Timed.fuse L) ω i)
      _ (timing _) _ (fun ω => (square (K + 1)).occurs _ _ ω)⟩
  have eq : (fun ω => source path (Timed.fuse L) x ω j) =
      fun ω => regular path (Timed.fuse L) ω j := by
    funext ω
    unfold source
    exact Basis.original (D := fun t => Draw (Block (Job.Shape t))) _ _ j h
  rw [eq]
  exact linked_job j _ _

abbrev Network :=
  ∀ j : Basis.Slot K r n k,
    Driver (Job.circuit j).Event (fun ω => source path (Timed.fuse L) x ω j)

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
