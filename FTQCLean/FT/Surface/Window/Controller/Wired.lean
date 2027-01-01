/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Native

/-!
# One native assignment per reserved preparation

The same fixed physical event supplies the mark and the timing of a
job. This includes the folded output layer and the bit-dependent
data pulse. Every job uses exactly the final distance as lookahead.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Initialization (Block)
open Timed (scan fuse)
open Timed.Calendar (extraBeat signal supply)

variable {Ω A B : Type} {K r n k : ℕ}

theorem drive_y (m : ℕ) (size : Fintype.card (SurfaceQubit m) + 1 ≤ 3 * (m + 1) ^ 2)
    (p : Ω → Finset (Fold.Event m)) (l : Ω → Fold.Event m → Stamp)
    (ω : Ω) :
    Installed (m + 1) (scan (Fintype.card (SurfaceQubit m)) + 1) (signal p l ω)
      (((square m).buffered true (m + 1) (Fold.input p l ω)).map
        (Fold.finish (Fold.after p l ω))) := by
  have hx : Fold.after p l ω = signal p l ω ∘ Sum.inr := by
    funext q
    simp [Fold.after, signal]
  rw [hx]
  refine Installed.folded _ _ ?_ ((square m).streaming true _ size)
  intro e
  refine ((square m).occurs (restrict (Layout.left _ _) p) (fun s => l s ∘ Sum.inl) ω e).trans ?_
  simp [signal, Layout.left]

theorem drive_kind (m : ℕ) (x : Kind)
    (size : Fintype.card (SurfaceQubit m) + 1 ≤ 3 * (m + 1) ^ 2)
    (p : Ω → Finset (x.prepare m).Event) (l : Ω → (x.prepare m).Event → Stamp) (ω : Ω) :
    Installed (m + 1) (scan (Fintype.card (SurfaceQubit m)) + extraBeat x) (signal p l ω)
      ((Kind.supply m (b := m + 1) (by omega) size x).run p l ω) := by
  rcases x with (_|_)|_
  · exact .basic (square m) false _ _ _ ((square m).occurs p l ω)
      ((square m).streaming _ _ size)
  · exact .basic (square m) true _ _ _ ((square m).occurs p l ω)
      ((square m).streaming _ _ size)
  exact drive_y _ size p l ω

theorem drive_job (j : Job K A B)
    (p : Ω → Finset (Job.circuit j).Event)
    (l : Ω → (Job.circuit j).Event → Stamp) (ω : Ω) :
    Installed (K + 2) (Timed.Calendar.cost j) (signal p l ω) ((Job.buffered j).run p l ω) := by
  rcases j with ⟨a, x⟩|⟨b, i, t, _|_⟩
  · exact drive_kind (K + 1) (purpose x) (Job.area le_rfl le_rfl) p l ω
  · rw [Timed.Calendar.cost, Timed.Calendar.extra, add_zero]
    exact .basic (Job.wide i) t (K + 2) ((Job.wide i).draw p l ω) (signal p l ω)
      ((Job.wide i).occurs p l ω) ((Job.wide i).streaming t _ (Job.area (by omega) (by omega)))
  · rw [Timed.Calendar.cost, Timed.Calendar.extra, add_zero]
    exact .basic (Job.tall i) t (K + 2) ((Job.tall i).draw p l ω) (signal p l ω)
      ((Job.tall i).occurs p l ω) ((Job.tall i).streaming t _ (Job.area (by omega) (by omega)))

theorem supplied (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n) (ω : Ω) (j : Basis.Slot K r n k) :
    Installed (K + 2) (Timed.Calendar.cost j) (supply path L ω j)
      (source path (fuse L) x ω j) := by
  rw [Timed.Calendar.connected]
  by_cases h : ∃ i, j = Basis.site i
  · obtain ⟨i, rfl⟩ := h
    rw [Timed.Calendar.cost, show Timed.Calendar.extra (Basis.site i) = 0 from rfl, add_zero]
    exact .data (Basis.pulses path (fuse L) ω i) (Basis.value x i) _
      ((square (K + 1)).occurs _ _ ω)
      ((square (K + 1)).streaming false _ (Job.area le_rfl le_rfl))
  unfold source
  erw [Basis.original (D := fun t => Draw (Block (Job.Shape t))) _ _ j h]
  rw [regular, Job.perform_eq]
  exact drive_job j (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks (fuse L)) j) ω

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
