/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceWindowUniform
import FTQCLean.FT.SurfaceWindowService

/-!
# Placing the drivers on the common physical calendar

At each layer a single bank serves the scheduled drivers. At
the end of the last scan the stored answer is already available
for the physical correction in the next layer.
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

variable (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n)

theorem at_slot (j : Basis.Slot K r n k) :
    ∃ C, Linked (K + 2) (fun a => (Timed.Calendar.jobTime j a).val)
      (fun ω => supply path L ω j)
      (fun ω => source path (Timed.fuse L) x ω j) C := by
  rw [show (fun ω => supply path L ω j) =
    signal (Lots.sub Job.circuit (Route.fresh path) j)
      (Lots.marks Job.circuit (Route.freshMarks (Timed.fuse L)) j)
      from funext (fun ω => Timed.Calendar.connected path L ω j)]
  by_cases h : ∃ i, j = Basis.site i
  · obtain ⟨i, rfl⟩ := h
    obtain ⟨e⟩ := (square (K + 1)).pack false (K + 2) ⟨.inl (0, 0)⟩
    exact ⟨_, .input (Basis.value x i) e (fun ω => Basis.pulses path (Timed.fuse L) ω i)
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
    Driver (Job.circuit j).Event (K + 2) (fun ω => source path (Timed.fuse L) x ω j)

variable (C : Network path L x) (ω : Ω)
    (u : (sample path (Timed.fuse L) x ω).Tape)

noncomputable def controls : Batch K r n k := fun j =>
  (C j).program (fun a => (Timed.Calendar.jobTime j a).val) ω (u j)

noncomputable def cut (j : Basis.Slot K r n k) :=
  beginAt j + (Fintype.card (Job.Shape j) + 1) * 21

theorem on_time (j : Basis.Slot K r n k) :
    active j (cut j) := by
  have := (Epoch.ready j).1
  unfold Timed.Calendar.cost Timed.scan at this
  unfold active cut
  omega

noncomputable def deliver (j : Basis.Slot K r n k) :=
  (C j).output ω (u j) (load (bank (controls path L x C ω u) (cut j)) j)

theorem delivered (j : Basis.Slot K r n k)
    (h : Linked (K + 2) (fun a => (Timed.Calendar.jobTime j a).val)
      (fun ψ => supply path L ψ j)
      (fun ψ => source path (Timed.fuse L) x ψ j) (C j)) :
    let D := source path (Timed.fuse L) x ω j
    deliver path L x C ω u j = (D.weight (u j), D.value (u j)) := by
  let t := (Fintype.card (Job.Shape j) + 1) * 21
  have eq : t - 1 + 1 = t := by unfold t; omega
  have ht : t - 1 < Timed.Calendar.cost j := by
    unfold t Timed.Calendar.cost Timed.scan
    omega
  have w := serves (controls path L x C ω u) j _ ht
  rw [Nat.add_assoc, eq] at w
  unfold deliver cut
  rw [w]
  exact h.correct ω (u j)

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
