/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.PrepNative

/-!
# Wiring each physical preparation recipe

Use the same membership test on every event, including the last
folded layer. Patches of every size have their own event type.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Calendar

open Initialization (Block)
variable {Ω E : Type} {K r n k m : ℕ}

noncomputable def signal (p : Ω → Finset E) (l : Ω → E → Stamp) (ω : Ω) (e : E) := by
  letI := Classical.decEq E
  exact if e ∈ p ω then l ω e else 0

theorem drive_patch {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (G : Initialization.Patch P X Z) (b : Bool)
    (p : Ω → Finset (G.circuit b).Event) (l : Ω → (G.circuit b).Event → Stamp) (ω : Ω) :
    Drives (signal p l ω) ((G.circuit b).run p l ω) :=
  .basic G b (G.draw p l ω) _ (G.occurs p l ω)

theorem drive_y (p : Ω → Finset (Fold.Event m)) (l : Ω → Fold.Event m → Stamp) (ω : Ω) :
    Drives (signal p l ω) ((Fold.prepareY m).run p l ω) := by
  have hx : Fold.after p l ω = signal p l ω ∘ Sum.inr := by
    funext q
    simp [Fold.after, signal]
  change Drives _ (((square m).sample true (Fold.input p l ω)).map (Fold.finish (Fold.after p l ω)))
  rw [hx]
  apply Drives.folded
  intro e
  refine ((square m).occurs (restrict (Layout.left _ _) p) (fun s => l s ∘ Sum.inl) ω e).trans ?_
  simp [signal, Layout.left]

theorem drive_kind (m : ℕ) (x : Kind)
    (p : Ω → Finset (x.prepare m).Event) (l : Ω → (x.prepare m).Event → Stamp) (ω : Ω) :
    Drives (signal p l ω) ((x.prepare m).run p l ω) := by
  cases x with
  | basis b => exact drive_patch (square m) b p l ω
  | y => exact drive_y p l ω

theorem drive_job {A B : Type} (j : Job K A B)
    (p : Ω → Finset (Job.circuit j).Event)
    (l : Ω → (Job.circuit j).Event → Stamp) (ω : Ω) :
    Drives (signal p l ω) ((Job.circuit j).run p l ω) := by
  rcases j with ⟨a, x⟩|⟨b, i, t, _|_⟩
  · exact drive_kind (K + 1) (purpose x) p l ω
  · exact drive_patch (Job.wide i) t p l ω
  · exact drive_patch (Job.tall i) t p l ω

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
