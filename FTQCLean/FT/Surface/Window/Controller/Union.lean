/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Pool

/-!
# Physical witnesses for a simultaneous sliding comparison

Products use disjoint job addresses, even under correlated faults.
The overflow bound charges every reserved job, before any classical
or quantum branch is selected.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Sweep.Latency.Concurrent.Live (q)
open _root_.LatticeSurgery.Seam.Parallel.Register (cost)

variable {K : ℕ} {Ω A B : Type} [Fintype A] [Fintype B]
    (path : Ω → Finset (Route.Space K A B)) (L : Ω → Route.Space K A B → Stamp)

variable {ρ : Route.Space K A B → ℝ} {r : ℝ} (pos : ∀ i, 0 ≤ ρ i)
    (bound : ∀ i, ρ i ≤ Buffer.limit r) (hr : 0 ≤ r) (hu : r ≤ 1)

include pos bound hr hu

theorem local_paid (j : Job K A B) :
    (localTest path L j).Paid (K + 2) (Lots.sub Job.circuit (Route.fresh path) j)
      (fun i => ρ (.inr ⟨j, i⟩)) r :=
  (Job.buffered j).paid _ _ (fun _ => pos _) (fun _ => bound _) hr hu

theorem comparison_paid : Charges path ρ univ (pool path L).path r :=
  Charges.sum pos (Charges.direct _ _ (fun _ => pos _)
    (fun _ => (bound _).trans (Buffer.limit_le hr hu)))
    (Charges.parallel (fun j => (localTest path L j).path) (fun _ => pos _)
      (fun j => (local_paid path L pos bound hr hu j).images))

theorem overflow_paid : Witnessed path ρ univ (pool path L).fails
    (Fintype.card (Job K A B) * cost q (K + 2)) := by
  have hs (j : Job K A B) : Witnessed (Route.fresh path) (ρ ∘ Sum.inr) univ
      (localTest path L j).fails (cost q (K + 2)) :=
    (Relay.Ledger.lift (path := Route.fresh path) (ρ := ρ ∘ Sum.inr) (.sigmaMk j)
      (local_paid path L pos bound hr hu j).failure).mono
      (subset_univ _) (fun _ h => h) le_rfl
  have h := Witnessed.biUnion (fun i => pos (Sum.inr i)) univ fun j _ => hs j
  have h' := Relay.Ledger.lift (path := path) (ρ := ρ) (Layout.right _ _)
    (h.mono (subset_univ _)
    (fun _ e => e) le_rfl)
  refine h'.mono (subset_univ _) ?_ (by simp)
  rintro ω ⟨j, hj⟩
  exact ⟨j, mem_univ _, hj⟩

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
