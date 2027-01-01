/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Budget

/-!
# A single stochastic charge through preparation and delivery

The witness uses only the original set of physical faults. It covers
every positive-weight preparation tape, every factory tape and every
register history. No estimate conditions on any of those tapes.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet PortIndex RowIndex Roots)
open Relay (Seeds)
open Route (origins history comparison)
open Sweep.Latency.Concurrent (supplyCost supplyCost_nonneg)
open Sweep.Latency.Concurrent.Live (q small)
open Route (Channel)
open Route (mixed labels)
open Scanned.Wiring (original)
open Sweep.Latency.Concurrent

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

theorem seeds_bound :
    Witnessed (mixed path L) (fun _ => Live.rate) univ (BadSeeds path L)
      (((8 * k : ℕ) : ℝ) * supplyCost q K r) := by
  let : Fintype (PortIndex K r n k) := inferInstance
  let : Fintype (Seeds r k) := inferInstance
  let : Fintype (Channel (PortIndex K r n k)) := inferInstance
  apply Scanned.Wiring.lift_original
  let D := original (mixed path L)
  let M := comparison path L
  have w := Witnessed.biUnion (path := D) (ρ := fun _ => Live.rate)
    (fun _ => Live.rate_pos.le) univ fun j : Fin (8 * k) => fun _ =>
      Relay.Tree.witnessed (r := r) D M (fun _ => Live.rate_pos.le) (fun _ => le_rfl) (Layout.fix j)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at w
  refine w.mono (subset_univ _) (fun ω h => ?_) le_rfl
  obtain ⟨j, hj⟩ := h
  refine ⟨j, mem_univ _, ?_⟩
  have e : Route.test path L ω = Relay.Ledger.factoryLeaf D M ω :=
    funext (Scanned.Wiring.leaf_eq (mixed path L) (labels path L) ω)
  rw [e] at hj
  exact hj

theorem joint_bound :
    Witnessed (mixed path L) (fun _ => Live.rate) univ (Bad path L) (budget K r n k) := by
  have w := Scanned.Wiring.rows_bound (mixed path L) (labels path L) (Route.admitted path L)
    (ρ := fun _ => Live.rate) (fun _ => Live.rate_pos.le) (fun _ => le_rfl)
  exact (w.or (fun _ => Live.rate_pos.le) (seeds_bound path L)).mono (subset_univ _)
    (fun _ h => h) (charged K r n k)

theorem witnessed {ρ : Location K r n k → ℝ} (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ rate) :
    Witnessed path ρ univ (Bad path L) (budget K r n k) := by
  rw [rate_eq] at bound
  exact Route.transfer path L (r := Live.rate) pos bound Live.rate_pos.le effective_le
    (joint_bound path L)

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
