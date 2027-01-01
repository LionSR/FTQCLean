/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Recipe

/-!
# Charging a folded Y preparation

Every fixed set of output marks pulls back through a contact graph
with at most three sources per output and two destinations per source.
This includes input errors and faults in the S, S-dagger and CZ layer.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Register.Factory
open SurfaceUniversal SurfaceGrowth PatchRegister
open Memory.Extraction (Stamp)
open Bell (pa Mask)
open Relay.Ledger (restrict)

namespace Fold

variable {m : ℕ} {Ω : Type}

abbrev Event (m : ℕ) := (square m).Location ⊕ Site m

variable (path : Ω → Finset (Event m)) (labels : Ω → Event m → Stamp)

noncomputable def input (ω : Ω) :=
  (square m).draw (restrict (Layout.left _ _) path) (fun s => labels s ∘ Sum.inl) ω

noncomputable def after (ω : Ω) (i : Site m) : Stamp :=
  if Sum.inr i ∈ path ω then labels ω (.inr i) else 0

noncomputable def prepareY (m : ℕ) : Recipe (SurfaceQubit m) where
  Event := Event m
  run path labels ω :=
    ((square m).sample true (input path labels ω)).map (finish (after path labels ω))

noncomputable def error (ω : Ω) :=
  resulting (after path labels ω) ((square m).residual true (input path labels ω))

theorem budget {ρ : Event m → ℝ} {r : ℝ}
    (pos : ∀ i, 0 ≤ ρ i) (bound : ∀ i, ρ i ≤ physical r) (hr : 0 ≤ r) (hu : r ≤ 1) :
    Charges path ρ univ (fun ω => support (error path labels ω)) r := by
  let a (ω : Ω) := (square m).residual true (input path labels ω)
  let s (ω : Ω) := (support (a ω)).disjSum (restrict (Layout.right _ _) path ω)
  have h1 : r ^ 2 / 3 ≤ 1 := (fraction hr hu).trans hu
  have h0 : 0 ≤ r ^ 2 / 3 := by positivity
  have h : Charges path ρ univ s (r ^ 2 / 3) := by
    refine Charges.sum pos ?_ (Charges.direct _ _ (fun i => pos _) fun i =>
      (bound _).trans (rate_le h0 h1))
    exact (square m).charges true _ (fun s => labels s ∘ Sum.inl)
      (fun i => pos _) (fun i => bound _) h0 h1
  have sub (ω : Ω) : support (error path labels ω) ⊆ (contact m).reached s ω := by
    refine locality (a := a) (f := after path labels)
      (fun _ _ hp => inl_mem_disjSum.mpr hp) ?_ ω
    intro t i hi
    refine inr_mem_disjSum.mpr ((Relay.Ledger.mem_restrict _ _ _ _).mpr ?_)
    exact of_not_not (fun e => hi (ite_eq_right e))
  intro U
  refine h.transfer pos ((contact m).transfer s (S := univ) (fun _ => h0) hr hu
    (fun _ => le_rfl) sub ?_)
  exact Charges.direct _ _ (fun _ => hr) (fun _ => le_rfl) U

noncomputable def model (m : ℕ) : (prepareY m).Model where
  goal := Target.ket m .y
  error := error
  sound path labels ω :=
    ((square m).sampled true (input path labels ω)).map
      (fun u h => delivered (after path labels ω) u _ (chain h (displace _ (plus_phase m))))
  cost path labels := budget path labels

theorem capacity (m : ℕ) :
    Fintype.card (prepareY m).Event ≤ 85 * (Fintype.card (SurfaceQubit m) + 1) ^ 2 := by
  have h := (square m).capacity true
  change Fintype.card ((square m).Location) ≤ _ at h
  change Fintype.card (Event m) ≤ _
  rw [Fintype.card_sum]
  have h' : Fintype.card (Site m) ≤ Fintype.card (SurfaceQubit m) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  nlinarith

end Fold

end LatticeSurgery.Seam.Parallel.Initialization
