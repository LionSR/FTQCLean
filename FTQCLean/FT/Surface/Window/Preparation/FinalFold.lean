/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.FinalSupport
import FTQCLean.FT.Surface.Window.Preparation.Folded

/-!
# A single transfer past the folded layer

The comparison replaces the square but keeps the actual closing
pulse faults. Each source reaches at most two qubits. At most three
sources reach any given output, even on a diagonal wire.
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

theorem comparison_charge (b : ℕ) (path : Ω → Finset (Event m)) (M : Ω → Event m → Stamp)
    {ρ : Event m → ℝ} {r : ℝ} (pos : ∀ i, 0 ≤ ρ i)
    (bound : ∀ i, ρ i ≤ physical r) (hr : 0 ≤ r) (hu : r ≤ 1) :
    let a := test b path M
    Charges path ρ univ (fun ω => support (error a.path a.mark ω)) r := by
  intro a
  let d := (square m).test true b (restrict (Layout.left _ _) path) (fun w => M w ∘ Sum.inl)
  let x (ω : Ω) := (square m).residual true ((square m).draw d.path d.mark ω)
  let s (ω : Ω) := (support (x ω)).disjSum (restrict (Layout.right _ _) path ω)
  have h1 : r ^ 2 / 3 ≤ 1 := (fraction hr hu).trans hu
  have h0 : 0 ≤ r ^ 2 / 3 := by positivity
  have h : Charges path ρ univ s (r ^ 2 / 3) := by
    refine Charges.sum pos ?_ (Charges.direct _ _ (fun i => pos _) fun i =>
      (bound _).trans (rate_le h0 h1))
    exact (square m).comparison_charge true b _ (fun w => M w ∘ Sum.inl)
      (fun i => pos _) (fun i => bound _) h0 h1
  have sub (ω : Ω) : support (error a.path a.mark ω) ⊆ (contact m).reached s ω := by
    obtain ⟨left, right⟩ := test_eq (b := b) path M ω
    unfold error
    rw [left, right]
    refine locality (a := x) (f := after path M)
      (fun _ _ hp => inl_mem_disjSum.mpr hp) ?_ ω
    intro t i hi
    refine inr_mem_disjSum.mpr ((Relay.Ledger.mem_restrict _ _ _ _).mpr ?_)
    exact of_not_not (fun e => hi (ite_eq_right e))
  intro U
  refine h.transfer pos ((contact m).transfer s (S := univ) (fun _ => h0) hr hu
    (fun _ => le_rfl) sub ?_)
  exact Charges.direct _ _ (fun _ => hr) (fun _ => le_rfl) U

end Fold

end LatticeSurgery.Seam.Parallel.Initialization
