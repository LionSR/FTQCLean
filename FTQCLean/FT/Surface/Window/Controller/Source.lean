/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Bit
import FTQCLean.FT.Surface.Prepared.BasisInput.Source

/-!
# Actual joint law of the preparations

The sampled register depends on the physical draw and private records.
No comparison mask, success flag, optimizer on the full history or
future control choice is an argument of the implemented sample.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Initialization (Block)
open Relay (RowIndex)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k) (x : Logical.Bits n)

noncomputable def regular (ω : Ω) (j : Basis.Slot K r n k) :=
  Job.perform j (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j) ω

noncomputable def source (ω : Ω) : ∀ j : Basis.Slot K r n k, Draw (Block (Job.Shape j)) :=
  Basis.fill (D := fun j => Draw (Block (Job.Shape j))) (regular path L ω)
    (fun i => draw (Basis.pulses path L ω i) (Basis.value x i))

noncomputable def sample (ω : Ω) : Draw (Stock K r n k) :=
  together (source path L x ω)

theorem lands (ω : Ω) (ok : ¬ (pool path L).fails ω) :
    (sample path L x ω).Ensures (Basis.Lands (pool path L).path (pool path L).mark x ω) := by
  let D := pool path L
  refine protected_tapes (D := source path L x ω)
    (Q := fun j u => Scanned.Phase u.ket
      (pa (Route.residual D.path D.mark ω j) *ᵥ Basis.goal x j)) ?_
  intro j
  have good : ¬ (localTest path L j).fails ω := fun h => ok ⟨j, h⟩
  dsimp only [D, Route.residual, Lots.frames]
  rw [job_path, job_marks]
  by_cases h : ∃ i, j = Basis.site i
  · obtain ⟨i, rfl⟩ := h
    exact drawn (Basis.pulses path L ω i) (Basis.value x i) good _
      ((square (K + 1)).comparison_phase false
        ((square (K + 1)).proxy false (K + 2)
          (Lots.sub Job.circuit (Route.fresh path) (Basis.site i))
          (Lots.marks Job.circuit (Route.freshMarks L) (Basis.site i))) ω)
  unfold source Basis.goal
  erw [Basis.original (D := fun t => Draw (Block (Job.Shape t))) _ _ j h,
    Basis.original (D := fun t => (Job.Shape t → F2) → ℂ) _ _ j h]
  rw [regular, Job.perform_eq]
  exact (Job.buffered j).sound (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j) ω good

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
