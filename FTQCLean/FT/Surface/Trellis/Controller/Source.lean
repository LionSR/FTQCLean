/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Controller.Bit
import FTQCLean.FT.Surface.Trellis.Controller.Pool
import FTQCLean.FT.Surface.Prepared.BasisInput.Source

/-!
# An unconditional joint Kraus law for the entire supply

Use the physical run at each reserved job, with the data pulse
selected by the input word. The private measurements of these
input-independent supplies are combined at fixed noise, with every
positive weight kept. No comparison fault enters the sampler.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Streaming

open Initialization (Block)
open Relay (RowIndex)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k) (x : Logical.Bits n)

noncomputable def regular (ω : Ω) (j : Basis.Slot K r n k) :=
  Job.onlineJob j (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j) ω

noncomputable def source (ω : Ω) : ∀ j : Basis.Slot K r n k, Draw (Block (Job.Shape j)) :=
  Basis.fill (D := fun j => Draw (Block (Job.Shape j))) (regular path L ω)
    (fun i => draw (Basis.pulses path L ω i) (Basis.value x i))

noncomputable def sample (ω : Ω) : Draw (Stock K r n k) :=
  together (source path L x ω)

theorem lands (ω : Ω) :
    (sample path L x ω).Ensures (Basis.Lands (pool path L).path (pool path L).mark x ω) := by
  let D := pool path L
  refine protected_tapes (D := source path L x ω)
    (Q := fun j u => Scanned.Phase u.ket
      (pa (Route.residual D.path D.mark ω j) *ᵥ Basis.goal x j)) ?_
  intro j
  dsimp only [D, Route.residual, Lots.frames]
  rw [job_path, job_marks]
  by_cases h : ∃ i, j = Basis.site i
  · obtain ⟨i, rfl⟩ := h
    exact drawn (Basis.pulses path L ω i) (Basis.value x i) _
      ((square (K + 1)).comparison_phase false
        (fun t => (square (K + 1)).onlineError false (Basis.pulses path L t i)) ω)
  unfold source Basis.goal
  erw [Basis.original (D := fun t => Draw (Block (Job.Shape t))) _ _ j h,
    Basis.original (D := fun t => (Job.Shape t → F2) → ℂ) _ _ j h]
  rw [regular, Job.onlineJob_eq]
  exact (Job.onlineSupply j).sound (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j) ω

end Streaming

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
