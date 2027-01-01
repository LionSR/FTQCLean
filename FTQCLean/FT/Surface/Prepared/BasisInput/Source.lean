/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.BasisInput.Slots

/-!
# One joint preparation draw including the input

A data address runs a square zero preparation with the fused last
pulse. Other addresses use their original circuits. Every output,
including a displaced data patch, is a physical vector sampled with
its own squared norm. The comparison only changes the intended ket
at the data addresses.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Basis

open Relay (Packet PortIndex RowIndex Roots Seeds RegisterKet)
open Route (origins history comparison)
open Sweep.Latency (compile steps compile_correct)
open Sweep.Latency.Concurrent (group)
open Initialization (Block Square)

variable {K r n k : ℕ}
variable {Ω : Type} (path : Ω → Finset (Location K r n k))
    (L : FaultLabels Ω K r n k) (x : Logical.Bits n)

noncomputable def pulses (ω : Ω) (i : RowIndex K r n k) : Fault (K + 1) :=
  (square (K + 1)).draw (Lots.sub Job.circuit (Route.fresh path) (site i))
    (Lots.marks Job.circuit (Route.freshMarks L) (site i)) ω

noncomputable def regular (ω : Ω) (j : Slot K r n k) :=
  (Job.circuit j).run (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j) ω

noncomputable def source (ω : Ω) : ∀ j : Slot K r n k, Draw (Block (Job.Shape j)) :=
  fill (D := fun j => Draw (Block (Job.Shape j))) (regular path L ω)
    (fun i => draw (pulses path L ω i) (value x i))

noncomputable def sample (ω : Ω) : Draw (Stock K r n k) :=
  together (source path L x ω)

noncomputable def goal : ∀ j : Slot K r n k, (Job.Shape j → F2) → ℂ :=
  fill (D := fun j => (Job.Shape j → F2) → ℂ) (fun j => (Job.proof j).goal)
    (fun i => (surfaceLogicalBlock (K + 1)).ket (value x i))

def Lands (ω : Ω) (v : Stock K r n k) :=
  ∀ j, Scanned.Phase (v j).ket (pa (Route.residual path L ω j) *ᵥ goal x j)

theorem lands (ω : Ω) : (sample path L x ω).Ensures (Lands path L x ω) := by
  refine protected_tapes (D := source path L x ω)
    (Q := fun j u => Scanned.Phase u.ket (pa (Route.residual path L ω j) *ᵥ goal x j)) ?_
  intro j
  by_cases h : ∃ i, j = site i
  · obtain ⟨i, rfl⟩ := h
    exact drawn (pulses path L ω i) (value x i)
  unfold source goal
  erw [original (D := fun t => Draw (Block (Job.Shape t))) _ _ j h,
    original (D := fun t => (Job.Shape t → F2) → ℂ) _ _ j h]
  exact (Job.proof j).sound (Lots.sub Job.circuit (Route.fresh path) j)
    (Lots.marks Job.circuit (Route.freshMarks L) j) ω

end Basis

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
