/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceTimedOnsite

/-!
# The data entry and output boundary are single-qubit pulses

The entry may include a logical string or Hadamard. A rough merge
can finish by applying its correction and Hadamard on each wire.
The trailing two Pauli bits travel with that wire. We retain their
exact operator order, including global sign.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (Single Sheet MemTape MergeTape)
open Bell.Native (atom)
open SurfaceDual
open Toric.Extraction (bitSign prod_character)
open ManyBody QuantumCircuit

namespace PulseGate

variable {I : Type} [Fintype I] [DecidableEq I]
variable {m : ℕ} {σ : I → I} {U : Bell.Op I}

theorem x (a : I → F2) : Onsite id (Pauli.toMatrix (Pauli.ofX a)) := by
  simpa only [pa, CodeGrowth.W, zph_zero, Matrix.mul_one] using pauli (a, 0)

theorem z (a : I → F2) : Onsite id (Pauli.toMatrix (Pauli.ofZ a)) := by
  have h : pa (0, a) = Pauli.toMatrix (Pauli.ofZ a) := by
    simp [pa, CodeGrowth.W, Persistent.shift]
  rw [← h]
  exact pauli _

theorem gate (g : Memory.Gate) : ∃ σ, Onsite σ (g.matrix m) := by
  cases g with
  | idle => exact ⟨id, idle⟩
  | x => exact ⟨id, x _⟩
  | z => exact ⟨id, z _⟩
  | had => exact ⟨trq, spin trq_involutive⟩

theorem frame (t : Fin m → F2) : Onsite id (Pauli.toMatrix (Split.frame t)) := z _

theorem through (h : Function.Involutive σ) (a : Bell.Mask I) :
    hperm σ * pa a = Bell.kick (Bell.turn σ a) * hperm σ := by
  rw [pa, CodeGrowth.W, ← Matrix.mul_assoc, Bell.turn_x h, Matrix.mul_assoc, Bell.turn_z h,
    ← Matrix.mul_assoc]
  rfl

theorem exit (a b : Sheet m) :
    Onsite (trP m) (dual m * pa b) ∧
      dual m * (pa a * pa b) =
        Bell.kick (Bell.turn (trP m) a) * (dual m * pa b) := by
  refine ⟨(spin (trP_involutive m)).before _, ?_⟩
  rw [← Matrix.mul_assoc, dual, through (trP_involutive m), Matrix.mul_assoc]

theorem same_wire (a : Sheet m) (q : Patches m) :
    let d := Bell.turn (trP m) a
    (d.1 (trP m q), d.2 (trP m q)) = (a.2 q, a.1 q) := by
  simp [Bell.turn, trP_involutive m q]

end PulseGate

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
