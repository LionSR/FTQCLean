/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Front
import FTQCLean.FT.Surface.Timed.Pairs.Rotation

/-!
# No extra step for either orientation of a merge

The incoming Hadamards are data entry gates and the bridge
correction runs at terminal load. In the rough orientation the
outgoing basis change is one pulse with feedback. The physical
mark follows the same qubit at its transposed output name.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (Single Sheet MemTape MergeTape)
open Relay (Packet)
open SurfaceDual
open Noise (bridgeRead)
open PulseGate (Onsite)

variable {w n m K : ℕ}

noncomputable def lastMerge (t : MergeTape m m) := Bell.mergeDecode t.1 t.2 + t.2

noncomputable def insideMerge (s : Line m) (t : MergeTape m m) :=
  s.station.base.measure s.station.plus.ket s.station.zero.ket t.2 * Merged.split s.merge t.1

theorem bridge (s : Line m) (t : MergeTape m m) :
    insideMerge s t =
      (s.station.base.measure s.station.plus.ket s.station.zero.ket t.2 *
        Pauli.toMatrix (Split.frame t.1.2)) *
          ((bridgeRead t.1.2 * Merged.idle s.merge) *
            runPrefix (attach m) (Merged.native s.merge) t.1.1 (Fin.last m)) := by
  rw [insideMerge, Merged.split, Merged.read]
  simp only [Matrix.mul_assoc]

theorem raw_join (s : Line m) (t : MergeTape m m) :
    s.join t = (pa s.station.base.feedback * pa (lastMerge t)) * insideMerge s t := by
  simp only [Line.join, Station.terminal, lastMerge, insideMerge, Matrix.mul_assoc]

theorem rough (s : Line m) (g : Pair n) (h : g.rough) (t : MergeTape m m) :
    g.oriented (s.join t) =
      Bell.kick (Bell.turn (trP m) s.station.base.feedback) *
        ((dual m * pa (lastMerge t)) * (insideMerge s t * dual m)) := by
  rw [Pair.oriented, ite_eq_left h, raw_join, ← Matrix.mul_assoc (dual m),
    (PulseGate.exit _ _).2]
  simp only [Matrix.mul_assoc]

theorem rough_boundaries (t : MergeTape m m) :
    Onsite (trP m) (dual m) ∧ Onsite id (Pauli.toMatrix (Split.frame t.1.2)) ∧
      Onsite (trP m) (dual m * pa (lastMerge t)) :=
  ⟨PulseGate.spin (trP_involutive m), PulseGate.frame _,
    (PulseGate.spin (trP_involutive m)).before _⟩

theorem smooth (s : Line m) (g : Pair n) (h : ¬ g.rough) (t : MergeTape m m) :
    g.oriented (s.join t) =
      (pa s.station.base.feedback * pa (lastMerge t)) * insideMerge s t := by
  rw [Pair.oriented, ite_eq_right h, raw_join]

theorem leading_pulse (s : Bank m w) (p : Packet m) (g : Memory.Gate)
    (i j : Fin n) (h : i ≠ j) (t : MemTape m m) :
    ∃ σ U, Onsite σ U ∧ leading s p (.gate g i j h) t = (s 0).hold t * onL U := by
  obtain ⟨σ, u⟩ := PulseGate.gate (m := m) g
  exact ⟨σ, g.matrix m, u, rfl⟩

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
