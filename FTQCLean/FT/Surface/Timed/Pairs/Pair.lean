/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Native

/-!
# Native pair kernels on their common clock

The branches use the chronological native scans even for a nonzero
fault seed. In a merge the bridge is read as the remaining wires
idle. Its correction is applied at their next entry. There is no
perfect recovery between one pair region and the next.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Memory.Extraction (Round pairRound Ledger atRound finalMark MemoryDraw)
open Bell (MemTape MergeTape Pulse)
variable {K n : ℕ}
open Noise (bridgeRead)

def pulses (l : Local K → Stamp) (q : Patches (K + 1)) (t : Pulse) :=
  l (.inr (.inr (q, t)))

namespace Assigned

variable {s : Line (K + 1)} {l : Local K → Stamp} (a : Assigned s l)
include a

theorem hold (t : MemTape (K + 1) (K + 1)) :
    s.hold t =
      s.station.native (Bell.memDecode t.1) (pulses l) t.2 *
        (pa (lastMark s.memory) * rounds (pairRound (K + 1)) s.memory t.1) := by
  rw [Line.hold, before, Station.native_eq _ _ (pulses l) _ a.terminal]

theorem gate (g : Memory.Gate) (i j : Fin n) (t : MemTape (K + 1) (K + 1)) :
    s.gate g i j t =
      lift i j (s.station.native (Bell.memDecode t.1) (pulses l) t.2 *
        (pa (lastMark s.memory) * rounds (pairRound (K + 1)) s.memory t.1)) *
          g.ideal i (K + 1) := by
  rw [Line.gate, Line.recover, a.hold]

/-- Read the bridge at the final data slot. Its feed-forward Pauli
belongs to the data entry of the Bell terminal, before its label. -/
theorem join (t : MergeTape (K + 1) (K + 1)) :
    s.join t =
      (s.station.native (Bell.mergeDecode t.1) (pulses l) t.2 *
        Pauli.toMatrix (Split.frame t.1.2)) *
          ((bridgeRead t.1.2 * Merged.idle s.merge) *
            runPrefix (attach (K + 1)) (Merged.native s.merge) t.1.1 (Fin.last (K + 1))) := by
  rw [Line.join, Station.native_eq _ _ (pulses l) _ a.terminal,
    Merged.split, Merged.read]
  simp only [Matrix.mul_assoc]

theorem terminal_cut (t : MemTape (K + 1) (K + 1)) :
    incoming s t =
      (Bell.packet (pulses l)).measure s.station.plus.ket s.station.zero.ket t.2 *
        (pa (lastMark s.memory) * rounds (pairRound (K + 1)) s.memory t.1) := by
  rw [incoming, a.terminal, before]
  rfl

end Assigned

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
