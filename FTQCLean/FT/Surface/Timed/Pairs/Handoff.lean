/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.ReadMark

/-!
# Noisy detector handoff to an actual T packet

The X mark changes the observed raw word. The surviving partner
retains its own correction and fault, and the real packet enters
at the consumption boundary without an additional wait.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Relay (RowIndex Packet PortIndex)
open Bell (MemTape)
open Route (marks corner)
open Calendar (instant idOf)

namespace Detected

variable {K r n k : ℕ}


variable (v : Stock K r n k) (j : Fin (8 * k))

theorem measured (p : Packet (K + 1)) (i : Fin (n + 1))
    (t : MemTape (K + 1) (K + 1)) (y : PatchWord (K + 1)) :
    let s := lines v j (Fin.succ 0)
    let a := s.station.base.feedback
    let u := y + Pi.single (corner K) 1
    let c := correction t
    leading (lines v j) p (.read i .t) (t, y) =
      (sign y a * sign u c) •
        (onR (pa (Bell.side a true) * pa (Bell.side c true)) *
          onL (Readout.replace p.ket (word u c))) * incoming s t := by
  intro s a u c
  change consumeAt s p.ket t y = _
  rw [consumeAt]
  dsimp only
  rw [flip v j]

theorem served (hk : 0 < k) :
    let f := path K r n j
    let a := lines v j (Fin.succ 0)
    let packet := root f (fuse marks) true v j
    Clock.Served (Clock.table f marks true j) (lines v j) packet ∧
      instant hk (key K r n j) + 1 = launch K j.val + duration K r ∧
      ∀ y, word y a.station.base.feedback = y + Pi.single (corner K) 1 := by
  exact ⟨Clock.served _ _ _ _ _, (last K r n hk j).trans (delivery _ _ _).symm, flip v j⟩

end Detected

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
