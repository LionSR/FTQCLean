/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceTimedRead

/-!
# Destructive replacement at the last recovery pulse

Each equality is exact on arbitrary physical inputs. It includes
the raw measurement word used by the classical decoder, and the
phase from the Z component of the final physical mark. This applies
both to a controller read and to a load inside a 15-to-1 round.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (Single Sheet side MemTape RegOp)
variable {m n : ℕ} {i j : Fin n}
open Memory.Extraction (MemoryDraw)
open Relay (Packet)

noncomputable def incoming (s : Line m) (t : MemTape m m) :=
  s.station.base.measure s.station.plus.ket s.station.zero.ket t.2 *
    MemoryDraw.beforeTerminal s.memory t.1

noncomputable def correction (t : MemTape m m) := Bell.memDecode t.1 t.2 + t.2

theorem hold_split (s : Line m) (t : MemTape m m) :
    s.hold t = (pa s.station.base.feedback * pa (correction t)) * incoming s t := by
  simp only [Line.hold, Station.terminal, correction, incoming, Matrix.mul_assoc]

noncomputable def detector (i j : Fin n) (s : Line m) (out : PatchWord m → ℂ)
    (t : MemTape m m) (y : PatchWord m) : RegOp n m :=
  let f := s.station.base.feedback
  let c := correction t
  (sign y f * sign (word y f) c) •
    (onPatch j (pa (side f true) * pa (side c true)) *
      Readout.ideal i out (word (word y f) c))

theorem fused_read (h : i ≠ j) (s : Line m) (out : PatchWord m → ℂ) (t : MemTape m m)
    (y : PatchWord m) :
    Readout.actual i out 0 y * s.recover i j t =
      detector i j s out t y * lift i j (incoming s t) := by
  have he : Readout.actual i out 0 y = Readout.ideal i out y := by
    simpa using Readout.actual_eq i out 0 y
  rw [he, Line.recover, hold_split, ← lift_mul h, ← Matrix.mul_assoc, F2.vec_add_self h]
  rfl

theorem instrument_read (h : i ≠ j) (s d : Line m) (hz : d.mask = 0) (p : Packet m)
    (dst : Target) (t : MemTape m m) (y : PatchWord m) :
    (actual d p (.read i dst)).op y * s.recover i j t =
      detector i j s (d.install p dst).ket t y * lift i j (incoming s t) := by
  change Readout.actual _ _ d.mask _ * _ = _
  rw [hz, fused_read h]

theorem load_read (j : Fin 6) (h : (0 : Fin 6) ≠ j) (s d : Line m) (hz : d.mask = 0)
    (p : Packet m) (t : MemTape m m) (y : PatchWord m) :
    (load d p 5).op y * s.recover 0 j t =
      detector 0 j s p.ket t y * lift 0 j (incoming s t) := by
  change Readout.actual _ _ d.mask _ * _ = _
  rw [hz, fused_read h]

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
