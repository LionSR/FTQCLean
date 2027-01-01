/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Commute
import FTQCLean.FT.Surface.Timed.Pairs.Pair

/-!
# The terminal detector acts on its own pair

Only the surviving data receive feedback. The discarded patch is
measured in Z and its reported word includes the correction and
physical X marks. The incoming packet is installed at this same
boundary. This equality holds on the entire physical space.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (MemTape MergeTape RegOp Sheet side)
open Relay (Packet)
variable {n w m K : ℕ}

abbrev LocalOp (m : ℕ) := QubitOp (Patches m)

noncomputable def consumeAt (s : Line m) (out : PatchWord m → ℂ)
    (t : MemTape m m) (y : PatchWord m) : LocalOp m :=
  let f := s.station.base.feedback
  let c := correction t
  (sign y f * sign (word y f) c) •
    (onR (pa (side f true) * pa (side c true)) *
      onL (Readout.replace out (word (word y f) c))) * incoming s t

theorem local_scale (i j : Fin n) (c : ℂ) (A : LocalOp m) :
    lift i j (c • A) = c • lift i j A := by
  ext x y
  simp only [lift, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem install_detector {i j : Fin n} (h : i ≠ j)
    (s : Line m) (out : PatchWord m → ℂ) (t : MemTape m m) (y : PatchWord m) :
    lift i j (consumeAt s out t y) = detector i j s out t y * lift i j (incoming s t) := by
  rw [consumeAt, detector]
  dsimp only
  rw [← lift_mul h, local_scale, ← lift_mul h, ← onPatch_right h, ← onPatch_left h]
  rfl

theorem install {i j : Fin n} (h : i ≠ j) (s d : Line m) (hz : d.mask = 0)
    (p : Packet m) (dst : Target) (t : MemTape m m) (y : PatchWord m) :
    (actual d p (.read i dst)).op y * s.recover i j t =
      lift i j (consumeAt s (d.install p dst).ket t y) := by
  rw [instrument_read h _ _ hz, install_detector h]

theorem child_install {j : Fin 6} (h : (0 : Fin 6) ≠ j) (s d : Line m) (hz : d.mask = 0)
    (p : Packet m) (t : MemTape m m) (y : PatchWord m) :
    (load d p 5).op y * s.recover 0 j t = lift 0 j (consumeAt s p.ket t y) := by
  rw [load_read _ h _ _ hz, install_detector h]

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
