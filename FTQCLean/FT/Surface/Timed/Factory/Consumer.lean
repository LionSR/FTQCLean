/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Concurrent

/-!
# The factory uses the same concurrent detector

The result also applies under a continuation. A load does not make
the discarded patch's readout available for any later control.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (MemTape MergeTape RegOp)
open Relay (Packet)
variable {m : ℕ} (s : Ports m)

theorem command_parallel (hz : (s 0).mask = 0) (a : Act 6) (f : F2 → RegOp 6 m → ℝ) :
    reduce (act s a) f =
      ∑ u, ∑ t : Front m a, f (report a t)
        (parallel (w := 2) rfl s (s 0).defaultPacket a t u) :=
  concurrent rfl s (s 0).defaultPacket hz a f

theorem child_parallel {A : Type} (hz : (s 0).mask = 0) (p : Packet m) (Q : Run 6 m A)
    (f : A → RegOp 6 m → ℝ) :
    reduce ((guards (w := 2) rfl s (.read 0 .t)).thenDo ((load (s 0) p 5).thenDo Q)) f =
      ∑ u, ∑ t : Front m (.read (0 : Fin 6) .t),
        reduce Q (fun a U => f a (U * parallel (w := 2) rfl s p (.read 0 .t) t u)) := by
  refine Eq.trans ?_ (concurrent (w := 2) rfl s p hz (.read 0 .t)
    (fun _ V => reduce Q (fun a U => f a (U * V))))
  rw [reduce_seq, layer, reduce_seq]
  simp only [reduce_seq, Matrix.mul_assoc]
  rfl

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
