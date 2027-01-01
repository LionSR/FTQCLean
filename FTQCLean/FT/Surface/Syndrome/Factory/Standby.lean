/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Factory.Born

/-!
# Protect the child from completion until its scheduled load

Each addressed standby tick runs physical memory on a pair. The child
is retained, the other patch discarded, and the actual test weight is
used at release. The delay and load addresses are fixed by the label.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Physical

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open SurfaceUniversal PatchRegister

variable {m k : ℕ}

noncomputable def storage (k : ℕ) (D : Fin k → DeviceDraw m) :
    Realization (Hold.storage k fun i => (DeviceDraw.device (D i)).memory) := by
  induction k with
  | zero => rw [Hold.storage]; exact Realization.same _
  | succ k ih =>
    rw [Hold.storage]
    have head : Realization (Hold.idle (DeviceDraw.device (D 0)).memory) :=
      Realization.replace (MemoryDraw.circuit (DeviceDraw.memory (D 0))) (DeviceDraw.pair _)
    exact head.seq (ih (fun i => D i.succ))

noncomputable def release (D : Addr → DeviceDraw m) (u : QRM15Point) (p : Patch m) :=
  let B := (storage (Hold.delay u) (fun i => D (Hold.address u i))).seq
    (Realization.same (Hold.discardZero m))
  B.draw (Hold.initial p) (Hold.initial_unit p)

theorem release_eq (D : Addr → DeviceDraw m) (u : QRM15Point) (p : Patch m) :
    release D u p =
      Hold.release (Hold.faults (fun j => DeviceDraw.device (D j)) u) p := by
  rw [release]
  exact Realization.draw_eq _ _ _

end LatticeSurgery.Seam.Parallel.Register.Factory.Physical
