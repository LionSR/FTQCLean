/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Pulse

/-!
# One final layer for read and replacement

Destructive measurement consumes the first patch directly. Its
feedback and physical read error relabel the raw word and supply
a unit branch phase. The partner still receives its local Pauli.
The equalities are matrix identities on the whole register.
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

theorem one_read (i : Fin n) (out : PatchWord m → ℂ) (y : PatchWord m) (e : Single m) :
    Readout.ideal i out y * onPatch i (pa e) =
      Bell.readPhase 0 y e • Readout.ideal i out (y + e.1) := by
  rw [Readout.ideal, Readout.ideal, onPatch_mul, ← onPatch_smul]
  congr 1
  ext w x
  simp [Readout.replace, Matrix.mul_apply, mul_ite, Bell.pa_apply, Bell.readPhase, Bell.observed]
  by_cases h : x = y + e.1
  · subst x
    simp [vecMulVec_apply, add_assoc, F2.vec_add_self, mul_comm]
  · have h' : x + e.1 ≠ y := fun eq => h ((Memory.Extraction.move_flip y x e.1).mp eq.symm)
    simp [vecMulVec_apply, h, h']

theorem split_feedback (h : i ≠ j) (e : Sheet m) :
    lift i j (pa e) = onPatch i (pa (side e false)) * onPatch j (pa (side e true)) := by
  rw [Bell.pair_op h, Bell.pack_side]

def word (y : PatchWord m) (e : Sheet m) : PatchWord m := y + (side e false).1

noncomputable def sign (y : PatchWord m) (e : Sheet m) := Bell.readPhase 0 y (side e false)

theorem sign_unit (y : PatchWord m) (e : Sheet m) : Complex.normSq (sign y e) = 1 :=
  Bell.phase_unit ..

theorem after (h : i ≠ j) (out : PatchWord m → ℂ) (y : PatchWord m) (e : Sheet m) :
    Readout.ideal i out y * lift i j (pa e) =
      sign y e • (onPatch j (pa (side e true)) * Readout.ideal i out (word y e)) := by
  rw [split_feedback h, ← Matrix.mul_assoc, one_read, Matrix.smul_mul]
  unfold Readout.ideal
  rw [onPatch_comm h]
  rfl

theorem twice (h : i ≠ j) (out : PatchWord m → ℂ) (y : PatchWord m) (f c : Sheet m) :
    Readout.ideal i out y * lift i j (pa f * pa c) =
      (sign y f * sign (word y f) c) •
        (onPatch j (pa (side f true) * pa (side c true)) *
          Readout.ideal i out (word (word y f) c)) := by
  rw [← lift_mul h, ← Matrix.mul_assoc, after h, Matrix.smul_mul, Matrix.mul_assoc,
    after h, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, onPatch_mul]

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
