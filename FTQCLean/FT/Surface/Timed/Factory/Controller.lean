/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Layer

/-!
# Adaptive evolution of the synchronized register

The bank of lines and the T packet depend on the instruction index
alone. Only the pair assignment depends on the current instruction.
The comparison holds for the complete program and arbitrary encoded
register states, with no conditioning of the fault law.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (EndDraw Frame Live MemTape)
open Relay (Packet Follows)
variable {m n w : ℕ}
variable {R : Type} {D : R → EndDraw m}

open Bell (Follow Homogeneous Agrees)

variable {k : ℕ} {Y : Type} [DecidableEq Y]

theorem controller (size : n = (w + 1) * 2) (P : Controller n 1 Y k)
    (u : Fin k → Bank m w) (v : Fin k → Fin (w + 2) → Relay.Row m)
    (p : Fin k → Packet m)
    (safe : ∀ i j, Valid D (u i j) (v i j)) (ok : ∀ i, Packet.Good D (p i))
    {a : Frame n m} (ha : Live D a) {ψ : SurfReg n m → ℂ}
    (enc : ψ ∈ surfRegCode n m) (y : Y) :
    P.eval (fun i _ e => instrument (layer size (u i) (p i) e)) (a.op *ᵥ ψ) y =
      P.ideal ψ y := by
  induction P generalizing ψ a with
  | output z => simp [Controller.eval, Controller.ideal, Frame.mass_op]
  | step c act next ih =>
    rw [Controller.ideal, Controller.eval, Controller.eval]
    refine agrees size (u 0) (v 0) (safe 0) (ok 0) act ha ?_ ?_ ?_ enc
    · exact fun b e φ => (next b).eval_smul _ e φ y
    · exact fun b e φ => (next b).ideal_smul e φ y
    · intro b hb z φ hφ
      exact ih z (fun i => u i.succ) (fun i => v i.succ) (fun i => p i.succ)
        (fun i => safe i.succ) (fun i => ok i.succ) hb hφ

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
