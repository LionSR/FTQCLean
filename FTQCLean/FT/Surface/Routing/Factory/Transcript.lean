/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Routing.Factory.Roots

/-!
# Recording the actual adaptive instruction sequence

Retain the instructions chosen by the measured bits of the
compiled controller. The remaining slots after an early output
are unused reservations. Each executed layer keeps its original
Kraus index and matrix.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace SpaceTime

open Relay (RowIndex PortIndex Seeds)

variable {K r n k : ℕ}

namespace PatchWire

open Calendar (Key)

namespace Transcript

variable {m : ℕ} {Y : Type}

abbrev Log (n k : ℕ) (Y : Type) := (Fin k → Step n) × Y

def prepend (a : Act n) (s : Log n k Y) : Log n (k + 1) Y :=
  (Fin.cons (some a) s.1, s.2)

noncomputable def label (a : Act n) (R : Run n m (Log n k Y)) :
    Run n m (Log n (k + 1) Y) :=
  ⟨R.Tape, prepend a ∘ R.value, R.op, R.tp⟩

noncomputable def record :
    {k : ℕ} → Controller n 1 Y k → Implementation n m k 1 → Run n m (Log n k Y)
  | _, .output y, _ => Process.ret _ (fun _ => none, y)
  | _, .step c a next, D =>
    (liftInstrument (D 0 c a)).bind fun b =>
      label a (record (next b) (fun j => D j.succ))

inductive Follows : {k : ℕ} → Controller n 1 Y k → Log n k Y → Prop
  | stop {k : ℕ} (z : Y) : Follows (k := k) (.output z) (fun _ => none, z)
  | next {k : ℕ} (c : Fin 1) (a : Act n) (later : F2 → Controller n 1 Y k) (b : F2)
      {s : Log n k Y} (h : Follows (later b) s) :
      Follows (.step c a later) (prepend a s)

theorem path (P : Controller n 1 Y k) (D : Implementation n m k 1)
    (v : (record P D).Tape) : Follows P ((record P D).value v) := by
  induction P with
  | output z => exact .stop z
  | step c a next ih =>
    exact .next c a next ((D 0 c a).bit v.1)
      (ih ((D 0 c a).bit v.1) (fun j => D j.succ) v.2)

end Transcript

end PatchWire

end SpaceTime

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
