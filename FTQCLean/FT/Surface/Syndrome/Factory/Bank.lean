/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Factory.Process

/-!
# Factory cycles use the physical repeated circuit

A cycle protects the spectator pairs before executing its active
command. A halt pads the remaining cycles by the very same recoveries.
The continuation depends on the actual command bit.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Physical

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open SurfaceUniversal PatchRegister

variable {n m k : ℕ}

abbrev Row (m : ℕ) := Fin 4 → DeviceDraw m

noncomputable def devices (D : Row m) : Cycle m := fun j => DeviceDraw.device (D j)

noncomputable def command (d : DeviceDraw m) (a : Act n) :
    Realization ((DeviceDraw.device d).act a) := by
  cases a with
  | gate g i j h =>
    exact Realization.replace (MemoryDraw.gate (DeviceDraw.memory d) g i j)
      (DeviceDraw.gate d g i j)
  | merge | read => exact Realization.same _

noncomputable def pair (D : Row m) (n : ℕ) (i : Fin 3) :
    Realization ((devices D).pair n i) := by
  unfold Cycle.pair
  split_ifs with h
  · let d := D i.succ
    let a := Cycle.left n i h
    let b := Cycle.right n i h
    exact Realization.replace (MemoryDraw.recover (DeviceDraw.memory d) a b)
      (DeviceDraw.recover d a b)
  · exact Realization.same _

noncomputable def sweep (D : Row m) (n : ℕ) : Realization ((devices D).sweep n) :=
  (pair D n 0).seq ((pair D n 1).seq (pair D n 2))

noncomputable def act (D : Row m) (a : Act n) : Realization ((devices D).act a) :=
  (sweep D n).seq (command (D 0) a)

abbrev BankDraw (m k : ℕ) := Fin k → Row m

noncomputable def padding (n : ℕ) (k : ℕ) (D : BankDraw m k) :
    Realization (Cycle.padding n k (fun i => devices (D i))) := by
  induction k with
  | zero => rw [Cycle.padding]; exact Realization.same _
  | succ k ih =>
    rw [Cycle.padding]
    exact (sweep (D 0) n).seq (ih (fun i => D i.succ))

noncomputable def execute (G : Gadget n k) (D : BankDraw m k) :
    Realization (Cycle.execute G (fun i => devices (D i))) := by
  induction G with
  | halt => rw [Cycle.execute]; exact padding n _ D
  | step a next ih =>
    rw [Cycle.execute]
    exact (act (D 0) a).bind (L := fun b => Cycle.execute (next b)
      (fun i => devices (D i.succ))) (fun b => ih b fun i => D i.succ)

end LatticeSurgery.Seam.Parallel.Register.Factory.Physical
