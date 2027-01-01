/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Factory.Bank

/-!
# Compute and consume one physical factory column

The parity column toggles use the same four simplex bits as the original
controller. The child is loaded at its reserved occurrence. Its ZZ
measurement chooses the following six commands.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Physical

open LatticeSurgery.Seam.Parallel.Memory.Extraction
open SurfaceUniversal PatchRegister

open Logical Register.Gadget

variable {m : ℕ}

noncomputable def consume (D : BankDraw m 8) (p : Patch m) :
    Realization (Factory.consume (fun i => devices (D i)) (0 : Fin 5) p) :=
  (sweep (D 0) 6).seq <|
    (Realization.same (loadChild (devices (D 0) 0) p 5)).seq <|
      (act (D 1) (.merge (zz (0 : Fin 5)))).bind
        (L := fun b => Cycle.execute (afterZZ (0 : Fin 5) b)
          (fun j => devices (D j.succ.succ)))
        (fun b => execute (afterZZ (0 : Fin 5) b) (fun j => D j.succ.succ))

noncomputable def toggle (D : BankDraw m 8) (u : QRM15Point) (i : Fin 4) :
    Realization (Factory.toggle (fun j => devices (D j)) u i) := by
  unfold Factory.toggle
  split_ifs
  · exact padding 6 8 D
  · exact execute (Logical.Gate.cnot i.succ 0 (Fin.succ_ne_zero i)).gadget D

noncomputable def toggles (D : ToggleAddr → Row m) (u : QRM15Point) (l : List (Fin 4)) :
    Realization (Factory.toggles (fun j => devices (D j)) u l) := by
  induction l with
  | nil => rw [Factory.toggles]; exact Realization.same _
  | cons i l ih =>
    rw [Factory.toggles]
    exact (toggle (fun j => D (i, j)) u i).seq ih

noncomputable def compute (D : MoveAddr → Row m) (u : QRM15Point) :
    Realization (Factory.compute (fun j => devices (D j)) u) :=
  (act (D (.inl ())) (.gate .x (0 : Fin 5).succ 0 (Fin.succ_ne_zero _))).seq
    (toggles (fun j => D (.inr j)) u univ.toList)

noncomputable def segment (D : SegmentAddr → Row m) (u : QRM15Point) (p : Patch m) :
    Realization (Factory.segment (fun j => devices (D j)) u p) :=
  (compute (fun j => D (.inl j)) u).seq <|
    (consume (fun j => D (.inr (.inl j))) p).seq <|
      compute (fun j => D (.inr (.inr j))) u

noncomputable def accumulate (D : DataAddr → Row m) (p : Children m) (l : List QRM15Point) :
    Realization (Factory.accumulate (fun j => devices (D j)) p l) := by
  induction l with
  | nil => rw [Factory.accumulate]; exact Realization.same _
  | cons u _ ih =>
    rw [Factory.accumulate]
    exact ih.seq (segment (fun j => D (u, j)) u (p u))

end LatticeSurgery.Seam.Parallel.Register.Factory.Physical
