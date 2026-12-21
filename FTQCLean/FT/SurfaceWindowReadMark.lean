/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceWindowPatch
import FTQCLean.FT.SurfaceWindowEarly
import FTQCLean.FT.SurfaceInitFinalFault
import FTQCLean.FT.SurfaceSyndromeReadFault

/-!
# A one-location disturbance of actual preparation

Put an X mark at one measured Z ancilla. Derive the pulse ledger
from that event and then the two physical scans from the ledger.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open FrameDem
open Memory.Extraction (Plan Reservation atRound frameOrder finalMark single
    zBeat xBeat zDraw xDraw readFault Scan)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z)

namespace Spike

variable (j : Fin (Fintype.card P + 1)) (c : Z)

def event : B.Location := Sum.inl ⟨(j, zBeat Memory.Extraction.last), Sum.inl c⟩

noncomputable def fault := B.draw (fun _ : Unit => {event B j c}) (fun _ _ => pulse) ()

theorem exact_mark (v t) : fault B j c v t =
    if v = .inr (.inl (j, c)) ∧ t = zBeat Memory.Extraction.last then pulse else 0 := by
  have pos : B.table.place (event B j c) = (.inr (.inl (j, c)), zBeat Memory.Extraction.last) :=
    rfl
  split
  · next h =>
      obtain ⟨rfl, rfl⟩ := h
      have e := B.occurs (fun _ : Unit => {event B j c}) (fun _ _ => pulse) () (event B j c)
      rw [ite_eq_left (mem_singleton_self _)] at e
      exact e
  next h =>
    unfold fault draw Plan.draw
    refine ite_eq_right ?_
    simpa only [Reservation.path, map_singleton, mem_singleton, pos, Prod.mk.injEq] using h

def delta (i : Fin (Fintype.card P + 1)) : Z → F2 := if i = j then Pi.single c 1 else 0

theorem scans (i : Fin (Fintype.card P + 1)) :
    zDraw (atRound (fault B j c) i) = readFault (delta j c i) ∧
    xDraw (atRound (fault B j c) i) = 0 := by
  constructor
  · funext v t
    rcases v with d|q <;> rcases t with _|s|_ <;>
      simp [atRound, frameOrder, zDraw, zBeat, exact_mark, readFault, delta,
        Memory.Extraction.last, pulse]
    by_cases hi : i = j <;> by_cases hd : d = c <;> simp [hi, hd] <;> rfl
  funext v t
  cases v <;> simp [xDraw, zBeat, xBeat, atRound, frameOrder, exact_mark]

end Spike

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
