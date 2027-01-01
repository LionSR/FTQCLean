/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Projection

/-!
# A fixed Pauli type at each reserved occurrence

The entire choice of Pauli types precedes the support draw.
An active address always has a nonidentity first-port Pauli
and a zero second port. This is independent noise with spatially
and temporally varying marks. Some marks are invisible to the
computational readout. No location is selected after observing
a syndrome, the support, or the random projection outcomes.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring

open SurfaceComputation.Window FrameDem

open Memory.Extraction

structure PatternOf (P Z : Type) [Fintype P] where
  entry : P → F2
  exit : P → F2
  spot : Fin (Fintype.card P + 1) → Z → Prop

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (M : PatternOf P Z)
    (S : Finset B.Location)

open Classical in
noncomputable def bit : Patch.Node P X Z → Beat → F2
  | .inl (i,q), .inl _ => if i = 0 then M.entry q else if i = Fin.last _ then M.exit q else 0
  | .inr (.inl (j,c)), .inr (.inl (.inr (.inr _))) => if M.spot j c then 1 else 0
  | _, .inr (.inr _) => 1
  | _, _ => 0

def stamp (x : F2) : Stamp := ((x,1 + x),0)

theorem active (x : F2) : (stamp x).1 ≠ 0 := by
  intro h
  have a : x = 0 := congrArg Prod.fst h
  have b : 1 + x = 0 := congrArg Prod.snd h
  rw [a, add_zero] at b
  exact one_ne_zero b

noncomputable def label (e : B.Location) : Stamp :=
  stamp (bit M (B.table.place e).1 (B.table.place e).2)

noncomputable def physical := B.draw id (fun _ => label B M) S

theorem located (e : B.Location) :
    physical B M S (B.table.place e).1 (B.table.place e).2 =
      if e ∈ S then label B M e else 0 := B.occurs id _ S e

theorem exact_support (e : B.Location) :
    (physical B M S (B.table.place e).1 (B.table.place e).2).1 ≠ 0 ↔ e ∈ S := by
  rw [located]
  split
  · next h => exact iff_of_true (active _) h
  next h => exact iff_of_false (fun a => a rfl) h

theorem alternatives (v t) :
    physical B M S v t = 0 ∨ physical B M S v t = stamp (bit M v t) := by
  by_cases h : (v,t) ∈ S.map B.table.place
  · obtain ⟨e,he,p⟩ := mem_map.mp h
    have a := located B M S e
    rw [ite_eq_left he, label, p] at a
    exact Or.inr a
  exact Or.inl (ite_eq_right h)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring
