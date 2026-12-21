/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceWindowReadMark
import FTQCLean.FT.SurfaceTrellisToggle
import FTQCLean.FT.SurfaceTrellisExchange

/-!
# An independent block of actual preparation readout gates

The b Bernoulli variables are the first b Z-readout locations
at one spatial check. At every other port replacement leaves
the ledger unchanged. At the chosen port the bit has exactly
the XOR difference of the old and new first-port X marks.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open Memory.Extraction (Stamp Plan Reservation atRound frameOrder zBeat toggle)
open ToggleLaw (region)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

namespace Column

variable {b : ℕ} (hw : b ≤ Fintype.card P + 1) (c : Z)

def addresses : Fin b ↪ B.Location where
  toFun j := Spike.event B (j.castLE hw) c
  inj' := by
    intro i j h
    have e := congrArg B.table.place h
    change ((Sum.inr (Sum.inl (i.castLE hw, c)) : Node P X Z), _) =
      (Sum.inr (Sum.inl (j.castLE hw, c)), _) at e
    exact Fin.ext (congrArg (fun t : Fin (Fintype.card P + 1) => t.val)
      (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj (Prod.mk.inj e).1))).1)

abbrev Support := Finset B.Location

noncomputable def noise (S : Support B) := B.draw id (fun _ _ => pulse) S

variable (S : Support B) (R : Finset (Fin b))

noncomputable def reset := ToggleLaw.replace (addresses B hw c) S R

noncomputable def diff (i : Fin b) : F2 :=
  (if addresses B hw c i ∈ S then 1 else 0) + if i ∈ R then 1 else 0

theorem signal (i : Fin b) :
    atRound (noise B (reset B hw c S R)) (i.castLE hw) (.inr (.inl c))
      (zBeat Memory.Extraction.last) =
    atRound (noise B S) (i.castLE hw) (.inr (.inl c)) (zBeat Memory.Extraction.last) +
      ((diff B hw c S R i, 0), 0) := by
  have e (A : Support B) :
      atRound (noise B A) (i.castLE hw) (.inr (.inl c)) (zBeat Memory.Extraction.last) =
        if addresses B hw c i ∈ A then pulse else 0 :=
    B.occurs id (fun _ _ => pulse) A (addresses B hw c i)
  rw [e, e, reset]
  simp only [ToggleLaw.at_entry]
  unfold diff
  split_ifs <;> rfl

private theorem branch {a b : Prop} {d : Decidable a} {e : Decidable b}
    {x y : Stamp} (h : a ↔ b) : @ite Stamp a d x y = @ite Stamp b e x y :=
  @ite_cond_congr Stamp a b d e x y (propext h)

theorem rest (i : Fin b) (v : Memory.Extraction.Vertex P Z X) (t : Memory.Extraction.Beat)
    (h : ¬ (v = .inr (.inl c) ∧ t = zBeat Memory.Extraction.last)) :
    atRound (noise B (reset B hw c S R)) (i.castLE hw) v t =
    atRound (noise B S) (i.castLE hw) v t := by
  let loc := (frameOrder P Z X (Fintype.card P) (.inl (i.castLE hw, v)), t)
  have e (l : B.Location) (eq : B.table.place l = loc) : l ∉ region (addresses B hw c) := by
    intro hl
    obtain ⟨j, _, rfl⟩ := mem_map.mp hl
    change (frameOrder P Z X (Fintype.card P) (.inl (j.castLE hw, .inr (.inl c))),
      zBeat Memory.Extraction.last) = _ at eq
    obtain ⟨a, u⟩ := Prod.mk.inj eq
    exact h ⟨(Prod.mk.inj (Sum.inl.inj ((frameOrder _ _ _ _).injective a))).2.symm, u.symm⟩
  have same : loc ∈ (reset B hw c S R).map B.table.place ↔ loc ∈ S.map B.table.place := by
    simp only [mem_map]
    exact exists_congr fun l => and_congr_left fun eq => ToggleLaw.off _ _ _ (e l eq)
  simp only [atRound, noise, draw, Plan.draw, Reservation.path, id_eq]
  exact branch same

end Column

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
