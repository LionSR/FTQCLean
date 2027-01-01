/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Preparation.Replace

/-!
# Forcing a column of effective flips in the physical patch

The effect of all other faults can be arbitrary. For each hit
there is exactly one choice of the physical readout flag making
that effective flip one. All other checks at these times keep
their original effective flips.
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

open Memory.Extraction (response Round)
open FrameDem

variable (S : Support B) (R : Finset (Fin b))

theorem touched (i : Fin b) :
    atRound (noise B (reset B hw c S R)) (i.castLE hw) =
      toggle (Pi.single c (diff B hw c S R i)) (atRound (noise B S) (i.castLE hw)) := by
  funext v t
  have a := rest B hw c S R i v t
  rcases v with q|z|x
  · exact a (by simp)
  · rcases t with _|(_|j|u)|j
    · exact a (by simp [zBeat])
    · exact a (by simp [zBeat, Memory.Extraction.last])
    · exact a (by simp [zBeat, Memory.Extraction.last])
    · cases u
      by_cases e : z = c
      · subst z
        simp only [toggle, Pi.single_eq_same]
        exact signal B hw c S R i
      rw [a (by simp [e])]
      simp [toggle, e, zBeat, Memory.Extraction.last]
    exact a (by simp [zBeat])
  exact a (by simp)

noncomputable def flips (i : Fin b) :=
  flip (B.R.xHistory (noise B S)) (i.castLE hw)

theorem changed (i : Fin b) :
    flips B hw (reset B hw c S R) i =
      flips B hw S i + Pi.single c (diff B hw c S R i) := by
  rw [flips, flips, Round.z_report, Round.z_report, touched]
  exact (response _ _ _).fz

def full := ∀ i : Fin b, flips B hw S i c = 1

theorem forced : ∃ R, full B hw c (reset B hw c S R) := by
  refine ⟨univ.filter fun i =>
    flips B hw S i c = (if addresses B hw c i ∈ S then 1 else 0), ?_⟩
  intro i
  rw [changed, Pi.add_apply, Pi.single_eq_same]
  simp only [diff, mem_filter, mem_univ, true_and]
  rcases F2.eq_zero_or_eq_one (flips B hw S i c) with h|h <;>
    by_cases e : addresses B hw c i ∈ S <;> simp [e, h]
  rfl

theorem apart (q : Z) (h : c ≠ q) :
    full B hw q (reset B hw c S R) ↔ full B hw q S := by
  unfold full
  simp [changed, Ne.symm h]

end Column

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
