/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Decoder.Contacts

/-!
# Effective X data and Z report flips in every round

Both native scans use a single physical support draw. The proof
never restricts the effective Z history of this same draw.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring

open SurfaceComputation.Window FrameDem

open Memory.Extraction

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (M : PatternOf P Z)
    (S : Finset B.Location)
    (i : Fin (Fintype.card P + 1))

theorem x_slots (v : Patch.Node P X Z) (t : Memory.Extraction.Pulse) :
    (physical B M S v (xBeat t)).1.2 = 0 ∧
    (physical B M S v (xBeat t)).2.2 = 0 := by
  rcases alternatives B M S v (xBeat t) with h|h
  · rw [h]
    exact ⟨rfl,rfl⟩
  have a : bit M v (xBeat t) = 1 := by
    rcases v with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rfl
  simp [h, a, stamp, CharTwo.add_self_eq_zero]

theorem z_slots (v : Patch.Node P X Z) (t : Memory.Extraction.Pulse) (ht : t ≠ last) :
    (physical B M S v (zBeat t)).1.1 = 0 ∧
    (physical B M S v (zBeat t)).2.1 = 0 := by
  rcases alternatives B M S v (zBeat t) with h|h
  · rw [h]
    exact ⟨rfl,rfl⟩
  have a : bit M v (zBeat t) = 0 := by
    rcases t with _|t|u
    · rcases v with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rfl
    · rcases v with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> rfl
    exact (ht rfl).elim
  simp [h, a, stamp]

theorem both_scans :
    let g := atRound (physical B M S) i
    (B.R.sx.frame (xDraw g)).z = 0 ∧ (B.R.sz.frame (zDraw g)).x = 0 ∧
      (B.R.sz.frame (zDraw g)).flip = spikes B M S i := by
  intro g
  constructor
  · apply rotated
    rintro (c|q) t <;> exact x_slots B M S _ t
  refine ordinary _ _ _ ?_ ?_ (at_readout B M S i)
  · rintro (c|q) t ne <;> exact z_slots B M S _ t ne
  intro q
  change (physical B M S (.inl (i.castSucc,q)) (zBeat last)).1.1 = 0
  rcases alternatives B M S (.inl (i.castSucc,q)) (zBeat last) with h|h <;> rw [h] <;> rfl

theorem measured :
    flip (B.R.xHistory (physical B M S)) i = spikes B M S i := by
  obtain ⟨a,_,d⟩ := both_scans B M S i
  rw [Round.z_report, Round.zFlip, a, d, Matrix.mulVec_zero, add_zero]

theorem datum (ends : Ends B M S) :
    data (B.R.xHistory (physical B M S)) i.castSucc = if i = 0 then M.entry else 0 := by
  obtain ⟨a,d,_⟩ := both_scans B M S i
  rw [Round.x_data, Round.dataX, Round.scanX, a, d, zero_add, zero_add, at_entry B M S i ends]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Wiring
