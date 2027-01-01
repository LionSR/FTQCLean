/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.Pair
import FTQCLean.FT.Surface.Loader.Clean

/-!
# A shorter pair when the tips would overlap

A final logical X is sufficient at distances no larger than
twice the tip length. No special readout pattern is required
and there are no extra rounds.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row

open SurfaceComputation.Window FrameDem

open Wiring

variable {m : ℕ} (S : Finset (Site m))

def lastOnly (m : ℕ) : PatternOf (Qubit m m) (RZ m m) where
  entry := 0
  exit := xL m m
  spot := fun _ _ => False

noncomputable def short (m : ℕ) := tips (square m) (lastOnly m)

theorem short_card (m : ℕ) : (short m).card = m + 1 := by
  have e : F2.support (0 : Qubit m m → F2) = ∅ := by ext; simp [F2.mem_support]
  have a : left m 0 = 0 := by
    funext q
    cases q <;> simp [left]
  have r := (lengths (m := m) 0 (by omega)).2
  rw [right, a, add_zero, Nat.sub_zero] at r
  rw [short, tips]
  simp only [lastOnly, e, map_empty, empty_union, card_map, F2.card_support, r]

theorem short_ends (h : short m ⊆ S) : Ends (square m) (lastOnly m) S := by
  constructor
  · intro q a
    exact (a rfl).elim
  intro q a
  exact h (mem_union_right _ (mem_map.mpr ⟨q,F2.mem_support.mpr a,rfl⟩))

noncomputable def endDraw := Wiring.physical (square m) (lastOnly m) S

theorem end_content (b : ℕ) (h : short m ⊆ S) :
    Content (square m) b (endDraw S) (xL m m) := by
  intro s r hs
  have e : r = 0 := by
    rw [observed _ _ _ (short_ends S h) hs]
    funext i c
    simp [lastOnly,spikes]
  have a : final ((square m).R.xHistory (endDraw S)) = 0 + xL m m :=
    Wiring.output (square m) (lastOnly m) S (short_ends S h)
  rw [e, a, zero_record, zero_add, zero_add]

theorem end_plain (b : ℕ) :
    Content (square m) b (endDraw (S \ short m)) 0 := by
  intro s r hs
  have e : r = 0 := by
    rw [plain_record (square m) (lastOnly m) S hs]
    funext i c
    simp [lastOnly,spikes]
  have a : final ((square m).R.xHistory (endDraw (S \ short m))) = 0 :=
    final_clear (square m) (lastOnly m) S
  rw [e,a,add_zero,zero_record]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Row
