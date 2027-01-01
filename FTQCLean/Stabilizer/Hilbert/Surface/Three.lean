/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Surface.MatchingLoss

/-!
# The open square of distance three

Of the twelve pure masks in each orientation, eight occur in both.
Keep the horizontal masks and the four vertical masks that skip the
middle row. One complementary mask then collides with a horizontal
one. Sliding that turn by a single position resolves the collision.
-/

open Finset Matrix CSSCode

namespace HGP.OpenPatch.Three

open Edmonds

private abbrev I := Index 2 2 2
private abbrev Mask := Finset (Qubit 2 2)

private def keep : I → Bool
  | .inl _ => true
  | .inr P => decide (1 ∉ P.val.cols)

private def chosen := univ.filter (fun i : I => keep i)

private def first : Mask := {.inl (0, 0), .inl (2, 1)}
private def revised : Mask := {.inr (1, 0), .inl (1, 0)}

private def other (P : I) := if Index.plain P = first then revised else Index.mixed P

private theorem revised_split : Split revised :=
  ⟨.inr (1, 0), by decide, .inl (1, 0), by decide, by decide⟩

private theorem revised_pair : s(first, revised) ∈ bendGraph (code 2 2) 2 := by
  rw [edge_iff (by decide) (by decide) (by decide)]
  refine ⟨⟨by decide, by decide, ?_, revised_split.offLine, ?_⟩, .inr ?_⟩
  · exact ⟨.inl (0, 0), by decide, .inl (2, 1), by decide, by unfold Separated; decide⟩
  · have h : ¬ Split first := by
      unfold Split
      decide
    simp [h, revised_split]
  · rw [Turn.bendIn_iff (by decide)]
    exact ⟨by decide, ⟨0, false, 1⟩, by decide⟩

private theorem size : chosen.card = 16 := by decide +kernel

private theorem image_card : ((univ : Finset I).image Index.plain).card = 16 := by decide +kernel

private theorem left_inj : Set.InjOn Index.plain (chosen : Set I) := by
  apply card_image_iff.mp
  rw [size]
  decide +kernel

private theorem right_inj : Set.InjOn other chosen := by
  apply card_image_iff.mp
  rw [size]
  decide +kernel

theorem matching : matchingNumber (bendGraph (code 2 2) 2) = 16 := by
  refine le_antisymm ((Index.matching_le le_rfl le_rfl le_rfl).trans_eq image_card) ?_
  rw [← size]
  refine le_matchingNumber_of_pairs chosen Index.plain other left_inj right_inj ?_ ?_
  · intro P _ Q _ h
    apply Index.plain_nonsplit P
    rw [h, other]
    split
    · exact revised_split
    · exact Index.mixed_split Q le_rfl
  · intro P _
    rw [other]
    split
    · rename_i h
      rw [h]
      exact revised_pair
    · exact Index.paired le_rfl le_rfl le_rfl P

end HGP.OpenPatch.Three

/-- The distance-three open square has 18 straight losses and a
matching contribution of 16. -/
theorem leadingRisk_surfaceCode_three :
    (surfaceCode 2).toStabCode.leadingRisk 2 = 34 := by
  rw [surfaceCode, HGP.leadingRisk_eq (HGP.OpenPatch.distance_layer (t := 2) le_rfl le_rfl)
    le_rfl le_rfl, HGP.OpenPatch.straight_loss le_rfl le_rfl le_rfl,
    HGP.OpenPatch.Three.matching]
  norm_num [HGP.rectangularMultiplicity, Nat.choose]
