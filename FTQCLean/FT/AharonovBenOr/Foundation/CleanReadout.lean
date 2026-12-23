/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Select
import FTQCLean.FT.AharonovBenOr.Foundation.Majority

/-!
# Lemma 9: determining the logical outcome from the clean marginal

Unlike a correction procedure, the receiver does not know the sparse
support. In a proof one can fix that support, project both classical
strings onto the clean positions, and show that the recursive majority
decoder agrees with any compatible repetition string.
-/

namespace FTQCLean.AharonovBenOr.Labels

/-- Drop the questionable entries, using zero as a placeholder so that
the recursive type is unchanged. -/
def cleanView {m r : Nat} (mask x : Labels m r) : Labels m r :=
  zip (fun absent v => !absent && v) mask x

theorem cleanView_eq_iff {m r : Nat} (mask x y : Labels m r) :
    cleanView mask x = cleanView mask y ↔ Contained (zip Bool.xor x y) mask := by
  induction r with
  | zero =>
      cases x <;> cases y <;> cases mask <;>
        simp [cleanView, zip, Contained] <;> rfl
  | succ r ih =>
      change (fun i => cleanView (mask i) (x i)) =
          (fun i => cleanView (mask i) (y i)) ↔
        ∀ i, Contained (zip Bool.xor (x i) (y i)) (mask i)
      constructor
      · intro h i
        exact (ih _ _ _).mp (congrFun h i)
      · intro h
        funext i
        exact (ih _ _ _).mpr (h i)

theorem cleanView_idem {m r : Nat} (mask x : Labels m r) :
    cleanView mask (cleanView mask x) = cleanView mask x := by
  induction r with
  | zero => cases x <;> cases mask <;> rfl
  | succ r ih =>
      funext i
      exact ih (mask i) (x i)

theorem Sparse.of_contained {m r k : Nat} {s t : Labels m r}
    (ht : Sparse k t) (hst : Contained s t) : Sparse k s := by
  unfold Sparse at ht ⊢
  cases hs : bad k s
  · rfl
  · have hh := hst.bad_mono hs
    rw [ht] at hh
    contradiction

/-- Fixing the mask is only part of the proof. The actual decoder is
`majority x` and is not given the mask. -/
theorem majority_of_cleanView_eq {m r k : Nat} (hradius : 2 * k < m)
    {mask x : Labels m r} {b : Bool} (hs : Sparse k mask)
    (hview : cleanView mask x = cleanView mask (constant b r)) :
    majority x = b :=
  majority_of_sparseDisagreement hradius
    (hs.of_contained ((cleanView_eq_iff mask x _).mp hview))

/-- The fault-free repetition outcomes have disjoint clean views. -/
theorem repetition_cleanView_injective {m r k : Nat} (hradius : 2 * k < m)
    {mask : Labels m r} (hs : Sparse k mask) :
    Function.Injective (fun b => cleanView mask (constant b r)) := by
  intro b c h
  have hb := majority_of_cleanView_eq hradius hs
    (x := cleanView mask (constant b r)) (b := b) (cleanView_idem mask _)
  have hc := majority_of_cleanView_eq hradius hs
    (x := cleanView mask (constant b r)) (b := c) ((cleanView_idem mask _).trans h)
  exact hb.symm.trans hc

end FTQCLean.AharonovBenOr.Labels
