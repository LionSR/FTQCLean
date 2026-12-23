/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.CleanReadout
import FTQCLean.FT.AharonovBenOr.Foundation.Probability

/-!
# Equality of the complete logical-output law from equal clean marginals

The published Lemma 10 (preprint Lemma 9) first passes to diagonal
classical laws. Given equality of those marginal laws, this file proves
equality of the joint decoded output law, including correlated outputs.
The proof neither factors the distribution over outputs nor conditions on
a likely set of histories.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr

variable {ι Ω : Type} {m r k : Nat}

/-- The clean view acts coordinatewise but is an observable on all
output blocks jointly. -/
def view (mask x : ι → Labels m r) : ι → Labels m r :=
  fun i => Labels.cleanView (mask i) (x i)

/-- The code's terminal classical repetition word. -/
def repeated (r : Nat) (b : ι → Bool) : ι → Labels m r :=
  fun i => Labels.constant (b i) r

theorem decoded_of_view_eq (hradius : 2 * k < m)
    {mask x : ι → Labels m r} {b : ι → Bool}
    (hs : ∀ i, Labels.Sparse k (mask i)) (h : view mask x = view mask (repeated r b)) :
    (fun i => Labels.majority (x i)) = b :=
  funext (fun i => Labels.majority_of_cleanView_eq hradius (hs i) (congrFun h i))

theorem view_repeated_injective (hradius : 2 * k < m)
    {mask : ι → Labels m r} (hs : ∀ i, Labels.Sparse k (mask i)) :
    Function.Injective (fun b : ι → Bool => view mask (repeated r b)) :=
  fun _ _ h => funext (fun i => Labels.repetition_cleanView_injective hradius (hs i) (congrFun h i))

variable [Fintype ι] [DecidableEq ι] [Fintype Ω]

private theorem exists_repeated_of_pos
    {mask : ι → Labels m r} {x : Ω → ι → Labels m r}
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {p : (ι → Bool) → ℝ}
    (hview : ∀ y, eventMass w (fun ω => view mask (x ω) = view mask y) =
      eventMass p (fun b => view mask (repeated r b) = view mask y))
    (ω : Ω) (hω : 0 < w ω) :
    ∃ b, view mask (x ω) = view mask (repeated r b) := by
  classical
  by_contra hn
  let v := view mask (x ω)
  have he : eventMass p (fun b => view mask (repeated r b) = v) = 0 := by
    unfold eventMass
    suffices h : (univ.filter (fun b : ι → Bool =>
        view mask (repeated r b) = v)) = ∅ by simp [h]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact hn ⟨b, (Finset.mem_filter.mp hb).2.symm⟩
  have hwle : w ω ≤ eventMass w (fun ω' => view mask (x ω') = v) := by
    unfold eventMass
    exact Finset.single_le_sum (fun a _ => hw a) (by simp [v])
  rw [hview (x ω), he] at hwle
  exact not_lt_of_ge hwle hω

/-- If the joint output distribution after discarding the sparse mask
equals that of the ideal repetition law, then recursive majority returns
exactly the ideal logical law. The decoder does not know the mask. -/
theorem decodedLaw_eq_of_clean_marginal (hradius : 2 * k < m)
    {mask : ι → Labels m r} (hs : ∀ i, Labels.Sparse k (mask i))
    {x : Ω → ι → Labels m r} {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {p : (ι → Bool) → ℝ}
    (hview : ∀ y, eventMass w (fun ω => view mask (x ω) = view mask y) =
      eventMass p (fun b => view mask (repeated r b) = view mask y))
    (b : ι → Bool) :
    eventMass w (fun ω => (fun i => Labels.majority (x ω i)) = b) = p b := by
  classical
  calc
    _ = eventMass w (fun ω => view mask (x ω) = view mask (repeated r b)) := by
      unfold eventMass
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hz : w ω = 0
      · simp [hz]
      · obtain ⟨c, hc⟩ := exists_repeated_of_pos hw hview ω
          (lt_of_le_of_ne (hw ω) (Ne.symm hz))
        have hd := decoded_of_view_eq hradius hs hc
        have hiff : (fun i => Labels.majority (x ω i)) = b ↔
            view mask (x ω) = view mask (repeated r b) := by
          exact ⟨fun h =>
            hc.trans (congrArg (fun z => view mask (repeated r z)) (hd.symm.trans h)),
            decoded_of_view_eq hradius hs⟩
        simp [hiff]
    _ = eventMass p (fun c => view mask (repeated r c) = view mask (repeated r b)) := hview _
    _ = p b := by
      have hiff (c : ι → Bool) :
          view mask (repeated r c) = view mask (repeated r b) ↔ c = b :=
        (view_repeated_injective hradius hs).eq_iff
      simp [eventMass, hiff, Finset.sum_filter]

end FTQCLean.AharonovBenOr
