/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Locality.LogicalCuts

/-!
# Nonuniform bounds for simultaneous recovery

For each partition of each minimal logical region, forbid
the side with lower joint fault probability bound. A pivot
allows one to visit each unordered cut only once. Repeated
witnesses disappear in the union before any probability bound.

The construction uses no independence or geometry.
-/

open Finset

namespace BadFamily

variable {ι : Type*} [DecidableEq ι]

/-- Break ties by forbidding the side away from the pivot. -/
noncomputable def rarer (p : ι → ℝ) (C U : Finset ι) : Finset ι :=
  if ∏ i ∈ U, p i ≤ ∏ i ∈ C \ U, p i then U else C \ U

/-- One forbidden subset per cut, with duplicates removed.
Choose `r C ∈ C` to avoid counting the same cut twice. -/
noncomputable def cutWitnesses (F : BadFamily ι) (p : ι → ℝ) (r : Finset ι → ι) : BadFamily ι :=
  F.biUnion fun C => (C.erase (r C)).powerset.image (rarer p C)

theorem cutWitnesses_blocks {F : BadFamily ι} (p : ι → ℝ) (r : Finset ι → ι)
    {C U : Finset ι} (hc : C ∈ F) (hu : U ⊆ C) :
    U ∈ F.cutWitnesses p r ∨ C \ U ∈ F.cutWitnesses p r := by
  have h (V : Finset ι) (hv : V ⊆ C) (hr : r C ∉ V) :
      V ∈ F.cutWitnesses p r ∨ C \ V ∈ F.cutWitnesses p r := by
    have ht : rarer p C V ∈ F.cutWitnesses p r :=
      mem_biUnion.mpr ⟨C, hc, mem_image.mpr
        ⟨V, mem_powerset.mpr (subset_erase.mpr ⟨hv, hr⟩), rfl⟩⟩
    unfold rarer at ht
    split at ht
    · exact Or.inl ht
    · exact Or.inr ht
  by_cases hr : r C ∈ U
  · have ht := h (C \ U) sdiff_subset (fun he => (mem_sdiff.mp he).2 hr)
    rw [Finset.sdiff_sdiff_eq_self hu] at ht
    exact ht.symm
  · exact h U hu hr

theorem enumerator_cutWitnesses_le (F : BadFamily ι) {p : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (r : Finset ι → ι) :
    (F.cutWitnesses p r).enumerator p ≤
      ∑ C ∈ F, ∑ U ∈ (C.erase (r C)).powerset, min (∏ i ∈ U, p i) (∏ i ∈ C \ U, p i) := by
  have h (T : Finset ι) : 0 ≤ ∏ i ∈ T, p i := prod_nonneg fun i _ => hp i
  apply (sum_biUnion_le_sum_of_nonneg _ _ _ h).trans
  refine sum_le_sum fun C _ => (sum_image_le_sum_of_nonneg _ _ _ h).trans_eq ?_
  refine sum_congr rfl fun U _ => ?_
  unfold rarer
  split <;> rename_i he
  · exact (min_eq_left he).symm
  · exact (min_eq_right (le_of_not_ge he)).symm

end BadFamily

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Q : QCode (∀ i, X i)} {S T : Finset ι}

/-- One universal exact recovery for the retained support family,
with a local-stochastic error bound for arbitrary nonuniform rates. -/
theorem corrects_cutWitnesses (Q : QCode (∀ i, X i)) (r : Finset ι → ι) (p : ι → ℝ) :
    let F := Q.logicalRegions.cutWitnesses p r
    Q.Corrects (regionErrors X {S | F.Avoiding S}) ∧
      ∀ w, IsLocalStochastic w p →
        ∑ S with ¬ F.Avoiding S, w S ≤
          ∑ C ∈ Q.logicalRegions, ∑ U ∈ (C.erase (r C)).powerset,
            min (∏ i ∈ U, p i) (∏ i ∈ C \ U, p i) := by
  refine ⟨(corrects_avoiding_iff _).mpr ?_, fun w hw =>
    (BadFamily.prob_not_avoiding_le hw _).trans
      (BadFamily.enumerator_cutWitnesses_le _ hw.rate_nonneg _)⟩
  intro C hc U hu
  exact (BadFamily.cutWitnesses_blocks p r hc hu).imp
    (fun hm h => h _ hm (Subset.refl _)) (fun hm h => h _ hm (Subset.refl _))

end QCode
