/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Locality.LogicalRegions

/-!
# Cuts of minimal logical regions

For a monotone cost criterion on error supports, recovery has
an exact threshold. On each partition of each logical region
it must exclude at least one side. One can forbid the less
likely side independently for every partition.
-/

open Finset

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {Q : QCode (∀ i, X i)} {S T : Finset ι}

/-- For a downward closed support family, simultaneous recovery
is equivalent to excluding at least one side of every cut. -/
theorem corrects_lowerSet_iff {R : Set (Finset ι)} (hr : IsLowerSet R) :
    Q.Corrects (regionErrors X R) ↔
      ∀ C ∈ Q.logicalRegions, ∀ U ⊆ C, U ∉ R ∨ C \ U ∉ R := by
  rw [corrects_regions_iff]
  constructor
  · intro h C hc U hu
    by_contra! hn
    exact h U hn.1 _ hn.2 C hc (union_sdiff_of_subset hu).ge
  · intro h S hs T ht C hc hu
    have he : C \ (C ∩ S) ⊆ T := by
      rw [sdiff_inter_self_left]
      intro i hi
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      exact (mem_union.mp (hu hi)).resolve_left hn
    exact (h C hc _ inter_subset_left).elim
      (fun ha => ha (hr inter_subset_right hs)) (fun ha => ha (hr he ht))

/-- A family of forbidden subsets certifies simultaneous recovery
exactly when it blocks at least one side of every cut. -/
theorem corrects_avoiding_iff (F : BadFamily ι) :
    Q.Corrects (regionErrors X {S | F.Avoiding S}) ↔
      ∀ C ∈ Q.logicalRegions, ∀ U ⊆ C, ¬ F.Avoiding U ∨ ¬ F.Avoiding (C \ U) :=
  corrects_lowerSet_iff (fun _ _ h hs => BadFamily.Avoiding.mono hs h)

/-- Universal recovery if every logical region has strictly
less than half its sites faulty. -/
theorem corrects_halfBad (Q : QCode (∀ i, X i)) :
    Q.Corrects (regionErrors X {S | (BadFamily.halfBad Q.logicalRegions).Avoiding S}) := by
  apply (corrects_avoiding_iff _).mpr
  intro C hc U hu
  by_cases h : #C ≤ 2 * #U
  · exact Or.inl ((BadFamily.not_avoiding_halfBad_iff ..).mpr
      ⟨C, hc, by rwa [inter_eq_right.mpr hu]⟩)
  · refine Or.inr ((BadFamily.not_avoiding_halfBad_iff ..).mpr ⟨C, hc, ?_⟩)
    rw [inter_eq_right.mpr sdiff_subset, card_sdiff_of_subset hu]
    omega

/-- **Optimal support cutoff.** A capacity `c S` decreases as
sites are added. Recovery of every support of capacity above `r`
is possible exactly when the smaller capacity of every cut of
every logical region is at most `r`. -/
theorem corrects_cutoff_iff {c : Finset ι → ℝ} (hc : Antitone c) (r : ℝ) :
    Q.Corrects (regionErrors X {S | r < c S}) ↔
      ∀ C ∈ Q.logicalRegions, ∀ U ⊆ C, min (c U) (c (C \ U)) ≤ r := by
  rw [corrects_lowerSet_iff (fun _ _ h hs => lt_of_lt_of_le hs (hc h))]
  simp only [Set.mem_ofPred_eq, not_lt, min_le_iff]

end QCode
