/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.CutColors
import FTQCLean.Codes.Quantum.ExtractionLimits.SeparatedPieces

/-!
# From isolated pieces to a check-weight estimate

Color each site by the collection of isolated sets containing it. Nearby sites
have identical colors, and each nonempty color class lies inside a small piece.
This avoids choosing an enumeration or imposing a shape on the pieces.
-/

open Finset LocalCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {dist : ι → ι → ℕ}
  {r d R : ℕ} {C : StabCode ι} {M : B → Pauli ι} {A : Finset ι}

/-- At a symmetric separation scale, bounded check weight bounds the logical
dimension of a region made of small pieces, regardless of how many pieces it has. -/
theorem StabCode.IsGeneratedBy.logicalDim_pieces_weight (hM : C.IsGeneratedBy M)
    (hs : ∀ i j, dist i j = dist j i) (hd : C.DistGE d) (ha : Pieces dist r d A)
    (hr : ∀ U V, Disjoint U V → IsSeparated dist r U V → shiftRank C M U V ≤ R) :
    C.logicalDim A ≤ C.checkWeightBound * R := by
  classical
  let c (i : ι) := A.powerset.filter fun U => i ∈ U ∧ IsSeparated dist r U (A \ U)
  have hm {i : ι} {U} : U ∈ c i ↔ U ⊆ A ∧ i ∈ U ∧ IsSeparated dist r U (A \ U) := by
    simp only [c, mem_filter, mem_powerset]
  have hle {i j} (hj : j ∈ A) (hlt : dist i j < r) : c i ⊆ c j := by
    intro U hu
    obtain ⟨hU, hi, he⟩ := hm.mp hu
    exact hm.mpr ⟨hU, Classical.byContradiction (fun hn => hlt.not_ge
      (he i hi j (mem_sdiff.mpr ⟨hj, hn⟩))), he⟩
  obtain ⟨hD, _, G, hG, hw⟩ := C.checkWeightBound_spec
  refine hG.logicalDim_colors hD hw c ?_ ?_
  · intro t
    let F := A.filter fun i => c i = t
    change C.CorrectsErasure F
    by_cases hn : F.Nonempty
    · obtain ⟨i, hi⟩ := hn
      obtain ⟨hi, hi'⟩ := mem_filter.mp hi
      obtain ⟨U, hu, hi, hc, he⟩ := ha i hi
      have ht : U ∈ t := hi' ▸ hm.mpr ⟨hu, hi, he⟩
      have hsub : F ⊆ U := fun j hj => (hm.mp ((mem_filter.mp hj).2.symm ▸ ht)).2.1
      exact StabCode.correctsErasure_of_card_lt hd ((card_le_card hsub).trans_lt hc)
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact correctsErasure_empty
  · intro x
    rw [hG.shiftRank_eq hM]
    apply hr _ _ disjoint_sdiff
    intro i hi j hj
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
    by_contra! hlt
    have he := Subset.antisymm (hle hj hlt) (hle hi (by rwa [hs j i]))
    exact hj' (mem_filter.mpr ⟨hj, by rw [← he]; exact hi'⟩)
