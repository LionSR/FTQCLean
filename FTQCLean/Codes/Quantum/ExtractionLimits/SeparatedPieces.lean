/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ExtractionLimits.LogicalCut

/-!
# Counting logical operators in separated pieces

When every point lies in an isolated piece of size less than the distance, peel off
maximal unions of such pieces of size below the distance. All but the final union
contain at least half the distance in sites. Each step adds at most the largest
shared syndrome rank of a separated cut to the logical dimension.
-/

open Finset

namespace LocalCode

section Pieces

variable {ι : Type*} [DecidableEq ι] {dist : ι → ι → ℕ} {r d : ℕ} {A B : Finset ι}

/-- Every point belongs to an isolated piece with fewer than `d` sites. -/
def Pieces (dist : ι → ι → ℕ) (r d : ℕ) (A : Finset ι) : Prop :=
  ∀ i ∈ A, ∃ U ⊆ A, i ∈ U ∧ U.card < d ∧ IsSeparated dist r U (A \ U)

theorem Pieces.mono (h : Pieces dist r d A) (hb : B ⊆ A) : Pieces dist r d B := by
  intro i hi
  obtain ⟨U, _, hu, hc, hs⟩ := h i (hb hi)
  refine ⟨U ∩ B, inter_subset_right, mem_inter.mpr ⟨hu, hi⟩,
    (card_le_card inter_subset_left).trans_lt hc, ?_⟩
  intro x hx y hy
  obtain ⟨hy, hny⟩ := mem_sdiff.mp hy
  exact hs x (mem_inter.mp hx).1 y (mem_sdiff.mpr
    ⟨hb hy, fun h ↦ hny (mem_inter.mpr ⟨h, hy⟩)⟩)

/-- A maximal union of size below `d` has at least half that size. -/
theorem Pieces.peel (h : Pieces dist r d A) (hd : 0 < d) (ha : d ≤ A.card) :
    ∃ U ⊆ A, d ≤ 2 * U.card ∧ U.card < d ∧ IsSeparated dist r U (A \ U) := by
  classical
  let F := A.powerset.filter fun U ↦ U.card < d ∧ IsSeparated dist r U (A \ U)
  have mem (U : Finset ι) :
      U ∈ F ↔ U ⊆ A ∧ U.card < d ∧ IsSeparated dist r U (A \ U) := by
    simp only [F, mem_filter, mem_powerset]
  have h0 : ∅ ∈ F := (mem _).mpr ⟨empty_subset _, hd, by simp [IsSeparated]⟩
  obtain ⟨U, hU, hmax⟩ := F.exists_max_image card ⟨_, h0⟩
  obtain ⟨hu, hc, hs⟩ := (mem _).mp hU
  refine ⟨U, hu, ?_, hc, hs⟩
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (A \ U).card by
    have := card_sdiff_add_card_eq_card hu
    omega)
  obtain ⟨hi, hni⟩ := mem_sdiff.mp hi
  obtain ⟨T, ht, hit, hct, hst⟩ := h i hi
  have ht' := hmax T ((mem T).mpr ⟨ht, hct, hst⟩)
  have hlt := card_lt_card (show U ⊂ U ∪ T from
    ⟨subset_union_left, fun he ↦ hni (he (mem_union_right U hit))⟩)
  by_contra! hsmall
  apply hlt.not_ge
  refine hmax _ ((mem _).mpr ⟨union_subset hu ht, (card_union_le U T).trans_lt (by omega), ?_⟩)
  intro x hx y hy
  obtain ⟨hy, hny⟩ := mem_sdiff.mp hy
  rcases mem_union.mp hx with h | h
  · exact hs x h y (mem_sdiff.mpr ⟨hy, fun h ↦ hny (mem_union_left T h)⟩)
  · exact hst x h y (mem_sdiff.mpr ⟨hy, fun h ↦ hny (mem_union_right U h)⟩)

end Pieces

end LocalCode

open LocalCode

variable {ι B : Type} [Fintype ι] [DecidableEq ι] {dist : ι → ι → ℕ} {r d R : ℕ}
  {C : StabCode ι} {M : B → Pauli ι} {A : Finset ι}

/-- Logical dimension bound using only separated cuts and the code distance. -/
theorem StabCode.IsGeneratedBy.logicalDim_pieces (hM : C.IsGeneratedBy M)
    (hd : C.DistGE d) (hd' : 0 < d) (ha : Pieces dist r d A)
    (hr : ∀ U V, Disjoint U V → IsSeparated dist r U V → shiftRank C M U V ≤ R) :
    d * C.logicalDim A ≤ 2 * A.card * R := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases he : A.card < d
    · have hc := StabCode.correctsErasure_of_card_lt hd he
      rw [StabCode.isCorrectable_iff_logicalDim_eq_zero.mp
        (StabCode.correctsErasure_iff_symp.mp hc)]
      simp
    obtain ⟨U, hu, hbig, hsmall, hs⟩ := ha.peel hd' (le_of_not_gt he)
    have hne := card_pos.mp (show 0 < U.card by omega)
    have hv := ih (A \ U) (sdiff_ssubset hu hne) (ha.mono sdiff_subset)
    have hc := StabCode.correctsErasure_of_card_lt hd hsmall
    have hl := hM.logicalDim_union_le (disjoint_sdiff (s := U) (t := A))
    rw [union_sdiff_of_subset hu, StabCode.isCorrectable_iff_logicalDim_eq_zero.mp
      (StabCode.correctsErasure_iff_symp.mp hc), zero_add] at hl
    have hl' := hl.trans (Nat.add_le_add_left (hr U (A \ U) disjoint_sdiff hs) _)
    nlinarith only [Nat.mul_le_mul_left d hl', hv, Nat.mul_le_mul_right R hbig,
      congrArg (fun n ↦ 2 * n * R) (card_sdiff_add_card_eq_card hu)]
