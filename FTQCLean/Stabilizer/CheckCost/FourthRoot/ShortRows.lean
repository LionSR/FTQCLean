/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Classes
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Exchange

/-!
# Few short checks near an efficient peak

The neighbors of a row at the peak must meet it again.
If the row has weight two, all these neighbors have to
meet it on a single other site.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}

theorem opponents_ge {j : κ} (hj : j ∈ active g i) :
    2 * narrow g i ≤ #(opponents g i j) := by
  classical
  have h := Frame.xyz g i
  have := h.min_le
  have := h.rotate.min_le
  have := h.rotate.rotate.min_le
  rw [h.cover, mem_union, mem_union] at hj
  rcases hj with (hj | hj) | hj
  · rw [h.oppA j hj, card_union_of_disjoint h.bc]
    omega
  · rw [h.oppB j hj, card_union_of_disjoint h.ac]
    omega
  rw [h.oppC j hj, card_union_of_disjoint h.ab]
  omega

/-- Charge a short row meeting `p` to the excess outside `p`. -/
theorem short_row_charge (ho : ∀ j k, form (g j) (g k) = 0) (p : ι)
    {j : κ} (hj : j ∈ active g p) (hw : weight (g j) ≤ 2) :
    2 * narrow g p ≤ (∑ i ∈ univ.erase p, excess g i) + 3 := by
  classical
  let V := (support (g j)).erase p
  have hV : #V ≤ 1 := by
    unfold V
    rw [card_erase_of_mem (mem_filter.mp hj).2]
    unfold weight at hw
    omega
  have h : opponents g p j ⊆ V.biUnion (active g) := by
    intro k hk
    obtain ⟨i, hi, hc⟩ := another g ho (mem_opponents.mp hk)
    have hji := (mem_filter.mp (cross_active hc)).2
    rw [cross_comm] at hc
    exact mem_biUnion.mpr ⟨i, mem_erase.mpr ⟨hi, hji⟩, cross_active hc⟩
  have hv : ∑ i ∈ V, excess g i ≤ ∑ i ∈ univ.erase p, excess g i := by
    apply sum_le_sum_of_subset
    exact erase_subset_erase p (subset_univ _)
  refine (opponents_ge hj).trans ((card_le_card h).trans (card_biUnion_le.trans ?_))
  have hm : ∑ i ∈ V, #(active g i) ≤ ∑ i ∈ V, (excess g i + 3) := by
    refine sum_le_sum fun i _ => ?_
    change siteLoad g i ≤ siteLoad g i - 3 + 3
    omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hm
  omega

/-- A concentrated peak forces all short checks off the peak. -/
theorem few_short (ho : ∀ j k, form (g j) (g k) = 0) (p : ι)
    (hb : (∑ i ∈ univ.erase p, excess g i) + 3 < 2 * narrow g p) :
    #(shortSites g) + 2 * siteLoad g p ≤ 2 * Fintype.card κ := by
  classical
  let V := univ.filter fun j => weight (g j) ≤ 2
  have hv : Disjoint V (active g p) :=
    disjoint_left.mpr fun _ hj ha => hb.not_ge (short_row_charge ho _ ha (mem_filter.mp hj).2)
  have hm := card_le_univ (V ∪ active g p)
  rw [card_union_of_disjoint hv] at hm
  have hh : #(shortSites g) ≤ ∑ _ ∈ V, 2 :=
    card_biUnion_le.trans (sum_le_sum fun _ hj => (mem_filter.mp hj).2)
  rw [sum_const, smul_eq_mul] at hh
  change #V + siteLoad g p ≤ _ at hm
  omega

end Symp.Checks.Corners
