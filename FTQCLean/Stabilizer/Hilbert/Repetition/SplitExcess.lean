/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Repetition.VisibleSites
import FTQCLean.Classical.Designs.Combinatorial

/-!
# Quantitative penalty for high-degree sites

For each column of weight at least three, choose three checks through
it. Any critical set avoiding that column and marking the rest of
these checks pays for two extra splits. Since the local estimate is
additive, the patterns counted for different sites may overlap.
-/

open Finset Matrix CSSCode

namespace HGP.RepBasis

variable {m d t : ℕ} {H K : Matrix (Fin m) (Fin (m + 1)) F2}
  {w : ℕ} {j : Fin (m + 1)}

/-- Columns with at least three incident checks. -/
def high (K : Matrix (Fin m) (Fin (m + 1)) F2) :=
  univ.filter fun j => 3 ≤ hammingNorm (K.col j)

private theorem count_determined (hw : K.RowWeightLe (w + 1)) (ht : 3 * w ≤ t) (hm : t ≤ m)
    (hj : j ∈ high K) : (m - 3 * w).choose (t - 3 * w) ≤
      #{C ∈ univ.powersetCard t | j ∈ determined K C} := by
  classical
  obtain ⟨R, hR, hc⟩ := exists_subset_card_eq (mem_filter.mp hj).2
  let A (s : Fin m) := (univ.filter fun i => K s i ≠ 0).erase j
  have hr (s) (hs : s ∈ R) : K s j ≠ 0 := (mem_filter.mp (hR hs)).2
  have ha (s) (hs : s ∈ R) : (A s).card ≤ w := by
    unfold A
    have hs' : j ∈ univ.filter (fun i => K s i ≠ 0) := mem_filter.mpr ⟨mem_univ _, hr s hs⟩
    rw [card_erase_of_mem hs']
    exact Nat.sub_le_iff_le_add.mpr (hw s)
  have hb := card_biUnion_le_card_mul R A w ha
  rw [hc] at hb
  have he : R.biUnion A ⊆ univ.erase j := by
    intro i hi
    obtain ⟨s, _, hs⟩ := mem_biUnion.mp hi
    exact mem_erase.mpr ⟨(mem_erase.mp hs).1, mem_univ _⟩
  have hu : (univ.erase j).card = m := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  obtain ⟨U, hU, hV, hW⟩ := exists_subsuperset_card_eq he hb (by rw [hu]; omega)
  have hcount := Designs.card_between hV (t := t) (by omega)
  rw [hu, hW] at hcount
  rw [← hcount]
  refine card_le_card ?_
  intro C h
  obtain ⟨hC, hC', hcard⟩ := mem_filter.mp h
  have hn : j ∉ C := fun h' => notMem_erase _ _ (mem_powerset.mp hC h')
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard⟩,
    mem_filter.mpr ⟨mem_univ _, hn, hc ▸ ?_⟩⟩
  refine card_le_card ?_
  intro s hs
  refine mem_filter.mpr ⟨mem_univ _, hr _ hs, fun i hi hi' => ?_⟩
  exact hC' (hU (mem_biUnion.mpr ⟨s, hs, mem_erase.mpr ⟨hi', mem_filter.mpr ⟨mem_univ _, hi⟩⟩⟩))

private theorem total_determined (hw : K.RowWeightLe (w + 1)) (ht : 3 * w ≤ t) (hm : t ≤ m) :
    (high K).card * (m - 3 * w).choose (t - 3 * w) ≤
      ∑ C ∈ univ.powersetCard t, (determined K C).card := by
  let P := (univ : Finset (Fin (m + 1))).powersetCard t
  let f (j) := #{C ∈ P | j ∈ determined K C}
  have he : (high K).card * (m - 3 * w).choose (t - 3 * w) ≤ ∑ j ∈ high K, f j := by
    simpa using sum_le_sum (s := high K) fun _ hj => count_determined hw ht hm hj
  refine (he.trans (sum_le_sum_of_subset (subset_univ _))).trans (le_of_eq ?_)
  simp only [f, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun C _ => ?_
  simp

/-- The correction is at least linear in the number of high-degree
sites for fixed row weight and large `m`, relative to the central
binomial coefficient. -/
theorem split_excess (k : RepBasis K) (hw : K.RowWeightLe (w + 1)) (ht : 3 * w ≤ t)
    (ht' : 2 ≤ t) (hm : m + 1 = 2 * t - 1) :
    m * (m + 1).choose t + 2 * ((high K).card * (m - 3 * w).choose (t - 3 * w)) ≤
      (splitMasks K (m + 1) t).card := by
  have hh := total_determined hw ht (by omega)
  have hc : m * (m + 1).choose t =
      ∑ _C ∈ (univ : Finset (Fin (m + 1))).powersetCard t, m := by
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hh) _) ?_
  rw [hc, mul_sum, ← sum_add_distrib, sum_splits]
  exact sum_le_sum fun _ h => k.splits_of_determined (mem_powersetCard.mp h).2 hm

end HGP.RepBasis
