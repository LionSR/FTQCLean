/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.QuaternaryTail
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Max

/-!
# Sparse words balanced across coordinates at any prescribed cardinality

Use whole orbits of cyclic permutations until at most one orbit of
space is left. This gives a near-average maximum column weight without
needing divisibility of the desired cardinality by the word length.
-/

open Finset Function

namespace QuaternaryTail

variable {s m l : ℕ}

abbrev Words (s : ℕ) := Finset (Fin s → Letter)

/-- Frequency of nonzero letters in one coordinate. -/
def count (U : Words s) (j : Fin s) := #(U.filter fun x => x j ≠ 0)

private def stable (U : Words s) : Prop :=
  ∀ x ∈ U, ∀ k : Fin s, (fun i => x (k + i)) ∈ U

private theorem core (hs : 0 < s) (hm : m ≤ #(pool s l)) :
    ∃ U : Words s, U ⊆ pool s l ∧ stable U ∧ #U ≤ m ∧ m < #U + s := by
  classical
  let : NeZero s := ⟨hs.ne'⟩
  let F := (pool s l).powerset.filter fun U => stable U ∧ #U ≤ m
  have h₀ : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [stable], by simp⟩⟩
  obtain ⟨U, hu, hmax⟩ := exists_max_image F card h₀
  obtain ⟨hsub, hstable, hu⟩ := mem_filter.mp hu
  refine ⟨U, mem_powerset.mp hsub, hstable, hu, ?_⟩
  by_contra! hd
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_card_lt_card
    (by omega : #U < #(pool s l))
  let V := univ.image (fun k : Fin s => fun i => x (k + i))
  have hv : V ⊆ pool s l := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := mem_image.mp hy
    have he : hammingNorm (fun i => x (k + i)) = hammingNorm x :=
      hammingNorm_comp_equiv (Equiv.addLeft k) x
    exact mem_filter.mpr ⟨mem_univ _, by rw [he]; exact (mem_filter.mp hx).2⟩
  have hst : stable (U ∪ V) := by
    intro y hy k
    rcases mem_union.mp hy with hy | hy
    · exact mem_union_left _ (hstable _ hy _)
    obtain ⟨j, _, rfl⟩ := mem_image.mp hy
    exact mem_union_right _ (mem_image.mpr ⟨j + k, mem_univ _, by simp [add_assoc]⟩)
  have hV : #V ≤ s := card_image_le.trans_eq (by simp)
  have hmem : U ∪ V ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp hsub) hv),
      hst, (card_union_le U V).trans (by omega)⟩
  have hxv : x ∈ V := mem_image.mpr ⟨0, mem_univ _, by simp⟩
  exact (not_lt_of_ge (hmax _ hmem)) (card_lt_card ((ssubset_iff_of_subset subset_union_left).mpr
    ⟨x, mem_union_right _ hxv, hx'⟩))

private theorem count_le [NeZero s] {U : Words s} (hu : stable U) (i j : Fin s) :
    count U i ≤ count U j := by
  refine card_le_card_of_injOn (fun x k => x (i - j + k)) ?_ ?_
  · intro x hx
    obtain ⟨hx, hne⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hu _ hx _, by simpa using hne⟩
  intro x _ y _ he
  funext k
  simpa using congrFun he (k - (i - j))

private theorem core_bound [NeZero s] {U : Words s} (hsub : U ⊆ pool s l) (hu : stable U)
    (j : Fin s) :
    4 * s * count U j + l * #U ≤ 3 * s * #U := by
  have he : s * count U j = ∑ x ∈ U, hammingNorm x := by
    simp only [hammingNorm, card_filter]
    rw [sum_comm]
    have hc (i : Fin s) : count U j = count U i := le_antisymm (count_le hu _ _) (count_le hu _ _)
    calc
      _ = ∑ _i : Fin s, count U j := by simp
      _ = _ := sum_congr rfl fun i _ => (hc i).trans (card_filter _ _)
  have hh := sum_le_sum (s := U) (f := fun x => 4 * hammingNorm x + l) (g := fun _ => 3 * s)
    (fun x hx => (mem_filter.mp (hsub hx)).2)
  rw [sum_add_distrib, ← mul_sum, ← he, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hh
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hh

/-- Simultaneously bound word weights and coordinate counts. The
cost of completing one partial orbit is at most `2s²` in this
unnormalized count. -/
theorem balanced_set (hs : 0 < s) (hl : 4 * l ^ 2 ≤ s) (hm : 28 * m ≤ 4 ^ s) :
    ∃ V : Words s, V ⊆ pool s l ∧ #V = m ∧
      ∀ j, 4 * s * count V j + l * m ≤ 3 * s * m + 2 * s ^ 2 := by
  let : NeZero s := ⟨hs.ne'⟩
  have hm' : m ≤ #(pool s l) := Nat.le_of_mul_le_mul_left
    (hm.trans (pool_lower hs hl)) (by decide)
  obtain ⟨U, hsub, hu, hc, hg⟩ := core hs hm'
  obtain ⟨V, hv, hv', he⟩ := exists_subsuperset_card_eq hsub hc hm'
  refine ⟨V, hv', he, fun j => ?_⟩
  have hw : count V j ≤ count U j + (m - #U) := by
    have ht : V.filter (fun x => x j ≠ 0) ⊆ U.filter (fun x => x j ≠ 0) ∪ (V \ U) := by
      intro x hx
      obtain ⟨hx, hj⟩ := mem_filter.mp hx
      by_cases h : x ∈ U
      · exact mem_union_left _ (mem_filter.mpr ⟨h, hj⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hx, h⟩)
    have hh := (card_le_card ht).trans (card_union_le _ _)
    rwa [card_sdiff_of_subset hv, he] at hh
  have hl' : l ≤ s := by nlinarith
  have hh := core_bound hsub hu j
  have hcost : (s + l) * (m - #U) ≤ 2 * s ^ 2 := by
    exact (Nat.mul_le_mul (show s + l ≤ 2 * s by omega)
      (show m - #U ≤ s by omega)).trans_eq (by ring)
  have hm'' : m = #U + (m - #U) := (Nat.add_sub_of_le hc).symm
  calc
    _ ≤ 4 * s * (count U j + (m - #U)) + l * m := by gcongr
    _ = 4 * s * count U j + l * #U + 3 * s * (m - #U) + (s + l) * (m - #U) := by
      conv_lhs => rhs; rhs; rw [hm'']
      ring
    _ ≤ 3 * s * #U + 3 * s * (m - #U) + 2 * s ^ 2 := by gcongr
    _ = _ := by rw [← mul_add, ← hm'']

/-- Supply indexed words for a code construction, ready to use
without a divisibility hypothesis on `m`. -/
theorem balanced_words (hs : 0 < s) (hl : 4 * l ^ 2 ≤ s) (hm : 28 * m ≤ 4 ^ s) :
    ∃ w : Fin m → Fin s → Letter, Injective w ∧
      (∀ i, 4 * hammingNorm (w i) + l ≤ 3 * s) ∧
      ∀ j, 4 * s * #(univ.filter fun i => w i j ≠ 0) + l * m ≤
        3 * s * m + 2 * s ^ 2 := by
  obtain ⟨V, hv, he, hc⟩ := balanced_set hs hl hm
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe V).trans he)).symm
  let w := fun i => (e i).val
  refine ⟨w, fun _ _ h => e.injective (Subtype.ext h), fun i => ?_, fun j => ?_⟩
  · exact (mem_filter.mp (hv (e i).property)).2
  have hh : #(univ.filter fun i => w i j ≠ 0) = count V j := by
    rw [card_filter, count, card_filter, sum_subtype V (p := fun x => x ∈ V) (fun _ => Iff.rfl)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hh]
  exact hc j

/-- Reserve the zero word for an extra block. Dropping one word
from a balanced set costs at most `3s` in the count bound. -/
theorem nonzero_words (hs : 0 < s) (hl : 4 * l ^ 2 ≤ s) (hm : 28 * (m + 1) ≤ 4 ^ s) :
    ∃ w : Fin m → Fin s → Letter, Injective w ∧ (∀ i, w i ≠ 0) ∧
      (∀ i, 4 * hammingNorm (w i) + l ≤ 3 * s) ∧
      ∀ j, 4 * s * #(univ.filter fun i => w i j ≠ 0) + l * m ≤
        3 * s * m + 2 * s ^ 2 + 3 * s := by
  classical
  obtain ⟨V, hv, he, hc⟩ := balanced_set hs hl hm
  have hle : Fintype.card (Fin m) ≤ Fintype.card ↥(V.erase 0) := by
    rw [Fintype.card_fin, Fintype.card_coe]
    by_cases hz : 0 ∈ V
    · rw [card_erase_of_mem hz]
      omega
    rw [erase_eq_of_notMem hz]
    omega
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le hle
  let w := fun i => (e i).val
  have hi : Injective w := fun _ _ h => e.injective (Subtype.ext h)
  have hmem i := mem_erase.mp (e i).property
  refine ⟨w, hi, fun i => (hmem i).1,
    fun i => (mem_filter.mp (hv (hmem i).2)).2, fun j => ?_⟩
  have hh : #(univ.filter fun i => w i j ≠ 0) ≤ count V j := by
    apply card_le_card_of_injOn w _ hi.injOn
    exact fun i h => mem_filter.mpr ⟨(hmem i).2, (mem_filter.mp h).2⟩
  have ht := Nat.mul_le_mul_left (4 * s) hh
  linarith [hc j]

end QuaternaryTail
