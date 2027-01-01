/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.PowerSelection

/-!
# Long commuting selections at a prescribed divisibility

A consequence of the polynomial zero-sum test, with no lower
cutoff on the requested length. With `d` binary constraints and
a divisibility requirement of `2^k`, at most `d + 2^k - 1`
candidates need be discarded. This uniform allowance is sharp.
-/

open Finset Function

namespace F2.PowerSelection

variable {ι κ : Type*} [Fintype κ] {n k : ℕ}

/-- Keep a maximum-length divisible zero sum. Its complement
cannot meet the threshold for another nonempty one. -/
theorem long_sum (v : ι → κ → F2) (s : Finset ι) (k : ℕ) :
    ∃ u ⊆ s, #s < #u + (2 ^ k + Fintype.card κ) ∧
      2 ^ k ∣ #u ∧ ∀ j, ∑ i ∈ u, v i j = 0 := by
  classical
  let G := s.powerset.filter fun u => 2 ^ k ∣ #u ∧ ∀ j, ∑ i ∈ u, v i j = 0
  obtain ⟨u, hu, hm⟩ := exists_max_image G Finset.card ⟨∅, by simp [G]⟩
  obtain ⟨hs, hd, hz⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp hs
  refine ⟨u, hs, ?_, hd, hz⟩
  by_contra! hh
  obtain ⟨w, hw, hv, he⟩ := divisible_sum (k := k) (fun i : ↥(s \ u) => v i.val)
    (by rw [Fintype.card_coe, card_sdiff_of_subset hs]; omega)
  let W := w.map (Embedding.subtype (· ∈ s \ u))
  have ht : W ⊆ s \ u := by
    intro i hi
    obtain ⟨i, _, rfl⟩ := mem_map.mp hi
    exact i.property
  have hW : #W = #w := card_map _
  have hD : Disjoint u W := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (ht hi')).2 hi
  have hU : u ∪ W ∈ G := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hs (ht.trans sdiff_subset)), ?_, ?_⟩
    · rw [card_union_of_disjoint hD, hW]
      exact dvd_add hd hv
    intro j
    rw [sum_union hD, hz, zero_add]
    unfold W
    rw [sum_map]
    exact he j
  have := hm _ hU
  rw [card_union_of_disjoint hD] at this
  omega

/-- A list of distinct positions, with both a floor and a cap. -/
theorem long_embedding [Fintype ι] (v : ι → κ → F2) (k : ℕ) (hn : n ≤ Fintype.card ι) :
    ∃ (a : ℕ) (e : Fin a ↪ ι), n < a + (2 ^ k + Fintype.card κ) ∧ a ≤ n ∧
      2 ^ k ∣ a ∧ ∀ j, ∑ i, v (e i) j = 0 := by
  classical
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (show n ≤ #(univ : Finset ι) by simpa)
  obtain ⟨u, hu, ht, hd, hz⟩ := long_sum v s k
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe u)).symm
  refine ⟨#u, e.toEmbedding.trans (Embedding.subtype (· ∈ u)), hs.symm.trans_lt ht,
    (card_le_card hu).trans_eq hs, hd, fun j => ?_⟩
  change ∑ i, v (e i) j = 0
  rw [e.sum_comp (fun i : u => v i j)]
  exact (sum_attach u (fun i => v i j)).trans (hz j)

/-- At the lower side of the threshold, a list of distinct unit
vectors followed by `2^k-1` zeros has no nonempty qualifying sum. -/
theorem sharp (d k : ℕ) :
    ∃ v : Fin d ⊕ Fin (2 ^ k - 1) → Fin d → F2,
      ∀ s, 2 ^ k ∣ #s → (∀ j, ∑ i ∈ s, v i j = 0) → s = ∅ := by
  let v (i : Fin d ⊕ Fin (2 ^ k - 1)) (j : Fin d) : F2 :=
    if i = .inl j then 1 else 0
  refine ⟨v, fun s hd hz => ?_⟩
  have ht : s ⊆ univ.map Embedding.inr := by
    rintro (i | i) hi
    · simpa [v, hi] using hz i
    exact mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have hl := card_le_card ht
  rw [card_map, card_univ, Fintype.card_fin] at hl
  by_contra hh
  have := Nat.le_of_dvd (card_pos.mpr (ne_empty_iff_nonempty.mp hh)) hd
  have := pow_pos (by decide : 0 < 2) k
  omega

end F2.PowerSelection
