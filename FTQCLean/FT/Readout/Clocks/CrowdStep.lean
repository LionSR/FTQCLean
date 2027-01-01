/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.MandatoryQuotas
import FTQCLean.FT.Readout.Bounds.CrowdedSites

/-!
# One extraction tick covering the busiest sites

Given a uniform row quota for a tick, allocate every port and at
the same time decrease the maximum data load by one. Certain
sites can be closed to this tick, as long as they already fit in
the final ordinary clock. Expansion of the original incidence
graph pays for previous assignments and closed sites.
-/

open Finset Symp.Checks

namespace PauliReadout

variable {n r w c a B s L D d : ℕ}
  {M : Fin r → Pauli (Fin n)} {W : Finset (Fin n)}
  {S U : Fin r → Finset (Fin n)}

/-- Rows still waiting for service at `i`. -/
def pending (S : Fin r → Finset (Fin n)) (i : Fin n) :=
  univ.filter fun j => i ∈ S j

theorem pending_sub (hs : ∀ j, U j ⊆ S j) (i : Fin n) : pending U i ⊆ pending S i :=
  fun j hj => mem_filter.mpr ⟨mem_univ _, hs j (mem_filter.mp hj).2⟩

/-- A partial assignment of ordinary interactions. `L` bounds
the removed entries per row and `D` bounds the remaining degree
on the sites closed to new assignments. -/
structure Residual (M : Fin r → Pauli (Fin n)) (W : Finset (Fin n))
    (D : ℕ) (S : Fin r → Finset (Fin n)) (L d : ℕ) : Prop where
  sub : ∀ j, S j ⊆ (M j).support
  loss : ∀ j, #((M j).support \ S j) ≤ L
  peak : ∀ i, #(pending S i) ≤ d
  closed : ∀ i ∈ W, #(pending S i) ≤ D

/-- A full tick on the allowed sites, respecting both wire limits. -/
structure Service (S : Fin r → Finset (Fin n)) (W : Finset (Fin n))
    (a : ℕ) (U : Fin r → Finset (Fin n)) : Prop where
  sub : ∀ j, U j ⊆ S j
  size : ∀ j, #(U j) = a
  unique : ∀ i j k, i ∈ U j → i ∈ U k → j = k
  open_site : ∀ j i, i ∈ U j → i ∉ W

theorem Service.size_after (h : Service S W a U) (j : Fin r) :
    #(S j \ U j) = #(S j) - a := by
  rw [card_sdiff_of_subset (h.sub j), h.size]

theorem Service.reduce (h : Service S W a U) (hs : Residual M W D S L (d + 1))
    (he : ∀ i, d + 1 ≤ #(pending S i) → i ∈ univ.biUnion U) :
    Residual M W D (fun j => S j \ U j) (L + a) d := by
  have hp (i : Fin n) : pending (fun j => S j \ U j) i ⊆ pending S i :=
    pending_sub (fun _ => sdiff_subset) i
  refine ⟨fun j => sdiff_subset.trans (hs.sub j), fun j => ?_, fun i => ?_,
    fun i hi => (card_le_card (hp i)).trans (hs.closed i hi)⟩
  · have ht : (M j).support \ (S j \ U j) ⊆ ((M j).support \ S j) ∪ U j := by
      intro i hi
      simp only [mem_sdiff, mem_union] at hi ⊢
      tauto
    exact (card_le_card ht).trans ((card_union_le _ _).trans
      (Nat.add_le_add (hs.loss j) (h.size j).le))
  by_cases hl : #(pending S i) ≤ d
  · exact (card_le_card (hp i)).trans hl
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp (he i (by omega))
  have hh : pending (fun j => S j \ U j) i ⊂ pending S i := by
    refine ⟨hp i, fun hh => ?_⟩
    have ht := hh (mem_filter.mpr ⟨mem_univ _, h.sub j hj⟩)
    exact (mem_sdiff.mp (mem_filter.mp ht).2).2 hj
  exact Nat.le_of_lt_succ ((card_lt_card hh).trans_le (hs.peak i))

/-- One simultaneous matching step. The threshold counts before
the step are bounded in the original graph of the basis. -/
theorem Residual.step (hs : Residual M W D S L (d + 1)) (hd : D ≤ d)
    (hm : Separate (fun j => (M j).toSymp)) (hw : ∀ j, (M j).weight = w)
    (ha : a ≤ c) (hb : Broad n r w c B s) (hl : L + #W ≤ B)
    (hc : #(crowded M (d + 1)) ≤ (d + 1) * a) :
    ∃ U, Service S W a U ∧ Residual M W D (fun j => S j \ U j) (L + a) d := by
  let H := univ.filter fun i => d + 1 ≤ #(pending S i)
  let V := fun j => S j \ W
  have hv (j : Fin r) : #((M j).support \ V j) ≤ B := by
    have ht : (M j).support \ V j ⊆ ((M j).support \ S j) ∪ W := by
      intro i hi
      simp only [V, mem_sdiff, mem_union] at hi ⊢
      tauto
    exact (card_le_card ht).trans ((card_union_le _ _).trans
      ((Nat.add_le_add_right (hs.loss j) _).trans hl))
  have hu (J : Finset (Fin r)) : ∑ _j ∈ J, a ≤ #(J.biUnion V) := by
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_left _ ha).trans (hb.hall hm hw hv J)
  have hH : H ⊆ crowded M (d + 1) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans
      (card_le_card (pending_sub hs.sub i))⟩
  have hf (i : Fin n) (hi : i ∈ H) :
      #H ≤ ∑ _j ∈ univ.filter (fun j => i ∈ V j), a := by
    have hi' := (mem_filter.mp hi).2
    have hm : i ∉ W := fun h => by have := hs.closed i h; omega
    have he : pending V i = pending S i := by
      ext j
      simp [V, pending, hm]
    rw [sum_const, smul_eq_mul]
    change _ ≤ #(pending V i) * a
    rw [he]
    exact (card_le_card hH).trans (hc.trans (Nat.mul_le_mul_right _ hi'))
  obtain ⟨U, hsub, hsize, hdis, hcov⟩ := exists_quota_cover V (fun _ => a) H hu hf
  have he : Service S W a U :=
    ⟨fun j => (hsub j).trans sdiff_subset, hsize, hdis, fun j _ hi => (mem_sdiff.mp (hsub j hi)).2⟩
  exact ⟨U, he, he.reduce hs fun _ hi => hcov (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩

end PauliReadout
