/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-!
# Disjoint quotas that also cover designated points

Apply Hall's theorem to one slot for each required choice. Add
enough spare slots to exhaust the universe, excluding mandatory
points from their neighborhoods. A set of slots containing a spare
either sees the universe, or omits at least as many ordinary slots
as there are mandatory points. This yields a convenient sufficient
test for the second side of a capacitated matching.
-/

namespace Finset

variable {κ ι : Type*} [Fintype κ] [Finite ι] [DecidableEq ι]

/-- Exact quotas on the left and coverage of `H` on the right.
The first hypothesis is the usual union test on the rows. It
suffices for each mandatory point to see `#H` ordinary slots. -/
theorem exists_quota_cover (S : κ → Finset ι) (a : κ → ℕ) (H : Finset ι)
    (ha : ∀ J : Finset κ, ∑ j ∈ J, a j ≤ #(J.biUnion S))
    (hh : ∀ i ∈ H, #H ≤ ∑ j ∈ univ.filter (fun j => i ∈ S j), a j) :
    ∃ U : κ → Finset ι, (∀ j, U j ⊆ S j) ∧ (∀ j, #(U j) = a j) ∧
      (∀ i j k, i ∈ U j → i ∈ U k → j = k) ∧ H ⊆ univ.biUnion U := by
  classical
  let := Fintype.ofFinite ι
  let B := Σ j, Fin (a j)
  let E := B ⊕ Fin (Fintype.card ι - Fintype.card B)
  let P : E → Finset ι := Sum.elim (fun u => S u.1) (fun _ => Hᶜ)
  have hb : Fintype.card B ≤ Fintype.card ι := by
    simpa only [B, Fintype.card_sigma, Fintype.card_fin] using
      (ha univ).trans (card_le_univ _)
  have he : Fintype.card E = Fintype.card ι := by
    unfold E
    rw [Fintype.card_sum, Fintype.card_fin, Nat.add_sub_of_le hb]
  have hall (X : Finset E) : #X ≤ #(X.biUnion P) := by
    by_cases hs : ∃ u, Sum.inr u ∈ X
    · obtain ⟨u, hu⟩ := hs
      have hw : Hᶜ ⊆ X.biUnion P := subset_biUnion_of_mem P hu
      by_cases hx : X.biUnion P = univ
      · rw [hx, card_univ, ← he]
        exact card_le_univ _
      rw [eq_univ_iff_forall, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      have hm : i ∈ H := by_contra fun hn => hi (hw (mem_compl.mpr hn))
      let J := univ.filter fun j => i ∈ S j
      let A := J.sigma (fun j => (univ : Finset (Fin (a j))))
      have hl : #H ≤ #A := by
        simpa only [A, J, card_sigma, card_univ, Fintype.card_fin] using hh i hm
      have ht : A.map Function.Embedding.inl ⊆ Xᶜ := by
        intro v hv
        obtain ⟨w, hw', rfl⟩ := mem_map.mp hv
        exact mem_compl.mpr fun h => hi (mem_biUnion.mpr ⟨_, h,
          (mem_filter.mp (mem_sigma.mp hw').1).2⟩)
      have hu' := card_le_card ht
      have hv := card_le_card hw
      rw [card_map, card_compl, he] at hu'
      rw [card_compl] at hv
      have := card_le_univ X
      omega
    let J := X.toLeft.image Sigma.fst
    let A := J.sigma (fun j => (univ : Finset (Fin (a j))))
    have hx : X ⊆ A.map Function.Embedding.inl := by
      rintro (u | u) hu
      · exact mem_map_of_mem _ (mem_sigma.mpr
          ⟨mem_image_of_mem _ (mem_toLeft.mpr hu), mem_univ _⟩)
      exact (hs ⟨u, hu⟩).elim
    have hl : #X ≤ ∑ j ∈ J, a j := by
      have ht := card_le_card hx
      rw [card_map, show #A = ∑ j ∈ J, a j by simp [A, card_sigma]] at ht
      exact ht
    refine hl.trans ((ha J).trans (card_le_card ?_))
    intro i hi
    obtain ⟨j, hj, h⟩ := mem_biUnion.mp hi
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
    exact mem_biUnion.mpr ⟨_, mem_toLeft.mp hu, h⟩
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_exists_injective P).mp hall
  have hsur := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, he⟩).2
  let g := fun j (u : Fin (a j)) => f (.inl ⟨j, u⟩)
  refine ⟨fun j => univ.image (g j), fun j => image_subset_iff.mpr fun u _ =>
    hm (.inl ⟨j, u⟩), fun j => ?_, fun i j k hj hk => ?_, fun i hi => ?_⟩
  · have hg : Function.Injective (g j) := fun _ _ h =>
      Fin.ext (congrArg (fun u : B => u.2.val) (Sum.inl.inj (hf h)))
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  · obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    obtain ⟨y, _, hy⟩ := mem_image.mp hk
    exact congrArg Sigma.fst (Sum.inl.inj (hf hy.symm))
  obtain ⟨u | u, rfl⟩ := hsur i
  · exact mem_biUnion.mpr ⟨u.1, mem_univ _, mem_image_of_mem _ (mem_univ u.2)⟩
  exact (mem_compl.mp (show f (.inr u) ∈ Hᶜ from hm (.inr u)) hi).elim

end Finset
