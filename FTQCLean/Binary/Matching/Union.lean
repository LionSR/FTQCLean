/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Matching.BipartiteVertexCover

/-!
# When matching numbers add under union

Equality holds precisely when the two graphs have maximum matchings
with disjoint vertex sets. A common vertex forced in both matchings
therefore implies a strict gap.
-/

open Finset

namespace Edmonds

variable {V : Type*} [DecidableEq V] {E F M N : Finset (Sym2 V)}

private theorem split_union (h : IsMatching (E ∪ F) M) :
    ∃ A B, IsMatching E A ∧ IsMatching F B ∧ Disjoint (cover A) (cover B) ∧
      M.card = A.card + B.card := by
  refine ⟨M ∩ E, M \ E, ⟨inter_subset_right, (h.mono inter_subset_left).disjoint⟩,
    ⟨?_, (h.mono sdiff_subset).disjoint⟩, ?_, (card_inter_add_card_sdiff ..).symm⟩
  · intro a ha
    obtain ⟨hm, hn⟩ := mem_sdiff.mp ha
    exact (mem_union.mp (h.subset hm)).resolve_left hn
  · refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨a, ha, h₁⟩ := mem_cover.mp hv
    obtain ⟨b, hb, h₂⟩ := mem_cover.mp hv'
    have he := h.disjoint a (mem_inter.mp ha).1 b (mem_sdiff.mp hb).1 v h₁ h₂
    exact (mem_sdiff.mp hb).2 (he ▸ (mem_inter.mp ha).2)

theorem matchingNumber_union_le (E F : Finset (Sym2 V)) :
    matchingNumber (E ∪ F) ≤ matchingNumber E + matchingNumber F := by
  obtain ⟨M, h, he⟩ := exists_max_card (E ∪ F)
  obtain ⟨A, B, ha, hb, _, hc⟩ := split_union h
  exact (he.trans hc).le.trans (Nat.add_le_add ha.card_le hb.card_le)

private theorem merge_union (h : IsMatching E M) (k : IsMatching F N)
    (hd : Disjoint (cover M) (cover N)) :
    M.card + N.card ≤ matchingNumber (E ∪ F) := by
  have no {a b v} (ha : a ∈ M) (hb : b ∈ N) (hv : v ∈ a) (hv' : v ∈ b) : False :=
    disjoint_left.mp hd (mem_cover.mpr ⟨_, ha, hv⟩) (mem_cover.mpr ⟨_, hb, hv'⟩)
  have hmn : Disjoint M N := by
    refine disjoint_left.mpr fun a ha hb => ?_
    induction a using Sym2.inductionOn with
    | _ x y => exact no (v := x) ha hb (by simp) (by simp)
  rw [← card_union_of_disjoint hmn]
  apply IsMatching.card_le
  refine ⟨union_subset_union h.subset k.subset, ?_⟩
  intro a ha b hb v hv hw
  rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
  · exact h.disjoint _ ha _ hb v hv hw
  · exact (no ha hb hv hw).elim
  · exact (no hb ha hw hv).elim
  · exact k.disjoint _ ha _ hb v hv hw

/-- Existence of compatible optimal matchings, including overlapping graphs. -/
theorem matchingNumber_union_eq_iff (E F : Finset (Sym2 V)) :
    matchingNumber (E ∪ F) = matchingNumber E + matchingNumber F ↔
      ∃ A B, IsMatching E A ∧ IsMatching F B ∧ Disjoint (cover A) (cover B) ∧
        A.card = matchingNumber E ∧ B.card = matchingNumber F := by
  constructor
  · intro he
    obtain ⟨M, h, hm⟩ := exists_max_card (E ∪ F)
    obtain ⟨A, B, ha, hb, hd, hc⟩ := split_union h
    have := ha.card_le
    have := hb.card_le
    exact ⟨A, B, ha, hb, hd, by omega, by omega⟩
  · rintro ⟨A, B, ha, hb, hd, h₁, h₂⟩
    exact le_antisymm (matchingNumber_union_le ..)
      ((congrArg₂ (· + ·) h₁ h₂).symm.le.trans (merge_union ha hb hd))

theorem matchingNumber_union_of_disjoint (hd : Disjoint (cover E) (cover F)) :
    matchingNumber (E ∪ F) = matchingNumber E + matchingNumber F := by
  obtain ⟨A, ha, h₁⟩ := exists_max_card E
  obtain ⟨B, hb, h₂⟩ := exists_max_card F
  refine (matchingNumber_union_eq_iff ..).mpr ⟨A, B, ha, hb, ?_, h₁.symm, h₂.symm⟩
  exact hd.mono (biUnion_subset_biUnion_of_subset_left _ ha.subset)
    (biUnion_subset_biUnion_of_subset_left _ hb.subset)

/-- A vertex with a private neighbour must be matched in every maximum matching. -/
theorem IsMatching.covers_neighbor (h : IsMatching E M) (hc : M.card = matchingNumber E)
    {x y : V} (he : s(x, y) ∈ E) (hu : ∀ z, s(x, z) ∈ E → z = y) : y ∈ cover M := by
  by_contra hy
  have hx : x ∉ cover M := by
    intro hv
    obtain ⟨e, hm, h'⟩ := mem_cover.mp hv
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp h'
    obtain rfl := hu z (h.subset hm)
    exact hy (mem_cover.mpr ⟨_, hm, by simp⟩)
  have hn : s(x, y) ∉ M := fun hm => hy (mem_cover.mpr ⟨_, hm, by simp⟩)
  have hle := (h.insert hx hy he).card_le
  rw [card_insert_of_notMem hn, hc] at hle
  omega

theorem matchingNumber_union_lt {x y z : V}
    (hx : s(x, y) ∈ E) (hx' : ∀ v, s(x, v) ∈ E → v = y)
    (hz : s(z, y) ∈ F) (hz' : ∀ v, s(z, v) ∈ F → v = y) :
    matchingNumber (E ∪ F) < matchingNumber E + matchingNumber F := by
  refine (matchingNumber_union_le ..).lt_of_ne fun he => ?_
  obtain ⟨A, B, ha, hb, hd, h₁, h₂⟩ := (matchingNumber_union_eq_iff ..).mp he
  exact disjoint_left.mp hd (ha.covers_neighbor h₁ hx hx') (hb.covers_neighbor h₂ hz hz')

end Edmonds
