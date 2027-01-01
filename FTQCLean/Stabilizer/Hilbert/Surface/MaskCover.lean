/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Surface.MaskPairs

/-!
# Covering all turns by canonical pure masks

Slide the turn back to the last selected column before the change.
Every edge is incident to exactly one mask of this form. This also
works when the two orientations have common vertices.
-/

open Finset Matrix CSSCode

namespace HGP.OpenPatch

variable {m n a b d t : ℕ}
  {e : Qubit m n ≃ Qubit a b} {X Y W : Finset (Qubit a b)}

namespace Turn

variable {T : Turn m n} {C : Finset (Fin (n + 1))}

private theorem select (ht : 2 ≤ t) (he : GridMap e) (hx : X.card = t) (hs : ¬ Split X)
    (h : X ⊆ T.path e) : ∃ C, T.sites e C = X := by
  have hcorner : T.corner e ∉ X := by
    intro hm
    have hle : X ⊆ {T.corner e} := by
      intro q hq
      rcases mem_insert.mp (h hq) with rfl | hh
      · exact mem_singleton_self _
      obtain ⟨j, _, rfl⟩ := mem_image.mp hh
      exact (hs ⟨_, hq, _, hm, he.different _ _⟩).elim
    have := card_le_card hle
    rw [card_singleton] at this
    omega
  refine ⟨univ.filter (fun j => T.site e j ∈ X), ?_⟩
  ext q
  constructor
  · intro hq
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
    exact (mem_filter.mp hj).2
  · intro hq
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ((mem_insert.mp (h hq)).resolve_left
      (fun heq => hcorner (heq ▸ hq)))
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hj, hq⟩)

private theorem both_sides (he : GridMap e) (hoff : OffLine (T.sites e C)) :
    (C.filter fun j => j ≤ T.s.castSucc).Nonempty ∧ ∃ j ∈ C, T.s.castSucc < j := by
  obtain ⟨p, hp, q, hq, h⟩ := hoff
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
  have hn : T.row i ≠ T.row j := ((he.separate _ _).mp h).1
  rcases le_or_gt i T.s.castSucc with h₁ | h₁ <;>
    rcases le_or_gt j T.s.castSucc with h₂ | h₂
  · exact (hn (by simp [row, h₁, h₂])).elim
  · exact ⟨⟨i, mem_filter.mpr ⟨hi, h₁⟩⟩, j, hj, h₂⟩
  · exact ⟨⟨j, mem_filter.mpr ⟨hj, h₂⟩⟩, i, hi, h₁⟩
  · exact (hn (by simp [row, h₁.not_ge, h₂.not_ge])).elim

/-- Canonicalizing a turn leaves the pure mask unchanged. -/
theorem canonical (he : GridMap e) (hoff : OffLine (T.sites e C)) (hc : C.card = t) :
    ∃ P : Pick m n t, P.plain e = T.sites e C := by
  let L := C.filter fun j => j ≤ T.s.castSucc
  obtain ⟨h, j, hj, hlt⟩ := both_sides he hoff
  obtain ⟨hi, hi'⟩ := mem_filter.mp (L.max'_mem h)
  let s := (L.max' h).castPred (hi'.trans_lt (Fin.castSucc_lt_last _)).ne
  have hs : s.castSucc = L.max' h := Fin.castSucc_castPred _ _
  have hp : s ∈ pivots C := by
    rw [mem_pivots, hs]
    exact ⟨hi, j, hj, hi'.trans_lt hlt⟩
  refine ⟨Pick.of ⟨T.r, T.up, s⟩ C hc hp, image_congr fun k hk => ?_⟩
  have hiff : k ≤ s.castSucc ↔ k ≤ T.s.castSucc := by
    rw [hs]
    exact ⟨fun h => h.trans hi', fun h' => L.le_max' _ (mem_filter.mpr ⟨hk, h'⟩)⟩
  change site ⟨T.r, T.up, s⟩ e k = T.site e k
  simp [site, row, hiff]

private theorem picked (ht : 2 ≤ t) (he : GridMap e) (hx : X.card = t)
    (hoff : OffLine X) (hs : ¬ Split X) (h : X ⊆ T.path e) :
    ∃ P : Pick m n t, P.plain e = X := by
  obtain ⟨C, rfl⟩ := select ht he hx hs h
  rw [card_sites] at hx
  exact canonical he hoff hx

theorem covers (ht : 2 ≤ t) (he : GridMap e) (hn : n + 1 = 2 * t - 1)
    (ha : Across X Y t) (h : T.path e ⊆ X ∪ Y) :
    ∃ P : Pick m n t, P.plain e = X ∨ P.plain e = Y := by
  obtain ⟨hx, hy, ho, ho', hs⟩ := ha
  have heq : T.path e = X ∪ Y := by
    refine eq_of_subset_of_card_le h (card_union_le _ _ |>.trans ?_)
    rw [path, card_insert_of_notMem corner_notMem, card_sites, card_univ, Fintype.card_fin]
    omega
  by_cases hsplit : Split X
  · obtain ⟨P, hP⟩ := picked ht he hy ho' (hs.mp hsplit)
      (show Y ⊆ T.path e by rw [heq]; exact subset_union_right)
    exact ⟨P, .inr hP⟩
  · obtain ⟨P, hP⟩ := picked ht he hx ho hsplit
      (show X ⊆ T.path e by rw [heq]; exact subset_union_left)
    exact ⟨P, .inl hP⟩

end Turn

end HGP.OpenPatch
