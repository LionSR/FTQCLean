/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Orthogonal
import FTQCLean.Stabilizer.LDPC.Shortening

/-!
# Local alphabets and deletion of one direction

After the stabilizer intersection is removed the residual problem is classical.
Its coordinates at a given site can still have dimension two. Removing a single
direction from such a site leaves one independent coordinate, so the second
count must handle lines and planes together.
-/

open Finset Submodule

namespace CheckWeight.Frame

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] (F : Frame ι)

/-- The nonzero Pauli letters available at a site. -/
def alphabet (i : ι) : Finset Letter := if 2 ≤ (F.labels i).card then axes else F.labels i

omit [Fintype ι] [DecidableEq ι] in
theorem alphabet_subset (i : ι) : F.alphabet i ⊆ axes := by
  unfold alphabet
  split
  · exact Subset.rfl
  exact F.valid _

theorem local_mem {i : ι} {a : Letter} (h : a ∈ F.alphabet i) : atSite i a ∈ F.space := by
  unfold alphabet at h
  split at h
  · exact F.plane_mem (by assumption) _
  exact F.atSite_mem h

theorem space_of_alphabet {E : Frame ι} (h : ∀ i, E.labels i ⊆ F.alphabet i) :
    E.space ≤ F.space := by
  refine span_le.2 ?_
  rintro _ ⟨⟨i, a⟩, ha, rfl⟩
  exact F.local_mem (h i (E.mem_points.1 ha))

theorem letter_mem {v : Symp ι F2} (hv : v ∈ F.space) (i : ι) :
    letter i v = 0 ∨ letter i v ∈ F.alphabet i := by
  unfold alphabet
  split
  · by_cases he : letter i v = 0 <;> simp [he]
  rename_i h
  unfold space at hv
  induction hv using span_induction with
  | mem x hx =>
    obtain ⟨⟨j, a⟩, ha, rfl⟩ := hx
    by_cases he : i = j
    · subst j
      exact Or.inr (by rw [err, letter_atSite]; exact F.mem_points.1 ha)
    exact Or.inl (letter_atSite_of_ne he _)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    rcases hx with hx | hx
    · simpa [hx] using hy
    rcases hy with hy | hy
    · exact Or.inr (by simpa [hy] using hx)
    have he := card_le_one_iff.1 (show (F.labels i).card ≤ 1 by omega) hx hy
    rw [he]
    exact Or.inl ((show ∀ a : Letter, a + a = 0 by decide) _)
  | smul c x _ hx =>
    by_cases hc : c = 0
    · simp [hc]
    simpa [F2.eq_one_of_ne_zero hc] using hx

variable {g : κ → Symp ι F2} (U : Units g)

private theorem prune_site (h : ∀ j, U.axis j ∈ F.alphabet (U.site j)) (i : ι) :
    ∃ s ⊆ F.labels i, s.card + (if i ∈ U.D then 1 else 0) = (F.labels i).card ∧
      ∀ j, U.site j = i → U.axis j ∉ s := by
  by_cases hi : i ∈ U.D
  · obtain ⟨j, _, rfl⟩ := mem_image.1 hi
    have hpos : (F.labels (U.site j)).Nonempty := by
      have h' := h j
      by_contra! hn
      simp [alphabet, hn] at h'
    obtain ⟨a, ha, he⟩ : ∃ a ∈ F.labels (U.site j), U.axis j ∉ (F.labels (U.site j)).erase a := by
      by_cases hm : U.axis j ∈ F.labels (U.site j)
      · exact ⟨_, hm, notMem_erase _ _⟩
      obtain ⟨a, ha⟩ := hpos
      exact ⟨a, ha, fun hk => hm (mem_erase.1 hk).2⟩
    refine ⟨_, erase_subset a _, ?_, fun b hb => ?_⟩
    · rw [ite_eq_left (U.mem_D j), card_erase_add_one ha]
    rw [U.inj hb]
    exact he
  exact ⟨_, Subset.rfl, by simp [hi], fun j hj => (hi (hj ▸ U.mem_D j)).elim⟩

/-- Discard exactly one coordinate per selected site, retaining a complementary
line when the site had two independent coordinates. -/
theorem prune (h : ∀ j, U.axis j ∈ F.alphabet (U.site j)) :
    ∃ E : Frame ι, E.space ≤ F.space ∧ E.points.card + U.J.card = F.points.card ∧
      ∀ j, U.axis j ∉ E.alphabet (U.site j) := by
  choose s hs hc he using F.prune_site U h
  let E : Frame ι :=
    { labels := s
      valid := fun i => (hs i).trans (F.valid i)
      cap := fun i => (card_le_card (hs i)).trans (F.cap i) }
  refine ⟨E, space_mono hs, ?_, fun j => ?_⟩
  · have hsum := sum_congr (s₁ := univ) rfl (fun i _ => hc i)
    rw [sum_add_distrib, ← card_filter, filter_mem_eq_inter, univ_inter, U.card_D] at hsum
    rw [points_card, points_card]
    exact hsum
  have hcard := hc (U.site j)
  rw [ite_eq_left (U.mem_D j)] at hcard
  have ht := F.cap (U.site j)
  have hl : ¬2 ≤ (E.labels (U.site j)).card := by change ¬2 ≤ (s _).card; omega
  rw [alphabet, ite_eq_right hl]
  exact he _ j rfl

end CheckWeight.Frame
