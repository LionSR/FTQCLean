/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BitFlips

/-!
# A mixed mask determines the entire ambiguous bend

At a shared corner the two cycle equations have the same second block.
Their difference must therefore consist of classical codewords on
each row. Each candidate pure endpoint omits at least one position
on every row. Hence the row differences are too light to be nonzero.
The opposite orientation within a sector is ruled out by activity.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP

variable {R I S J M N U V : Type}
variable {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))} {X Y : Finset ((U × V) ⊕ (M × N))}
  {Z : Finset ((U × V) ⊕ (M × N))}

variable [Fintype J]

section

variable [DecidableEq U] [DecidableEq V] [DecidableEq M] [DecidableEq N]

def rowMarks (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N)))
    (X : Finset ((U × V) ⊕ (M × N))) (i : I) :=
  univ.filter fun j => e (.inl (i, j)) ∈ X

theorem rowMarks_lt (he : GridMap e) (hx : OffLine X) (i : I) :
    (rowMarks e X i).card < X.card := by
  classical
  let f (j : J) := e (.inl (i, j))
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.snd (Sum.inl.inj (e.injective h))
  rw [← card_image_of_injective _ hi]
  refine card_lt_card ⟨image_subset_iff.mpr (fun j hj => (mem_filter.mp hj).2), ?_⟩
  intro h
  obtain ⟨p, hp, q, hq, hn⟩ := hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp (h hp)
  obtain ⟨k, _, rfl⟩ := mem_image.mp (h hq)
  exact ((he.separate (i, j) (i, k)).mp hn).1 rfl

end

namespace Bend

variable [Fintype I] [Fintype R] [Fintype S] [DecidableEq I] [DecidableEq S] [DecidableEq R]
  {D E : Bend H K d}

theorem corner_of_split (he : GridMap e) (hs : Split Y) (h : Y ⊆ D.path e) :
    D.corner e ∈ Y := by
  by_contra hn
  exact D.not_split he (fun q hq =>
    (D.mem_path.mp (h hq)).resolve_left (fun hh => hn (hh ▸ hq))) hs

theorem joint_eq (he : GridMap e) (hs : Split Y) (ha : Y ⊆ D.path e) (hb : Y ⊆ E.path e) :
    D.joint = E.joint := by
  have hc := E.mem_path.mp (hb (corner_of_split he hs ha))
  have hh : D.corner e = E.corner e := hc.resolve_right fun h => by
    obtain ⟨p, hp⟩ := h.data
    exact Sum.inl_ne_inr (e.injective hp)
  obtain ⟨hr, hs'⟩ := Prod.mk.inj (Sum.inr.inj (e.injective hh))
  rw [joint, joint, hr, hs']

variable [DecidableEq U] [DecidableEq V] [DecidableEq M] [DecidableEq N]

private theorem segments_on {i : I} {j : J} (hp : D.path e = X ∪ Y)
    (hx : e (.inl (i, j)) ∉ X) :
    D.segments i j ≠ 0 ↔ e (.inl (i, j)) ∈ Y := by
  have hh : e (.inl (i, j)) ∈ D.path e ↔ D.segments i j ≠ 0 := by
    rw [path]
    refine (Finset.mem_map' e.toEmbedding (a := Sum.inl (i, j))).trans ?_
    rw [mem_filter, and_iff_right (mem_univ _)]
    rfl
  rw [← hh, hp, mem_union, or_iff_right hx]

private theorem short_difference (he : GridMap e) (ha : Across X Y t) (hb : Across Z Y t)
    (hD : D.path e = X ∪ Y) (hE : E.path e = Z ∪ Y) (i : I) :
    hammingNorm (D.segments.row i - E.segments.row i) ≤ 2 * t - 2 := by
  classical
  have h₁ := rowMarks_lt he ha.2.2.1 i
  have h₂ := rowMarks_lt he hb.2.2.1 i
  rw [ha.1] at h₁
  rw [hb.1] at h₂
  refine le_trans (hammingNorm_le_card_of_forall_notMem (S := rowMarks e X i ∪ rowMarks e Z i) ?_)
    ((card_union_le ..).trans (by omega))
  intro j hj
  have hx : e (.inl (i, j)) ∉ X := fun h => hj (mem_union_left _
    (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hz : e (.inl (i, j)) ∉ Z := fun h => hj (mem_union_right _
    (mem_filter.mpr ⟨mem_univ _, h⟩))
  have hf := (segments_on hD hx).trans (segments_on hE hz).symm
  change D.segments i j - E.segments i j = 0
  apply sub_eq_zero.mpr
  rcases eq_or_ne (D.segments i j) 0 with h | h
  · exact h.trans (of_not_not fun h' => hf.mpr h' h).symm
  · exact (F2.eq_one_of_ne_zero h).trans (F2.eq_one_of_ne_zero (hf.mp h)).symm

variable [DecidableEq J]

/-- Two bends through the same mixed mask have identical support
when their remaining endpoints are both off the grid lines. -/
theorem same_partner (hd : (d : ℕ∞) ≤ (hgp H K).xDistance) (ht : 2 * t ≤ d + 1)
    (he : GridMap e) (hs : Split Y) (ha : Across X Y t) (hb : Across Z Y t)
    (h₁ : BendIn H K d e (X ∪ Y)) (h₂ : BendIn H K d e (Z ∪ Y)) : X = Z := by
  obtain ⟨D, hD⟩ := h₁
  obtain ⟨E, hE⟩ := h₂
  obtain ⟨_, _, _, hx, hD'⟩ := D.partition ht ha.1.le ha.2.1.le (D.path_subset_iff.mpr hD)
  obtain ⟨_, _, _, hz, hE'⟩ := E.partition ht hb.1.le hb.2.1.le (E.path_subset_iff.mpr hE)
  have hj := joint_eq he hs (show Y ⊆ D.path e by rw [hD']; exact subset_union_right)
    (show Y ⊆ E.path e by rw [hE']; exact subset_union_right)
  have hh : LinearCode.ofCheck H ≠ ⊥ := by
    intro hm
    obtain ⟨u, hu, ha⟩ := D.active
    rw [← LinearCode.mem_ofCheck, hm, Submodule.mem_bot] at hu
    exact ha (congrFun hu D.a)
  have hK := (LinearCode.natCast_le_minDist_iff _).mp
    (hd.trans (xDistance_hgp_le_right H K hh))
  have hr (i : I) : D.segments.row i = E.segments.row i := by
    have hcheck : K *ᵥ (D.segments.row i - E.segments.row i) = 0 := by
      rw [mulVec_sub, ← vecMul_transpose, ← vecMul_transpose K, ← row_mul_eq_vecMul_row,
        ← row_mul_eq_vecMul_row, D.cycle, E.cycle, hj, sub_self]
    by_contra hn
    have hl := hK _ (LinearCode.mem_ofCheck.mpr hcheck) (sub_ne_zero.mpr hn)
    have hu := short_difference he ha hb hD' hE' i
    have hpos : 0 < t := by
      obtain ⟨q, hq, _⟩ := hs
      exact ha.2.1 ▸ card_pos.mpr ⟨q, hq⟩
    omega
  have hseg : D.segments = E.segments := Matrix.ext fun i j => congrFun (hr i) j
  have hpath : D.path e = E.path e := by rw [path, path, hseg, hj]
  rw [hD', hE'] at hpath
  rw [← union_sdiff_cancel_right hx, hpath, union_sdiff_cancel_right hz]

variable {f : ((S × R) ⊕ (J × I)) ≃ ((U × V) ⊕ (M × N))}

/-- The reverse orientation would put its corner on an inactive row
of the first product. Every segment of the first bend uses an active row. -/
theorem not_reversed (ht : 2 * t ≤ d + 1) (hf : GridMap f)
    (hswap : ∀ i j, e (.inl (i, j)) = f (.inr (j, i)))
    (hs : Split Y) (ha : Across X Y t) (hb : Across Z Y t)
    (h₁ : BendIn H K d e (X ∪ Y)) (h₂ : BendIn Kᵀ Hᵀ d f (Z ∪ Y)) : False := by
  obtain ⟨D, hD⟩ := h₁
  obtain ⟨E, hE⟩ := h₂
  obtain ⟨_, _, _, _, hD'⟩ := D.partition ht ha.1.le ha.2.1.le (D.path_subset_iff.mpr hD)
  obtain ⟨_, _, _, _, hE'⟩ := E.partition ht hb.1.le hb.2.1.le (E.path_subset_iff.mpr hE)
  have hc := corner_of_split hf hs (show Y ⊆ E.path f by rw [hE']; exact subset_union_right)
  have hh : e (.inl (E.s, E.r)) ∈ D.path e := by
    rw [hswap, hD']
    exact mem_union_right _ hc
  apply E.inactive
  rcases D.mem_path.mp hh with h | ⟨j, h, _⟩ | ⟨j, h, _⟩
  · exact (Sum.inl_ne_inr (e.injective h)).elim
  · rw [← show D.a = E.s from congrArg Prod.fst (Sum.inl.inj (e.injective h))]
    exact mem_activeSites.mpr D.active
  · rw [← show D.b = E.s from congrArg Prod.fst (Sum.inl.inj (e.injective h))]
    exact D.other_active

variable [Fintype U] [Fintype V] [Fintype M] [Fintype N]

/-- **Each mixed mask has degree at most one in a single sector.** -/
theorem unique_partner (hd : (d : ℕ∞) ≤ (hgp H K).xDistance) (ht : 2 * t ≤ d + 1)
    (he : GridMap e) (hf : GridMap f)
    (hswap : ∀ i j, e (.inl (i, j)) = f (.inr (j, i))) (hs : Split Y)
    (h₁ : s(X, Y) ∈ sectorGraph H K e f d t) (h₂ : s(Z, Y) ∈ sectorGraph H K e f d t) :
    X = Z := by
  obtain ⟨ha, ha'⟩ := mem_sectorGraph.mp h₁
  obtain ⟨hb, hb'⟩ := mem_sectorGraph.mp h₂
  rcases ha' with h | h <;> rcases hb' with h' | h'
  · exact same_partner hd ht he hs ha hb h h'
  · exact (not_reversed ht hf hswap hs ha hb h h').elim
  · exact (not_reversed ht hf hswap hs hb ha h' h).elim
  · rw [xDistance_hgp_transpose] at hd
    exact same_partner hd ht hf hs ha hb h h'

end Bend

end HGP
