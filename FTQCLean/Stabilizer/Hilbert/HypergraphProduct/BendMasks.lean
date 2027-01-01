/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BendPath

/-!
# Separating forced straight errors from genuine bend ambiguities

On the segment side of a critical pair, a mask using only one row is
already forced by a classical word. A mask using both rows lies outside
every line since no column can be used twice. The other mask contains
the joint, so it meets both blocks.
-/

open Finset Matrix

namespace HGP

variable {R I S J M N U V : Type}
variable {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))} {X Y : Finset ((U × V) ⊕ (M × N))}
variable [Fintype I] [Fintype J] [DecidableEq S]

namespace Bend

variable (D : Bend H K d)

theorem OnSegment.data {q : ((U × V) ⊕ (M × N))} {D : Bend H K d} (h : D.OnSegment e q) :
    ∃ p, e (.inl p) = q := by
  rcases h with ⟨j, hj, _⟩ | ⟨j, hj, _⟩ <;> exact ⟨_, hj⟩

theorem not_split (he : GridMap e) (hx : ∀ q ∈ X, D.OnSegment e q) : ¬ Split X := by
  rintro ⟨p, hp, q, hq, h⟩
  obtain ⟨a, rfl⟩ := (hx p hp).data
  obtain ⟨b, rfl⟩ := (hx q hq).data
  exact h (he.same a b)

/-- Without a separated pair of sites, all selected data must be on a
single segment. The same sites occur in a lighter straight word. -/
theorem on_one_row (he : GridMap e) (hx : ∀ q ∈ X, D.OnSegment e q) (hn : ¬ OffLine X) :
    ∃ i, (i = D.a ∨ i = D.b) ∧
      ∀ q ∈ X, ∃ j, e (Sum.inl (i, j)) = q ∧ (D.x + D.y) j ≠ 0 := by
  by_cases ha : ∀ q ∈ X, ∃ j, e (Sum.inl (D.a, j)) = q ∧ D.x j ≠ 0
  · refine ⟨D.a, .inl rfl, fun q hq => ?_⟩
    obtain ⟨j, hj, h⟩ := ha q hq
    exact ⟨j, hj, by simpa [D.apart j h] using h⟩
  push Not at ha
  obtain ⟨p, hp, hp'⟩ := ha
  obtain ⟨k, rfl, hk⟩ := (hx p hp).resolve_left (by
    rintro ⟨j, hj, h⟩
    exact h (hp' j hj))
  refine ⟨D.b, .inr rfl, fun q hq => ?_⟩
  rcases hx q hq with ⟨j, rfl, hj⟩ | ⟨j, hj, h⟩
  · exfalso
    refine hn ⟨_, hq, _, hp, (he.separate _ _).mpr ⟨D.ne, ?_⟩⟩
    exact fun h : j = k => hk (h ▸ D.apart j hj)
  · have hz : D.x j = 0 := of_not_not fun h' => h (D.apart j h')
    exact ⟨j, hj, by simpa [hz] using h⟩

variable [Fintype R] [Fintype S] [DecidableEq I] [DecidableEq R]

theorem split_of_corner (he : GridMap e) (hy : 2 ≤ Y.card) (hs : Y ⊆ D.path e)
    (hc : D.corner e ∈ Y) : Split Y := by
  obtain ⟨q, hq, hn⟩ := exists_mem_ne hy (D.corner e)
  obtain ⟨u, rfl⟩ := ((D.mem_path.mp (hs hq)).resolve_left hn).data
  exact ⟨_, hq, _, hc, he.different _ _⟩

variable [Fintype U] [Fintype V] [Fintype M] [Fintype N] [DecidableEq J]
  {C : StabCode ((U × V) ⊕ (M × N))}

private theorem partition_case (he : GridMap e) (L : Lines C H K e)
    (ht : 2 ≤ t) (hd : d + 1 = 2 * t) (hx : X.card = t) (hy : Y.card = t)
    (hs : X ⊆ D.path e) (hu : Y ⊆ D.path e) (ha : D.corner e ∉ X) (hb : D.corner e ∈ Y) :
    (∃ i, ((L.line i).table t).Forces X) ∨ Across X Y t := by
  have hseg (q) (hq : q ∈ X) := (D.mem_path.mp (hs hq)).resolve_left
    (fun h => ha (h ▸ hq))
  by_cases h : OffLine X
  · have hY := D.split_of_corner he (by omega) hu hb
    exact .inr ⟨hx, hy, h, hY.offLine,
      ⟨fun h => (D.not_split he hseg h).elim, fun h => (h hY).elim⟩⟩
  obtain ⟨i, hi, hm⟩ := D.on_one_row he hseg h
  have hi' : i ∈ H.activeSites := by
    rcases hi with rfl | rfl
    · exact mem_activeSites.mpr D.active
    · exact D.other_active
  have hn : D.x + D.y ≠ 0 := hammingNorm_pos_iff.mp (by rw [D.weight]; omega)
  exact .inl ⟨⟨i, hi'⟩, L.forces hi' D.check hn (by rw [D.weight]; omega) hx hm⟩

end Bend

variable [Fintype R] [Finite S] [DecidableEq I] [DecidableEq R]
variable [Fintype U] [Fintype V] [Fintype M] [Fintype N] [DecidableEq J]
  {C : StabCode ((U × V) ⊕ (M × N))}
variable [DecidableEq U] [DecidableEq V] [DecidableEq M] [DecidableEq N]

/-- Every critical ambiguity in a sector is handled by one line table
or joins an off-line data mask to a split mask. -/
theorem Lines.handles_or_across (L : Lines C H K e) (he : GridMap e)
    (ht : 2 ≤ t) (hd : 2 * t ≤ d + 1) (hx : X.card ≤ t) (hy : Y.card ≤ t)
    (h : LineIn H K e (X ∪ Y) ∨ BendIn H K d e (X ∪ Y)) :
    (∃ i, ((L.line i).table t).Handles X Y) ∨ Across X Y t := by
  let := Fintype.ofFinite S
  rcases h with h | ⟨D, h⟩
  · obtain ⟨i, hi⟩ := L.explains hx hy h
    exact .inl ⟨i, .inl hi⟩
  obtain ⟨hw, hX, hY, hdisj, hpath⟩ := D.partition hd hx hy (D.path_subset_iff.mpr h)
  have hs : X ⊆ D.path e := hpath.symm ▸ subset_union_left
  have hu : Y ⊆ D.path e := hpath.symm ▸ subset_union_right
  have hc : D.corner e ∈ X ∪ Y := hpath ▸ D.mem_path.mpr (.inl rfl)
  rcases mem_union.mp hc with h | h
  · rcases D.partition_case he L ht hw hY hX hu hs (disjoint_left.mp hdisj h) h with
      ⟨i, hi⟩ | h
    · exact .inl ⟨i, .inr (.inr hi)⟩
    · exact .inr h.symm
  · rcases D.partition_case he L ht hw hX hY hs hu (disjoint_right.mp hdisj h) h with
      ⟨i, hi⟩ | h
    · exact .inl ⟨i, .inr (.inl hi)⟩
    · exact .inr h

end HGP
