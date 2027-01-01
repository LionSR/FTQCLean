/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BendUniqueness

/-!
# Counting centers instead of solving a matching problem

Only masks containing marked data on both segments are counted.
A mask may fit several bends. Counting the union avoids repetitions.
The star property guarantees a disjoint partner for every such mask.
-/

open Finset Matrix CSSCode Edmonds

namespace HGP

variable {R I S J M N U V : Type}
variable {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))} {X Y : Finset ((U × V) ⊕ (M × N))}
  {Z : Finset ((U × V) ⊕ (M × N))}
variable [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq S]
  [Fintype M] [Fintype N] [Fintype U] [Fintype V]
  [DecidableEq M] [DecidableEq N] [DecidableEq U] [DecidableEq V]
  {f : ((S × R) ⊕ (J × I)) ≃ ((U × V) ⊕ (M × N))}

open scoped Classical in
/-- Pure masks of size `t` spanning two rows of one admissible bend.
This is a set of masks, so all possible turns for a mask count once. -/
noncomputable def centers (H : Matrix R I F2) (K : Matrix S J F2)
    (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))) (d t : ℕ) :=
  univ.filter fun X : Finset ((U × V) ⊕ (M × N)) =>
    d + 1 = 2 * t ∧ X.card = t ∧ OffLine X ∧
      ∃ D : Bend H K d, ∀ q ∈ X, D.OnSegment e q

omit [Fintype R] [Fintype S] [DecidableEq I] [DecidableEq J] [DecidableEq R]
  [DecidableEq M] [DecidableEq N] [DecidableEq U] [DecidableEq V] in
theorem mem_centers :
    X ∈ centers H K e d t ↔ d + 1 = 2 * t ∧ X.card = t ∧ OffLine X ∧
      ∃ D : Bend H K d, ∀ q ∈ X, D.OnSegment e q := by
  classical
  simp [centers]

section

omit [Fintype R] [Fintype S] [DecidableEq J]
variable [Finite R] [Finite S]

private theorem to_edge (he : GridMap e) (ht : 2 ≤ t) (ha : X ∈ centers H K e d t) :
    ¬ Split X ∧ ∃ Y, Across X Y t ∧ BendIn H K d e (X ∪ Y) := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite S
  obtain ⟨hd, hx, ho, D, hs⟩ := mem_centers.mp ha
  have hn := D.not_split he hs
  have hl : X ⊆ D.path e := fun q hq => D.mem_path.mpr (.inr (hs q hq))
  let Y := D.path e \ X
  have hy : Y.card = t := by
    unfold Y
    rw [card_sdiff_of_subset hl, D.card_path]
    omega
  have hc : D.corner e ∉ X := by
    intro h
    obtain ⟨p, hp⟩ := (hs _ h).data
    exact Sum.inl_ne_inr (e.injective hp)
  have hh := D.split_of_corner he (ht.trans hy.ge) (sdiff_subset (t := X))
    (mem_sdiff.mpr ⟨D.mem_path.mpr (.inl rfl), hc⟩)
  refine ⟨hn, Y, ⟨hx, hy, ho, hh.offLine, iff_of_false hn (not_not.mpr hh)⟩,
    D, D.path_subset_iff.mp ?_⟩
  exact (union_sdiff_of_subset hl).ge

private theorem from_edge (he : GridMap e) (ht : 2 * t ≤ d + 1)
    (ha : Across X Y t) (hs : Split Y) (hb : BendIn H K d e (X ∪ Y)) :
    X ∈ centers H K e d t := by
  let := Fintype.ofFinite R
  let := Fintype.ofFinite S
  obtain ⟨D, hD⟩ := hb
  obtain ⟨hd, hx, _, hj, hp⟩ := D.partition ht ha.1.le ha.2.1.le (D.path_subset_iff.mpr hD)
  have hc := Bend.corner_of_split he hs (show Y ⊆ D.path e by rw [hp]; exact subset_union_right)
  refine mem_centers.mpr ⟨hd, hx, ha.2.2.1, D, fun q hq => ?_⟩
  have hm : q ∈ D.path e := by rw [hp]; exact mem_union_left _ hq
  exact (D.mem_path.mp hm).resolve_left fun h => disjoint_left.mp hj hq (h.symm ▸ hc)

end

theorem center_iff (he : GridMap e) (hf : GridMap f) (ht : 2 * t ≤ d + 1) (ht' : 2 ≤ t) :
    X ∈ centers H K e d t ∪ centers Kᵀ Hᵀ f d t ↔
      ¬ Split X ∧ ∃ Y, s(X, Y) ∈ sectorGraph H K e f d t := by
  rw [mem_union]
  constructor
  · rintro (h | h)
    · obtain ⟨hn, Y, ha, hb⟩ := to_edge he ht' h
      exact ⟨hn, Y, mem_sectorGraph.mpr ⟨ha, .inl hb⟩⟩
    · obtain ⟨hn, Y, ha, hb⟩ := to_edge hf ht' h
      exact ⟨hn, Y, mem_sectorGraph.mpr ⟨ha, .inr hb⟩⟩
  · rintro ⟨hx, Y, hy⟩
    obtain ⟨ha, hb⟩ := mem_sectorGraph.mp hy
    have hs := ha.symm.2.2.2.2.mpr hx
    exact hb.imp (from_edge he ht ha hs) (from_edge hf ht ha hs)

/-- **No matching optimization is needed within a Pauli sector.**
The centers in the two physical blocks form a minimum cover. -/
theorem matchingNumber_sectorGraph (hd : (d : ℕ∞) ≤ (hgp H K).xDistance)
    (ht : 2 * t ≤ d + 1) (ht' : 2 ≤ t) (he : GridMap e) (hf : GridMap f)
    (hswap : ∀ i j, e (.inl (i, j)) = f (.inr (j, i)))
    (hsep : ∀ i j, e (.inl i) ≠ f (.inl j)) :
    matchingNumber (sectorGraph H K e f d t) =
      (centers H K e d t).card + (centers Kᵀ Hᵀ f d t).card := by
  classical
  let C := centers H K e d t ∪ centers Kᵀ Hᵀ f d t
  have hdis : Disjoint (centers H K e d t) (centers Kᵀ Hᵀ f d t) := by
    refine disjoint_left.mpr ?_
    intro A ha hb
    obtain ⟨_, _, ⟨p, hp, _⟩, D, hh⟩ := mem_centers.mp ha
    obtain ⟨_, _, _, E, hh'⟩ := mem_centers.mp hb
    obtain ⟨i, rfl⟩ := (hh p hp).data
    obtain ⟨j, hj⟩ := (hh' _ hp).data
    exact hsep _ _ hj.symm
  rw [← card_union_of_disjoint hdis]
  have hc (X) := center_iff (H := H) (K := K) (X := X) he hf ht ht'
  apply le_antisymm
  · apply matchingNumber_le_cover (bipartite_acrossGraph _ _).loopless
    intro A B hab
    by_cases h : Split A
    · exact .inr ((hc B).mpr ⟨(mem_sectorGraph.mp hab).1.2.2.2.2.mp h, A,
        by rwa [Sym2.eq_swap]⟩)
    · exact .inl ((hc A).mpr ⟨h, B, hab⟩)
  · have hp (X : C) := (hc _).mp X.property
    choose g hg using (fun X : C => (hp X).2)
    have hs (X : C) : Split (g X) := (mem_sectorGraph.mp (hg X)).1.symm.2.2.2.2.mpr (hp X).1
    change C.card ≤ _
    rw [← Fintype.card_coe, ← card_univ]
    refine le_matchingNumber_of_pairs univ Subtype.val g Subtype.val_injective.injOn ?_ ?_
      (fun i _ => hg i)
    · intro i _ j _ hij
      exact Subtype.ext (Bend.unique_partner hd ht he hf hswap (hs i) (hg i)
        (by rw [hij]; exact hg j))
    · intro i _ j _ hij
      exact (hp i).1 (hij.symm ▸ hs j)

end HGP
