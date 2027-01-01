/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.HypergraphProduct.BendGraph

/-!
# The cost of a single bend

For a fixed bend at odd distance, every size-`t` data mask meeting
both segments has a unique complement containing the joint. These
pairs constitute a matching. The bound is uniform in the split.
-/

open Finset Matrix Edmonds

namespace HGP.Bend

variable {R I S J M N U V : Type}
variable {H : Matrix R I F2} {K : Matrix S J F2} {d t : ℕ}
  {e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))} {X Y : Finset ((U × V) ⊕ (M × N))}

variable [DecidableEq U] [DecidableEq V] [DecidableEq M] [DecidableEq N]

section Segment

variable [Fintype J]

private def segment (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))) (i : I) (x : J → F2) :
    Finset ((U × V) ⊕ (M × N)) :=
  (univ.filter fun j => x j ≠ 0).image fun j => e (.inl (i, j))

private theorem card_segment (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))) (i : I) (x : J → F2) :
    (segment e i x).card = hammingNorm x := by
  unfold segment
  rw [card_image_of_injective _ (by intro a b h; simpa using h)]
  rfl

private theorem mem_segment {i : I} {x : J → F2} {q : ((U × V) ⊕ (M × N))} :
    q ∈ segment e i x ↔ ∃ j, e (.inl (i, j)) = q ∧ x j ≠ 0 := by
  simp [segment, and_comm]

end Segment

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq S] [DecidableEq R]
  [Fintype R] [Fintype S]
variable (D : Bend H K d)

omit [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq I] in
private theorem card_data (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))) :
    (segment e D.a D.x ∪ segment e D.b D.y).card = d := by
  rw [card_union_of_disjoint, card_segment, card_segment, D.lengths]
  refine Finset.disjoint_left.mpr fun q hx hy => ?_
  obtain ⟨i, rfl, _⟩ := mem_segment.mp hx
  obtain ⟨j, h, _⟩ := mem_segment.mp hy
  exact D.ne.symm (congrArg Prod.fst (Sum.inl.inj (e.injective h)))

private def mixedData (e : ((I × J) ⊕ (R × S)) ≃ ((U × V) ⊕ (M × N))) (t : ℕ) :
    Finset (Finset ((U × V) ⊕ (M × N))) :=
  let A := segment e D.a D.x
  let B := segment e D.b D.y
  (A ∪ B).powersetCard t \ (A.powersetCard t ∪ B.powersetCard t)

omit [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq I] in
private theorem mixedData_mem (he : GridMap e) (hx : X ∈ D.mixedData e t) :
    X.card = t ∧ OffLine X ∧ ¬ Split X ∧ ∀ q ∈ X, D.OnSegment e q := by
  obtain ⟨hs, hn⟩ := mem_sdiff.mp hx
  obtain ⟨hu, hc⟩ := mem_powersetCard.mp hs
  have h (q) (hq : q ∈ X) : D.OnSegment e q :=
    (mem_union.mp (hu hq)).imp mem_segment.mp mem_segment.mp
  refine ⟨hc, ?_, D.not_split he h, h⟩
  obtain ⟨p, hp, hp'⟩ := Finset.not_subset.mp (show ¬ X ⊆ segment e D.b D.y from
    fun he => hn (mem_union_right _ (mem_powersetCard.mpr ⟨he, hc⟩)))
  obtain ⟨q, hq, hq'⟩ := Finset.not_subset.mp (show ¬ X ⊆ segment e D.a D.x from
    fun he => hn (mem_union_left _ (mem_powersetCard.mpr ⟨he, hc⟩)))
  obtain ⟨i, rfl, hi⟩ := mem_segment.mp ((mem_union.mp (hu hp)).resolve_right hp')
  obtain ⟨j, rfl, hj⟩ := mem_segment.mp ((mem_union.mp (hu hq)).resolve_left hq')
  exact ⟨_, hp, _, hq, (he.separate _ _).mpr
    ⟨D.ne, fun h : i = j => hj (h ▸ D.apart i hi)⟩⟩

variable [Fintype U] [Fintype V] [Fintype M] [Fintype N]
  {C : StabCode ((U × V) ⊕ (M × N))}

/-- A bend of segment lengths `a,b` creates at least
`choose d t - choose a t - choose b t` disjoint ambiguous pairs. -/
theorem matching_bound (he : GridMap e) (ht : 2 ≤ t) (hd : d + 1 = 2 * t)
    (hp : ¬ C.codeSpace.logicalRegions.Avoiding (D.path e)) :
    d.choose t ≤ matchingNumber (bendGraph C t) +
      ((hammingNorm D.x).choose t + (hammingNorm D.y).choose t) := by
  have hs (X) (h : X ∈ D.mixedData e t) : X ⊆ D.path e :=
    fun q hq => D.mem_path.mpr (.inr ((D.mixedData_mem he h).2.2.2 q hq))
  have hc (X) (h : X ∈ D.mixedData e t) : D.corner e ∈ D.path e \ X := by
    refine mem_sdiff.mpr ⟨D.mem_path.mpr (.inl rfl), fun hn => ?_⟩
    obtain ⟨p, he⟩ := ((D.mixedData_mem he h).2.2.2 _ hn).data
    simp [corner] at he
  have hm : (D.mixedData e t).card ≤ matchingNumber (bendGraph C t) := by
    refine le_matchingNumber_of_pairs _ id (fun X => D.path e \ X) Function.injective_id.injOn
      ?_ ?_ ?_
    · intro X hX Y hY h
      have h' := congrArg (fun V => D.path e \ V) h
      simpa only [Finset.sdiff_sdiff_eq_self (hs X hX), Finset.sdiff_sdiff_eq_self (hs Y hY)]
        using h'
    · intro X hX Y hY h
      change X = D.path e \ Y at h
      have hx : D.corner e ∈ X := h.symm ▸ hc Y hY
      exact (mem_sdiff.mp (hc X hX)).2 hx
    · intro X hX
      obtain ⟨hx, ho, hn, _⟩ := D.mixedData_mem he hX
      have hy : (D.path e \ X).card = t := by
        rw [card_sdiff_of_subset (hs X hX), D.card_path, hx]
        omega
      have hY := D.split_of_corner he (ht.trans hy.ge) sdiff_subset (hc X hX)
      exact mem_bendGraph.mpr ⟨⟨hx, hy, ho, hY.offLine,
        ⟨fun h => (hn h).elim, fun h => (h hY).elim⟩⟩, by
          change ¬ C.codeSpace.logicalRegions.Avoiding (X ∪ (D.path e \ X))
          rwa [union_sdiff_of_subset (hs X hX)]⟩
  let A := segment e D.a D.x
  let B := segment e D.b D.y
  have h : (powersetCard t (A ∪ B)).card ≤
      matchingNumber (bendGraph C t) + ((powersetCard t A).card + (powersetCard t B).card) :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add hm (card_union_le ..))
  simpa only [card_powersetCard, A, B, card_segment, D.card_data] using h

/-- A uniform jump, even when one segment has length one. -/
theorem matching_min (he : GridMap e) (ht : 2 ≤ t) (hd : d + 1 = 2 * t)
    (hp : ¬ C.codeSpace.logicalRegions.Avoiding (D.path e)) :
    (d - 1).choose (t - 1) ≤ matchingNumber (bendGraph C t) := by
  have pos (v : J → F2) (hv : K *ᵥ v = Pi.single D.s 1) : 0 < hammingNorm v := by
    apply hammingNorm_pos_iff.mpr
    rintro rfl
    rw [mulVec_zero] at hv
    simpa using congrFun hv D.s
  have hx := pos _ D.leftCheck
  have hy := pos _ D.rightCheck
  have hs := D.lengths
  have hu : (hammingNorm D.x).choose t + (hammingNorm D.y).choose t ≤ (d - 1).choose t := by
    by_cases h : hammingNorm D.x < t
    · rw [Nat.choose_eq_zero_of_lt h, zero_add]
      exact Nat.choose_le_choose t (by omega)
    · rw [Nat.choose_eq_zero_of_lt (show hammingNorm D.y < t by omega), add_zero]
      exact Nat.choose_le_choose t (by omega)
  have h := D.matching_bound he ht hd hp
  rw [Nat.choose_eq_choose_pred_add (by omega : 0 < d) (by omega : 0 < t)] at h
  omega

end HGP.Bend
