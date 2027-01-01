/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ProductCodes.HGP.Sectors

/-!
# The neighborhoods of critical masks in a hypergraph product

Only a weight-two check can change the row of a critical logical word.
Consequently a site can see at most one further row per incident check,
even when some other checks are heavy. The two coordinate directions
and the possible single site in the opposite block contribute additively.
-/

open Finset Matrix CSSCode

namespace HGP

variable {R I S J : Type}
  [Fintype I] [Fintype J] [Fintype R] [Fintype S]
  {H : Matrix R I F2} {K : Matrix S J F2} {L Δ : ℕ}

/-- Coordinates related by at most one weight-two check. -/
def Near (H : Matrix R I F2) (i u : I) : Prop :=
  i = u ∨ ∃ r, H r i ≠ 0 ∧ H r u ≠ 0 ∧ hammingNorm (H.row r) = 2

/-- The two qubits lie in the same coordinate band or at a possible
joint between the two blocks. -/
def Touch (H : Matrix R I F2) (K : Matrix S J F2) :
    ((I × J) ⊕ (R × S)) → ((I × J) ⊕ (R × S)) → Prop
  | .inl (i, j), .inl (u, v) => Near H i u ∨ Near K j v
  | .inl (i, j), .inr (r, s) => H r i ≠ 0 ∨ K s j ≠ 0
  | .inr (r, s), .inl (i, j) => H r i ≠ 0 ∨ K s j ≠ 0
  | .inr (r, s), .inr (u, v) => Near Hᵀ r u ∨ Near Kᵀ s v

open scoped Classical in
noncomputable def neighborhood (H : Matrix R I F2) (K : Matrix S J F2)
    (q : ((I × J) ⊕ (R × S))) := univ.filter (Touch H K q)

theorem mem_neighborhood {q q' : ((I × J) ⊕ (R × S))} :
    q' ∈ neighborhood H K q ↔ Touch H K q q' := by
  classical
  simp [neighborhood]

theorem Touch.swap {q q' : ((J × I) ⊕ (S × R))} (h : Touch K H q q') :
    Touch H K (hgpSwapEquiv S J R I q) (hgpSwapEquiv S J R I q') := by
  rcases q with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases q' with ⟨c, d⟩ | ⟨c, d⟩ <;> exact Or.symm h

theorem Touch.exchange {q q' : ((R × S) ⊕ (I × J))} (h : Touch Hᵀ Kᵀ q q') :
    Touch H K (Sum.swap q) (Sum.swap q') := by
  rcases q with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases q' with ⟨c, d⟩ | ⟨c, d⟩ <;> exact h

private theorem band_le (hc : H.ColWeightLe Δ) (i : I) :
    ∃ B : Finset I, B.card ≤ Δ + 1 ∧ ∀ u, Near H i u → u ∈ B := by
  classical
  let U := univ.filter fun r => H r i ≠ 0
  let W := U.filter fun r => hammingNorm (H.row r) = 2
  let f (r) := (univ.filter fun j => H r j ≠ 0).erase i
  have hh : W.card ≤ Δ := (filter_subset _ _ |> card_le_card).trans (hc i)
  have hs (r) (hr : r ∈ W) : (f r).card ≤ 1 := by
    obtain ⟨hr, he⟩ := mem_filter.mp hr
    have hi : i ∈ univ.filter (fun j => H r j ≠ 0) :=
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2⟩
    change (univ.filter fun j => H r j ≠ 0).card = 2 at he
    unfold f
    rw [card_erase_of_mem hi, he]
  have hcard := card_biUnion_le_card_mul W f 1 hs
  refine ⟨insert i (W.biUnion f), (card_insert_le ..).trans (by omega), ?_⟩
  intro u hu
  rcases eq_or_ne u i with rfl | hn
  · exact mem_insert_self ..
  obtain ⟨r, hi, hj, ht⟩ := hu.resolve_left hn.symm
  exact mem_insert_of_mem (mem_biUnion.mpr
    ⟨r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi⟩, ht⟩,
      mem_erase.mpr ⟨hn, mem_filter.mpr ⟨mem_univ _, hj⟩⟩⟩)

private theorem first_bound (hi : Fintype.card I + Fintype.card J ≤ L)
    (hr : Fintype.card R + Fintype.card S ≤ L) (hh : H.ColWeightLe Δ)
    (hk : K.ColWeightLe Δ) (i : I) (j : J) :
    (neighborhood H K (.inl (i, j))).card ≤ (1 + 2 * Δ) * L := by
  classical
  obtain ⟨U, hu, hU⟩ := band_le hh i
  obtain ⟨V, hv, hV⟩ := band_le hk j
  let A := univ.filter fun r => H r i ≠ 0
  let B := univ.filter fun s => K s j ≠ 0
  let F := U ×ˢ (univ : Finset J) ∪ univ ×ˢ V
  let G := A ×ˢ (univ : Finset S) ∪ univ ×ˢ B
  have hs : neighborhood H K (.inl (i, j)) ⊆ F.image Sum.inl ∪ G.image Sum.inr := by
    intro q hq
    rw [mem_neighborhood] at hq
    rcases q with ⟨u, v⟩ | ⟨r, s⟩
    · refine mem_union_left _ (mem_image_of_mem _ ?_)
      simpa [F] using (show u ∈ U ∨ v ∈ V from Or.imp (hU u) (hV v) hq)
    · refine mem_union_right _ (mem_image_of_mem _ ?_)
      simpa [G, A, B] using (show H r i ≠ 0 ∨ K s j ≠ 0 from hq)
  refine (card_le_card hs).trans ((card_union_le ..).trans
    ((Nat.add_le_add card_image_le card_image_le).trans ?_))
  have hF : F.card ≤ (Δ + 1) * L := by
    refine (card_union_le ..).trans ?_
    rw [card_product, card_product, card_univ, card_univ]
    nlinarith
  have hG : G.card ≤ Δ * L := by
    have ha : A.card ≤ Δ := hh i
    have hb : B.card ≤ Δ := hk j
    refine (card_union_le ..).trans ?_
    rw [card_product, card_product, card_univ, card_univ]
    nlinarith
  exact (Nat.add_le_add hF hG).trans (le_of_eq (by ring))

theorem card_neighborhood (hi : Fintype.card I + Fintype.card J ≤ L)
    (hr : Fintype.card R + Fintype.card S ≤ L) (hh : H.ColWeightLe Δ)
    (hk : K.ColWeightLe Δ) (hH : H.RowWeightLe Δ) (hK : K.RowWeightLe Δ)
    (q : ((I × J) ⊕ (R × S))) : (neighborhood H K q).card ≤ (1 + 2 * Δ) * L := by
  rcases q with ⟨i, j⟩ | ⟨r, s⟩
  · exact first_bound hi hr hh hk i j
  refine le_trans ?_ (first_bound (H := Hᵀ) (K := Kᵀ) hr hi hH hK r s)
  refine card_le_card_of_injOn Sum.swap ?_ (Equiv.sumComm _ _).injective.injOn
  exact fun q h => mem_neighborhood.mpr (Touch.exchange (H := Hᵀ) (K := Kᵀ)
    (mem_neighborhood.mp h))

end HGP
