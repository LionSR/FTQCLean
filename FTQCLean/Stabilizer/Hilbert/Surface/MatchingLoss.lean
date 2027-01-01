/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Surface.Orientations

/-!
# The exact correction from turns on an open patch

The canonical pairs match every pure mask incident to an edge, except
that the two orientations need a separate treatment for a three by
three square. The coefficient is quadratic in the linear size times
a central binomial coefficient on large odd squares.
-/

open Finset Matrix CSSCode

namespace HGP.OpenPatch

open Edmonds

variable {m n a b d t : ℕ}
  {e : Qubit m n ≃ Qubit a b} {X Y W : Finset (Qubit a b)}

namespace Index

theorem paired (ht : 2 ≤ t) (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2) (P : Index m n t) :
    s(plain P, mixed P) ∈ bendGraph (code m n) t := by
  rw [edge_iff ht hm hn, Turn.bendIn_iff (by omega), Turn.bendIn_iff (by omega)]
  rcases P with ⟨P, h⟩ | ⟨P, h⟩
  · exact ⟨P.across grid_refl ht h, .inl ⟨h, P.turn, (P.union_masks _).ge⟩⟩
  · exact ⟨P.across grid_swap ht h, .inr ⟨h, P.turn, (P.union_masks _).ge⟩⟩

theorem covers (ht : 2 ≤ t) (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2) {X Y : Finset (Qubit m n)}
    (h : s(X, Y) ∈ bendGraph (code m n) t) :
    ∃ P : Index m n t, plain P = X ∨ plain P = Y := by
  rw [edge_iff ht hm hn, Turn.bendIn_iff (by omega), Turn.bendIn_iff (by omega)] at h
  rcases h with ⟨ha, ⟨hl, T, hT⟩ | ⟨hl, T, hT⟩⟩
  · obtain ⟨P, hp⟩ := Turn.covers ht grid_refl hl ha hT
    exact ⟨.inl ⟨P, hl⟩, hp⟩
  · obtain ⟨P, hp⟩ := Turn.covers ht grid_swap hl ha hT
    exact ⟨.inr ⟨P, hl⟩, hp⟩

theorem matching_le (ht : 2 ≤ t) (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2) :
    matchingNumber (bendGraph (code m n) t) ≤
      ((univ : Finset (Index m n t)).image plain).card := by
  apply matchingNumber_le_cover (bipartite_acrossGraph _ _).loopless
  intro X Y h
  obtain ⟨P, hp⟩ := covers ht hm hn h
  exact hp.imp (fun he => mem_image.mpr ⟨P, mem_univ _, he⟩)
    (fun he => mem_image.mpr ⟨P, mem_univ _, he⟩)

theorem matching_eq (ht : 2 ≤ t) (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2) (h : 3 ≤ t ∨ m ≠ n) :
    matchingNumber (bendGraph (code m n) t) = Fintype.card (Index m n t) := by
  refine le_antisymm ((matching_le ht hm hn).trans (card_image_le.trans_eq card_univ)) ?_
  rw [← card_univ]
  refine le_matchingNumber_of_pairs univ plain mixed (plain_injective h).injOn
    (mixed_injective ht h).injOn ?_ (fun P _ => paired ht hm hn P)
  intro P _ Q _ he
  exact plain_nonsplit P (he.symm ▸ mixed_split Q ht)

end Index

def turnMultiplicity (m n t : ℕ) : ℕ :=
  (if n + 1 = 2 * t - 1 then 2 * m * (t - 1) else 0) +
  (if m + 1 = 2 * t - 1 then 2 * n * (t - 1) else 0)

private theorem card_variant (m n t : ℕ) : Fintype.card (Variant m n t) =
    (if n + 1 = 2 * t - 1 then 2 * m * (t - 1) else 0) * (2 * t - 1).choose t := by
  unfold Variant
  rw [Fintype.card_subtype]
  by_cases h : n + 1 = 2 * t - 1
  · rw [filter_true_of_mem (fun _ _ => h), card_univ, card_pick, ite_eq_left h, h]
  · simp [h]

theorem matching (ht : 2 ≤ t) (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2) (h : 3 ≤ t ∨ m ≠ n) :
    matchingNumber (bendGraph (code m n) t) =
      turnMultiplicity m n t * (2 * t - 1).choose t := by
  rw [Index.matching_eq ht hm hn h]
  unfold Index
  rw [Fintype.card_sum, card_variant, card_variant, turnMultiplicity, add_mul]

/-- Exact coefficient, including ties and unequal side lengths. -/
theorem leadingRisk (ht : 2 ≤ t) (hm : 2 * t ≤ m + 2) (hn : 2 * t ≤ n + 2) (h : 3 ≤ t ∨ m ≠ n) :
    (code m n).leadingRisk t =
      (((rectangularMultiplicity (m + 1) (n + 1) t + turnMultiplicity m n t) *
        (2 * t - 1).choose t : ℕ) : ℝ) := by
  rw [HGP.leadingRisk_eq (distance_layer hm hn) (by omega) ht, straight_loss ht hm hn,
    matching ht hm hn h, add_mul, Nat.cast_add]

end HGP.OpenPatch

/-- The leading coefficient for a square open code of odd distance
`2t - 1 ≥ 5`. Here `m` is distance minus one. -/
theorem leadingRisk_surfaceCode_odd {m t : ℕ} (ht : 3 ≤ t) (hd : m + 1 = 2 * t - 1) :
    (surfaceCode m).toStabCode.leadingRisk t =
      ((2 * (m + 1 + m ^ 2) * (2 * t - 1).choose t : ℕ) : ℝ) := by
  have hle : m + 1 ≤ 2 * t := by omega
  rw [surfaceCode, HGP.OpenPatch.leadingRisk (t := t) (by omega) (by omega) (by omega) (.inl ht),
    HGP.rectangularMultiplicity, HGP.OpenPatch.turnMultiplicity, ite_eq_left hle, ite_eq_left hd]
  have hm : m = 2 * (t - 1) := by omega
  rw [hm]
  congr 1
  ring
