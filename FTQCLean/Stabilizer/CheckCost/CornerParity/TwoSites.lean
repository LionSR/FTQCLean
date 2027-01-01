/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Rows

/-!
# Pairs covered by two sites

The first site covers only pairs between three disjoint classes.
Put its inactive rows into any one class. Within each class, only
rows active at the second site can contribute further pairs, at
most a third of the square of their number. Counting the union is
important when two sites together supply many triangle labels.
-/

open Finset

namespace Symp.Checks.Corners.TwoSites

variable {κ : Type*} [DecidableEq κ] {A B C D : Finset κ}

private def edges (A B : Finset κ) : Finset (Finset κ) :=
  (A ×ˢ B).image fun p => {p.1, p.2}

private def across (A B C : Finset κ) := edges A B ∪ edges A C ∪ edges B C

private theorem edge_le (A B : Finset κ) : #(edges A B) ≤ #A * #B :=
  card_image_le.trans_eq (card_product _ _)

private theorem across_le (A B C : Finset κ) :
    #(across A B C) ≤ #A * #B + #A * #C + #B * #C :=
  (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (edge_le A B) (edge_le A C))) (edge_le B C))

private theorem edge {x y : κ} (hx : x ∈ A) (hy : y ∈ B) :
    {x, y} ∈ edges A B :=
  mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, rfl⟩

private theorem between {x y : κ} (hx : x ∈ A ∪ B ∪ C) (hy : y ∈ A ∪ B ∪ C) :
    {x, y} ∈ across A B C ∨ (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) ∨ (x ∈ C ∧ y ∈ C) := by
  simp only [across, mem_union] at *
  rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
  · exact .inr (.inl ⟨hx, hy⟩)
  · exact .inl (.inl (.inl (edge hx hy)))
  · exact .inl (.inl (.inr (edge hx hy)))
  · rw [Finset.pair_comm]
    exact .inl (.inl (.inl (edge hy hx)))
  · exact .inr (.inr (.inl ⟨hx, hy⟩))
  · exact .inl (.inr (edge hx hy))
  · rw [Finset.pair_comm]
    exact .inl (.inl (.inr (edge hy hx)))
  · rw [Finset.pair_comm]
    exact .inl (.inr (edge hy hx))
  exact .inr (.inr (.inr ⟨hx, hy⟩))

variable {ι : Type*} [DecidableEq ι] {U : Finset ι} {i : ι}

private theorem src {E : Finset κ} (h : E ∈ sources U i A B) :
    ∃ x ∈ A, ∃ y ∈ B, E = {x, y} := by
  unfold sources at h
  split at h
  · simp at h
  obtain ⟨⟨x, y⟩, hh, rfl⟩ := mem_image.mp h
  exact ⟨x, (mem_product.mp hh).1, y, (mem_product.mp hh).2, rfl⟩

variable [Fintype κ] (g : κ → Symp ι F2)

private def inside (i : ι) (D : Finset κ) :=
  across (D ∩ xr g i) (D ∩ yr g i) (D ∩ zr g i)

private theorem first (p : ι) (hc : yr g p ⊆ C) :
    supply g U p ⊆ across (xr g p) (zr g p) C := by
  intro E h
  simp only [supply, across, mem_union] at h ⊢
  rcases h with (h | h) | h
  · obtain ⟨_, hx, _, hy, rfl⟩ := src h
    exact .inl (.inr (edge hx (hc hy)))
  · obtain ⟨_, hx, _, hy, rfl⟩ := src h
    exact .inr (edge hx (hc hy))
  obtain ⟨_, hx, _, hy, rfl⟩ := src h
  exact .inl (.inl (edge hx hy))

private theorem second (i : ι) (h : A ∪ B ∪ C = univ) :
    supply g U i ⊆ across A B C ∪ inside g i A ∪ inside g i B ∪ inside g i C := by
  intro E he
  have hf (x : κ) : x ∈ A ∪ B ∪ C := by rw [h]; exact mem_univ _
  have hh : ∃ x y, E = {x, y} ∧ ∀ D : Finset κ, x ∈ D → y ∈ D → E ∈ inside g i D := by
    simp only [supply, mem_union] at he
    rcases he with (he | he) | he
    · obtain ⟨x, hx, y, hy, rfl⟩ := src he
      refine ⟨x, y, rfl, fun _ ha hb => ?_⟩
      simp only [inside, across, mem_union]
      exact .inl (.inl (edge (mem_inter.mpr ⟨ha, hx⟩) (mem_inter.mpr ⟨hb, hy⟩)))
    · obtain ⟨x, hx, y, hy, rfl⟩ := src he
      refine ⟨x, y, rfl, fun _ ha hb => ?_⟩
      simp only [inside, across, mem_union]
      rw [Finset.pair_comm]
      exact .inr (edge (mem_inter.mpr ⟨hb, hy⟩) (mem_inter.mpr ⟨ha, hx⟩))
    obtain ⟨x, hx, y, hy, rfl⟩ := src he
    refine ⟨x, y, rfl, fun _ ha hb => ?_⟩
    simp only [inside, across, mem_union]
    exact .inl (.inr (edge (mem_inter.mpr ⟨ha, hx⟩) (mem_inter.mpr ⟨hb, hy⟩)))
  obtain ⟨x, y, rfl, hh⟩ := hh
  simp only [mem_union]
  rcases between (hf x) (hf y) with h | h | h | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr (hh A h.1 h.2)))
  · exact .inl (.inr (hh B h.1 h.2))
  exact .inr (hh C h.1 h.2)

variable [Fintype ι]

omit [Fintype κ] in
private theorem parts (D : Finset κ) (hab : Disjoint A B) (hac : Disjoint A C)
    (hbc : Disjoint B C) :
    #(D ∩ (A ∪ B ∪ C)) = #(D ∩ A) + #(D ∩ B) + #(D ∩ C) := by
  have hd : Disjoint (D ∩ A ∪ D ∩ B) (D ∩ C) := disjoint_union_left.mpr
    ⟨hac.mono inter_subset_right inter_subset_right, hbc.mono inter_subset_right inter_subset_right⟩
  rw [inter_union_distrib_left, inter_union_distrib_left, card_union_of_disjoint hd,
    card_union_of_disjoint (hab.mono inter_subset_right inter_subset_right)]

private theorem inside_le (i : ι) (D : Finset κ) :
    3 * #(inside g i D) ≤ #(D ∩ active g i) ^ 2 := by
  have he := parts D (xz g i) (xy g i) (zy g i)
  rw [← active_eq g i] at he
  have hh := three_types he.symm
  rw [Nat.le_div_iff_mul_le (by decide)] at hh
  have ht := across_le (D ∩ xr g i) (D ∩ yr g i) (D ∩ zr g i)
  unfold inside
  linarith only [ht, hh]

private theorem numerical {a b c x y z W : ℕ} (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c)
    (hw : 3 * W ≤ 3 * (a * b + a * c + b * c) + x ^ 2 + y ^ 2 + z ^ 2) :
    294 * W + (7 * (a + b + c) - 3 * (x + y + z)) ^ 2 ≤ 147 * (a + b + c) ^ 2 := by
  have hs := Nat.sub_add_cancel (by omega : 3 * (x + y + z) ≤ 7 * (a + b + c))
  let u := 7 * (a : ℤ) - 3 * x
  let v := 7 * (b : ℤ) - 3 * y
  let w := 7 * (c : ℤ) - 3 * z
  have hh : (u + v + w) ^ 2 ≤ 3 * (u ^ 2 + v ^ 2 + w ^ 2) := by
    linarith only [sq_nonneg (u - v), sq_nonneg (v - w), sq_nonneg (w - u)]
  zify at hs ⊢
  rw [show (↑(7 * (a + b + c) - 3 * (x + y + z)) : ℤ) = u + v + w by
    unfold u v w; linarith only [hs]]
  unfold u v w at hh ⊢
  nlinarith only [hh, hw, Nat.mul_le_mul_left x ha, Nat.mul_le_mul_left y hb,
    Nat.mul_le_mul_left z hc, Nat.zero_le (x ^ 2), Nat.zero_le (y ^ 2), Nat.zero_le (z ^ 2)]

/-- A loss depending on the load at the second site. Here the
first site is unconstrained, apart from having three Pauli classes. -/
theorem union_bound (U : Finset ι) (p i : ι) :
    294 * #(supply g U p ∪ supply g U i) +
      (7 * Fintype.card κ - 3 * siteLoad g i) ^ 2 ≤ 147 * Fintype.card κ ^ 2 := by
  let A := xr g p
  let B := zr g p
  let C := (A ∪ B)ᶜ
  have hab : Disjoint A B := xz g p
  have hac : Disjoint A C := disjoint_compl_right.mono_left subset_union_left
  have hbc : Disjoint B C := disjoint_compl_right.mono_left subset_union_right
  have hcov : A ∪ B ∪ C = univ := union_compl _
  have hy : yr g p ⊆ C := by
    intro j hj
    exact mem_compl.mpr (disjoint_right.mp
      (disjoint_union_left.mpr ⟨xy g p, zy g p⟩) hj)
  have hn := parts univ hab hac hbc
  rw [hcov, univ_inter, univ_inter, univ_inter, univ_inter, card_univ] at hn
  have he := parts (active g i) hab hac hbc
  rw [hcov, inter_univ, inter_comm _ A, inter_comm _ B, inter_comm _ C] at he
  change siteLoad g i = _ at he
  have hu : supply g U p ∪ supply g U i ⊆
      across A B C ∪ inside g i A ∪ inside g i B ∪ inside g i C :=
    union_subset ((first g p hy).trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left))) (second g i hcov)
  have ht := (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (across_le A B C) _)) _)) _))
  rw [hn, he]
  apply numerical (card_le_card inter_subset_left) (card_le_card inter_subset_left)
    (card_le_card inter_subset_left)
  have := inside_le g i A
  have := inside_le g i B
  have := inside_le g i C
  omega

end Symp.Checks.Corners.TwoSites
