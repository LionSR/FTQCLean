/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.CornerParity.Rows

/-!
# Occupied rows and their parity cost

A two-incidence site with no zero column forces odd degree on
both of its rows. A three-incidence site can pay for two such
demands only if one label has at most one bit. At one selected
high-load site we retain the precise cost of a cut.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : κ → Symp ι F2)

/-- Three interactions with a short syndrome. At a nonfixed
site the local anticommutation graph is a two-edge star. -/
def stars := univ.filter fun i => siteLoad g i = 3 ∧ ∃ t, #(labels g (i, t)) ≤ 1

theorem light_disjoint_stars : Disjoint (light g 2) (stars g) := by
  apply disjoint_left.mpr
  intro i hi hj
  have : siteLoad g i ≤ 2 := (mem_filter.mp hi).2
  have : siteLoad g i = 3 := (mem_filter.mp hj).2.1
  omega

theorem oddRows_cost (i : ι) :
    #(oddRows g i) + (if siteLoad g i ≤ 1 then 2 else 0) ≤
      (if siteLoad g i ≤ 2 then 2 else 0) + (if i ∈ stars g then 2 else 0) + 4 * excess g i := by
  have hh := oddRows_le g i
  have he := oddRows_even g i
  unfold excess
  by_cases hl : siteLoad g i = 3
  · by_cases hs : i ∈ stars g
    · rw [ite_eq_left hs, ite_eq_right (show ¬siteLoad g i ≤ 1 by omega)]
      omega
    have hp (t) : 2 ≤ #(labels g (i, t)) := by
      by_contra! h
      exact hs (mem_filter.mpr ⟨mem_univ _, hl, t, by omega⟩)
    simp [oddRows_three g hl hp, hl]
  split_ifs <;> omega

/-- The maximum size of a local syndrome. -/
def widest (g : κ → Symp ι F2) (i : ι) :=
  max #(labels g (i, 0)) (max #(labels g (i, 1)) #(labels g (i, 2)))

omit [Fintype ι] [DecidableEq ι] in
theorem le_widest (i : ι) (t : Fin 3) : #(labels g (i, t)) ≤ widest g i := by
  unfold widest
  rcases show t = 0 ∨ t = 1 ∨ t = 2 by omega with rfl | rfl | rfl <;> omega

theorem widest_le (i : ι) : widest g i ≤ siteLoad g i :=
  max_le (label_le g i _) (max_le (label_le g i _) (label_le g i _))

/-- Size of the smallest local Pauli class. -/
def narrow (g : κ → Symp ι F2) (i : ι) := siteLoad g i - widest g i

theorem narrow_le (i : ι) : 3 * narrow g i ≤ siteLoad g i := by
  have := label_sum g i
  unfold narrow widest
  omega

/-- Restricting to fewer rows can only reduce the size of
each of the three local Pauli classes. -/
theorem class_rows [Fintype τ] (e : τ ↪ κ) (i : ι) (t : Fin 3) :
    siteLoad (g ∘ e) i - #(labels (g ∘ e) (i, t)) ≤
      siteLoad g i - #(labels g (i, t)) := by
  classical
  have h : #(active (g ∘ e) i \ labels (g ∘ e) (i, t)) ≤ #(active g i \ labels g (i, t)) := by
    refine card_le_card_of_injOn e (fun j hj => ?_) e.injective.injOn
    obtain ⟨ha, hb⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩,
      fun hj' => hb (mem_filter.mpr ⟨mem_univ _,
        by rw [columns_comp]; exact (mem_filter.mp hj').2⟩)⟩
  rw [card_sdiff_of_subset (label_active _ _ _), card_sdiff_of_subset (label_active _ _ _)] at h
  exact h

theorem narrow_rows [Fintype τ] (e : τ ↪ κ) (i : ι) :
    narrow (g ∘ e) i ≤ narrow g i := by
  unfold narrow
  have h (t) : siteLoad (g ∘ e) i - widest (g ∘ e) i ≤
      siteLoad g i - #(labels g (i, t)) :=
    (Nat.sub_le_sub_left (le_widest _ _ t) _).trans (class_rows g e i t)
  have := h 0
  have := h 1
  have := h 2
  unfold widest at *
  omega

theorem oddRows_narrow [Fintype τ] (e : τ ↪ κ) (i : ι) :
    #(oddRows g i) + narrow (g ∘ e) i ≤ siteLoad g i := by
  have hh := class_rows g e i
  unfold narrow
  rcases oddRows_eq g i with h | ⟨t, ht⟩
  · rw [h.2.2, card_empty]
    have := hh 0
    have := le_widest (g ∘ e) i 0
    omega
  rw [ht]
  have := le_widest (g ∘ e) i t
  have := label_le g i t
  have := hh t
  omega

variable [DecidableEq κ]

/-- Distinct rows met on sites touched at most twice. -/
def occupied := (light g 2).biUnion (active g)

omit [DecidableEq ι] in
private theorem repeat_count (ho : ∀ j k, form (g j) (g k) = 0) :
    2 * #(univ.biUnion (oddRows g)) ≤ ∑ i, #(oddRows g i) := by
  have hh (j) : (if j ∈ univ.biUnion (oddRows g) then 2 else 0 : ℕ) ≤
      #(univ.filter fun i => j ∈ oddRows g i) := by
    split
    · rename_i hj
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hj
      obtain ⟨l, hl, hj⟩ := oddRows_repeated g ho hi
      exact one_lt_card.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, hj⟩, i,
        mem_filter.mpr ⟨mem_univ _, hi⟩, hl⟩
    omega
  have ht := sum_le_sum (s := univ) fun j _ => hh j
  simp only [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul]
    at ht
  simp only [card_filter] at ht
  rw [sum_comm (f := fun j i => if j ∈ oddRows g i then (1 : ℕ) else 0)] at ht
  simpa only [← card_filter, filter_mem_eq_inter, univ_inter, mul_comm] using ht

theorem occupied_cost (ho : ∀ j k, form (g j) (g k) = 0)
    (hp : ∀ i, siteLoad g i = 2 → ∀ t, 1 ≤ #(labels g (i, t))) :
    2 * #(occupied g) ≤ 2 * #(light g 1) + ∑ i, #(oddRows g i) := by
  have hu : occupied g ⊆ (light g 1).biUnion (active g) ∪ univ.biUnion (oddRows g) := by
    intro j hj
    obtain ⟨i, hi, hj⟩ := mem_biUnion.mp hj
    by_cases hl : siteLoad g i ≤ 1
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hl⟩, hj⟩)
    have he : siteLoad g i = 2 := by have := (mem_filter.mp hi).2; omega
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_univ _, by rwa [oddRows_two g he (hp _ he)]⟩)
  have hh : #((light g 1).biUnion (active g)) ≤ #(light g 1) := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (g := fun _ => 1) fun i hi => (mem_filter.mp hi).2).trans_eq (by simp [light])
  have := (card_le_card hu).trans (card_union_le _ _)
  have := repeat_count g ho
  omega

/-- **Parity constraint with one distinguished site.** Charge
the other heavy sites at most four times their excess. At the
chosen site keep the precise loss from its narrowest class,
even if some rows were later dropped. -/
theorem parity_budget [Fintype τ] (e : τ ↪ κ) (p : ι)
    (ho : ∀ j k, form (g j) (g k) = 0)
    (hp : ∀ i, siteLoad g i = 2 → ∀ t, 1 ≤ #(labels g (i, t))) :
    2 * #(occupied g) + narrow (g ∘ e) p + 3 * excess g p ≤
      2 * #(light g 2) + 2 * #(stars g) + 4 * (∑ i, excess g i) + 3 := by
  have h (i) :
      #(oddRows g i) + (if siteLoad g i ≤ 1 then 2 else 0) +
        (if i = p then narrow (g ∘ e) p + 3 * excess g p else 0) ≤
      (if siteLoad g i ≤ 2 then 2 else 0) + (if i ∈ stars g then 2 else 0) +
        4 * excess g i + (if i = p then 3 else 0) := by
    by_cases hi : i = p
    · subst i
      have := oddRows_narrow g e p
      rw [ite_eq_left rfl, ite_eq_left rfl]
      unfold excess
      split_ifs <;> omega
    simpa only [ite_eq_right hi, add_zero] using oddRows_cost g i
  have hh := sum_le_sum (s := univ) fun i _ => h i
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, smul_eq_mul, filter_eq', mem_univ, ↓reduceIte, card_singleton] at hh
  have hu := occupied_cost g ho hp
  unfold light at *
  omega

end Symp.Checks.Corners
