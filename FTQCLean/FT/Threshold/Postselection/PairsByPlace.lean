/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.MalignantCounts
import Mathlib.Tactic.Linarith

/-!
# Malignant sets of locations with different error rates, by places

The rate of a location after one level of a simulation is the sum, over the malignant sets of its
exRec, of the products of the rates of their locations (`LevelReduction.rate`). When the malignant
sets are pairs and sets of three locations, and the locations are grouped into *places* so that
whether a pair is malignant depends on the two places only, this sum is at most
`(∑ W i W j) / 2 + (∑ W i) ^ 3 / 6`, where `W i` is the total rate of the place `i` and the first
sum is over the ordered malignant pairs of places.

## Main statements

* `PostSelect.sum_powersetCard_three_le`: the sum over the sets of three locations.
* `PostSelect.sum_prod_le_places`: **the bound by places.**

Source: K. M. Svore, D. P. DiVincenzo and B. M. Terhal, arXiv:quant-ph/0604090, Section 4 (the
failure rates of exRecs from the malignant pairs by types of locations, and all sets of three
locations).
-/

open Finset

namespace PostSelect

variable {Loc : Type*}

/-- The products of the rates of the sets of three locations of `R` add up to at most the cube of
the total rate over `6`. -/
theorem sum_powersetCard_three_le (R : Finset Loc) {p : Loc → ℝ} (hp : ∀ l ∈ R, 0 ≤ p l) :
    ∑ S ∈ R.powersetCard 3, ∏ l ∈ S, p l ≤ (∑ l ∈ R, p l) ^ 3 / 6 := by
  classical
  induction R using Finset.induction_on with
  | empty => rw [Finset.powersetCard_eq_empty.2 (by simp)]; simp
  | insert x R hx ih =>
    have hp' : ∀ l ∈ R, 0 ≤ p l := fun l hl => hp l (mem_insert_of_mem hl)
    have h2 : ∑ S ∈ R.powersetCard 2, ∏ l ∈ S, p l ≤ (∑ l ∈ R, p l) ^ 2 / 2 := by
      rw [sum_powersetCard_two]
      have := sum_nonneg fun l (_ : l ∈ R) => sq_nonneg (p l)
      linarith
    rw [powersetCard_succ_insert hx, sum_union, sum_image, sum_insert hx]
    · have h1 : ∀ S ∈ R.powersetCard 2, ∏ l ∈ insert x S, p l = p x * ∏ l ∈ S, p l :=
        fun S hS => prod_insert fun h => hx ((mem_powersetCard.1 hS).1 h)
      rw [sum_congr rfl h1, ← mul_sum]
      have h0 := hp x (mem_insert_self x R)
      have hs := sum_nonneg hp'
      have h3 := mul_le_mul_of_nonneg_left h2 h0
      have h4 := mul_nonneg h0 (mul_nonneg h0 hs)
      have h5 := mul_nonneg h0 (mul_nonneg h0 h0)
      nlinarith [ih hp']
    · intro T hT T' hT' h
      have hxT : x ∉ T := fun h' => hx ((mem_powersetCard.1 hT).1 h')
      have hxT' : x ∉ T' := fun h' => hx ((mem_powersetCard.1 hT').1 h')
      rw [← erase_insert hxT, h, erase_insert hxT']
    · refine disjoint_left.2 fun T hT hT' => ?_
      obtain ⟨T', -, rfl⟩ := mem_image.1 hT'
      exact hx ((mem_powersetCard.1 hT).1 (mem_insert_self x T'))

/-- The sum over a family of pairs of locations, by ordered pairs. -/
theorem two_mul_sum_pairs_le [DecidableEq Loc] (E : Finset Loc) (F : Finset (Finset Loc))
    (hF : ∀ S ∈ F, S ⊆ E ∧ #S = 2) {p : Loc → ℝ} (hp : ∀ l, 0 ≤ p l) :
    2 * ∑ S ∈ F, ∏ l ∈ S, p l ≤
      ∑ x ∈ (E ×ˢ E).filter (fun x => x.1 ≠ x.2 ∧ ({x.1, x.2} : Finset Loc) ∈ F),
        p x.1 * p x.2 := by
  rw [← sum_fiberwise_of_maps_to (t := F) (g := fun x : Loc × Loc => ({x.1, x.2} : Finset Loc))
    fun x hx => (mem_filter.mp hx).2.2, mul_sum]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨hE, hc⟩ := hF S hS
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  have ha : a ∈ E := hE (by simp)
  have hb : b ∈ E := hE (by simp)
  have hsub : ({(a, b), (b, a)} : Finset (Loc × Loc)) ⊆
      ((E ×ˢ E).filter fun x => x.1 ≠ x.2 ∧ ({x.1, x.2} : Finset Loc) ∈ F).filter
        fun x => ({x.1, x.2} : Finset Loc) = {a, b} := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp [ha, hb, hab, hS]
    · rw [mem_singleton] at hx
      subst hx
      have h : ({b, a} : Finset Loc) = {a, b} := pair_comm b a
      simp [ha, hb, hab.symm, h, hS]
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
    mul_nonneg (hp _) (hp _))
  rw [prod_pair hab, sum_pair (by simp [hab])]
  ring

/-- **The malignant sets by places** (arXiv:quant-ph/0604090, Section 4): if the sets of the family
`F` are sets of three locations of `E`, or pairs of locations at two places `i`, `j` with `M i j`,
the products of their rates add up to at most `(∑ W i W j) / 2 + (∑ W i) ^ 3 / 6`, the first sum
over the ordered pairs of places with `M i j`, where `W i` bounds the total rate of the locations
of `E` at the place `i`. -/
theorem sum_prod_le_places [DecidableEq Loc] (E : Finset Loc) (F : Finset (Finset Loc))
    (pl : Loc → ℕ) (N : ℕ) (M : ℕ → ℕ → Prop) [DecidableRel M] (hN : ∀ l ∈ E, pl l < N)
    (hF : ∀ S ∈ F, S ⊆ E ∧
      (#S = 3 ∨ #S = 2 ∧ ∀ a b, a ≠ b → S = {a, b} → M (pl a) (pl b)))
    {p : Loc → ℝ} (hp : ∀ l, 0 ≤ p l) {W : ℕ → ℝ}
    (hW : ∀ i < N, ∑ l ∈ E with pl l = i, p l ≤ W i) :
    ∑ S ∈ F, ∏ l ∈ S, p l ≤
      (∑ i ∈ range N, ∑ j ∈ range N, if M i j then W i * W j else 0) / 2 +
        (∑ i ∈ range N, W i) ^ 3 / 6 := by
  have hW0 : ∀ i < N, 0 ≤ W i := fun i hi => (sum_nonneg fun l _ => hp l).trans (hW i hi)
  have hE : ∑ l ∈ E, p l ≤ ∑ i ∈ range N, W i := by
    rw [← sum_fiberwise_of_maps_to (t := range N) (g := pl) fun l hl => mem_range.mpr (hN l hl)]
    exact sum_le_sum fun i hi => hW i (mem_range.mp hi)
  rw [← sum_filter_add_sum_filter_not F fun S => #S = 2]
  refine add_le_add ?_ ?_
  · rw [le_div_iff₀ two_pos, mul_comm]
    refine (two_mul_sum_pairs_le E _ (fun S hS => ?_) hp).trans ?_
    · obtain ⟨hS, hc⟩ := mem_filter.mp hS
      exact ⟨(hF S hS).1, hc⟩
    refine (sum_le_sum_of_subset_of_nonneg (t := (E ×ˢ E).filter fun x => M (pl x.1) (pl x.2))
      (fun x hx => ?_) fun x _ _ => mul_nonneg (hp _) (hp _)).trans ?_
    · obtain ⟨hx, hne, hS⟩ := mem_filter.mp hx
      obtain ⟨hS, hc⟩ := mem_filter.mp hS
      refine mem_filter.mpr ⟨hx, ?_⟩
      rcases (hF _ hS).2 with h | ⟨-, h⟩
      · omega
      · exact h _ _ hne rfl
    rw [sum_filter, sum_product]
    have h1 : ∀ f : ℕ → Loc → ℝ, ∑ l ∈ E, f (pl l) l =
        ∑ i ∈ range N, ∑ l ∈ E with pl l = i, f i l := fun f => by
      rw [← sum_fiberwise_of_maps_to (t := range N) (g := pl) fun l hl =>
        mem_range.mpr (hN l hl)]
      refine sum_congr rfl fun i _ => sum_congr rfl fun l hl => ?_
      rw [(mem_filter.mp hl).2]
    calc ∑ a ∈ E, ∑ b ∈ E, (if M (pl a) (pl b) then p a * p b else 0)
        = ∑ i ∈ range N, ∑ a ∈ E with pl a = i, ∑ j ∈ range N, ∑ b ∈ E with pl b = j,
            (if M i j then p a * p b else 0) := by
          rw [h1 fun i a => ∑ b ∈ E, (if M i (pl b) then p a * p b else 0)]
          refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
          rw [h1 fun j b => if M i j then p a * p b else 0]
      _ = ∑ i ∈ range N, ∑ j ∈ range N, if M i j then
            (∑ a ∈ E with pl a = i, p a) * ∑ b ∈ E with pl b = j, p b else 0 := by
          refine sum_congr rfl fun i _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          split_ifs
          · rw [sum_mul_sum]
          · simp
      _ ≤ _ := by
          refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
          rw [mem_range] at hi hj
          split_ifs
          · exact mul_le_mul (hW i hi) (hW j hj) (sum_nonneg fun l _ => hp l) (hW0 i hi)
          · exact le_rfl
  · refine (sum_le_sum_of_subset_of_nonneg (t := E.powersetCard 3) (fun S hS => ?_) fun S _ _ =>
      prod_nonneg fun l _ => hp l).trans ((sum_powersetCard_three_le E fun l _ => hp l).trans ?_)
    · obtain ⟨hS, hc⟩ := mem_filter.mp hS
      obtain ⟨h1, h2⟩ := hF S hS
      exact mem_powersetCard.mpr ⟨h1, h2.resolve_right fun h => hc h.1⟩
    · have h0 := sum_nonneg fun l (_ : l ∈ E) => hp l
      gcongr

end PostSelect
