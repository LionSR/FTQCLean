/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Corners.Price

/-!
# A second moment of excess site loads

A clean site costs three incidences or more. At three incidences,
each of its three pairs must be supplied by another site.
Charge low-degree exceptions only for the pairs they can actually
supply, and bound the other contributions quadratically in the
excess above three.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  {g : κ → Symp ι F2} {U : Finset ι}

/-- Number of interactions above three on a single site. -/
def excess (g : κ → Symp ι F2) (i : ι) := siteLoad g i - 3

/-- Sites below a given degree threshold (inclusive). -/
def light (g : κ → Symp ι F2) (d : ℕ) := univ.filter fun i => siteLoad g i ≤ d

theorem incidence_identity (g : κ → Symp ι F2) (ht : ∀ i, 1 ≤ siteLoad g i) :
    3 * Fintype.card ι + ∑ i, excess g i =
      (∑ j, weight (g j)) + #(light g 1) + #(light g 2) := by
  have hh (i : ι) : 3 + excess g i = siteLoad g i +
      (if siteLoad g i ≤ 1 then 1 else 0) + (if siteLoad g i ≤ 2 then 1 else 0) := by
    have := ht i
    unfold excess
    split_ifs <;> omega
  have he := sum_congr (s₁ := univ) rfl (fun i _ => hh i)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul, mul_comm _ 3, ← card_filter, ← card_filter, sum_siteLoad] at he
  exact he

theorem triangles_many (hu : Clean g U) : #U ≤ #(triangles g U) + ∑ i, excess g i := by
  have ht (i : ι) : (if i ∈ U then 1 else 0 : ℕ) ≤
      (if i ∈ triangles g U then 1 else 0) + excess g i := by
    by_cases hi : i ∈ U
    · have : 3 ≤ siteLoad g i := clean_load hu hi
      simp only [hi, triangles, mem_filter, true_and, ↓reduceIte, excess]
      split <;> omega
    simp [hi]
  have hh := sum_le_sum (s := univ) fun i _ => ht i
  simpa only [sum_add_distrib, ← card_filter, filter_mem_eq_inter, univ_inter] using hh

/-- Each triangle uses three different unordered pairs of rows. -/
theorem triangles_capacity (hu : Clean g U) :
    6 * #(triangles g U) ≤ Fintype.card κ ^ 2 := by
  classical
  let T := triangles g U ×ˢ (univ : Finset (Fin 3))
  have hh : T.image (labels g) ⊆ (univ : Finset κ).powersetCard 2 := by
    rintro p hp
    obtain ⟨⟨i, t⟩, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨hu', hl⟩ := mem_filter.mp (mem_product.mp hi).1
    obtain ⟨j, k, he, _⟩ := triangle_pair hu hu' hl t
    refine mem_powersetCard.mpr ⟨subset_univ _, le_antisymm ?_ (hu.size _ hu' t)⟩
    rw [he]
    exact (card_insert_le _ _).trans_eq (by rw [card_singleton])
  have hc := card_le_card hh
  rw [card_image_of_injOn, card_product, card_univ, Fintype.card_fin, card_powersetCard,
    card_univ, Nat.choose_two_right] at hc
  · rw [sq]
    have := Nat.mul_le_mul_left (Fintype.card κ) (Nat.sub_le (Fintype.card κ) 1)
    omega
  exact fun p hp q hq he => hu.unique p q (mem_filter.mp (mem_product.mp hp).1).1
    (mem_filter.mp (mem_product.mp hq).1).1 he

private theorem local_moment [DecidableEq κ] (hu : Clean g U) (i : ι) :
    (if i ∈ triangles g U then 9 else 0) + (if siteLoad g i ≤ 1 then 3 else 0) +
      (if siteLoad g i ≤ 2 then 6 else 0) + 3 * #(supply g U i) ≤
      excess g i ^ 2 + 6 * excess g i + 9 := by
  by_cases hi : i ∈ triangles g U
  · obtain ⟨h, he⟩ := mem_filter.mp hi
    simp [hi, supply_three hu h he, excess, he]
  have hs := supply_le g U i
  rw [ite_eq_right hi]
  by_cases hh : siteLoad g i ≤ 2
  · have : siteLoad g i ^ 2 ≤ 4 := by nlinarith
    rw [ite_eq_left hh]
    split
    · have : siteLoad g i ^ 2 ≤ 1 := by nlinarith
      omega
    omega
  have he : siteLoad g i = excess g i + 3 := (Nat.sub_add_cancel (by omega)).symm
  rw [ite_eq_right (by omega : ¬siteLoad g i ≤ 1), ite_eq_right hh]
  rw [he] at hs
  have ht : 3 * #(supply g U i) ≤ (excess g i + 3) ^ 2 := by omega
  linarith

/-- The same second-moment charge on a chosen set. Other sites
can be priced together by a geometric argument. -/
theorem moment_on [DecidableEq κ] (hu : Clean g U) (D : Finset ι) :
    9 * #(triangles g U) + 3 * #(light g 1) + 6 * #(light g 2) +
        3 * (∑ i ∈ D, #(supply g U i)) ≤
      (∑ i ∈ D, excess g i ^ 2) + 6 * (∑ i ∈ D, excess g i) +
        9 * Fintype.card ι := by
  have h (i) :
      (if i ∈ triangles g U then 9 else 0) + (if siteLoad g i ≤ 1 then 3 else 0) +
        (if siteLoad g i ≤ 2 then 6 else 0) + 3 * (if i ∈ D then #(supply g U i) else 0) ≤
        (if i ∈ D then excess g i ^ 2 else 0) + 6 * (if i ∈ D then excess g i else 0) + 9 := by
    by_cases he : i ∈ D
    · simpa only [ite_eq_left he] using local_moment hu i
    simp only [ite_eq_right he]
    by_cases ht : i ∈ triangles g U
    · have : siteLoad g i = 3 := (mem_filter.mp ht).2
      simp [this, ht]
    rw [ite_eq_right ht]
    split_ifs <;> omega
  have hh := sum_le_sum (s := univ) fun i _ => h i
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, smul_eq_mul] at hh
  unfold light
  omega

/-- The same second-moment charge off one specified site. This
allows that site to be priced by a sharper geometric argument. -/
theorem off_moment [DecidableEq κ] (hu : Clean g U) (p : ι) :
    9 * #(triangles g U) + 3 * #(light g 1) + 6 * #(light g 2) +
        3 * (∑ i ∈ univ.erase p, #(supply g U i)) ≤
      (∑ i ∈ univ.erase p, excess g i ^ 2) + 6 * (∑ i ∈ univ.erase p, excess g i) +
        9 * Fintype.card ι :=
  moment_on hu (univ.erase p)

/-- **Moment charge.** One and two interactions are distinguished
even when the corresponding labels are not separated. -/
theorem moment (hu : Clean g U) (ho : ∀ j k, form (g j) (g k) = 0) :
    18 * #U + 3 * #(light g 1) + 6 * #(light g 2) ≤
      (∑ i, excess g i ^ 2) + 24 * (∑ i, excess g i) + 9 * Fintype.card ι := by
  classical
  have hh := sum_le_sum (s := univ) fun i _ => local_moment hu i
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const, card_univ, smul_eq_mul] at hh
  have hc := charge hu ho
  have ht := triangles_many hu
  unfold light
  linarith

end Symp.Checks.Corners
