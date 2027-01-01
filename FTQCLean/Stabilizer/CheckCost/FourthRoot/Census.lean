/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Balance

/-!
# A count of the pairs needed to serve all the data sites

Give every edge weight four and compare the good edges
and triangles with the rest of the register. For the
exceptional sites, pay for both their edges and their
contribution to the total number of sites at once.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

omit [DecidableEq κ] in
/-- Include an allowance of `3` edges per exceptional site.
Ordered pairs and the constant weight four give a factor `8`. -/
private theorem site_charge (hp : ∀ t, 1 ≤ #(labels g (i, t))) :
    21 * score g (fun _ _ => 4) i + 504 ≤
      2 * (penalty g i : ℤ) ^ 2 + 72 * penalty g i + 336 * siteLoad g i := by
  classical
  have hn : 0 ≤ (penalty g i : ℤ) := by omega
  by_cases hh : siteLoad g i ≤ 2
  · obtain ⟨a, b, f⟩ := frame_of_light hp hh
    rw [f.edge_score (fun _ _ => rfl), f.load]
    simp only [card_singleton, card_empty, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
    linarith only [hn, sq_nonneg (penalty g i : ℤ)]
  by_cases hl : siteLoad g i = 3
  · have hx := score_bound_four g i (w := fun _ _ => 4) (fun _ _ => rfl) (fun _ _ => le_rfl)
    rw [hl, Nat.cast_ofNat] at hx ⊢
    linarith only [hn, hx, sq_nonneg (penalty g i : ℤ)]
  have hm : (4 : ℤ) ≤ siteLoad g i := by omega
  have hx := score_shift g i (w := fun _ _ => 4) (fun _ _ => rfl) (fun _ _ => le_rfl) (by omega)
  linarith only [hm, hx]

namespace SitePartition

variable (h : SitePartition g p D T S E)
include h

private theorem auxiliary (hp : ∀ i t, 1 ≤ #(labels g (i, t))) :
    let J := ∑ i ∈ univ.erase p, (penalty g i : ℤ)
    21 * (∑ i ∈ E, score g (fun _ _ => 4) i) + 504 * (#E : ℤ) ≤
      2 * J ^ 2 + 72 * J + 336 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
  intro J
  have hh := sum_le_sum (s := E) (fun i _ => site_charge (hp i))
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm _ 504,
    sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hh
  have h₁ : (∑ i ∈ E, (penalty g i : ℤ)) ≤ J :=
    sum_le_sum_of_subset_of_nonneg h.off fun _ _ _ => by omega
  have h₂ : (∑ i ∈ E, (penalty g i : ℤ) ^ 2) ≤ J ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg h.off fun _ _ _ => sq_nonneg _).trans
      (sum_sq_le_sq_sum_of_nonneg fun _ _ => by omega)
  omega

theorem singletons : 2 * #D + #S ≤ Fintype.card κ := by
  have hh := h.centers_in univ
  have hs : (∑ i ∈ S, #(centers g i ∩ univ)) = #S := by
    have ht : (∑ i ∈ S, #(centers g i ∩ univ)) = ∑ _ ∈ S, 1 := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨a, b, c, hn, f⟩ := h.star i hi
      rw [inter_univ, centers, (f.leaves hn).2.1, card_singleton]
    simpa using ht
  rw [hs] at hh
  have ht := card_sdiff_add_card_eq_card (subset_univ (D.biUnion (active g)))
  rw [card_univ, h.endpoint_count] at ht
  omega

theorem census (hp : ∀ i t, 1 ≤ #(labels g (i, t))) :
    let J := ∑ i ∈ univ.erase p, penalty g i
    252 * Fintype.card ι ≤ 28 * siteLoad g p ^ 2 + J ^ 2 + 36 * J +
      168 * ∑ i ∈ E, siteLoad g i + 168 * #D + 420 * #S + 252 := by
  intro J
  have hv : SimplePairs g {p} := by
    intro i hi r hr _ _ _ _
    exact (mem_singleton.mp hi).trans (mem_singleton.mp hr).symm
  have hh := h.balance_on hv (mem_singleton_self _) (fun _ hi => Or.inr hi)
    (fun _ _ => -4)
  have ha : |(-4 : ℤ)| = 4 := by decide
  have hn : score g (fun _ _ => -4) p = -score g (fun _ _ => 4) p := by simp [score]
  have hd : (∑ i ∈ D, score g (fun _ _ => -4) i) = (#D : ℤ) * -8 := by
    have he (i) (hi : i ∈ D) : score g (fun _ _ => -4) i = -8 := by
      obtain ⟨_, _, f⟩ := h.edge i hi
      rw [f.edge_score (fun _ _ => rfl)]
      decide
    exact (sum_congr rfl he).trans (by simp)
  have ht : (∑ i ∈ T, score g (fun _ _ => -4) i) = (#T : ℤ) * -24 := by
    have he (i) (hi : i ∈ T) : score g (fun _ _ => -4) i = -24 := by
      obtain ⟨_, _, _, f⟩ := h.tri i hi
      rw [f.tri_score (fun _ _ => rfl)]
      decide
    exact (sum_congr rfl he).trans (by simp)
  have hs : (∑ i ∈ S, score g (fun _ _ => 4) i) = (#S : ℤ) * 16 := by
    have he (i) (hi : i ∈ S) : score g (fun _ _ => 4) i = 16 := by
      obtain ⟨_, _, _, hn, f⟩ := h.star i hi
      rw [f.star_score hn (fun _ _ => rfl)]
      decide
    exact (sum_congr rfl he).trans (by simp)
  simp only [sum_singleton, hn, hd, ht, ha, hs] at hh
  have hm : Fintype.card ι ≤ 1 + #D + #T + #S + #E := by
    have hx : univ ⊆ insert p (D ∪ (T ∪ (S ∪ E))) := by
      intro i _
      simpa only [mem_insert, mem_union] using h.cover i
    have := card_le_card hx
    rw [card_univ] at this
    have := card_insert_le p (D ∪ (T ∪ (S ∪ E)))
    have := card_union_le D (T ∪ (S ∪ E))
    have := card_union_le T (S ∪ E)
    have := card_union_le S E
    omega
  have hx := score_bound_four g p (w := fun _ _ => 4) (fun _ _ => rfl) (fun _ _ => le_rfl)
  have he := h.auxiliary hp
  have hc := Int.ofNat_le.mpr hm
  apply Int.ofNat_le.mp
  unfold J
  push_cast at hc ⊢
  linarith only [hh, hx, he, hc]

end SitePartition

end Symp.Checks.Corners
