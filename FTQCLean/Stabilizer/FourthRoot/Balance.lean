/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.FourthRoot.Stars
import FTQCLean.Stabilizer.FourthRoot.Score

/-!
# A signed balance from global commutation

For each pair, the peak and the union of the triangles and
single edges each contribute zero or one. If they disagree,
there is an edge at a star or an exceptional site. This
allows negative as well as positive coefficients in a bound
for the peak.
-/

open Finset

namespace Symp.Checks.Corners

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {g : κ → Symp ι F2} {i : ι} {A B C : Finset κ}
  {p : ι} {D T S E : Finset ι}

private theorem signed_bound {a b c d : ℕ} (ha : a ≤ b + c + d) (hb : b ≤ a + c + d)
    (z : ℤ) : (a : ℤ) * z ≤ b * z + c * |z| + d * |z| := by
  have h : |(a : ℤ) - b| ≤ c + (d : ℤ) := by rw [abs_le]; omega
  have h' := (le_abs_self (((a : ℤ) - b) * z)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right h (abs_nonneg z)))
  linarith

namespace SitePartition

variable (h : SitePartition g p D T S E)
include h

private theorem balance_pair (j k : κ) (z : ℤ) :
    let m := fun V : Finset ι => (#(V.filter fun i => cross g i j k ≠ 0) : ℤ)
    m {p} * z ≤ m (D ∪ T) * z + m S * |z| + m E * |z| := by
  let c (V : Finset ι) := V.filter fun i => cross g i j k ≠ 0
  have pos {V : Finset ι} {i : ι} (hi : i ∈ V) (hc : cross g i j k ≠ 0) : 0 < #(c V) :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hc⟩⟩
  apply signed_bound
  · change #(c {p}) ≤ #(c (D ∪ T)) + #(c S) + #(c E)
    have hm : #(c {p}) ≤ 1 := (card_filter_le _ _).trans_eq (card_singleton _)
    by_cases hh : cross g p j k ≠ 0
    · obtain ⟨i, hi, he⟩ := another g h.commute hh
      rcases h.cover i with e | hd | ht | hs | hf
      · exact (hi e).elim
      · have := pos (mem_union_left T hd) he
        omega
      · have := pos (mem_union_right D ht) he
        omega
      · have := pos hs he
        omega
      have := pos hf he
      omega
    unfold c
    rw [filter_singleton, ite_eq_right hh, card_empty]
    exact Nat.zero_le _
  change #(c (D ∪ T)) ≤ #(c {p}) + #(c S) + #(c E)
  have hm : #(c (D ∪ T)) ≤ 1 := card_le_one.mpr fun _ hi _ hr =>
    h.repeated_pair (mem_filter.mp hi).1 (mem_filter.mp hr).1 (mem_filter.mp hi).2
      (mem_filter.mp hr).2
  by_cases ht : 0 < #(c (D ∪ T))
  · obtain ⟨i, hi⟩ := card_pos.mp ht
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    obtain ⟨r, hr, hc⟩ := another g h.commute he
    rcases h.cover r with rfl | hd | ht | hs | hf
    · have := pos (mem_singleton_self _) hc
      omega
    · exact (hr (h.repeated_pair (mem_union_left _ hd) hi hc he)).elim
    · exact (hr (h.repeated_pair (mem_union_right _ ht) hi hc he)).elim
    · have := pos hs hc
      omega
    have := pos hf hc
    omega
  omega

/-- Stars and exceptions pay the absolute cost of any imbalance. -/
theorem balance (w : κ → κ → ℤ) :
    score g w p ≤ (∑ i ∈ D, score g w i) + (∑ i ∈ T, score g w i) +
      (∑ i ∈ S, score g (fun j k => |w j k|) i) +
      ∑ i ∈ E, score g (fun j k => |w j k|) i := by
  have hd : Disjoint D T := by
    refine disjoint_left.mpr fun i hi ht => ?_
    have := h.edge_load hi
    have := h.tri_load ht
    omega
  rw [← sum_union hd, ← sum_singleton (score g w) p]
  simp only [score_sum, ← sum_add_distrib]
  exact sum_le_sum fun j _ => sum_le_sum fun k _ => h.balance_pair j k (w j k)

/-- Use only the **excess** in the quadratic term. All other
costs of exceptional sites enter linearly. -/
theorem exceptional (w : κ → κ → ℤ) (hs : ∀ j k, w j k = w k j)
    (hb : ∀ j k, w j k ≤ 2) :
    3 * (∑ i ∈ E, score g w i) ≤
      4 * (∑ i ∈ univ.erase p, (excess g i : ℤ)) ^ 2 + 24 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
  have hc (i : ι) : (siteLoad g i : ℤ) ^ 2 ≤ (excess g i : ℤ) ^ 2 + 6 * siteLoad g i := by
    unfold excess
    by_cases he : 3 ≤ siteLoad g i
    · rw [Int.natCast_sub he]
      push_cast
      linarith
    have h₁ : (siteLoad g i : ℤ) ≤ 6 := by omega
    have h₂ : (siteLoad g i : ℤ) ^ 2 ≤ 6 * siteLoad g i := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right h₁ (by omega)
    exact h₂.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hh : 3 * (∑ i ∈ E, score g w i) ≤
      4 * ∑ i ∈ E, (excess g i : ℤ) ^ 2 + 24 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [hc i, score_bound g i hs hb]
  apply hh.trans
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by decide)) _
  refine le_trans (sum_le_sum_of_subset_of_nonneg h.off fun i _ _ => sq_nonneg _) ?_
  exact sum_sq_le_sq_sum_of_nonneg fun i _ => by omega

end SitePartition

end Symp.Checks.Corners
