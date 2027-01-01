/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Stars
import FTQCLean.Stabilizer.CheckCost.FourthRoot.Penalty

/-!
# A signed balance from global commutation

For each pair, consider two collections of sites each containing
at most one occurrence of that pair. If they disagree, there is
an occurrence elsewhere. This allows negative as well as positive
coefficients in a bound for the peak.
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

/-- Each anticommutation edge occurs at most once on these sites. -/
def SimplePairs (g : κ → Symp ι F2) (V : Finset ι) : Prop :=
  ∀ i ∈ V, ∀ r ∈ V, ∀ j k, cross g i j k ≠ 0 → cross g r j k ≠ 0 → i = r

omit [Fintype κ] [DecidableEq κ] [DecidableEq ι] in
private theorem SimplePairs.count_le {V W R : Finset ι}
    (hs : SimplePairs g V) (ho : ∀ j k, form (g j) (g k) = 0)
    (hc : ∀ i, i ∈ V ∨ i ∈ W ∨ i ∈ R ∨ i ∈ E) (j k : κ) :
    let c := fun U : Finset ι => #(U.filter fun i => cross g i j k ≠ 0)
    c V ≤ c W + c R + c E := by
  intro c
  have pos {U : Finset ι} {i : ι} (hi : i ∈ U) (hx : cross g i j k ≠ 0) : 0 < c U :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hx⟩⟩
  have hm : c V ≤ 1 := card_le_one.mpr fun i hi r hr =>
    hs i (mem_filter.mp hi).1 r (mem_filter.mp hr).1 j k (mem_filter.mp hi).2 (mem_filter.mp hr).2
  by_cases ht : 0 < c V
  · obtain ⟨i, hi⟩ := card_pos.mp ht
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    obtain ⟨r, hr, hx⟩ := another g ho he
    rcases hc r with hv | hw | hu | hf
    · exact (hr (hs r hv i hi j k hx he)).elim
    · have := pos hw hx
      omega
    · have := pos hu hx
      omega
    have := pos hf hx
    omega
  omega

namespace SitePartition

variable (h : SitePartition g p D T S E)
include h

/-- Compare the edges in `V` with the single edges and triangles.
The remaining sites in `R` and `E` pay the absolute discrepancy. -/
theorem balance_on {V R : Finset ι} (hv : SimplePairs g V)
    (hp : p ∈ V) (hs : ∀ i ∈ S, i ∈ V ∨ i ∈ R) (w : κ → κ → ℤ) :
    (∑ i ∈ V, score g w i) ≤ (∑ i ∈ D, score g w i) + (∑ i ∈ T, score g w i) +
      (∑ i ∈ R, score g (fun j k => |w j k|) i) +
      ∑ i ∈ E, score g (fun j k => |w j k|) i := by
  have hc (i) : i ∈ V ∨ i ∈ D ∪ T ∨ i ∈ R ∨ i ∈ E := by
    rw [mem_union]
    rcases h.cover i with rfl | hi | hi | hi | hi
    · exact Or.inl hp
    · exact Or.inr (Or.inl (Or.inl hi))
    · exact Or.inr (Or.inl (Or.inr hi))
    · have := hs i hi
      tauto
    exact Or.inr (Or.inr (Or.inr hi))
  have ht : SimplePairs g (D ∪ T) := fun _ hi _ hr _ _ => h.repeated_pair hi hr
  have hd : Disjoint D T := by
    refine disjoint_left.mpr fun i hi ht => ?_
    have := h.edge_load hi
    have := h.tri_load ht
    omega
  rw [← sum_union hd]
  simp only [score_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  have hc' (i) : i ∈ D ∪ T ∨ i ∈ V ∨ i ∈ R ∨ i ∈ E := by rw [or_left_comm]; exact hc i
  exact signed_bound (hv.count_le h.commute hc j k) (ht.count_le h.commute hc' j k) (w j k)

/-- Retain the quadratic term only on the parity-adjusted
price. We allow weights up to four in absolute value. -/
theorem exceptional (w : κ → κ → ℤ) (hs : ∀ j k, w j k = w k j)
    (hb : ∀ j k, w j k ≤ 4) :
    21 * (∑ i ∈ E, score g w i) ≤
      2 * (∑ i ∈ univ.erase p, (penalty g i : ℤ)) ^ 2 +
      432 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
  have hh : 21 * (∑ i ∈ E, score g w i) ≤
      2 * ∑ i ∈ E, (penalty g i : ℤ) ^ 2 + 432 * ∑ i ∈ E, (siteLoad g i : ℤ) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => score_penalty g i hs hb
  apply hh.trans
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by decide)) _
  refine le_trans (sum_le_sum_of_subset_of_nonneg h.off fun i _ _ => sq_nonneg _) ?_
  exact sum_sq_le_sq_sum_of_nonneg fun i _ => by omega

end SitePartition

end Symp.Checks.Corners
