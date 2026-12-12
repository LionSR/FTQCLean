/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.FieldTheory.Finite.Basic

/-!
# Sums of `k`-subsets of a finite field are equidistributed

Let `F` be a finite field with `q` elements and `k` a natural number with `k ≠ 0` in `F`.

* `card_sum_eq`: the number `N(c)` of `k`-element subsets `S ⊆ F` with `∑ S = c` does not depend
  on `c`: translating by `t` adds `k t` to the sum;
* `card_mul_card_sum_eq`: `q · N(c) = C(q, k)`. For `F = ℤ/p` and `0 < k < p` this says exactly
  `C(p, k)/p` of the `k`-subsets of `ℤ/p` sum to any given residue.
-/

open Finset

namespace SubsetSumCount

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The `k`-subsets of `F` with sum `c`. -/
def subsets (k : ℕ) (c : F) : Finset (Finset F) :=
  (powersetCard k univ).filter fun S => ∑ x ∈ S, x = c

omit [Fintype F] [DecidableEq F] in
theorem sum_map_addRight (S : Finset F) (t : F) :
    ∑ x ∈ S.map (Equiv.addRight t).toEmbedding, x = ∑ x ∈ S, x + #S * t := by
  rw [sum_map]
  simp only [Equiv.coe_toEmbedding, Equiv.coe_addRight]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]

theorem card_sum_eq {k : ℕ} (hk : (k : F) ≠ 0) (c c' : F) :
    #(subsets k c) = #(subsets k c') := by
  set t := (c' - c) / k
  have ht : (k : F) * t = c' - c := by rw [mul_div_cancel₀ _ hk]
  refine card_nbij' (fun S => S.map (Equiv.addRight t).toEmbedding)
    (fun S => S.map (Equiv.addRight (-t)).toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [subsets, coe_filter, mem_powersetCard, subset_univ, true_and,
      Set.mem_ofPred_eq] at hS ⊢
    refine ⟨by rw [card_map, hS.1], ?_⟩
    rw [sum_map_addRight, hS.1, hS.2, ht]
    ring
  · intro S hS
    simp only [subsets, coe_filter, mem_powersetCard, subset_univ, true_and,
      Set.mem_ofPred_eq] at hS ⊢
    refine ⟨by rw [card_map, hS.1], ?_⟩
    rw [sum_map_addRight, hS.1, hS.2, mul_neg, ht]
    ring
  · intro S _
    simp only [map_map]
    ext x
    simp
  · intro S _
    simp only [map_map]
    ext x
    simp

/-- **Equidistribution**: `q · N(c) = C(q, k)`. -/
theorem card_mul_card_sum_eq {k : ℕ} (hk : (k : F) ≠ 0) (c : F) :
    Fintype.card F * #(subsets k c) = (Fintype.card F).choose k := by
  have h := card_eq_sum_card_fiberwise (s := powersetCard k (univ : Finset F)) (t := univ)
    (f := fun S => ∑ x ∈ S, x) (fun _ _ => mem_univ _)
  rw [card_powersetCard, card_univ] at h
  rw [h]
  have : ∀ c' ∈ (univ : Finset F), #((powersetCard k univ).filter fun S => ∑ x ∈ S, x = c') =
      #(subsets k c) := fun c' _ => card_sum_eq hk c' c
  rw [sum_congr rfl this, sum_const, card_univ, smul_eq_mul]

end SubsetSumCount
