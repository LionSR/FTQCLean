/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic
import FTQCLean.ForMathlib.Combinatorics.Renewal.Words
import Mathlib.Data.Finset.Preimage

/-!
# Independent triggers as a renewal word

The free slots can be labelled by any finite type. In particular,
the same trigger set may be enumerated in either order.
-/

open Finset

namespace Renewal

variable {β ι : Type*} [Fintype β] [DecidableEq β] [DecidableEq ι]
  {p t : ℝ} {n w : ℕ}

private theorem scale_weight (h : (1 - p) * (1 + t) = 1) (T : Finset β) :
    (1 + t) ^ Fintype.card β * faultWeight (fun _ => p) T = t ^ T.card := by
  have he : p = (1 - p) * t := by linarith
  rw [faultWeight_eq_pow, show p ^ T.card = ((1 - p) * t) ^ T.card by rw [← he], mul_pow]
  calc
    _ = ((1 - p) ^ T.card * (1 - p) ^ (Fintype.card β - T.card)) *
        (1 + t) ^ Fintype.card β * t ^ T.card := by ring
    _ = _ := by
      rw [← pow_add, Nat.add_sub_of_le (card_le_univ T), ← mul_pow, h, one_pow, one_mul]

/-- Pull a word back to independent Bernoulli marks on the free slots.
The value at the forced mark is included explicitly. -/
theorem word_independent (h : (1 - p) * (1 + t) = 1) (hn : w < n)
    (H : ℕ → Finset ι) (f : Finset ι → ℝ) (e : β ↪ ℕ)
    (he : univ.map e = Ico 1 (n - w)) :
    word H t f w 0 n = total w t n * ∑ T : Finset β, faultWeight (fun _ => p) T *
      f (H 0 ∪ T.biUnion (H ∘ e)) := by
  have hm := congrArg Finset.card he
  rw [card_map, card_univ, Nat.card_Ico] at hm
  rw [word_long _ _ _ hn, Nat.zero_add, Nat.zero_add, ← he, subsets, total,
    ite_eq_right (show n ≠ 0 by omega), ite_eq_left hn, ← hm, mul_assoc]
  apply congrArg (t * ·)
  rw [mul_sum]
  symm
  refine sum_bij (fun T _ => T.map e) (fun T _ => mem_powerset.2
    (map_subset_map.2 (subset_univ T))) (fun _ _ _ _ h => (map_injective e) h) ?_ ?_
  · intro U hU
    obtain ⟨T, _, he⟩ := subset_map_iff.1 (mem_powerset.1 hU)
    exact ⟨T, mem_univ _, he.symm⟩
  intro T _
  rw [← mul_assoc, scale_weight h, card_map]
  have he' : (T.map e).biUnion H = T.biUnion (H ∘ e) := by
    ext i
    simp only [mem_biUnion, mem_map, Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, hi⟩
      exact ⟨j, hj, hi⟩
    rintro ⟨j, hj, hi⟩
    exact ⟨_, ⟨j, hj, rfl⟩, hi⟩
  rw [he']

end Renewal
