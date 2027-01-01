/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.All

/-!
# The binary Hamming inequalities as a code-independent certificate

Isolate the pointwise inequalities used for the qubit quantum Hamming
bound (Zhang and Chen, arXiv:2606.15558, Theorem 1). The estimate for
`t = 2` is given here in the same normalization as the other radii.
The resulting statement applies to a pair of weight distributions even
when they are not the enumerators of an unassisted quantum code.
-/

open Finset QHBGen

namespace QCode

/-- Strict Lloyd inequalities at distance three, above the first
admissible length. Useful for testing equality in sphere packing. -/
theorem lloyd_poly_three_lt (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ 2) (m : ℕ) :
    (volume 1 (m + 6) : ℝ) * B 1 (m + 6) s < lloyd 1 (m + 6) s ^ 2 := by
  rw [B_eq (by omega)]
  simp only [volume, lloyd, krawtchouk, sum_range_succ, sum_range_zero,
    show m + 6 - s = m + (6 - s) by omega]
  interval_cases s <;> simp only [sum_range_succ, sum_range_zero] <;>
    push_cast [Nat.choose_zero_right, Nat.choose_one_right] <;> norm_num <;>
    rw [← sub_pos] <;> ring_nf <;> positivity

/-- The distance-five Lloyd inequalities in the normalization of `B`,
valid for all `n ≥ 11`. -/
theorem lloyd_poly_five_lt (s : ℕ) (hs1 : 1 ≤ s) (hs : s ≤ 4) (m : ℕ) :
    (volume 2 (m + 11) : ℝ) * B 2 (m + 11) s < lloyd 2 (m + 11) s ^ 2 := by
  rw [B_eq (by omega)]
  simp only [volume, lloyd, krawtchouk, sum_range_succ, sum_range_zero,
    show m + 11 - s = m + (11 - s) by omega]
  interval_cases s <;> simp only [sum_range_succ, sum_range_zero] <;>
    push_cast [Nat.cast_choose_two, Nat.choose_zero_right, Nat.choose_one_right] <;>
    norm_num <;> rw [← sub_pos] <;> ring_nf <;> positivity

/-- **Pointwise certificate for every positive radius** in the Rains
length range. This numerical result has no code hypotheses. -/
theorem lloyd_poly_all (t n s : ℕ) (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1)
    (hs : 1 ≤ s) (hst : s ≤ 2 * t) :
    (volume t n : ℝ) * B t n s ≤ lloyd t n s ^ 2 := by
  rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t by omega) with rfl | rfl | rfl | h4
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    exact lloyd_poly_three s hs hst m
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    exact (lloyd_poly_five_lt s hs hst m).le
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    exact lloyd_poly_seven s hs hst m
  rcases (show s = 1 ∨ s = 2 ∨ s = 3 ∨ 4 ≤ s by omega) with rfl | rfl | rfl | hs4
  · exact QHBCrude.base_one t n ht hn
  · exact QHBCrude.base_two t n (by omega) hn
  · exact QHBCrude.base_three t n (by omega) hn
  have h : QHBStage2.E t (6 * t - 1) s ≤ 1 := by
    by_cases ht60 : 60 ≤ t
    · exact QHBStage4.E_le_one t s ht60 hs4 hst
    · exact stage5 t h4 (by omega) s hs4 hst
  have hE := (QHBStep1.E_le_E_n0 t n s (by omega) hn (by omega) hst).trans h
  exact (QHBStage2.volume_mul_B_le t n s ht hn hs hst).trans
    (mul_le_of_le_one_left (sq_nonneg _) hE)

end QCode
