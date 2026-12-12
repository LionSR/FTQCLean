/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.LLLSwap

/-!
# The LLL potential decreases at every swap

Let `Dᵢ = ∏_{j<i} ‖b*ⱼ‖²` (the Gram determinant of `b₀, …, b_{i-1}`) and let the potential be
`P = ∏_{i ≤ n} Dᵢ`.

* `D_swap_of_le`, `D_swap_of_ge` : swapping `b_k, b_{k+1}` leaves `Dᵢ` unchanged for `i ≤ k`
  and for `i ≥ k + 2`;
* `D_swap_succ` : `D'_{k+1} = D_k ‖u‖²`;
* `potential_swap_mul` : `P' · D_{k+1} = P · D'_{k+1}` for `k + 1 ≤ n`;
* `potential_swap_lt` (**LLL termination**): if the Lovász condition fails at `k` and `P > 0`,
  then `P' < δ P`. Since size reduction does not change the Gram–Schmidt vectors, and the
  potential of an integer lattice is a positive integer, the LLL algorithm performs at most
  `log_{1/δ} P₀` swaps.
-/

open InnerProductSpace Finset RealInnerProductSpace

namespace LLLReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : ℕ → E) (k : ℕ)

/-- `Dᵢ = ∏_{j<i} ‖b*ⱼ‖²`. -/
noncomputable def D (i : ℕ) : ℝ := ∏ j ∈ range i, ‖gs b j‖ ^ 2

/-- The LLL potential `∏_{i ≤ n} Dᵢ`. -/
noncomputable def potential (n : ℕ) : ℝ := ∏ i ∈ range (n + 1), D b i

/-- Gram determinants are nonnegative. -/
theorem D_nonneg (i : ℕ) : 0 ≤ D b i := prod_nonneg fun _ _ => sq_nonneg _

/-- Prefixes before `k` are unaffected by the swap. -/
theorem D_swap_of_le {i : ℕ} (hi : i ≤ k) : D (swapAt b k) i = D b i := by
  simp only [D, gs_swap]
  refine prod_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  rw [g_of_ne b k (by omega) (by omega)]

/-- `D'_{k+1} = D_k ‖u‖²`. -/
theorem D_swap_succ : D (swapAt b k) (k + 1) = D b k * ‖u b k‖ ^ 2 := by
  rw [D, prod_range_succ, ← D, D_swap_of_le b k le_rfl, gs_swap]
  simp [g]

/-- Prefixes containing both `k` and `k + 1` are unaffected by the swap. -/
theorem D_swap_of_ge {i : ℕ} (hi : k + 2 ≤ i) : D (swapAt b k) i = D b i := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [D, prod_range_succ, ← D, D_swap_succ, gs_swap]
    have hw : g b k (k + 1) = w b k := by simp [g]
    rw [hw, mul_assoc, norm_u_sq_mul_norm_w_sq, D, D, prod_range_succ, prod_range_succ]
    ring
  | succ i hi ih =>
    rw [D, prod_range_succ, ← D, ih, gs_swap, g_of_ne b k (by omega) (by omega), D, D,
      prod_range_succ]

/-- `P' · D_{k+1} = P · D'_{k+1}`. -/
theorem potential_swap_mul {n : ℕ} (hk : k + 1 ≤ n) :
    potential (swapAt b k) n * D b (k + 1) = potential b n * D (swapAt b k) (k + 1) := by
  have hmem : k + 1 ∈ range (n + 1) := mem_range.2 (by omega)
  have hrest : ∏ i ∈ (range (n + 1)).erase (k + 1), D (swapAt b k) i =
      ∏ i ∈ (range (n + 1)).erase (k + 1), D b i := by
    refine prod_congr rfl fun i hi => ?_
    have hne := ne_of_mem_erase hi
    rcases (show i ≤ k ∨ k + 2 ≤ i by omega) with h | h
    · exact D_swap_of_le b k h
    · exact D_swap_of_ge b k h
  rw [potential, potential, ← prod_erase_mul _ _ hmem, ← prod_erase_mul _ _ hmem, hrest]
  ring

/-- **The LLL potential drops by a factor `δ` at every swap.** -/
theorem potential_swap_lt {n : ℕ} (hk : k + 1 ≤ n) {δ : ℝ}
    (hfail : ‖gs b (k + 1)‖ ^ 2 + μ b (k + 1) k ^ 2 * ‖gs b k‖ ^ 2 < δ * ‖gs b k‖ ^ 2)
    (hP : 0 < potential b n) : potential (swapAt b k) n < δ * potential b n := by
  have hDk1 : 0 < D b (k + 1) := by
    by_contra h
    have h0 : D b (k + 1) = 0 := le_antisymm (not_lt.1 h) (D_nonneg b _)
    have : potential b n = 0 :=
      prod_eq_zero (mem_range.2 (by omega : k + 1 < n + 1)) h0
    linarith
  have hmul := potential_swap_mul b k hk
  rw [D_swap_succ] at hmul
  have hlt := norm_u_sq_lt b k hfail
  have hDk : 0 ≤ D b k := D_nonneg b k
  have hD1 : D b (k + 1) = D b k * ‖gs b k‖ ^ 2 := by rw [D, prod_range_succ, ← D]
  have key : potential (swapAt b k) n * D b (k + 1) < δ * potential b n * D b (k + 1) := by
    rw [hmul, hD1]
    have hDk' : 0 < D b k := by
      rcases hDk.lt_or_eq with h | h
      · exact h
      · rw [hD1, ← h, zero_mul] at hDk1; exact absurd hDk1 (lt_irrefl 0)
    have := mul_lt_mul_of_pos_left hlt (mul_pos hP hDk')
    nlinarith
  exact lt_of_mul_lt_mul_right key hDk1.le

end LLLReduction
