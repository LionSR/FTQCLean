/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.SelfAvoidingWalksBound

/-!
# Tail sums of self-avoiding walk generating functions

The Dennis–Kitaev–Landahl–Preskill argument bounds the failure probability of
minimum-weight matching on a distance-`d` toric code by a sum over self-avoiding chains,
`∑_{L ≥ d} c L · x^L` with `x = 2√(p(1-p))`.

* `sum_c_mul_pow_le`: for `0 ≤ x` and `3x < 1`, every partial tail sum satisfies
  `∑_{L = d}^{d + N - 1} c L · x^L ≤ (4/3) (3x)^d / (1 - 3x)` for `d ≥ 1`. The tail decays
  exponentially in the code distance `d`;
* `threshold_condition`: for `p ≤ 1/40`, `3 · 2√(p(1-p)) < 1`, so the sum converges and
  decays in `d`: a crude but rigorous threshold estimate `p_th ≥ 2.5%` for this bound.

## References

* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*,
  J. Math. Phys. 43 (2002), §IV.
-/

open Finset

namespace SelfAvoidingWalks

theorem c_le (L : ℕ) (hL : 1 ≤ L) : (c L : ℝ) ≤ 4 / 3 * 3 ^ L := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have := c_succ_le n
  calc (c (n + 1) : ℝ) ≤ ((4 * 3 ^ n : ℕ) : ℝ) := by exact_mod_cast this
    _ = 4 / 3 * 3 ^ (n + 1) := by push_cast; ring

theorem sum_c_mul_pow_le {x : ℝ} (hx : 0 ≤ x) (h3 : 3 * x < 1) {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ∑ L ∈ Ico d (d + N), (c L : ℝ) * x ^ L ≤ 4 / 3 * (3 * x) ^ d / (1 - 3 * x) := by
  have hr0 : 0 ≤ 3 * x := by linarith
  have hgeom : ∑ i ∈ range N, (3 * x) ^ i ≤ 1 / (1 - 3 * x) := by
    rw [geom_sum_eq (by linarith) N, ← neg_div_neg_eq, neg_sub, neg_sub]
    have hpow : 0 ≤ (3 * x) ^ N := pow_nonneg hr0 N
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  calc ∑ L ∈ Ico d (d + N), (c L : ℝ) * x ^ L
      ≤ ∑ L ∈ Ico d (d + N), 4 / 3 * (3 * x) ^ L := by
        refine sum_le_sum fun L hL => ?_
        have hL1 : 1 ≤ L := le_trans hd (mem_Ico.mp hL).1
        calc (c L : ℝ) * x ^ L ≤ 4 / 3 * 3 ^ L * x ^ L :=
              mul_le_mul_of_nonneg_right (c_le L hL1) (pow_nonneg hx L)
          _ = _ := by rw [mul_pow]; ring
    _ = 4 / 3 * (3 * x) ^ d * ∑ i ∈ range N, (3 * x) ^ i := by
        rw [sum_Ico_eq_sum_range, add_tsub_cancel_left, mul_sum]
        exact sum_congr rfl fun i _ => by rw [pow_add]; ring
    _ ≤ 4 / 3 * (3 * x) ^ d * (1 / (1 - 3 * x)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

/-- **Threshold condition**: for `p ≤ 1/40`, `6 √(p(1-p)) < 1`. -/
theorem threshold_condition {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 40) :
    3 * (2 * Real.sqrt (p * (1 - p))) < 1 := by
  have h1 : p * (1 - p) < 1 / 36 := by nlinarith
  have h2 : Real.sqrt (p * (1 - p)) < 1 / 6 := by
    rw [show (1 / 6 : ℝ) = Real.sqrt (1 / 36) by
      rw [show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by nlinarith) h1
  linarith

end SelfAvoidingWalks
