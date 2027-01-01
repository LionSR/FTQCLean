/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Numerical constants for the union-find threshold theorems

The bounds of `FTQCLean/FT/Decoding/UnionFind/Tail.lean` contain `e` and the degree `Δ` of the edge
graph. The lemmas here replace them by rational constants for `Δ = 22` (the detector graph of the
printed syndrome-extraction circuit) and `Δ = 6` (square lattices), and rewrite `ρ ^ d` with
`ρ = (p / p_th) ^ (1 / k)` as `(p / p_th) ^ (d / k)`.
-/

namespace UnionFind

/-- The bound `N/(eΔ) · r^d / (1 - r)` is monotone in `r` and antitone in `eΔ`. -/
theorem tail_le {N a c r ρ : ℝ} (hN : 0 ≤ N) (hc : 0 < c) (hca : c ≤ a) (hr0 : 0 ≤ r)
    (hrρ : r ≤ ρ) (hρ : ρ < 1) (d : ℕ) :
    N / a * r ^ d / (1 - r) ≤ N / c * ρ ^ d / (1 - ρ) := by
  have h1 : 0 < 1 - ρ := by linarith
  have h2 : 0 ≤ ρ := hr0.trans hrρ
  exact div_le_div₀ (by positivity) (mul_le_mul (div_le_div_of_nonneg_left hN hc hca)
    (pow_le_pow_left₀ hr0 hrρ d) (by positivity) (by positivity)) h1 (by linarith)

theorem exp_degree_22 : 54 ≤ Real.exp 1 * ((22 : ℕ) : ℝ) ∧
    2 * Real.exp 1 * ((22 : ℕ) : ℝ) ≤ 120 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  push_cast
  constructor <;> linarith

theorem exp_degree_22' : 8 * (Real.exp 1 * ((22 : ℕ) : ℝ)) ≤ 479 := by
  have h2 := Real.exp_one_lt_d9
  push_cast
  linarith

theorem exp_degree_6' : 8 * (Real.exp 1 * ((6 : ℕ) : ℝ)) ≤ 131 := by
  have h2 := Real.exp_one_lt_d9
  push_cast
  linarith

theorem exp_degree_6 : 16 ≤ Real.exp 1 * ((6 : ℕ) : ℝ) ∧
    2 * Real.exp 1 * ((6 : ℕ) : ℝ) ≤ 33 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  push_cast
  constructor <;> linarith

/-- The `k`-th root `y` of a number `x ∈ [0, 1)`, with `y ^ d = x ^ (d / k)`. -/
theorem exists_root {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {k : ℕ} (hk : k ≠ 0) :
    ∃ y : ℝ, 0 ≤ y ∧ y < 1 ∧ y ^ k = x ∧ ∀ d : ℕ, y ^ d = x ^ ((d : ℝ) / k) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  refine ⟨x ^ (1 / k : ℝ), Real.rpow_nonneg hx0 _, Real.rpow_lt_one hx0 hx1 (by positivity), ?_,
    fun d => ?_⟩
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, one_div_mul_cancel hk', Real.rpow_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    congr 1
    ring

/-- `8 d² ≤ 9 · 2 ^ d`. -/
theorem sq_le_two_pow (d : ℕ) : 8 * (d : ℝ) ^ 2 ≤ 9 * 2 ^ d := by
  have key : ∀ n : ℕ, 8 * (n + 3) ^ 2 ≤ 9 * 2 ^ (n + 3) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h : (n + 1 + 3) ^ 2 ≤ 2 * (n + 3) ^ 2 := by
        zify
        nlinarith [sq_nonneg (n : ℤ), Int.natCast_nonneg n]
      rw [show 9 * 2 ^ (n + 1 + 3) = 2 * (9 * 2 ^ (n + 3)) by ring]
      omega
  have h : 8 * d ^ 2 ≤ 9 * 2 ^ d := by
    obtain rfl | rfl | rfl | ⟨n, rfl⟩ : d = 0 ∨ d = 1 ∨ d = 2 ∨ ∃ n, d = n + 3 := by
      rcases d with _ | _ | _ | n <;> simp
    · norm_num
    · norm_num
    · norm_num
    · exact key n
  exact_mod_cast h

/-- `d ≤ (3/2) ^ d`. -/
theorem le_three_halves_pow (d : ℕ) : (d : ℝ) ≤ (3 / 2) ^ d := by
  have key : ∀ n : ℕ, ((n + 2 : ℕ) : ℝ) ≤ (3 / 2) ^ (n + 2) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 2 = n + 2 + 1 by ring, pow_succ]
      push_cast at ih ⊢
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
  obtain rfl | rfl | ⟨n, rfl⟩ : d = 0 ∨ d = 1 ∨ ∃ n, d = n + 2 := by
    rcases d with _ | _ | n <;> simp
  · norm_num
  · norm_num
  · exact key n

/-- **Absorbing the prefactor into the threshold.** With `ρ = y / 2` the polynomial prefactor of the
circuit-level bound is at most the number `T + 1` of rounds. -/
theorem prefactor_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (T d : ℕ) :
    ((T : ℝ) + 2) * d ^ 2 / 6 * (y / 2) ^ d / (1 - y / 2) ≤ (T + 1) * y ^ d := by
  have h1 := sq_le_two_pow d
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  rw [div_le_iff₀ (by linarith), div_pow]
  have h2 : (d : ℝ) ^ 2 / 2 ^ d ≤ 9 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h3 : 0 ≤ y ^ d := by positivity
  have h4 : ((T : ℝ) + 2) * (d ^ 2 / 2 ^ d) ≤ (2 * (T + 1)) * (9 / 8) :=
    mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  calc ((T : ℝ) + 2) * d ^ 2 / 6 * (y ^ d / 2 ^ d)
      = ((T : ℝ) + 2) * (d ^ 2 / 2 ^ d) * y ^ d / 6 := by ring
    _ ≤ (2 * (T + 1)) * (9 / 8) * y ^ d / 6 := by gcongr
    _ ≤ (T + 1) * y ^ d * (1 / 2) := by nlinarith [mul_nonneg hT h3]
    _ ≤ (T + 1) * y ^ d * (1 - y / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The prefactor of the code-level bounds on square lattices is at most `1` for `ρ = y / 2`. -/
theorem prefactor_sq_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (d : ℕ) :
    (d : ℝ) ^ 2 / 4 * (y / 2) ^ d / (1 - y / 2) ≤ y ^ d := by
  have h1 := sq_le_two_pow d
  rw [div_le_iff₀ (by linarith), div_pow]
  have h2 : (d : ℝ) ^ 2 / 2 ^ d ≤ 9 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h3 : 0 ≤ y ^ d := by positivity
  calc (d : ℝ) ^ 2 / 4 * (y ^ d / 2 ^ d) = (d ^ 2 / 2 ^ d) * y ^ d / 4 := by ring
    _ ≤ (9 / 8) * y ^ d / 4 := by gcongr
    _ ≤ y ^ d * (1 / 2) := by linarith
    _ ≤ y ^ d * (1 - y / 2) := mul_le_mul_of_nonneg_left (by linarith) h3

end UnionFind
