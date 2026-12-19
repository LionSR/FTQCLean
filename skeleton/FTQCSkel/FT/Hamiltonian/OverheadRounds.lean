/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Coherent.UnitaryOverhead
import FTQCLean.FT.Hamiltonian.UnivTower

/-!
# Closed forms for the rounds of distillation and the level of the scheduled tower

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 15.5 (p. 309) and
Section 15.8.2: the overhead clause. The level `n` of the scheduled tower of a word of `k` gates
on `m` qubits with `r` rounds of distillation has at most `(468 · fillJ) ^ n · 3 B²` locations,
`B = locB r k m`. This file chooses `r` and `n` in closed form, doubly logarithmic in
`(k + 2 m) / δ`, so that this number is at most `K T² log (2 + T / δ) ^ 29`, `T = k + 2 m`,
while the error terms of the threshold theorems are at most `δ / 9`.

The bound is quadratic in `T`, because the level `0` of the scheduled tower has one location
per time step. This falls short of the book's claim, which is linear in `T` up to the
polylogarithmic factor.

## Main definitions

* `QHam.quadBound K a T ε`: the size bound `K T² log (2 + T / ε) ^ a`.

## Main statements

* `QHam.exists_level_le`: the level for a circuit of at most `B` locations.
* `QHam.exists_rounds_level_le`: the rounds and the level for a word.
* `QHam.quadBound_comp`: the size bound of a compiled circuit.
-/

namespace QHam

open CDist HilbertMB.MemTower

/-- **The quadratic size bound**: `K T² log (2 + T / ε) ^ a` for a circuit of `T` locations and
the accuracy `ε`. -/
noncomputable def quadBound (K : ℝ) (a T : ℕ) (ε : ℝ) : ℝ :=
  K * (T : ℝ) ^ 2 * Real.log (2 + T / ε) ^ a

/-- The quadratic size bound is nonnegative. -/
theorem quadBound_nonneg {K : ℝ} (hK : 0 ≤ K) (a T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ quadBound K a T ε := by
  have h : (1 : ℝ) ≤ 2 + T / ε := by
    have : (0 : ℝ) ≤ T / ε := by positivity
    linarith
  exact mul_nonneg (mul_nonneg hK (by positivity)) (pow_nonneg (Real.log_nonneg h) a)

-- SKEL unit=g15.oh_arith size=M route=n = ⌈log₂ max 1 (log₂ (1 + 45360 b B³ / δ))⌉, see unit
/-- **The level is doubly logarithmic**: for `b ≥ 1` there is a constant `C` such that every
bound `B` on the number of locations and every `0 < δ ≤ 1` have a level `n` with
`(468 · fillJ) ^ n ≤ C log (2 + B / δ) ^ 21` at which, for every base `0 ≤ x ≤ 1 / 2`, every
`0 ≤ N₀ ≤ 3 B²` and every `N ≤ B`, the failure term `c = N₀ x ^ (2 ^ n)` of the level satisfies
`(1 + c) ^ N ≤ 1 + δ / 9`, `c ≤ 1 / (840 b)` and `c ≤ 1`. -/
theorem exists_level_le {b : ℝ} (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℕ) {δ : ℝ}, 0 < δ → δ ≤ 1 → ∃ n : ℕ,
      ((468 * fillJ : ℕ) : ℝ) ^ n ≤ C * Real.log (2 + B / δ) ^ 21 ∧
      ∀ (N₀ x : ℝ) (N : ℕ), 0 ≤ x → x ≤ 1 / 2 → 0 ≤ N₀ → N₀ ≤ 3 * (B : ℝ) ^ 2 → N ≤ B →
        (1 + N₀ * x ^ 2 ^ n) ^ N ≤ 1 + δ / 9 ∧ N₀ * x ^ 2 ^ n ≤ 1 / (840 * b) ∧
          N₀ * x ^ 2 ^ n ≤ 1 := by
  sorry

-- SKEL unit=g15.oh_arith size=M route=QCohU.exists_rounds_le at p = 1 / 210, exists_level_le
/-- **The rounds of distillation and the level in closed form**: for `b ≥ 1` there is a
constant `K` such that every word of `k` gates on `m` qubits and every `δ > 0` have a number
`r` of rounds and a level `n` for which the size bound `(468 · fillJ) ^ n · 3 B²` of the
scheduled tower, `B = locB r k m`, is at most `K T² log (2 + T / δ) ^ 29`, `T = k + 2 m`, and
for which, when `δ ≤ 1`, the error of the distilled states satisfies
`(1 + (1 / 2) ^ (2 ^ r) / 210) ^ k' ≤ 1 + δ / 9` for `k' ≤ k`, and the failure term
`c = N₀ x ^ (2 ^ n)` of the level satisfies `(1 + c) ^ N ≤ 1 + δ / 9`, `c ≤ 1 / (840 b)` and
`c ≤ 1` for every `0 ≤ x ≤ 1 / 2`, `0 ≤ N₀ ≤ 3 B²` and `N ≤ B`. The size is quadratic in `T`. -/
theorem exists_rounds_level_le {b : ℝ} (hb : 1 ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k m : ℕ) {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
      (((468 * fillJ) ^ n * (3 * locB r k m ^ 2) : ℕ) : ℝ) ≤ quadBound K 29 (k + 2 * m) δ ∧
      (δ ≤ 1 →
        (∀ k' : ℕ, k' ≤ k → (1 + (1 / 2 : ℝ) ^ 2 ^ r / 210) ^ k' ≤ 1 + δ / 9) ∧
        ∀ (N₀ x : ℝ) (N : ℕ), 0 ≤ x → x ≤ 1 / 2 → 0 ≤ N₀ →
          N₀ ≤ 3 * (locB r k m : ℝ) ^ 2 → N ≤ locB r k m →
          (1 + N₀ * x ^ 2 ^ n) ^ N ≤ 1 + δ / 9 ∧ N₀ * x ^ 2 ^ n ≤ 1 / (840 * b) ∧
            N₀ * x ^ 2 ^ n ≤ 1) := by
  sorry

-- SKEL unit=g15.oh_arith size=M route=as FProg.polyBound_comp: T' ≤ C T y⁴, log (..) ≤ C' y
/-- **The quadratic size bound of a compiled circuit**: if a circuit of `n` gates on `m` qubits
is replaced by a word of `N ≤ K₂ n log (2 + n / (ε / 2)) ^ 4` gates, a size bound
`K₁ T'² log (2 + T' / (ε / 2)) ^ 29` in the number `T' = N + 2 m` of locations of the word is a
bound `K T² log (2 + T / ε) ^ 37` in the number `T = n + 2 m` of locations of the circuit. -/
theorem quadBound_comp {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N m : ℕ) {ε : ℝ}, 0 < ε →
      (N : ℝ) ≤ FProg.polyBound K₂ 4 n (ε / 2) →
      quadBound K₁ 29 (N + 2 * m) (ε / 2) ≤ quadBound K 37 (n + 2 * m) ε := by
  sorry

end QHam
