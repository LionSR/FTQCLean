/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Universal

/-!
# The threshold rate and the size `O(T polylog (T / ε))`

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 and its proof in
Section 14.7.2 (eqs. (14.54)–(14.60)), with the count of Section 14.7.5.

`FProg.threshold_cliffordT` states the threshold theorem for Clifford + `T` words under the
hypothesis `C(1363, 2) p ≤ 1 / 2`, with the size `459 x⁹ L` of the fault-tolerant circuit given
by explicit logarithms. This file states the two estimates that put it in the form of the book:
a threshold rate `p_T` below which the conclusion holds, and a size at most
`K T log (2 + T / ε) ^ 13` for a word of `T` locations (preparations, gates and measurements),
with a constant `K` that does not depend on the word, on `ε` or on the rate below the
threshold. A second estimate composes this bound with an approximation of the gates of a
circuit by Clifford + `T` words of polylogarithmic length.

## Main definitions

* `FProg.cpThreshold`: the threshold rate `p_T = 1 / (2 C(1363, 2))`.
* `FProg.polyBound`: the size bound `K T log (2 + T / ε) ^ a`.
* `FProg.errU`: the error bound of `FProg.statDist_uProg_tower_le`.

## Main statements

* `FProg.exists_rl_polyBound`: below the threshold rate, a number of distillation rounds and a
  level with error at most `ε` and size at most `polyBound K 13 T ε`.
* `FProg.polyBound_comp`: the size bound of a compiled circuit.
-/

namespace HilbertMB

namespace MemTower

namespace FProg

/-- **The threshold rate** of the Clifford + `T` scheme on the concatenated Steane code:
`p_T = 1 / (2 C(1363, 2))`, half the inverse of the number of pairs of locations of the largest
extended rectangle (Gottesman, eq. (14.54)); the factor `2` keeps the error rate of the
injected magic states below the threshold of their distillation at every level. -/
noncomputable def cpThreshold : ℝ := 1 / (2 * ((1363).choose 2 : ℝ))

/-- The value of the threshold rate. -/
theorem cpThreshold_eq : cpThreshold = 1 / 1856406 := by
  rw [cpThreshold, Nat.choose_two_right]
  norm_num

/-- The threshold rate is positive. -/
theorem cpThreshold_pos : 0 < cpThreshold := by
  rw [cpThreshold_eq]
  norm_num

/-- Below the threshold rate the hypothesis of the level reduction holds. -/
theorem choose_mul_le_half {p : ℝ} (hp : p < cpThreshold) :
    ((1363).choose 2 : ℝ) * p ≤ 1 / 2 := by
  rw [cpThreshold_eq] at hp
  rw [Nat.choose_two_right]
  norm_num
  linarith

/-- **The size bound in the form of the book**: `K T log (2 + T / ε) ^ a` for a circuit of `T`
locations and the accuracy `ε`. -/
noncomputable def polyBound (K : ℝ) (a T : ℕ) (ε : ℝ) : ℝ :=
  K * T * Real.log (2 + T / ε) ^ a

/-- **The error bound at `r` rounds of distillation and the level `l`** for a word of `k` gates
on `m` qubits at the rate `p` (the bound of `statDist_uProg_tower_le`): the failure of the
level, `N C⁻¹ (C p) ^ (2 ^ l)` with `C = C(1363, 2)` and `N = 56 · 15 ^ r k + 7 m + 3`, and the
error of the distilled magic states, `√X + X / 2` with
`X = k 105 ^ (2 ^ r - 1) (43 p) ^ (2 ^ r)`. -/
noncomputable def errU (p : ℝ) (r l k m : ℕ) : ℝ :=
  (locU r k m : ℝ) * (1 / ((1363).choose 2 : ℝ) * (((1363).choose 2 : ℝ) * p) ^ 2 ^ l) +
    (√(k * (105 ^ (2 ^ r - 1) * (43 * p) ^ 2 ^ r)) +
      k * (105 ^ (2 ^ r - 1) * (43 * p) ^ 2 ^ r) / 2)

-- SKEL unit=g10.cp_book_form size=M route=K := 459 * 840 * 8 ^ 9. For 1 ≤ ε take r = l = 0:
--   locU 0 k m ≤ 56 T and log (2 + T / ε) ≥ log 2. For ε < 1 take r, l of exists_rl_polylog
--   and bound 459 x⁹ L with Λ = log (2 + T / ε) ≥ 1: yU ≤ Λ (log (4515 p) ≤ -6 and
--   log (1 / ε), log (k + 1), (log 16) / 2 ≤ Λ), lbU ≤ 840 T Λ⁴, xU ≤ 8 Λ (log (C p) ≤ -log 2
--   and log (2 lbU / (C ε)) ≤ Λ + 4 log Λ ≤ 5 Λ); p = 0 gives yU = xU = 1 (Real.log 0 = 0)
/-- **The choice of the rounds and the level, in the form of the book** (Gottesman,
Section 14.7.2, eqs. (14.58)–(14.60), and Section 14.7.5): there is a constant `K` such that,
for every rate `p` below the threshold, every word of `k` gates on `m ≥ 1` qubits and every
`ε > 0`, there are a number `r` of distillation rounds and a level `l` with size
`459 ^ l (56 · 15 ^ r k + 7 m + 3)` at most `K T log (2 + T / ε) ^ 13`, `T = k + 2 m` the
number of locations of the word with its preparations and measurements, and, when `ε < 1`, with
the error bound `errU` at most `ε`. The constant does not depend on `p`. -/
theorem exists_rl_polyBound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p < cpThreshold → ∀ (k m : ℕ), 0 < m →
      ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
        (ε < 1 → errU p r l k m ≤ ε) ∧
        (459 : ℝ) ^ l * locU r k m ≤ polyBound K 13 (k + 2 * m) ε := by
  sorry

-- SKEL unit=g10.cp_book_form size=S route=with T = n + 2 m and Λ = log (2 + T / ε) ≥ log 2:
--   log (2 + n / (ε / 2)) ≤ 2 Λ, so N ≤ 16 K₂ n Λ⁴ and N + 2 m ≤ (16 K₂ + (log 2)⁻⁴) T Λ⁴;
--   2 + (N + 2 m) / (ε / 2) ≤ max (32 K₂ Λ⁴) 2 * (2 + T / ε), whose log is at most
--   (5 + log (max (32 K₂) 2) / log 2) Λ; K := K₁ (5 + …) ^ 13 (16 K₂ + (log 2)⁻⁴)
/-- **The size bound of a compiled circuit**: if a circuit of `n` gates on `m ≥ 1` qubits is
replaced by a word of `N ≤ K₂ n log (2 + n / (ε / 2)) ^ 4` gates, a size bound
`K₁ T' log (2 + T' / (ε / 2)) ^ 13` in the number `T' = N + 2 m` of locations of the word is a
bound `K T log (2 + T / ε) ^ 17` in the number `T = n + 2 m` of locations of the circuit. -/
theorem polyBound_comp {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N m : ℕ) {ε : ℝ}, 0 < m → 0 < ε →
      (N : ℝ) ≤ polyBound K₂ 4 n (ε / 2) →
      polyBound K₁ 13 (N + 2 * m) (ε / 2) ≤ polyBound K 17 (n + 2 * m) ε := by
  sorry

end FProg

end MemTower

end HilbertMB
