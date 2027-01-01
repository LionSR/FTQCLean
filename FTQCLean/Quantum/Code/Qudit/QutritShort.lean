/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Qudit.HammingBound
import FTQCLean.Quantum.Code.Enumerators.Singleton

/-!
# The qutrit quantum Hamming bound for short lengths, `17 n ≤ 72 t`

`QCode.quditHammingBound_three_short`: every qutrit code `((n, K, 2t+1))₃` with `K ≥ 2` and
`17 n ≤ 72 t` has `K V_t(n) ≤ 3ⁿ`, with `V_t(n) = ∑_{j ≤ t} 8^j C(n, j)`. This is only the short
range of the qutrit case. Zhang–Chen (arXiv:2606.22538v2, eq. (8) and Supplemental Material
(S161)) split the qutrit lengths into `17n ≤ 72t`, `84(n − 1) ≥ 373t` and a bridge between them.
The other two ranges are not proved here.

The proof is theirs:
* the quantum Singleton bound `K · 3^{4t} ≤ 3ⁿ` (`QCode.singleton_bound`, any `K ≥ 2`);
* the volume estimate `V_t(n) ≤ 81^t` for `17n ≤ 72t`, by `V_t(n) ≤ λ^{−t}(1 + 8λ)ⁿ` with
  `λ = 17/440`;
* the single integer inequality `(440/17)^{17} (72/55)^{72} ≤ 81^{17}`.
-/

open Finset Module

namespace QuditShort

/-- `∑_{j ≤ t} 8^j C(n, j) ≤ λ^{−t} (1 + 8λ)ⁿ` for `0 < λ ≤ 1`. -/
theorem vol_le (t n : ℕ) (lam : ℚ) (h0 : 0 < lam) (h1 : lam ≤ 1) :
    lam ^ t * (∑ j ∈ range (t + 1), (8 : ℚ) ^ j * n.choose j) ≤ (1 + 8 * lam) ^ n := by
  set g : ℕ → ℚ := fun j => (8 * lam) ^ j * n.choose j
  have hg : ∀ j, 0 ≤ g j := fun j => by positivity
  have e : (1 + 8 * lam) ^ n = ∑ j ∈ range (n + 1), g j := by
    rw [add_comm, add_pow]
    exact sum_congr rfl fun j _ => by simp only [g, one_pow, mul_one]
  rw [e, mul_sum]
  calc ∑ j ∈ range (t + 1), lam ^ t * ((8 : ℚ) ^ j * n.choose j)
      ≤ ∑ j ∈ range (t + 1), g j := sum_le_sum fun j hj => by
        have hj : j ≤ t := Nat.lt_succ_iff.1 (mem_range.1 hj)
        have : lam ^ t ≤ lam ^ j := pow_le_pow_of_le_one h0.le h1 hj
        simp only [g, mul_pow]
        nlinarith [mul_le_mul_of_nonneg_right this
          (by positivity : (0 : ℚ) ≤ 8 ^ j * n.choose j)]
    _ ≤ ∑ j ∈ range (max t n + 1), g j :=
        sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _)))
          fun j _ _ => hg j
    _ = ∑ j ∈ range (n + 1), g j := by
        refine (sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _)))
          fun j _ hj => ?_).symm
        simp only [mem_range, not_lt] at hj
        simp [g, Nat.choose_eq_zero_of_lt (by omega : n < j)]

/-- **The volume estimate** (Zhang–Chen, Supplemental Material (S161)):
`∑_{j ≤ t} 8^j C(n, j) ≤ 81^t` when `17n ≤ 72t`. -/
theorem vol_le_81 (t n : ℕ) (hn : 17 * n ≤ 72 * t) :
    ∑ j ∈ range (t + 1), 8 ^ j * n.choose j ≤ 81 ^ t := by
  set V := ∑ j ∈ range (t + 1), 8 ^ j * n.choose j
  have hV : ((V : ℕ) : ℚ) = ∑ j ∈ range (t + 1), (8 : ℚ) ^ j * n.choose j := by
    simp only [V]; push_cast; rfl
  have h1 := vol_le t n (17 / 440) (by norm_num) (by norm_num)
  rw [← hV, show 1 + 8 * (17 / 440 : ℚ) = 72 / 55 by norm_num] at h1
  -- `V ≤ (440/17)^t (72/55)^n`, then raise to the 17th power
  have h2 : (V : ℚ) ≤ (440 / 17) ^ t * (72 / 55) ^ n := by
    have hp : (0 : ℚ) < (17 / 440) ^ t := by positivity
    rw [← le_div_iff₀' hp] at h1
    calc (V : ℚ) ≤ (72 / 55) ^ n / (17 / 440) ^ t := h1
      _ = (440 / 17) ^ t * (72 / 55) ^ n := by rw [div_eq_inv_mul, ← inv_pow]; norm_num
  have h3 : (V : ℚ) ^ 17 ≤ ((440 / 17) ^ 17 * (72 / 55) ^ 72) ^ t := by
    calc (V : ℚ) ^ 17 ≤ ((440 / 17) ^ t * (72 / 55) ^ n) ^ 17 :=
          pow_le_pow_left₀ (by positivity) h2 17
      _ = (440 / 17) ^ (17 * t) * (72 / 55) ^ (17 * n) := by ring
      _ ≤ (440 / 17) ^ (17 * t) * (72 / 55) ^ (72 * t) := by
          gcongr
          · norm_num
      _ = ((440 / 17) ^ 17 * (72 / 55) ^ 72) ^ t := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hc : (440 / 17 : ℚ) ^ 17 * (72 / 55) ^ 72 ≤ 81 ^ 17 := by norm_num
  have h4 : (V : ℚ) ^ 17 ≤ ((81 : ℚ) ^ t) ^ 17 := by
    calc (V : ℚ) ^ 17 ≤ ((440 / 17) ^ 17 * (72 / 55) ^ 72) ^ t := h3
      _ ≤ ((81 : ℚ) ^ 17) ^ t := pow_le_pow_left₀ (by positivity) hc t
      _ = ((81 : ℚ) ^ t) ^ 17 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h5 : (V : ℚ) ≤ 81 ^ t := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  exact_mod_cast h5

end QuditShort

namespace QCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → ZMod 3))

/-- **The qutrit quantum Hamming bound for short lengths** (the range `17n ≤ 72t` of
Zhang–Chen, arXiv:2606.22538v2, eq. (8)): every qutrit code `((n, K, 2t+1))₃` with `K ≥ 2` and
`17 n ≤ 72 t` has `K V_t(n) ≤ 3ⁿ`, `V_t(n) = ∑_{j ≤ t} 8^j C(n, j)` (`QCode.quditVolume 3`).
Degenerate codes are included. Only this range of lengths is covered. -/
theorem quditHammingBound_three_short (t : ℕ) (hK : 2 ≤ finrank ℂ Q)
    (hd : DistGE (X := fun _ : ι => ZMod 3) Q (2 * t + 1))
    (hn : 17 * Fintype.card ι ≤ 72 * t) :
    finrank ℂ Q * quditVolume 3 t (Fintype.card ι) ≤ 3 ^ Fintype.card ι := by
  have hS := singleton_bound hK (δ := 2 * t) hd
  rw [ZMod.card] at hS
  have hV : quditVolume 3 t (Fintype.card ι) ≤ 81 ^ t := by
    have := QuditShort.vol_le_81 t (Fintype.card ι) hn
    simpa [quditVolume] using this
  calc finrank ℂ Q * quditVolume 3 t (Fintype.card ι) ≤ finrank ℂ Q * 81 ^ t :=
        Nat.mul_le_mul_left _ hV
    _ = finrank ℂ Q * 3 ^ (2 * (2 * t)) := by rw [show 2 * (2 * t) = 4 * t by ring, pow_mul]; rfl
    _ ≤ 3 ^ Fintype.card ι := hS

end QCode
