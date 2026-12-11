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

/-- `log (4515 p) ≤ -5` below the threshold rate. -/
theorem log_mul_le_neg_five {p : ℝ} (hp0 : 0 < p) (hp : p < cpThreshold) :
    Real.log (4515 * p) ≤ -5 := by
  rw [cpThreshold_eq] at hp
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_neg]
  have he : Real.exp 5 ≤ 149 := by
    have h := Real.exp_one_pow 5
    push_cast at h
    rw [← h]
    have := Real.exp_one_lt_d9
    have := Real.exp_pos 1
    calc Real.exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := by gcongr
      _ ≤ 149 := by norm_num
  calc 4515 * p ≤ 1 / 149 := by linarith
    _ ≤ (Real.exp 5)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Real.exp_pos 5) he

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
  have hC : ((1363).choose 2 : ℝ) = 928203 := by
    rw [Nat.choose_two_right]
    norm_num
  have hl2 := Real.log_two_gt_d9
  refine ⟨459 * 840 * 8 ^ 9, by norm_num, ?_⟩
  intro p hp0 hp k m hm ε hε
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold polyBound
  push_cast
  set T : ℝ := k + 2 * m with hT
  set Λ := Real.log (2 + T / ε) with hΛ
  have hTε : 0 ≤ T / ε := by positivity
  rcases le_or_gt 1 ε with h1 | h1
  · refine ⟨0, 0, fun h => absurd h1 (not_le.mpr h), ?_⟩
    have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
    have hΛ13 : (1 / 2 : ℝ) ^ 13 ≤ Λ ^ 13 := pow_le_pow_left₀ (by norm_num) (by linarith) 13
    have := mul_le_mul_of_nonneg_left hΛ13 (show 0 ≤ T by positivity)
    unfold locU
    push_cast
    norm_num at this ⊢
    nlinarith
  obtain ⟨r, l, he, hs⟩ := exists_rl_polylog k m hp0 (choose_mul_le_half hp) hε
  refine ⟨r, l, fun _ => by unfold errU; exact he, hs.trans ?_⟩
  have hTε' : T ≤ T / ε := le_div_self (by positivity) hε h1.le
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hΛ0 : 0 < Λ := by linarith
  have hy : yU p ε k ≤ Λ := by
    refine max_le hΛ1 ?_
    rcases hp0.eq_or_lt with rfl | hp0
    · simp
      linarith
    have hden := log_mul_le_neg_five hp0 hp
    have hmin : min 1 (ε ^ 2 / 16) = ε ^ 2 / 16 := min_eq_right (by nlinarith)
    have hεi : Real.log ε⁻¹ ≤ Λ := by
      refine Real.log_le_log (by positivity) ?_
      have : ε⁻¹ ≤ T / ε := by
        rw [div_eq_mul_inv]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    have hk1 : Real.log (k + 1) ≤ Λ := Real.log_le_log (by positivity) (by linarith)
    have h16 : Real.log 16 ≤ 2 * Λ := by
      have h := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ (2 + T / ε) ^ 2 by nlinarith)
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hnum : -(5 * Λ) ≤ Real.log (min 1 (ε ^ 2 / 16) / (k + 1)) := by
      rw [hmin, Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_inv] at *
      push_cast
      linarith
    rw [div_le_iff_of_neg (by linarith)]
    nlinarith
  have hLb : lbU p ε k m ≤ 840 * T * Λ ^ 4 := by
    unfold lbU
    have h4 : yU p ε k ^ 4 ≤ Λ ^ 4 := pow_le_pow_left₀ (by linarith [one_le_yU p ε k]) hy 4
    have h1' : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ1
    nlinarith [mul_le_mul_of_nonneg_left h4 hk,
      mul_le_mul_of_nonneg_left h1' (show (0 : ℝ) ≤ m by positivity)]
  have hx : xU p ε (lbU p ε k m) ≤ 8 * Λ := by
    refine max_le (by linarith) ?_
    rcases hp0.eq_or_lt with rfl | hp0
    · rw [mul_zero, Real.log_zero, div_zero]
      linarith
    rw [hC]
    have hden : Real.log (928203 * p) ≤ -Real.log 2 := by
      rw [← Real.log_inv]
      refine Real.log_le_log (by positivity) ?_
      have := choose_mul_le_half hp
      rw [hC] at this
      linarith
    have hLpos := lbU_pos p ε k m
    have hq : 2 * lbU p ε k m / (928203 * ε) ≤ (2 + T / ε) * Λ ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : (2 + T / ε) * Λ ^ 4 * (928203 * ε) = 928203 * (2 * ε + T) * Λ ^ 4 := by
        field_simp
      rw [this]
      nlinarith [pow_pos hΛ0 4, mul_pos hε (pow_pos hΛ0 4)]
    have hlog : Real.log (2 * lbU p ε k m / (928203 * ε)) ≤ Λ + 4 * Real.log Λ := by
      calc _ ≤ Real.log ((2 + T / ε) * Λ ^ 4) := Real.log_le_log (by positivity) hq
        _ = _ := by rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; rfl
    have hlΛ := Real.log_le_sub_one_of_pos hΛ0
    have hnum : -(5 * Λ) ≤ Real.log (928203 * ε / (2 * lbU p ε k m)) := by
      rw [← inv_div, Real.log_inv]
      linarith
    rw [div_le_iff_of_neg (by linarith)]
    nlinarith
  have hx0 : 0 ≤ xU p ε (lbU p ε k m) := by linarith [one_le_xU p ε (lbU p ε k m)]
  calc 459 * xU p ε (lbU p ε k m) ^ 9 * lbU p ε k m
      ≤ 459 * (8 * Λ) ^ 9 * (840 * T * Λ ^ 4) :=
        mul_le_mul (by gcongr) hLb (lbU_pos p ε k m).le (by positivity)
    _ = _ := by ring

/-- **The size bound of a compiled circuit**: if a circuit of `n` gates on `m ≥ 1` qubits is
replaced by a word of `N ≤ K₂ n log (2 + n / (ε / 2)) ^ 4` gates, a size bound
`K₁ T' log (2 + T' / (ε / 2)) ^ 13` in the number `T' = N + 2 m` of locations of the word is a
bound `K T log (2 + T / ε) ^ 17` in the number `T = n + 2 m` of locations of the circuit. -/
theorem polyBound_comp {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N m : ℕ) {ε : ℝ}, 0 < m → 0 < ε →
      (N : ℝ) ≤ polyBound K₂ 4 n (ε / 2) →
      polyBound K₁ 13 (N + 2 * m) (ε / 2) ≤ polyBound K 17 (n + 2 * m) ε := by
  set c : ℝ := 5 + 2 * Real.log (32 * (K₂ + 1)) with hc
  have hlc : 0 ≤ Real.log (32 * (K₂ + 1)) := Real.log_nonneg (by linarith)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨K₁ * (16 * (K₂ + 1)) * c ^ 13, by positivity, ?_⟩
  intro n N m ε hm hε hN
  unfold polyBound at hN ⊢
  push_cast at hN ⊢
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set T : ℝ := n + 2 * m with hT
  set Λ := Real.log (2 + T / ε) with hΛ
  have hTε : 0 ≤ T / ε := by positivity
  have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hΛh : 1 / 2 ≤ Λ := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hΛ4 : 1 ≤ 16 * Λ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hΛh 4
    norm_num at this
    linarith
  have h1 : Real.log (2 + n / (ε / 2)) ≤ 2 * Λ := by
    have hle : 2 + n / (ε / 2) ≤ 2 * (2 + T / ε) := by
      have : (n : ℝ) / (ε / 2) = 2 * (n / ε) := by field_simp
      have : (n : ℝ) / ε ≤ T / ε := div_le_div_of_nonneg_right (by linarith) hε.le
      linarith
    calc _ ≤ Real.log (2 * (2 + T / ε)) := Real.log_le_log (by positivity) hle
      _ = Real.log 2 + Λ := Real.log_mul (by norm_num) (by positivity)
      _ ≤ 2 * Λ := by linarith
  have hn2 : 0 ≤ (n : ℝ) / (ε / 2) := by positivity
  have h1' : Real.log (2 + n / (ε / 2)) ^ 4 ≤ (2 * Λ) ^ 4 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h1 4
  have hN' : (N : ℝ) ≤ 16 * K₂ * n * Λ ^ 4 := by
    have := mul_le_mul_of_nonneg_left h1' (show 0 ≤ K₂ * n by positivity)
    linarith
  have hNm : (N : ℝ) + 2 * m ≤ 16 * (K₂ + 1) * T * Λ ^ 4 := by
    have : 2 * (m : ℝ) ≤ 2 * m * (16 * Λ ^ 4) := le_mul_of_one_le_right (by positivity) hΛ4
    nlinarith [mul_nonneg (mul_nonneg h₂ (show (0 : ℝ) ≤ m by positivity)) (pow_pos hΛ0 4).le,
      mul_nonneg hn (pow_pos hΛ0 4).le]
  have hB : 1 ≤ 16 * (K₂ + 1) * Λ ^ 4 := by nlinarith
  have h2 : 2 + (N + 2 * m) / (ε / 2) ≤ 32 * (K₂ + 1) * Λ ^ 4 * (2 + T / ε) := by
    have e1 : ((N : ℝ) + 2 * m) / (ε / 2) = 2 * ((N + 2 * m) / ε) := by field_simp
    have e2 : ((N : ℝ) + 2 * m) / ε ≤ 16 * (K₂ + 1) * Λ ^ 4 * (T / ε) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hε.le
    nlinarith
  have hpos : 0 < 2 + ((N : ℝ) + 2 * m) / (ε / 2) := by positivity
  have h3 : Real.log (2 + (N + 2 * m) / (ε / 2)) ≤ c * Λ := by
    have hlΛ := Real.log_le_sub_one_of_pos hΛ0
    calc _ ≤ Real.log (32 * (K₂ + 1) * Λ ^ 4 * (2 + T / ε)) := Real.log_le_log hpos h2
      _ = Real.log (32 * (K₂ + 1)) + 4 * Real.log Λ + Λ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_pow]
        push_cast
        ring
      _ ≤ c * Λ := by nlinarith
  have hN2 : 0 ≤ ((N : ℝ) + 2 * m) / (ε / 2) := by positivity
  have hL0 : 0 ≤ Real.log (2 + (N + 2 * m) / (ε / 2)) := Real.log_nonneg (by linarith)
  have h4 : Real.log (2 + (N + 2 * m) / (ε / 2)) ^ 13 ≤ (c * Λ) ^ 13 :=
    pow_le_pow_left₀ hL0 h3 13
  calc K₁ * (N + 2 * m) * Real.log (2 + (N + 2 * m) / (ε / 2)) ^ 13
      ≤ K₁ * (16 * (K₂ + 1) * T * Λ ^ 4) * (c * Λ) ^ 13 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hNm h₁) h4 (pow_nonneg hL0 13) (by positivity)
    _ = _ := by ring

end FProg

end MemTower

end HilbertMB
