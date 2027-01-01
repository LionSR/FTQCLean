/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Crude

/-!
# The quantum Hamming bound: the bases `s = 1, 2, 3` of the crude route

Stage 3 of `docs/research/quantum-hamming/qhb_crude_route.md` (§4). The reduction
`QCode.hamming_bound_of_lloyd` needs `V_t(n) B_t(n, s) ≤ L_t(s)²` for `1 ≤ s ≤ 2t` (the inequality
(★) of the note). Here it is proved for `s = 1, 2, 3` and every `n ≥ 6t − 1` in closed form:

* `QHBCrude.base_one`: `s = 1`, every `t ≥ 1`. The ratio is `4q(1 + 4q) ≤ 60/121` with
  `q = V_{t−1}(n − 1)/w_t(n − 1) ≤ 1/11`.
* `QHBCrude.base_two`: `s = 2`, every `t ≥ 2`. The ratio is at most `4(ρ + 3)³/(ρ − 1)⁴` with
  `ρ = 3(n − t − 1)/t ≥ 12`, here written as `4x(1 + 3x)³/(1 − x)⁴` with `x = 1/ρ ≤ 1/12`.
* `QHBCrude.base_three`: `s = 3`, every `t ≥ 3`. The ratio is at most
  `32(ρ + 3)³(ρ + 1)/(ρ²(ρ − 1)²(ρ − 2)²)` with `ρ = 3(n − t − 2)/t ≥ 12`.

The cases not covered are those the note leaves to other arguments: `t = 1`, `s = 2` (the
bound is exact there, with equality at `n = 5`), and `t = 2`, `s = 3` (the closed-form bound is
about `1.26` at `n = 11`). The quantum Hamming bound itself for `t = 1, 2` is
`QCode.hamming_bound_three` and `QCode.hamming_bound_five`.

`QCode.hamming_bound_of_large_s` assembles the bound: for `t ≥ 3` and `n ≥ 6t − 1`, if
`V_t(n) B_t(n, s) ≤ L_t(s)²` for every `4 ≤ s ≤ 2t` (an explicit hypothesis, the remaining part of
(★)), then every qubit code `((n, K ≥ 2, 2t + 1))` satisfies `K V_t(n) ≤ 2ⁿ`.

The ingredients, with `w_i(N) = 3^i (N choose i)` (`QHBCrude.w`) and `A = 3(N + 1 − t)`:
* `ratio_w`: `A w_i(N) ≤ t w_{i+1}(N)` for `i + 1 ≤ t`;
* `ratio_volume`: `(A − t) V_k(N) ≤ A w_k(N)` for `k ≤ t`, the geometric bound
  `V_k ≤ w_k ρ/(ρ − 1)`;
* `volume_succ`: `V_{k+1}(N + 1) = V_{k+1}(N) + 3 V_k(N)`;
* `B_one`, `B_two`, `B_three`: the closed forms (1.2) of the crude count `QHBGen.B` at
  `s = 1, 2, 3`;
* `lloyd_two`, `lloyd_three`: `L_t(2)` and `L_t(3)` from the closed form (1.1),
  `QHBCrude.lloyd_eq_kp`.
-/

open Finset

namespace QHBCrude

/-- `w_i(N) = 3^i (N choose i)`. -/
def w (i N : ℕ) : ℕ := 3 ^ i * N.choose i

theorem volume_eq (k N : ℕ) : QCode.volume k N = ∑ i ∈ range (k + 1), w i N := rfl

/-- `(i + 1) w_{i+1}(N) = 3 (N − i) w_i(N)`. -/
theorem w_succ_mul (i N : ℕ) : w (i + 1) N * (i + 1) = 3 * (N - i) * w i N := by
  simp only [w, pow_succ]
  rw [mul_assoc, Nat.choose_succ_right_eq]
  ring

/-- `3 (N + 1 − t) w_i(N) ≤ t w_{i+1}(N)` for `i + 1 ≤ t`: the ratio `w_{i+1}/w_i` is at least
`ρ = 3(N − t + 1)/t`. -/
theorem ratio_w (N t i : ℕ) (hi : i + 1 ≤ t) : 3 * (N + 1 - t) * w i N ≤ t * w (i + 1) N := by
  have h := w_succ_mul i N
  have h1 : 3 * (N + 1 - t) * w i N ≤ 3 * (N - i) * w i N :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : w (i + 1) N * (i + 1) ≤ w (i + 1) N * t := Nat.mul_le_mul_left _ hi
  linarith

/-- `(A − t) V_k(N) ≤ A w_k(N)` for `k ≤ t`, with `A = 3(N + 1 − t)`: the geometric bound
`V_k ≤ w_k ρ/(ρ − 1)`. -/
theorem ratio_volume (N t k : ℕ) (hk : k ≤ t) :
    ((3 * (N + 1 - t) : ℕ) - (t : ℤ)) * QCode.volume k N ≤ (3 * (N + 1 - t) : ℕ) * w k N := by
  induction k with
  | zero => simp [QCode.volume, w]
  | succ k ih =>
    have ih' := ih (by omega)
    have hr : ((3 * (N + 1 - t) : ℕ) : ℤ) * w k N ≤ t * w (k + 1) N := by
      exact_mod_cast ratio_w N t k hk
    have hv : QCode.volume (k + 1) N = QCode.volume k N + w (k + 1) N := sum_range_succ _ _
    rw [hv]
    push_cast at ih' hr ⊢
    nlinarith

/-- Pascal's rule for the volume: `V_{k+1}(N + 1) = V_{k+1}(N) + 3 V_k(N)`. -/
theorem volume_succ (k N : ℕ) :
    QCode.volume (k + 1) (N + 1) = QCode.volume (k + 1) N + 3 * QCode.volume k N := by
  simp only [QCode.volume]
  rw [sum_range_succ' _ (k + 1), sum_range_succ' (fun i => 3 ^ i * N.choose i) (k + 1),
    mul_sum]
  simp only [Nat.choose_succ_succ, pow_succ, Nat.choose_zero_right, pow_zero]
  rw [add_right_comm _ (1 * 1), ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- `∑_{j ≤ N} [j < m] w_j(N) = V_{m−1}(N)` for `m ≥ 1`. -/
theorem sum_ite_lt_w (N m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ range (N + 1), (if j < m then w j N else 0) = QCode.volume (m - 1) N := by
  rw [volume_eq, Nat.sub_add_cancel hm, ← sum_filter]
  refine sum_subset (fun j hj => ?_) fun j hj hj' => ?_
  · simp only [mem_filter, mem_range] at hj ⊢; exact hj.2
  · simp only [mem_filter, mem_range, not_and, not_lt] at hj hj'
    have : N < j := by by_contra h; exact absurd hj (not_lt.2 (hj' (by omega)))
    simp [w, Nat.choose_eq_zero_of_lt this]

/-- `B_t(n, 1) = 4 V_{t−1}(n − 1)`. -/
theorem B_one (t n : ℕ) (ht : 1 ≤ t) : QHBGen.B t n 1 = 4 * QCode.volume (t - 1) (n - 1) := by
  rw [← sum_ite_lt_w _ t ht, mul_sum, QHBGen.B]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.choose_zero_right,
    Nat.choose_self, w]
  split_ifs <;> first | omega | ring

/-- `B_t(n, 2) = 4 V_{t−1}(n − 2) + 12 V_{t−2}(n − 2)`. -/
theorem B_two (t n : ℕ) (ht : 2 ≤ t) :
    QHBGen.B t n 2 = 4 * QCode.volume (t - 1) (n - 2) + 12 * QCode.volume (t - 2) (n - 2) := by
  rw [← sum_ite_lt_w _ t (by omega), show t - 2 = (t - 1) - 1 by omega,
    ← sum_ite_lt_w _ (t - 1) (by omega), mul_sum, mul_sum, ← sum_add_distrib, QHBGen.B]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_range_succ, sum_range_zero, zero_add, w]
  norm_num [Nat.choose_two_right]
  split_ifs <;> first | omega | ring

/-- `B_t(n, 3) = 32 V_{t−2}(n − 3) + 32 V_{t−3}(n − 3)`. -/
theorem B_three (t n : ℕ) (ht : 3 ≤ t) :
    QHBGen.B t n 3 = 32 * QCode.volume (t - 2) (n - 3) + 32 * QCode.volume (t - 3) (n - 3) := by
  rw [show t - 2 = (t - 1) - 1 by omega, show t - 3 = (t - 2) - 1 by omega,
    ← sum_ite_lt_w _ (t - 1) (by omega), ← sum_ite_lt_w _ (t - 2) (by omega), mul_sum, mul_sum,
    ← sum_add_distrib, QHBGen.B]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_range_succ, sum_range_zero, zero_add, w]
  norm_num [Nat.choose_two_right, Nat.choose_succ_succ]
  split_ifs <;> first | omega | ring

/-! ### The ratio bounds in real form, with `x = t/A = 1/ρ` -/

/-- `w_i ≤ x w_{i+1}` with `x = t/A`, `A = 3(N + 1 − t) > 0`, for `i + 1 ≤ t`. -/
theorem real_ratio_w (N t i : ℕ) (hA : 0 < 3 * (N + 1 - t)) (hi : i + 1 ≤ t) :
    (w i N : ℝ) ≤ t / ((3 * (N + 1 - t) : ℕ) : ℝ) * w (i + 1) N := by
  have h : ((3 * (N + 1 - t) : ℕ) : ℝ) * w i N ≤ t * w (i + 1) N := by
    exact_mod_cast ratio_w N t i hi
  have hA' : (0 : ℝ) < ((3 * (N + 1 - t) : ℕ) : ℝ) := by exact_mod_cast hA
  rw [div_mul_eq_mul_div, le_div_iff₀ hA']
  linarith

/-- `(1 − x) V_k ≤ w_k` with `x = t/A`, for `k ≤ t`. -/
theorem real_ratio_volume (N t k : ℕ) (hA : 0 < 3 * (N + 1 - t)) (hk : k ≤ t) :
    (1 - t / ((3 * (N + 1 - t) : ℕ) : ℝ)) * QCode.volume k N ≤ w k N := by
  have h : (((3 * (N + 1 - t) : ℕ) : ℝ) - t) * QCode.volume k N ≤
      ((3 * (N + 1 - t) : ℕ) : ℝ) * w k N := by exact_mod_cast ratio_volume N t k hk
  have hA' : (0 : ℝ) < ((3 * (N + 1 - t) : ℕ) : ℝ) := by exact_mod_cast hA
  rw [one_sub_div hA'.ne', div_mul_eq_mul_div, div_le_iff₀ hA']
  linarith

theorem x_le (N t : ℕ) (h : 12 * t ≤ 3 * (N + 1 - t)) (ht : 1 ≤ t) :
    0 < ((3 * (N + 1 - t) : ℕ) : ℝ) ∧ (0 : ℝ) ≤ t / ((3 * (N + 1 - t) : ℕ) : ℝ) ∧
      t / ((3 * (N + 1 - t) : ℕ) : ℝ) ≤ 1 / 12 := by
  have hA : (12 * t : ℝ) ≤ ((3 * (N + 1 - t) : ℕ) : ℝ) := by exact_mod_cast h
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hA0 : (0 : ℝ) < ((3 * (N + 1 - t) : ℕ) : ℝ) := by linarith
  refine ⟨hA0, by positivity, ?_⟩
  rw [div_le_iff₀ hA0]
  linarith

/-! ### The Lloyd values at `s = 2, 3` -/

theorem kp_zero_right_w (a k : ℕ) : kp a 0 k = (w k a : ℤ) := by
  rw [kp_zero_right, w]; push_cast; ring

/-- `L_t(2) = w_t(n − 2) − w_{t−1}(n − 2)`. -/
theorem lloyd_two (t n : ℕ) (ht : 1 ≤ t) (hn : 2 ≤ n) :
    QCode.lloyd t n 2 = (w t (n - 2) : ℝ) - w (t - 1) (n - 2) := by
  rw [lloyd_eq_kp t n 2 (by norm_num) hn]
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  rw [show 2 - 1 = 0 + 1 from rfl, kp_succ_right, kp_zero_right_w, kp_zero_right_w,
    Nat.add_sub_cancel]
  push_cast; ring

/-- `L_t(3) = w_t(n − 3) − 2 w_{t−1}(n − 3) + w_{t−2}(n − 3)`. -/
theorem lloyd_three (t n : ℕ) (ht : 2 ≤ t) (hn : 3 ≤ n) :
    QCode.lloyd t n 3 = (w t (n - 3) : ℝ) - 2 * w (t - 1) (n - 3) + w (t - 2) (n - 3) := by
  rw [lloyd_eq_kp t n 3 (by norm_num) hn]
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  rw [show 3 - 1 = (0 + 1) + 1 from rfl, kp_succ_right, kp_succ_right,
    show m + 2 = (m + 1) + 1 from rfl, kp_succ_right, kp_zero_right_w, kp_zero_right_w,
    kp_zero_right_w]
  simp only [Nat.add_sub_cancel, show m + 1 + 1 - 2 = m by omega]
  push_cast; ring

/-! ### The bases `s = 1, 2, 3` -/

/-- **Base `s = 1`** (§4 of the note): `V_t(n) B_t(n, 1) ≤ L_t(1)²` for `t ≥ 1` and `n ≥ 6t − 1`.
With `W = w_t(n − 1)` and `q = V_{t−1}(n − 1) ≤ W/11`, the ratio is `4q(1 + 4q)/W² ≤ 60/121`. -/
theorem base_one (t n : ℕ) (ht : 1 ≤ t) (hn : 6 * t ≤ n + 1) :
    (QCode.volume t n : ℝ) * QHBGen.B t n 1 ≤ QCode.lloyd t n 1 ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [B_one _ _ ht, lloyd_one _ _ (by omega), volume_succ]
  simp only [Nat.add_sub_cancel]
  obtain ⟨hA0, hx0, hx⟩ := x_le N (m + 1) (by omega) ht
  have hA : 0 < 3 * (N + 1 - (m + 1)) := by exact_mod_cast hA0
  have hq := real_ratio_volume N (m + 1) m hA (by omega)
  have hu := real_ratio_w N (m + 1) m hA le_rfl
  set x := ((m + 1 : ℕ) : ℝ) / ((3 * (N + 1 - (m + 1)) : ℕ) : ℝ)
  have hW : ((3 : ℝ) ^ (m + 1) * (N.choose (m + 1) : ℝ)) = w (m + 1) N := by
    simp [w]
  rw [hW]
  set q : ℝ := (QCode.volume m N : ℝ)
  set W : ℝ := (w (m + 1) N : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hW0 : 0 ≤ W := by positivity
  have h11 : 11 * q ≤ W := by
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 hx), mul_nonneg hW0 (sub_nonneg.2 hx)]
  have hV : (QCode.volume (m + 1) N : ℝ) = q + W := by
    have : QCode.volume (m + 1) N = QCode.volume m N + w (m + 1) N := sum_range_succ _ _
    simp only [q, W]; exact_mod_cast this
  push_cast
  rw [hV]
  nlinarith

theorem poly_two (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 12) :
    4 * x * (1 + 3 * x) ^ 3 ≤ (1 - x) ^ 4 := by
  have h1 : (1 + 3 * x) ^ 3 ≤ (5 / 4) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h2 : (11 / 12) ^ 4 ≤ (1 - x) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
  have h3 : 4 * x * (1 + 3 * x) ^ 3 ≤ 4 * (1 / 12) * (5 / 4) ^ 3 :=
    mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
  linarith [show (4 : ℝ) * (1 / 12) * (5 / 4) ^ 3 ≤ (11 / 12) ^ 4 by norm_num]

theorem poly_three (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 12) :
    32 * x ^ 2 * (1 + x) * (1 + 3 * x) ^ 3 ≤ (1 - x) ^ 2 * (1 - 2 * x) ^ 2 := by
  have h1 : (1 + 3 * x) ^ 3 ≤ (5 / 4) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h4 : x ^ 2 ≤ (1 / 12) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have h2 : (11 / 12) ^ 2 * (10 / 12) ^ 2 ≤ (1 - x) ^ 2 * (1 - 2 * x) ^ 2 :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
      (pow_le_pow_left₀ (by norm_num) (by linarith) 2) (by positivity) (by positivity)
  have h3 : 32 * x ^ 2 * (1 + x) * (1 + 3 * x) ^ 3 ≤
      32 * (1 / 12) ^ 2 * (1 + 1 / 12) * (5 / 4) ^ 3 := by
    gcongr
  linarith [show (32 : ℝ) * (1 / 12) ^ 2 * (1 + 1 / 12) * (5 / 4) ^ 3 ≤
    (11 / 12) ^ 2 * (10 / 12) ^ 2 by norm_num]

/-- The last step of the bases: from `(1 − x) V ≤ P`, `(1 − x) B ≤ Q`, `P Q ≤ c² (1 − x)²` and
`0 ≤ c ≤ L`, conclude `V B ≤ L²`. -/
theorem finish (V B L x P Q c : ℝ) (hx1 : x < 1) (hV0 : 0 ≤ V) (hB0 : 0 ≤ B)
    (hP : (1 - x) * V ≤ P) (hQ : (1 - x) * B ≤ Q) (hPQ : P * Q ≤ c ^ 2 * (1 - x) ^ 2)
    (hc0 : 0 ≤ c) (hL : c ≤ L) : V * B ≤ L ^ 2 := by
  have h1 : 0 < (1 - x) ^ 2 := by have : 0 < 1 - x := by linarith
                                  positivity
  have hxV : 0 ≤ (1 - x) * V := mul_nonneg (by linarith) hV0
  have hxB : 0 ≤ (1 - x) * B := mul_nonneg (by linarith) hB0
  have h2 : ((1 - x) * V) * ((1 - x) * B) ≤ P * Q :=
    mul_le_mul hP hQ hxB (hxV.trans hP)
  have h3 : c ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hc0 hL 2
  have h4 : (1 - x) ^ 2 * (V * B) ≤ (1 - x) ^ 2 * L ^ 2 := by
    calc (1 - x) ^ 2 * (V * B) = ((1 - x) * V) * ((1 - x) * B) := by ring
      _ ≤ c ^ 2 * (1 - x) ^ 2 := h2.trans hPQ
      _ ≤ L ^ 2 * (1 - x) ^ 2 := mul_le_mul_of_nonneg_right h3 h1.le
      _ = (1 - x) ^ 2 * L ^ 2 := by ring
  exact le_of_mul_le_mul_left h4 h1

/-- **Base `s = 2`** (§4): `V_t(n) B_t(n, 2) ≤ L_t(2)²` for `t ≥ 2` and `n ≥ 6t − 1`. With
`x = 1/ρ ≤ 1/12`, `ρ = 3(n − t − 1)/t`, the ratio is at most `4x(1 + 3x)³/(1 − x)⁴`, which is
`4(ρ + 3)³/(ρ − 1)⁴` of the note. -/
theorem base_two (t n : ℕ) (ht : 2 ≤ t) (hn : 6 * t ≤ n + 1) :
    (QCode.volume t n : ℝ) * QHBGen.B t n 2 ≤ QCode.lloyd t n 2 ^ 2 := by
  rw [B_two _ _ ht, lloyd_two _ _ (by omega) (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 + 1 := ⟨t - 2, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 + 1 := ⟨n - 2, by omega⟩
  simp only [volume_succ, Nat.add_sub_cancel, show N + 1 + 1 - 2 = N by omega,
    show m + 1 + 1 - 2 = m by omega]
  obtain ⟨hA0, hx0, hx⟩ := x_le N (m + 1 + 1) (by omega) (by omega)
  have hA : 0 < 3 * (N + 1 - (m + 1 + 1)) := by exact_mod_cast hA0
  have hv0 := real_ratio_volume N (m + 1 + 1) (m + 1 + 1) hA le_rfl
  have hv1 := real_ratio_volume N (m + 1 + 1) (m + 1) hA (by omega)
  have hv2 := real_ratio_volume N (m + 1 + 1) m hA (by omega)
  have hu1 := real_ratio_w N (m + 1 + 1) (m + 1) hA le_rfl
  have hw2 := real_ratio_w N (m + 1 + 1) m hA (by omega)
  set x := ((m + 1 + 1 : ℕ) : ℝ) / ((3 * (N + 1 - (m + 1 + 1)) : ℕ) : ℝ)
  set W : ℝ := (w (m + 1 + 1) N : ℝ)
  set u1 : ℝ := (w (m + 1) N : ℝ)
  set w2 : ℝ := (w m N : ℝ)
  set v0 : ℝ := (QCode.volume (m + 1 + 1) N : ℝ)
  set v1 : ℝ := (QCode.volume (m + 1) N : ℝ)
  set v2 : ℝ := (QCode.volume m N : ℝ)
  have hW0 : 0 ≤ W := by positivity
  have hxu : x * u1 ≤ x * (x * W) := mul_le_mul_of_nonneg_left hu1 hx0
  push_cast
  refine finish _ _ _ x (W * (1 + 3 * x) ^ 2) (4 * x * W * (1 + 3 * x)) ((1 - x) * W)
    (by linarith) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
  · nlinarith
  · nlinarith
  · have := poly_two x hx0 hx
    have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
    nlinarith [mul_le_mul_of_nonneg_left this hW2]
  · exact mul_nonneg (by linarith) hW0
  · nlinarith

/-- **Base `s = 3`** (§4): `V_t(n) B_t(n, 3) ≤ L_t(3)²` for `t ≥ 3` and `n ≥ 6t − 1`. With
`x = 1/ρ ≤ 1/12`, `ρ = 3(n − t − 2)/t`, the ratio is at most
`32x²(1 + x)(1 + 3x)³/((1 − x)²(1 − 2x)²)`, which is `32(ρ+3)³(ρ+1)/(ρ²(ρ−1)²(ρ−2)²)` of the
note. The case `t = 2`, `s = 3` is not covered (the bound is about `1.26` at `n = 11`); the
quantum Hamming bound for `t = 2` is `QCode.hamming_bound_five`. -/
theorem base_three (t n : ℕ) (ht : 3 ≤ t) (hn : 6 * t ≤ n + 1) :
    (QCode.volume t n : ℝ) * QHBGen.B t n 3 ≤ QCode.lloyd t n 3 ^ 2 := by
  rw [B_three _ _ ht, lloyd_three _ _ (by omega) (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 + 1 + 1 := ⟨t - 3, by omega⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 + 1 + 1 := ⟨n - 3, by omega⟩
  simp only [volume_succ, Nat.add_sub_cancel, show N + 1 + 1 + 1 - 3 = N by omega,
    show m + 1 + 1 + 1 - 2 = m + 1 by omega, show m + 1 + 1 + 1 - 3 = m by omega]
  obtain ⟨hA0, hx0, hx⟩ := x_le N (m + 1 + 1 + 1) (by omega) (by omega)
  have hA : 0 < 3 * (N + 1 - (m + 1 + 1 + 1)) := by exact_mod_cast hA0
  have hv0 := real_ratio_volume N (m + 1 + 1 + 1) (m + 1 + 1 + 1) hA le_rfl
  have hv1 := real_ratio_volume N (m + 1 + 1 + 1) (m + 1 + 1) hA (by omega)
  have hv2 := real_ratio_volume N (m + 1 + 1 + 1) (m + 1) hA (by omega)
  have hv3 := real_ratio_volume N (m + 1 + 1 + 1) m hA (by omega)
  have hu1 := real_ratio_w N (m + 1 + 1 + 1) (m + 1 + 1) hA le_rfl
  have hw2 := real_ratio_w N (m + 1 + 1 + 1) (m + 1) hA (by omega)
  have hw3 := real_ratio_w N (m + 1 + 1 + 1) m hA (by omega)
  set x := ((m + 1 + 1 + 1 : ℕ) : ℝ) / ((3 * (N + 1 - (m + 1 + 1 + 1)) : ℕ) : ℝ)
  set W : ℝ := (w (m + 1 + 1 + 1) N : ℝ)
  set u1 : ℝ := (w (m + 1 + 1) N : ℝ)
  set w2 : ℝ := (w (m + 1) N : ℝ)
  set w3 : ℝ := (w m N : ℝ)
  set v0 : ℝ := (QCode.volume (m + 1 + 1 + 1) N : ℝ)
  set v1 : ℝ := (QCode.volume (m + 1 + 1) N : ℝ)
  set v2 : ℝ := (QCode.volume (m + 1) N : ℝ)
  set v3 : ℝ := (QCode.volume m N : ℝ)
  have hW0 : 0 ≤ W := by positivity
  have hw30 : 0 ≤ w3 := by positivity
  have hw20 : 0 ≤ w2 := by positivity
  have hxu : x * u1 ≤ x * (x * W) := mul_le_mul_of_nonneg_left hu1 hx0
  have hxw : x * w2 ≤ x * (x * (x * W)) :=
    mul_le_mul_of_nonneg_left (hw2.trans hxu) hx0
  push_cast
  refine finish _ _ _ x (W * (1 + 3 * x) ^ 3) (32 * x ^ 2 * (1 + x) * W) ((1 - 2 * x) * W)
    (by linarith) (by positivity) (by positivity) ?_ ?_ ?_ ?_ ?_
  · nlinarith
  · nlinarith
  · have := poly_three x hx0 hx
    have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
    nlinarith [mul_le_mul_of_nonneg_left this hW2]
  · exact mul_nonneg (by linarith) hW0
  · nlinarith

end QHBCrude

/-! ### Assembly -/

namespace QCode

open QHBCrude Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- **The quantum Hamming bound, assembled, with the inequalities for `s ≥ 4` as a hypothesis.**
Let `t ≥ 3` and `n ≥ 6t − 1`. If `V_t(n) B_t(n, s) ≤ L_t(s)²` for every `4 ≤ s ≤ 2t`, then every
qubit code `((n, K, d))` with `K ≥ 2` and `d ≥ 2t + 1` satisfies `K V_t(n) ≤ 2ⁿ` (Zhang–Chen,
arXiv:2606.15558, Theorem 1, for this `t` and `n`). The cases `s = 1, 2, 3` are
`QHBCrude.base_one`, `base_two` and `base_three`; the hypothesis `hR` is the part of (★) that
Stages 2–5 of `docs/research/quantum-hamming/qhb_crude_route.md` prove. The restriction `n ≥ 6t − 1`
is Rains' bound, which is not proved here for general `t`. -/
theorem hamming_bound_of_large_s (t : ℕ) (ht : 3 ≤ t) (hn : 6 * t ≤ Fintype.card ι + 1)
    (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 1))
    (hR : ∀ s, 4 ≤ s → s ≤ 2 * t →
      (volume t (Fintype.card ι) : ℝ) * QHBGen.B t (Fintype.card ι) s ≤
        lloyd t (Fintype.card ι) s ^ 2) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι := by
  refine Q.hamming_bound_of_lloyd t (Q.ne_bot_of_two_le hK) hd fun s hs1 hs _ => ?_
  rcases (show s = 1 ∨ s = 2 ∨ s = 3 ∨ 4 ≤ s by omega) with rfl | rfl | rfl | h4
  · exact base_one t _ (by omega) hn
  · exact base_two t _ (by omega) hn
  · exact base_three t _ ht hn
  · exact hR s h4 hs

/-- The even distance `2t + 2` follows from `2t + 1`, as in the source. -/
theorem hamming_bound_of_large_s_even (t : ℕ) (ht : 3 ≤ t) (hn : 6 * t ≤ Fintype.card ι + 1)
    (hK : 2 ≤ finrank ℂ Q) (hd : DistGE (X := fun _ : ι => F2) Q (2 * t + 2))
    (hR : ∀ s, 4 ≤ s → s ≤ 2 * t →
      (volume t (Fintype.card ι) : ℝ) * QHBGen.B t (Fintype.card ι) s ≤
        lloyd t (Fintype.card ι) s ^ 2) :
    finrank ℂ Q * volume t (Fintype.card ι) ≤ 2 ^ Fintype.card ι :=
  Q.hamming_bound_of_large_s t ht hn hK (hd.mono (by omega)) hR

end QCode
