/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.UnitaryOverhead
import FTQCLean.FT.Hamiltonian.Universal.UnivTower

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

/-- **Bernoulli's inequality from above**: `(1 + a) ^ N ≤ 1 + 2 N a` for `0 ≤ a ≤ 1` and
`N a ≤ 1 / 2`. -/
theorem one_add_pow_le_one_add_two_mul {a : ℝ} (N : ℕ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h : N * a ≤ 1 / 2) : (1 + a) ^ N ≤ 1 + 2 * (N * a) := by
  have h1 : (1 + a) ^ N * (1 - a) ^ N ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h2 : 1 - N * a ≤ (1 - a) ^ N := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -a by linarith) N
    rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this
  have h3 : (1 + a) ^ N * (1 - N * a) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  refine le_of_mul_le_mul_right ?_ (show 0 < 1 - N * a by linarith)
  nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) * a by positivity) (show 0 ≤ 1 / 2 - N * a by linarith)]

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
  have hJ : ((468 * fillJ : ℕ) : ℝ) = 1684800 := by norm_num [fillJ]
  set a : ℝ := 1 + 45360 * b with ha
  have ha1 : 1 ≤ a := by linarith
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha1
  set c : ℝ := 2 * (2 * Real.log a + 3) with hc
  refine ⟨1684800 * c ^ 21, by positivity, fun B δ hδ hδ1 => ?_⟩
  set D : ℝ := 1 + 45360 * b * B ^ 3 / δ with hD
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  set X : ℝ := max 1 (Real.logb 2 D) with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  set Y : ℝ := 2 + B / δ with hY
  have hY2 : 2 ≤ Y := le_add_of_nonneg_right (by positivity)
  set y := Real.log Y with hy
  have hl2 := Real.log_two_gt_d9
  have hy2 : Real.log 2 ≤ y := Real.log_le_log two_pos hY2
  have hy0 : 0 < y := by linarith
  have hDY : D ≤ a * Y ^ 3 := by
    have h1 : (B : ℝ) ^ 3 / δ ≤ Y ^ 3 := by
      calc (B : ℝ) ^ 3 / δ ≤ B ^ 3 / δ ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_of_le_one hδ.le hδ1 (by norm_num))
        _ = (B / δ) ^ 3 := (div_pow _ _ _).symm
        _ ≤ Y ^ 3 := pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by norm_num)) 3
    have hY3 : 1 ≤ Y ^ 3 := one_le_pow₀ (by linarith)
    have e : D = 1 + 45360 * b * (B ^ 3 / δ) := by rw [hD, mul_div_assoc]
    rw [e, ha]
    nlinarith
  have hXc : X ≤ c * y := by
    have hlD : Real.log D ≤ Real.log a + 3 * y := by
      calc Real.log D ≤ Real.log (a * Y ^ 3) := Real.log_le_log (by linarith) hDY
        _ = Real.log a + 3 * y := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          push_cast
          ring
    have hyl : 1 / 4 ≤ y * Real.log 2 := by nlinarith
    refine max_le (by nlinarith) ?_
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hyl hla, mul_le_mul_of_nonneg_left hl2.le hy0.le]
  refine ⟨⌈Real.logb 2 X⌉₊, ?_, ?_⟩
  · rw [hJ]
    have h1 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 1684800) hX1
    have hlog : Real.logb 2 1684800 ≤ 21 := by
      rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
      norm_num
    have h2 : X ^ Real.logb 2 1684800 ≤ X ^ (21 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 hlog
    have h3 : X ^ (21 : ℝ) ≤ (c * y) ^ 21 := by
      rw [show (21 : ℝ) = ((21 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by linarith) hXc 21
    calc (1684800 : ℝ) ^ ⌈Real.logb 2 X⌉₊ ≤ 1684800 * X ^ Real.logb 2 1684800 := h1
      _ ≤ 1684800 * (c * y) ^ 21 := by linarith
      _ = 1684800 * c ^ 21 * y ^ 21 := by ring
  · intro N₀ x N hx0 hx hN₀ hN₀B hNB
    set n := ⌈Real.logb 2 X⌉₊
    have h2n : X ≤ (2 : ℝ) ^ n := by
      calc X = (2 : ℝ) ^ Real.logb 2 X :=
            (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
        _ ≤ (2 : ℝ) ^ ((n : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
        _ = (2 : ℝ) ^ n := Real.rpow_natCast _ _
    have hDn : D ≤ (2 : ℝ) ^ 2 ^ n := by
      calc D = (2 : ℝ) ^ Real.logb 2 D :=
            (Real.rpow_logb two_pos (by norm_num) (by linarith)).symm
        _ ≤ (2 : ℝ) ^ ((2 ^ n : ℕ) : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast
          exact (le_max_right _ _).trans h2n
        _ = (2 : ℝ) ^ 2 ^ n := Real.rpow_natCast _ _
    have hxn : x ^ 2 ^ n ≤ D⁻¹ := by
      calc x ^ 2 ^ n ≤ (1 / 2) ^ 2 ^ n := pow_le_pow_left₀ hx0 hx _
        _ = ((2 : ℝ) ^ 2 ^ n)⁻¹ := by rw [one_div, inv_pow]
        _ ≤ D⁻¹ := inv_anti₀ (by linarith) hDn
    set e := N₀ * x ^ 2 ^ n with he
    have he0 : 0 ≤ e := by positivity
    rcases Nat.eq_zero_or_pos B with hB | hB
    · have hN₀0 : N₀ = 0 := by
        rw [hB, Nat.cast_zero] at hN₀B
        linarith
      have hN : N = 0 := by omega
      rw [he, hN₀0, zero_mul, hN, pow_zero]
      refine ⟨by linarith, by positivity, zero_le_one⟩
    have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
    have key : e * (15120 * b * B) ≤ δ := by
      have h1 : e ≤ 3 * B ^ 2 * D⁻¹ := mul_le_mul hN₀B hxn (by positivity) (by positivity)
      have hδD : 45360 * b * B ^ 3 ≤ δ * D := by
        rw [hD, mul_add, mul_one, mul_div_assoc', mul_div_cancel_left₀ _ hδ.ne']
        linarith
      have h2 : 45360 * b * B ^ 3 * D⁻¹ ≤ δ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        exact hδD
      calc e * (15120 * b * B) ≤ 3 * B ^ 2 * D⁻¹ * (15120 * b * B) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 45360 * b * B ^ 3 * D⁻¹ := by ring
        _ ≤ δ := h2
    have h840 : e * (840 * b) ≤ 1 := by
      have : e * (840 * b) ≤ e * (15120 * b * B) :=
        mul_le_mul_of_nonneg_left (by nlinarith) he0
      linarith
    have he1 : e ≤ 1 := by nlinarith
    have hNB' : (N : ℝ) ≤ B := by exact_mod_cast hNB
    have hNe : 15120 * (N * e) ≤ δ := by
      have : 15120 * (N * e) ≤ e * (15120 * b * B) := by
        nlinarith [mul_le_mul_of_nonneg_right hNB' he0, mul_nonneg he0 (show (0 : ℝ) ≤ B by
          positivity)]
      linarith
    refine ⟨?_, ?_, he1⟩
    · calc (1 + e) ^ N ≤ 1 + 2 * (N * e) :=
            one_add_pow_le_one_add_two_mul N he0 he1 (by linarith)
        _ ≤ 1 + δ / 9 := by linarith
    · rw [le_div_iff₀ (by positivity)]
      exact h840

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
  obtain ⟨C₁, hC₁, hr⟩ := QCohU.exists_rounds_le (p := 1 / 210) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, hn⟩ := exists_level_le hb
  set C₃ : ℝ := 20 * C₁ + 64 with hC₃
  have hlC : 0 ≤ Real.log (16 + C₃) := Real.log_nonneg (by linarith)
  set c : ℝ := 2 * Real.log (16 + C₃) + 5 with hc
  refine ⟨1728 * 2 ^ 29 + 3 * C₂ * c ^ 21 * C₃ ^ 2, by positivity, fun k m δ hδ => ?_⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set T : ℝ := k + 2 * m with hT
  have hT0 : 0 ≤ T := by positivity
  set Y : ℝ := 2 + T / δ with hY
  have hY2 : 2 ≤ Y := le_add_of_nonneg_right (by positivity)
  set y := Real.log Y with hy
  have hl2 := Real.log_two_gt_d9
  have hy2 : Real.log 2 ≤ y := Real.log_le_log two_pos hY2
  have hyh : 1 / 2 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hy4 : 1 ≤ 16 * y ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hyh 4
    norm_num at this
    linarith
  have hQ : ∀ K : ℝ, quadBound K 29 (k + 2 * m) δ = K * T ^ 2 * y ^ 29 := by
    intro K
    unfold quadBound
    push_cast
    rfl
  have hL : ∀ r n : ℕ, (((468 * fillJ) ^ n * (3 * locB r k m ^ 2) : ℕ) : ℝ) =
      ((468 * fillJ : ℕ) : ℝ) ^ n * (3 * (locB r k m : ℝ) ^ 2) := by
    intro r n
    push_cast
    rfl
  have hK0 : 0 ≤ 1728 * 2 ^ 29 * T ^ 2 * y ^ 29 := by positivity
  rcases le_or_gt δ 1 with hδ1 | hδ1
  · obtain ⟨r, hkr, h15⟩ := hr k m hδ
    rw [show (105 : ℝ) * (1 / 210) = 1 / 2 by norm_num] at hkr
    have hB : (locB r k m : ℝ) ≤ C₃ * y ^ 4 * T := by
      have e : (locB r k m : ℝ) = 20 * 15 ^ r * k + 4 * k + 2 * m := by
        unfold locB
        push_cast
        ring
      have h1 : 20 * (15 : ℝ) ^ r * k ≤ 20 * C₁ * y ^ 4 * T := by
        have := mul_le_mul h15 (show (k : ℝ) ≤ T by linarith) hk (by positivity)
        linarith
      have h2 : 4 * (k : ℝ) + 2 * m ≤ 64 * y ^ 4 * T := by nlinarith
      rw [e, hC₃]
      linarith
    have hB0 : (0 : ℝ) ≤ locB r k m := Nat.cast_nonneg _
    obtain ⟨n, hn1, hn2⟩ := hn (locB r k m) hδ hδ1
    refine ⟨r, n, ?_, fun _ => ⟨?_, hn2⟩⟩
    · have hZ : 2 + (locB r k m : ℝ) / δ ≤ (16 + C₃) * y ^ 4 * Y := by
        have h1 : (locB r k m : ℝ) / δ ≤ C₃ * y ^ 4 * (T / δ) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right hB hδ.le
        have h2 : C₃ * y ^ 4 * (T / δ) ≤ C₃ * y ^ 4 * Y :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (by positivity)
        nlinarith
      have hZ0 : 0 < 2 + (locB r k m : ℝ) / δ := by positivity
      have hlogZ : Real.log (2 + (locB r k m : ℝ) / δ) ≤ c * y := by
        have hly := Real.log_le_sub_one_of_pos hy0
        calc _ ≤ Real.log ((16 + C₃) * y ^ 4 * Y) := Real.log_le_log hZ0 hZ
          _ = Real.log (16 + C₃) + 4 * Real.log y + y := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast
            ring
          _ ≤ c * y := by nlinarith [mul_le_mul_of_nonneg_left hyh hlC]
      have hlZ0 : 0 ≤ Real.log (2 + (locB r k m : ℝ) / δ) :=
        Real.log_nonneg (le_add_of_le_of_nonneg one_le_two (by positivity))
      have h21 : Real.log (2 + (locB r k m : ℝ) / δ) ^ 21 ≤ (c * y) ^ 21 :=
        pow_le_pow_left₀ hlZ0 hlogZ 21
      have hsq : (locB r k m : ℝ) ^ 2 ≤ (C₃ * y ^ 4 * T) ^ 2 := pow_le_pow_left₀ hB0 hB 2
      rw [hL, hQ]
      calc ((468 * fillJ : ℕ) : ℝ) ^ n * (3 * (locB r k m : ℝ) ^ 2)
          ≤ C₂ * (c * y) ^ 21 * (3 * (C₃ * y ^ 4 * T) ^ 2) :=
            mul_le_mul (hn1.trans (mul_le_mul_of_nonneg_left h21 hC₂))
              (by linarith) (by positivity) (by positivity)
        _ = 3 * C₂ * c ^ 21 * C₃ ^ 2 * T ^ 2 * y ^ 29 := by ring
        _ ≤ (1728 * 2 ^ 29 + 3 * C₂ * c ^ 21 * C₃ ^ 2) * T ^ 2 * y ^ 29 := by
          rw [add_mul, add_mul]
          linarith
    · intro k' hk'
      set h : ℝ := (1 / 2) ^ 2 ^ r with hh
      have hh0 : 0 ≤ h := by positivity
      have hh1 : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hk'k : (k' : ℝ) ≤ k := by exact_mod_cast hk'
      have hkh : (k' : ℝ) * h ≤ δ / 16 := by
        have h1 : (k' : ℝ) * h ≤ k * h := mul_le_mul_of_nonneg_right hk'k hh0
        nlinarith
      calc (1 + h / 210) ^ k' ≤ 1 + 2 * (k' * (h / 210)) :=
            one_add_pow_le_one_add_two_mul k' (by positivity) (by linarith) (by
              rw [← mul_div_assoc]
              linarith)
        _ ≤ 1 + δ / 9 := by
          rw [← mul_div_assoc]
          linarith
  · refine ⟨0, 0, ?_, fun h => absurd h (not_le.mpr hδ1)⟩
    have hB : (locB 0 k m : ℝ) ≤ 24 * T := by
      unfold locB
      push_cast
      linarith
    have hsq : (locB 0 k m : ℝ) ^ 2 ≤ (24 * T) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hB 2
    have hy29 : 1 ≤ 2 ^ 29 * y ^ 29 := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    rw [hL, hQ, pow_zero, one_mul]
    have h1 : 0 ≤ 3 * C₂ * c ^ 21 * C₃ ^ 2 * T ^ 2 * y ^ 29 := by positivity
    calc 3 * (locB 0 k m : ℝ) ^ 2 ≤ 1728 * T ^ 2 * 1 := by linarith
      _ ≤ 1728 * T ^ 2 * (2 ^ 29 * y ^ 29) :=
        mul_le_mul_of_nonneg_left hy29 (by positivity)
      _ = 1728 * 2 ^ 29 * T ^ 2 * y ^ 29 := by ring
      _ ≤ (1728 * 2 ^ 29 + 3 * C₂ * c ^ 21 * C₃ ^ 2) * T ^ 2 * y ^ 29 := by
        rw [add_mul, add_mul]
        linarith

/-- **The quadratic size bound of a compiled circuit**: if a circuit of `n` gates on `m` qubits
is replaced by a word of `N ≤ K₂ n log (2 + n / (ε / 2)) ^ 4` gates, a size bound
`K₁ T'² log (2 + T' / (ε / 2)) ^ 29` in the number `T' = N + 2 m` of locations of the word is a
bound `K T² log (2 + T / ε) ^ 37` in the number `T = n + 2 m` of locations of the circuit. -/
theorem quadBound_comp {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N m : ℕ) {ε : ℝ}, 0 < ε →
      (N : ℝ) ≤ FProg.polyBound K₂ 4 n (ε / 2) →
      quadBound K₁ 29 (N + 2 * m) (ε / 2) ≤ quadBound K 37 (n + 2 * m) ε := by
  set c : ℝ := 5 + 2 * Real.log (32 * (K₂ + 1)) with hc
  have hlc : 0 ≤ Real.log (32 * (K₂ + 1)) := Real.log_nonneg (by linarith)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨K₁ * (16 * (K₂ + 1)) ^ 2 * c ^ 29, by positivity, ?_⟩
  intro n N m ε hε hN
  unfold FProg.polyBound at hN
  unfold quadBound
  push_cast at hN ⊢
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
  have h4 : Real.log (2 + (N + 2 * m) / (ε / 2)) ^ 29 ≤ (c * Λ) ^ 29 :=
    pow_le_pow_left₀ hL0 h3 29
  have hNm0 : (0 : ℝ) ≤ N + 2 * m := by positivity
  calc K₁ * ((N : ℝ) + 2 * m) ^ 2 * Real.log (2 + (N + 2 * m) / (ε / 2)) ^ 29
      ≤ K₁ * (16 * (K₂ + 1) * T * Λ ^ 4) ^ 2 * (c * Λ) ^ 29 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNm0 hNm 2) h₁) h4
          (pow_nonneg hL0 29) (by positivity)
    _ = _ := by ring

end QHam
