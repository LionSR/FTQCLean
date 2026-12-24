/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.PlainComp
import FTQCLean.FT.Universal.Polylog

/-!
# The choice of the rounds and the level for a tower of routed circuits

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 10.4 with
the constants of a tower with gates between neighbours (Sections 15.2.2 and 15.2.3, L14262–14355).
For a word of `k` gates on `m` qubits, `r` rounds of distillation and `l` levels, the program has at
most `U = locU r k m` locations. If the level `0` costs `B U ^ d` locations, a level multiplies the
size by `F`, the constant of the level reduction is `C`, and an injection has the rate `J p`, then
the error is at most `errRouted C J B p d r l k m` and the size at most `F ^ l · B U ^ d`. This file
chooses `r` and `l`.

## Main definitions

* `FProg.errRouted`, `FProg.routedBound`: the error bound, and the size bound
  `K T ^ d log (2 + T / ε) ^ a`.

## Main statements

* `FProg.exists_rl_routedBound`: for `C p ≤ 1 / 2` there are `r` and `l` with error at most `ε` and
  size at most `K T ^ d log (2 + T / ε) ^ A`, `A ≥ a + 4 d`, `F ≤ 2 ^ a`.
* `FProg.exists_level_routedBound`: the choice of the level alone, for a level `0` of a given size.
* `FProg.routedBound_comp`: the size bound of a circuit compiled into a word.
-/

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC

/-- **The error bound at `r` rounds and the level `l`**, for a word of `k` gates on `m` qubits at
the rate `p`: `B U ^ d (C p) ^ (2 ^ l) / C` for the `U = locU r k m` locations of the program, all
together standing for at most `B U ^ d` locations of the level `0`, and the error `√X + X / 2` of
the distilled magic states, `X = k 105 ^ (2 ^ r - 1) (J p) ^ (2 ^ r)`. -/
noncomputable def errRouted (C J B p : ℝ) (d r l k m : ℕ) : ℝ :=
  B * (locU r k m : ℝ) ^ d * (1 / C * (C * p) ^ 2 ^ l) +
    (√(k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r)) + k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r) / 2)

/-- **The size bound**: `K T ^ d log (2 + T / ε) ^ a`. -/
noncomputable def routedBound (K : ℝ) (d a T : ℕ) (ε : ℝ) : ℝ :=
  K * (T : ℝ) ^ d * Real.log (2 + T / ε) ^ a

/-- **The number of squarings that brings `q` below `δ`**, and the size it costs: if
`log δ / log q ≤ x` and `F ≤ 2 ^ a`, there is `r` with `q ^ (2 ^ r) ≤ δ` and `F ^ r ≤ F x ^ a`. -/
theorem exists_pow_two_pow_le_pow {q δ F x : ℝ} {a : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 < δ)
    (hF1 : 1 ≤ F) (hF : F ≤ 2 ^ a) (hx1 : 1 ≤ x) (hx : Real.log δ / Real.log q ≤ x) :
    ∃ r : ℕ, q ^ 2 ^ r ≤ δ ∧ F ^ r ≤ F * x ^ a := by
  obtain ⟨r, h1, h2⟩ := DRec.exists_pow_two_pow_le hq0 hq1 hδ hF1
  refine ⟨r, h1, h2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))⟩
  have hlog : Real.logb 2 F ≤ a := by
    rwa [Real.logb_le_iff_le_rpow one_lt_two (by linarith), Real.rpow_natCast]
  calc _ ≤ max 1 (Real.log δ / Real.log q) ^ (a : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hlog
    _ = max 1 (Real.log δ / Real.log q) ^ a := Real.rpow_natCast _ _
    _ ≤ x ^ a := pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (max_le hx1 hx) a

/-- `log q ≤ -5` for `q ≤ 1 / 149`. -/
theorem log_le_neg_five {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 1 / 149) : Real.log q ≤ -5 := by
  rw [Real.log_le_iff_le_exp hq0, Real.exp_neg]
  have he : Real.exp 5 ≤ 149 := by
    have h := Real.exp_one_pow 5
    push_cast at h
    rw [← h]
    have := Real.exp_one_lt_d9
    have := Real.exp_pos 1
    calc Real.exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := by gcongr
      _ ≤ 149 := by norm_num
  calc q ≤ 1 / 149 := hq
    _ ≤ (Real.exp 5)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Real.exp_pos 5) he

/-- **The error of the magic states**: `√X + X / 2 ≤ ε / 2` for `X ≤ ε ^ 2 / 16` and `ε ≤ 1`. -/
theorem sqrt_add_half_le {X ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) (hX : X ≤ ε ^ 2 / 16) :
    √X + X / 2 ≤ ε / 2 := by
  have hsq : √X ≤ ε / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    linarith [show (ε / 4) ^ 2 = ε ^ 2 / 16 by ring]
  nlinarith

/-- **The rounds of distillation**: for `105 J p ≤ 1 / 149`, `T ≥ k + 2` and `Λ = log (2 + T / ε)`,
there is `r` with magic states of error `ε / 2` and `15 ^ r ≤ 15 Λ ^ 4`. -/
theorem exists_rounds {J p ε T : ℝ} {k : ℕ} (hq0 : 0 < 105 * (J * p))
    (hq : 105 * (J * p) ≤ 1 / 149) (hε : 0 < ε) (h1 : ε < 1) (hT : (k : ℝ) + 2 ≤ T) :
    ∃ r : ℕ, √(k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r)) +
        k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r) / 2 ≤ ε / 2 ∧
      (15 : ℝ) ^ r ≤ 15 * Real.log (2 + T / ε) ^ 4 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hTε : T ≤ T / ε := le_div_self (by linarith) hε h1.le
  set Λ := Real.log (2 + T / ε) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlq := log_le_neg_five hq0 hq
  have hJ0 : 0 < J * p := by linarith
  obtain ⟨r, hr1, hr2⟩ := exists_pow_two_pow_le_pow (a := 4) hq0 (by linarith)
    (by positivity : 0 < ε ^ 2 / 16 / (k + 1)) (by norm_num : (1 : ℝ) ≤ 15) (by norm_num) hΛ1 (by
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
      have hnum : -(5 * Λ) ≤ Real.log (ε ^ 2 / 16 / (k + 1)) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by norm_num), Real.log_pow]
        rw [Real.log_inv] at hεi
        push_cast
        linarith
      rw [div_le_iff_of_neg (by linarith)]
      nlinarith)
  refine ⟨r, sqrt_add_half_le hε h1.le ?_, hr2⟩
  have hle : (105 : ℝ) ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r ≤ (105 * (J * p)) ^ 2 ^ r := by
    rw [mul_pow 105]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 105) (Nat.sub_le _ _)) (by positivity)
  calc (k : ℝ) * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r) ≤ k * (ε ^ 2 / 16 / (k + 1)) :=
        mul_le_mul_of_nonneg_left (hle.trans hr1) hk
    _ ≤ (k + 1) * (ε ^ 2 / 16 / (k + 1)) := by gcongr; linarith
    _ = ε ^ 2 / 16 := by field_simp

/-- **The levels**: for `C p ≤ 1 / 2`, `Λ = log (2 + T / ε)` and `L = 840 T Λ ^ 4`, there is `l`
with `B L ^ d (C p) ^ (2 ^ l) / C ≤ ε / 2` and `F ^ l ≤ F (8 d Λ) ^ a`. -/
theorem exists_level {C B F p ε T : ℝ} {a d : ℕ} (hC : 0 < C) (hB : 0 < B) (hF1 : 1 ≤ F)
    (hd : 1 ≤ d) (hCB : 2 * B * 840 ^ d ≤ C) (hF : F ≤ 2 ^ a) (hp0 : 0 < p) (hp : C * p ≤ 1 / 2)
    (hε : 0 < ε) (h1 : ε < 1) (hT : 1 ≤ T) :
    ∃ l : ℕ, B * (840 * T * Real.log (2 + T / ε) ^ 4) ^ d * (1 / C * (C * p) ^ 2 ^ l) ≤ ε / 2 ∧
      F ^ l ≤ F * (8 * d * Real.log (2 + T / ε)) ^ a := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hT0 : 0 < T := by linarith
  have hTε : T ≤ T / ε := le_div_self hT0.le hε h1.le
  set Λ := Real.log (2 + T / ε) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hΛ0 : 0 < Λ := by linarith
  set L := 840 * T * Λ ^ 4 with hL
  have hL0 : 0 < L := by positivity
  have hc0 : 0 < C * p := by positivity
  have hx1 : 1 ≤ 8 * d * Λ := by nlinarith
  obtain ⟨l, hl1, hl2⟩ := exists_pow_two_pow_le_pow hc0 (by linarith)
    (by positivity : 0 < C * ε / (2 * B * L ^ d)) hF1 hF hx1 (by
      have hl2 := Real.log_two_gt_d9
      have hden : Real.log (C * p) ≤ -Real.log 2 := by
        rw [← Real.log_inv]
        exact Real.log_le_log hc0 (by linarith)
      have hq : 2 * B * L ^ d / (C * ε) ≤ (2 + T / ε) ^ d * Λ ^ (4 * d) := by
        rw [div_le_iff₀ (by positivity)]
        have hTd : T ^ d ≤ ε * (2 + T / ε) ^ d := by
          have he : T ^ d = ε ^ d * (T / ε) ^ d := by rw [← mul_pow, mul_div_cancel₀ _ hε.ne']
          rw [he]
          have h2 : ε ^ d ≤ ε := pow_le_of_le_one hε.le h1.le (by omega)
          gcongr
          linarith
        calc 2 * B * L ^ d = 2 * B * 840 ^ d * (T ^ d * Λ ^ (4 * d)) := by
              rw [hL, mul_pow, mul_pow, pow_mul]
              ring
          _ ≤ C * (ε * (2 + T / ε) ^ d * Λ ^ (4 * d)) := by gcongr
          _ = _ := by ring
      have hlog : Real.log (2 * B * L ^ d / (C * ε)) ≤ 5 * d * Λ := by
        calc _ ≤ Real.log ((2 + T / ε) ^ d * Λ ^ (4 * d)) := Real.log_le_log (by positivity) hq
          _ = d * Λ + 4 * d * Real.log Λ := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
            push_cast
            rfl
          _ ≤ _ := by nlinarith [Real.log_le_sub_one_of_pos hΛ0]
      have hnum : -(5 * d * Λ) ≤ Real.log (C * ε / (2 * B * L ^ d)) := by
        rw [← inv_div, Real.log_inv]
        linarith
      rw [div_le_iff_of_neg (by linarith)]
      have hdΛ : 0 < d * Λ := by positivity
      nlinarith)
  refine ⟨l, ?_, hl2⟩
  calc B * L ^ d * (1 / C * (C * p) ^ 2 ^ l) ≤ B * L ^ d * (1 / C * (C * ε / (2 * B * L ^ d))) := by
        gcongr
    _ = ε / 2 := by field_simp

/-- **The choice of the rounds and the level**: there is a constant `K` such that, for every rate
`p` with `C p ≤ 1 / 2`, every word of `k` gates on `m ≥ 1` qubits and every `ε > 0`, there are `r`
and `l` with size bound at most `K T ^ d log (2 + T / ε) ^ A`, `T = k + 2 m`, and, when `ε < 1`,
with `errRouted` at most `ε`. -/
theorem exists_rl_routedBound {C J B F : ℝ} {a d A : ℕ} (hJ : 0 < J) (hB : 1 ≤ B) (hF1 : 1 ≤ F)
    (hd : 1 ≤ d) (hCJ : 149 * (105 * J) ≤ 2 * C) (hCB : 2 * B * 840 ^ d ≤ C) (hF : F ≤ 2 ^ a)
    (hA : a + 4 * d ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → C * p ≤ 1 / 2 → ∀ (k m : ℕ), 0 < m →
      ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
        (ε < 1 → errRouted C J B p d r l k m ≤ ε) ∧
        F ^ l * (B * (locU r k m : ℝ) ^ d) ≤ routedBound K d A (k + 2 * m) ε := by
  have hl2 := Real.log_two_gt_d9
  have hC : 0 < C := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨F * (8 * d) ^ a * (B * 840 ^ d) * 2 ^ A, by positivity, ?_⟩
  intro p hp0 hp k m hm ε hε
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold routedBound
  push_cast
  set T : ℝ := k + 2 * m with hT
  have hT0 : 0 < T := by linarith
  set Λ := Real.log (2 + T / ε) with hΛ
  have hTε : 0 ≤ T / ε := by positivity
  have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
  have hΛ0 : 0 < Λ := by linarith
  have hbase : F ^ 0 * (B * (locU 0 k m : ℝ) ^ d) ≤
      F * (8 * d) ^ a * (B * 840 ^ d) * 2 ^ A * T ^ d * Λ ^ A := by
    have hloc : (locU 0 k m : ℝ) ≤ 840 * T := by
      unfold locU
      push_cast
      linarith
    have hΛA : 1 ≤ (2 * Λ) ^ A := one_le_pow₀ (by linarith)
    have h8 : 1 ≤ F * (8 * d) ^ a :=
      one_le_mul_of_one_le_of_one_le hF1 (one_le_pow₀ (by linarith))
    calc F ^ 0 * (B * (locU 0 k m : ℝ) ^ d) = B * (locU 0 k m : ℝ) ^ d := by ring
      _ ≤ B * (840 * T) ^ d := by gcongr
      _ = 1 * (B * 840 ^ d * T ^ d) * 1 := by rw [mul_pow]; ring
      _ ≤ (F * (8 * d) ^ a) * (B * 840 ^ d * T ^ d) * (2 * Λ) ^ A := by gcongr
      _ = _ := by rw [mul_pow 2 Λ]; ring
  rcases le_or_gt 1 ε with h1 | h1
  · exact ⟨0, 0, fun h => absurd h1 (not_le.mpr h), hbase⟩
  rcases hp0.eq_or_lt with rfl | hp0
  · refine ⟨0, 0, fun _ => ?_, hbase⟩
    unfold errRouted
    simp only [mul_zero, pow_zero, pow_one, Real.sqrt_zero, zero_div, add_zero]
    exact hε.le
  have hTε' : T ≤ T / ε := le_div_self hT0.le hε h1.le
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨r, hr1, hr2⟩ := exists_rounds (k := k) (T := T) (by positivity : 0 < 105 * (J * p))
    (by nlinarith) hε h1 (by linarith)
  obtain ⟨l, hl1, hl2⟩ := exists_level hC (by linarith) hF1 hd hCB hF hp0 hp hε h1
    (by linarith : 1 ≤ T)
  have hloc : (locU r k m : ℝ) ≤ 840 * T * Λ ^ 4 := by
    unfold locU
    push_cast
    have h4 : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ1
    nlinarith [mul_le_mul_of_nonneg_left hr2 hk,
      mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ m by positivity)]
  refine ⟨r, l, fun _ => ?_, ?_⟩
  · unfold errRouted
    have h : B * (locU r k m : ℝ) ^ d * (1 / C * (C * p) ^ 2 ^ l) ≤
        B * (840 * T * Λ ^ 4) ^ d * (1 / C * (C * p) ^ 2 ^ l) := by gcongr
    linarith
  · calc F ^ l * (B * (locU r k m : ℝ) ^ d)
        ≤ F * (8 * d * Λ) ^ a * (B * (840 * T * Λ ^ 4) ^ d) := by gcongr
      _ = F * (8 * d) ^ a * (B * 840 ^ d) * 1 * T ^ d * Λ ^ (a + 4 * d) := by
          rw [mul_pow (8 * (d : ℝ)) Λ, mul_pow (840 * T), mul_pow 840 T, pow_add, pow_mul]
          ring
      _ ≤ F * (8 * d) ^ a * (B * 840 ^ d) * 2 ^ A * T ^ d * Λ ^ A := by
          have h2 : (1 : ℝ) ≤ 2 ^ A := one_le_pow₀ one_le_two
          have h3 : Λ ^ (a + 4 * d) ≤ Λ ^ A := pow_le_pow_right₀ hΛ1 hA
          gcongr

/-- **The choice of the level for one rate**: there is a constant `K` such that, for every rate `p`
with `C p ≤ 1 / 2`, every size `X ≤ B T ^ d` of the level `0` and every `0 < ε ≤ 1`, there is a
level `L` from which on the rates `(C p) ^ (2 ^ l) / C` of all `X` locations of the level `0` sum to
at most `ε`, and `F ^ L X` is at most `K T ^ d log (2 + T / ε) ^ a`. -/
theorem exists_level_routedBound {C B F : ℝ} {a d : ℕ} (hC : 1 ≤ C) (hB : 1 ≤ B) (hF1 : 1 ≤ F)
    (hd : 1 ≤ d) (hF : F ≤ 2 ^ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → C * p ≤ 1 / 2 → ∀ {T : ℕ}, 1 ≤ T → ∀ {X : ℝ}, 0 ≤ X →
      X ≤ B * T ^ d → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ L : ℕ,
        (∀ l ≥ L, X * (1 / C * (C * p) ^ 2 ^ l) ≤ ε) ∧ F ^ L * X ≤ routedBound K d a T ε := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hB0 : 0 ≤ Real.log B := Real.log_nonneg hB
  refine ⟨F * (2 * (Real.log B + d)) ^ a * B, by positivity, ?_⟩
  intro p hp0 hp T hT X hX0 hX ε hε hε1
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  have hTε : (T : ℝ) ≤ T / ε := le_div_self hT0.le hε hε1
  unfold routedBound
  set Λ := Real.log (2 + T / ε) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hx1 : 1 ≤ 2 * (Real.log B + d) * Λ := by nlinarith
  obtain ⟨L, h1, h2⟩ : ∃ L : ℕ, X * (1 / C * (C * p) ^ 2 ^ L) ≤ ε ∧
      F ^ L ≤ F * (2 * (Real.log B + d) * Λ) ^ a := by
    rcases hp0.eq_or_lt with rfl | hp0
    · refine ⟨0, by simpa using hε.le, ?_⟩
      rw [pow_zero]
      exact one_le_mul_of_one_le_of_one_le hF1 (one_le_pow₀ hx1)
    have hq0 : 0 < C * p := by positivity
    obtain ⟨L, h1, h2⟩ := exists_pow_two_pow_le_pow hq0 (by linarith)
      (by positivity : 0 < C * ε / (B * T ^ d)) hF1 hF hx1 (by
        have hl2 := Real.log_two_gt_d9
        have hden : Real.log (C * p) ≤ -Real.log 2 := by
          rw [← Real.log_inv]
          exact Real.log_le_log hq0 (by linarith)
        have hq : B * T ^ d / (C * ε) ≤ B * (2 + T / ε) ^ d := by
          rw [div_le_iff₀ (by positivity)]
          have hTd : (T : ℝ) ^ d ≤ ε * (2 + T / ε) ^ d := by
            have he : (T : ℝ) ^ d = ε ^ d * (T / ε) ^ d := by
              rw [← mul_pow, mul_div_cancel₀ _ hε.ne']
            rw [he]
            have h2 : ε ^ d ≤ ε := pow_le_of_le_one hε.le hε1 (by omega)
            gcongr
            linarith
          calc B * T ^ d ≤ B * (ε * (2 + T / ε) ^ d) := by gcongr
            _ ≤ B * (ε * (2 + T / ε) ^ d) * C := le_mul_of_one_le_right (by positivity) hC
            _ = _ := by ring
        have hnum : -((Real.log B + d) * Λ) ≤ Real.log (C * ε / (B * T ^ d)) := by
          rw [← inv_div, Real.log_inv, neg_le_neg_iff]
          refine (Real.log_le_log (by positivity) hq).trans ?_
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          nlinarith
        rw [div_le_iff_of_neg (by linarith)]
        have hdΛ : 0 < (Real.log B + d) * Λ := by positivity
        nlinarith)
    refine ⟨L, ?_, h2⟩
    calc X * (1 / C * (C * p) ^ 2 ^ L) ≤ B * T ^ d * (1 / C * (C * ε / (B * T ^ d))) := by gcongr
      _ = ε := by field_simp
  refine ⟨L, fun l hl => ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hX0).trans h1
    exact pow_le_pow_of_le_one (by positivity) (by linarith) (Nat.pow_le_pow_right two_pos hl)
  · calc F ^ L * X ≤ F * (2 * (Real.log B + d) * Λ) ^ a * (B * T ^ d) := by gcongr
      _ = _ := by rw [mul_pow]; ring

/-- **The size bound of a compiled circuit**: a bound `K₁ T' ^ d log (2 + T' / (ε / 2)) ^ A` in
`T' = N + 2 m`, for a word of `N ≤ K₂ n log (2 + n / (ε / 2)) ^ 4` gates, is a bound
`K T ^ d log (2 + T / ε) ^ (A + 4 d)` in `T = n + 2 m`. -/
theorem routedBound_comp {K₁ K₂ : ℝ} (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂) (d A : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n N m : ℕ) {ε : ℝ}, 0 < m → 0 < ε →
      (N : ℝ) ≤ polyBound K₂ 4 n (ε / 2) →
      routedBound K₁ d A (N + 2 * m) (ε / 2) ≤ routedBound K d (A + 4 * d) (n + 2 * m) ε := by
  set c : ℝ := 5 + 2 * Real.log (32 * (K₂ + 1)) with hc
  have hlc : 0 ≤ Real.log (32 * (K₂ + 1)) := Real.log_nonneg (by linarith)
  have hc0 : 0 ≤ c := by positivity
  refine ⟨K₁ * (16 * (K₂ + 1)) ^ d * c ^ A, by positivity, ?_⟩
  intro n N m ε hm hε hN
  unfold polyBound at hN
  unfold routedBound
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
  have h4 : Real.log (2 + (N + 2 * m) / (ε / 2)) ^ A ≤ (c * Λ) ^ A :=
    pow_le_pow_left₀ hL0 h3 A
  have h5 : ((N : ℝ) + 2 * m) ^ d ≤ (16 * (K₂ + 1) * T * Λ ^ 4) ^ d :=
    pow_le_pow_left₀ (by positivity) hNm d
  calc K₁ * (N + 2 * m) ^ d * Real.log (2 + (N + 2 * m) / (ε / 2)) ^ A
      ≤ K₁ * (16 * (K₂ + 1) * T * Λ ^ 4) ^ d * (c * Λ) ^ A :=
        mul_le_mul (mul_le_mul_of_nonneg_left h5 h₁) h4 (pow_nonneg hL0 A) (by positivity)
    _ = _ := by
      rw [mul_pow (16 * (K₂ + 1) * T), mul_pow (16 * (K₂ + 1)) T, mul_pow c Λ, pow_add, pow_mul]
      ring

end FProg

end MemTower

end HilbertMB
