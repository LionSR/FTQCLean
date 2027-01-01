/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.MagicDistill
import FTQCLean.FT.Universal.Program.PlainComp
import FTQCLean.FT.Universal.Schedule.Polylog

/-!
# The choice of the rounds and the level for a tower of routed circuits

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026), Theorem 10.4 with
the constants of a tower with gates between neighbours (Sections 15.2.2 and 15.2.3, L14262–14355).
Let a level multiply the size by `F ≤ 2 ^ a`, let `C` be the constant of the level reduction, and
let an injection of a magic state have the rate `J p`. This file chooses the number `r` of rounds of
distillation and the level `l` for a rate `p` with `C p ≤ 1 / 2`.

## Main statements

* `FProg.exists_rounds`: the rounds of distillation.
* `FProg.exists_rl_powBound`: the rounds and the level, for a level `0` whose size is linear in the
  size of the word.
* `FProg.exists_level_polyBound`: the level alone, for a level `0` of a given size.
* `FProg.exists_polyBound_div`: the size bound at a fraction of the error.
-/

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC QHam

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

/-- **The rounds of distillation**: for `105 J p ≤ 1 / 149` and `V ≥ k + 1` there is `r` with magic
states of error `ε / 2` and `15 ^ r ≤ 240 log (2 + V / ε) ^ 4`. -/
theorem exists_rounds {J p ε : ℝ} {k V : ℕ} (hq0 : 0 < 105 * (J * p))
    (hq : 105 * (J * p) ≤ 1 / 149) (hε : 0 < ε) (h1 : ε < 1) (hkV : k + 1 ≤ V) :
    ∃ r : ℕ, √(k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r)) +
        k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r) / 2 ≤ ε / 2 ∧
      (15 : ℝ) ^ r ≤ 240 * Real.log (2 + V / ε) ^ 4 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hT : (k : ℝ) + 1 ≤ V := by exact_mod_cast hkV
  have hTε : (V : ℝ) ≤ V / ε := le_div_self (by linarith) hε h1.le
  set Λ := Real.log (2 + V / ε) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlq := log_le_neg_five hq0 hq
  have hJ0 : 0 < J * p := by linarith
  obtain ⟨r, hr1, hr2⟩ := exists_pow_two_pow_le_pow (a := 4) (x := 2 * Λ) hq0 (by linarith)
    (by positivity : 0 < ε ^ 2 / 16 / (k + 1)) (by norm_num : (1 : ℝ) ≤ 15) (by norm_num)
    (by linarith) (by
      have hεi : Real.log ε⁻¹ ≤ Λ := by
        refine Real.log_le_log (by positivity) ?_
        have : ε⁻¹ ≤ V / ε := by
          rw [div_eq_mul_inv]
          exact le_mul_of_one_le_left (by positivity) (by linarith)
        linarith
      have hk1 : Real.log (k + 1) ≤ Λ := Real.log_le_log (by positivity) (by linarith)
      have h16 : Real.log 16 ≤ 3 * Λ := by
        have h := Real.log_le_log (by norm_num) (show (16 : ℝ) ≤ (2 + V / ε) ^ 3 by
          calc (16 : ℝ) ≤ 3 ^ 3 := by norm_num
            _ ≤ _ := by gcongr; linarith)
        rw [Real.log_pow] at h
        push_cast at h
        exact h
      have hnum : -(10 * Λ) ≤ Real.log (ε ^ 2 / 16 / (k + 1)) := by
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_div (by positivity) (by norm_num), Real.log_pow]
        rw [Real.log_inv] at hεi
        push_cast
        linarith
      rw [div_le_iff_of_neg (by linarith)]
      nlinarith)
  refine ⟨r, sqrt_add_half_le hε h1.le ?_, hr2.trans (le_of_eq (by ring))⟩
  have hle : (105 : ℝ) ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r ≤ (105 * (J * p)) ^ 2 ^ r := by
    rw [mul_pow 105]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 105) (Nat.sub_le _ _)) (by positivity)
  calc (k : ℝ) * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r) ≤ k * (ε ^ 2 / 16 / (k + 1)) :=
        mul_le_mul_of_nonneg_left (hle.trans hr1) hk
    _ ≤ (k + 1) * (ε ^ 2 / 16 / (k + 1)) := by gcongr; linarith
    _ = ε ^ 2 / 16 := by field_simp

/-- **The choice of the rounds and of the level for a level `0` linear in the size**: there is a
constant `K` such that, for every rate `p` with `C p ≤ 1 / 2`, all `V ≥ k + 1` and `ε > 0`, there
are `r` and `l` such that a level `0` of `X = B (15 ^ r) ^ e V` locations has, when `ε < 1`, the
error `X ^ 2 (C p) ^ (2 ^ l) / C` of the levels and that of the magic states together at most `ε`,
and `F ^ l X` is at most `K V log (2 + V / ε) ^ (a + 4 e)`. -/
theorem exists_rl_powBound {C J B F : ℝ} {a e : ℕ} (hJ : 0 < J) (hC : 1 ≤ C) (hB : 1 ≤ B)
    (hF1 : 1 ≤ F) (hCJ : 149 * (105 * J) ≤ 2 * C) (hF : F ≤ 2 ^ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → C * p ≤ 1 / 2 → ∀ (k V : ℕ), k + 1 ≤ V →
      ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
        (ε < 1 → (B * (15 ^ r) ^ e * V) ^ 2 * (1 / C * (C * p) ^ 2 ^ l) +
          (√(k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r)) +
            k * (105 ^ (2 ^ r - 1) * (J * p) ^ 2 ^ r) / 2) ≤ ε) ∧
        F ^ l * (B * (15 ^ r) ^ e * V) ≤ polyBound K (a + 4 * e) V ε := by
  have hl2 := Real.log_two_gt_d9
  set M : ℝ := Real.log (2 * (B * 240 ^ e) ^ 2) with hM
  have hBe : 1 ≤ B * 240 ^ e := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by norm_num))
  have hM0 : 0 ≤ M := Real.log_nonneg (by nlinarith)
  set D : ℝ := M + 8 * e + 2 with hD
  have hD2 : 2 ≤ D := by
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    linarith
  refine ⟨F * (2 * D) ^ a * (B * 240 ^ e) * 2 ^ (a + 4 * e), by positivity, ?_⟩
  intro p hp0 hp k V hkV ε hε
  have hV2 : (k : ℝ) + 1 ≤ V := by exact_mod_cast hkV
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hV0 : (0 : ℝ) < V := by linarith
  unfold polyBound
  set Λ := Real.log (2 + V / ε) with hΛ
  have hVε : 0 ≤ (V : ℝ) / ε := by positivity
  have hΛ2 : Real.log 2 ≤ Λ := Real.log_le_log (by norm_num) (by linarith)
  have hΛ0 : 0 < Λ := by linarith
  have hbase : F ^ 0 * (B * (15 ^ 0) ^ e * V) ≤
      F * (2 * D) ^ a * (B * 240 ^ e) * 2 ^ (a + 4 * e) * V * Λ ^ (a + 4 * e) := by
    have hΛA : 1 ≤ (2 * Λ) ^ (a + 4 * e) := one_le_pow₀ (by linarith)
    have h1 : 1 ≤ F * (2 * D) ^ a := one_le_mul_of_one_le_of_one_le hF1 (one_le_pow₀ (by linarith))
    have h2 : (1 : ℝ) ≤ 240 ^ e := one_le_pow₀ (by norm_num)
    calc F ^ 0 * (B * (15 ^ 0) ^ e * V) = 1 * (B * 1 * V) * 1 := by simp
      _ ≤ (F * (2 * D) ^ a) * (B * 240 ^ e * V) * (2 * Λ) ^ (a + 4 * e) := by gcongr
      _ = _ := by rw [mul_pow 2 Λ]; ring
  rcases le_or_gt 1 ε with h1 | h1
  · exact ⟨0, 0, fun h => absurd h1 (not_le.mpr h), hbase⟩
  rcases hp0.eq_or_lt with rfl | hp0
  · refine ⟨0, 0, fun _ => ?_, hbase⟩
    simp only [mul_zero, pow_zero, pow_one, Real.sqrt_zero, zero_div, add_zero]
    exact hε.le
  have hVε' : (V : ℝ) ≤ V / ε := le_div_self hV0.le hε h1.le
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  obtain ⟨r, hr1, hr2⟩ := exists_rounds (by positivity : 0 < 105 * (J * p))
    (by nlinarith) hε h1 hkV
  set X := B * (15 ^ r) ^ e * V with hX
  set Y := B * 240 ^ e * Λ ^ (4 * e) * V with hY
  have hY0 : 0 < Y := by positivity
  have hXY : X ≤ Y := by
    calc X ≤ B * (240 * Λ ^ 4) ^ e * V := by rw [hX]; gcongr
      _ = Y := by rw [hY, mul_pow, ← pow_mul]; ring
  have hc0 : 0 < C * p := by positivity
  have hx1 : 1 ≤ 2 * D * Λ := by nlinarith
  obtain ⟨l, hl1, hl2'⟩ := exists_pow_two_pow_le_pow hc0 (by linarith)
    (by positivity : 0 < C * ε / (2 * Y ^ 2)) hF1 hF hx1 (by
      have hden : Real.log (C * p) ≤ -Real.log 2 := by
        rw [← Real.log_inv]
        exact Real.log_le_log hc0 (by linarith)
      have hq : 2 * Y ^ 2 / (C * ε) ≤
          2 * (B * 240 ^ e) ^ 2 * Λ ^ (8 * e) * (2 + V / ε) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hTd : (V : ℝ) ^ 2 ≤ ε * (2 + V / ε) ^ 2 := by
          have he : (V : ℝ) ^ 2 = ε ^ 2 * (V / ε) ^ 2 := by
            rw [← mul_pow, mul_div_cancel₀ _ hε.ne']
          rw [he]
          have h2 : ε ^ 2 ≤ ε := by nlinarith
          gcongr
          linarith
        calc 2 * Y ^ 2 = 2 * (B * 240 ^ e) ^ 2 * Λ ^ (8 * e) * V ^ 2 := by
              rw [hY]
              ring
          _ ≤ 2 * (B * 240 ^ e) ^ 2 * Λ ^ (8 * e) * (ε * (2 + V / ε) ^ 2) := by gcongr
          _ ≤ 2 * (B * 240 ^ e) ^ 2 * Λ ^ (8 * e) * (ε * (2 + V / ε) ^ 2) * C :=
            le_mul_of_one_le_right (by positivity) hC
          _ = _ := by ring
      have hlog : Real.log (2 * Y ^ 2 / (C * ε)) ≤ D * Λ := by
        calc _ ≤ Real.log (2 * (B * 240 ^ e) ^ 2 * Λ ^ (8 * e) * (2 + V / ε) ^ 2) :=
              Real.log_le_log (by positivity) hq
          _ = M + 8 * e * Real.log Λ + 2 * Λ := by
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
            push_cast
            rfl
          _ ≤ M * Λ + 8 * e * Λ + 2 * Λ := by
            have h3 : Real.log Λ ≤ Λ := (Real.log_le_sub_one_of_pos hΛ0).trans (by linarith)
            have h4 : M ≤ M * Λ := le_mul_of_one_le_right hM0 hΛ1
            gcongr
          _ = _ := by rw [hD]; ring
      have hnum : -(D * Λ) ≤ Real.log (C * ε / (2 * Y ^ 2)) := by
        rw [← inv_div, Real.log_inv]
        linarith
      rw [div_le_iff_of_neg (by linarith)]
      have hDΛ : 0 < D * Λ := by positivity
      nlinarith)
  refine ⟨r, l, fun _ => ?_, ?_⟩
  · have h : X ^ 2 * (1 / C * (C * p) ^ 2 ^ l) ≤ ε / 2 := by
      calc X ^ 2 * (1 / C * (C * p) ^ 2 ^ l) ≤ Y ^ 2 * (1 / C * (C * ε / (2 * Y ^ 2))) := by
            gcongr
        _ = ε / 2 := by field_simp
    linarith
  · calc F ^ l * X ≤ F * (2 * D * Λ) ^ a * Y := by gcongr
      _ = F * (2 * D) ^ a * (B * 240 ^ e) * 1 * V * Λ ^ (a + 4 * e) := by
          rw [hY, mul_pow (2 * D) Λ, pow_add]
          ring
      _ ≤ F * (2 * D) ^ a * (B * 240 ^ e) * 2 ^ (a + 4 * e) * V * Λ ^ (a + 4 * e) := by
          have h2 : (1 : ℝ) ≤ 2 ^ (a + 4 * e) := one_le_pow₀ one_le_two
          gcongr

/-- **The choice of the level for one rate**: there is a constant `K` such that, for every rate `p`
with `C p ≤ 1 / 2`, every size `X ≤ B V` of the level `0` and every `0 < ε ≤ 1`, there is a level
`L` from which on the rates `(C p) ^ (2 ^ l) / C` of all `X` locations of the level `0` sum to at
most `ε`, and `F ^ L X` is at most `K V log (2 + V / ε) ^ a`. -/
theorem exists_level_polyBound {C B F : ℝ} {a : ℕ} (hC : 1 ≤ C) (hB : 1 ≤ B) (hF1 : 1 ≤ F)
    (hF : F ≤ 2 ^ a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → C * p ≤ 1 / 2 → ∀ {V : ℕ}, 1 ≤ V → ∀ {X : ℝ}, 0 ≤ X →
      X ≤ B * V → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ L : ℕ,
        (∀ l ≥ L, X * (1 / C * (C * p) ^ 2 ^ l) ≤ ε) ∧ F ^ L * X ≤ polyBound K a V ε := by
  have hB0 : 0 ≤ Real.log B := Real.log_nonneg hB
  refine ⟨F * (2 * (Real.log B + 1)) ^ a * B, by positivity, ?_⟩
  intro p hp0 hp V hV X hX0 hX ε hε hε1
  have hT1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have hT0 : (0 : ℝ) < V := by linarith
  have hTε : (V : ℝ) ≤ V / ε := le_div_self hT0.le hε hε1
  unfold polyBound
  set Λ := Real.log (2 + V / ε) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hx1 : 1 ≤ 2 * (Real.log B + 1) * Λ := by nlinarith
  obtain ⟨L, h1, h2⟩ : ∃ L : ℕ, X * (1 / C * (C * p) ^ 2 ^ L) ≤ ε ∧
      F ^ L ≤ F * (2 * (Real.log B + 1) * Λ) ^ a := by
    rcases hp0.eq_or_lt with rfl | hp0
    · refine ⟨0, by simpa using hε.le, ?_⟩
      rw [pow_zero]
      exact one_le_mul_of_one_le_of_one_le hF1 (one_le_pow₀ hx1)
    have hq0 : 0 < C * p := by positivity
    obtain ⟨L, h1, h2⟩ := exists_pow_two_pow_le_pow hq0 (by linarith)
      (by positivity : 0 < C * ε / (B * V)) hF1 hF hx1 (by
        have hl2 := Real.log_two_gt_d9
        have hden : Real.log (C * p) ≤ -Real.log 2 := by
          rw [← Real.log_inv]
          exact Real.log_le_log hq0 (by linarith)
        have hq : B * V / (C * ε) ≤ B * (2 + V / ε) := by
          rw [div_le_iff₀ (by positivity)]
          have hVd : (V : ℝ) ≤ ε * (2 + V / ε) := by
            rw [mul_add, mul_div_cancel₀ _ hε.ne']
            linarith
          calc B * V ≤ B * (ε * (2 + V / ε)) := by gcongr
            _ ≤ B * (ε * (2 + V / ε)) * C := le_mul_of_one_le_right (by positivity) hC
            _ = _ := by ring
        have hnum : -((Real.log B + 1) * Λ) ≤ Real.log (C * ε / (B * V)) := by
          rw [← inv_div, Real.log_inv, neg_le_neg_iff]
          refine (Real.log_le_log (by positivity) hq).trans ?_
          rw [Real.log_mul (by positivity) (by positivity)]
          nlinarith
        rw [div_le_iff_of_neg (by linarith)]
        have hdΛ : 0 < (Real.log B + 1) * Λ := by positivity
        nlinarith)
    refine ⟨L, ?_, h2⟩
    calc X * (1 / C * (C * p) ^ 2 ^ L) ≤ B * V * (1 / C * (C * ε / (B * V))) := by gcongr
      _ = ε := by field_simp
  refine ⟨L, fun l hl => ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hX0).trans h1
    exact pow_le_pow_of_le_one (by positivity) (by linarith) (Nat.pow_le_pow_right two_pos hl)
  · calc F ^ L * X ≤ F * (2 * (Real.log B + 1) * Λ) ^ a * (B * V) := by gcongr
      _ = _ := by rw [mul_pow]; ring

/-- **The size bound at a fixed fraction of the error.** -/
theorem exists_polyBound_div {C c : ℝ} (hC : 0 ≤ C) (hc : 1 ≤ c) (A : ℕ) : ∃ C' : ℝ, 0 ≤ C' ∧
    ∀ (T : ℕ) {ε : ℝ}, 0 < ε → polyBound C A T (ε / c) ≤ polyBound C' A T ε := by
  have h2 := Real.log_pos one_lt_two
  have h3 := Real.log_nonneg hc
  refine ⟨C * (1 + Real.log c / Real.log 2) ^ A, by positivity, fun T {ε} hε => ?_⟩
  have ht : 0 ≤ (T : ℝ) / ε := by positivity
  have h4 : Real.log (2 + T / (ε / c)) ≤
      (1 + Real.log c / Real.log 2) * Real.log (2 + T / ε) := by
    rw [show (T : ℝ) / (ε / c) = c * (T / ε) by field_simp]
    have h5 : Real.log (2 + c * (T / ε)) ≤ Real.log c + Real.log (2 + T / ε) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have h6 : Real.log c ≤ Real.log c / Real.log 2 * Real.log (2 + T / ε) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h2]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) h3
    linarith
  have h0 : 0 ≤ Real.log (2 + T / (ε / c)) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ (T : ℝ) / (ε / c) := by positivity
    linarith
  unfold polyBound
  calc C * T * Real.log (2 + T / (ε / c)) ^ A
      ≤ C * T * ((1 + Real.log c / Real.log 2) * Real.log (2 + T / ε)) ^ A := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- `(1 + y) ^ M (1 + Y) ^ k - 1 ≤ 2 δ` if `M y + k Y ≤ δ ≤ 1`. -/
theorem one_add_pow_mul_sub_one_le {y Y δ : ℝ} (hy : 0 ≤ y) (hY : 0 ≤ Y) {M k : ℕ}
    (h : M * y + k * Y ≤ δ) (hδ : δ ≤ 1) : (1 + y) ^ M * (1 + Y) ^ k - 1 ≤ 2 * δ := by
  have h0 : 0 ≤ M * y + k * Y := by positivity
  have h1 : (1 + y) ^ M ≤ Real.exp (M * y) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp y]) M
  have h2 : (1 + Y) ^ k ≤ Real.exp (k * Y) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp Y]) k
  have h3 := (abs_le.1 (Real.abs_exp_sub_one_le (abs_le.2 ⟨by linarith, h.trans hδ⟩))).2
  rw [abs_of_nonneg h0] at h3
  have h4 : (1 + y) ^ M * (1 + Y) ^ k ≤ Real.exp (M * y + k * Y) := by
    rw [Real.exp_add]
    exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
  linarith

/-- **The amplitude of the magic states** at the rate `J p`, bounded by their failure probability at
twice the rate. -/
theorem mul_malCost_le (r k : ℕ) {J p : ℝ} (hJ : 0 ≤ J * p) (h : 210 * (J * p) ≤ 1) :
    k * malCost r (J * p) ≤ k * (105 ^ (2 ^ r - 1) * (2 * J * p) ^ 2 ^ r) / 2 := by
  have h1 : (105 : ℝ) ^ (2 ^ r - 1) * (2 * J * p) ^ 2 ^ r = (210 * (J * p)) ^ 2 ^ r / 105 := by
    rw [show 210 * (J * p) = 105 * (2 * J * p) by ring, mul_pow 105,
      ← Nat.sub_add_cancel (Nat.one_le_two_pow (n := r)), pow_succ (105 : ℝ)]
    simp only [Nat.sub_add_cancel (Nat.one_le_two_pow (n := r))]
    field_simp
  rw [h1]
  calc k * malCost r (J * p) ≤ k * ((210 * (J * p)) ^ 2 ^ r / 210) :=
        mul_le_mul_of_nonneg_left (malCost_le r hJ h) k.cast_nonneg
    _ = _ := by ring

end FProg

end MemTower

end HilbertMB
