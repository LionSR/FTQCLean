/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Exact.ZRotation
import FTQCLean.FT.Synthesis.Kloosterman.BoxGeometry
import FTQCLean.FT.Synthesis.Kloosterman.ConicCount
import FTQCLean.ForMathlib.NumberTheory.DivisorBound

/-!
# The circle method for the norm equation

This file assembles the unconditional proof of the norm-equation statement behind Gottesman's
Theorem 15.2 (i) (Gottesman L14140; see `docs/paper-gaps/thm15_2_clause_i.tex`): the circle
method with Kloosterman sums over `ℤ[√2]`, with the exponential sums bounded elementarily. The
candidate region is that of Ross–Selinger (`arXiv:1403.2975`), as in
`FTQCLean.FT.Synthesis.Exact.ZRotation`.

Fix `r = 2^j` and the exponent `k = 256 j`, so that `√2^k = r¹²⁸`, and suppose `r ε ≥ 1`. Around
a centre `w ≡ 1` modulo `2` of the candidate region of `R_z(θ)` (`exists_center`) the box
`u = w + 2 v`, `v ∈ [0, r¹²⁰)⁴`, consists of candidates, and `m = 2^k - u ū` is totally positive
with `χ(m) = 1` and norm in the window `[D₀ (1 - η), D₀ (1 + η)]`,
`D₀ = r⁵¹² ε² (1/2 - ε²/16)`, `η = 64 / r⁶` (`window_bounds`). The lower bound
`sum_divisorSum_ge` for the sum of the divisor sums `I(m)` over the box, with
`τ(n)² ≤ C r` (`card_divisors_sq_le_mul`) and the box sums `N𝔣^{3/4} E_𝔣 ≤ 10¹⁵ r⁴⁵² N𝔣`
(`rpow_mul_boxSumBound_le`), is positive once `r` exceeds a fixed threshold
(`pos_of_le_circleBound`). Some `m` then has `I(m) > 0`, hence is a relative norm `t t̄`, and
`|u|² + |t|² = 2^k` (`exists_isRzCandidate_normSq_add_eq`). Choosing `j` above
`log₂ (1/ε)` and the threshold gives `NormEquationHyp` with `k = O(log 1/ε)`
(`CliffordTExact.exists_normEquationHyp`).
-/

namespace CliffordTExact.NormSum

open Real Ideal Finset Zsqrtd ZOmega

/-- The divisor bound `τ(n)^K ≤ C n` with some constant `C > 0`. -/
theorem exists_card_divisors_pow_le (K : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → n.divisors.card ^ K ≤ C * n :=
  ⟨_, by positivity, fun _ hn => Nat.card_divisors_pow_le K hn⟩

/-- From `τ(n)⁵¹² ≤ C n`: `τ(n)² ≤ 4 C r` for `0 < n ≤ 4 r²⁵⁶`. -/
theorem card_divisors_sq_le_mul {C r n : ℕ} (hC : ∀ n : ℕ, n ≠ 0 → n.divisors.card ^ 512 ≤ C * n)
    (hn0 : n ≠ 0) (hn : n ≤ 4 * r ^ 256) : n.divisors.card ^ 2 ≤ 4 * C * r := by
  have h1 : (n.divisors.card ^ 2) ^ 256 ≤ (4 * C * r) ^ 256 := by
    calc (n.divisors.card ^ 2) ^ 256 = n.divisors.card ^ 512 := by ring
      _ ≤ C * n := hC n hn0
      _ ≤ C * (4 * r ^ 256) := Nat.mul_le_mul_left C hn
      _ = (4 * C) * r ^ 256 := by ring
      _ ≤ (4 * C) ^ 256 * r ^ 256 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
      _ = (4 * C * r) ^ 256 := (mul_pow _ _ _).symm
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h1

/-- `C rᵃ ≤ rᵇ` for `1 ≤ r`, `C ≤ r` and `a < b`. -/
theorem mul_pow_le_pow_of_le {r C : ℝ} {a b : ℕ} (hr : 1 ≤ r) (hC : C ≤ r) (hab : a < b) :
    C * r ^ a ≤ r ^ b :=
  calc C * r ^ a ≤ r * r ^ a := mul_le_mul_of_nonneg_right hC (pow_nonneg (by linarith) a)
    _ = r ^ (a + 1) := by rw [pow_succ']
    _ ≤ r ^ b := pow_le_pow_right₀ hr hab

/-- `0 ≤ 1 + log x ≤ 257 r` for `1 ≤ x ≤ 4 r²⁵⁶`. -/
theorem one_add_log_le_mul {x r : ℝ} (hr : 1 ≤ r) (hx : 1 ≤ x) (h : x ≤ 4 * r ^ 256) :
    0 ≤ 1 + Real.log x ∧ 1 + Real.log x ≤ 257 * r := by
  have h0 := Real.log_nonneg hx
  refine ⟨by linarith, ?_⟩
  have h1 : Real.log x ≤ Real.log 4 + 256 * Real.log r := by
    have e : Real.log (4 * r ^ 256) = Real.log 4 + 256 * Real.log r := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast
      ring
    exact e ▸ Real.log_le_log (by linarith) h
  have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
  have hr' := Real.log_le_sub_one_of_pos (show 0 < r by linarith)
  linarith

/-- The box sums at the scales of the circle method: `F^{3/4} · 4T(4M + T)³ ≤ 10¹⁵ r⁴⁵² F` with
`T = 12 √F (1 + log ⌈3√F⌉)`, for `1 ≤ F ≤ 4 r²⁵⁶` and `M ≤ r¹²⁰`. -/
theorem rpow_mul_boxSumBound_le {F M : ℕ} {r : ℝ} (hr : 1 ≤ r) (hF1 : 1 ≤ F)
    (hF : (F : ℝ) ≤ 4 * r ^ 256) (hM : (M : ℝ) ≤ r ^ 120) :
    (F : ℝ) ^ (3 / 4 : ℝ) * boxSumBound F M ≤ 10 ^ 15 * r ^ 452 * F := by
  have hf1 : (1 : ℝ) ≤ F := by exact_mod_cast hF1
  have hf0 : (0 : ℝ) < F := zero_lt_one.trans_le hf1
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hR : 1 ≤ r ^ 128 := one_le_pow₀ hr
  -- `√F ≤ 2 r¹²⁸`
  have hq : √(F : ℝ) ≤ 2 * r ^ 128 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc (F : ℝ) ≤ 4 * r ^ 256 := hF
      _ = (2 * r ^ 128) ^ 2 := by ring
  have hq1 : 1 ≤ √(F : ℝ) := by rw [Real.le_sqrt zero_le_one hf0.le]; linarith
  -- `1 + log ⌈3 √F⌉ ≤ 129 r`
  have hn1 : (1 : ℝ) ≤ ⌈3 * √(F : ℝ)⌉₊ := by
    have : 1 ≤ ⌈3 * √(F : ℝ)⌉₊ := Nat.ceil_pos.2 (by linarith)
    exact_mod_cast this
  have hn7 : (⌈3 * √(F : ℝ)⌉₊ : ℝ) ≤ 7 * r ^ 128 :=
    calc (⌈3 * √(F : ℝ)⌉₊ : ℝ) ≤ 3 * √(F : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ 3 * (2 * r ^ 128) + r ^ 128 := by gcongr
      _ = 7 * r ^ 128 := by ring
  rw [boxSumBound]
  generalize (⌈3 * √(F : ℝ)⌉₊ : ℝ) = n at hn1 hn7 ⊢
  have hℓ : 1 + Real.log n ≤ 129 * r := by
    have h1 : Real.log n ≤ Real.log 7 + 128 * Real.log r := by
      have e : Real.log (7 * r ^ 128) = Real.log 7 + 128 * Real.log r := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
      exact e ▸ Real.log_le_log (zero_lt_one.trans_le hn1) hn7
    have h7 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 by norm_num)
    have hr' := Real.log_le_sub_one_of_pos hr0
    linarith
  have hℓ0 : 0 ≤ 1 + Real.log n := by linarith [Real.log_nonneg hn1]
  -- `F^{3/4} √F = F · F^{1/4}` and `F^{1/4} ≤ 2 r⁶⁴`
  have hsplit : (F : ℝ) ^ (3 / 4 : ℝ) * √(F : ℝ) = F * (F : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hf0, show (3 / 4 : ℝ) + 1 / 2 = 1 + 1 / 4 by norm_num,
      Real.rpow_add hf0, Real.rpow_one]
  have hquart : (F : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * r ^ 64 := by
    have h4 : ((F : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = F := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hf0.le]
      norm_num
    refine (pow_le_pow_iff_left₀ (a := (F : ℝ) ^ (1 / 4 : ℝ)) (b := 2 * r ^ 64) (by positivity)
      (by positivity) (by norm_num : 4 ≠ 0)).1 ?_
    rw [h4]
    calc (F : ℝ) ≤ 4 * r ^ 256 := hF
      _ ≤ 16 * r ^ 256 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2 * r ^ 64) ^ 4 := by ring
  have hM' : 4 * (M : ℝ) + 12 * √(F : ℝ) * (1 + Real.log n) ≤ 3100 * r ^ 129 := by
    have hM2 : (M : ℝ) ≤ r ^ 129 := hM.trans (pow_le_pow_right₀ hr (by norm_num))
    calc 4 * (M : ℝ) + 12 * √(F : ℝ) * (1 + Real.log n)
        ≤ 4 * r ^ 129 + 12 * (2 * r ^ 128) * (129 * r) := by gcongr
      _ = 3100 * r ^ 129 := by ring
  calc (F : ℝ) ^ (3 / 4 : ℝ) * (4 * (12 * √(F : ℝ) * (1 + Real.log n)) *
        (4 * M + 12 * √(F : ℝ) * (1 + Real.log n)) ^ 3)
      = 48 * (1 + Real.log n) * ((F : ℝ) ^ (3 / 4 : ℝ) * √(F : ℝ)) *
          (4 * M + 12 * √(F : ℝ) * (1 + Real.log n)) ^ 3 := by ring
    _ = 48 * (1 + Real.log n) * (F * (F : ℝ) ^ (1 / 4 : ℝ)) *
          (4 * M + 12 * √(F : ℝ) * (1 + Real.log n)) ^ 3 := by rw [hsplit]
    _ ≤ 48 * (129 * r) * (F * (2 * r ^ 64)) * (3100 * r ^ 129) ^ 3 := by gcongr
    _ = (48 * 129 * 2 * 3100 ^ 3) * (r ^ 452 * F) := by ring
    _ ≤ 10 ^ 15 * (r ^ 452 * F) := by gcongr; norm_num
    _ = 10 ^ 15 * r ^ 452 * F := by ring

/-- The window of norms at scale `r ≥ 128` and `r ε ≥ 1`: with `η = 64 / r⁶`,
`D₋ = r⁵¹² ε² (1/2 - ε²/16)(1 - η)`, `D₊ = r⁵¹² ε² (1/2 - ε²/16)(1 + η)`, `Y = ⌊√D₋⌋` and
`Y₊ = ⌊D₊ / Y⌋ + 1`, one has `η ≤ 1/2`, `Y ≥ r²⁵⁵/6`, `Y₊ ≤ 4 r²⁵⁶`, a relative window
`(Y₊ + 1 - Y)/Y ≤ 1072 / r⁶`, and `Y² ≤ D < Y Y₊` on `[D₋, D₊]`. -/
theorem window_bounds {r ε η : ℝ} {Y Yhi : ℕ} (hr : 128 ≤ r) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hrε : 1 ≤ r * ε) (hη : η = 64 / r ^ 6)
    (hY : Y = ⌊√((r ^ 128) ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) * (1 - η))⌋₊)
    (hYhi : Yhi = ⌊(r ^ 128) ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) * (1 + η) / Y⌋₊ + 1) :
    η ≤ 1 / 2 ∧ r ^ 255 / 6 ≤ Y ∧ (Yhi : ℝ) ≤ 4 * r ^ 256 ∧ Y ≤ Yhi ∧
      ((Yhi + 1 - Y : ℕ) : ℝ) / Y ≤ 1072 / r ^ 6 ∧
      ∀ D : ℝ, (r ^ 128) ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) * (1 - η) ≤ D →
        D ≤ (r ^ 128) ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) * (1 + η) →
          (Y * Y : ℝ) ≤ D ∧ D < Y * Yhi := by
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  have hZ : (128 : ℝ) ≤ r ^ 6 := hr.trans (le_self_pow₀ hr1 (by norm_num))
  have hXZ : r ^ 6 ≤ r ^ 255 := pow_le_pow_right₀ hr1 (by norm_num)
  rw [show (r ^ 128) ^ 4 = (r ^ 255) ^ 2 * r ^ 2 by ring] at hY hYhi ⊢
  rw [show r ^ 256 = r ^ 255 * r by ring]
  generalize r ^ 255 = X at *
  generalize r ^ 6 = Z at *
  subst hη
  have hZ0 : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
  have hX : 128 ≤ X := hZ.trans hXZ
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hη2 : 64 / Z ≤ 1 / 2 := by rw [div_le_iff₀ hZ0]; linarith
  have hη0 : 0 ≤ 64 / Z := by positivity
  generalize hη : 64 / Z = η at *
  -- the size of the window
  have hε4 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have hq : 1 ≤ (r * ε) ^ 2 := one_le_pow₀ hrε
  have hw : 7 / 16 ≤ 1 / 2 - ε ^ 2 / 16 := by linarith
  have hD0lo : 7 / 16 * X ^ 2 ≤ X ^ 2 * r ^ 2 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) := by
    have e : X ^ 2 * r ^ 2 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) =
        X ^ 2 * ((r * ε) ^ 2 * (1 / 2 - ε ^ 2 / 16)) := by ring
    rw [e]
    have : 7 / 16 ≤ (r * ε) ^ 2 * (1 / 2 - ε ^ 2 / 16) := by nlinarith
    nlinarith
  have hD0hi : X ^ 2 * r ^ 2 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) ≤ X ^ 2 * r ^ 2 / 8 := by
    have h1 : ε ^ 2 * (1 / 2 - ε ^ 2 / 16) ≤ 1 / 8 := by nlinarith
    have e : X ^ 2 * r ^ 2 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) =
        X ^ 2 * r ^ 2 * (ε ^ 2 * (1 / 2 - ε ^ 2 / 16)) := by ring
    rw [e]
    have : 0 ≤ X ^ 2 * r ^ 2 := by positivity
    nlinarith
  generalize hD0 : X ^ 2 * r ^ 2 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) = D0 at *
  have hD0pos : 0 ≤ D0 := le_trans (by positivity) hD0lo
  have hlo : X ^ 2 / 5 ≤ D0 * (1 - η) := by nlinarith
  have hhi : D0 * (1 + η) ≤ X ^ 2 * r ^ 2 / 4 := by nlinarith
  have hle : D0 * (1 - η) ≤ D0 * (1 + η) := by nlinarith
  have h3 : D0 * (1 + η) ≤ 3 * (D0 * (1 - η)) := by nlinarith
  have hwin' : 4 * (D0 * (1 + η) - D0 * (1 - η)) / (D0 * (1 - η)) ≤ 1024 / Z := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hlo) hZ0]
    have e : 4 * (D0 * (1 + η) - D0 * (1 - η)) * Z = 512 * D0 := by
      rw [← hη]
      field_simp
      ring
    rw [e]
    nlinarith
  generalize hDlo : D0 * (1 - η) = Dlo at *
  generalize hDhi : D0 * (1 + η) = Dhi at *
  have hDlo0 : 0 ≤ Dlo := le_trans (by positivity) hlo
  have hsq : X / 3 ≤ √Dlo := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsqhi : √Dlo ≤ X * r / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h2 : 2 ≤ √Dlo := le_trans (by linarith) hsq
  obtain ⟨hY1, hYY, hYs, -, hYhis, hint, hwin⟩ := window_nat h2 hle hY hYhi
  have hY1' : (1 : ℝ) ≤ Y := by exact_mod_cast hY1
  refine ⟨hη2, by linarith, ?_, hYY, ?_, hint⟩
  · -- `Yhi ≤ Dhi / Y + 1 ≤ 6 √Dlo + 1`
    have hsq2 : √Dlo ^ 2 = Dlo := Real.sq_sqrt hDlo0
    have h6 : Dhi / Y ≤ 6 * √Dlo := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hXr : 1 ≤ X * r := le_trans (by linarith) (le_mul_of_one_le_right hX0.le hr1)
    linarith
  · refine hwin.trans ?_
    have h2 : 16 / √Dlo ≤ 48 / Z := by
      rw [div_le_div_iff₀ (by linarith) hZ0]
      nlinarith
    have e : (1072 : ℝ) / Z = 1024 / Z + 48 / Z := by ring
    rw [e]
    linarith

/-- The lower bound of `sum_divisorSum_ge` at the scales of the circle method is positive once
`r ≥ 10¹⁶ · 257⁴ · T₀⁵`, where `T = T₀ r` bounds the squared divisor counts. -/
theorem pos_of_le_circleBound {r CT : ℝ} {Y Yhi : ℕ} (hCT : 1 ≤ CT)
    (hr : 10 ^ 16 * 257 ^ 4 * CT ^ 5 ≤ r)
    (hY : r ^ 255 / 6 ≤ Y) (hYhi : (Yhi : ℝ) ≤ 4 * r ^ 256) (hYY : Y ≤ Yhi)
    (hwin : ((Yhi + 1 - Y : ℕ) : ℝ) / Y ≤ 1072 / r ^ 6) {s : ℝ}
    (hs : (r ^ 120) ^ 4 * (7 / 16 - 40 * (1 + Real.log Y) ^ 2 / Real.sqrt Y -
        (CT * r) ^ 2 * (Yhi + 1 - Y : ℕ) / Y) -
      3 * ((CT * r) ^ 5 * (10 ^ 15 * r ^ 452) * (1 + Real.log Yhi) ^ 4) ≤ s) : 0 < s := by
  have hK1 : (1 : ℝ) ≤ CT ^ 5 := one_le_pow₀ hCT
  have hKC : (10 ^ 16 * 257 ^ 4 : ℝ) ≤ 10 ^ 16 * 257 ^ 4 * CT ^ 5 :=
    le_mul_of_one_le_right (by norm_num) hK1
  have hr1 : 1 ≤ r := (le_trans (by norm_num) hKC).trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hr6 : (6 : ℝ) ≤ r := (le_trans (by norm_num) hKC).trans hr
  have hY1 : (1 : ℝ) ≤ Y := by
    refine le_trans ?_ hY
    rw [le_div_iff₀ (by norm_num), one_mul]
    exact hr6.trans (le_self_pow₀ hr1 (by norm_num))
  have hYY' : (Y : ℝ) ≤ Yhi := by exact_mod_cast hYY
  have hYhi1 : (1 : ℝ) ≤ Yhi := hY1.trans hYY'
  have hlY := one_add_log_le_mul hr1 hY1 (hYY'.trans hYhi)
  have hlYhi := one_add_log_le_mul hr1 hYhi1 hYhi
  -- `√Y ≥ r¹²⁷/3`
  have hsqrt : r ^ 127 / 3 ≤ Real.sqrt Y := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : r ^ 254 ≤ r ^ 254 * r := le_mul_of_one_le_right (by positivity) hr1
    calc (r ^ 127 / 3) ^ 2 = r ^ 254 / 9 := by ring
      _ ≤ r ^ 254 * r / 9 := div_le_div_of_nonneg_right h1 (by norm_num)
      _ ≤ r ^ 254 * r / 6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
      _ = r ^ 255 / 6 := by ring
      _ ≤ Y := hY
  have hsq0 : 0 < Real.sqrt Y := Real.sqrt_pos.2 (zero_lt_one.trans_le hY1)
  -- the logarithmic term
  have hL1 : 40 * (1 + Real.log Y) ^ 2 / Real.sqrt Y ≤ 1 / 16 := by
    rw [div_le_iff₀ hsq0]
    have h2 : (1920 * 257 ^ 2) * r ^ 2 ≤ r ^ 127 :=
      mul_pow_le_pow_of_le hr1 ((le_trans (by norm_num) hKC).trans hr) (by norm_num)
    calc 40 * (1 + Real.log Y) ^ 2 ≤ 40 * (257 * r) ^ 2 := by
          gcongr
          exact hlY.2
      _ = (1920 * 257 ^ 2) * r ^ 2 / 48 := by ring
      _ ≤ r ^ 127 / 48 := div_le_div_of_nonneg_right h2 (by norm_num)
      _ = r ^ 127 / 3 / 16 := by ring
      _ ≤ Real.sqrt Y / 16 := div_le_div_of_nonneg_right hsqrt (by norm_num)
      _ = 1 / 16 * Real.sqrt Y := by ring
  -- the window term
  have hW : (CT * r) ^ 2 * (Yhi + 1 - Y : ℕ) / Y ≤ 1 / 16 := by
    rw [mul_div_assoc]
    have hCT2 : 17152 * CT ^ 2 ≤ r := by
      have : CT ^ 2 ≤ CT ^ 5 := pow_le_pow_right₀ hCT (by norm_num)
      refine le_trans ?_ hr
      calc 17152 * CT ^ 2 ≤ 17152 * CT ^ 5 := by gcongr
        _ ≤ 10 ^ 16 * 257 ^ 4 * CT ^ 5 :=
          mul_le_mul_of_nonneg_right (by norm_num) (zero_le_one.trans hK1)
    have h2 : (17152 * CT ^ 2) * r ^ 2 ≤ r ^ 6 := mul_pow_le_pow_of_le hr1 hCT2 (by norm_num)
    calc (CT * r) ^ 2 * (((Yhi + 1 - Y : ℕ) : ℝ) / Y) ≤ (CT * r) ^ 2 * (1072 / r ^ 6) := by
          gcongr
      _ = (17152 * CT ^ 2) * r ^ 2 / r ^ 6 / 16 := by ring
      _ ≤ r ^ 6 / r ^ 6 / 16 := by gcongr
      _ = 1 / 16 := by rw [div_self (by positivity)]
  -- main term against error term
  have herr : 3 * ((CT * r) ^ 5 * (10 ^ 15 * r ^ 452) * (1 + Real.log Yhi) ^ 4) ≤
      3 / 10 * ((10 ^ 16 * 257 ^ 4 * CT ^ 5) * r ^ 461) := by
    calc 3 * ((CT * r) ^ 5 * (10 ^ 15 * r ^ 452) * (1 + Real.log Yhi) ^ 4)
        ≤ 3 * ((CT * r) ^ 5 * (10 ^ 15 * r ^ 452) * (257 * r) ^ 4) := by
          gcongr
          exact hlYhi.2
      _ = 3 / 10 * ((10 ^ 16 * 257 ^ 4 * CT ^ 5) * r ^ 461) := by ring
  have h : (10 ^ 16 * 257 ^ 4 * CT ^ 5) * r ^ 461 ≤ r ^ 480 :=
    mul_pow_le_pow_of_le (a := 461) (b := 480) hr1 hr (by norm_num)
  have hP : 1 ≤ r ^ 461 := one_le_pow₀ hr1
  have hA : 0 ≤ r ^ 480 := by positivity
  have hsum : 40 * (1 + Real.log Y) ^ 2 / Real.sqrt Y +
      (CT * r) ^ 2 * ((Yhi + 1 - Y : ℕ) : ℝ) / Y ≤ 1 / 8 := by
    linarith only [hL1, hW]
  rw [show (r ^ 120) ^ 4 = r ^ 480 by ring] at hs
  generalize 40 * (1 + Real.log Y) ^ 2 / Real.sqrt Y = L at hsum hs
  generalize (CT * r) ^ 2 * ((Yhi + 1 - Y : ℕ) : ℝ) / Y = W at hsum hs
  generalize 3 * ((CT * r) ^ 5 * (10 ^ 15 * r ^ 452) * (1 + Real.log Yhi) ^ 4) = E at herr hs
  generalize r ^ 480 = A at h hA hs
  generalize r ^ 461 = P at h hP herr
  generalize 10 ^ 16 * 257 ^ 4 * CT ^ 5 = K at h herr hKC
  have h1 := mul_le_mul_of_nonneg_left hsum hA
  have hKP : 0 < K * P := mul_pos (by linarith only [hKC]) (by linarith only [hP])
  linarith only [h1, h, herr, hKP, hs]

/-- **The norm equation at the exponents `k = 256 j`**: past a fixed threshold `R ≤ 2^j`, every
`0 < ε ≤ 1/2` with `2^j ε ≥ 1` and every unit `c` have a candidate `u` for `c` within `ε` at
exponent `k` and `t ∈ ℤ[ω]` with `|u|² + |t|² = 2^k`. -/
theorem exists_isRzCandidate_normSq_add_eq :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ c : ℂ, ‖c‖ = 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ j : ℕ,
      R ≤ 2 ^ j → 1 ≤ 2 ^ j * ε → ∃ u t : ZOmega,
        GridProblem.IsRzCandidate c ε (256 * j) u ∧ normSq u + normSq t = 2 ^ (256 * j) := by
  obtain ⟨C, hC0, hC⟩ := exists_card_divisors_pow_le 512
  have hCT : (1 : ℝ) ≤ 4 * C := by
    have : (1 : ℝ) ≤ C := by exact_mod_cast hC0
    linarith
  have hK : (1 : ℝ) ≤ 10 ^ 16 * 257 ^ 4 * (4 * C) ^ 5 :=
    (one_le_pow₀ hCT).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine ⟨10 ^ 16 * 257 ^ 4 * (4 * C) ^ 5, hK, ?_⟩
  intro c hc ε hε0 hε j hR hrε
  have hr1 : (1 : ℝ) ≤ 2 ^ j := hK.trans hR
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h
      rw [pow_zero, one_mul] at hrε
      linarith
    · exact h
  -- the scales: `r = 2^j`, `√2^k = r¹²⁸`, the box `[0, r¹²⁰)⁴`
  have hS : Real.sqrt 2 ^ (256 * j) = ((2 : ℝ) ^ j) ^ 128 := by
    rw [show 256 * j = 2 * (j * 128) by ring, pow_mul, Real.sq_sqrt zero_le_two, pow_mul]
  have hr128 : (128 : ℝ) ≤ 2 ^ j := by
    refine le_trans ?_ hR
    calc (128 : ℝ) ≤ 10 ^ 16 * 257 ^ 4 * 1 := by norm_num
      _ ≤ 10 ^ 16 * 257 ^ 4 * (4 * C) ^ 5 := by gcongr; exact one_le_pow₀ hCT
  set M : ℕ := (2 ^ j) ^ 120 with hM
  have hMr : (M : ℝ) = ((2 : ℝ) ^ j) ^ 120 := by rw [hM]; push_cast; rfl
  set B := Fintype.piFinset fun _ : Fin 4 => range M with hB
  have hBcard : (B.card : ℝ) = (((2 : ℝ) ^ j) ^ 120) ^ 4 := by
    rw [hB, Fintype.card_piFinset, prod_const, card_range, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [hMr]
  -- the centre of the box and the points of the box
  obtain ⟨w, hwa, hwb, hwc, hwd, hw1, hw2⟩ := exists_center (GridProblem.rzCenter c ε (256 * j))
  set P : (Fin 4 → ℕ) → ℤ√2 × ℤ√2 := fun t => (fst w, snd w) + boxLin 2 (boxVec t) with hP
  have hPu : ∀ t, pnorm sqrtd (P t) = relNorm (w + ofZsqrtd 2 * boxVec t) := fun t => by
    rw [relNorm_eq_pnorm, fst_snd_box]
  -- the window of norms
  obtain ⟨hη2, hYlo, hYhi, hYY, hwin, hint⟩ := window_bounds (r := 2 ^ j) (η := 64 / (2 ^ j) ^ 6)
    hr128 hε0 hε hrε rfl rfl rfl
  set Y := ⌊√((((2 : ℝ) ^ j) ^ 128) ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) *
    (1 - 64 / ((2 : ℝ) ^ j) ^ 6))⌋₊ with hY
  set Yhi := ⌊(((2 : ℝ) ^ j) ^ 128) ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) *
    (1 + 64 / ((2 : ℝ) ^ j) ^ 6) / Y⌋₊ + 1 with hYhi'
  -- every point of the box is a candidate with a norm in the window
  have hρη : 8 * (8 * (M : ℝ)) ≤ 64 / ((2 : ℝ) ^ j) ^ 6 * Real.sqrt 2 ^ (256 * j) * ε ^ 2 := by
    rw [hS, hMr]
    have e : 64 / ((2 : ℝ) ^ j) ^ 6 * ((2 : ℝ) ^ j) ^ 128 * ε ^ 2 =
        64 * ((2 : ℝ) ^ j) ^ 120 * ((2 : ℝ) ^ j * ε) ^ 2 := by
      field_simp
    rw [e]
    calc 8 * (8 * ((2 : ℝ) ^ j) ^ 120) = 64 * ((2 : ℝ) ^ j) ^ 120 * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ hrε) (by positivity)
  have hbox : ∀ t ∈ B, GridProblem.IsRzCandidate c ε (256 * j) (w + ofZsqrtd 2 * boxVec t) ∧
      0 < ((2 : ℤ√2) ^ (256 * j) - relNorm (w + ofZsqrtd 2 * boxVec t)).re ∧
      0 < ((2 : ℤ√2) ^ (256 * j) - relNorm (w + ofZsqrtd 2 * boxVec t)).norm ∧
      (((2 : ℝ) ^ j) ^ 128) ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) * (1 - 64 / ((2 : ℝ) ^ j) ^ 6) ≤
        (((2 : ℤ√2) ^ (256 * j) - relNorm (w + ofZsqrtd 2 * boxVec t)).norm : ℝ) ∧
      (((2 : ℤ√2) ^ (256 * j) - relNorm (w + ofZsqrtd 2 * boxVec t)).norm : ℝ) ≤
        (((2 : ℝ) ^ j) ^ 128) ^ 4 * ε ^ 2 * (1 / 2 - ε ^ 2 / 16) *
          (1 + 64 / ((2 : ℝ) ^ j) ^ 6) := fun t ht => by
    obtain ⟨h1, h2⟩ := norm_toC_box_le ht
    rw [← hS]
    refine window_of_norm_sub_le hc hε0 hε hη2 (by positivity) hρη ?_ ?_
    · have := norm_sub_le_norm_sub_add_norm_sub (toC (w + ofZsqrtd 2 * boxVec t)) (toC w)
        (GridProblem.rzCenter c ε (256 * j))
      linarith
    · have := norm_add_le (toC (bul (w + ofZsqrtd 2 * boxVec t)) - toC (bul w)) (toC (bul w))
      rw [sub_add_cancel] at this
      linarith
  -- the hypotheses of the lower bound for the sum of divisor sums
  have hY1 : 1 ≤ Y := by
    have h : (1 : ℝ) ≤ Y := by
      refine le_trans ?_ hYlo
      rw [le_div_iff₀ (by norm_num), one_mul]
      exact le_trans (by linarith) (le_self_pow₀ hr1 (by norm_num))
    exact_mod_cast h
  have hm : ∀ y ∈ B, chi (span {(2 : ℤ√2) ^ (256 * j) - pnorm sqrtd (P y)}) = 1 ∧
      Y * Y ≤ absNorm (span {(2 : ℤ√2) ^ (256 * j) - pnorm sqrtd (P y)}) ∧
      absNorm (span {(2 : ℤ√2) ^ (256 * j) - pnorm sqrtd (P y)}) ≤ Y * Yhi := by
    intro y hy
    rw [hPu]
    obtain ⟨-, -, hn, hlo, hhi⟩ := hbox y hy
    obtain ⟨hD1, hD2⟩ := hint _ hlo hhi
    obtain ⟨ha, hb, hc', hd⟩ := odd_box hwa hwb hwc hwd y
    obtain ⟨ho, he⟩ := relNorm_odd ha hb hc' hd
    generalize relNorm (w + ofZsqrtd 2 * boxVec y) = v at hn hD1 hD2 ho he ⊢
    have hN : ((absNorm (span {(2 : ℤ√2) ^ (256 * j) - v}) : ℕ) : ℝ) =
        (((2 : ℤ√2) ^ (256 * j) - v).norm : ℝ) := by
      rw [absNorm_span_singleton_two, Nat.cast_natAbs, Int.cast_abs, abs_of_pos]
      exact_mod_cast hn
    refine ⟨chi_span_eq_one hn ?_ ?_, ?_, ?_⟩
    · rw [Zsqrtd.re_sub, (re_two_pow _).1]
      exact (Int.even_pow.2 ⟨even_two, by omega⟩).sub_odd ho
    · rw [Zsqrtd.im_sub, (re_two_pow _).2, zero_sub]
      exact he.neg
    · have h : ((Y * Y : ℕ) : ℝ) ≤ (absNorm (span {(2 : ℤ√2) ^ (256 * j) - v}) : ℝ) := by
        rw [hN]
        push_cast
        exact hD1
      exact_mod_cast h
    · have h : (absNorm (span {(2 : ℤ√2) ^ (256 * j) - v}) : ℝ) ≤ ((Y * Yhi : ℕ) : ℝ) := by
        rw [hN]
        push_cast
        exact hD2.le
      exact_mod_cast h
  have hT : ∀ n ∈ Icc 1 Yhi, ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ 4 * C * (2 : ℝ) ^ j := by
    intro n hn
    rw [mem_Icc] at hn
    have hn' : n ≤ 4 * (2 ^ j) ^ 256 := by
      have : (n : ℝ) ≤ 4 * ((2 : ℝ) ^ j) ^ 256 := (Nat.cast_le.2 hn.2).trans hYhi
      exact_mod_cast this
    have := card_divisors_sq_le_mul hC (by omega) hn'
    exact_mod_cast this
  have hΛ : ∀ 𝔣 ∈ idealsLE Yhi, absNorm 𝔣 % 2 = 1 →
      (absNorm 𝔣 : ℝ) ^ (3 / 4 : ℝ) * boxCharSum 𝔣 B P ≤
        10 ^ 15 * ((2 : ℝ) ^ j) ^ 452 * absNorm 𝔣 := by
    intro 𝔣 h𝔣 hodd
    rw [mem_idealsLE] at h𝔣
    have hg : span {(2 : ℤ√2)} ⊔ 𝔣 = ⊤ := by
      have := sup_span_two_pow_eq_top h𝔣.1 hodd 1
      rwa [pow_one, sup_comm] at this
    have h1 := boxCharSum_le h𝔣.1 hg (fst w, snd w) M
    have hF : (absNorm 𝔣 : ℝ) ≤ 4 * ((2 : ℝ) ^ j) ^ 256 := (Nat.cast_le.2 h𝔣.2).trans hYhi
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    exact rpow_mul_boxSumBound_le hr1 (absNorm_pos h𝔣.1) hF hMr.le
  have hsum := sum_divisorSum_ge (B := B) (P := P) hY1 le_rfl hYY hT hΛ
    (fun 𝔡 h𝔡 hodd => sup_span_two_pow_eq_top h𝔡 hodd (256 * j)) hm
  rw [hBcard] at hsum
  have h0 : 0 < ∑ y ∈ B, (divisorSum (span {(2 : ℤ√2) ^ (256 * j) - pnorm sqrtd (P y)}) : ℝ) := by
    clear_value Y Yhi
    generalize (2 : ℝ) ^ j = r at hR hYlo hYhi hwin hsum
    exact pos_of_le_circleBound hCT hR hYlo hYhi hYY hwin hsum
  -- some point of the box has a positive divisor sum
  obtain ⟨y, hy, hpos⟩ : ∃ y, y ∈ B ∧
      0 < (divisorSum (span {(2 : ℤ√2) ^ (256 * j) - pnorm sqrtd (P y)}) : ℝ) := by
    by_contra hne
    push Not at hne
    exact (h0.trans_le (sum_nonpos hne)).false
  rw [hPu] at hpos
  obtain ⟨hcand, hre, hn, -, -⟩ := hbox y hy
  obtain ⟨t, ht⟩ := exists_relNorm_eq_of_divisorSum_pos hre hn (by exact_mod_cast hpos)
  refine ⟨_, t, hcand, ?_⟩
  rw [relNorm_eq_iff] at ht
  rw [ht, map_sub, ofZsqrtd_relNorm, map_pow, map_ofNat, add_sub_cancel]

end CliffordTExact.NormSum

namespace CliffordTExact

open NormSum

/-- **The norm equation is solvable at logarithmic exponent** (Gottesman L14140, Theorem 15.2
(i)): there are constants `A, B` such that for every angle `θ` and `0 < ε ≤ 1/2` some exponent
`k ≤ A log (1/ε) + B` carries a candidate `u` for `R_z(θ)` within `ε` with `2^k - |u|²` a norm
`|t|²` from `ℤ[ω]`. The exponent is `k = 256 j` for the least admissible `j` above
`log₂ (1/ε)` and a fixed threshold (`exists_isRzCandidate_normSq_add_eq`). -/
theorem exists_normEquationHyp : ∃ A B : ℝ, NormEquationHyp A B := by
  obtain ⟨R, -, hR⟩ := exists_isRzCandidate_normSq_add_eq
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
  refine ⟨256 / Real.log 2, 256 * (J + 1), fun θ ε hε hε2 => ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  have hx0 : 0 ≤ Real.log (1 / ε) / Real.log 2 := by positivity
  have h2x : (2 : ℝ) ^ (Real.log (1 / ε) / Real.log 2) = 1 / ε := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_div_cancel₀ _ hl2.ne',
      Real.exp_log (by positivity)]
  have hmono : (2 : ℝ) ^ (Real.log (1 / ε) / Real.log 2) ≤
      (2 : ℝ) ^ ((⌈Real.log (1 / ε) / Real.log 2⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [Real.rpow_natCast, h2x, div_le_iff₀ hε] at hmono
  have hRj : R ≤ 2 ^ (J + ⌈Real.log (1 / ε) / Real.log 2⌉₊) :=
    hJ.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  have hεj : 1 ≤ 2 ^ (J + ⌈Real.log (1 / ε) / Real.log 2⌉₊) * ε := by
    rw [pow_add, mul_assoc]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hmono
  obtain ⟨u, t, hu, ht⟩ := hR (rzPhase θ) (norm_rzPhase θ) ε hε hε2 _ hRj hεj
  refine ⟨_, ?_, u, t, hu, ht⟩
  have hc := Nat.ceil_lt_add_one hx0
  have e : 256 / Real.log 2 * Real.log (1 / ε) = 256 * (Real.log (1 / ε) / Real.log 2) := by
    ring
  push_cast
  rw [e]
  linarith

end CliffordTExact
