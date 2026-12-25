/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.QHBParity
import FTQCLean.Quantum.Code.QHBStep1

/-!
# The quantum Hamming bound, crude route: the step `s → s + 2` at `n = 6t − 1` (Stage 4)

`QHBStage4.E_two_le`: at `n = 6t − 1`, `E(s + 2) ≤ κ(s) E(s)` for `4 ≤ s ≤ 2t − 2`, with the
explicit factor `QHBStage4.kappa`
`κ = 4(t − b)/R' · (1 + 1/(12t)) · (1 + q + 2u) · (1 − t/N)² · (2 + y)/(2 − y) / fac(s + 1)⁴`,
where `b = ⌈s/2⌉`, `R = 3(n − s − t + 1)`, `R' = R − 6`, `N = n − s`, `q = (t − b)/R`, `y = 6b/R'`
and `u ≥ 0` is any number with `u² ≥ q + 1/(s + 1)²`. Ingredients: the parity step of
`QHBParity`, `(1 + a)^b ≤ (2 + ab)/(2 − ab)` (`pow_le_pade`, a rational substitute for `exp`),
`w_t(N − 2) ≤ (1 − t/N)² w_t(N)` (`w_two_le`), `c(R − 6) ≤ (1 + 1/(12t)) c(R)` (`c_ratio`) and
`Λ(s + 2) = Λ(s) fac(s) fac(s + 1)` (`Λ_two`).
-/

open Finset

namespace QHBStage4

open QHBStage2 QHBCrude QHBStep1

/-- A rational substitute for `exp`: `(1 + a)^b ≤ (2 + ab)/(2 − ab)` for `a ≥ 0`, `ab < 2`. -/
theorem pow_le_pade (a : ℝ) (ha : 0 ≤ a) (b : ℕ) (h : a * b < 2) :
    (1 + a) ^ b ≤ (2 + a * b) / (2 - a * b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    push_cast at h ⊢
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have h' : a * b < 2 := by nlinarith
    have hd : 0 < 2 - a * b := by linarith
    have hd' : 0 < 2 - a * (b + 1) := by linarith
    rw [pow_succ, le_div_iff₀ hd']
    have ih' := ih h'
    rw [le_div_iff₀ hd] at ih'
    -- `(1 + a)(2 + ab)(2 − a(b+1)) ≤ (2 + a(b+1))(2 − ab)`
    have key : (1 + a) * (2 + a * b) * (2 - a * (b + 1)) ≤ (2 + a * (b + 1)) * (2 - a * b) := by
      nlinarith [mul_nonneg ha (mul_nonneg ha hb), mul_nonneg ha (sq_nonneg (a * b)),
        mul_nonneg (mul_nonneg ha ha) (by positivity : (0 : ℝ) ≤ 2 + a * b)]
    have hpos : 0 ≤ (1 + a) * (2 - a * (b + 1)) := mul_nonneg (by linarith) hd'.le
    calc (1 + a) ^ b * (1 + a) * (2 - a * (b + 1))
        = ((1 + a) ^ b * (2 - a * b)) * ((1 + a) * (2 - a * (b + 1))) / (2 - a * b) := by
          field_simp
      _ ≤ (2 + a * b) * ((1 + a) * (2 - a * (b + 1))) / (2 - a * b) := by
          gcongr
      _ = (1 + a) * (2 + a * b) * (2 - a * (b + 1)) / (2 - a * b) := by ring
      _ ≤ (2 + a * (b + 1)) * (2 - a * b) / (2 - a * b) := by gcongr
      _ = 2 + a * (b + 1) := by field_simp

/-- `w_t(m) ≤ (1 − t/(m + 2))² w_t(m + 2)` for `t ≤ m`. -/
theorem w_two_le (m t : ℕ) (h : t ≤ m) :
    w m t ≤ (1 - t / ((m + 2 : ℕ) : ℝ)) ^ 2 * w (m + 2) t := by
  have e1 := w_succ_mul m t
  have e2 := w_succ_mul (m + 1) t
  have c1 : ((m + 1 - t : ℕ) : ℝ) = (m : ℝ) + 1 - t := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((m + 1 + 1 - t : ℕ) : ℝ) = (m : ℝ) + 2 - t := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c1] at e1
  rw [c2] at e2
  push_cast at e1 e2 ⊢
  have hW := w_nonneg (m + 1 + 1) t
  have hm : (t : ℝ) ≤ m := by exact_mod_cast h
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hD : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 2) ^ 2 := by positivity
  rw [show (m + 2 : ℕ) = m + 1 + 1 from rfl, one_sub_div (by positivity : ((m : ℝ) + 2) ≠ 0),
    div_pow]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have key : w m t * (((m : ℝ) + 1) * ((m : ℝ) + 2)) =
      w (m + 1 + 1) t * (((m : ℝ) + 2 - t) * ((m : ℝ) + 1 - t)) := by
    linear_combination (-(((m : ℝ) + 2)) * e1 - ((m : ℝ) + 1 - t) * e2)
  nlinarith [mul_nonneg (mul_nonneg hW (by linarith : (0 : ℝ) ≤ (m : ℝ) + 2 - t)) ht]

/-- `c(R − 6) ≤ (1 + 1/(12t)) c(R)` with `c(R) = R/(R − t)`, for `R ≥ 9t + 6`. -/
theorem c_ratio (t R : ℝ) (ht : 1 ≤ t) (hR : 9 * t + 6 ≤ R) :
    (R - 6) / (R - 6 - t) ≤ (1 + 1 / (12 * t)) * (R / (R - t)) := by
  have h1 : 0 < R - 6 - t := by linarith
  have h2 : 0 < R - t := by linarith
  rw [div_le_iff₀ h1, one_add_div (by positivity), div_mul_div_comm, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul (by linarith : 9 * t ≤ R) (by linarith : 8 * t ≤ R - 6 - t)
    (by linarith) (by linarith)]

/-- `Λ(s + 2) = Λ(s) fac(s) fac(s + 1)`. -/
theorem Λ_two (t n s : ℕ) (hs : 1 ≤ s) : Λ t n (s + 2) = Λ t n s * fac t n s * fac t n (s + 1) := by
  rw [Λ, show s + 2 = s + 1 + 1 by ring, prod_Ico_succ_top (by omega), prod_Ico_succ_top hs, ← Λ]

theorem fac_anti (t n σ : ℕ) (hσ : 5 * σ + 5 < 3 * n + 2) : fac t n (σ + 1) ≤ fac t n σ := by
  have h1 : (0 : ℝ) < 3 * n - 5 * (σ + 1 : ℕ) + 2 := by
    have : (0 : ℤ) < 3 * n - 5 * (σ + 1 : ℕ) + 2 := by push_cast; omega
    exact_mod_cast this
  unfold fac
  rw [sub_le_sub_iff_left]
  apply div_le_div_of_nonneg_left (by positivity) h1
  push_cast; linarith

/-- The ratio bound `κ` of `E(s + 2) ≤ κ E(s)`, with `b = ⌈s/2⌉`, `R = 3(n − s − t + 1)`,
`R' = R − 6`, `N = n − s`, `q = (t − b)/R`, `y = 6b/R'`. -/
noncomputable def kappa (t n s : ℕ) (u : ℝ) : ℝ :=
  4 * ((t - (s + 1) / 2 : ℕ) : ℝ) / (3 * ((n - s - t + 1 - 2 : ℕ) : ℝ)) * (1 + 1 / (12 * t)) *
    (1 + ((t - (s + 1) / 2 : ℕ) : ℝ) / (3 * ((n - s - t + 1 : ℕ) : ℝ)) + 2 * u) *
    (1 - t / ((n - s : ℕ) : ℝ)) ^ 2 *
    ((2 + 6 / (3 * ((n - s - t + 1 - 2 : ℕ) : ℝ)) * ((s + 1) / 2 : ℕ)) /
      (2 - 6 / (3 * ((n - s - t + 1 - 2 : ℕ) : ℝ)) * ((s + 1) / 2 : ℕ))) /
    fac t n (s + 1) ^ 4

theorem prod4_le {k a b c d A B C D : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C) (hD : d ≤ D) :
    k * a * b * c * d ≤ k * A * B * C * D := by
  have hA0 := ha.trans hA
  have hB0 := hb.trans hB
  have hC0 := hc.trans hC
  gcongr

/-- **The step `s → s + 2`**: at `n = 6t − 1`, `E(s + 2) ≤ κ E(s)` for `t ≥ 1`, `4 ≤ s`,
`s + 2 ≤ 2t`, whenever `u ≥ 0` and `q + 1/(s + 1)² ≤ u²`. -/
theorem E_two_le (t n s : ℕ) (hn : n + 1 = 6 * t) (ht : 1 ≤ t) (hs : 4 ≤ s) (hs2 : s + 2 ≤ 2 * t)
    (u : ℝ) (hu : 0 ≤ u)
    (hqu : ((t - (s + 1) / 2 : ℕ) : ℝ) / (3 * ((n - s - t + 1 : ℕ) : ℝ)) +
      1 / ((s : ℝ) + 1) ^ 2 ≤ u ^ 2) :
    E t n (s + 2) ≤ kappa t n s u * E t n s := by
  rw [E_eq, E_eq]
  obtain ⟨b, hb⟩ : ∃ b, (s + 1) / 2 = b := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, n - s - t + 1 = M := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, n - s = N := ⟨_, rfl⟩
  rw [hb, hM] at hqu
  have eb : (s + 2 + 1) / 2 = b + 1 := by omega
  have eM : n - (s + 2) - t + 1 = M - 2 := by omega
  have eN : n - (s + 2) = N - 2 := by omega
  unfold kappa X5
  rw [eb, eM, eN, hb, hM, hN]
  have hM9 : 3 * t + 2 ≤ M := by omega
  have hNt : t + 2 ≤ N := by omega
  have hbt : b + 1 ≤ t := by omega
  -- real abbreviations
  set R : ℝ := 3 * (M : ℝ) with hR
  have eR' : (3 * ((M - 2 : ℕ) : ℝ)) = R - 6 := by
    rw [hR, Nat.cast_sub (by omega)]; push_cast; ring
  rw [eR']
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hR9 : 9 * (t : ℝ) + 6 ≤ R := by
    rw [hR]; have : 9 * t + 6 ≤ 3 * M := by omega
    exact_mod_cast this
  have hRt : (t : ℝ) < R - 6 := by linarith
  -- (i) the constant
  have ed : (t.descFactorial (b + 1) : ℝ) = ((t - b : ℕ) : ℝ) * t.descFactorial b := by
    rw [Nat.descFactorial_succ]; push_cast; ring
  rw [ed]
  -- (ii) the factor `c`
  have hc := c_ratio t R ht1 hR9
  -- (iii) the parity sum
  set q : ℝ := ((t - b : ℕ) : ℝ) / R with hq
  set q' : ℝ := ((t - (b + 1) : ℕ) : ℝ) / (R - 6) with hq'
  have hq0 : 0 ≤ q := by positivity
  have hq'0 : 0 ≤ q' := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have htb : ((t - b : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t b
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by linarith)]; linarith
  have hqq : q' ≤ q := by
    rw [hq, hq', div_le_div_iff₀ (by linarith) (by linarith)]
    have e : ((t - (b + 1) : ℕ) : ℝ) = ((t - b : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub hbt, Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]
    nlinarith
  have hP : P (s + 2) q' ≤ (1 + q + 2 * u) * P s q := by
    refine (P_mono (s + 2) hq'0 hqq).trans ?_
    rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, show m + m = 2 * m by ring]
      exact QHBParity.P_two_le_even m hq0 hq1 hu (by
        have : 0 ≤ 1 / ((s : ℝ) + 1) ^ 2 := by positivity
        linarith)
    · rw [hm]
      refine QHBParity.P_two_le_odd m hq0 hq1 hu ?_
      rw [hm] at hqu; push_cast at hqu ⊢; exact hqu
  -- (iv) the pairing factor
  have hw := w_two_le (N - 2) t (by omega)
  rw [show N - 2 + 2 = N by omega] at hw
  have hy : 6 / (R - 6) * (b : ℝ) < 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    have : 2 * (b : ℝ) ≤ 2 * t := by
      have : b ≤ t := by omega
      exact_mod_cast (by omega : 2 * b ≤ 2 * t)
    linarith
  have hpade := pow_le_pade (6 / (R - 6)) (div_nonneg (by norm_num) (by linarith)) b hy
  have hRR : R / (R - 6) = 1 + 6 / (R - 6) := by
    rw [one_add_div (by linarith : R - 6 ≠ 0), sub_add_cancel]
  -- the pairing factor, bounded
  have hwn : 0 ≤ w (n - 1) t := w_nonneg _ _
  have hR0 : 0 < R := by linarith
  have hRb : 0 < R ^ b := pow_pos hR0 b
  have hR6b : 0 < (R - 6) ^ b := pow_pos (by linarith) b
  have hpow : 1 / (R - 6) ^ b ≤ ((2 + 6 / (R - 6) * b) / (2 - 6 / (R - 6) * b)) / R ^ b := by
    rw [← hRR, div_pow] at hpade
    rw [le_div_iff₀ hRb]
    calc 1 / (R - 6) ^ b * R ^ b = R ^ b / (R - 6) ^ b := by ring
      _ ≤ _ := hpade
  have hX : w (N - 2) t / (w (n - 1) t * (R - 6) ^ (b + 1)) ≤
      (1 - t / (N : ℝ)) ^ 2 * ((2 + 6 / (R - 6) * b) / (2 - 6 / (R - 6) * b)) / (R - 6) *
        (w N t / (w (n - 1) t * R ^ b)) := by
    have e1 : w (N - 2) t / (w (n - 1) t * (R - 6) ^ (b + 1)) =
        w (N - 2) t * (1 / w (n - 1) t) * (1 / (R - 6)) * (1 / (R - 6) ^ b) := by
      rw [pow_succ]; field_simp
    have e2 : (1 - t / (N : ℝ)) ^ 2 * ((2 + 6 / (R - 6) * b) / (2 - 6 / (R - 6) * b)) / (R - 6) *
        (w N t / (w (n - 1) t * R ^ b)) = ((1 - t / (N : ℝ)) ^ 2 * w N t) * (1 / w (n - 1) t) *
          (1 / (R - 6)) * (((2 + 6 / (R - 6) * b) / (2 - 6 / (R - 6) * b)) / R ^ b) := by ring
    rw [e1, e2]
    have h6 : 0 ≤ 1 / (R - 6) := by have : 0 < R - 6 := by linarith
                                    positivity
    gcongr
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (w_nonneg _ _))
      (div_nonneg zero_le_one hwn)) h6
  -- the product `Λ`
  have hfac := half_le_fac t n (s + 1) ht (by omega) (by omega)
  have hfac0 : 0 < fac t n (s + 1) := lt_of_lt_of_le (by norm_num) hfac
  have hfs := fac_anti t n s (by omega)
  have hΛ0 := Λ_pos t n s ht (by omega) (by omega)
  have hI : 1 / Λ t n (s + 2) ^ 2 ≤ 1 / (Λ t n s ^ 2 * fac t n (s + 1) ^ 4) := by
    rw [Λ_two t n s (by omega)]
    apply one_div_le_one_div_of_le (by positivity)
    have : Λ t n s * fac t n (s + 1) * fac t n (s + 1) ≤ Λ t n s * fac t n s * fac t n (s + 1) := by
      gcongr
    calc Λ t n s ^ 2 * fac t n (s + 1) ^ 4 = (Λ t n s * fac t n (s + 1) * fac t n (s + 1)) ^ 2 := by
          ring
      _ ≤ (Λ t n s * fac t n s * fac t n (s + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
  -- nonnegativity
  have hX1 : 0 ≤ w n t / w (n - 1) t := div_nonneg (w_nonneg _ _) hwn
  have hc0 : 0 ≤ 3 * ((n - t + 1 : ℕ) : ℝ) / (3 * ((n - t + 1 : ℕ) : ℝ) - t) := by
    have : (t : ℝ) < 3 * ((n - t + 1 : ℕ) : ℝ) := by
      have : t < 3 * (n - t + 1) := by omega
      exact_mod_cast this
    exact div_nonneg (by positivity) (by linarith)
  have hcL : 0 ≤ (R - 6) / (R - 6 - t) := div_nonneg (by linarith) (by linarith)
  have hpL : 0 ≤ P (s + 2) q' := QHBParity.P_nonneg _ hq'0
  have hxL : 0 ≤ w (N - 2) t / (w (n - 1) t * (R - 6) ^ (b + 1)) :=
    div_nonneg (w_nonneg _ _) (mul_nonneg hwn (pow_nonneg (by linarith) _))
  have hK : (0 : ℝ) ≤ 4 * ((t - b : ℕ) : ℝ) * (2 ^ s * (t.descFactorial b : ℝ)) *
      (w n t / w (n - 1) t) * (3 * ((n - t + 1 : ℕ) : ℝ) / (3 * ((n - t + 1 : ℕ) : ℝ) - t)) :=
    by positivity
  have hmain := prod4_le hK hcL hpL hxL (by positivity : 0 ≤ 1 / Λ t n (s + 2) ^ 2) hc hP hX hI
  calc _ = 4 * ((t - b : ℕ) : ℝ) * (2 ^ s * (t.descFactorial b : ℝ)) * (w n t / w (n - 1) t) *
          (3 * ((n - t + 1 : ℕ) : ℝ) / (3 * ((n - t + 1 : ℕ) : ℝ) - t)) *
          ((R - 6) / (R - 6 - t)) * P (s + 2) q' *
          (w (N - 2) t / (w (n - 1) t * (R - 6) ^ (b + 1))) * (1 / Λ t n (s + 2) ^ 2) := by ring
    _ ≤ _ := hmain
    _ = _ := by ring

end QHBStage4
