/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.HammingBound.Parity
import FTQCLean.Quantum.Code.HammingBound.Step1

/-!
# The quantum Hamming bound, crude route: `E(s) ≤ 1` at `n = 6t − 1` for `t ≥ 60` (Stage 4)

**Main result.** `QHBStage4.E_le_one`: `QHBStage2.E t (6t − 1) s ≤ 1` for every `t ≥ 60` and
`4 ≤ s ≤ 2t`. It replaces §7 (Steps 2–3) of `docs/research/quantum-hamming/qhb_crude_route.md` by a
discrete, purely rational argument: no `log`, `exp`, `Γ` or square roots.

* **Bases.** `E_four`, `E_five`: `E(4), E(5) ≤ 1` for all `t ≥ 60`, from the crude factor bound
  `E_small` (the values are about `0.47` and `0.39`).
* **Step.** `E_step`: `E(s) ≤ 1 → E(s + 2) ≤ 1`, by `E(s + 2) ≤ κ E(s)` (`E_two_le` below) and
  `κ ≤ U(x_l, x_h, u) ≤ 1` on forty intervals `x = s/t ∈ [i/20, (i + 1)/20]` (`kappa_le_U`,
  checked exactly by `norm_num` in `table`; the largest value of `U` is about `0.968`).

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

/-! ### Interval bounds for `κ` -/

/-- The interval bound for `κ` when `t ≥ 60` and `x_l t ≤ s ≤ x_h t`. -/
noncomputable def U (xl xh u : ℝ) : ℝ :=
  4 * (1 - xl / 2) / (15 - 3 * xh - 1 / 10) * (1 + 1 / 720) *
    (1 + (1 - xl / 2) / (15 - 3 * xh) + 2 * u) * ((5 - xl) / (6 - xl)) ^ 2 *
    ((2 + 3 * (xh + 1 / 60) / (15 - 3 * xh - 1 / 10)) /
      (2 - 3 * (xh + 1 / 60) / (15 - 3 * xh - 1 / 10))) /
    (1 - 4 / (18 - 5 * xh - 1 / 10)) ^ 4

theorem prod5_le {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℝ} (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (h4 : 0 ≤ a4) (h5 : 0 ≤ a5) (e1 : a1 ≤ b1) (e2 : a2 ≤ b2) (e3 : a3 ≤ b3) (e4 : a4 ≤ b4)
    (e5 : a5 ≤ b5) : a1 * a2 * a3 * a4 * a5 ≤ b1 * b2 * b3 * b4 * b5 := by
  have := h1.trans e1; have := h2.trans e2; have := h3.trans e3; have := h4.trans e4
  gcongr

theorem f1_le {T S B xl xh : ℝ} (hT : 60 ≤ T) (hBS : S ≤ 2 * B) (hxh : xh ≤ 2)
    (hl : xl * T ≤ S) (hh : S ≤ xh * T) (hS2 : S + 2 ≤ 2 * T) (hBT : B ≤ T) :
    4 * (T - B) / (3 * (5 * T - S - 2)) ≤ 4 * (1 - xl / 2) / (15 - 3 * xh - 1 / 10) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : T - B ≤ T * (1 - xl / 2) := by linarith
  have h2 : T * (15 - 3 * xh - 1 / 10) ≤ 3 * (5 * T - S - 2) := by linarith
  have h3 : 0 ≤ T - B := by linarith
  have h4 : 0 ≤ 1 - xl / 2 := by nlinarith
  calc 4 * (T - B) * (15 - 3 * xh - 1 / 10) ≤ 4 * (T * (1 - xl / 2)) * (15 - 3 * xh - 1 / 10) := by
        gcongr; linarith
    _ = 4 * (1 - xl / 2) * (T * (15 - 3 * xh - 1 / 10)) := by ring
    _ ≤ 4 * (1 - xl / 2) * (3 * (5 * T - S - 2)) := by gcongr

theorem f3_le {T S B xl xh : ℝ} (hT : 60 ≤ T) (hBS : S ≤ 2 * B) (hxh : xh ≤ 2)
    (hl : xl * T ≤ S) (hh : S ≤ xh * T) (hS2 : S + 2 ≤ 2 * T) :
    (T - B) / (3 * (5 * T - S)) ≤ (1 - xl / 2) / (15 - 3 * xh) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : T - B ≤ T * (1 - xl / 2) := by linarith
  have h2 : T * (15 - 3 * xh) ≤ 3 * (5 * T - S) := by linarith
  have h4 : 0 ≤ 1 - xl / 2 := by nlinarith
  calc (T - B) * (15 - 3 * xh) ≤ (T * (1 - xl / 2)) * (15 - 3 * xh) := by gcongr; linarith
    _ = (1 - xl / 2) * (T * (15 - 3 * xh)) := by ring
    _ ≤ (1 - xl / 2) * (3 * (5 * T - S)) := by gcongr

theorem f4_le {T S xl : ℝ} (hT : 60 ≤ T) (hl : xl * T ≤ S) (hS2 : S + 2 ≤ 2 * T) :
    (1 - T / (6 * T - 1 - S)) ^ 2 ≤ ((5 - xl) / (6 - xl)) ^ 2 := by
  have hxl : xl ≤ 2 := by nlinarith
  have a : 0 ≤ 1 - T / (6 * T - 1 - S) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  refine pow_le_pow_left₀ a ?_ 2
  rw [one_sub_div (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem f5_le {T S B xh : ℝ} (hT : 60 ≤ T) (hBS' : 2 * B ≤ S + 1) (hB0 : 0 ≤ B)
    (hh : S ≤ xh * T) (hS2 : S + 2 ≤ 2 * T) (hxh : xh ≤ 2)
    (hy : 3 * (xh + 1 / 60) / (15 - 3 * xh - 1 / 10) < 2) :
    (2 + 6 / (3 * (5 * T - S - 2)) * B) / (2 - 6 / (3 * (5 * T - S - 2)) * B) ≤
      (2 + 3 * (xh + 1 / 60) / (15 - 3 * xh - 1 / 10)) /
        (2 - 3 * (xh + 1 / 60) / (15 - 3 * xh - 1 / 10)) := by
  have d1 : 0 < 15 - 3 * xh - 1 / 10 := by linarith
  have hz : 6 / (3 * (5 * T - S - 2)) * B ≤ 3 * (xh + 1 / 60) / (15 - 3 * xh - 1 / 10) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) d1]
    have : 6 * B ≤ 3 * (xh * T + 1) := by linarith
    have h2 : T * (15 - 3 * xh - 1 / 10) ≤ 3 * (5 * T - S - 2) := by linarith
    have h0 : 0 ≤ xh + 1 / 60 := by nlinarith
    calc 6 * B * (15 - 3 * xh - 1 / 10) ≤ 3 * (xh * T + 1) * (15 - 3 * xh - 1 / 10) := by gcongr
      _ ≤ 3 * ((xh + 1 / 60) * T) * (15 - 3 * xh - 1 / 10) := by gcongr; nlinarith
      _ = 3 * (xh + 1 / 60) * (T * (15 - 3 * xh - 1 / 10)) := by ring
      _ ≤ 3 * (xh + 1 / 60) * (3 * (5 * T - S - 2)) := by gcongr
  set z := 6 / (3 * (5 * T - S - 2)) * B
  set y := 3 * (xh + 1 / 60) / (15 - 3 * xh - 1 / 10)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linear_combination 4 * hz

theorem f6_le {T S xh : ℝ} (hT : 60 ≤ T) (hh : S ≤ xh * T) (hxh : xh ≤ 2) :
    1 - 4 / (18 - 5 * xh - 1 / 10) ≤ 1 - 4 * T / (3 * (6 * T - 1) - 5 * (S + 1) + 2) := by
  have d6 : 0 < 18 - 5 * xh - 1 / 10 := by linarith
  rw [sub_le_sub_iff_left, div_le_div_iff₀ (by nlinarith) d6]
  nlinarith

theorem kappa_le_U (t s : ℕ) (xl xh u : ℝ) (ht : 60 ≤ t) (hs : 4 ≤ s) (hs2 : s + 2 ≤ 2 * t)
    (hxh : xh ≤ 2) (hl : xl * t ≤ s) (hh : (s : ℝ) ≤ xh * t) (hu : 0 ≤ u)
    (hy : 3 * (xh + 1 / 60) / (15 - 3 * xh - 1 / 10) < 2) :
    kappa t (6 * t - 1) s u ≤ U xl xh u := by
  unfold kappa U fac
  have e1 : 6 * t - 1 - s - t + 1 - 2 = 5 * t - s - 2 := by omega
  have e2 : 6 * t - 1 - s - t + 1 = 5 * t - s := by omega
  rw [e1, e2]
  obtain ⟨b, hb⟩ : ∃ b, (s + 1) / 2 = b := ⟨_, rfl⟩
  rw [hb]
  have hbs : s ≤ 2 * b := by omega
  have hbs' : 2 * b ≤ s + 1 := by omega
  have hbt : b ≤ t := by omega
  have c1 : ((5 * t - s - 2 : ℕ) : ℝ) = 5 * (t : ℝ) - s - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((5 * t - s : ℕ) : ℝ) = 5 * (t : ℝ) - s := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have c3 : ((t - b : ℕ) : ℝ) = (t : ℝ) - b := by rw [Nat.cast_sub hbt]
  have c4 : ((6 * t - 1 - s : ℕ) : ℝ) = 6 * (t : ℝ) - 1 - s := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have c5 : ((6 * t - 1 : ℕ) : ℝ) = 6 * (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c1, c2, c3, c4, c5, show ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 by push_cast; ring]
  have hT : (60 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hS2 : (s : ℝ) + 2 ≤ 2 * (t : ℝ) := by exact_mod_cast hs2
  have hBS : (s : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast hbs
  have hBS' : 2 * (b : ℝ) ≤ (s : ℝ) + 1 := by exact_mod_cast hbs'
  have hBT : (b : ℝ) ≤ (t : ℝ) := by exact_mod_cast hbt
  have hB0 : 0 ≤ (b : ℝ) := Nat.cast_nonneg b
  have k1 := f1_le hT hBS hxh hl hh hS2 hBT
  have k3 := f3_le hT hBS hxh hl hh hS2
  have k4 := f4_le hT hl hS2
  have k5 := f5_le hT hBS' hB0 hh hS2 hxh hy
  have k6 := f6_le hT hh hxh
  have k2 : 1 + 1 / (12 * (t : ℝ)) ≤ 1 + 1 / 720 := by
    have : 1 / (12 * (t : ℝ)) ≤ 1 / 720 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hxl2 : xl ≤ 2 := by nlinarith
  have d6 : 0 < 18 - 5 * xh - 1 / 10 := by linarith
  have k6a : 0 < 1 - 4 / (18 - 5 * xh - 1 / 10) := by
    rw [sub_pos, div_lt_one d6]; linarith
  have p1 : 0 ≤ 4 * ((t : ℝ) - b) / (3 * (5 * (t : ℝ) - s - 2)) :=
    div_nonneg (by linarith) (by linarith)
  have p3' : 0 ≤ ((t : ℝ) - b) / (3 * (5 * (t : ℝ) - s)) := div_nonneg (by linarith) (by linarith)
  have p5 : 0 ≤ (2 + 6 / (3 * (5 * (t : ℝ) - s - 2)) * b) /
      (2 - 6 / (3 * (5 * (t : ℝ) - s - 2)) * b) := by
    have hz0 : 0 ≤ 6 / (3 * (5 * (t : ℝ) - s - 2)) * b :=
      mul_nonneg (div_nonneg (by norm_num) (by linarith)) hB0
    have : 6 / (3 * (5 * (t : ℝ) - s - 2)) * b < 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith
    exact div_nonneg (by linarith) (by linarith)
  have p6 : 0 < (1 - 4 / (18 - 5 * xh - 1 / 10)) ^ 4 := by positivity
  have k6' := pow_le_pow_left₀ k6a.le k6 4
  have hU0 : 0 ≤ 4 * (1 - xl / 2) / (15 - 3 * xh - 1 / 10) * (1 + 1 / 720) *
      (1 + (1 - xl / 2) / (15 - 3 * xh) + 2 * u) * ((5 - xl) / (6 - xl)) ^ 2 *
      ((2 + 3 * (xh + 1 / 60) / (15 - 3 * xh - 1 / 10)) /
        (2 - 3 * (xh + 1 / 60) / (15 - 3 * xh - 1 / 10))) := (p1.trans k1 |> fun h1 =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 (by norm_num))
      (by linarith [p3'.trans k3])) (sq_nonneg _)) (p5.trans k5))
  have hnum := prod5_le p1 (by positivity) (by linarith) (sq_nonneg _) p5 k1 k2
    (by linarith : 1 + ((t : ℝ) - b) / (3 * (5 * (t : ℝ) - s)) + 2 * u ≤
      1 + (1 - xl / 2) / (15 - 3 * xh) + 2 * u) k4 k5
  rw [div_le_div_iff₀ (lt_of_lt_of_le p6 k6') p6]
  calc _ ≤ _ * (1 - 4 / (18 - 5 * xh - 1 / 10)) ^ 4 := mul_le_mul_of_nonneg_right hnum p6.le
    _ ≤ _ := mul_le_mul_of_nonneg_left k6' hU0

/-- The numerators (over `1000`) of the numbers `u_i ≥ √(q_i + δ_i)` for the forty intervals
`x ∈ [i/20, (i + 1)/20]`. -/
def uN (i : ℕ) : ℕ :=
  [328, 327, 293, 273, 263, 257, 253, 249, 246, 243, 240, 237, 234, 231, 227, 224, 221, 218, 214,
    210, 207, 203, 198, 194, 190, 185, 180, 174, 169, 163, 156, 149, 142, 134, 125, 115, 104, 91,
    75, 54].getD i 0

/-- The forty interval checks, in exact rational arithmetic. -/
theorem table (i : ℕ) (hi : i < 40) :
    U ((i : ℝ) / 20) (((i : ℝ) + 1) / 20) ((uN i : ℝ) / 1000) ≤ 1 ∧
    (1 - (i : ℝ) / 20 / 2) / (15 - 3 * (((i : ℝ) + 1) / 20)) +
      1 / ((max 5 (3 * i + 1) : ℕ) : ℝ) ^ 2 ≤ ((uN i : ℝ) / 1000) ^ 2 ∧
    3 * (((i : ℝ) + 1) / 20 + 1 / 60) / (15 - 3 * (((i : ℝ) + 1) / 20) - 1 / 10) < 2 := by
  interval_cases i <;> norm_num [U, uN]

/-! ### The bases `E(4)`, `E(5)` for `t ≥ 60` -/

theorem w_le_step (m t : ℕ) (h : t ≤ m) (hm : m + 1 ≤ 6 * t) : w m t ≤ 5 / 6 * w (m + 1) t := by
  have e := w_succ_mul m t
  have c : ((m + 1 - t : ℕ) : ℝ) = (m : ℝ) + 1 - t := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c] at e
  push_cast at e
  have hm' : (m : ℝ) + 1 ≤ 6 * t := by exact_mod_cast hm
  have hw := w_nonneg (m + 1) t
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  nlinarith

theorem w_le_pow (n t k : ℕ) (hk : t + k ≤ n) (hn : n ≤ 6 * t) :
    w (n - k) t ≤ (5 / 6) ^ k * w n t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := w_le_step (n - (k + 1)) t (by omega) (by omega)
    rw [show n - (k + 1) + 1 = n - k by omega] at h1
    calc w (n - (k + 1)) t ≤ 5 / 6 * w (n - k) t := h1
      _ ≤ 5 / 6 * ((5 / 6) ^ k * w n t) := by gcongr; exact ih (by omega)
      _ = (5 / 6) ^ (k + 1) * w n t := by ring

theorem Λ_ge (t s : ℕ) (ht : 60 ≤ t) (hs : s ≤ 5) :
    (273 / 353 : ℝ) ^ (s - 1) ≤ Λ t (6 * t - 1) s := by
  unfold Λ
  have hc : (Ico 1 s).card = s - 1 := by simp
  rw [← hc, ← prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun σ hσ => ?_
  simp only [mem_Ico] at hσ
  unfold fac
  have c5 : ((6 * t - 1 : ℕ) : ℝ) = 6 * (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [c5]
  have hT : (60 : ℝ) ≤ t := by exact_mod_cast ht
  have hσ' : (σ : ℝ) ≤ 4 := by exact_mod_cast (by omega : σ ≤ 4)
  have hσ0 : (0 : ℝ) ≤ σ := Nat.cast_nonneg σ
  have hd : (353 / 20 : ℝ) * t ≤ 3 * (6 * (t : ℝ) - 1) - 5 * σ + 2 := by linarith
  rw [show (273 / 353 : ℝ) = 1 - 4 / (353 / 20) by norm_num, sub_le_sub_iff_left,
    div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

theorem X1_le (t : ℕ) (ht : 60 ≤ t) : w (6 * t - 1) t / w (6 * t - 1 - 1) t ≤ 121 / 100 := by
  obtain ⟨m, hm⟩ : ∃ m, 6 * t - 1 = m + 1 := ⟨6 * t - 2, by omega⟩
  rw [hm, Nat.add_sub_cancel, w_ratio m t (by omega),
    div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < m + 1 - t)) (by norm_num),
    Nat.cast_sub (by omega)]
  have hT : (60 : ℝ) ≤ t := by exact_mod_cast ht
  have hm' : (m : ℝ) + 2 = 6 * t := by
    have : m + 2 = 6 * t := by omega
    exact_mod_cast this
  push_cast
  linarith

/-- A crude bound on `E(s)` for `s ≤ 5`, `t ≥ 60`. -/
theorem E_small (t s : ℕ) (ht : 60 ≤ t) (hs1 : 1 ≤ s) (hs : s ≤ 5) :
    E t (6 * t - 1) s ≤ 2 ^ s * (121 / 100) * (15 / 14) * (59 / 55) * P s (4 / 59) *
      ((4 / 59) ^ ((s + 1) / 2) * (5 / 6) ^ (s - 1)) * (1 / ((273 / 353 : ℝ) ^ (s - 1)) ^ 2) := by
  rw [E_eq]
  unfold X5
  obtain ⟨b, hb⟩ : ∃ b, (s + 1) / 2 = b := ⟨_, rfl⟩
  rw [hb]
  have hbt : b ≤ t := by omega
  have hX1 := X1_le t ht
  have e1 : 6 * t - 1 - s - t + 1 = 5 * t - s := by omega
  have e2 : 6 * t - 1 - t + 1 = 5 * t := by omega
  rw [e1, e2]
  have hT : (60 : ℝ) ≤ t := by exact_mod_cast ht
  have hS : (s : ℝ) ≤ 5 := by exact_mod_cast hs
  have cR : ((5 * t - s : ℕ) : ℝ) = 5 * (t : ℝ) - s := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [cR]
  set R : ℝ := 3 * (5 * (t : ℝ) - s) with hR
  have hRt : 59 * (t : ℝ) ≤ 4 * R := by rw [hR]; nlinarith
  have hR0 : 0 < R := by linarith
  -- c0
  have hc0 : 3 * ((5 * t : ℕ) : ℝ) / (3 * ((5 * t : ℕ) : ℝ) - t) ≤ 15 / 14 := by
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- c(R)
  have hc : R / (R - t) ≤ 59 / 55 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  -- P
  have hq : ((t - b : ℕ) : ℝ) / R ≤ 4 / 59 := by
    rw [div_le_div_iff₀ hR0 (by norm_num)]
    have : ((t - b : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t b
    linarith
  have hP := P_mono s (by positivity) hq
  -- d · X5
  have hd : (t.descFactorial b : ℝ) ≤ (t : ℝ) ^ b := by exact_mod_cast Nat.descFactorial_le_pow t b
  have hw := w_le_pow (6 * t - 1 - 1) t (s - 1) (by omega) (by omega)
  rw [show 6 * t - 1 - 1 - (s - 1) = 6 * t - 1 - s by omega] at hw
  have hwn := w_pos (6 * t - 1 - 1) t (by omega)
  have hRb : 0 < R ^ b := pow_pos hR0 b
  have hdX : (t.descFactorial b : ℝ) * (w (6 * t - 1 - s) t / (w (6 * t - 1 - 1) t * R ^ b)) ≤
      (4 / 59) ^ b * (5 / 6) ^ (s - 1) := by
    have htR : (t : ℝ) ^ b / R ^ b ≤ (4 / 59) ^ b := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [div_le_div_iff₀ hR0 (by norm_num)]; linarith) b
    have hw' : w (6 * t - 1 - s) t / (w (6 * t - 1 - 1) t * R ^ b) ≤ (5 / 6) ^ (s - 1) / R ^ b := by
      rw [div_le_div_iff₀ (by positivity) hRb]
      calc w (6 * t - 1 - s) t * R ^ b ≤ (5 / 6) ^ (s - 1) * w (6 * t - 1 - 1) t * R ^ b := by
            gcongr
        _ = (5 / 6) ^ (s - 1) * (w (6 * t - 1 - 1) t * R ^ b) := by ring
    calc (t.descFactorial b : ℝ) * (w (6 * t - 1 - s) t / (w (6 * t - 1 - 1) t * R ^ b))
        ≤ (t : ℝ) ^ b * ((5 / 6) ^ (s - 1) / R ^ b) :=
          mul_le_mul hd hw' (div_nonneg (w_nonneg _ _) (by positivity)) (by positivity)
      _ = (t : ℝ) ^ b / R ^ b * (5 / 6) ^ (s - 1) := by ring
      _ ≤ (4 / 59) ^ b * (5 / 6) ^ (s - 1) := by gcongr
  -- Λ
  have hΛ := Λ_ge t s ht hs
  have hΛ' : 1 / Λ t (6 * t - 1) s ^ 2 ≤ 1 / ((273 / 353 : ℝ) ^ (s - 1)) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hΛ 2)
  -- assemble
  have p1 : 0 ≤ w (6 * t - 1) t / w (6 * t - 1 - 1) t := div_nonneg (w_nonneg _ _) (w_nonneg _ _)
  have p2 : 0 ≤ 3 * ((5 * t : ℕ) : ℝ) / (3 * ((5 * t : ℕ) : ℝ) - t) := by
    push_cast; exact div_nonneg (by positivity) (by linarith)
  have p3 : 0 ≤ R / (R - t) := div_nonneg hR0.le (by linarith)
  have p4 : 0 ≤ P s (((t - b : ℕ) : ℝ) / R) := QHBParity.P_nonneg s (by positivity)
  have p5 : 0 ≤ (t.descFactorial b : ℝ) * (w (6 * t - 1 - s) t / (w (6 * t - 1 - 1) t * R ^ b)) :=
    mul_nonneg (by positivity) (div_nonneg (w_nonneg _ _) (by positivity))
  calc _ = 2 ^ s * (w (6 * t - 1) t / w (6 * t - 1 - 1) t) *
        (3 * ((5 * t : ℕ) : ℝ) / (3 * ((5 * t : ℕ) : ℝ) - t)) * (R / (R - t)) *
        P s (((t - b : ℕ) : ℝ) / R) *
        ((t.descFactorial b : ℝ) * (w (6 * t - 1 - s) t / (w (6 * t - 1 - 1) t * R ^ b))) *
        (1 / Λ t (6 * t - 1) s ^ 2) := by ring
    _ ≤ _ := by
      have q0 : (0 : ℝ) ≤ P s (4 / 59) := QHBParity.P_nonneg s (by norm_num)
      have q1 : (0 : ℝ) ≤ 2 ^ s * (121 / 100) * (15 / 14) * (59 / 55) * P s (4 / 59) := by
        positivity
      have q2 : (0 : ℝ) ≤ 2 ^ s * (121 / 100) * (15 / 14) * (59 / 55) * P s (4 / 59) *
          ((4 / 59) ^ b * (5 / 6) ^ (s - 1)) := by positivity
      gcongr

theorem E_four (t : ℕ) (ht : 60 ≤ t) : E t (6 * t - 1) 4 ≤ 1 :=
  (E_small t 4 ht (by norm_num) (by norm_num)).trans (by
    norm_num [P, sum_range_succ, Nat.choose])

theorem E_five (t : ℕ) (ht : 60 ≤ t) : E t (6 * t - 1) 5 ≤ 1 :=
  (E_small t 5 ht (by norm_num) (by norm_num)).trans (by
    norm_num [P, sum_range_succ, Nat.choose])

theorem E_nonneg (t n s : ℕ) (hρ0 : (t : ℝ) < 3 * (n - t + 1 : ℕ))
    (hρ : (t : ℝ) < 3 * (n - s - t + 1 : ℕ)) : 0 ≤ E t n s := by
  unfold E
  exact div_nonneg (mul_nonneg (mul_nonneg (w_nonneg _ _)
    (div_nonneg (by positivity) (by linarith))) (Bb_nonneg t n s hρ)) (sq_nonneg _)

/-- One step `s → s + 2` at `n = 6t − 1`, `t ≥ 60`: `E(s + 2) ≤ 1` whenever `E(s) ≤ 1`. The
interval `i = ⌊20 s/t⌋` of `table` gives `κ ≤ U ≤ 1`. -/
theorem E_step (t s : ℕ) (ht : 60 ≤ t) (hs : 4 ≤ s) (hs2 : s + 2 ≤ 2 * t)
    (hE : E t (6 * t - 1) s ≤ 1) : E t (6 * t - 1) (s + 2) ≤ 1 := by
  set i := 20 * s / t with hi
  have ht0 : 0 < t := by omega
  have hi1 : i * t ≤ 20 * s := Nat.div_mul_le_self _ _
  have hi2 : 20 * s < (i + 1) * t := by
    rw [hi, add_mul, one_mul]; exact Nat.lt_div_mul_add ht0
  have hi40 : i < 40 := by
    rw [hi, Nat.div_lt_iff_lt_mul ht0]; omega
  have h3i : 3 * i ≤ s := by nlinarith
  obtain ⟨hU, hq, hy⟩ := table i hi40
  have hT : (60 : ℝ) ≤ t := by exact_mod_cast ht
  have hl : (i : ℝ) / 20 * t ≤ s := by
    have : (i : ℝ) * t ≤ 20 * s := by exact_mod_cast hi1
    linarith
  have hh : (s : ℝ) ≤ ((i : ℝ) + 1) / 20 * t := by
    have : 20 * (s : ℝ) < ((i : ℝ) + 1) * t := by exact_mod_cast hi2
    linarith
  have hxh : ((i : ℝ) + 1) / 20 ≤ 2 := by
    have : (i : ℝ) + 1 ≤ 40 := by exact_mod_cast hi40
    linarith
  have hu : (0 : ℝ) ≤ (uN i : ℝ) / 1000 := by positivity
  -- the hypothesis on `u`
  have hqu : ((t - (s + 1) / 2 : ℕ) : ℝ) / (3 * ((6 * t - 1 - s - t + 1 : ℕ) : ℝ)) +
      1 / ((s : ℝ) + 1) ^ 2 ≤ ((uN i : ℝ) / 1000) ^ 2 := by
    have hbt : (s + 1) / 2 ≤ t := by omega
    have c3 : ((t - (s + 1) / 2 : ℕ) : ℝ) = (t : ℝ) - (((s + 1) / 2 : ℕ) : ℝ) := Nat.cast_sub hbt
    have c2 : ((6 * t - 1 - s - t + 1 : ℕ) : ℝ) = 5 * (t : ℝ) - s := by
      rw [show 6 * t - 1 - s - t + 1 = 5 * t - s by omega, Nat.cast_sub (by omega)]; push_cast
      ring
    rw [c3, c2]
    have hBS : (s : ℝ) ≤ 2 * (((s + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : s ≤ 2 * ((s + 1) / 2))
    have hS2 : (s : ℝ) + 2 ≤ 2 * (t : ℝ) := by exact_mod_cast hs2
    have k3 := f3_le hT hBS hxh hl hh hS2
    have hδ : 1 / ((s : ℝ) + 1) ^ 2 ≤ 1 / ((max 5 (3 * i + 1) : ℕ) : ℝ) ^ 2 := by
      apply one_div_le_one_div_of_le (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      have : max 5 (3 * i + 1) ≤ s + 1 := by omega
      exact_mod_cast this
    linarith
  have hk := E_two_le t (6 * t - 1) s (by omega) (by omega) hs hs2 _ hu hqu
  have hκ := kappa_le_U t s _ _ _ ht hs hs2 hxh hl hh hu hy
  have hE0 : 0 ≤ E t (6 * t - 1) s := by
    apply E_nonneg
    · have : t < 3 * (6 * t - 1 - t + 1) := by omega
      exact_mod_cast this
    · have : t < 3 * (6 * t - 1 - s - t + 1) := by omega
      exact_mod_cast this
  calc E t (6 * t - 1) (s + 2) ≤ kappa t (6 * t - 1) s ((uN i : ℝ) / 1000) * E t (6 * t - 1) s := hk
    _ ≤ 1 * 1 := by
        rcases le_or_gt 0 (kappa t (6 * t - 1) s ((uN i : ℝ) / 1000)) with h | h
        · exact mul_le_mul (hκ.trans hU) hE hE0 zero_le_one
        · nlinarith
    _ = 1 := one_mul 1

/-- **Stage 4**: `E_t(6t − 1, s) ≤ 1` for every `t ≥ 60` and `4 ≤ s ≤ 2t`. -/
theorem E_le_one (t s : ℕ) (ht : 60 ≤ t) (hs : 4 ≤ s) (hst : s ≤ 2 * t) :
    E t (6 * t - 1) s ≤ 1 := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    rcases (show s = 4 ∨ s = 5 ∨ 6 ≤ s by omega) with rfl | rfl | h6
    · exact E_four t ht
    · exact E_five t ht
    · obtain ⟨r, rfl⟩ : ∃ r, s = r + 2 := ⟨s - 2, by omega⟩
      exact E_step t r ht (by omega) hst (ih r (by omega) (by omega) (by omega))

end QHBStage4
