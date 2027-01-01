/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Lake.InfHBG
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The mean decoding time of Lake's decoder at `v = ∞` is not `O(log N)`

The parameters are functions of the level `l`, for `n = 6` and `Q = 16`:
`K' = ⌊log₂(3l+10)⌋ + 1`, `T = 2·16^K'`, `K = ⌊log₆(2T)⌋ + 2`, `B = 4T + 4`,
`D = 6^K + 8T + 8` and `R = 4·6^l + 2T + 3`. All of them except `R` are polynomial in `l`.

There are `m = ⌈1/(2f)⌉` windows, where `f` is the probability that a window holds the
coarsened pattern and its error-free zone. On a chain of `G(l) = m·W` edges the mean time is at
least `6^l/32` (`mean_time_level`), and `log G(l+1) ≤ 5^(l+1)·poly(l)·log(1/p)`. Since
`5^21 < 6^20`, this gives the main result:

* `exists_log_pow_le_mean_time`: `(log N)^21 ≤ (E τ)^20` for large `N`, under independent noise of
  rate `0 < p ≤ 1/416`.
* `exists_log_rpow_le_mean_time`: the same bound in the form `(log N)^(21/20) ≤ E τ`.

The exponent can be anything below `log 6 / log 5 ≈ 1.11`. Only `21/20` is proved here.
-/

open Finset

namespace LakeInf

/-- `K'`: the level of the background construction. -/
@[irreducible] def Kp (l : ℕ) : ℕ := Nat.log 2 (3 * l + 10) + 1

/-- `T = 2·16^K'`: the time by which the background is cleared. -/
def Tl (l : ℕ) : ℕ := 2 * 16 ^ Kp l

/-- `K`: the coarsening level. -/
@[irreducible] def Kl (l : ℕ) : ℕ := Nat.log 6 (2 * Tl l) + 2

/-- `B`: the buffer width. -/
def Bl (l : ℕ) : ℕ := 4 * Tl l + 4

/-- `D`: the zone width. -/
def Dl (l : ℕ) : ℕ := 6 ^ Kl l + 8 * Tl l + 8

/-- `R`: the margin. -/
def Rl (l : ℕ) : ℕ := 4 * 6 ^ l + 2 * Tl l + 3

theorem two_pow_Kp_gt (l : ℕ) : 3 * l + 10 < 2 ^ Kp l := by
  unfold Kp; exact Nat.lt_pow_succ_log_self (by norm_num) _

theorem two_pow_Kp_le (l : ℕ) : 2 ^ Kp l ≤ 2 * (3 * l + 10) := by
  unfold Kp
  rw [pow_succ]
  have := Nat.pow_log_le_self 2 (show 3 * l + 10 ≠ 0 by omega)
  omega

theorem Tl_le (l : ℕ) : Tl l ≤ 32 * (3 * l + 10) ^ 4 := by
  unfold Tl
  have h := two_pow_Kp_le l
  have : 16 ^ Kp l = (2 ^ Kp l) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [this]
  have := Nat.pow_le_pow_left h 4
  have h2 : (2 * (3 * l + 10)) ^ 4 = 16 * (3 * l + 10) ^ 4 := by ring
  omega

theorem six_pow_Kl_le (l : ℕ) : 6 ^ Kl l ≤ 72 * Tl l := by
  unfold Kl
  have h := Nat.pow_log_le_self 6 (show 2 * Tl l ≠ 0 by unfold Tl; positivity)
  rw [pow_add]; norm_num; omega

theorem two_Tl_lt (l : ℕ) : 2 * Tl l < 6 ^ (Kl l - 1) := by
  unfold Kl
  rw [show Nat.log 6 (2 * Tl l) + 2 - 1 = Nat.log 6 (2 * Tl l) + 1 by omega]
  exact Nat.lt_pow_succ_log_self (by norm_num) _

theorem one_le_Kl (l : ℕ) : 1 ≤ Kl l := by unfold Kl; omega

theorem C_ge_pow {n : ℕ} : ∀ k, 1 ≤ k → n ^ (k - 1) ≤ C n k
  | 0, h => by omega
  | k + 1, _ => by rw [C_succ, Nat.add_sub_cancel]; omega

theorem Tl_le_tau (l : ℕ) : Tl l ≤ tau 6 (Kl l) := by
  have h1 := two_Tl_lt l
  have h2 := C_ge_pow (n := 6) (Kl l) (one_le_Kl l)
  unfold tau; omega

theorem poly_lt_six_pow : ∀ l, 14 ≤ l → 2304 * (3 * l + 10) ^ 4 < 6 ^ l
  | l, hl => by
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ l hl ih =>
      have h : (3 * (l + 1) + 10) ^ 4 ≤ 6 * (3 * l + 10) ^ 4 := by
        have h1 : 10 * (3 * (l + 1) + 10) ≤ 13 * (3 * l + 10) := by omega
        have h2 := Nat.pow_le_pow_left h1 4
        rw [mul_pow, mul_pow] at h2
        generalize (3 * (l + 1) + 10) ^ 4 = X at *
        generalize (3 * l + 10) ^ 4 = Y at *
        norm_num at h2
        omega
      rw [show 6 ^ (l + 1) = 6 ^ l * 6 from pow_succ 6 l]; omega


section facts

variable {l : ℕ}

theorem two_le_Kl (l : ℕ) : 2 ≤ Kl l := by unfold Kl; omega

theorem Tl_ge (l : ℕ) : 3 * l + 10 ≤ Tl l := by
  unfold Tl
  have h := two_pow_Kp_gt l
  have : 16 ^ Kp l = (2 ^ Kp l) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [this]
  have := Nat.pow_le_pow_left h.le 4
  have : 2 ^ Kp l ≤ (2 ^ Kp l) ^ 4 := Nat.le_self_pow (by norm_num) _
  omega

theorem seventy_two_Tl_lt (hl : 14 ≤ l) : 72 * Tl l < 6 ^ l := by
  have := Tl_le l; have := poly_lt_six_pow l hl; omega

theorem Kl_lt (hl : 14 ≤ l) : Kl l < l := by
  have h := (six_pow_Kl_le l).trans_lt (seventy_two_Tl_lt hl)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h

theorem six_pow_Kl_bound (hl : 14 ≤ l) : 4 * 6 ^ Kl l + 22 ≤ 6 ^ l := by
  have h1 : 6 ^ (Kl l + 1) ≤ 6 ^ l := Nat.pow_le_pow_right (by norm_num) (Kl_lt hl)
  have h2 : 6 ^ 2 ≤ 6 ^ Kl l := Nat.pow_le_pow_right (by norm_num) (two_le_Kl l)
  rw [pow_succ] at h1
  omega

/-- The time `t` at level `l`. -/
def tl (l : ℕ) : ℕ := (6 ^ l - 2 * 6 ^ Kl l - 8) / 4

theorem tl_spec (hl : 14 ≤ l) : 4 * tl l + 2 * 6 ^ Kl l + 8 ≤ 6 ^ l := by
  have := six_pow_Kl_bound hl; unfold tl; omega

theorem tl_ge (hl : 14 ≤ l) : 6 ^ l ≤ 8 * tl l := by
  have := six_pow_Kl_bound hl; unfold tl; omega

/-- The window width at level `l`. -/
def Wl (l : ℕ) : ℕ := width 6 l (Rl l) (Bl l)

theorem Wl_eq (l : ℕ) : Wl l = 11 * 6 ^ l + 12 * Tl l + 14 := by
  unfold Wl width Rl Bl; ring

theorem Wl_le (hl : 14 ≤ l) : Wl l ≤ 12 * 6 ^ l := by
  have := seventy_two_Tl_lt hl; have := Tl_ge l; rw [Wl_eq]; omega

theorem Wl_le_two_pow (hl : 14 ≤ l) : Wl l ≤ 2 ^ (3 * l + 4) := by
  have h := Wl_le hl
  have : 6 ^ l ≤ 8 ^ l := Nat.pow_le_pow_left (by norm_num) l
  have h8 : 2 ^ (3 * l + 4) = 16 * 8 ^ l := by rw [pow_add, pow_mul]; norm_num; ring
  omega

theorem six_pow_le_Wl (l : ℕ) : 6 ^ l ≤ Wl l := by rw [Wl_eq]; omega

theorem hD1_l : ((6 : ℕ) : ℤ) ^ Kl l + 2 * (2 * 16 ^ Kp l : ℕ) + 3 ≤ (Dl l : ℤ) + 1 := by
  have : (0 : ℤ) ≤ 16 ^ Kp l := by positivity
  simp only [Dl, Tl]; push_cast; omega

theorem hD2_l : (((2 * (2 * 16 ^ Kp l : ℕ) + 1 : ℕ) : ℤ)) + 2 * (2 * 16 ^ Kp l : ℕ) + 3 ≤
    (Dl l : ℤ) + 1 := by
  have : 0 ≤ ((6 : ℤ)) ^ Kl l := by positivity
  have : (0 : ℤ) ≤ 16 ^ Kp l := by positivity
  simp only [Dl, Tl]; push_cast; omega

theorem hB_l : (((2 * (2 * 16 ^ Kp l : ℕ) + 1 : ℕ) : ℤ)) + 2 * (2 * 16 ^ Kp l : ℕ) + 3 ≤
    (Bl l : ℤ) + 1 := by
  have : (0 : ℤ) ≤ 16 ^ Kp l := by positivity
  simp only [Bl, Tl]; push_cast; omega

theorem hR_l : 4 * ((6 : ℕ) : ℤ) ^ l + 2 * (2 * 16 ^ Kp l : ℕ) + 3 ≤ (Rl l : ℤ) + Bl l := by
  have : (0 : ℤ) ≤ 16 ^ Kp l := by positivity
  simp only [Rl, Bl, Tl]; push_cast; omega

/-- `4W ≤ 2^(6l+20)`. -/
theorem four_Wl_le (hl : 14 ≤ l) : 4 * Wl l ≤ 2 ^ (2 ^ (Kp l + 1)) := by
  have h := Wl_le hl
  have h1 : 6 ^ l ≤ 64 ^ l := Nat.pow_le_pow_left (by norm_num) l
  have h2 : 2 ^ (6 * l + 20) = 2 ^ 20 * 64 ^ l := by rw [pow_add, pow_mul]; norm_num; ring
  have h3 : 6 * l + 20 ≤ 2 ^ (Kp l + 1) := by have := two_pow_Kp_gt l; rw [pow_succ]; omega
  have h4 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) h3
  omega

theorem hε_l (hl : 14 ≤ l) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 416) :
    (width 6 l (Rl l) (Bl l) : ℝ) * (13 * (16 : ℕ) * p) ^ (2 ^ (Kp l + 1)) ≤ 1 / 4 := by
  have hq0 : 0 ≤ 13 * ((16 : ℕ) : ℝ) * p := by positivity
  have hq : 13 * ((16 : ℕ) : ℝ) * p ≤ 1 / 2 := by push_cast; linarith
  have h1 : (13 * ((16 : ℕ) : ℝ) * p) ^ (2 ^ (Kp l + 1)) ≤ (1 / 2) ^ (2 ^ (Kp l + 1)) :=
    pow_le_pow_left₀ hq0 hq _
  have h2 : (4 * Wl l : ℝ) ≤ 2 ^ (2 ^ (Kp l + 1)) := by exact_mod_cast four_Wl_le hl
  have hW : (0 : ℝ) ≤ Wl l := by positivity
  have h3 : (Wl l : ℝ) * (1 / 2) ^ (2 ^ (Kp l + 1)) ≤ 1 / 4 := by
    rw [one_div_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]; linarith
  calc _ = (Wl l : ℝ) * (13 * ((16 : ℕ) : ℝ) * p) ^ (2 ^ (Kp l + 1)) := rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 hW
    _ ≤ 1 / 4 := h3

end facts


section level

variable {l : ℕ}

/-- The number of forced faults at level `l`. -/
@[irreducible] def al (l : ℕ) : ℕ := (coarse 6 (Kl l) l).card

/-- The number of forced error-free edges at level `l`. -/
@[irreducible] def bl (l : ℕ) : ℕ := (zone 6 (Kl l) l (Rl l) (Bl l) (Dl l) 0).card

/-- The probability `f` that a given window holds the pattern and its zone. -/
noncomputable def fl (p : ℝ) (l : ℕ) : ℝ := p ^ al l * (1 - p) ^ bl l

/-- The number of windows, `m = ⌈1/(2f)⌉`. -/
noncomputable def ml (p : ℝ) (l : ℕ) : ℕ := ⌈1 / (2 * fl p l)⌉₊

/-- The chain length used at level `l`. -/
noncomputable def Gl (p : ℝ) (l : ℕ) : ℕ := ml p l * Wl l

theorem one_le_al (l : ℕ) : 1 ≤ al l := by
  have htau : 0 < tau 6 (Kl l) := by
    have := Tl_le_tau l; have := Tl_ge l; omega
  have h := (runs_phase (n := 6) (by norm_num) (one_le_Kl l) htau
    ((6 - 1) ^ (l - Kl l))).anyons_ne_empty (by positivity)
  rw [al, Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
  intro h0
  apply h
  rw [← coarse, h0]
  simp [anyons]

theorem fl_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < fl p l := by
  unfold fl; have : 0 < 1 - p := by linarith
  positivity

theorem fl_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) : fl p l ≤ p := by
  unfold fl
  have h1 : p ^ al l ≤ p := by
    calc p ^ al l ≤ p ^ 1 := pow_le_pow_of_le_one hp0.le (by linarith) (one_le_al l)
      _ = p := pow_one p
  have h2 : (1 - p) ^ bl l ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h3 : 0 ≤ (1 - p) ^ bl l := pow_nonneg (by linarith) _
  nlinarith [pow_nonneg hp0.le (al l)]

theorem hmf_of {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) :
    1 / 2 ≤ (⌈1 / (2 * f)⌉₊ : ℝ) * f ∧ (⌈1 / (2 * f)⌉₊ : ℝ) * f ≤ 1 := by
  have hc1 : 1 / (2 * f) ≤ ⌈1 / (2 * f)⌉₊ := Nat.le_ceil _
  have hc2 : (⌈1 / (2 * f)⌉₊ : ℝ) < 1 / (2 * f) + 1 := Nat.ceil_lt_add_one (by positivity)
  have e : 1 / (2 * f) * f = 1 / 2 := by field_simp
  constructor
  · calc (1 : ℝ) / 2 = 1 / (2 * f) * f := e.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hc1 hf0.le
  · have := mul_lt_mul_of_pos_right hc2 hf0
    rw [add_mul, e, one_mul] at this
    linarith

theorem one_le_ceil_of {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) : 1 ≤ ⌈1 / (2 * f)⌉₊ := by
  have : (1 : ℝ) ≤ 1 / (2 * f) := by rw [le_div_iff₀ (by positivity)]; linarith
  exact Nat.one_le_iff_ne_zero.2 fun h => by
    have h' := Nat.le_ceil (1 / (2 * f))
    rw [h, Nat.cast_zero] at h'
    linarith

theorem hmf_l {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    1 / 2 ≤ (ml p l : ℝ) * fl p l ∧ (ml p l : ℝ) * fl p l ≤ 1 := by
  have hp1' : p < 1 := by linarith
  have h0 : 0 < fl p l := fl_pos hp0 hp1'
  have h1 : fl p l ≤ 1 / 2 := (fl_le hp0 hp1).trans hp1
  unfold ml
  generalize fl p l = f at h0 h1 ⊢
  exact hmf_of h0 h1

theorem one_le_ml {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) : 1 ≤ ml p l := by
  have hp1' : p < 1 := by linarith
  have h0 : 0 < fl p l := fl_pos hp0 hp1'
  have h1 : fl p l ≤ 1 / 2 := (fl_le hp0 hp1).trans hp1
  unfold ml
  generalize fl p l = f at h0 h1 ⊢
  exact one_le_ceil_of h0 h1

/-- **Mean decoding time at level `l`.** -/
theorem mean_time_level (hl : 14 ≤ l) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 416) {N : ℕ}
    (hN : Gl p l ≤ N) (τ : Finset (Fin N) → ℕ) (hτ : ∀ Φ, anyons (step^[τ Φ] (emb Φ)) = ∅) :
    (6 : ℝ) ^ l / 32 ≤ ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ := by
  have h := mean_time_ge (n := 6) (by norm_num) (one_le_Kl l) (Kl_lt hl) (Q := 16) (K' := Kp l)
    (m := ml p l) (R := Rl l) (B := Bl l) (D := Dl l) (by norm_num) hN (Tl_le_tau l)
    hD1_l hD2_l hB_l hR_l (tl_spec hl) hp0.le (by linarith) (hε_l hl hp0.le hp)
    (by have h := hmf_l (l := l) hp0 (by linarith); unfold fl al bl at h; exact h) τ hτ
  have h8 : ((6 ^ l : ℕ) : ℝ) ≤ ((8 * tl l : ℕ) : ℝ) := by exact_mod_cast tl_ge hl
  push_cast at h8
  linarith


theorem ceil_le_inv {f : ℝ} (hf0 : 0 < f) (hf1 : f ≤ 1 / 2) : (⌈1 / (2 * f)⌉₊ : ℝ) ≤ 1 / f := by
  have hc2 : (⌈1 / (2 * f)⌉₊ : ℝ) < 1 / (2 * f) + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : (1 : ℝ) ≤ 1 / (2 * f) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : 1 / (2 * f) + 1 ≤ 1 / f := by
    have : 1 / f = 2 * (1 / (2 * f)) := by field_simp
    linarith
  linarith

theorem ml_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    (ml p l : ℝ) ≤ (1 / p) ^ (al l + bl l) := by
  have hp1' : p < 1 := by linarith
  have h0 : 0 < fl p l := fl_pos hp0 hp1'
  have h1 : fl p l ≤ 1 / 2 := (fl_le hp0 hp1).trans hp1
  have hm : (ml p l : ℝ) ≤ 1 / fl p l := by
    unfold ml; generalize fl p l = f at h0 h1 ⊢; exact ceil_le_inv h0 h1
  refine hm.trans ?_
  have hf : p ^ (al l + bl l) ≤ fl p l := by
    unfold fl; rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0.le (by linarith) _) (by positivity)
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) hf

/-- The exponent `M` with `G ≤ (1/p)^M`. -/
def Ml (l : ℕ) : ℕ := al l + bl l + (3 * l + 4)

theorem Gl_le (hl : 14 ≤ l) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) :
    (Gl p l : ℝ) ≤ (1 / p) ^ Ml l := by
  have hx : (2 : ℝ) ≤ 1 / p := by rw [le_div_iff₀ hp0]; linarith
  have hW : (Wl l : ℝ) ≤ (1 / p) ^ (3 * l + 4) := by
    calc (Wl l : ℝ) ≤ ((2 ^ (3 * l + 4) : ℕ) : ℝ) := by exact_mod_cast Wl_le_two_pow hl
      _ = 2 ^ (3 * l + 4) := by push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hx _
  unfold Gl Ml; push_cast; rw [pow_add]
  exact mul_le_mul (ml_le hp0 hp1) hW (by positivity) (by positivity)

theorem Ml_le (hl : 14 ≤ l) : Ml l ≤ 5 ^ l * (12000 * Tl l ^ 2) := by
  have hK := one_le_Kl l
  have ha : al l ≤ 5 ^ l * (72 * Tl l) := by
    have h1 := card_coarse_le (n := 6) (by norm_num) (l := l) hK
    have h2 : 5 ^ (l - Kl l) ≤ 5 ^ l := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
    have h3 := six_pow_Kl_le l
    unfold al
    calc _ ≤ (6 - 1) ^ (l - Kl l) * 6 ^ Kl l := h1
      _ ≤ 5 ^ l * (72 * Tl l) := Nat.mul_le_mul h2 h3
  have hT := Tl_ge l
  have hD : Dl l ≤ 81 * Tl l := by have := six_pow_Kl_le l; unfold Dl; omega
  have hb : bl l ≤ al l * (163 * Tl l) + 10 * Tl l := by
    have h1 : bl l ≤ al l * (2 * Dl l + 1) + 2 * Bl l := by
      unfold bl al; exact card_zone_le
    have h2 : al l * (2 * Dl l + 1) ≤ al l * (163 * Tl l) := Nat.mul_le_mul_left _ (by omega)
    have hB : Bl l = 4 * Tl l + 4 := rfl
    omega
  have h3 : al l * (164 * Tl l) ≤ 5 ^ l * (72 * Tl l) * (164 * Tl l) := Nat.mul_le_mul_right _ ha
  have h4 : 5 ^ l * (72 * Tl l) * (164 * Tl l) = 5 ^ l * (11808 * Tl l ^ 2) := by ring
  have h5 : 11 * Tl l ≤ 5 ^ l * (192 * Tl l ^ 2) := by
    have : 1 ≤ 5 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have : Tl l ≤ Tl l ^ 2 := Nat.le_self_pow (by norm_num) _
    calc 11 * Tl l ≤ 1 * (192 * Tl l ^ 2) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ ‹_›
  have h6 : 5 ^ l * (11808 * Tl l ^ 2) + 5 ^ l * (192 * Tl l ^ 2) = 5 ^ l * (12000 * Tl l ^ 2) := by
    ring
  unfold Ml
  have h7 : al l + al l * (163 * Tl l) ≤ al l * (164 * Tl l) := by
    have : al l ≤ al l * Tl l := Nat.le_mul_of_pos_right _ (by omega)
    have e : al l * (164 * Tl l) = al l * (163 * Tl l) + al l * Tl l := by ring
    omega
  omega


theorem Ml_le_poly (hl : 14 ≤ l) : Ml l ≤ 5 ^ l * (1228800000000000 * (l + 1) ^ 8) := by
  have h1 := Ml_le hl
  have h2 : Tl l ≤ 320000 * (l + 1) ^ 4 := by
    have := Tl_le l
    have h3 : (3 * l + 10) ^ 4 ≤ (10 * (l + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    rw [mul_pow] at h3
    omega
  have h4 : Tl l ^ 2 ≤ (320000 * (l + 1) ^ 4) ^ 2 := Nat.pow_le_pow_left h2 2
  have h5 : (320000 * (l + 1) ^ 4) ^ 2 = 102400000000 * (l + 1) ^ 8 := by ring
  calc Ml l ≤ 5 ^ l * (12000 * Tl l ^ 2) := h1
    _ ≤ 5 ^ l * (12000 * (102400000000 * (l + 1) ^ 8)) := by
        rw [← h5]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4)
    _ = _ := by ring

end level

/-- **The decoding time of Lake's decoder at `v = ∞` grows faster than `log N`.** Under
independent faults of any rate `0 < p ≤ 1/416` on a chain of `N` edges, for every stopping
time `τ` at which the decoder (`step`, Lake's Def. 3.1 with message speed `v ≥ N`) has removed all
anyons, `(log N)^21 ≤ (E τ)^20` once `N` is large. This is the mean-time formulation of
`LocalDecoderTorus.exists_log_le_mean_time`; it shows that `E τ = O(log N)`, the bound Lake
conjectures in arXiv:2506.03266 (Conjecture 1 of v4), fails for this automaton. It says nothing
about the decoder at a fixed finite speed `v`. -/
theorem exists_log_pow_le_mean_time {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 416) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ τ : Finset (Fin N) → ℕ,
      (∀ Φ, anyons (step^[τ Φ] (emb Φ)) = ∅) →
      Real.log N ^ 21 ≤ (∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ) ^ 20 := by
  classical
  have hp2 : p ≤ 1 / 2 := by linarith
  obtain ⟨Lp, hLp_def⟩ : ∃ x : ℝ, x = Real.log (1 / p) := ⟨_, rfl⟩
  have hLp : 0 < Lp := hLp_def ▸ Real.log_pos (by rw [lt_div_iff₀ hp0]; linarith)
  obtain ⟨C0, hC0⟩ : ∃ x : ℝ, x = 1228800000000000 := ⟨_, rfl⟩
  have hC0pos : 0 < C0 := by rw [hC0]; norm_num
  obtain ⟨r, hr_def⟩ : ∃ x : ℝ, x = 6 ^ 20 / 5 ^ 21 := ⟨_, rfl⟩
  have hr : 1 < r := by rw [hr_def]; norm_num
  obtain ⟨K0, hK0_def⟩ : ∃ x : ℝ, x = C0 ^ 21 * 5 ^ 21 * Lp ^ 21 * 32 ^ 20 := ⟨_, rfl⟩
  have hK0 : 0 < K0 := by rw [hK0_def]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 8 * 21 := ⟨_, rfl⟩
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt k hr
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (K0 * r ^ 2) by positivity))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨Gl p (max n₀ 14), fun N hN τ hτ => ?_⟩
  -- the choice of the level
  have hG1 : ∀ k, Wl k ≤ Gl p k := fun k => by
    unfold Gl; exact Nat.le_mul_of_pos_left _ (one_le_ml hp0 hp2)
  have hGk : ∀ k, k < Gl p k := fun k =>
    (Nat.lt_pow_self (by norm_num : 1 < 6)).trans_le ((six_pow_le_Wl k).trans (hG1 k))
  let P : ℕ → Prop := fun k => max n₀ 14 ≤ k ∧ Gl p k ≤ N
  have hl₀N : max n₀ 14 ≤ N := (hGk _).le.trans hN
  have hP : P (Nat.findGreatest P N) := Nat.findGreatest_spec hl₀N ⟨le_rfl, hN⟩
  obtain ⟨l, hl_def⟩ : ∃ k, k = Nat.findGreatest P N := ⟨_, rfl⟩
  rw [← hl_def] at hP
  have hl14 : 14 ≤ l := (le_max_right _ _).trans hP.1
  have hn₀l : n₀ ≤ l := (le_max_left _ _).trans hP.1
  have hNG : N < Gl p (l + 1) := by
    by_contra h
    push Not at h
    by_cases hle : l + 1 ≤ N
    · exact Nat.findGreatest_is_greatest (show Nat.findGreatest P N < l + 1 by omega) hle
        ⟨hP.1.trans (Nat.le_succ l), h⟩
    · have := hGk (l + 1); omega
  -- the mean time
  have hmean := mean_time_level hl14 hp0 hp hP.2 τ hτ
  -- the length of the chain
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN : Real.log N ≤ Ml (l + 1) * Lp := by
    have hG0 : (0 : ℝ) < Gl p (l + 1) := by exact_mod_cast (show 0 < Gl p (l + 1) by omega)
    calc Real.log N ≤ Real.log (Gl p (l + 1)) :=
          Real.log_le_log (by linarith) (by exact_mod_cast hNG.le)
      _ ≤ Real.log ((1 / p) ^ Ml (l + 1)) := Real.log_le_log hG0 (Gl_le (by omega) hp0 hp2)
      _ = Ml (l + 1) * Lp := by rw [Real.log_pow, hLp_def]
  have hM : (Ml (l + 1) : ℝ) ≤ 5 ^ l * 5 * (C0 * ((l : ℝ) + 2) ^ 8) := by
    have h := Ml_le_poly (show 14 ≤ l + 1 by omega)
    have h' : ((Ml (l + 1) : ℕ) : ℝ) ≤
        ((5 ^ (l + 1) * (1228800000000000 * (l + 1 + 1) ^ 8) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [hC0]
    calc _ ≤ _ := h'
      _ = _ := by ring
  obtain ⟨x, hx_def⟩ : ∃ y : ℝ, y = ((l : ℝ) + 2) ^ 8 := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ y : ℝ, y = (5 : ℝ) ^ l := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ y : ℝ, y = (6 : ℝ) ^ l := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; positivity
  have hx : 0 ≤ x := by rw [hx_def]; positivity
  obtain ⟨X, hX_def⟩ : ∃ y : ℝ, y = a * 5 * (C0 * x) * Lp := ⟨_, rfl⟩
  have hlogX : Real.log N ≤ X := by
    rw [hX_def, ha_def, hx_def]; exact hlogN.trans (mul_le_mul_of_nonneg_right hM hLp.le)
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  -- the comparison of `5^21` and `6^20`
  have hk2 : K0 * x ^ 21 ≤ r ^ l := by
    have h : (((l + 2 : ℕ) : ℝ)) ^ k / r ^ (l + 2) < 1 / (K0 * r ^ 2) :=
      hn₀ (l + 2) (hn₀l.trans (Nat.le_add_right l 2))
    rw [Nat.cast_add, Nat.cast_two, hk, pow_mul, ← hx_def] at h
    rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_add] at h
    have e1 : x ^ 21 * (K0 * r ^ 2) = (K0 * x ^ 21) * r ^ 2 := by ring
    rw [e1, one_mul] at h
    exact (lt_of_mul_lt_mul_right h (by positivity)).le
  have hrl : r ^ l = b ^ 20 / a ^ 21 := by
    rw [hr_def, ha_def, hb_def, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm 20 l, mul_comm 21 l]
  have hX : X ^ 21 ≤ (b / 32) ^ 20 := by
    have e1 : X ^ 21 = a ^ 21 * (K0 * x ^ 21) / 32 ^ 20 := by
      rw [hX_def, hK0_def]; ring
    have e2 : (b / 32) ^ 20 = a ^ 21 * r ^ l / 32 ^ 20 := by
      rw [hrl]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk2 (by positivity))
      (by positivity)
  have hb : (6 : ℝ) ^ l / 32 = b / 32 := by rw [hb_def]
  calc Real.log N ^ 21 ≤ X ^ 21 := pow_le_pow_left₀ hlog0 hlogX 21
    _ ≤ (b / 32) ^ 20 := hX
    _ ≤ _ := pow_le_pow_left₀ (by rw [← hb]; positivity) (hb ▸ hmean) 20

/-- The same bound with a real exponent: `(log N)^(21/20) ≤ E τ` once `N` is large. -/
theorem exists_log_rpow_le_mean_time {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 416) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ τ : Finset (Fin N) → ℕ,
      (∀ Φ, anyons (step^[τ Φ] (emb Φ)) = ∅) →
      Real.log N ^ ((21 : ℝ) / 20) ≤ ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ := by
  obtain ⟨N₀, h⟩ := exists_log_pow_le_mean_time hp0 hp
  refine ⟨max N₀ 1, fun N hN τ hτ => ?_⟩
  have hw : ∀ Φ, 0 ≤ faultWeight (fun _ : Fin N => p) Φ :=
    faultWeight_nonneg (fun _ => hp0.le) (fun _ => by linarith)
  have hS : 0 ≤ ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ :=
    Finset.sum_nonneg fun Φ _ => mul_nonneg (hw Φ) (by positivity)
  have hlog0 : 0 ≤ Real.log N :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have h1 := h N ((le_max_left _ _).trans hN) τ hτ
  set S := ∑ Φ, faultWeight (fun _ : Fin N => p) Φ * τ Φ
  have e1 : Real.log N ^ ((21 : ℝ) / 20) = (Real.log N ^ 21) ^ ((1 : ℝ) / 20) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]; norm_num
  have e2 : S = (S ^ 20) ^ ((1 : ℝ) / 20) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  rw [e1, e2]
  exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)

end LakeInf
