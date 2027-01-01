/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.IndependentConverse
import FTQCLean.FT.CircuitMemory.Depolarizing

/-!
# Necessary resources for independent leakage

At target `2⁻ᵏ`, a side can be ruled out by an integer test involving
powers only of order the side, regardless of the number of rounds.
The bit bound makes the joint dependence on rate, lifetime and demand
explicit. These are consequences of the independent-window converse.
-/

namespace Toric.Extraction.Leakage

variable {L T ℓ m k b a : ℕ} {p : ℝ} {hL : 2 ≤ L} {f : Bool}

/-- The full or final partial windows counted by the upper bound. -/
def windows (T m : ℕ) := (T + m - 1) / m

/-- Precision plus the cost in bits of the number of time windows. -/
def demand (T m k : ℕ) := k + Nat.clog 2 (windows T m)

theorem windows_pos (hm : 1 ≤ m) (hT : 1 ≤ T) : 1 ≤ windows T m :=
  (Nat.le_div_iff_mul_le hm).mpr (by omega)

theorem windows_le_rows (hL : 2 ≤ L) (hm : 2 ≤ m) (hT : m ≤ T) :
    windows T m ≤ L * ((T - 1) / (m - 1)) := by
  have h : 1 ≤ (T - 1) / (m - 1) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < m - 1)).mpr (by omega)
  calc
    _ = (T - 1) / m + 1 := by
      rw [windows, show T + m - 1 = T - 1 + m by omega, Nat.add_div_right _ (by omega)]
    _ ≤ (T - 1) / (m - 1) + 1 :=
      Nat.add_le_add_right (Nat.div_le_div_left (by omega) (by omega)) _
    _ ≤ 2 * ((T - 1) / (m - 1)) := by omega
    _ ≤ _ := Nat.mul_le_mul_right _ hL

private theorem target_small (hk : 2 ≤ k) : (1 : ℝ) / 2 ^ k < 15 / 32 := by
  have : (2 : ℝ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  exact (one_div_le_one_div_of_le (by norm_num) this).trans_lt (by norm_num)

/-- A rational test with any convenient lower bound on the group
hit probability. It keeps the spatial prefactor and the saturation term. -/
theorem IndependentAt.budget (h : IndependentAt hL T ℓ f p (1 / 2 ^ k))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 2 ≤ k)
    (hm : 1 ≤ m) (ht : m + 1 ≤ T) (hl : m + 1 ≤ ℓ)
    {q : ℝ} (hq : 0 ≤ q) (hlo : q ≤ 1 - (1 - p) ^ m) :
    (L * ((T - 1) / m) : ℕ) * q ^ exponent f L * ((2 : ℝ) ^ k - 2) ≤ 2 := by
  let n := L * ((T - 1) / m)
  let d := exponent f L
  have hu : q ≤ 1 := hlo.trans (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp') _))
  have hq' := CSSExtraction.frac_le_one_sub_pow (pow_nonneg hq d) (pow_le_one₀ hq hu) n
  have hx : n * q ^ d / (1 + n * q ^ d) / 2 ≤ (1 : ℝ) / 2 ^ k := by
    refine le_trans ?_ (h.power_le hp hp' (target_small hk) hm ht hl)
    refine div_le_div_of_nonneg_right (hq'.trans (sub_le_sub_left ?_ _)) (by norm_num)
    exact pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ (hq.trans hlo)
      (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hp') _)))) (sub_le_sub_left
      (pow_le_pow_left₀ hq hlo d) _) _
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)] at hx
  change n * q ^ d * ((2 : ℝ) ^ k - 2) ≤ 2
  linarith only [hx]

/-- Necessary integer test at per-round rate `a/b` and effective
lifetime `m`. The exponent is linear in side and independent of `T`. -/
def Necessary (f : Bool) (a b T m k L : ℕ) : Prop :=
  L * ((T - 1) / (m - 1)) * ((m - 1) * a) ^ exponent f L * (2 ^ k - 2) ≤
    2 * (b + (m - 1) * a) ^ exponent f L

instance (f : Bool) (a b T m k L : ℕ) : Decidable (Necessary f a b T m k L) :=
  by unfold Necessary; infer_instance

theorem IndependentAt.necessary (h : IndependentAt hL T ℓ f ((a : ℝ) / b) (1 / 2 ^ k))
    (hb : 0 < b) (hab : a ≤ b) (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : m ≤ T) (hl : m ≤ ℓ) :
    Necessary f a b T m k L := by
  have hp : 0 ≤ (a : ℝ) / b := by positivity
  have hp' : (a : ℝ) / b ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hab)
  have hlo := CSSExtraction.frac_le_one_sub_pow hp hp' (m - 1)
  have he : ((m - 1 : ℕ) : ℝ) * (a / (b : ℝ)) /
      (1 + (m - 1 : ℕ) * (a / (b : ℝ))) =
      ((m - 1 : ℕ) * a : ℝ) / (b + (m - 1 : ℕ) * (a : ℝ)) := by
    field_simp
  rw [he] at hlo
  have hx := h.budget hp hp' hk (by omega : 1 ≤ m - 1) (by omega) (by omega)
    (by positivity) hlo
  rw [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hx
  have hc : 2 ≤ 2 ^ k := (show 2 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) hk)
  unfold Necessary
  exact_mod_cast hx

private theorem bit_bound {W d r : ℕ} (hw : 1 ≤ W) (hk : 2 ≤ k)
    (h : (W : ℝ) * (1 / 2 ^ r) ^ d * (2 ^ k - 2 : ℝ) ≤ 2) :
    k + Nat.clog 2 W ≤ r * d + 2 := by
  have hk' : (4 : ℝ) ≤ 2 ^ k := (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans
    (pow_le_pow_right₀ (by norm_num) hk)
  have h' : (W : ℝ) * (1 / 2 ^ r) ^ d * 2 ^ k ≤ 4 := by
    have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ^ k ≤ 2 * (2 ^ k - 2 : ℝ) by linarith)
      (show 0 ≤ (W : ℝ) * (1 / 2 ^ r) ^ d by positivity)
    linarith only [this, h]
  rw [one_div_pow, ← pow_mul, ← mul_div_assoc, mul_one, div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), mul_comm (4 : ℝ), show (4 : ℝ) = 2 ^ 2 by norm_num,
    ← pow_add] at h'
  have hW : W * 2 ^ k ≤ 2 ^ (r * d + 2) := by exact_mod_cast h'
  have hkd := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ hw).trans hW)
  have : Nat.clog 2 W ≤ r * d + 2 - k := by
    apply Nat.clog_le_of_le_pow
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ k)
    rw [← pow_add, Nat.sub_add_cancel hkd]
    exact hW
  omega

/-- Necessary joint precision and lifetime budget, in bits, when the
effective per-wire rate is at least `2⁻ᵇ`. -/
theorem IndependentAt.bits_le (h : IndependentAt hL T ℓ f p (1 / 2 ^ k))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : 2 ≤ k) (hm : 2 ≤ m) (ht : m ≤ T) (hl : m ≤ ℓ)
    (hb : 1 / 2 ^ b ≤ (m : ℝ) * p) :
    demand T m k ≤ (b + 2) * exponent f L + 2 := by
  have hpow : (1 : ℝ) / 2 ^ b ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  have hm' : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (m - 1))
  let a := (m - 1 : ℕ) * p
  have ha : 1 / 2 ^ b ≤ 2 * a := hb.trans (by unfold a; rw [← mul_assoc]; gcongr)
  have hlo : 1 / 2 ^ (b + 2) ≤ 1 - (1 - p) ^ (m - 1) := by
    refine le_trans ?_ (CSSExtraction.frac_le_one_sub_pow hp hp' (m - 1))
    change 1 / 2 ^ (b + 2) ≤ a / (1 + a)
    have ha' : 0 ≤ a := by unfold a; positivity
    rw [pow_add, ← div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hpow ha']
  have hc := h.budget hp hp' hk (by omega : 1 ≤ m - 1) (by omega) (by omega)
    (by positivity) hlo
  have hw := windows_le_rows hL hm ht
  exact (Nat.add_le_add_left (Nat.clog_mono_right 2 hw) _).trans
    (bit_bound ((windows_pos (by omega) (by omega)).trans hw) hk hc)

end Toric.Extraction.Leakage
