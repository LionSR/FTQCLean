/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.MeanInequalitiesPow
import FTQCLean.Quantum.Code.HammingBound.CrudeBases

/-!
# Bias on a quaternary sphere

Normalize the quaternary Krawtchouk polynomial by the number of
errors of weight `t`. This is the expectation of the commutation
sign with a fixed word of weight `b`. The resulting three-term
recurrence permits a geometric lower bound with base approaching
`1 − 4b/(3n)` at small radius. In particular a check meeting few
sites produces little information even at growing radius.
-/

open QHBCrude

noncomputable section

namespace QCode.Sphere

variable {n b t i : ℕ}

/-- Signed bias of one parity on the uniform weight-`t` sphere. -/
def bias (n b t : ℕ) : ℝ := (krawtchouk 3 n t b : ℝ) / w t n

theorem w_pos (ht : t ≤ n) : 0 < w t n := Nat.mul_pos (by positivity) (Nat.choose_pos ht)

@[simp] theorem bias_zero (n b : ℕ) : bias n b 0 = 1 := by
  simp [bias, w, krawtchouk_zero_left]

theorem w_mul_bias (hb : b ≤ n) (ht : t ≤ n) :
    (w t n : ℝ) * bias n b t = kp (n - b) b t := by
  have hp : (0 : ℝ) < w t n := by exact_mod_cast w_pos ht
  rw [bias, mul_div_cancel₀ _ hp.ne', kp_eq_krawtchouk, Nat.sub_add_cancel hb]

theorem bias_one (hn : 0 < n) (hb : b ≤ n) :
    3 * (n : ℝ) * bias n b 1 = 3 * n - 4 * b := by
  have hh := w_mul_bias hb (show 1 ≤ n from hn)
  rw [kp_one] at hh
  simp only [w, pow_one, Nat.choose_one_right] at hh
  push_cast [Nat.cast_sub hb] at hh
  linarith

private theorem w_real (hi : i ≤ n) :
    (w (i + 1) n : ℝ) * (i + 1) = 3 * (n - (i : ℝ)) * w i n := by
  have hh := congrArg (Nat.cast (R := ℝ)) (w_succ_mul i n)
  push_cast [Nat.cast_sub hi] at hh
  exact hh

/-- The recurrence for normalized sign sums. -/
theorem bias_recurrence (hb : b ≤ n) (hi : i + 2 ≤ n) :
    3 * ((n : ℝ) - (i + 1)) * bias n b (i + 2) =
      (3 * n - 4 * b - 2 * (i + (1 : ℝ))) * bias n b (i + 1) -
        (i + 1) * bias n b i := by
  have hp : (0 : ℝ) < w (i + 1) n := by exact_mod_cast w_pos (by omega : i + 1 ≤ n)
  have hr := congrArg (Int.cast (R := ℝ)) (kp_recurrence (n - b) b i)
  push_cast [Nat.cast_sub hb] at hr
  rw [← w_mul_bias hb hi, ← w_mul_bias hb (by omega : i + 1 ≤ n),
    ← w_mul_bias hb (by omega : i ≤ n)] at hr
  have h₀ := w_real (by omega : i ≤ n)
  have h₁ := w_real (by omega : i + 1 ≤ n)
  push_cast at h₁
  apply mul_left_cancel₀ hp.ne'
  linear_combination hr - bias n b (i + 2) * h₁ + bias n b i * h₀

/-- A version of the recurrence that works on either side of the
central band. Negative biases are also costly. -/
private theorem abs_step (hb : b ≤ n) (hi : i + 2 ≤ n) :
    |3 * (n : ℝ) - 4 * b| * |bias n b (i + 1)| ≤
      3 * ((n : ℝ) - (i + 1)) * |bias n b (i + 2)| +
      2 * (i + (1 : ℝ)) * |bias n b (i + 1)| + (i + 1) * |bias n b i| := by
  have hp : 0 ≤ (n : ℝ) - (i + 1) := by rify at hi; linarith
  have hr := bias_recurrence hb hi
  have he : (3 * (n : ℝ) - 4 * b) * bias n b (i + 1) =
      3 * ((n : ℝ) - (i + 1)) * bias n b (i + 2) +
      2 * (i + (1 : ℝ)) * bias n b (i + 1) + (i + 1) * bias n b i := by linarith
  rw [← abs_mul, he]
  refine (abs_add_le _ _).trans (add_le_add (le_trans (abs_add_le _ _) ?_) ?_)
  · rw [abs_mul, abs_mul (2 * _), abs_of_nonneg (show 0 ≤ 3 * ((n : ℝ) - (i + 1)) by
      positivity), abs_of_nonneg (show 0 ≤ 2 * (i + (1 : ℝ)) by positivity)]
  rw [abs_mul, abs_of_nonneg (show 0 ≤ i + (1 : ℝ) by positivity)]

variable {q C : ℝ}

/-- **Geometric ratio test.** Pay a correction proportional to
`t(1-q)`, which vanishes in the constant-sign limit. -/
theorem ratio (ht : t ≤ n) (hb : b ≤ n) (hq' : q ≤ 1)
    (hc : 0 ≤ C) (hcq : 1 ≤ C * q)
    (hd : 3 * (n : ℝ) * q + t * (1 - q) * (3 + C) ≤ |3 * (n : ℝ) - 4 * b|)
    (hi : i < t) : q * |bias n b i| ≤ |bias n b (i + 1)| := by
  have hd' (j : ℕ) (hjt : j ≤ t) :
      3 * (n : ℝ) * q + j * (1 - q) * (3 + C) ≤ |3 * (n : ℝ) - 4 * b| := by
    refine le_trans ?_ hd
    gcongr
  induction i with
  | zero =>
    have hn : 0 < n := by omega
    have hh := hd' 0 (Nat.zero_le _)
    rw [← bias_one hn hb, abs_mul, abs_of_pos (by positivity : 0 < 3 * (n : ℝ))] at hh
    simp only [bias_zero, abs_one, mul_one]
    apply le_of_mul_le_mul_left _ (show 0 < 3 * (n : ℝ) by positivity)
    simpa using hh
  | succ i ih =>
    have hk := ih (by omega)
    have hu : |bias n b i| ≤ (1 + C * (1 - q)) * |bias n b (i + 1)| := by
      have h₀ : 1 ≤ (1 + C * (1 - q)) * q := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hq') (sub_nonneg.mpr hcq)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 1 + C * (1 - q)))
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (abs_nonneg _) h₀
    have h₁ := mul_le_mul_of_nonneg_right (hd' (i + 1) hi.le) (abs_nonneg (bias n b (i + 1)))
    push_cast at h₁
    have h₂ := h₁.trans (abs_step hb (by omega : i + 2 ≤ n))
    have h₃ := mul_le_mul_of_nonneg_left hu (show 0 ≤ i + (1 : ℝ) by positivity)
    have hp : (0 : ℝ) < 3 * ((n : ℝ) - (i + 1)) := by rify at hi ht; linarith
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₂, h₃]

/-- A lower bound for the absolute bias up to the specified radius. -/
theorem pow_le_abs_bias (ht : t ≤ n) (hb : b ≤ n) (hq : 0 < q) (hq' : q ≤ 1)
    (hc : 0 ≤ C) (hcq : 1 ≤ C * q)
    (hd : 3 * (n : ℝ) * q + t * (1 - q) * (3 + C) ≤ |3 * (n : ℝ) - 4 * b|) :
    q ^ t ≤ |bias n b t| := by
  suffices ∀ i ≤ t, q ^ i ≤ |bias n b i| from this _ le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) hq.le).trans (ratio ht hb hq' hc hcq hd hi)

/-- Width of the linear part of the bound. Larger `C` reduces the
tail `(1/C)^t` at the expense of some width. -/
def width (n t : ℕ) (C : ℝ) := 3 * n - (3 + C) * t

/-- How far the row lies outside a central band, normalized to
equal one for the empty row. -/
def outside (n t b : ℕ) (C : ℝ) :=
  max 0 ((|3 * (n : ℝ) - 4 * b| - (3 + C) * t) / width n t C)

theorem outside_pow_le (ht : t ≤ n) (hb : b ≤ n) (hc : 0 < C) (hp : 0 < width n t C) :
    outside n t b C ^ t ≤ |bias n b t| + C⁻¹ ^ t := by
  rcases le_total (outside n t b C) C⁻¹ with h | h
  · exact (pow_le_pow_left₀ (le_max_left _ _) h t).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hq := lt_of_lt_of_le (inv_pos.mpr hc) h
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ C⁻¹ ^ t))
  refine pow_le_abs_bias ht hb hq ?_ hc.le ?_ ?_
  · rw [outside, max_le_iff]
    refine ⟨zero_le_one, (div_le_iff₀ hp).mpr ?_⟩
    rw [one_mul, width, sub_le_sub_iff_right]
    rify at hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hc).mp h
  · unfold outside at hq ⊢
    have hpos := (lt_max_iff.mp hq).resolve_left (lt_irrefl _)
    rw [max_eq_right hpos.le]
    have he := mul_div_cancel₀ (|3 * (n : ℝ) - 4 * b| - (3 + C) * t) hp.ne'
    unfold width at he ⊢
    linarith only [he]

open Finset

/-- **Whole-list inequality.** A large average absolute deviation
of row weights from `3n/4` forces a large average absolute bias.
This also applies when the deviations have different signs. -/
theorem mean_bias {κ : Type*} [Fintype κ] (B : κ → ℕ) (hr : 0 < Fintype.card κ)
    (ht : t ≤ n) (hb : ∀ j, B j ≤ n) (hc : 0 < C) (hp : 0 < width n t C)
    (hq : 0 ≤ q) (hd : Fintype.card κ * (width n t C * q + (3 + C) * t) ≤
      ∑ j, |3 * (n : ℝ) - 4 * B j|) :
    Fintype.card κ * (q ^ t - C⁻¹ ^ t) ≤ ∑ j, |bias n (B j) t| := by
  let z (j : κ) := outside n t (B j) C
  let r : ℝ := Fintype.card κ
  have hr' : 0 < r := by unfold r; positivity
  have hs : r * q ≤ ∑ j, z j := by
    have hu : ∑ j, (|3 * (n : ℝ) - 4 * B j| - (3 + C) * t) ≤
        ∑ j, z j * width n t C := by
      refine sum_le_sum (fun j _ => ?_)
      rw [← div_le_iff₀ hp]
      exact le_max_right _ _
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul] at hu
    apply le_of_mul_le_mul_right _ hp
    unfold r
    linarith only [hd, hu]
  have hpow : r * q ^ t ≤ ∑ j, z j ^ t := by
    have hj := Real.pow_arith_mean_le_arith_mean_pow univ (fun _ => r⁻¹) z
      (fun _ _ => by positivity) (by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ hr'.ne') (fun _ _ => le_max_left _ _) t
    rw [← mul_sum, ← mul_sum] at hj
    rw [← le_inv_mul_iff₀ hr']
    exact (pow_le_pow_left₀ hq ((le_inv_mul_iff₀ hr').mpr hs) _).trans hj
  have hh := hpow.trans (sum_le_sum fun j _ => outside_pow_le ht (hb j) hc hp)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hh
  unfold r at hh
  linarith

/-- The normalized output bias allowed by packing `1 - ε` of a
sphere into `r` bits. The square root term is the entropy slack. -/
def budget (n t r : ℕ) (C ε : ℝ) :=
  C⁻¹ ^ t + ε + Real.sqrt (2 * (Real.log 2 - Real.log ((1 - ε) * w t n) / r))

theorem budget_pos {r : ℕ} {ε : ℝ} (hc : 0 < C) (he : 0 ≤ ε) :
    0 < budget n t r C ε := by
  unfold budget
  positivity

/-- The `t`-th root of the bias budget. -/
def root (n t r : ℕ) (C ε : ℝ) := Real.exp (Real.log (budget n t r C ε) / t)

theorem le_root {r : ℕ} {ε : ℝ} (ht : 0 < t)
    (hq : q ^ t ≤ budget n t r C ε) : q ≤ root n t r C ε := by
  have hp : (0 : ℝ) < t := by positivity
  rcases le_or_gt q 0 with h | h
  · exact h.trans (Real.exp_pos _).le
  have hh := Real.log_le_log (pow_pos h t) hq
  rw [Real.log_pow, mul_comm] at hh
  rw [root, ← Real.log_le_iff_le_exp h]
  exact (le_div_iff₀ hp).mpr hh

end QCode.Sphere
