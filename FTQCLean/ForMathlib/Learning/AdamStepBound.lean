/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.EMA
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev

/-!
# Adam's effective step size is bounded

Adam keeps the moving averages `m_t = EMA_{β₁}(g)_t` and `v_t = EMA_{β₂}(g²)_t` (see
`FTQCLean.ForMathlib.Learning.EMA`) and steps by `α m_t / (√v_t + ε)`.

* `sq_ema_le`: if `β₁² < β₂ < 1` then `m_t² ≤ (1 - β₁)² / ((1 - β₂)(1 - β₁²/β₂)) · v_t`, by
  Cauchy–Schwarz after splitting `β₁^k = (β₁/√β₂)^k · (√β₂)^k`.
* `abs_ema_le`: `|m_t| ≤ C √v_t`, so every coordinate of the Adam update is at most `α C`
  whatever the scale of the gradients (the "trust region" property of Kingma–Ba §2.1).

## References

* D. P. Kingma, J. Ba, *Adam: a method for stochastic optimization*, ICLR 2015, §2.1.
* S. J. Reddi, S. Kale, S. Kumar, *On the convergence of Adam and beyond*, ICLR 2018, Lemma 2.
-/

open Finset

namespace AdamStepBound

open EMA

variable {β₁ β₂ : ℝ}

theorem sum_geom_le {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1) (t : ℕ) :
    ∑ s ∈ range t, γ ^ (t - 1 - s) ≤ 1 / (1 - γ) := by
  have := sum_weights γ t
  rw [le_div_iff₀ (by linarith), mul_comm]
  have : 0 ≤ γ ^ t := pow_nonneg h0 t
  linarith

/-- **Adam's first moment is controlled by its second moment**: if `β₁² < β₂ < 1` then
`m_t² ≤ (1 - β₁)² / ((1 - β₂)(1 - β₁²/β₂)) · v_t`. -/
theorem sq_ema_le (hβ₂ : β₂ < 1) (hγ : β₁ ^ 2 < β₂) (g : ℕ → ℝ) (t : ℕ) :
    ema β₁ g t ^ 2 ≤
      (1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂)) * ema β₂ (fun s => g s ^ 2) t := by
  have hβ₂0 : 0 < β₂ := lt_of_le_of_lt (sq_nonneg β₁) hγ
  set r := Real.sqrt β₂ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hβ₂0
  have hr2 : r ^ 2 = β₂ := Real.sq_sqrt hβ₂0.le
  set γ := β₁ ^ 2 / β₂
  have hγ0 : 0 ≤ γ := div_nonneg (sq_nonneg _) hβ₂0.le
  have hγ1 : γ < 1 := (div_lt_one hβ₂0).2 hγ
  rw [ema_eq, ema_eq]
  have hcs := sum_mul_sq_le_sq_mul_sq (range t) (fun s => (β₁ / r) ^ (t - 1 - s))
    (fun s => r ^ (t - 1 - s) * g s)
  have hl : ∀ s ∈ range t, (β₁ / r) ^ (t - 1 - s) * (r ^ (t - 1 - s) * g s) =
      β₁ ^ (t - 1 - s) * g s := fun s _ => by
    rw [← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hr0.ne']
  have ha : ∀ s ∈ range t, ((β₁ / r) ^ (t - 1 - s)) ^ 2 = γ ^ (t - 1 - s) := fun s _ => by
    rw [← pow_mul, mul_comm, pow_mul, div_pow, hr2]
  have hb : ∀ s ∈ range t, (r ^ (t - 1 - s) * g s) ^ 2 = β₂ ^ (t - 1 - s) * g s ^ 2 :=
    fun s _ => by rw [mul_pow, ← pow_mul, mul_comm (t - 1 - s), pow_mul, hr2]
  rw [sum_congr rfl hl, sum_congr rfl ha, sum_congr rfl hb] at hcs
  have hgeom := sum_geom_le hγ0 hγ1 t
  have hv : 0 ≤ ∑ s ∈ range t, β₂ ^ (t - 1 - s) * g s ^ 2 :=
    sum_nonneg fun s _ => mul_nonneg (pow_nonneg hβ₂0.le _) (sq_nonneg _)
  have h1 : 0 < 1 - β₂ := by linarith
  have h2 : 0 < 1 - γ := by linarith
  calc ((1 - β₁) * ∑ s ∈ range t, β₁ ^ (t - 1 - s) * g s) ^ 2
      = (1 - β₁) ^ 2 * (∑ s ∈ range t, β₁ ^ (t - 1 - s) * g s) ^ 2 := by ring
    _ ≤ (1 - β₁) ^ 2 * ((1 / (1 - γ)) * ∑ s ∈ range t, β₂ ^ (t - 1 - s) * g s ^ 2) := by
        gcongr
        exact hcs.trans (mul_le_mul_of_nonneg_right hgeom hv)
    _ = (1 - β₁) ^ 2 / ((1 - β₂) * (1 - γ)) *
          ((1 - β₂) * ∑ s ∈ range t, β₂ ^ (t - 1 - s) * g s ^ 2) := by
        field_simp

/-- **Adam's effective step is bounded**: `|m_t| ≤ C √v_t` with
`C = (1 - β₁) / √((1 - β₂)(1 - β₁²/β₂))`, so each coordinate of the update `α m_t / (√v_t + ε)`
has size at most `α C`, independently of the gradient scale. -/
theorem abs_ema_le (hβ₁' : β₁ ≤ 1) (hβ₂ : β₂ < 1) (hγ : β₁ ^ 2 < β₂)
    (g : ℕ → ℝ) (t : ℕ) :
    |ema β₁ g t| ≤ (1 - β₁) / Real.sqrt ((1 - β₂) * (1 - β₁ ^ 2 / β₂)) *
      Real.sqrt (ema β₂ (fun s => g s ^ 2) t) := by
  have hβ₂0 : 0 < β₂ := lt_of_le_of_lt (sq_nonneg β₁) hγ
  have hD : 0 < (1 - β₂) * (1 - β₁ ^ 2 / β₂) :=
    mul_pos (by linarith) (by have := (div_lt_one hβ₂0).2 hγ; linarith)
  have h := sq_ema_le hβ₂ hγ g t
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt (ema β₁ g t ^ 2)
      ≤ Real.sqrt ((1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂)) *
          ema β₂ (fun s => g s ^ 2) t) := Real.sqrt_le_sqrt h
    _ = _ := by
        rw [Real.sqrt_mul (div_nonneg (sq_nonneg _) hD.le), Real.sqrt_div (sq_nonneg _),
          Real.sqrt_sq (by linarith)]

end AdamStepBound
