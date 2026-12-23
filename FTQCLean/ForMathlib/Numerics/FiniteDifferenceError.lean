/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Truncation errors of finite-difference formulas

For a function with bounded higher derivatives we bound the errors of the three basic
difference quotients:

* `forward_error`: `|(f(x+h) - f(x))/h - f'(x)| ≤ M h / 2` when `|f''| ≤ M`;
* `central_error`: `|(f(x+h) - f(x-h))/(2h) - f'(x)| ≤ M h² / 6` when `|f'''| ≤ M`;
* `second_difference_error`: `|(f(x+h) - 2 f(x) + f(x-h))/h² - f''(x)| ≤ M h² / 12` when
  `|f''''| ≤ M`.

The constants are sharp (take `f` a polynomial of the relevant degree). These are the local
truncation errors behind the consistency orders of the schemes in `DiscretePoisson`,
`HeatScheme` and `AdvectionScheme`.

**Method.** No Taylor expansion with remainder is needed: the error is the last of a chain of
functions `φ` with `φ(0) = 0` whose derivatives are the previous ones, and the elementary
`growth` lemma, `|φ'(t)| ≤ C tᵏ` on `[0, h]` ⇒ `|φ(h)| ≤ C h^(k+1)/(k+1)` (a consequence of the
mean value inequality), is applied once per derivative.

## References

* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  §1.1–1.2 (SIAM, 2007).
-/

open Set

namespace FiniteDifferenceError

theorem growth {φ φ' : ℝ → ℝ} {C h : ℝ} {k : ℕ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (h0 : φ 0 = 0) (hh : 0 ≤ h) (hb : ∀ t ∈ Icc 0 h, |φ' t| ≤ C * t ^ k) :
    |φ h| ≤ C * h ^ (k + 1) / (k + 1) := by
  have hpow : ∀ t, HasDerivAt (fun t => C * t ^ (k + 1) / (k + 1)) (C * t ^ k) t := by
    intro t
    have := ((hasDerivAt_pow (k + 1) t).const_mul C).div_const ((k : ℝ) + 1)
    convert this using 1
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → σ * φ h ≤ C * h ^ (k + 1) / (k + 1) := by
    intro σ hσ
    have hd : ∀ t, HasDerivAt (fun t => C * t ^ (k + 1) / (k + 1) - σ * φ t)
        (C * t ^ k - σ * φ' t) t := fun t => (hpow t).sub ((hφ t).const_mul σ)
    have hmono : MonotoneOn (fun t => C * t ^ (k + 1) / (k + 1) - σ * φ t) (Icc 0 h) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      · exact fun t _ => (hd t).continuousAt.continuousWithinAt
      · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hd t).deriv]
        have hb' := hb t (Ioo_subset_Icc_self ht)
        rcases hσ with rfl | rfl
        · linarith [le_abs_self (φ' t)]
        · linarith [neg_abs_le (φ' t)]
    have := hmono ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩ hh
    simp only [h0, mul_zero, sub_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_div] at this
    linarith
  rcases le_or_gt 0 (φ h) with hp | hn
  · rw [abs_of_nonneg hp]; simpa using key 1 (Or.inl rfl)
  · rw [abs_of_neg hn]; simpa using key (-1) (Or.inr rfl)

/-- `growth` on the whole interval. -/
theorem growth_on {φ φ' : ℝ → ℝ} {C h : ℝ} {k : ℕ} (hφ : ∀ t, HasDerivAt φ (φ' t) t)
    (h0 : φ 0 = 0) (hb : ∀ t ∈ Icc 0 h, |φ' t| ≤ C * t ^ k) :
    ∀ t ∈ Icc 0 h, |φ t| ≤ C * t ^ (k + 1) / (k + 1) :=
  fun _ ht => growth hφ h0 ht.1 fun s hs => hb s ⟨hs.1, hs.2.trans ht.2⟩

variable {f f' f'' f''' f'''' : ℝ → ℝ} {M : ℝ}

/-- **Forward difference**. -/
theorem forward_error (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hM : ∀ y, |f'' y| ≤ M) (x : ℝ) {h : ℝ} (hh : 0 < h) :
    |(f (x + h) - f x) / h - f' x| ≤ M * h / 2 := by
  have h1 := growth_on (φ := fun t => f' (x + t) - f' x) (φ' := fun t => f'' (x + t))
    (C := M) (k := 0) (h := h)
    (fun t => ((hf' (x + t)).comp_const_add x t).sub_const _) (by simp)
    (fun t _ => by simpa using hM (x + t))
  have h2 := growth_on (φ := fun t => f (x + t) - f x - t * f' x)
    (φ' := fun t => f' (x + t) - f' x) (C := M) (k := 1) (h := h)
    (fun t => by
      have := (((hf (x + t)).comp_const_add x t).sub_const (f x)).sub
        ((hasDerivAt_id t).mul_const (f' x))
      convert this using 1
      · funext s; simp
      · ring)
    (by simp) (fun t ht => by simpa using h1 t ht)
  have h3 := h2 h ⟨hh.le, le_rfl⟩
  have : (f (x + h) - f x) / h - f' x = (f (x + h) - f x - h * f' x) / h := by
    field_simp
  rw [this, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  norm_num at h3
  nlinarith

/-- **Central difference**. -/
theorem central_error (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (hf'' : ∀ y, HasDerivAt f'' (f''' y) y) (hM : ∀ y, |f''' y| ≤ M) (x : ℝ) {h : ℝ}
    (hh : 0 < h) : |(f (x + h) - f (x - h)) / (2 * h) - f' x| ≤ M * h ^ 2 / 6 := by
  have ha := growth_on (φ := fun t => f'' (x + t) - f'' (x - t))
    (φ' := fun t => f''' (x + t) + f''' (x - t)) (C := 2 * M) (k := 0) (h := h)
    (fun t => by
      have := ((hf'' (x + t)).comp_const_add x t).sub ((hf'' (x - t)).comp_const_sub x t)
      convert this using 1
      ring)
    (by simp)
    (fun t _ => by
      simp only [pow_zero, mul_one]
      have := abs_add_le (f''' (x + t)) (f''' (x - t))
      linarith [hM (x + t), hM (x - t)])
  have hb := growth_on (φ := fun t => f' (x + t) + f' (x - t) - 2 * f' x)
    (φ' := fun t => f'' (x + t) - f'' (x - t)) (C := 2 * M) (k := 1) (h := h)
    (fun t => by
      have := (((hf' (x + t)).comp_const_add x t).add
        ((hf' (x - t)).comp_const_sub x t)).sub_const (2 * f' x)
      convert this using 1)
    (by ring) (fun t ht => by simpa using ha t ht)
  have hg := growth_on (φ := fun t => f (x + t) - f (x - t) - 2 * t * f' x)
    (φ' := fun t => f' (x + t) + f' (x - t) - 2 * f' x) (C := M) (k := 2) (h := h)
    (fun t => by
      have := (((hf (x + t)).comp_const_add x t).sub ((hf (x - t)).comp_const_sub x t)).sub
        (((hasDerivAt_id t).const_mul 2).mul_const (f' x))
      convert this using 1
      · funext s; simp
      · ring)
    (by simp) (fun t ht => by
      have := hb t ht
      norm_num at this
      linarith)
  have h3 := hg h ⟨hh.le, le_rfl⟩
  have : (f (x + h) - f (x - h)) / (2 * h) - f' x =
      (f (x + h) - f (x - h) - 2 * h * f' x) / (2 * h) := by
    field_simp
  rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h), div_le_iff₀ (by positivity)]
  norm_num at h3
  nlinarith

/-- **Second difference**. -/
theorem second_difference_error (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : ∀ y, HasDerivAt f' (f'' y) y) (hf'' : ∀ y, HasDerivAt f'' (f''' y) y)
    (hf''' : ∀ y, HasDerivAt f''' (f'''' y) y) (hM : ∀ y, |f'''' y| ≤ M) (x : ℝ) {h : ℝ}
    (hh : 0 < h) :
    |(f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - f'' x| ≤ M * h ^ 2 / 12 := by
  have ha := growth_on (φ := fun t => f''' (x + t) - f''' (x - t))
    (φ' := fun t => f'''' (x + t) + f'''' (x - t)) (C := 2 * M) (k := 0) (h := h)
    (fun t => by
      have := ((hf''' (x + t)).comp_const_add x t).sub ((hf''' (x - t)).comp_const_sub x t)
      convert this using 1
      ring)
    (by simp)
    (fun t _ => by
      simp only [pow_zero, mul_one]
      have := abs_add_le (f'''' (x + t)) (f'''' (x - t))
      linarith [hM (x + t), hM (x - t)])
  have hb := growth_on (φ := fun t => f'' (x + t) + f'' (x - t) - 2 * f'' x)
    (φ' := fun t => f''' (x + t) - f''' (x - t)) (C := 2 * M) (k := 1) (h := h)
    (fun t => by
      have := (((hf'' (x + t)).comp_const_add x t).add
        ((hf'' (x - t)).comp_const_sub x t)).sub_const (2 * f'' x)
      convert this using 1)
    (by ring) (fun t ht => by simpa using ha t ht)
  have hc := growth_on (φ := fun t => f' (x + t) - f' (x - t) - 2 * t * f'' x)
    (φ' := fun t => f'' (x + t) + f'' (x - t) - 2 * f'' x) (C := M) (k := 2) (h := h)
    (fun t => by
      have := (((hf' (x + t)).comp_const_add x t).sub ((hf' (x - t)).comp_const_sub x t)).sub
        (((hasDerivAt_id t).const_mul 2).mul_const (f'' x))
      convert this using 1
      · funext s; simp
      · ring)
    (by simp) (fun t ht => by
      have := hb t ht
      norm_num at this
      linarith)
  have hs := growth_on (φ := fun t => f (x + t) - 2 * f x + f (x - t) - t ^ 2 * f'' x)
    (φ' := fun t => f' (x + t) - f' (x - t) - 2 * t * f'' x) (C := M / 3) (k := 3) (h := h)
    (fun t => by
      have := ((((hf (x + t)).comp_const_add x t).sub_const (2 * f x)).add
        ((hf (x - t)).comp_const_sub x t)).sub ((hasDerivAt_pow 2 t).mul_const (f'' x))
      convert this using 1
      norm_num
      ring)
    (by norm_num; ring) (fun t ht => by
      have := hc t ht
      norm_num at this
      linarith)
  have h3 := hs h ⟨hh.le, le_rfl⟩
  have : (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 - f'' x =
      (f (x + h) - 2 * f x + f (x - h) - h ^ 2 * f'' x) / h ^ 2 := by
    field_simp
  rw [this, abs_div, abs_of_pos (by positivity : (0 : ℝ) < h ^ 2), div_le_iff₀ (by positivity)]
  norm_num at h3
  nlinarith

end FiniteDifferenceError
