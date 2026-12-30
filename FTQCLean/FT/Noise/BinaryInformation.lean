/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared posterior bias of a logical bit

A finite comparison for a symmetric binary experiment. Give an observer
the record `obs` and ask for a sign `f`. The mean square of its posterior
expectation is an upper bound on squared prediction advantage. Mixing two
symmetric laws with binary crossover probability `t` is bounded by the
experiment that reveals the branch except with erasure probability
`4 t (1 - t)`.

This is a direct quadratic proof for the decoding application, related to
the classical less-noisy comparison between a binary symmetric channel
and a binary erasure channel. It works on unnormalized tables and allows
zero-probability records. No information-theoretic comparison is assumed.
-/

open Finset

namespace BinaryInformation

variable {Ω Y : Type*} [Fintype Ω] [Fintype Y] [DecidableEq Y]

/-- Unnormalized signed mass in a record fiber. -/
noncomputable def fiber (obs : Ω → Y) (w f : Ω → ℝ) (y : Y) :=
  ∑ x with obs x = y, f x * w x

/-- Mean squared posterior bias for sign prediction from a record.
An empty fiber contributes zero. -/
noncomputable def score (obs : Ω → Y) (f w : Ω → ℝ) :=
  ∑ y, (fiber obs w f y) ^ 2 / fiber obs w 1 y

/-- Mixture of finite tables. -/
noncomputable def mix (t : ℝ) (w u : Ω → ℝ) (x : Ω) := (1 - t) * w x + t * u x

omit [Fintype Y] in
theorem fiber_mix (obs : Ω → Y) (f w u : Ω → ℝ) (t : ℝ) (y : Y) :
    fiber obs (mix t w u) f y = (1 - t) * fiber obs w f y + t * fiber obs u f y := by
  simp only [fiber, mix, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

omit [Fintype Y] in
private theorem bounds (obs : Ω → Y) {f w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hf : ∀ x, f x ^ 2 = 1) (y : Y) : |fiber obs w f y| ≤ fiber obs w 1 y := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have h₁ : |f x| = 1 := by nlinarith [sq_abs (f x), hf x, abs_nonneg (f x)]
  rw [abs_mul, abs_of_nonneg (hw _), h₁, Pi.one_apply]

theorem score_nonneg (obs : Ω → Y) (f : Ω → ℝ) {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) :
    0 ≤ score obs f w :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sum_nonneg fun x _ => by simpa using hw x)

theorem score_le_one (obs : Ω → Y) {f w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (sum : ∑ x, w x = 1) (hf : ∀ x, f x ^ 2 = 1) : score obs f w ≤ 1 := by
  have hs : ∑ y, fiber obs w 1 y = 1 := by
    unfold fiber
    rw [sum_fiberwise]
    simpa
  rw [← hs]
  refine sum_le_sum fun y _ => ?_
  have h := bounds obs hw hf y
  have hn := (abs_nonneg _).trans h
  rcases hn.eq_or_lt with hz | hz
  · rw [← hz, div_zero]
  rw [div_le_iff₀ hz, ← sq]
  exact sq_le_sq.mpr (h.trans (le_abs_self _))

private theorem tangent {a x : ℝ} (h : |x| ≤ a) (c : ℝ) : 2 * c * x - c ^ 2 * a ≤ x ^ 2 / a := by
  rcases ((abs_nonneg _).trans h).eq_or_lt with rfl | ha
  · have := abs_nonpos_iff.mp h
    simp [this]
  rw [le_div_iff₀ ha]
  nlinarith [sq_nonneg (x - c * a)]

/-- An arbitrary sign predictor can use the entire record. -/
theorem advantage_sq_le (obs : Ω → Y) {f w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (total : ∑ x, w x = 1) (hf : ∀ x, f x ^ 2 = 1)
    (predict : Y → ℝ) (hp : ∀ y, predict y ^ 2 = 1) :
    (∑ x, predict (obs x) * f x * w x) ^ 2 ≤ score obs f w := by
  let c := ∑ x, predict (obs x) * f x * w x
  have hs : ∑ y, fiber obs w 1 y = 1 := by
    unfold fiber
    rw [sum_fiberwise]
    simpa
  have hpred : ∑ y, predict y * fiber obs w f y = c := by
    unfold fiber c
    rw [← sum_fiberwise _ obs]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.mp hx).2, mul_assoc]
  calc
    _ = ∑ y, (2 * c * (predict y * fiber obs w f y) - c ^ 2 * fiber obs w 1 y) := by
      rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hpred, hs]
      change c ^ 2 = _
      ring
    _ ≤ _ := by
      refine sum_le_sum fun y _ => ?_
      have h := tangent (bounds obs hw hf y) (c * predict y)
      rw [mul_pow, hp, mul_one] at h
      exact le_trans (le_of_eq (by ring)) h

/-- Relabelling observations and changing the overall sign preserves the
squared bias. -/
theorem score_perm (obs : Ω → Y) (f w : Ω → ℝ) (e : Equiv.Perm Ω) (r : Equiv.Perm Y)
    (hobs : ∀ x, obs (e x) = r (obs x)) {s : ℝ} (hs : s ^ 2 = 1)
    (hf : ∀ x, f (e x) = s * f x) :
    score obs f (w ∘ e) = score obs f w := by
  have aux (g : Ω → ℝ) (a : ℝ) (hg : ∀ x, g (e x) = a * g x) (y : Y) :
      fiber obs w g (r y) = a * fiber obs (w ∘ e) g y := by
    unfold fiber
    rw [sum_filter, ← Equiv.sum_comp e, sum_filter, mul_sum]
    exact sum_congr rfl fun x _ => by
      simp only [hobs, Equiv.apply_eq_iff_eq, hg, mul_ite, mul_zero, Function.comp_apply, mul_assoc]
  unfold score
  conv => rhs; rw [← Equiv.sum_comp r]
  refine sum_congr rfl fun y _ => ?_
  rw [aux f s hf, aux 1 1 (fun _ => by simp), mul_pow, hs, one_mul, one_mul]

/-- A symmetry preserving the observations and negating the target removes
all predictive information. -/
theorem score_zero (obs : Ω → Y) (f w : Ω → ℝ) (e : Equiv.Perm Ω)
    (hobs : ∀ x, obs (e x) = obs x) (hf : ∀ x, f (e x) = -f x)
    (hw : ∀ x, w (e x) = w x) : score obs f w = 0 := by
  have h (y : Y) : fiber obs w f y = 0 := by
    have he : fiber obs w f y = -fiber obs w f y := by
      unfold fiber
      rw [sum_filter, ← sum_neg_distrib]
      conv => lhs; rw [← Equiv.sum_comp e]
      exact sum_congr rfl fun _ _ => by simp [hobs, hf, hw, neg_ite]
    linarith
  simp [score, h]

/-! ## Replacing a binary symmetric observation by erasure -/

/-- Dispersion of a pair of posterior means. This identity includes zero
masses, since a zero mass has zero signed mass. -/
private theorem dispersion {a b x y : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    x ^ 2 / a + y ^ 2 / b =
      (x + y) ^ 2 / (a + b) + (x * b - y * a) ^ 2 / (a * b * (a + b)) := by
  rcases ((abs_nonneg _).trans hx).eq_or_lt with ha | ha
  · subst a
    simp [abs_nonpos_iff.mp hx]
  rcases ((abs_nonneg _).trans hy).eq_or_lt with hb | hb
  · subst b
    simp [abs_nonpos_iff.mp hy]
  field_simp
  ring

private theorem mix_abs {a b x y t : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |(1 - t) * x + t * y| ≤ (1 - t) * a + t * b := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr ht')]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hy ht)

/-- One pair of fibers. The mixing preserves the total mass and shrinks
the signed determinant by `1 - 2t`, while the product of masses increases. -/
private theorem pair_bound {a b x y t : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((1 - t) * x + t * y) ^ 2 / ((1 - t) * a + t * b) +
      ((1 - (1 - t)) * x + (1 - t) * y) ^ 2 / ((1 - (1 - t)) * a + (1 - t) * b) ≤
    (1 - 4 * t * (1 - t)) * (x ^ 2 / a + y ^ 2 / b) +
      4 * t * (1 - t) * (2 * (((1 - 1 / 2) * x + 1 / 2 * y) ^ 2 /
        ((1 - 1 / 2) * a + 1 / 2 * b))) := by
  have hu := mix_abs hx hy ht ht'
  have hv := mix_abs hx hy (sub_nonneg.mpr ht') (sub_le_self 1 ht)
  have midpoint : 2 * (((1 - 1 / 2) * x + 1 / 2 * y) ^ 2 /
      ((1 - 1 / 2) * a + 1 / 2 * b)) = (x + y) ^ 2 / (a + b) := by
    rw [show (1 - 1 / 2) * a + 1 / 2 * b = (a + b) / 2 by ring, div_div_eq_mul_div]
    ring
  have cross : ((1 - t) * x + t * y) * ((1 - (1 - t)) * a + (1 - t) * b) -
      ((1 - (1 - t)) * x + (1 - t) * y) * ((1 - t) * a + t * b) =
      (1 - 2 * t) * (x * b - y * a) := by ring
  have total (p q : ℝ) : (1 - t) * p + t * q + ((1 - (1 - t)) * p + (1 - t) * q) =
      p + q := by ring
  rw [dispersion hu hv, dispersion hx hy, total, total, cross, mul_pow, midpoint]
  have hden : a * b ≤ ((1 - t) * a + t * b) * ((1 - (1 - t)) * a + (1 - t) * b) := by
    nlinarith [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (a - b))]
  rw [show 1 - 4 * t * (1 - t) = (1 - 2 * t) ^ 2 by ring]
  refine le_trans ?_ (le_of_eq (show (x + y) ^ 2 / (a + b) +
    (1 - 2 * t) ^ 2 * ((x * b - y * a) ^ 2 / (a * b * (a + b))) = _ by ring))
  apply add_le_add_right
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rcases ((abs_nonneg _).trans hx).eq_or_lt with ha | ha
  · subst a
    simp [abs_nonpos_iff.mp hx]
  rcases ((abs_nonneg _).trans hy).eq_or_lt with hb | hb
  · subst b
    simp [abs_nonpos_iff.mp hy]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_right hden (by positivity))

/-- **Symmetric mixture comparison.** Under symmetry, revealing which
of the two tables was used with probability `(1 - 2t)²` is at least as
informative for squared-bias prediction as a crossover of probability `t`. -/
theorem score_mix_le (obs : Ω → Y) (f : Ω → ℝ) {w u : Ω → ℝ} {t : ℝ}
    (hw : ∀ x, 0 ≤ w x) (hu : ∀ x, 0 ≤ u x) (hf : ∀ x, f x ^ 2 = 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (equal : score obs f w = score obs f u)
    (symm : score obs f (mix t w u) = score obs f (mix (1 - t) w u)) :
    score obs f (mix t w u) ≤ (1 - 4 * t * (1 - t)) * score obs f w +
      4 * t * (1 - t) * score obs f (mix (1 / 2) w u) := by
  have he : score obs f (mix t w u) + score obs f (mix (1 - t) w u) ≤
      (1 - 4 * t * (1 - t)) * (score obs f w + score obs f u) +
        4 * t * (1 - t) * (2 * score obs f (mix (1 / 2) w u)) := by
    unfold score
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    simp only [fiber_mix]
    exact pair_bound (bounds obs hw hf y) (bounds obs hu hf y) ht ht'
  rw [← equal, ← symm] at he
  linarith

end BinaryInformation
