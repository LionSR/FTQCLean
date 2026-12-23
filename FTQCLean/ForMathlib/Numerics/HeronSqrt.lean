/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Heron's method for square roots

Newton's method for `x² = a` is the Babylonian iteration `x ↦ (x + a/x)/2`.

* `heron_sub_sqrt` (the exact error identity): `heron a x - √a = (x - √a)² / (2x)`;
* `sqrt_le_heron`: after one step the iterate lies above `√a` (AM–GM);
* `heron_le_self`: above `√a` the iteration decreases, so the iterates converge monotonically;
* `rel_err_succ_le` (**quadratic convergence**): with relative error `e = (x - √a)/√a ≥ 0`,
  `e' ≤ e²/2`, so the number of correct digits doubles each step;
* `rel_err_iter_le`: `e_{n} / 2 ≤ (e_0 / 2)^{2^n}` from a start above `√a`.

## References

* Heron of Alexandria, *Metrica* I.8.
* N. J. Higham, *Functions of Matrices*, SIAM (2008), §6.3.
-/

open Real

namespace HeronSqrt

/-- One Heron step. -/
noncomputable def heron (a x : ℝ) : ℝ := (x + a / x) / 2

/-- Iterates. -/
noncomputable def iter (a x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => heron a (iter a x₀ n)

variable {a x : ℝ}

theorem heron_sub_sqrt (ha : 0 ≤ a) (hx : 0 < x) :
    heron a x - √a = (x - √a) ^ 2 / (2 * x) := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ a = t ^ 2 := ⟨√a, sqrt_nonneg a, (sq_sqrt ha).symm⟩
  rw [heron, sqrt_sq ht]
  field_simp
  ring

theorem sqrt_le_heron (ha : 0 ≤ a) (hx : 0 < x) : √a ≤ heron a x := by
  have := heron_sub_sqrt ha hx
  have : 0 ≤ (x - √a) ^ 2 / (2 * x) := by positivity
  linarith

theorem heron_pos (ha : 0 < a) (hx : 0 < x) : 0 < heron a x :=
  lt_of_lt_of_le (sqrt_pos.mpr ha) (sqrt_le_heron ha.le hx)

theorem heron_le_self (ha : 0 ≤ a) (hx : √a ≤ x) (hx0 : 0 < x) : heron a x ≤ x := by
  rw [heron, div_le_iff₀ two_pos]
  have : a / x ≤ x := by
    rw [div_le_iff₀ hx0]
    have := mul_self_le_mul_self (sqrt_nonneg a) hx
    rwa [mul_self_sqrt ha] at this
  linarith

/-- The relative error. -/
noncomputable def relErr (a x : ℝ) : ℝ := (x - √a) / √a

/-- **Quadratic convergence**: `e' ≤ e² / 2`. -/
theorem rel_err_succ_le (ha : 0 < a) (hx : √a ≤ x) :
    relErr a (heron a x) ≤ relErr a x ^ 2 / 2 := by
  have hs : 0 < √a := sqrt_pos.mpr ha
  have hx0 : 0 < x := lt_of_lt_of_le hs hx
  rw [relErr, relErr, heron_sub_sqrt ha.le hx0]
  have e1 : (x - √a) ^ 2 / (2 * x) / √a = (x - √a) ^ 2 / (2 * x * √a) := by rw [div_div]
  have e2 : ((x - √a) / √a) ^ 2 / 2 = (x - √a) ^ 2 / (2 * √a ^ 2) := by
    rw [div_pow, div_div]; ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith)

theorem iter_ge_sqrt (ha : 0 < a) {x₀ : ℝ} (hx₀ : √a ≤ x₀) (n : ℕ) : √a ≤ iter a x₀ n := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
    exact sqrt_le_heron ha.le (lt_of_lt_of_le (sqrt_pos.mpr ha) ih)

theorem iter_antitone (ha : 0 < a) {x₀ : ℝ} (hx₀ : √a ≤ x₀) (n : ℕ) :
    iter a x₀ (n + 1) ≤ iter a x₀ n :=
  heron_le_self ha.le (iter_ge_sqrt ha hx₀ n) (lt_of_lt_of_le (sqrt_pos.mpr ha)
    (iter_ge_sqrt ha hx₀ n))

theorem relErr_nonneg (hx : √a ≤ x) : 0 ≤ relErr a x :=
  div_nonneg (by linarith) (sqrt_nonneg a)

/-- **Doubly exponential convergence**: `e_n / 2 ≤ (e_0 / 2)^{2^n}`. -/
theorem rel_err_iter_le (ha : 0 < a) {x₀ : ℝ} (hx₀ : √a ≤ x₀) (n : ℕ) :
    relErr a (iter a x₀ n) / 2 ≤ (relErr a x₀ / 2) ^ 2 ^ n := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    have h := rel_err_succ_le ha (iter_ge_sqrt ha hx₀ n)
    have h0 := relErr_nonneg (iter_ge_sqrt ha hx₀ n)
    calc relErr a (iter a x₀ (n + 1)) / 2 ≤ (relErr a (iter a x₀ n) / 2) ^ 2 := by
          change relErr a (heron a (iter a x₀ n)) / 2 ≤ _
          nlinarith
      _ ≤ ((relErr a x₀ / 2) ^ 2 ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) ih 2
      _ = _ := by rw [← pow_mul, pow_succ]

end HeronSqrt
