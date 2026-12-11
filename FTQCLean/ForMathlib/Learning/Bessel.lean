/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Bessel's correction: the unbiased sample variance

Let `X₁, …, X_n` be uncorrelated random variables with common mean `m` and variance `σ²`, i.e.
`E[Xᵢ Xⱼ] = m² + σ² δᵢⱼ` (the probability space is a finitely supported law `P` on `Ω`).

* `Bessel.expect_mean`, `Bessel.expect_sq_dev_mean`: the sample mean `X̄` is unbiased, with
  `E[(X̄ - m)²] = σ² / n`.
* `Bessel.expect_sum_sq` (**Bessel's correction**): `E[∑ᵢ (Xᵢ - X̄)²] = (n - 1) σ²`.
* `Bessel.unbiased`: hence `s² = ∑ (Xᵢ - X̄)² / (n - 1)` is an unbiased estimator of `σ²`,
  while the plug-in estimator `∑ (Xᵢ - X̄)² / n` has expectation `(n - 1) σ² / n`
  (`Bessel.plugin_bias`).

## References

* F. W. Bessel (1818); C. F. Gauss, *Theoria combinationis observationum* (1823).
-/

open Finset

namespace Bessel

variable {Ω : Type*} [Fintype Ω]

/-- Expectation under the law `P`. -/
def E (P : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, P ω * f ω

theorem E_add (P f g : Ω → ℝ) : E P (fun ω => f ω + g ω) = E P f + E P g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_sub (P f g : Ω → ℝ) : E P (fun ω => f ω - g ω) = E P f - E P g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_smul (P f : Ω → ℝ) (c : ℝ) : E P (fun ω => c * f ω) = c * E P f := by
  simp only [E, mul_sum]
  exact sum_congr rfl fun ω _ => by ring

theorem E_sum {ι : Type*} (s : Finset ι) (P : Ω → ℝ) (f : ι → Ω → ℝ) :
    E P (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, E P (f i) := by
  simp only [E, mul_sum]
  exact Finset.sum_comm

theorem E_const (P : Ω → ℝ) (hP : ∑ ω, P ω = 1) (c : ℝ) : E P (fun _ => c) = c := by
  simp [E, ← sum_mul, hP]

variable {n : ℕ}

/-- The sample mean. -/
noncomputable def xbar (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ := (∑ i, X i ω) / n

/-- The second-moment hypothesis: `E[Xᵢ Xⱼ] = m² + σ² δᵢⱼ`. -/
def Moments (P : Ω → ℝ) (X : Fin n → Ω → ℝ) (m v : ℝ) : Prop :=
  (∑ ω, P ω = 1) ∧ (∀ i, E P (X i) = m) ∧
    ∀ i j, E P (fun ω => X i ω * X j ω) = m ^ 2 + if i = j then v else 0

theorem expect_mean {P : Ω → ℝ} {X : Fin n → Ω → ℝ} {m v : ℝ} (h : Moments P X m v)
    (hn : 0 < n) : E P (xbar X) = m := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  change E P (fun ω => (∑ i, X i ω) / n) = m
  simp only [div_eq_inv_mul, E_smul, E_sum, h.2.1, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem expect_xbar_sq {P : Ω → ℝ} {X : Fin n → Ω → ℝ} {m v : ℝ} (h : Moments P X m v)
    (hn : 0 < n) : E P (fun ω => xbar X ω ^ 2) = m ^ 2 + v / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hsq : ∀ ω, xbar X ω ^ 2 = (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, X i ω * X j ω := fun ω => by
    rw [xbar, div_pow, sq, sum_mul_sum]
    ring
  simp only [hsq, E_smul, E_sum, h.2.2, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, sum_ite_eq, mem_univ, ite_true]
  field_simp

/-- `E[(X̄ - m)²] = σ² / n`. -/
theorem expect_sq_dev_mean {P : Ω → ℝ} {X : Fin n → Ω → ℝ} {m v : ℝ} (h : Moments P X m v)
    (hn : 0 < n) : E P (fun ω => (xbar X ω - m) ^ 2) = v / n := by
  have : ∀ ω, (xbar X ω - m) ^ 2 = xbar X ω ^ 2 - 2 * m * xbar X ω + m ^ 2 := fun ω => by ring
  simp only [this]
  rw [E_add, E_sub, E_smul, expect_xbar_sq h hn, expect_mean h hn, E_const P h.1]
  ring

/-- **Bessel's correction**: `E[∑ᵢ (Xᵢ - X̄)²] = (n - 1) σ²`. -/
theorem expect_sum_sq {P : Ω → ℝ} {X : Fin n → Ω → ℝ} {m v : ℝ} (h : Moments P X m v)
    (hn : 0 < n) : E P (fun ω => ∑ i, (X i ω - xbar X ω) ^ 2) = (n - 1) * v := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hdecomp : ∀ ω, ∑ i, (X i ω - xbar X ω) ^ 2 =
      ∑ i, X i ω * X i ω - n * xbar X ω ^ 2 := fun ω => by
    have hs : ∑ i, X i ω = n * xbar X ω := by rw [xbar]; field_simp
    have : ∀ i, (X i ω - xbar X ω) ^ 2 = X i ω * X i ω - 2 * xbar X ω * X i ω + xbar X ω ^ 2 :=
      fun i => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [hdecomp]
  rw [E_sub, E_sum, E_smul, expect_xbar_sq h hn]
  simp only [h.2.2, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **The sample variance `s²` is unbiased.** -/
theorem unbiased {P : Ω → ℝ} {X : Fin n → Ω → ℝ} {m v : ℝ} (h : Moments P X m v)
    (hn : 2 ≤ n) : E P (fun ω => (∑ i, (X i ω - xbar X ω) ^ 2) / (n - 1)) = v := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [div_eq_inv_mul, E_smul]
  rw [expect_sum_sq h (by omega)]
  field_simp

/-- The plug-in variance `∑ (Xᵢ - X̄)² / n` underestimates `σ²` by the factor `(n - 1) / n`. -/
theorem plugin_bias {P : Ω → ℝ} {X : Fin n → Ω → ℝ} {m v : ℝ} (h : Moments P X m v)
    (hn : 0 < n) : E P (fun ω => (∑ i, (X i ω - xbar X ω) ^ 2) / n) = (n - 1) / n * v := by
  simp only [div_eq_inv_mul, E_smul]
  rw [expect_sum_sq h hn]
  ring

end Bessel
