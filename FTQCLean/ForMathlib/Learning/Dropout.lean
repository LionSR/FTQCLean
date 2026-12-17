/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.Bessel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dropout as adaptive `L²` regularization

**Inverted dropout** with keep probability `p ∈ (0, 1]` multiplies feature `i` of an input by
`δᵢ / p`, where the masks `δᵢ ∈ {0, 1}` are independent with `P(δᵢ = 1) = p`. Only the first
two moments of the masks matter: `E δᵢ = p` and `E[δᵢ δⱼ] = p² + p (1 - p) [i = j]`.

* `Dropout.expect_output`: inverted dropout preserves the linear predictor in expectation,
  `E[∑ᵢ wᵢ xᵢ δᵢ / p] = ⟨w, x⟩`.
* `Dropout.var_output`: its variance is `(1 - p) / p · ∑ᵢ wᵢ² xᵢ²`.
* `Dropout.expected_loss` (**Wager–Wang–Liang**): for the squared loss,
  `E[(y - ∑ᵢ wᵢ xᵢ δᵢ / p)²] = (y - ⟨w, x⟩)² + (1 - p) / p · ∑ᵢ xᵢ² wᵢ²`, so training a linear
  model with dropout minimizes the squared loss plus a data-dependent ridge penalty.
* `Dropout.expected_loss_le`: the penalty is nonnegative, and it vanishes when `p = 1`
  (`Dropout.expected_loss_one`).

## References

* N. Srivastava, G. Hinton, A. Krizhevsky, I. Sutskever, R. Salakhutdinov, *Dropout: a simple
  way to prevent neural networks from overfitting*, JMLR 15 (2014), 1929–1958.
* S. Wager, S. Wang, P. Liang, *Dropout training as adaptive regularization*, NeurIPS 26 (2013).
-/

open Finset Bessel

namespace Dropout

variable {Ω : Type*} [Fintype Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The moment assumptions on the dropout masks. -/
def Masks (P : Ω → ℝ) (δ : ι → Ω → ℝ) (p : ℝ) : Prop :=
  (∑ ω, P ω = 1) ∧ (∀ i, E P (δ i) = p) ∧
    ∀ i j, E P (fun ω => δ i ω * δ j ω) = p ^ 2 + if i = j then p * (1 - p) else 0

/-- The dropout output of a linear unit. -/
noncomputable def out (δ : ι → Ω → ℝ) (p : ℝ) (w x : ι → ℝ) (ω : Ω) : ℝ :=
  ∑ i, w i * x i * (δ i ω / p)

/-- **Inverted dropout is unbiased.** -/
theorem expect_output {P : Ω → ℝ} {δ : ι → Ω → ℝ} {p : ℝ} (h : Masks P δ p) (hp : p ≠ 0)
    (w x : ι → ℝ) : E P (out δ p w x) = ∑ i, w i * x i := by
  change E P (fun ω => ∑ i, w i * x i * (δ i ω / p)) = _
  rw [E_sum]
  refine sum_congr rfl fun i _ => ?_
  have : (fun ω => w i * x i * (δ i ω / p)) = fun ω => (w i * x i / p) * δ i ω := by
    funext ω; ring
  rw [this, E_smul, h.2.1]
  field_simp

theorem expect_out_sq {P : Ω → ℝ} {δ : ι → Ω → ℝ} {p : ℝ} (h : Masks P δ p) (hp : p ≠ 0)
    (w x : ι → ℝ) :
    E P (fun ω => out δ p w x ω ^ 2) =
      (∑ i, w i * x i) ^ 2 + (1 - p) / p * ∑ i, x i ^ 2 * w i ^ 2 := by
  have hsq : ∀ ω, out δ p w x ω ^ 2 =
      ∑ i, ∑ j, (w i * x i * w j * x j / p ^ 2) * (δ i ω * δ j ω) := fun ω => by
    rw [out, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by field_simp
  simp only [hsq, E_sum, E_smul, h.2.2, mul_add, sum_add_distrib, mul_ite, mul_zero,
    sum_ite_eq, mem_univ, ite_true]
  rw [sq (∑ i, w i * x i), sum_mul_sum, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by field_simp
  · exact sum_congr rfl fun i _ => by field_simp

/-- The variance of the dropout output. -/
theorem var_output {P : Ω → ℝ} {δ : ι → Ω → ℝ} {p : ℝ} (h : Masks P δ p) (hp : p ≠ 0)
    (w x : ι → ℝ) :
    E P (fun ω => (out δ p w x ω - ∑ i, w i * x i) ^ 2) = (1 - p) / p * ∑ i, x i ^ 2 * w i ^ 2 := by
  have : ∀ ω, (out δ p w x ω - ∑ i, w i * x i) ^ 2 = out δ p w x ω ^ 2 -
      (2 * ∑ i, w i * x i) * out δ p w x ω + (∑ i, w i * x i) ^ 2 := fun ω => by ring
  simp only [this]
  rw [E_add, E_sub, E_smul, expect_out_sq h hp, expect_output h hp, E_const P h.1]
  ring

/-- **Dropout is adaptive ridge regularization** (Wager–Wang–Liang). -/
theorem expected_loss {P : Ω → ℝ} {δ : ι → Ω → ℝ} {p : ℝ} (h : Masks P δ p) (hp : p ≠ 0)
    (w x : ι → ℝ) (y : ℝ) :
    E P (fun ω => (y - out δ p w x ω) ^ 2) =
      (y - ∑ i, w i * x i) ^ 2 + (1 - p) / p * ∑ i, x i ^ 2 * w i ^ 2 := by
  have : ∀ ω, (y - out δ p w x ω) ^ 2 = y ^ 2 - (2 * y) * out δ p w x ω + out δ p w x ω ^ 2 :=
    fun ω => by ring
  simp only [this]
  rw [E_add, E_sub, E_smul, expect_out_sq h hp, expect_output h hp, E_const P h.1]
  ring

theorem expected_loss_le {P : Ω → ℝ} {δ : ι → Ω → ℝ} {p : ℝ} (h : Masks P δ p) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (w x : ι → ℝ) (y : ℝ) :
    (y - ∑ i, w i * x i) ^ 2 ≤ E P (fun ω => (y - out δ p w x ω) ^ 2) := by
  rw [expected_loss h hp0.ne']
  have : 0 ≤ (1 - p) / p * ∑ i, x i ^ 2 * w i ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) hp0.le)
      (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

/-- Without dropout (`p = 1`) the expected loss is the plain squared loss. -/
theorem expected_loss_one {P : Ω → ℝ} {δ : ι → Ω → ℝ} (h : Masks P δ 1) (w x : ι → ℝ) (y : ℝ) :
    E P (fun ω => (y - out δ 1 w x ω) ^ 2) = (y - ∑ i, w i * x i) ^ 2 := by
  rw [expected_loss h one_ne_zero]
  simp

end Dropout
