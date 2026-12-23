/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Learning.LabelSmoothing
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Order.Field

/-!
# Knowledge distillation at temperature `T`

A student with logits `z` is trained on the teacher's logits `v` with the loss
`L_T(z) = T² · CE(softmax(v / T), z / T)` (Hinton–Vinyals–Dean).

* `KnowledgeDistillation.loss_ge`, `KnowledgeDistillation.loss_self`: `L_T` is minimized at
  the teacher's logits.
* `KnowledgeDistillation.hasDerivAt_loss`: the directional derivative of `L_T` along `w` is
  `T · ⟨softmax(z/T) - softmax(v/T), w⟩` (the `T²` factor keeps gradients of order one).
* `KnowledgeDistillation.hasDerivAt_softmax_smul`: `s ↦ softmax(s z)ᵢ` has derivative
  `(zᵢ - z̄) / N` at `s = 0`.
* `KnowledgeDistillation.tendsto_grad` (**high-temperature limit**): as `T → ∞` the gradient
  converges to `(1/N) ⟨(z - z̄) - (v - v̄), w⟩`, the gradient of the logit-matching loss
  `(1/2N) ‖(z - z̄) - (v - v̄)‖²` of Caruana et al.

## References

* G. Hinton, O. Vinyals, J. Dean, *Distilling the knowledge in a neural network*,
  NeurIPS Deep Learning Workshop (2015), §2.1.
* J. Ba, R. Caruana, *Do deep nets really need to be deep?*, NeurIPS 27 (2014).
-/

open Finset Real Filter Topology Softmax DiscreteEntropy LabelSmoothing

namespace KnowledgeDistillation

variable {X : Type*} [Fintype X] [Nonempty X]

/-- The distillation loss of student logits `z` against teacher logits `v` at temperature `T`. -/
noncomputable def loss (T : ℝ) (v z : X → ℝ) : ℝ :=
  T ^ 2 * softCE (softmax fun i => v i / T) (fun i => z i / T)

/-- **The teacher is optimal**: `L_T(z) ≥ T² H(softmax(v / T)) = L_T(v)`. -/
theorem loss_ge (T : ℝ) (v z : X → ℝ) : T ^ 2 * H (softmax fun i => v i / T) ≤ loss T v z :=
  mul_le_mul_of_nonneg_left (softCE_ge (fun i => (softmax_pos _ i).le) (sum_softmax _) _)
    (sq_nonneg T)

theorem loss_self (T : ℝ) (v : X → ℝ) : loss T v v = T ^ 2 * H (softmax fun i => v i / T) := by
  rw [loss, softCE, ← lse_eq_softmax]
  ring

/-- **The distillation gradient.** -/
theorem hasDerivAt_loss {T : ℝ} (hT : T ≠ 0) (v z w : X → ℝ) :
    HasDerivAt (fun t => loss T v fun i => z i + t * w i)
      (T * ∑ i, (softmax (fun i => z i / T) i - softmax (fun i => v i / T) i) * w i) 0 := by
  set q := softmax fun i => v i / T
  have h1 := hasDerivAt_lse (fun i => z i / T) (fun i => w i / T)
  have h2 : HasDerivAt (fun t => ∑ i, q i * ((z i + t * w i) / T)) (∑ i, q i * (w i / T)) 0 := by
    have := HasDerivAt.fun_sum (u := univ) (A := fun i t => q i * ((z i + t * w i) / T))
      (A' := fun i => q i * (w i / T)) (x := 0) fun i _ => by
        have h := ((((hasDerivAt_id (0 : ℝ)).mul_const (w i)).const_add (z i)).div_const T)
        simpa using h.const_mul (q i)
    exact this
  have h3 := (h1.sub h2).const_mul (T ^ 2)
  have he : (fun t => loss T v fun i => z i + t * w i) =
      fun t => T ^ 2 * ((lse fun i => z i / T + t * (w i / T)) -
        ∑ i, q i * ((z i + t * w i) / T)) := by
    funext t
    rw [loss, softCE]
    congr 3
    funext i
    ring
  rw [he]
  refine h3.congr_deriv ?_
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  field_simp

omit [Nonempty X] in
/-- The derivative of the softmax at zero temperature-inverse. -/
theorem hasDerivAt_softmax_smul (z : X → ℝ) (j : X) :
    HasDerivAt (fun s => softmax (fun i => s * z i) j)
      ((z j - (∑ i, z i) / Fintype.card X) / Fintype.card X) 0 := by
  have hnum : HasDerivAt (fun s => exp (s * z j)) (z j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z j)).exp
  have hden : HasDerivAt (fun s => ∑ i, exp (s * z i)) (∑ i, z i) 0 := by
    have := HasDerivAt.fun_sum (u := univ) (A := fun i s => exp (s * z i))
      (A' := fun i => z i) (x := 0) fun i _ => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (z i)).exp
    exact this
  have : Nonempty X := ⟨j⟩
  have hN : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h := hnum.div hden (by simp [hN])
  simp only [zero_mul, exp_zero, sum_const, card_univ, nsmul_eq_mul, mul_one, one_mul] at h
  refine h.congr_deriv ?_
  field_simp

omit [Nonempty X] in
/-- The softmax at high temperature: `T (softmax(z / T)ⱼ - 1/N) → (zⱼ - z̄) / N`. -/
theorem tendsto_softmax (z : X → ℝ) (j : X) :
    Tendsto (fun T : ℝ => T * (softmax (fun i => z i / T) j - 1 / Fintype.card X)) atTop
      (𝓝 ((z j - (∑ i, z i) / Fintype.card X) / Fintype.card X)) := by
  have h :=
    (hasDerivAt_softmax_smul z j).tendsto_slope_zero_right.comp tendsto_inv_atTop_nhdsGT_zero
  have h0 : softmax (fun i => (0 : ℝ) * z i) j = 1 / Fintype.card X := by
    simp [softmax_apply]
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp, zero_add, inv_inv, smul_eq_mul, h0]
  simp only [div_eq_inv_mul]

omit [Nonempty X] in
/-- **High-temperature distillation is logit matching.** -/
theorem tendsto_grad (v z w : X → ℝ) :
    Tendsto (fun T : ℝ => T * ∑ i, (softmax (fun i => z i / T) i -
      softmax (fun i => v i / T) i) * w i) atTop
      (𝓝 ((1 / Fintype.card X) * ∑ i, ((z i - (∑ k, z k) / Fintype.card X) -
        (v i - (∑ k, v k) / Fintype.card X)) * w i)) := by
  have : ∀ T : ℝ, T * ∑ i, (softmax (fun i => z i / T) i - softmax (fun i => v i / T) i) * w i =
      ∑ i, (T * (softmax (fun i => z i / T) i - 1 / Fintype.card X) -
        T * (softmax (fun i => v i / T) i - 1 / Fintype.card X)) * w i := by
    intro T
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  simp only [this]
  rw [mul_sum]
  refine tendsto_finsetSum _ fun i _ => ?_
  have := ((tendsto_softmax z i).sub (tendsto_softmax v i)).mul_const (w i)
  convert this using 2
  ring

end KnowledgeDistillation
