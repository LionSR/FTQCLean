/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An inequality for a pair of signs

A family of Hilbert-space vectors has squared norm at most a probability times
the square root of an unnormalised mass. How does the estimate behave under
averaging? The squared norm of the mean can be augmented by a third of the
variance. Both masses may vanish, and no quotient by a mass is taken.
This is the two-point estimate in the proof of the negative exponential moment.
-/

namespace Reliability

open Finset
open scoped ComplexConjugate

/-- Scalar form of the two-point estimate. The factor three comes from
the determinant of a positive two by two matrix. -/
theorem two_signs_scalar {a b u v x y z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : x ≤ a * √u) (h₂ : y ≤ b * √v) (hz : z ^ 2 ≤ x * y) :
    (x + y + z) / 3 ≤ (a + b) / 2 * √((u + v) / 2) := by
  let r := √((u + v) / 2)
  have hr : r ^ 2 = (u + v) / 2 := Real.sq_sqrt (by positivity)
  have hr' : 0 ≤ r := Real.sqrt_nonneg _
  have hsu := Real.sq_sqrt hu
  have hsv := Real.sq_sqrt hv
  have h₃ : 0 ≤ 3 * r - 2 * √u := sub_nonneg.mpr <|
    (sq_le_sq₀ (by positivity) (by positivity)).mp (by nlinarith)
  have h₄ : 0 ≤ 3 * r - 2 * √v := sub_nonneg.mpr <|
    (sq_le_sq₀ (by positivity) (by positivity)).mp (by nlinarith)
  have hd : √u * √v ≤ (3 * r - 2 * √u) * (3 * r - 2 * √v) := by
    nlinarith [sq_nonneg (2 * r - √u - √v)]
  let A := a * (3 * r - 2 * √u)
  let B := b * (3 * r - 2 * √v)
  have hAB : z ^ 2 ≤ A * B := calc
    _ ≤ (a * √u) * (b * √v) :=
      hz.trans (mul_le_mul h₁ h₂ hy (hx.trans h₁))
    _ = a * b * (√u * √v) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hd (mul_nonneg ha hb)).trans_eq (by
      unfold A B
      ring)
  have hA := mul_nonneg ha h₃
  have hB := mul_nonneg hb h₄
  have hz' : 2 * z ≤ A + B := by
    apply le_of_sq_le_sq
    · nlinarith [sq_nonneg (A - B)]
    · exact add_nonneg hA hB
  unfold A B at hz'
  change _ ≤ (a + b) / 2 * r
  linarith

section
variable {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Squared norm with a finite nonnegative measure on the index set.
Weights are allowed to vanish. -/
noncomputable def energy (w : ι → ℝ) (x : ι → E) : ℝ := ∑ i, w i * ‖x i‖ ^ 2

omit [InnerProductSpace ℂ E] in
theorem energy_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → E) :
    0 ≤ energy w x :=
  sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

theorem energy_parallelogram (w : ι → ℝ) (x y : ι → E) :
    energy w (x + y) + energy w (x - y) = 2 * (energy w x + energy w y) := by
  unfold energy
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.sub_apply, ← mul_add, parallelogram_law_with_norm ℂ]
  ring

theorem energy_smul (w : ι → ℝ) (c : ℂ) (x : ι → E) :
    energy w (c • x) = ‖c‖ ^ 2 * energy w x := by
  unfold energy
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, norm_smul]
  ring

omit [InnerProductSpace ℂ E] in
private theorem energy_cauchy {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : ι → E) :
    (∑ i, w i * ‖x i‖ * ‖y i‖) ^ 2 ≤ energy w x * energy w y := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i ↦ √(w i) * ‖x i‖)
    (fun i ↦ √(w i) * ‖y i‖)
  simp_rw [mul_pow, Real.sq_sqrt (hw _)] at h
  have hterm (i : ι) :
      √(w i) * ‖x i‖ * (√(w i) * ‖y i‖) = w i * ‖x i‖ * ‖y i‖ := by
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw i), mul_assoc]
  simp_rw [hterm] at h
  exact h

/-- The two-sign inequality with arbitrary input and trace weights. -/
theorem two_signs {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a b u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {x y : ι → E} (hp : energy w (x + y) ≤ a * √u)
    (hm : energy w (x - y) ≤ b * √v) :
    energy w x + energy w y / 3 ≤ (a + b) / 2 * √((u + v) / 2) := by
  have h := two_signs_scalar ha hb hu hv (energy_nonneg hw _) (energy_nonneg hw _)
    hp hm (energy_cauchy hw _ _)
  refine le_trans ?_ h
  let t := ∑ i, w i * ‖(x + y) i‖ * ‖(x - y) i‖
  have h' : 4 * energy w x ≤ energy w (x + y) + energy w (x - y) + 2 * t := by
    unfold t energy
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ ?_
    have ht : 2 * ‖x i‖ ≤ ‖(x + y) i‖ + ‖(x - y) i‖ := calc
      _ = ‖(x + y) i + (x - y) i‖ := by
        simp only [Pi.add_apply, Pi.sub_apply, add_add_sub_cancel, ← two_smul ℂ, norm_smul,
          Complex.norm_ofNat]
      _ ≤ _ := norm_add_le _ _
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2) (hw i)
    linarith
  change _ ≤ (energy w (x + y) + energy w (x - y) + t) / 3
  linarith [energy_parallelogram w x y]

end

end Reliability
