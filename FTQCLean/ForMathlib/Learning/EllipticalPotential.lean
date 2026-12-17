/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# The elliptical potential lemma

For linear bandits (LinUCB / OFUL) one tracks the regularised Gram matrices
`V_{t+1} = V_t + x_t x_tᵀ` from a positive definite `V₀`, and the confidence widths
`w_t = ‖x_t‖²_{V_t⁻¹} = x_tᵀ V_t⁻¹ x_t`.

* `posDef_gram`, `w_nonneg`: all `V_t` are positive definite and `w_t ≥ 0`.
* `det_succ` (matrix determinant lemma): `det V_{t+1} = det V_t · (1 + w_t)`.
* `log_det_gram`: `log det V_T = log det V₀ + ∑_{t<T} log(1 + w_t)`.
* `elliptical_potential`: `∑_{t<T} min(1, w_t) ≤ 2 log(det V_T / det V₀)`.
* `trace_gram`: `tr V_T = tr V₀ + ∑_{t<T} ‖x_t‖²`, which with AM–GM bounds the right side by
  `O(d log T)`.

## References

* V. Dani, T. Hayes, S. Kakade, *Stochastic linear optimization under bandit feedback*,
  COLT 2008.
* Y. Abbasi-Yadkori, D. Pál, Cs. Szepesvári, *Improved algorithms for linear stochastic
  bandits*, NeurIPS 2011, Lemma 11.
* T. Lattimore, Cs. Szepesvári, *Bandit Algorithms*, Lemma 19.4.
-/

open Matrix Finset

namespace EllipticalPotential

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The regularised Gram matrices `V₀, V₀ + x₀x₀ᵀ, …`. -/
def gram (V0 : Matrix d d ℝ) (x : ℕ → d → ℝ) : ℕ → Matrix d d ℝ
  | 0 => V0
  | t + 1 => gram V0 x t + vecMulVec (x t) (x t)

/-- The squared `V_t⁻¹`-norm of the new feature `x_t`. -/
noncomputable def w (V0 : Matrix d d ℝ) (x : ℕ → d → ℝ) (t : ℕ) : ℝ :=
  x t ⬝ᵥ (gram V0 x t)⁻¹ *ᵥ x t

variable {V0 : Matrix d d ℝ} {x : ℕ → d → ℝ}

omit [Fintype d] [DecidableEq d] in
theorem posDef_gram [Finite d] (h : V0.PosDef) (t : ℕ) : (gram V0 x t).PosDef := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have := posSemidef_vecMulVec_self_star (x t)
    simp only [star_trivial] at this
    exact ih.add_posSemidef this

theorem w_nonneg (h : V0.PosDef) (t : ℕ) : 0 ≤ w V0 x t := by
  have := (posDef_gram (x := x) h t).inv.posSemidef.dotProduct_mulVec_nonneg (x t)
  simpa [w, star_trivial] using this

theorem det_succ (h : V0.PosDef) (t : ℕ) :
    (gram V0 x (t + 1)).det = (gram V0 x t).det * (1 + w V0 x t) := by
  have hA : IsUnit (gram V0 x t).det := ((posDef_gram (x := x) h t).det_pos).ne'.isUnit
  rw [gram, vecMulVec_eq Unit, det_add_replicateCol_mul_replicateRow hA, det_unique (n := Unit)]
  have hk : (replicateRow Unit (x t) * (gram V0 x t)⁻¹ * replicateCol Unit (x t)) () () =
      w V0 x t := by
    simp only [w, Matrix.mul_apply, replicateRow_apply, replicateCol_apply, dotProduct, mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp [hk]

/-- `log det V_T = log det V₀ + ∑_{t<T} log(1 + ‖x_t‖²_{V_t⁻¹})`. -/
theorem log_det_gram (h : V0.PosDef) (T : ℕ) :
    Real.log (gram V0 x T).det =
      Real.log V0.det + ∑ t ∈ range T, Real.log (1 + w V0 x t) := by
  induction T with
  | zero => simp [gram]
  | succ T ih =>
    rw [det_succ h, Real.log_mul ((posDef_gram h T).det_pos).ne'
      (by linarith [w_nonneg (x := x) h T]), ih, sum_range_succ]
    ring

theorem min_le_two_log (a : ℝ) (ha : 0 ≤ a) : min 1 a ≤ 2 * Real.log (1 + a) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (x := 1 + a) (by linarith)
  have h2 : 1 - (1 + a)⁻¹ = a / (1 + a) := by field_simp; ring
  rw [h2] at h1
  rcases le_total a 1 with h | h
  · rw [min_eq_right h]
    have : a / 2 ≤ a / (1 + a) := div_le_div_of_nonneg_left ha (by linarith) (by linarith)
    linarith
  · rw [min_eq_left h]
    have : 1 / 2 ≤ a / (1 + a) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    linarith

/-- **The elliptical potential lemma** (Dani–Hayes–Kakade, Abbasi-Yadkori–Pál–Szepesvári):
`∑_{t<T} min(1, ‖x_t‖²_{V_t⁻¹}) ≤ 2 log(det V_T / det V₀)`. -/
theorem elliptical_potential (h : V0.PosDef) (T : ℕ) :
    ∑ t ∈ range T, min 1 (w V0 x t) ≤
      2 * (Real.log (gram V0 x T).det - Real.log V0.det) := by
  rw [log_det_gram h, add_sub_cancel_left, mul_sum]
  exact sum_le_sum fun t _ => min_le_two_log _ (w_nonneg h t)

omit [DecidableEq d] in
/-- The trace grows by the squared feature norms: `tr V_T = tr V₀ + ∑_{t<T} ‖x_t‖²`. -/
theorem trace_gram (T : ℕ) :
    (gram V0 x T).trace = V0.trace + ∑ t ∈ range T, x t ⬝ᵥ x t := by
  induction T with
  | zero => simp [gram]
  | succ T ih =>
    rw [gram, trace_add, ih, sum_range_succ, add_assoc]
    congr 2

end EllipticalPotential
