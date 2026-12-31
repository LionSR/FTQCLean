/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Discrimination.BathQubit

/-!
# Physical normalization and the time scale

The squared bias in the memory bound is the squared trace norm
displacement of the tracial state. For a fixed nonunital channel,
the bound on the number of steps is exponential in the width.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Reliability.Bath

noncomputable section

private theorem qubit_norm {X : Matrix Q Q ℂ} (hx : X.IsHermitian) (ht : X.trace = 0) :
    X.rectangularTraceNorm ^ 2 = 2 * (X * X).trace.re := by
  have he := congrArg Complex.re (hx.trace_eq_sum_eigenvalues.symm.trans ht)
  simp [Q, Fin.sum_univ_two] at he
  have h₁ : hx.eigenvalues 1 = -hx.eigenvalues 0 := by linarith
  have hn : X.rectangularTraceNorm = ∑ i, ‖hx.eigenvalues i‖ := by
    rw [rectangularTraceNorm_eq_re_trace_abs, CFC.abs_eq_cfc_norm X hx, hx.cfc_eq]
    exact hx.trace_cfc_eq_sum_re (fun x ↦ ‖x‖)
  rw [hn, ← sq, hx.trace_pow_eq_sum_eigenvalues_pow]
  simp [Q, Fin.sum_univ_two, h₁, Real.norm_eq_abs, ← Complex.ofReal_pow]
  nlinarith [sq_abs (hx.eigenvalues 0)]

/-- The trace norm here is that of the difference from the tracial
state itself, with no factor of one half in front of the norm. -/
theorem bias_displacement {K : KrausFamily Q Q} (hk : K.IsTP) :
    let τ : Matrix Q Q ℂ := (2 : ℂ)⁻¹ • 1
    biasSq (K.map 1) = (K.map τ - τ).rectangularTraceNorm ^ 2 := by
  intro τ
  let M := K.map 1
  have hm : M.IsHermitian :=
    ((KrausFamily.isKrausCPTP_map hk).map_posSemidef PosSemidef.one).isHermitian
  have ht : M.trace = 2 := by
    rw [show M = K.map 1 from rfl, KrausFamily.trace_map hk]
    norm_num [Q]
  have hi : (1 : Matrix Q Q ℂ).trace = 2 := by norm_num [Q]
  have h := qubit_norm (hm.sub isHermitian_one) (by rw [trace_sub, ht, hi, sub_self])
  rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul, trace_sub, trace_sub,
    trace_sub, ht, hi] at h
  have he : K.map τ - τ = (2 : ℂ)⁻¹ • (M - 1) := by
    rw [smul_sub]
    exact congrArg (· - τ) (map_smul K.map _ _)
  rw [he, rectangularTraceNorm_smul, mul_pow, h]
  change biasSq M = _
  unfold biasSq
  norm_num
  ring

/-- The time scale corresponding to a bound on the loss of advantage. -/
theorem time_from_contraction {x ε : ℝ} {T : ℕ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (he : ε < 1 / 2) (h : 1 - 2 * ε ≤ √(1 - x) ^ T) :
    T ≤ -2 * Real.log (1 - 2 * ε) / x := by
  have hs : √(1 - x) ≤ Real.exp (-x / 2) := by
    have hu' := Real.sq_sqrt (sub_nonneg.mpr hx₁)
    have h₁ : √(1 - x) ≤ -x / 2 + 1 := by nlinarith [sq_nonneg (√(1 - x) - 1)]
    exact h₁.trans (Real.add_one_le_exp _)
  have hl := (Real.log_le_iff_le_exp (by linarith : 0 < 1 - 2 * ε)).mpr
    (show 1 - 2 * ε ≤ Real.exp (T * (-x / 2)) by
      rw [Real.exp_natCast_mul]
      exact h.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs _))
  apply (le_div_iff₀ hx).mpr
  linarith

/-- Conversion of either the binary or Bell bound to an explicit
exponential upper bound, including a one-step replacer. -/
theorem time_limit {K : KrausFamily Q Q} (hk : K.IsTP) (hu : K.map 1 ≠ 1)
    {n T : ℕ} {ε : ℝ} (he : ε < 1 / 2)
    (h : 1 - 2 * ε ≤ √(1 - loss (K.map 1) ^ n) ^ T) :
    T ≤ -2 * Real.log (1 - 2 * ε) / loss (K.map 1) ^ n :=
  time_from_contraction (pow_pos (loss_positive hk hu) n)
    (pow_le_one₀ (loss_positive hk hu).le (loss_le_one (K.map 1))) he h

end

end Reliability.Bath
