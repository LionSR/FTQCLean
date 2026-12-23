/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Iteration
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Polynomial-time computation of reciprocals
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing

variable {α β γ : Type} {a : α → Bits} {b : β → Bits} {c : γ → Bits}
    {d k l m n t : ℕ} {x y z : ℂ}

theorem PolyNumber.fixed {F : ℂ → ℂ} (hf : F z = z)
    (hd : HasDerivAt F 0 z) (hc : Evaluates F) : PolyNumber z := by
  have he := hd.isLittleO.bound (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp he
  apply contract hr _ hc
  intro w hw
  have ht : w ∈ Metric.ball z r := by rwa [Metric.mem_ball, dist_eq_norm]
  have hm : ‖F w - F z - (w - z) • (0 : ℂ)‖ ≤ 1 / 4 * ‖w - z‖ := h ht
  simpa only [hf, smul_zero, sub_zero] using hm

/-- The initial precision and initial dyadic are constants of the
machine. Each iteration computes one more bit using the same program. -/
theorem PolyNumber.inv (h : PolyNumber z) : PolyNumber z⁻¹ := by
  by_cases hz : z = 0
  · rw [hz, _root_.inv_zero]
    exact zero
  apply fixed (F := fun w => w * (2 - z * w))
  · rw [mul_inv_cancel₀ hz, show (2 : ℂ) - 1 = 1 by norm_num, mul_one]
  · have hw := hasDerivAt_id' z⁻¹
    have hd := hw.mul ((hw.const_mul z).const_sub 2)
    have e : (1 : ℂ) * (2 - z * z⁻¹) + z⁻¹ * -(z * 1) = 0 := by
      rw [mul_inv_cancel₀ hz, mul_one, mul_neg, inv_mul_cancel₀ hz]
      norm_num
    rw [e] at hd
    exact hd
  intro P w
  exact w.mul ((two.const _ _).sub ((h.const _ _).mul w))

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
