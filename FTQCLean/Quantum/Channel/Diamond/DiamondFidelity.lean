/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity.CapacityConverse

/-!
# A sharp diamond lower bound from the maximally entangled input

The output difference has trace zero. Reflecting about the test
projector doubles the lower bound obtained by testing with the
projector alone. Our diamond norm has no factor of one half.
-/

open Matrix Finset IndependentNoise
open scoped Matrix.Norms.L2Operator

namespace Capacity

variable {k : Type} [Fintype k] [DecidableEq k] [Nonempty k]

theorem entFidelity_trace (Λ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ) :
    (blockExt Λ k (maxEntState k) * maxEntState k).trace.re = entFidelity Λ := by
  rw [trace_blockExt_maxEntState_mul]
  rw [show (Fintype.card k : ℂ)⁻¹ ^ 2 = ((((Fintype.card k : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by
    push_cast
    rw [inv_pow]]
  rw [Complex.re_ofReal_mul, entFidelity, div_eq_mul_inv, mul_comm]

/-- Full trace distance witness using the signed two-outcome test. -/
theorem twice_infidelity_le_diamondNorm {K : KrausFamily k k} (hK : K.IsTP) :
    2 * (1 - entFidelity K.map) ≤ diamondNorm (LinearMap.id - K.map) := by
  let P := maxEntState k
  let Y := blockExt (LinearMap.id - K.map) k P
  let W := P + P - 1
  have hP : P * P = P := by
    unfold P maxEntState
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (maxEntCol k)ᴴ, maxEntCol_isometry, Matrix.one_mul]
  have hH : Pᴴ = P := by simp [P, maxEntState]
  have hw : Wᴴ * W = 1 := by
    simp only [W, conjTranspose_sub, conjTranspose_add, hH, conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hP]
    abel
  have hn : ‖W‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_le_one (by
    rw [hw]; exact (IsStarProjection.one _).norm_le)
  have hy : Y.trace = 0 := by
    unfold Y
    rw [blockExt_sub_map, blockExt_id, trace_sub,
      trace_blockExt_of_isTP hK, sub_self]
  have hf : (Y * P).trace.re = 1 - entFidelity K.map := by
    unfold Y P
    rw [blockExt_sub_map, Matrix.sub_mul, trace_sub, Complex.sub_re,
      entFidelity_trace, entFidelity_trace, entFidelity_id]
  have he : (Y * W).trace.re = 2 * (1 - entFidelity K.map) := by
    rw [show W = P + P - 1 from rfl, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one,
      trace_sub, trace_add, hy, sub_zero, Complex.add_re, hf, two_mul]
  rw [← he]
  exact (Complex.re_le_norm _).trans
    ((norm_trace_mul_le_l2_opNorm_mul_rectangularTraceNorm Y W).trans
      ((mul_le_of_le_one_left (rectangularTraceNorm_nonneg _) hn).trans
        (le_diamondNorm _ rectangularTraceNorm_maxEntState)))

end Capacity
