/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import QICLean.Entropy.Relative.EffectRelativeEntropy
import QICLean.Analysis.Optimization.TraceEffectTesting

/-!
# A two-term Pinsker bound with quantum side information

Krafft's two-term bound, equation (1.7) of F. Topsøe, JIPAM 2 (2001),
article 25, follows by keeping a polynomial minorant of the reciprocal
variance. A single optimal effect gives the matrix version. The kernel
condition specifies the finite domain of relative entropy, since QICLean
totalizes the logarithm at zero.
-/

open Matrix Real
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace Reliability.Entropy

noncomputable section

/-- An elementary integral of (a-y) times 4 + 16(y-1/2)² from b to a. -/
private def lower (a b : ℝ) : ℝ :=
  2 * (a - b) ^ 2 + 4 / 9 * (a - b) ^ 4 +
    8 * (a - b) ^ 2 * (a - 1 / 2 - 2 / 3 * (a - b)) ^ 2

private def gap (a b : ℝ) : ℝ :=
  a * log a - a * log b + ((1 - a) * log (1 - a) - (1 - a) * log (1 - b)) - lower a b

private theorem gap_deriv {a y : ℝ} (hy : 0 < y) (hy' : y < 1) :
    HasDerivAt (gap a) (-((a - y) * (2 * y - 1) ^ 4 / (y * (1 - y)))) y := by
  have hn : 0 < 1 - y := sub_pos.mpr hy'
  have hb := (hasDerivAt_const y a).sub (hasDerivAt_id' y)
  have hc := (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)
  have he := ((hasDerivAt_const y (a * log a)).sub ((hasDerivAt_log hy.ne').const_mul a)).add
    ((hasDerivAt_const y ((1 - a) * log (1 - a))).sub ((hc.log hn.ne').const_mul (1 - a)))
  have hl := (((hb.pow 2).const_mul 2).add ((hb.pow 4).const_mul (4 / 9))).add
    (((hb.pow 2).const_mul 8).mul
      (((hasDerivAt_const y (a - 1 / 2)).sub (hb.const_mul (2 / 3))).pow 2))
  convert he.sub hl using 1
  · funext x
    simp only [gap, lower, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  simp only [Pi.sub_apply, Pi.pow_apply]
  field_simp
  ring

private theorem gap_cont {a b : ℝ} (hb : 0 < b) (ha : a ≤ 1) :
    ContinuousOn (gap a) (Set.Icc b a) := by
  intro y hy
  have hy₀ : 0 < y := hb.trans_le hy.1
  have hl : ContinuousAt (lower a) y := by unfold lower; fun_prop
  unfold gap
  rcases ha.eq_or_lt with rfl | ha
  · simp only [sub_self, zero_mul, add_zero]
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))
  · have hy₁ := sub_pos.mpr (hy.2.trans_lt ha)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity))

/-- Krafft's bound in the half of the unit square selected by the optimal test.
The implication handles the endpoint where the reference probability vanishes. -/
theorem binary_pinsker {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1)
    (hs : b = 0 → a = 0) :
    2 * (a - b) ^ 2 + 4 / 9 * (a - b) ^ 4 ≤ binaryRelativeEntropy a b := by
  rcases hb.eq_or_lt with h | hb
  · rw [hs h.symm, ← h]
    simp [binaryRelativeEntropy]
  have hanti : AntitoneOn (gap a) (Set.Icc b a) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc b a) (gap_cont hb ha) ?_ ?_
    · intro y hy
      rw [interior_Icc] at hy
      exact (gap_deriv (hb.trans hy.1) (hy.2.trans_le ha)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy₀ := hb.trans hy.1
      have hy₁ := hy.2.trans_le ha
      rw [(gap_deriv hy₀ hy₁).deriv]
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg (sub_nonneg.mpr hy.2.le)
        (by positivity)) (mul_nonneg hy₀.le (sub_nonneg.mpr hy₁.le)))
  have h := hanti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hr (x y : ℝ) (hy : y = 0 → x = 0) : x * log (x / y) = x * log x - x * log y := by
    by_cases hx : x = 0
    · simp [hx]
    rw [log_div hx (mt hy hx), mul_sub]
  rw [binaryRelativeEntropy, hr a b hs, hr (1 - a) (1 - b) (by intro h'; linarith)]
  unfold gap lower at h
  linarith [mul_nonneg (by positivity : 0 ≤ 8 * (a - b) ^ 2)
    (sq_nonneg (a - 1 / 2 - 2 / 3 * (a - b)))]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix version of Krafft's refinement of Pinsker's inequality.
The norm is the sum of singular values, with no factor of one half. -/
theorem krafft {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (tρ : ρ.trace = 1) (hσ : σ.PosSemidef) (tσ : σ.trace = 1)
    (hs : ∀ v, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    (ρ - σ).rectangularTraceNorm ^ 2 / 2 + (ρ - σ).rectangularTraceNorm ^ 4 / 36 ≤
      quantumRelativeEntropy ρ σ := by
  have hh := hρ.isHermitian.sub hσ.isHermitian
  obtain ⟨O, ⟨ho, hi⟩, he⟩ := hh.isGreatest_re_trace_effect_posPart.1
  have ho' := nonneg_iff_posSemidef.mp ho
  have hi' := Matrix.le_iff.mp hi
  have h := binaryRelativeEntropy_le_quantumRelativeEntropy ho' hi' hρ tρ hσ tσ hs
  change (O * (ρ - σ)).trace.re = _ at he
  rw [hh.re_trace_posPart_eq_half_traceNorm_add_trace, trace_mul_comm,
    Matrix.sub_mul, trace_sub, trace_sub, tρ, tσ, sub_self, Complex.zero_re, add_zero,
    Complex.sub_re] at he
  have hab : (σ * O).trace.re ≤ (ρ * O).trace.re := by
    linarith [(ρ - σ).rectangularTraceNorm_nonneg]
  have ha := hρ.re_trace_mul_nonneg hi'
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, tρ, Complex.sub_re, Complex.one_re] at ha
  have hk : (σ * O).trace.re = 0 → (ρ * O).trace.re = 0 := by
    intro hz
    have hσo := hσ.mul_eq_zero_of_re_trace_mul_eq_zero ho' hz
    have hρo : ρ * O = 0 := by
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [← mulVec_mulVec, zero_mulVec]
      exact hs _ (by rw [mulVec_mulVec, hσo, zero_mulVec])
    rw [hρo, trace_zero, Complex.zero_re]
  refine le_trans ?_ ((binary_pinsker (hσ.re_trace_mul_nonneg ho') hab
    (sub_nonneg.mp ha) hk).trans h)
  rw [he]
  exact le_of_eq (by ring)

/-- Quantum Pinsker, equation (1.6) of Topsøe with the optimal classical test. -/
theorem pinsker {ρ σ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (tρ : ρ.trace = 1) (hσ : σ.PosSemidef) (tσ : σ.trace = 1)
    (hs : ∀ v, σ *ᵥ v = 0 → ρ *ᵥ v = 0) :
    (ρ - σ).rectangularTraceNorm ^ 2 ≤ 2 * quantumRelativeEntropy ρ σ := by
  linarith [krafft hρ tρ hσ tσ hs, pow_nonneg (ρ - σ).rectangularTraceNorm_nonneg 4]

end

end Reliability.Entropy
