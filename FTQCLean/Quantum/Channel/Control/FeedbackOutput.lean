/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Control.FeedbackPath
import FTQCLean.ForMathlib.Coding.EntropyOverlap
import QICLean.Entropy.VonNeumann.EntropySubadditivity

/-!
# A feedback converse from a common preparation test

Group a protocol by the classical responses delivered to the device.
On accepted runs let `p i` be the law of these responses. The bound
charges the surprise of the response and twice the log dimension of
all quantum systems returned on that branch. Outgoing measurements,
including their raw number of outcomes, incur no charge.
-/

open Finset Real DiscreteEntropy
open scoped MatrixOrder ComplexOrder

namespace Matrix

/-- An accepted ensemble. The index `i` records classical responses,
`d i` is the product of incoming quantum dimensions and `a` is the
overall success probability. For each fixed response the reference
state of the device must be in `C`. This is a relaxation of a physical
protocol, with no consistency conditions between different paths. -/
structure FeedbackOutput {A Ω : Type*} [Fintype A] [DecidableEq A] [Fintype Ω]
    (σ : Matrix A A ℂ) (C : Set (Matrix A A ℂ)) (τ : Ω → Matrix A A ℂ)
    (d : Ω → ℕ) (a : ℝ) : Prop where
  success : 0 < a
  le_one : a ≤ 1
  normalized : σ.trace = 1
  total : ∑ i, τ i = a • σ
  path : ∀ i, ∃ ω ∈ C, FeedbackPath (τ i) ω (d i)

/-- Distribution of responses conditioned on success. -/
noncomputable def responseProb {A Ω : Type*} [Fintype A] (τ : Ω → Matrix A A ℂ)
    (a : ℝ) (i : Ω) : ℝ := (τ i).trace.re / a

variable {A Ω : Type*} [Fintype A] [DecidableEq A] [Fintype Ω]
    {σ ρ : Matrix A A ℂ} {C : Set (Matrix A A ℂ)} {τ : Ω → Matrix A A ℂ}
    {d : Ω → ℕ} {a ε q : ℝ}

namespace FeedbackOutput

variable (h : FeedbackOutput σ C τ d a)
include h

theorem pos (i : Ω) : 0 < d i ∧ (τ i).PosSemidef := by
  obtain ⟨_, _, hi⟩ := h.path i
  exact ⟨hi.domination.1, hi.domination.2.1⟩

theorem posSemidef : σ.PosSemidef := by
  have hp : (∑ i, τ i).PosSemidef := nonneg_iff_posSemidef.mp
    (sum_nonneg fun i _ => (h.pos i).2.nonneg)
  rw [h.total] at hp
  simpa only [inv_smul_smul₀ h.success.ne'] using hp.smul (inv_nonneg.mpr h.success.le)

theorem prob_nonneg (i : Ω) : 0 ≤ responseProb τ a i :=
  div_nonneg (Complex.nonneg_iff.1 (h.pos i).2.trace_nonneg).1 h.success.le

theorem sum_prob : ∑ i, responseProb τ a i = 1 := by
  unfold responseProb
  rw [← sum_div, ← Complex.re_sum, ← trace_sum, h.total, trace_smul, h.normalized,
    Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one, div_self h.success.ne']

end FeedbackOutput

namespace TestAgainst

variable (test : TestAgainst ρ C ε q) (out : FeedbackOutput σ C τ d a)
include test out

/-- **Distributional feedback converse.** A single test caps the
portion of each accepted branch that can resemble the target.
Equivalently this gives a constraint for every shortlist of responses
by `DiscreteEntropy.le_sum_min_iff`. -/
theorem feedback :
    1 - ε - Matrix.traceDistance ρ σ ≤
      ∑ i, min (responseProb τ a i) (q / a * (d i : ℝ) ^ 2) := by
  obtain ⟨hp, ht, P, hn, ho, hr, ha⟩ := test
  have hδ := re_trace_mul_sub_le_traceDistance hp.isHermitian out.posSemidef.isHermitian
    (ht.trans out.normalized.symm) hn ho
  refine le_trans (b := (P * σ).trace.re) (by linarith only [hr, hδ]) ?_
  have he : ∑ i, (P * τ i).trace.re / a = (P * σ).trace.re := by
    rw [← sum_div, ← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, out.total, Matrix.mul_smul,
      trace_smul, Complex.smul_re, smul_eq_mul, mul_div_cancel_left₀ _ out.success.ne']
  refine he.ge.trans (sum_le_sum fun i _ => le_min ?_ ?_)
  · have hl := (out.pos i).2.re_trace_mul_le_re_trace_mul ho
    rw [Matrix.mul_one, trace_mul_comm] at hl
    exact div_le_div_of_nonneg_right hl out.success.le
  · obtain ⟨ω, hω, hi⟩ := out.path i
    have hu := (nonneg_iff_posSemidef.mp hn).re_trace_mul_le_re_trace_mul hi.domination.2.2
    rw [Matrix.mul_smul, trace_smul, Complex.smul_re, smul_eq_mul] at hu
    rw [div_mul_eq_mul_div, mul_comm q]
    exact div_le_div_of_nonneg_right
      (hu.trans (mul_le_mul_of_nonneg_left (ha _ hω).2.2 (by positivity))) out.success.le

/-- **Postselection and worst-case feedback.** With at most `b` bits
and `k` qubits returned, the dimension sum is at most `2^(b+2k)`. -/
theorem feedback_budget :
    a * (1 - ε - Matrix.traceDistance ρ σ) ≤ q * ∑ i, (d i : ℝ) ^ 2 := by
  have h := (test.feedback out).trans (sum_le_sum fun i _ => min_le_right _ _)
  rw [← mul_sum, div_mul_eq_mul_div, le_div_iff₀' out.success] at h
  exact h

/-- **Expected information on successful runs**, in nats. Here `m`
is any lower bound on the mass passing the test. -/
theorem feedback_entropy {m : ℝ} (hm : 0 ≤ m)
    (he : m ≤ 1 - ε - Matrix.traceDistance ρ σ) (hq : 0 < q) :
    m * log (a * m / q) ≤ H (responseProb τ a) +
      2 * ∑ i, responseProb τ a i * log (d i) := by
  have hc (i) : 1 ≤ (d i : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (out.pos i).1)
  have hl := mul_log_le_H_add out.prob_nonneg out.sum_prob hc hm
    (div_pos hq out.success) (he.trans (test.feedback out))
  rw [div_div_eq_mul_div, mul_comm m a] at hl
  simpa only [Real.log_pow, Nat.cast_ofNat, mul_sum, mul_left_comm (2 : ℝ)] using hl

end TestAgainst

end Matrix
