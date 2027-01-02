/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Cuts.Spectrum

/-!
# An overlap bound for a measured suffix

A measured suffix has one multilinear response for each possible outcome,
with a common schedule and common permitted perturbations. The hypotheses
separate the reset and perturbation identities, trace normalization, and
the final two-observer Cauchy--Schwarz inequality.
-/

namespace Reliability

open Finset Real Interior

variable {G A R E Z : Type*} [Fintype G] [DecidableEq G] [Fintype R]
variable [AddCommGroup A] [Module ℂ A]
variable [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
variable [Fintype Z] {k t : ℕ} {p d Λ : ℝ}

/-- Coefficients and scalar responses of a complete list of outcomes. -/
structure Measurement (S : LayeredSchedule G k t) (K : Interior G A R) (p d : ℝ)
    (E Z : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℂ E]
    [Fintype Z] where
  vector : Z → MultilinearMap (RingHom.id ℂ) (fun _ : G ↦ A) E
  prob : Z → Scalar G A
  labelTrace : Z → Scalar G A
  normal : ∑ z, (prob z K.center).re = 1
  trace : ∑ z, (labelTrace z K.center).re = d
  admissible : ∀ z, K.Pointwise (vector z) (prob z) (labelTrace z)
  resets : ∀ z, S.HasResets p (prob z K.center).re (fun x ↦ vector z (K.columns K.center x))

namespace Measurement

variable {S : LayeredSchedule G k t} {K : Interior G A R}

variable (M : Measurement S K p d E Z)

/-- Terminal energy and weights at the central maps. -/
noncomputable def readout : Readout Z d where
  q z := (M.prob z K.center).re
  r z := (M.labelTrace z K.center).re
  e z := ∑ x, ‖S.vacuum (fun x ↦ M.vector z (K.columns K.center x)) x‖ ^ 2
  q_nonneg z := (M.admissible z K.center K.central).1
  r_nonneg z := (M.admissible z K.center K.central).2.1
  e_nonneg _ := sum_nonneg fun _ _ ↦ sq_nonneg _
  total := M.normal
  trace := M.trace

variable [Nonempty R]

/-- Every outcome satisfies the rare-event estimate. -/
theorem rare_readout (hp : 0 < p) (h1 : p ≤ 1) (hk : 0 < k)
    (hΛ : 0 ≤ Λ) (he : exp (-Λ) = K.decay) :
    M.readout.Rare (exponent p k Λ t) :=
  fun z ↦ K.rare S (M.vector z) (M.prob z) (M.labelTrace z)
    hp h1 hk hΛ he (M.admissible z) (M.resets z)

/-- The overlap of a pair of outcomes with the uniform diagonal, starting
from the local hypotheses. The number of active sites does not appear. -/
theorem suffix_overlap (N : Measurement S K p d E Z) (P : Z → ℝ)
    (hp : 0 < p) (h1 : p ≤ 1) (hk : 0 < k) (hΛ : 0 ≤ Λ) (he : exp (-Λ) = K.decay)
    (hd : 0 < d) (hn : ∀ z, 0 ≤ P z)
    (hc : ∀ z, P z ^ 2 ≤ M.readout.e z * N.readout.e z) {w : ℝ} (hw : 0 < w) :
    (∑ z, min (P z) (1 / w)) ≤ (d / w) ^ (exponent p k Λ t / (1 + exponent p k Λ t)) :=
  M.readout.overlap N.readout P (exponent_pos hp hk hΛ).le hd
    (M.rare_readout hp h1 hk hΛ he) (N.rare_readout hp h1 hk hΛ he) hn hc hw

end Measurement

/-- Inverting the overlap bound gives the number of natural units of log
dimension that may be missing at this cut. -/
theorem cut_size {d w z δ : ℝ} (hd : 0 < d) (hw : 0 < w) (hz : 0 < z) (hδ : 0 < δ)
    (h : z ≤ (d / w) ^ (δ / (1 + δ))) :
    log w - log d ≤ (1 + 1 / δ) * -log z := by
  have hh := log_le_log hz h
  rw [log_rpow (by positivity), log_div hd.ne' hw.ne', div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)] at hh
  field_simp
  linarith

/-- The factor in the cut bound grows at most exponentially in distance
from the output, including distance zero. -/
theorem inverse_gain {a b Λ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hΛ : 0 ≤ Λ) (t : ℕ) :
    1 + 1 / gain a b Λ t ≤
      (3 + 2 * Λ / a) * (2 + 2 * b / a) ^ t := by
  have hh : cost a b t ≤ (2 + 2 * b / a) ^ t / a :=
    (le_add_of_nonneg_right (multiplier_nonneg ha hb (t + 1))).trans (cost_bound ha hb t)
  have he : 1 ≤ (2 + 2 * b / a) ^ t :=
    one_le_pow₀ (by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb) ha.le])
  rw [gain, one_div, one_div, inv_inv]
  have hm := mul_le_mul_of_nonneg_left hh hΛ
  simp only [div_eq_mul_inv] at he hm ⊢
  linarith

namespace Measurement

variable [Nonempty R] {S : LayeredSchedule G k t} {K : Interior G A R}
variable (M N : Measurement S K p d E Z) (P : Z → ℝ)

/-- The explicit lower bound on log dimension at any cut. The overlap z
can be any positive lower bound on the actual mass shared with the uniform
diagonal. -/
theorem dimension_deficit (hp : 0 < p) (h1 : p ≤ 1) (hk : 0 < k)
    (hΛ : 0 ≤ Λ) (he : exp (-Λ) = K.decay) (hd : 0 < d) (hn : ∀ z, 0 ≤ P z)
    (hc : ∀ z, P z ^ 2 ≤ M.readout.e z * N.readout.e z)
    {w z : ℝ} (hw : 0 < w) (hz : 0 < z) (hz1 : z ≤ 1)
    (hov : z ≤ ∑ y, min (P y) (1 / w)) :
    log w - log d ≤ (3 + 2 * Λ / rise p k) *
      (2 + 2 * loss p k / rise p k) ^ t * -log z := by
  have ho := M.suffix_overlap N P hp h1 hk hΛ he hd hn hc hw
  refine (cut_size hd hw hz (exponent_pos hp hk hΛ) (hov.trans ho)).trans ?_
  exact mul_le_mul_of_nonneg_right (inverse_gain (rise_pos hp hk) (loss_nonneg hp hk) hΛ t)
    (neg_nonneg.mpr (log_nonpos hz.le hz1))

end Measurement


end Reliability
