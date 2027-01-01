/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Distillation.MagicPolytope
import QICLean.Analysis.TraceNorm.TraceDistance
import QICLean.Analysis.Support.MarginalSupport
import QICLean.Analysis.Optimization.SemidefiniteProgram
/-!
# Two examples of the trace distance

R. Trivedi, NAT3045 (Summer 2026), notes "Preliminaries: Quantum Information", §1.2, the
examples after Theorem 1.13:

* example (b): states with orthogonal supports are at trace distance one, the largest possible
  value (`Matrix.traceDistance_eq_one_of_mul_eq_zero`, with the bound
  `Matrix.traceDistance_le_one` of QICLean), and conversely states at trace distance one have
  orthogonal supports (`Matrix.mul_eq_zero_of_traceDistance_eq_one`). Orthogonality of the
  supports of two positive semidefinite matrices is `ρ σ = 0`;
* example (c): the trace distance of two one-qubit operators is half the Euclidean distance of
  their Bloch vectors (`MagicPolytope.traceDistance_bloch`). The formula holds for all real
  vectors, so the constraint `‖r‖, ‖s‖ ≤ 1` of the notes, which makes the operators states, is
  not needed.
-/

open scoped Matrix ComplexOrder MatrixOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **States with orthogonal supports are at trace distance one** (Trivedi, NAT3045 (2026),
Preliminaries, §1.2, example (b) after Theorem 1.13). For positive semidefinite `ρ`, `σ` of
unit trace with `ρ σ = 0`, `|ρ - σ| = ρ + σ`, so `δ(ρ, σ) = 1`. -/
theorem traceDistance_eq_one_of_mul_eq_zero {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) (h : ρ * σ = 0) :
    traceDistance ρ σ = 1 := by
  have hσρ : σ * ρ = 0 := by
    have := congrArg conjTranspose h
    rwa [conjTranspose_mul, hρ.isHermitian.eq, hσ.isHermitian.eq, conjTranspose_zero] at this
  have h0 : (0 : Matrix n n ℂ) ≤ ρ + σ := nonneg_iff_posSemidef.mpr (hρ.add hσ)
  have hsq : star (ρ - σ) * (ρ - σ) = (ρ + σ) * (ρ + σ) := by
    rw [star_eq_conjTranspose, (hρ.isHermitian.sub hσ.isHermitian).eq]
    simp only [sub_mul, mul_sub, add_mul, mul_add, h, hσρ, sub_zero, add_zero, zero_sub,
      sub_neg_eq_add, zero_add]
  have habs : CFC.abs (ρ - σ) = ρ + σ := by
    rw [CFC.abs, hsq, CFC.sqrt_mul_self _ h0]
  rw [traceDistance, habs, trace_add, hρ1, hσ1]
  norm_num

/-- **States at trace distance one have orthogonal supports** (Trivedi, NAT3045 (2026),
Preliminaries, §1.2, example (b) after Theorem 1.13, the converse). If `δ(ρ, σ) = 1`, the
projection `P` onto the positive part of `ρ - σ` has `tr (P ρ) = 1` and `tr (P σ) = 0`, so
`ρ = ρ P` and `P σ = 0`. -/
theorem mul_eq_zero_of_traceDistance_eq_one {ρ σ : Matrix n n ℂ} (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1)
    (h : traceDistance ρ σ = 1) : ρ * σ = 0 := by
  have hX := hρ.isHermitian.sub hσ.isHermitian
  set P := hX.posPartSupportProj with hPdef
  have hPpsd : P.PosSemidef := hX.posPartSupportProj_posSemidef
  have hPherm : P.IsHermitian := hPpsd.isHermitian
  have hpos := (re_trace_posPart_eq_traceDistance hρ.isHermitian hσ.isHermitian
    (hρ1.trans hσ1.symm)).1
  have hP : P * (ρ - σ) = (ρ - σ)⁺ := hX.posPartSupportProj_mul_self
  have h1 : ((P * ρ).trace).re ≤ ρ.trace.re :=
    hρ.re_trace_mul_le_of_le_one hX.posPartSupportProj_le_one
  rw [hρ1, Complex.one_re] at h1
  have h2 : 0 ≤ ((P * σ).trace).re := hPpsd.re_trace_mul_nonneg hσ
  have hdiff : ((P * ρ).trace).re - ((P * σ).trace).re = 1 := by
    rw [← h, ← hpos, ← hP, Matrix.mul_sub, trace_sub, Complex.sub_re]
  have him : ∀ {A B : Matrix n n ℂ}, A.IsHermitian → B.IsHermitian →
      ((A * B).trace).im = 0 := by
    intro A B hA hB
    have hs : star ((A * B).trace) = (A * B).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hA.eq, hB.eq, trace_mul_comm]
    exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hs)
  have hPσ : P * σ = 0 := by
    refine PosSemidef.mul_eq_zero_of_trace_mul_eq_zero hPpsd hσ (Complex.ext ?_ ?_)
    · rw [Complex.zero_re]
      linarith
    · exact him hPherm hσ.isHermitian
  have hQ : (1 - P).IsHermitian := isHermitian_one.sub hPherm
  have hQ2 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      hX.posPartSupportProj_mul_posPartSupportProj]
    abel
  have hQρ : (1 - P) * ρ = 0 := by
    refine hρ.proj_mul_eq_zero_of_trace_eq_zero hQ hQ2 ?_
    rw [sub_mul, Matrix.one_mul, trace_sub, hρ1]
    refine Complex.ext ?_ ?_
    · rw [Complex.sub_re, Complex.one_re, Complex.zero_re]
      linarith
    · rw [Complex.sub_im, Complex.one_im, him hPherm hρ.isHermitian, Complex.zero_im, sub_zero]
  have hρP : ρ = P * ρ := by
    rw [sub_mul, Matrix.one_mul, sub_eq_zero] at hQρ
    exact hQρ
  have hρP' : ρ = ρ * P := by
    have hc := congrArg conjTranspose hρP
    rwa [conjTranspose_mul, hρ.isHermitian.eq, hPherm.eq] at hc
  rw [hρP', Matrix.mul_assoc, hPσ, Matrix.mul_zero]

end Matrix

namespace MagicPolytope

open Matrix Finset

/-- The square of `∑ i, v i • σ_i` is `|v|² 1`. -/
theorem sum_smul_sigma_mul_self (v : Fin 3 → ℝ) :
    (∑ i, v i • sigma i) * (∑ i, v i • sigma i) = (∑ i, v i ^ 2) • (1 : Matrix F2 F2 ℂ) := by
  have h10 := sigma_anticomm (i := 1) (j := 0) (by decide)
  have h20 := sigma_anticomm (i := 2) (j := 0) (by decide)
  have h21 := sigma_anticomm (i := 2) (j := 1) (by decide)
  simp only [Fin.sum_univ_three, add_mul, mul_add, smul_mul_smul_comm, sigma_mul_self, h10, h20,
    h21]
  module

/-- **The trace distance of one-qubit operators is half the Euclidean distance of their Bloch
vectors** (Trivedi, NAT3045 (2026), Preliminaries, §1.2, example (c) after Theorem 1.13):
`δ(ρ_r, ρ_s) = ‖r - s‖ / 2` for `ρ_r = (1 + r_x X + r_y Y + r_z Z) / 2`. -/
theorem traceDistance_bloch (r s : Fin 3 → ℝ) :
    traceDistance (bloch r) (bloch s) = √(∑ i, (r i - s i) ^ 2) / 2 := by
  set v : Fin 3 → ℝ := fun i ↦ r i - s i
  set t : ℝ := √(∑ i, v i ^ 2) / 2 with ht
  have ht0 : 0 ≤ t := by positivity
  have hD : bloch r - bloch s = (2 : ℂ)⁻¹ • ∑ i, v i • sigma i := by
    simp only [bloch, v, ← smul_sub, sub_smul, Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
  have hH : (bloch r - bloch s)ᴴ = bloch r - bloch s := by
    rw [hD, conjTranspose_smul, conjTranspose_sum]
    simp [conjTranspose_smul, sigma_conjTranspose]
  have hsq : star (bloch r - bloch s) * (bloch r - bloch s) =
      ((t : ℂ) • (1 : Matrix F2 F2 ℂ)) * ((t : ℂ) • (1 : Matrix F2 F2 ℂ)) := by
    rw [star_eq_conjTranspose, hH, hD, smul_mul_smul_comm, sum_smul_sigma_mul_self,
      smul_mul_smul_comm, Matrix.one_mul]
    have hs : (t : ℂ) * t = (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * ((∑ i, v i ^ 2 : ℝ) : ℂ) := by
      have hv : 0 ≤ ∑ i, v i ^ 2 := by positivity
      rw [ht, ← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt hv]
      push_cast
      ring
    simp only [hs, mul_smul, Complex.coe_smul]
  have hb : (0 : Matrix F2 F2 ℂ) ≤ (t : ℂ) • (1 : Matrix F2 F2 ℂ) :=
    nonneg_iff_posSemidef.mpr (PosSemidef.one.smul (Complex.zero_le_real.mpr ht0))
  have habs : CFC.abs (bloch r - bloch s) = (t : ℂ) • (1 : Matrix F2 F2 ℂ) := by
    rw [CFC.abs, hsq, CFC.sqrt_mul_self _ hb]
  have hcard : Fintype.card F2 = 2 := ZMod.card 2
  rw [traceDistance, habs, trace_smul, trace_one, hcard]
  simp [ht, v]

end MagicPolytope
