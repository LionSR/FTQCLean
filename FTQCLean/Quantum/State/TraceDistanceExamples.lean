/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.MagicPolytope
import QICLean.Analysis.TraceNorm.TraceDistance
/-!
# Two examples of the trace distance

R. Trivedi, NAT3045 (Summer 2026), notes "Preliminaries: Quantum Information", §1.2, the
examples after Theorem 1.13:

* example (b): states with orthogonal supports are at trace distance one, the largest possible
  value (`Matrix.traceDistance_eq_one_of_mul_eq_zero`, with the bound
  `Matrix.traceDistance_le_one` of QICLean). Orthogonality of the supports of two positive
  semidefinite matrices is `ρ σ = 0`;
* example (c): the trace distance of two one-qubit operators is half the Euclidean distance of
  their Bloch vectors (`MagicPolytope.traceDistance_bloch`). The formula holds for all real
  vectors, so the constraint `‖r‖, ‖s‖ ≤ 1` of the notes, which makes the operators states, is
  not needed.

The converse in example (b), that trace distance one forces orthogonal supports, is not proved
here.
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
