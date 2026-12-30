/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.WeylMoments
import FTQCLean.Quantum.Code.WeightEnumerator
import FTQCLean.Clifford.QuditGenerationAll

/-!
# Comparing two matrices through their Pauli coefficients

Use the real part of the product of two Pauli coefficients, with one
conjugated. Its total variation is bounded by the geometric mean of the
two squared Hilbert-Schmidt norms, up to normalization. Its Fourier
transform measures a trace pairing with the second matrix conjugated by
each possible Pauli.
-/

open Matrix Finset
open QuditPauli (weylFourier weylFourier_zero phaseChar_form_re_comm weight_moments)
open scoped Polynomial

noncomputable section

namespace Reliability.PauliPair

open Pauli

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Matrices acting on a qubit register. -/
abbrev Op (ι : Type) := Matrix (ι → F2) (ι → F2) ℂ

/-- A signed weight, bilinear over the reals. -/
def pair (M N : Op ι) (u : Symp ι F2) : ℝ :=
  ((sigma u * Mᴴ).trace * (sigma u * N).trace).re

private theorem phase (a : F2) :
    QuditPauli.phaseChar 2 a = (f2Sign a : ℂ) := by
  rw [BookClifford.phaseChar_two_apply, ← Pauli.phaseChar_toPhase,
    phaseChar_toPhase_eq_f2Sign]

/-- The Pauli trace identity with the real Weyl transform. -/
theorem transform (M N : Op ι) (v : Symp ι F2) :
    weylFourier (pair M N) v = ((2 : ℝ) ^ Fintype.card ι)⁻¹ *
      (sigma v * Mᴴ * sigma v * N).trace.re := by
  rw [trace_sigma_mul_mul_sigma_mul]
  simp only [weylFourier, pair, phaseChar_form_re_comm _ v, Nat.cast_ofNat]
  simp only [phase, ← Complex.ofReal_intCast, Complex.ofReal_re, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum, mul_assoc]
  rw [← inv_pow, sq, mul_assoc]

theorem total (M N : Op ι) :
    ∑ u, pair M N u = (2 : ℝ) ^ Fintype.card ι * (Mᴴ * N).trace.re := by
  have hh := transform M N 0
  rw [weylFourier_zero, sigma_zero, Matrix.one_mul, Matrix.mul_one] at hh
  norm_num only [Nat.cast_ofNat] at hh
  field_simp at hh
  exact hh

theorem trace_star (M : Op ι) (u : Symp ι F2) :
    (sigma u * Mᴴ).trace = star (sigma u * M).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_sigma, trace_mul_comm]

theorem self (M : Op ι) (u : Symp ι F2) :
    pair M M u = ‖(sigma u * M).trace‖ ^ 2 := by
  rw [pair, trace_star, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- A total variation bound for a pair of matrices, without any
positivity or Hermiticity restriction. -/
theorem variation (M N : Op ι) :
    (∑ u, |pair M N u|) ^ 2 ≤ ((2 : ℝ) ^ Fintype.card ι * (Mᴴ * M).trace.re) *
      ((2 : ℝ) ^ Fintype.card ι * (Nᴴ * N).trace.re) := by
  rw [← total, ← total]
  simp_rw [self]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq (univ : Finset (Symp ι F2))
    (fun u ↦ ‖(sigma u * M).trace‖) (fun u ↦ ‖(sigma u * N).trace‖))
  refine pow_le_pow_left₀ (by positivity) (sum_le_sum fun u _ ↦ ?_) 2
  rw [pair, trace_star]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star])

/-- If all Pauli conjugations up to weight t give the same pairing, the
signed weight integrates every polynomial of degree at most t as a point
mass at zero. -/
theorem moments {M N : Op ι} {t : ℕ} {a : ℝ}
    (h : ∀ v, Symp.weight v ≤ t → (sigma v * Mᴴ * sigma v * N).trace.re = a)
    {p : ℝ[X]} (hp : p.natDegree ≤ t) :
    ∑ u, p.eval (Symp.weight u : ℝ) * pair M N u =
      p.eval 0 * ((2 : ℝ) ^ Fintype.card ι * a) := by
  let g (u : Symp ι F2) := if u = 0 then (2 : ℝ) ^ Fintype.card ι * a else 0
  have hh (v : Symp ι F2) (hv : Symp.weight v ≤ t) :
      weylFourier (pair M N) v = weylFourier g v := by
    rw [transform, h v hv]
    simp [g, weylFourier, mul_ite, AddChar.map_zero_eq_one]
    field_simp
  rw [weight_moments (by decide : 1 < 2) hh hp]
  simp [g, mul_ite]

/-- A polynomial bounded on the nonvanishing weights bounds the
amplification required to transport a matrix through t errors. -/
theorem amplification {M N : Op ι} {d t : ℕ} {a b : ℝ} (ha : 0 < a)
    (hm : (Mᴴ * M).trace.re = a) (hn : (Nᴴ * N).trace.re = b)
    (hz : ∀ u, Symp.weight u < d → (sigma u * M).trace = 0)
    (h : ∀ v, Symp.weight v ≤ t → (sigma v * Mᴴ * sigma v * N).trace.re = a)
    {p : ℝ[X]} (hp : p.natDegree ≤ t)
    (hb : ∀ j : ℕ, d ≤ j → j ≤ Fintype.card ι → |p.eval (j : ℝ)| ≤ 1) :
    p.eval 0 ^ 2 * a ≤ b := by
  let D := (2 : ℝ) ^ Fintype.card ι
  have he : |p.eval 0 * (D * a)| ≤ ∑ u, |pair M N u| := by
    unfold D
    rw [← moments h hp]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun u _ ↦ ?_)
    rw [abs_mul]
    rcases lt_or_ge (Symp.weight u) d with hu | hu
    · simp [pair, trace_star, hz u hu]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb _ hu (Symp.weight_le_card _))
  have hs := (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (variation M N)
  rw [sq_abs, hm, hn] at hs
  have hD : 0 < D := by unfold D; positivity
  apply le_of_mul_le_mul_left _ (show 0 < D ^ 2 * a by positivity)
  change (p.eval 0 * (D * a)) ^ 2 ≤ D * a * (D * b) at hs
  linarith only [hs]

end Reliability.PauliPair

end
