/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Inverse.InverseProduct
import QICLean.Analysis.Optimization.TraceEffectTesting

/-!
# An exact optimization and a binary test on n depolarizing sites

The inverse moment is maximized on a pure product. The test bound holds
for arbitrary entangled inputs and arbitrary joint effects.
-/

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Reliability.Inverse

noncomputable section

open Reliability.Bath (Wires)

def copies (r : ℝ) : (n : ℕ) → Matrix (Wires n) (Wires n) ℂ →ₗ[ℂ]
    Matrix (Wires n) (Wires n) ℂ
  | 0 => LinearMap.id
  | n + 1 => extend r (copies r n)

theorem copies_tp {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (n : ℕ) :
    IsKrausCPTP (copies r n) := by
  induction n with
  | zero =>
    change IsKrausCPTP (LinearMap.id : Matrix Unit Unit ℂ →ₗ[ℂ] Matrix Unit Unit ℂ)
    exact isKrausCPTP_id
  | succ n ih => exact extend_tp hr hr' ih

private theorem unit_moment (h : ℝ) :
    Moment (LinearMap.id : Matrix Unit Unit ℂ →ₗ[ℂ] Matrix Unit Unit ℂ) h ↔ 1 ≤ h := by
  constructor
  · intro hm
    have hh := hm 1 PosSemidef.one (by simp)
    simpa using hh.2
  intro hh ρ _ ht
  have he : ρ = 1 := by
    ext i j
    cases i
    cases j
    simpa [Matrix.trace] using ht
  rw [he, LinearMap.id_apply, inv_one]
  exact ⟨PosDef.one, by simpa⟩

/-- Exact maximum of the trace of the inverse. Joint inputs on all n qubits
are allowed. -/
theorem optimal {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) (h : ℝ) :
    Moment (copies r n) h ↔ (4 / (1 - r ^ 2)) ^ n ≤ h := by
  have hs : 0 < 1 - r ^ 2 := by nlinarith
  induction n generalizing h with
  | zero =>
    rw [pow_zero]
    exact unit_moment h
  | succ n ih =>
    let k := h * (1 - r ^ 2) / 4
    have he : h = 4 * k / (1 - r ^ 2) := by
      unfold k
      field_simp
    have ht := multiplicative (h := k) hr hr' (copies_tp hr hr'.le n)
    rw [← he] at ht
    refine ht.trans ((ih k).trans ?_)
    unfold k
    rw [pow_succ _ n, ← mul_div_assoc, div_le_iff₀ hs, le_div_iff₀ (by norm_num)]

variable {B : Type} [Fintype B] [DecidableEq B]

theorem test {ρ M : Matrix B B ℂ} (hρ : ρ.PosDef)
    (hm : M.PosSemidef) (hc : (1 - M).PosSemidef) :
    M.trace.re ^ 2 ≤ ρ⁻¹.trace.re * (M * ρ).trace.re := by
  have h (s : ℝ) :
      0 ≤ ρ⁻¹.trace.re * (s * s) + (-2 * M.trace.re) * s + (M * ρ).trace.re := by
    have hp := hm.re_trace_mul_nonneg
      (hρ.inv.posSemidef.conjTranspose_mul_mul_same (ρ - s • (1 : Matrix B B ℂ)))
    have hh := hc.re_trace_mul_nonneg hρ.inv.posSemidef
    rw [sub_mul, one_mul, trace_sub, Complex.sub_re] at hh
    simp only [conjTranspose_sub, hρ.isHermitian.eq, conjTranspose_smul, star_trivial,
      conjTranspose_one, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, right hρ,
      left hρ, one_mul, mul_one, trace_sub, trace_smul, Complex.sub_re, Complex.smul_re,
      smul_eq_mul] at hp
    linarith [mul_nonneg hh (sq_nonneg s)]
  have he := discrim_le_zero h
  unfold discrim at he
  linarith

/-- The probability of any effect of normalized trace a is at least
a² (1-r²)ⁿ. No basis restriction is imposed on the effect. -/
theorem rare {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ)
    {ρ M : Matrix (Wires n) (Wires n) ℂ}
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hm : M.PosSemidef) (hc : (1 - M).PosSemidef) :
    (M.trace.re / 2 ^ n) ^ 2 * (1 - r ^ 2) ^ n ≤ (M * copies r n ρ).trace.re := by
  obtain ⟨hd, hu⟩ := (optimal hr hr' n _).mpr le_rfl ρ hρ ht
  have hh := (test hd hm hc).trans
    (mul_le_mul_of_nonneg_right hu (hm.re_trace_mul_nonneg hd.posSemidef))
  have hs : 0 < 1 - r ^ 2 := by nlinarith
  rw [div_pow] at hh
  rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul,
    show (2 : ℝ) ^ 2 = 4 by norm_num]
  rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs n)] at hh
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm _ (4 ^ n)]
  exact hh

end

end Reliability.Inverse
