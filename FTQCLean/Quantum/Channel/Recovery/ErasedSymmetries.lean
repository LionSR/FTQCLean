/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Achievability

/-!
# Entanglement fidelity under an erased symmetry

If a channel cannot distinguish the input from conjugation by any of `m` mutually
Hilbert–Schmidt orthogonal unitaries, its entanglement fidelity is at most `1/m`.
The result applies to the decoded channel and places no covariance assumption on the
decoder. A unitary supported on erased sites is invisible to partial trace.
-/

open Matrix Finset
open scoped ComplexOrder

namespace Capacity

variable {k τ : Type} [Fintype k] [DecidableEq k] [Nonempty k]
  [Fintype τ] [DecidableEq τ]

omit [DecidableEq k] in
/-- Bessel's inequality in trace form for matrices of squared Hilbert–Schmidt norm
`|k|`. Adjointing the test matrix turns the coefficient into an ordinary trace product. -/
theorem sum_normSq_trace_mul_le (L : τ → Matrix k k ℂ)
    (ho : ∀ i j, ((L i)ᴴ * L j).trace = if i = j then (Fintype.card k : ℂ) else 0)
    (K : Matrix k k ℂ) :
    ∑ i, Complex.normSq (K * L i).trace ≤
      (Fintype.card k : ℝ) * (Kᴴ * K).trace.re := by
  let c (i : τ) := (K * L i).trace
  let Y := ∑ i, star (c i) • L i
  let R := (Fintype.card k : ℂ) • Kᴴ - Y
  have hr (i : τ) : ((L i)ᴴ * R).trace = 0 := by
    simp only [R, Y, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sum, trace_sub,
      trace_smul, Matrix.trace_sum, smul_eq_mul, ho, mul_ite, mul_zero, sum_ite_eq,
      mem_univ, ite_true, ← conjTranspose_mul, trace_conjTranspose, c]
    ring
  have hy : (Yᴴ * R).trace = 0 := by
    simp only [Y, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.trace_sum, trace_smul, hr, smul_zero, sum_const_zero]
  have hky : (K * Y).trace = ((∑ i, Complex.normSq (c i) : ℝ) : ℂ) := by
    simp only [Y, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, trace_smul, smul_eq_mul,
      Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Complex.star_def, c]
  have hpos := (Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self R).trace_nonneg).1
  have he : (Rᴴ * R).trace = (Fintype.card k : ℂ) * (K * R).trace := by
    rw [show Rᴴ = (Fintype.card k : ℂ) • K - Yᴴ by simp [R],
      Matrix.sub_mul, Matrix.smul_mul, trace_sub, trace_smul, hy, sub_zero, smul_eq_mul]
  rw [he] at hpos
  have hkr : (K * R).trace = (Fintype.card k : ℂ) * (Kᴴ * K).trace -
      ((∑ i, Complex.normSq (c i) : ℝ) : ℂ) := by
    rw [show K * R = (Fintype.card k : ℂ) • (K * Kᴴ) - K * Y by
      rw [show R = (Fintype.card k : ℂ) • Kᴴ - Y from rfl, Matrix.mul_sub, Matrix.mul_smul]]
    rw [trace_sub, trace_smul, smul_eq_mul, hky, trace_mul_comm K Kᴴ]
  rw [hkr] at hpos
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.sub_re, Complex.ofReal_re] at hpos
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hpos (by positivity))

/-- For a trace-preserving channel, the entanglement fidelities after
precomposing with orthogonal input transformations sum to at most one.
The transformations need not be invisible to the channel. -/
theorem sum_entFidelity_precomp_le {K : KrausFamily k k} (hK : K.IsTP)
    (L : τ → Matrix k k ℂ)
    (ho : ∀ i j, ((L i)ᴴ * L j).trace = if i = j then (Fintype.card k : ℂ) else 0) :
    ∑ i, entFidelity (K.precomp (L i)).map ≤ 1 := by
  have heff : ∑ a, ((K.op a)ᴴ * K.op a).trace.re = Fintype.card k := by
    rw [← Complex.re_sum, ← Matrix.trace_sum]
    change K.effect.trace.re = _
    rw [KrausFamily.isTP_iff_effect_eq_one.1 hK, trace_one, Complex.natCast_re]
  simp_rw [entFidelity_map]
  change (∑ i, (∑ a, Complex.normSq (K.op a * L i).trace) / (Fintype.card k : ℝ) ^ 2) ≤ 1
  rw [← sum_div, sum_comm, div_le_iff₀ (by positivity : 0 < (Fintype.card k : ℝ) ^ 2)]
  apply (sum_le_sum fun a _ => sum_normSq_trace_mul_le L ho (K.op a)).trans
  rw [← mul_sum, heff, sq, one_mul]

/-- **Fidelity bound from invisible symmetries.** Each orthogonal input transformation
with the same output uses the same share of the total entanglement fidelity budget. -/
theorem card_mul_entFidelity_le_one {K : KrausFamily k k} (hK : K.IsTP)
    (L : τ → Matrix k k ℂ)
    (ho : ∀ i j, ((L i)ᴴ * L j).trace = if i = j then (Fintype.card k : ℂ) else 0)
    (hs : ∀ i ρ, K.map (L i * ρ * (L i)ᴴ) = K.map ρ) :
    (Fintype.card τ : ℝ) * entFidelity K.map ≤ 1 := by
  have he (i : τ) : (K.precomp (L i)).map = K.map :=
    LinearMap.ext fun ρ => (KrausFamily.map_precomp _ _ _).trans (hs i ρ)
  simpa only [he, sum_const, card_univ, nsmul_eq_mul] using sum_entFidelity_precomp_le hK L ho

end Capacity

namespace KrausFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- Partial trace is cyclic with respect to operators on the traced-out sites. -/
theorem traceOut_cyclic {E : Finset ι} {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hU : U.IsSupportedOn E) (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (traceOut (X := X) E).map (U * ρ) = (traceOut (X := X) E).map (ρ * U) := by
  obtain ⟨B, rfl⟩ := Matrix.isSupportedOn_iff_exists_placeOn.1 hU
  ext y y'
  simp only [map_traceOut_apply, Matrix.mul_apply, Register.sum_cut E, placeOn_cut_apply,
    ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-- Conjugation on erased qubits is invisible to the surviving register. -/
theorem traceOut_conj {E : Finset ι} {U : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hU : U.IsSupportedOn E) (hu : Uᴴ * U = 1) (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    (traceOut (X := X) E).map (U * ρ * Uᴴ) = (traceOut (X := X) E).map ρ := by
  rw [Matrix.mul_assoc, traceOut_cyclic hU, Matrix.mul_assoc, hu, Matrix.mul_one]

end KrausFamily
