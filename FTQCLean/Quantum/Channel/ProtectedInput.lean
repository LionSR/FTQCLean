/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.FidelityProcessing

/-!
# Protection of a subspace of resource states

Suppose a trace-preserving channel gives the requested output
on every vector in the range of a projector. For an arbitrary
positive input, squared fidelity with the requested output
is at least the mass on that subspace. Cross terms need not
vanish, even when the channel corrects the subspace exactly.
-/

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace KrausFamily

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {K : KrausFamily A B} {ρ : Matrix B B ℂ} {P ω : Matrix A A ℂ}

omit [DecidableEq A] [DecidableEq B] [Fintype B] in
private theorem map_gram (h : ∀ v : A → ℂ, P *ᵥ v = v →
    K.map (vecMulVec v (star v)) = (vecMulVec v (star v)).trace • ρ)
    {X : Matrix A A ℂ} (hx : P * X = X) :
    K.map (X * Xᴴ) = (X * Xᴴ).trace • ρ := by
  let v (i j : A) := X j i
  have he : X * Xᴴ = ∑ i, vecMulVec (v i) (star (v i)) := by
    ext j k
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.sum_apply, vecMulVec_apply,
      Pi.star_apply, v]
  have hm (i) : P *ᵥ v i = v i := by
    funext j
    exact congrFun (congrFun hx j) i
  rw [he, map_sum, trace_sum, Finset.sum_smul]
  exact sum_congr rfl fun i _ => h _ (hm i)

/-- Even without dephasing, the success probability of a hypothetical
projection lower bounds squared fidelity after the channel. -/
theorem IsTP.le_fidelity_sq_of_projected (hk : K.IsTP)
    (hp : P.IsHermitian) (hi : P * P = P)
    (h : ∀ v : A → ℂ, P *ᵥ v = v →
      K.map (vecMulVec v (star v)) = (vecMulVec v (star v)).trace • ρ)
    (hw : ω.PosSemidef) :
    (P * ω).trace.re ≤ rootFidelity (K.map ω) ρ ^ 2 := by
  let p := (P * ω).trace.re
  by_cases hp0 : 0 < p
  · let X := CFC.sqrt ω
    let Y := (Real.sqrt p)⁻¹ • (P * X)
    have hx : X * Xᴴ = ω := hw.sqrt_gram
    have hs : 0 < Real.sqrt p := by positivity
    have he : P * Y = Y := by
      unfold Y
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, hi]
    have htp : (P * ω).trace = (p : ℂ) := by
      have hpp : P.PosSemidef := by
        simpa only [hp.eq, hi] using posSemidef_conjTranspose_mul_self P
      exact Complex.ext rfl (Complex.nonneg_iff.mp (hpp.trace_mul_nonneg hw)).2.symm
    have hy : (Y * Yᴴ).trace = 1 := by
      unfold Y
      rw [conjTranspose_smul, star_trivial, conjTranspose_mul, hp.eq,
        Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_assoc P X,
        hx, trace_smul, trace_smul, trace_mul_cycle, hi, htp, smul_smul,
        ← mul_inv, Real.mul_self_sqrt hp0.le, ← Complex.coe_smul, smul_eq_mul,
        Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast hp0.ne')]
    have hf := (re_trace_mul_conjTranspose_le_rootFidelity hx
      (show Y * Yᴴ = _ from rfl)).trans
      (hk.rootFidelity_le hw (posSemidef_self_mul_conjTranspose Y))
    rw [map_gram h he, hy, one_smul] at hf
    have hj : (X * Yᴴ).trace.re = Real.sqrt p := by
      unfold Y
      rw [conjTranspose_smul, star_trivial, conjTranspose_mul, hp.eq, Matrix.mul_smul,
        ← Matrix.mul_assoc, hx, trace_smul, trace_mul_comm, Complex.smul_re,
        smul_eq_mul, show (P * ω).trace.re = p from rfl, inv_mul_eq_iff_eq_mul₀ hs.ne',
        Real.mul_self_sqrt hp0.le]
    rw [hj] at hf
    exact (Real.sqrt_le_iff.mp hf).2
  · exact (le_of_not_gt hp0).trans (sq_nonneg _)

end KrausFamily
