/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.DecoderScore
import FTQCLean.Quantum.Channel.Erasure.Achievability
import FTQCLean.Quantum.State.SpectralCap

/-!
# Normalization of worst-case channel error

For a channel the error on a maximally entangled input bounds
the failure of the projection onto that input. Thus the factor
one half in diamond distance is valid on the converse side
as well as the achievability side.
-/

open Matrix Finset Capacity IndependentNoise
open scoped ComplexOrder MatrixOrder

namespace Capacity

variable {B I : Type} [Fintype B] [DecidableEq B] [Fintype I]
    {K : KrausFamily B B}

omit [Fintype I] in
/-- Sharpen `one_sub_entFidelity_le_diamondNorm` for trace-preserving
channels. The general linear-map estimate does not require positivity
or equal traces. -/
theorem one_sub_entFidelity_le_half_diamondNorm [Nonempty B] (hk : K.IsTP) :
    1 - entFidelity K.map ≤ diamondNorm (LinearMap.id - K.map) / 2 := by
  let P := maxEntState B
  have hp : P.PosSemidef := posSemidef_self_mul_conjTranspose _
  have hi : P * P = P := by
    unfold P maxEntState
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (maxEntCol B)ᴴ,
      maxEntCol_isometry, Matrix.one_mul]
  have ht : P.trace = 1 := by
    unfold P maxEntState
    rw [trace_mul_comm, maxEntCol_isometry, trace_one, Fintype.card_unit, Nat.cast_one]
  have hl : P ≤ 1 := by
    apply sub_nonneg.mp
    have hn := (posSemidef_self_mul_conjTranspose (1 - P)).nonneg
    rwa [conjTranspose_sub, hp.isHermitian.eq, conjTranspose_one, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero] at hn
  have he := re_trace_mul_sub_le_traceDistance hp.isHermitian
    ((K.ampl B).map_posSemidef hp).isHermitian (KrausFamily.trace_map (hk.ampl B) _).symm
      hp.nonneg hl
  have hf : (P * (K.ampl B).map P).trace.re = entFidelity K.map := by
    rw [trace_mul_comm, KrausFamily.map_ampl, trace_blockExt_maxEntState_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, entFidelity, inv_pow, inv_mul_eq_div]
  rw [hi, ht, Complex.one_re, hf, KrausFamily.map_ampl, traceDistance,
    ← rectangularTraceNorm_eq_re_trace_abs] at he
  have hd := le_diamondNorm (LinearMap.id - K.map) rectangularTraceNorm_maxEntState
  rw [blockExt_sub_map, blockExt_id] at hd
  exact he.trans (div_le_div_of_nonneg_right hd (by norm_num))

/-- A convex mixture pays its average diamond distance. -/
theorem half_diamondNorm_average_le {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (L : I → (Matrix B B ℂ →ₗ[ℂ] Matrix B B ℂ)) :
    diamondNorm (LinearMap.id - ∑ i, (p i : ℂ) • L i) / 2 ≤
      ∑ i, p i * (diamondNorm (LinearMap.id - L i) / 2) := by
  have he : LinearMap.id - ∑ i, (p i : ℂ) • L i =
      ∑ i, (p i : ℂ) • (LinearMap.id - L i) := by
    simp only [smul_sub, sum_sub_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum,
      ht, Complex.ofReal_one, one_smul]
  rw [he]
  refine (div_le_div_of_nonneg_right (diamondNorm_sum_le ..)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [diamondNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp i), mul_div_assoc]

theorem half_diamondNorm_sub_le_one (hk : K.IsTP) :
    diamondNorm (LinearMap.id - K.map) / 2 ≤ 1 := by
  have ht := (diamondNorm_sub_le LinearMap.id K.map).trans
    (add_le_add diamondNorm_id_le (diamondNorm_map_le_one hk))
  linarith

end Capacity
