/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Diamond.NearIdentity
import FTQCLean.Quantum.Channel.Recovery.TransposeRecovery
import QICLean.Algebra.Matrix.MatrixTracePairing

/-!
# Extracting an exact identity branch from Kraus operators

A linear combination of Kraus operators equal to the identity gives
a quantitative lower bound on the identity component in the completely
positive order. This bounds diamond error uniformly over all input and
reference systems, including for nonminimal Kraus families.
-/

open Matrix Finset IndependentNoise
open scoped ComplexOrder

namespace KrausFamily

variable {k m : Type} [Fintype k] [Fintype m]

/-- Sum of two completely positive maps, with independent Kraus labels. -/
def sumFamily (K L : KrausFamily k m) : KrausFamily k m :=
  ⟨K.Index ⊕ L.Index, Sum.elim K.op L.op⟩

omit [Fintype k] in
theorem effect_sumFamily (K L : KrausFamily k m) :
    (sumFamily K L).effect = K.effect + L.effect := by
  change (∑ i : K.Index ⊕ L.Index, ((sumFamily K L).op i)ᴴ * (sumFamily K L).op i) = _
  rw [Fintype.sum_sum_type]
  rfl

omit [Fintype m] in
theorem map_sumFamily (K L : KrausFamily k m) :
    (sumFamily K L).map = K.map + L.map := by
  refine LinearMap.ext fun ρ => ?_
  rw [map_apply, LinearMap.add_apply, map_apply, map_apply]
  change (∑ i : K.Index ⊕ L.Index, (sumFamily K L).op i * ρ * ((sumFamily K L).op i)ᴴ) = _
  rw [Fintype.sum_sum_type]
  rfl

variable [DecidableEq k]

omit [Fintype k] in
open scoped MatrixOrder in
/-- Complete a trace-nonincreasing operation, keeping its completely
positive summand explicit. -/
theorem exists_supplement [Finite k] [Nonempty m] (K : KrausFamily k m)
    (he : K.effect ≤ 1) : ∃ L : KrausFamily k m, (sumFamily K L).IsTP := by
  classical
  let _ := Fintype.ofFinite k
  let Q := CFC.sqrt (1 - K.effect)
  have hQ : Qᴴ * Q = 1 - K.effect := by
    have hh : 0 ≤ Q := CFC.sqrt_nonneg _
    rw [(Matrix.nonneg_iff_posSemidef.mp hh).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr he)]
  let T := (Capacity.prepareFin (Classical.arbitrary m)).comp (Capacity.discardFin k)
  have ht : T.IsTP := (Capacity.isTP_prepareFin _).comp (Capacity.isTP_discardFin k)
  refine ⟨T.precomp Q, ?_⟩
  have hl : (T.precomp Q).effect = Qᴴ * T.effect * Q := by
    simp only [effect, precomp, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
    rfl
  rw [isTP_iff_effect_eq_one, effect_sumFamily, hl, isTP_iff_effect_eq_one.mp ht,
    Matrix.mul_one, hQ, add_sub_cancel]

omit [Fintype k] [DecidableEq k] in
theorem op_eq_zero_of_effect_eq_zero [Finite k] {K : KrausFamily k m}
    (he : K.effect = 0) (i : K.Index) : K.op i = 0 := by
  let _ := Fintype.ofFinite k
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  apply (sum_eq_zero_iff_of_nonneg (s := univ)
    (fun j _ => (posSemidef_conjTranspose_mul_self (K.op j)).trace_nonneg)).mp _ i (mem_univ _)
  rw [← trace_sum, ← effect, he, trace_zero]

omit [DecidableEq k] in
theorem map_eq_zero_of_effect_eq_zero {K : KrausFamily k m}
    (he : K.effect = 0) : K.map = 0 :=
  LinearMap.ext fun ρ => by simp [KrausFamily.map_apply, op_eq_zero_of_effect_eq_zero he]

end KrausFamily

namespace Capacity

variable {k : Type} [Fintype k] [DecidableEq k] {p : ℝ}

/-- A decomposition as p times identity plus a completely positive
residual. Trace preservation is imposed only when using the bound. -/
def IdentityBranch (Φ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ) (p : ℝ) : Prop :=
  ∃ N : KrausFamily k k, Φ = (p : ℂ) • LinearMap.id + N.map

/-- Subtract the best common multiple of the identity along any Kraus
direction witnessing the stated weight. -/
theorem identityBranch_of_sum (K : KrausFamily k k) (c : K.Index → ℂ)
    (hc : ∑ i, star (c i) * c i = (p : ℂ))
    (hs : ∑ i, star (c i) • K.op i = (p : ℂ) • (1 : Matrix k k ℂ)) :
    IdentityBranch K.map p := by
  let N : KrausFamily k k := ⟨K.Index, fun i => K.op i - c i • 1⟩
  have ht : ∑ i, c i • (K.op i)ᴴ = (p : ℂ) • (1 : Matrix k k ℂ) := by
    simpa only [conjTranspose_sum, conjTranspose_smul, star_star, conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply] using
      congrArg Matrix.conjTranspose hs
  refine ⟨N, LinearMap.ext fun ρ => ?_⟩
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, KrausFamily.map_apply,
    KrausFamily.map_apply]
  have h (i : K.Index) :
      N.op i * ρ * (N.op i)ᴴ =
        K.op i * ρ * (K.op i)ᴴ - (star (c i) • K.op i) * ρ -
        ρ * (c i • (K.op i)ᴴ) + (star (c i) * c i) • ρ := by
    simp only [N, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      smul_sub, smul_smul]
    abel
  change _ = (p : ℂ) • ρ + ∑ i : K.Index, N.op i * ρ * (N.op i)ᴴ
  simp only [h, sum_add_distrib, sum_sub_distrib, ← Finset.sum_smul, ← Matrix.sum_mul,
    ← Matrix.mul_sum, hc, hs, ht]
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  abel

omit [DecidableEq k] in
theorem IdentityBranch.add {Φ : Matrix k k ℂ →ₗ[ℂ] Matrix k k ℂ}
    (h : IdentityBranch Φ p) (L : KrausFamily k k) : IdentityBranch (Φ + L.map) p := by
  obtain ⟨N, rfl⟩ := h
  exact ⟨N.sumFamily L, by rw [KrausFamily.map_sumFamily, add_assoc]⟩

/-- Normalize the residual into a channel, including the case of a
perfect identity branch. -/
theorem IdentityBranch.exists_residual [Nonempty k] {K : KrausFamily k k}
    (h : IdentityBranch K.map p) (hK : K.IsTP) :
    0 ≤ 1 - p ∧ ∃ L : KrausFamily k k, L.IsTP ∧
      K.map = (p : ℂ) • LinearMap.id + ((1 - p : ℝ) : ℂ) • L.map := by
  obtain ⟨N, he⟩ := h
  have hn : N.effect = ((1 - p : ℝ) : ℂ) • (1 : Matrix k k ℂ) := by
    refine Matrix.eq_of_forall_trace_mul_eq fun ρ => ?_
    have ht := KrausFamily.trace_map hK ρ
    rw [he, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, trace_add, trace_smul,
      smul_eq_mul] at ht
    rw [← KrausFamily.trace_map_eq_trace_effect_mul, Matrix.smul_mul, Matrix.one_mul,
      trace_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    exact eq_sub_of_add_eq' ht
  have hp : 0 ≤ 1 - p := by
    have h₀ := (Complex.nonneg_iff.mp
      (N.map_posSemidef (PosSemidef.one : (1 : Matrix k k ℂ).PosSemidef)).trace_nonneg).1
    rw [KrausFamily.trace_map_eq_trace_effect_mul, Matrix.mul_one, hn, trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul, trace_one, Complex.natCast_re] at h₀
    exact nonneg_of_mul_nonneg_left h₀ (by positivity)
  refine ⟨hp, ?_⟩
  rcases hp.eq_or_lt with h₀ | h₀
  · rw [← h₀, Complex.ofReal_zero, zero_smul] at hn
    exact ⟨K, hK, by rw [he, KrausFamily.map_eq_zero_of_effect_eq_zero hn, ← h₀,
      Complex.ofReal_zero, zero_smul]⟩
  let L := scaledAdjoint N.adjoint (1 - p)
  have hL : L.IsTP := by
    have hs : N.adjoint.map 1 = N.effect := by
      simp only [KrausFamily.map_apply, KrausFamily.adjoint, Matrix.mul_one,
        conjTranspose_conjTranspose, KrausFamily.effect]
    rw [KrausFamily.isTP_iff_effect_eq_one, scaledAdjoint_effect _ h₀.le, hs, hn,
      inv_smul_smul₀ (by exact_mod_cast h₀.ne')]
  refine ⟨L, hL, ?_⟩
  rw [he]
  congr 1
  refine LinearMap.ext fun ρ => ?_
  rw [LinearMap.smul_apply, KrausFamily.map_apply, KrausFamily.map_apply, Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [L, scaledAdjoint, KrausFamily.adjoint, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hp), mul_inv_cancel₀ h₀.ne',
    Complex.ofReal_one, one_smul]

theorem IdentityBranch.diamond_le [Nonempty k] {K : KrausFamily k k} (h : IdentityBranch K.map p)
    (hK : K.IsTP) : diamondNorm (LinearMap.id - K.map) ≤ 2 * (1 - p) := by
  obtain ⟨hp, L, hL, he⟩ := h.exists_residual hK
  rw [diamondNorm_sub_comm]
  exact diamondNorm_mix_sub_id_le hp hL (by rwa [sub_sub_cancel])

end Capacity
