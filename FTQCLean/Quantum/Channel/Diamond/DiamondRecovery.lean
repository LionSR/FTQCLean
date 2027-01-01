/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.KrausSupport
import FTQCLean.Quantum.Channel.Diamond.DiamondFidelity

/-!
# Worst-case recovery from output scale and environment support

For a channel K let b bound the largest eigenvalue of K(I) and
let Q fix the complementary output on the identity. Write r for
the squared Hilbert–Schmidt norm of Q. A completed scaled adjoint
recovers an identity component of weight 1/(br). If Q is a support
projection then r is its rank.
-/

open Matrix Finset KrausFamily IndependentNoise
open scoped MatrixOrder ComplexOrder

namespace Capacity

variable {k m : Type} [Fintype k] [Fintype m] [DecidableEq k]
  {K : KrausFamily k m} {b r : ℝ}

private theorem coefficient_sum {α : Type} [Fintype α] (Q : Matrix α α ℂ) :
    ∑ i, ∑ j, Q i j * star (Q i j) = (Qᴴ * Q).trace := by
  rw [trace_mul_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]

/-- The identity coefficient is fixed before completing the decoder.
No spectral decomposition of the Kraus Gram matrix is required. -/
theorem scaledAdjoint_identityBranch (hK : K.IsTP) (hb : 0 < b) (hr : 0 < r)
    {Q : Matrix K.Index K.Index ℂ} (hQ : Q * K.complementary 1 = K.complementary 1)
    (hq : (Qᴴ * Q).trace = (r : ℂ)) :
    IdentityBranch ((scaledAdjoint K b).comp K).map (1 / (b * r)) := by
  let s := Real.sqrt b⁻¹
  let c (x : K.Index × K.Index) := ((s / r : ℝ) : ℂ) * star (Q x.1 x.2)
  have h₁ : (s / r) * (s / r) * r = 1 / (b * r) := by
    rw [div_mul_div_comm, show s * s = b⁻¹ from Real.mul_self_sqrt (by positivity)]
    field_simp
  have h₂ : s / r * s = 1 / (b * r) := by
    rw [div_mul_eq_mul_div, show s * s = b⁻¹ from Real.mul_self_sqrt (by positivity)]
    field_simp
  apply identityBranch_of_sum _ c
  · change ∑ x : K.Index × K.Index, star (c x) * c x = _
    rw [Fintype.sum_prod_type]
    calc
      _ = ((s / r : ℝ) : ℂ) * (s / r : ℝ) * ∑ i, ∑ j, Q i j * star (Q i j) := by
        simp only [mul_sum]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        simp only [c, star_mul, starRingEnd_self_apply, Complex.star_def, Complex.conj_ofReal]
        ring
      _ = _ := by rw [coefficient_sum, hq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, h₁]
  change ∑ x : K.Index × K.Index, star (c x) •
    (((s : ℂ) • (K.op x.1)ᴴ) * K.op x.2) = _
  rw [Fintype.sum_prod_type]
  calc
    _ = ((s / r * s : ℝ) : ℂ) • ∑ i, ∑ j, Q i j • ((K.op i)ᴴ * K.op j) := by
      simp only [Finset.smul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [c, star_mul, starRingEnd_self_apply, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, smul_smul, Complex.ofReal_mul]
      congr 1
      ring
    _ = _ := by rw [hK.sum_adjoint_mul_of_complementary hQ, h₂]

variable [DecidableEq m] [Nonempty k]

/-- **Identity component of approximate recovery.** The bound uses
only an operator inequality for the output and a support relation for
the environment. Extra unoccupied environment dimensions cost nothing. -/
theorem exists_identity_recovery (hK : K.IsTP) (hb : 0 < b) (hr : 0 < r)
    (hB : K.map 1 ≤ b • (1 : Matrix m m ℂ)) {Q : Matrix K.Index K.Index ℂ}
    (hQ : Q * K.complementary 1 = K.complementary 1) (hq : (Qᴴ * Q).trace = (r : ℂ)) :
    ∃ D : KrausFamily m k, D.IsTP ∧ IdentityBranch (D.map ∘ₗ K.map) (1 / (b * r)) := by
  let A := scaledAdjoint K b
  have ha : A.effect ≤ 1 := by
    rw [scaledAdjoint_effect _ hb.le, ← Complex.ofReal_inv, Complex.coe_smul]
    exact (smul_le_smul_of_nonneg_left hB (inv_nonneg.mpr hb.le)).trans_eq
      (inv_smul_smul₀ hb.ne' _)
  obtain ⟨L, hl⟩ := exists_supplement A ha
  refine ⟨A.sumFamily L, hl, ?_⟩
  have he (D : KrausFamily m k) : D.map ∘ₗ K.map = (D.comp K).map :=
    LinearMap.ext fun ρ => (map_comp D K ρ).symm
  rw [map_sumFamily, LinearMap.add_comp, he, he]
  exact (scaledAdjoint_identityBranch hK hb hr hQ hq).add _

/-- **Worst-case direct bound.** Entanglement with a reference system
of arbitrary dimension is allowed. -/
theorem exists_diamond_recovery (hK : K.IsTP) (hb : 0 < b) (hr : 0 < r)
    (hB : K.map 1 ≤ b • (1 : Matrix m m ℂ)) {Q : Matrix K.Index K.Index ℂ}
    (hQ : Q * K.complementary 1 = K.complementary 1) (hq : (Qᴴ * Q).trace = (r : ℂ)) :
    ∃ D : KrausFamily m k, D.IsTP ∧ diamondNorm (LinearMap.id - D.map ∘ₗ K.map) ≤
      2 * (1 - 1 / (b * r)) := by
  obtain ⟨D, hd, he⟩ := exists_identity_recovery hK hb hr hB hQ hq
  have hm : D.map ∘ₗ K.map = (D.comp K).map := LinearMap.ext fun ρ => (map_comp D K ρ).symm
  refine ⟨D, hd, ?_⟩
  rw [hm] at he ⊢
  exact he.diamond_le (hd.comp hK)

end Capacity
