/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Diamond.DiamondRecovery
import FTQCLean.Quantum.Channel.Recovery.FlatConverse

/-!
# Simultaneous optimal recovery for flat channel outputs

Let d be the input dimension. If the channel and its complement
take the identity to multiples b and e of projections, the best
entanglement fidelity at maximal mixing is e/(bd). The best diamond
error is exactly twice its deficit. A single decoder achieves both.
This includes singular outputs and redundant environment dimensions.
-/

open Finset Matrix KrausFamily IndependentNoise
open scoped MatrixOrder ComplexOrder

namespace Capacity

variable {k m : Type} [Fintype k] [Fintype m] [DecidableEq k] [DecidableEq m]
  {K : KrausFamily k m} {p b e : ℝ}

/-- A certificate that the maximum entanglement fidelity can be
realized as the weight of a completely positive identity component. -/
structure RecoveryOptimum (K : KrausFamily k m) (p : ℝ) : Prop where
  isTP : K.IsTP
  upper : ∀ D : KrausFamily m k, D.IsTP → entFidelity (D.map ∘ₗ K.map) ≤ p
  attain : ∃ D : KrausFamily m k, D.IsTP ∧ IdentityBranch (D.map ∘ₗ K.map) p

namespace RecoveryOptimum

variable [Nonempty k] (h : RecoveryOptimum K p)
include h

theorem diamond_lower {D : KrausFamily m k} (hd : D.IsTP) :
    2 * (1 - p) ≤ diamondNorm (LinearMap.id - D.map ∘ₗ K.map) := by
  have he := twice_infidelity_le_diamondNorm (hd.comp h.isTP)
  rw [show (D.comp K).map = D.map ∘ₗ K.map from LinearMap.ext fun ρ => map_comp D K ρ] at he
  exact le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (h.upper D hd) 1) zero_le_two) he

/-- The decoder minimizing worst-case error can be chosen to realize
the full optimal overlap as an exact identity component. -/
theorem simultaneous :
    ∃ D : KrausFamily m k, D.IsTP ∧ IdentityBranch (D.map ∘ₗ K.map) p ∧
      entFidelity (D.map ∘ₗ K.map) = p ∧
      diamondNorm (LinearMap.id - D.map ∘ₗ K.map) = 2 * (1 - p) := by
  obtain ⟨D, hd, hi⟩ := h.attain
  have he : D.map ∘ₗ K.map = (D.comp K).map := LinearMap.ext fun ρ => (map_comp D K ρ).symm
  have dh := h.diamond_lower hd
  have fh := h.upper D hd
  refine ⟨D, hd, hi, ?_⟩
  rw [he] at hi dh fh ⊢
  have hl := hi.diamond_le (hd.comp h.isTP)
  exact ⟨le_antisymm fh (by linarith [twice_infidelity_le_diamondNorm (hd.comp h.isTP)]),
    le_antisymm hl dh⟩

theorem diamond_min :
    IsLeast {x | ∃ D : KrausFamily m k, D.IsTP ∧
      diamondNorm (LinearMap.id - D.map ∘ₗ K.map) = x} (2 * (1 - p)) := by
  obtain ⟨D, hd, _, _, he⟩ := h.simultaneous
  exact ⟨⟨D, hd, he⟩, by rintro _ ⟨_, hd', rfl⟩; exact h.diamond_lower hd'⟩

theorem fidelity_max :
    IsGreatest {x | ∃ D : KrausFamily m k, D.IsTP ∧ entFidelity (D.map ∘ₗ K.map) = x} p := by
  obtain ⟨D, hd, _, he, _⟩ := h.simultaneous
  exact ⟨⟨D, hd, he⟩, by rintro _ ⟨_, hd', rfl⟩; exact h.upper _ hd'⟩

end RecoveryOptimum

private theorem flat_support {A : Matrix m m ℂ} (ha : A.PosSemidef)
    (hb : 0 < b) (hs : A * A = (b : ℂ) • A) :
    A ≤ b • (1 : Matrix m m ℂ) ∧
      ∃ P : Matrix m m ℂ, P * A = A ∧ (Pᴴ * P).trace = A.trace / b := by
  let P := (b : ℂ)⁻¹ • A
  have hp : Pᴴ = P := by simp [P, ha.isHermitian.eq]
  have he : P * A = A := by
    rw [show P = (b : ℂ)⁻¹ • A from rfl, Matrix.smul_mul, hs,
      inv_smul_smul₀ (by exact_mod_cast hb.ne')]
  have hi : P * P = P := by
    conv_lhs => rhs; unfold P
    rw [Matrix.mul_smul, he]
  refine ⟨?_, P, he, ?_⟩
  · have hl := posSemidef_conjTranspose_mul_self (1 - P)
    rw [conjTranspose_sub, conjTranspose_one, hp, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero] at hl
    have hx := smul_le_smul_of_nonneg_left
      (sub_nonneg.mp (nonneg_iff_posSemidef.mpr hl)) hb.le
    rwa [← Complex.coe_smul, show P = (b : ℂ)⁻¹ • A from rfl,
      smul_inv_smul₀ (by exact_mod_cast hb.ne')] at hx
  rw [hp, hi, show P = (b : ℂ)⁻¹ • A from rfl, trace_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- **Flat-spectrum decoding theorem.** For the normalized maximally
mixed input, the nonzero output and environment eigenvalues are b/d
and e/d respectively, where d is the input dimension. -/
theorem recoveryOptimum_of_flat [Nonempty k] (hK : K.IsTP)
    (hb : 0 < b) (he : 0 < e)
    (hB : K.map 1 * K.map 1 = (b : ℂ) • K.map 1)
    (hE : K.complementary 1 * K.complementary 1 = (e : ℂ) • K.complementary 1) :
    RecoveryOptimum K (e / (b * Fintype.card k)) := by
  classical
  obtain ⟨hb', P, hp, hp'⟩ := flat_support (K.map_posSemidef PosSemidef.one) hb hB
  have hpos : (K.complementary 1).PosSemidef := by
    rw [← map_complementaryFamily]
    exact K.complementaryFamily.map_posSemidef PosSemidef.one
  obtain ⟨he', Q, hq, hq'⟩ := flat_support hpos he hE
  rw [trace_map hK, trace_one] at hp'
  rw [trace_complementary hK, trace_one] at hq'
  refine ⟨hK, fun D hd => (entFidelity_le_of_environment he he' hp hd).trans_eq ?_, ?_⟩
  · rw [hp', show (Fintype.card k : ℂ) / b = ((Fintype.card k / b : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
    field_simp
  rw [show e / (b * Fintype.card k) = 1 / (b * ((Fintype.card k : ℝ) / e)) by field_simp]
  exact exists_identity_recovery hK hb (by positivity) hb' hq (by push_cast; exact hq')

end Capacity
