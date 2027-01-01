/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.FlatRecovery
import FTQCLean.Quantum.Channel.Erasure.Converse
import QICLean.Analysis.Projection.PosSemidefSupport
import QICLean.Entropy.Renyi.FlatDensityEntropy

/-!
# Spectral recovery bounds and the flat entropy identity

The direct bound uses output scale and environment rank. The converse
uses environment scale and output rank. In the flat case the entropy
difference exactly determines the two operational error criteria.
-/

open Matrix Real IndependentNoise KrausFamily
open ConditionalMovement.QuantumSSA (traceEntropy)
open scoped MatrixOrder ComplexOrder

namespace Capacity

variable {k m : Type} [Fintype k] [Fintype m] [DecidableEq k] [DecidableEq m] [Nonempty k]
  {K : KrausFamily k m} {b e : ℝ}

/-- Even without flat spectra, the output eigenvalue and environment
rank give one side, and the swapped data give the other side. For
the latter, any decoder is allowed. -/
theorem spectral_recovery_bounds [DecidableEq K.Index] (hK : K.IsTP)
    (hb : 0 < b) (he : 0 < e)
    (hB : K.map 1 ≤ b • (1 : Matrix m m ℂ))
    (hE : K.complementary 1 ≤ e • (1 : Matrix K.Index K.Index ℂ)) :
    (∃ D : KrausFamily m k, D.IsTP ∧ diamondNorm (LinearMap.id - D.map ∘ₗ K.map) ≤
      2 * (1 - 1 / (b * (K.complementary 1).rank))) ∧
    ∀ D : KrausFamily m k, D.IsTP →
      entFidelity (D.map ∘ₗ K.map) ≤ e * (K.map 1).rank / (Fintype.card k : ℝ) ^ 2 := by
  have ha : (K.complementary 1).PosSemidef := by
    rw [← map_complementaryFamily]
    exact K.complementaryFamily.map_posSemidef PosSemidef.one
  have hc := K.map_posSemidef (PosSemidef.one : (1 : Matrix k k ℂ).PosSemidef)
  have hr : 0 < (K.complementary 1).rank := by
    by_contra! hz
    have hq : ha.supportProj = 0 := by
      rw [← trace_conjTranspose_mul_self_eq_zero_iff, ha.supportProj_isHermitian.eq,
        ha.supportProj_idem, ha.supportProj_trace, Nat.eq_zero_of_le_zero hz, Nat.cast_zero]
    have hl := ha.supportProj_mul_self
    rw [hq, Matrix.zero_mul] at hl
    have ht := trace_complementary hK (1 : Matrix k k ℂ)
    rw [← hl, trace_zero, trace_one] at ht
    exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) ht.symm
  constructor
  · apply exists_diamond_recovery hK hb (by positivity) hB ha.supportProj_mul_self
    rw [ha.supportProj_isHermitian.eq, ha.supportProj_idem, ha.supportProj_trace,
      Complex.ofReal_natCast]
  intro D hd
  have hl := entFidelity_le_of_environment he hE hc.supportProj_mul_self hd
  rwa [hc.supportProj_isHermitian.eq, hc.supportProj_idem, hc.supportProj_trace,
    Complex.natCast_re] at hl

omit [DecidableEq k] in
private theorem entropy_flat_normalized {A : Matrix m m ℂ} (hA : A.PosSemidef)
    (ht : A.trace = Fintype.card k) (hb : 0 < b) (hs : A * A = (b : ℂ) • A) :
    traceEntropy ((Fintype.card k : ℂ)⁻¹ • A) = log (Fintype.card k / b) := by
  classical
  have hp := hA.smul (show 0 ≤ (Fintype.card k : ℂ)⁻¹ by positivity)
  have ht' : ((Fintype.card k : ℂ)⁻¹ • A).trace = 1 := by
    rw [trace_smul, ht, smul_eq_mul, inv_mul_cancel₀ (by positivity)]
  rw [traceEntropy_eq_vonNeumannEntropy hp.isHermitian]
  apply vonNeumannEntropy_of_mul_self_eq_inv_smul hp ht'
  rw [Matrix.smul_mul, Matrix.mul_smul, hs, smul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **Exact coherent-information law.** On a flat branch, exponentiating
the coherent information at maximal mixing and dividing by the input
dimension gives the common recovery certificate. -/
theorem recoveryOptimum_exp_coherent [DecidableEq K.Index] (hK : K.IsTP)
    (hb : 0 < b) (he : 0 < e)
    (hB : K.map 1 * K.map 1 = (b : ℂ) • K.map 1)
    (hE : K.complementary 1 * K.complementary 1 = (e : ℂ) • K.complementary 1) :
    let ρ := (Fintype.card k : ℂ)⁻¹ • (1 : Matrix k k ℂ)
    RecoveryOptimum K
      (exp (traceEntropy (K.map ρ) - traceEntropy (K.complementary ρ)) / Fintype.card k) := by
  have ha : (K.complementary 1).PosSemidef := by
    rw [← map_complementaryFamily]
    exact K.complementaryFamily.map_posSemidef PosSemidef.one
  dsimp only
  rw [map_smul, map_smul, entropy_flat_normalized (k := k)
      (K.map_posSemidef PosSemidef.one) (by rw [trace_map hK, trace_one]) hb hB,
    entropy_flat_normalized (k := k) ha (by rw [trace_complementary hK, trace_one]) he hE,
    exp_sub, exp_log (by positivity), exp_log (by positivity)]
  convert recoveryOptimum_of_flat hK hb he hB hE using 1
  field_simp

end Capacity
