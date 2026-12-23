/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.RecoveryState
import FTQCLean.FT.AharonovBenOr.Computation.Code.Measurement

/-!
# Outcome effects on the whole correctable sector
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open SupportedChannel

variable [DecidableEq O]

theorem outcome_mul {K : Device Q S B} (ht : K.IsTP)
    (f : Wire A Q → O) (g : Wire B Q → O) (T : Act Q S A)
    (h : ∀ i x y, (K.op i * T) y x ≠ 0 → g y = f x) (z : O) :
    K.adjoint.map (test g z) * T = T * test f z := by
  have he (i : K.Index) : test g z * (K.op i * T) = K.op i * T * test f z := by
    ext y x
    rw [test, test, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hz : (K.op i * T) y x = 0
    · simp [hz]
    rw [h i x y hz, mul_comm]
  calc
    _ = K.effect * (T * test f z) := by
      change (∑ i, (K.op i)ᴴ * test g z * ((K.op i)ᴴ)ᴴ) * T = _
      rw [KrausFamily.effect, Matrix.sum_mul, Matrix.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, Matrix.mul_assoc,
        he, Matrix.mul_assoc _ T, Matrix.mul_assoc]
    _ = _ := by rw [KrausFamily.isTP_iff_effect_eq_one.mp ht, Matrix.one_mul]

variable {c : Code Q S} {u : Script G S S}

theorem Corrects.logical_outcome [Nonempty Q] (hc : Corrects c q u) (hr : RecoveryRange c u)
    (hk : k ≤ q) {T : Act Q S one} (ht : T ∈ sector c k) (z : Q) :
    (logical c u).adjoint.map (test (oneBasis Q) z) * T = T * test (oneBasis Q) z := by
  refine outcome_mul hr.logical_tp _ _ _ ?_ z
  intro i x y h
  obtain ⟨a, ha⟩ := hc.logical_reads hk i T ht
  by_contra he
  have hne : y ≠ x := fun hy => he (congrArg _ hy)
  exact h (by rw [ha, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero])

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
