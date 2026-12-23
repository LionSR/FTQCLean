/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Spread
import FTQCLean.FT.AharonovBenOr.Threshold.Replay.ChoiWitness
import FTQCLean.FT.AharonovBenOr.Network.Response.Evaluate

/-!
# A normalized reference test for the paper's marginal definition

One maximally entangled input keeps all off-diagonal logical matrix
units in a single physical density matrix.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C D E F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def probe (D : Device Q X A) : Act Q (side A X) (side A X) :=
  (Fintype.card (Wire X Q) : ℂ)⁻¹ •
    (Calibrate.table D.map).submatrix (split A X Q) (split A X Q)

theorem probe_positive (D : Device Q X A) : (probe D).PosSemidef := by
  have hp : (0 : ℂ) ≤ (Fintype.card (Wire X Q) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  exact ((Calibrate.table_positive D).submatrix (split A X Q)).smul hp

theorem probe_entry (D : Device Q X A) (a b : Wire A Q) (x y : Wire X Q) :
    probe D ((split A X Q).symm (a, x)) ((split A X Q).symm (b, y)) =
      (Fintype.card (Wire X Q) : ℂ)⁻¹ * D.map (Matrix.single x y 1) a b := by
  simp only [probe, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
    Equiv.apply_symm_apply]
  rfl

theorem probe_trace [Nonempty Q] {D : Device Q X A} (h : D.IsTP) : (probe D).trace = 1 := by
  let e := (split A X Q).symm
  have he (x : Wire X Q) :
      (∑ a, probe D (e (a, x)) (e (a, x))) = (Fintype.card (Wire X Q) : ℂ)⁻¹ := by
    simp only [e, probe_entry, ← mul_sum]
    change _ * (D.map (Matrix.single x x 1)).trace = _
    rw [KrausFamily.trace_map h, Matrix.trace_single_eq_same, mul_one]
  have ht : (probe D).trace = ∑ j, probe D (e j) (e j) :=
    (Equiv.sum_comp e (fun a => probe D a a)).symm
  rw [ht, Fintype.sum_prod_type, sum_comm]
  simp only [he, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

theorem probe_sum (D : Device Q X A) :
    probe D = (Fintype.card (Wire X Q) : ℂ)⁻¹ •
      ∑ i : Wire X Q, ∑ j : Wire X Q,
        beside (D.map (Matrix.single i j 1)) (Matrix.single i j (1 : ℂ)) := by
  ext x y
  simp only [probe, Matrix.smul_apply, Matrix.sum_apply, beside, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,
    Matrix.single_apply, ite_and, mul_ite, mul_one, mul_zero, sum_ite_irrel, sum_const_zero,
    sum_ite_eq', mem_univ, ite_true]
  rfl

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
