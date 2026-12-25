/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.DetSuperadditive
import Mathlib.Analysis.MeanInequalities

/-!
# Minkowski's determinant inequality

For positive semidefinite real `n × n` matrices `A, B` (with `n ≥ 1`),
`det (A + B) ^ (1/n) ≥ det A ^ (1/n) + det B ^ (1/n)`.

* `one_add_geomMean_le` : `1 + (∏ aᵢ)^(1/n) ≤ (∏ (1 + aᵢ))^(1/n)` for `aᵢ ≥ 0`, from AM–GM
  applied to `1/(1+aᵢ)` and `aᵢ/(1+aᵢ)`;
* `one_add_det_rpow_le` : `1 + det Q ^ (1/n) ≤ det (1 + Q) ^ (1/n)` for `Q ⪰ 0`;
* `minkowski` : Minkowski's determinant inequality.

The proof reduces to `A = 1` (`DetSuperadditive.exists_posSemidef_det_smul_add`), as for
`DetSuperadditive.det_add_le_det_add`, which it strengthens.
-/

open Matrix Finset Real

namespace MinkowskiDet

/-- The geometric mean is superadditive along `1 + a`:
`1 + (∏ aᵢ)^(1/n) ≤ (∏ (1 + aᵢ))^(1/n)`. -/
theorem one_add_geomMean_le {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) :
    1 + (∏ i, a i) ^ (1 / Fintype.card ι : ℝ) ≤
      (∏ i, (1 + a i)) ^ (1 / Fintype.card ι : ℝ) := by
  set r : ℝ := 1 / Fintype.card ι
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hr : 0 ≤ r := by positivity
  have h1a : ∀ i, 0 < 1 + a i := fun i => by linarith [ha i]
  have hw : ∑ _i : ι, r = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul]; simp only [r]; field_simp
  have hP : 0 < ∏ i, (1 + a i) := prod_pos fun i _ => h1a i
  have hPr : 0 < (∏ i, (1 + a i)) ^ r := rpow_pos_of_pos hP r
  have g1 := geom_mean_le_arith_mean_weighted univ (fun _ => r) (fun i => 1 / (1 + a i))
    (fun _ _ => hr) hw (fun i _ => (one_div_pos.2 (h1a i)).le)
  have g2 := geom_mean_le_arith_mean_weighted univ (fun _ => r) (fun i => a i / (1 + a i))
    (fun _ _ => hr) hw (fun i _ => div_nonneg (ha i) (h1a i).le)
  rw [finsetProd_rpow _ _ (fun i _ => (one_div_pos.2 (h1a i)).le), prod_div_distrib,
    prod_const_one, div_rpow zero_le_one hP.le, one_rpow] at g1
  rw [finsetProd_rpow _ _ (fun i _ => div_nonneg (ha i) (h1a i).le), prod_div_distrib,
    div_rpow (prod_nonneg fun i _ => ha i) hP.le] at g2
  have hsum : ∑ i, r * (1 / (1 + a i)) + ∑ i, r * (a i / (1 + a i)) = 1 := by
    rw [← sum_add_distrib]
    refine (sum_congr rfl fun i _ => ?_).trans hw
    rw [← mul_add, ← add_div, div_self (h1a i).ne', mul_one]
  have key : 1 / (∏ i, (1 + a i)) ^ r + (∏ i, a i) ^ r / (∏ i, (1 + a i)) ^ r ≤ 1 := by
    linarith
  rw [← add_div, div_le_one hPr] at key
  linarith

/-- `1 + det Q ^ (1/n) ≤ det (1 + Q) ^ (1/n)` for positive semidefinite `Q`. -/
theorem one_add_det_rpow_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    1 + Q.det ^ (1 / Fintype.card n : ℝ) ≤ (1 + Q).det ^ (1 / Fintype.card n : ℝ) := by
  rw [DetSuperadditive.det_one_add_eq_prod hQ.isHermitian,
    hQ.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id]
  exact one_add_geomMean_le fun i => hQ.eigenvalues_nonneg i

/-- Minkowski's inequality when `A` is positive definite. -/
theorem minkowski_of_posDef {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    A.det ^ (1 / Fintype.card n : ℝ) + B.det ^ (1 / Fintype.card n : ℝ) ≤
      (A + B).det ^ (1 / Fintype.card n : ℝ) := by
  obtain ⟨Q, hQ, hdetB, hdet, -⟩ := DetSuperadditive.exists_posSemidef_det_smul_add hA hB
  have hD := hA.det_pos.le
  rw [hdetB, hdet, mul_rpow hD hQ.det_nonneg, mul_rpow hD (PosSemidef.one.add hQ).det_nonneg]
  nlinarith [one_add_det_rpow_le hQ, rpow_nonneg hD (1 / Fintype.card n : ℝ)]

/-- **Minkowski's determinant inequality**: for positive semidefinite real `n × n`
matrices, `det A ^ (1/n) + det B ^ (1/n) ≤ det (A + B) ^ (1/n)`. -/
theorem minkowski {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det ^ (1 / Fintype.card n : ℝ) + B.det ^ (1 / Fintype.card n : ℝ) ≤
      (A + B).det ^ (1 / Fintype.card n : ℝ) := by
  have hr : (1 / Fintype.card n : ℝ) ≠ 0 := by
    have : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    positivity
  by_cases hA0 : A.det = 0
  · by_cases hB0 : B.det = 0
    · rw [hA0, hB0, zero_rpow hr, add_zero]
      exact rpow_nonneg (hA.add hB).det_nonneg _
    · have := minkowski_of_posDef (hB.posDef_iff_det_ne_zero.2 hB0) hA
      rwa [add_comm (B.det ^ _), add_comm B] at this
  · exact minkowski_of_posDef (hA.posDef_iff_det_ne_zero.2 hA0) hB

end MinkowskiDet
