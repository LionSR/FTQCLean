/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.Diamond
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# A rectangular Choi test on the port basis

Use the unnormalized maximally entangled vector with input basis as
reference. The matrix is indexed by output and reference. Factoring
a positive matrix gives the Kraus operators on the original types.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.Calibrate

noncomputable section

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {δ ε q : ℝ}

open scoped ComplexOrder MatrixOrder

def table : Process X Y →ₗ[ℂ] Matrix (Y × X) (Y × X) ℂ where
  toFun L := Matrix.of fun i j => L (Matrix.single i.2 j.2 1) i.1 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype X] [Fintype Y] [DecidableEq Y] in
theorem table_injective [Finite X] : Function.Injective (table (X := X) (Y := Y)) := by
  let := Fintype.ofFinite X
  intro L M he
  apply LinearMap.ext
  intro U
  have eq (i j : X) : L (Matrix.single i j 1) = M (Matrix.single i j 1) := by
    ext a b
    exact congrArg (fun T : Matrix (Y × X) (Y × X) ℂ => T (a,i) (b,j)) he
  rw [Matrix.matrix_eq_sum_single U]
  simp only [map_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : Matrix.single i j (U i j) = U i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul, map_smul, eq]

omit [Fintype Y] [DecidableEq Y] in
theorem table_map (K : KrausFamily X Y) :
    table K.map = ∑ i, vecMulVec (fun z : Y × X => K.op i z.1 z.2)
      (star (fun z : Y × X => K.op i z.1 z.2)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change K.map (Matrix.single j l 1) i k = _
  simp [KrausFamily.map_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.single_apply, ite_and, Matrix.vecMulVec_apply]

omit [Fintype Y] [DecidableEq Y] in
theorem table_positive (K : KrausFamily X Y) : (table K.map).PosSemidef := by
  rw [table_map]
  apply Matrix.nonneg_iff_posSemidef.mp
  exact sum_nonneg fun _ _ => Matrix.nonneg_iff_posSemidef.mpr (posSemidef_vecMulVec_self_star _)

omit [Fintype Y] [DecidableEq Y] in
theorem represent [Finite Y] (L : Process X Y) (hp : (table L).PosSemidef) :
    ∃ K : KrausFamily X Y, K.map = L := by
  obtain ⟨n, v, e⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hp
  let K : KrausFamily X Y := ⟨Fin n, fun a => Matrix.of fun i j => v a (i,j)⟩
  refine ⟨K, table_injective ?_⟩
  rw [table_map, e]
  rfl

omit [DecidableEq Y] in
theorem channel (L : Process X Y) (hp : (table L).PosSemidef)
    (ht : ∀ M, (L M).trace = M.trace) :
    ∃ K : KrausFamily X Y, K.IsTP ∧ K.map = L := by
  obtain ⟨K, rfl⟩ := represent L hp
  refine ⟨K, KrausFamily.isTP_iff_effect_eq_one.mpr ?_, rfl⟩
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [← K.trace_map_eq_trace_effect_mul, ht, Matrix.one_mul]

end

end FTQCLean.AharonovBenOr.LevelReduction.Calibrate
