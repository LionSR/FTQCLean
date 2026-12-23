/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Wires
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Inferring operator support from channel equalities

Use the actual finite environmental indices. The rows can be
redundant, have different cardinalities, or be zero. In particular
the circuit and a compressed interpreter can keep different records.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open scoped ComplexOrder

variable {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
/-- A column relation that vanishes for the right matrix vanishes
for the left matrix. Extend the induced map from its image. -/
theorem through_kernel (Y : Matrix ι μ ℂ) (X : Matrix κ μ ℂ)
    (hk : LinearMap.ker X.mulVecLin ≤ LinearMap.ker Y.mulVecLin) :
    ∃ L : Matrix ι κ ℂ, Y = L * X := by
  classical
  let U := X.mulVecLin
  let V := Y.mulVecLin
  let T := (LinearMap.ker U).liftQ V hk
  let R := T.comp U.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := R.exists_extend
  refine ⟨L.toMatrix', Matrix.mulVecLin_injective ?_⟩
  rw [Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext
  intro x
  change V x = L (U x)
  have he := LinearMap.congr_fun hL ⟨U x, LinearMap.mem_range_self U x⟩
  change L (U x) = T (U.quotKerEquivRange.symm _) at he
  rw [LinearMap.quotKerEquivRange_symm_apply_image] at he
  exact he.symm

omit [Fintype μ] in
theorem through_gram [Finite μ] (Y : Matrix ι μ ℂ) (X : Matrix κ μ ℂ) (hg : Yᴴ * Y = Xᴴ * X) :
    ∃ L : Matrix ι κ ℂ, Y = L * X := by
  let := Fintype.ofFinite μ
  apply through_kernel
  rw [← Matrix.ker_mulVecLin_conjTranspose_mul_self X,
    ← Matrix.ker_mulVecLin_conjTranspose_mul_self Y, hg]

def rowsOf (K : KrausFamily μ ν) : Matrix K.Index (ν × μ) ℂ :=
  fun i x => K.op i x.1 x.2

omit [Fintype ν] in
theorem rows_gram [DecidableEq μ] (K : KrausFamily μ ν) (a b : μ) (x y : ν) :
    ((rowsOf K)ᴴ * rowsOf K) (x, a) (y, b) =
      K.map (Matrix.single b a 1) y x := by
  rw [KrausFamily.map_matrixUnit_apply, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [Fintype ν] in
theorem channel_factor [Finite ν] {K J : KrausFamily μ ν} (he : K.map = J.map) :
    ∃ L : Matrix K.Index J.Index ℂ, ∀ i, K.op i = ∑ j, L i j • J.op j := by
  classical
  let := Fintype.ofFinite ν
  have hg : (rowsOf K)ᴴ * rowsOf K = (rowsOf J)ᴴ * rowsOf J := by
    ext ⟨x, a⟩ ⟨y, b⟩
    rw [rows_gram, rows_gram, he]
  obtain ⟨L, hL⟩ := through_gram _ _ hg
  refine ⟨L, fun i => ?_⟩
  ext x a
  rw [Matrix.sum_apply]
  exact congrFun (congrFun hL i) (x, a)

omit [Fintype ν] in
theorem channel_span [Finite ν] {K J : KrausFamily μ ν} (he : K.map = J.map)
    {U : Submodule ℂ (Matrix ν μ ℂ)} (hj : ∀ j, J.op j ∈ U) : ∀ i, K.op i ∈ U := by
  obtain ⟨L, hL⟩ := channel_factor he
  intro i
  rw [hL i]
  exact U.sum_mem fun j _ => U.smul_mem _ (hj j)

end

end FTQCLean.AharonovBenOr.LevelReduction
