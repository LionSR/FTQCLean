/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Effects

/-!
# Off-diagonal reference coordinates of the observed distribution
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open SupportedChannel

def view (σ : Act Q (side A R) (side A R)) :=
  σ.submatrix (split A R Q).symm (split A R Q).symm

theorem view_reference (K : Device Q A B) (σ : Act Q (side A R) (side A R)) :
    view (withReference K σ) = (K.tensorRight (Wire R Q)).map (view σ) := by
  let i := split A R Q
  have he : (view σ).submatrix i i = σ := by
    ext x y
    simp only [view, i, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  conv_lhs => rw [← he]
  unfold withReference tensorDevice
  ext x y
  simp only [view, i, KrausFamily.map_apply, KrausFamily.reindex, Matrix.sum_apply,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply,
    Equiv.apply_symm_apply]
  rfl

theorem view_mul (M : Act Q A A) (σ : Act Q (side A R) (side A R)) (i j : Wire R Q) :
    block (view (extend R M * σ)) i j = M * block (view σ) i j := by
  ext x y
  simp only [block, view, extend, beside, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp (split A R Q).symm, Fintype.sum_prod_type]
  simp [Matrix.one_apply]

theorem instrument_agree [DecidableEq O] (K : Device Q A B) (D : Device Q A X)
    (g : Wire B Q → O) (f : Wire X Q → O) (σ : Act Q (side A R) (side A R))
    (h : ∀ z, extend R (K.adjoint.map (test g z)) * σ =
      extend R (D.adjoint.map (test f z)) * σ) :
    cq g (view (withReference K σ)) = cq f (view (withReference D σ)) := by
  funext z
  ext i j
  have hh := congrArg (fun M => block (view M) i j) (h z)
  rw [view_mul, view_mul] at hh
  simp only [cq, Matrix.of_apply, view_reference, tensor_block]
  rw [← trace_test, ← trace_test, Matrix.trace_mul_comm, K.trace_map_mul,
    Matrix.trace_mul_comm, hh, Matrix.trace_mul_comm (test f z),
    D.trace_map_mul, Matrix.trace_mul_comm]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
