/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Exposure
import FTQCLean.FT.AharonovBenOr.Network.Basis.Readout

/-!
# Comparison at a boundary between different dimensions

Only the endpoints use these extra comparison maps. They turn the
actual leaked state into a probability law for the specified readout.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

theorem mixed_pull_comp {U V W : Type} [Fintype V] [Fintype W]
    (L : KrausFamily U V) (R : KrausFamily V W) (M : Matrix W W ℂ) :
    (R.comp L).adjoint.map M = L.adjoint.map (R.adjoint.map M) := by
  change ∑ p : R.Index × L.Index,
    (R.op p.1 * L.op p.2)ᴴ * M * ((R.op p.1 * L.op p.2)ᴴ)ᴴ =
      ∑ i, (L.op i)ᴴ * (∑ j, (R.op j)ᴴ * M * ((R.op j)ᴴ)ᴴ) * ((L.op i)ᴴ)ᴴ
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

namespace Adapter

variable (a : Adapter Q T)

def compress (N : Device T A B) : Device Q A B :=
  (a.unpack B).comp (N.comp (a.pack A))

theorem compress_tp {N : Device T A B} (h : N.IsTP) : (a.compress N).IsTP :=
  (a.unpack_tp B).comp (h.comp (a.pack_tp A))

theorem compress_pull (N : Device T A B) (M : Act Q B B) :
    (a.compress N).adjoint.map M =
      (a.pack A).adjoint.map (N.adjoint.map ((a.unpack B).adjoint.map M)) := by
  rw [compress, mixed_pull_comp, mixed_pull_comp]

theorem compress_born [DecidableEq O] (N : Device T A B) (x : Wire A Q)
    (f : Wire B Q → O) :
    SupportedChannel.born f ((a.compress N).map (Entrance.density x)) =
      SupportedChannel.born (f ∘ a.output) (N.map (Entrance.density (a.input x))) := by
  rw [compress, KrausFamily.map_comp, KrausFamily.map_comp, unpack_born, pack_density]

theorem pack_pair (M : Act T A A) (N : Act T B B) :
    (a.pack (side A B)).adjoint.map (beside M N) =
      beside ((a.pack A).adjoint.map M) ((a.pack B).adjoint.map N) := by
  ext x y
  simp only [beside, pack_pull, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rfl

theorem pack_move (i : A ≃ B) (M : Act T B B) :
    (a.pack A).adjoint.map (rename i i M) = rename i i ((a.pack B).adjoint.map M) := by
  ext x y
  simp only [rename, pack_pull, Matrix.submatrix_apply]
  rfl

end Adapter

end

end FTQCLean.AharonovBenOr.LevelReduction
