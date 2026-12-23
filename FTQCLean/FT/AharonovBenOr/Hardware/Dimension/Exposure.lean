/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Hardware.Dimension.Register
import FTQCLean.FT.AharonovBenOr.Network.Channel.Visible

/-!
# Compatibility of per-symbol resets with discarding outputs

The environment keeps exactly the pattern and values of the leaked
symbols. Forgetting a physical output requires equality of both its
retained letter and its environment record on the two matrix indices.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}
variable {T X : Ports}

namespace Adapter

variable (a : Adapter Q T)

theorem unpack_pull (M : Act Q A A) (x y : Wire A T) :
    (a.unpack A).adjoint.map M x y =
      if a.tag x = a.tag y then M (a.output x) (a.output y) else 0 := by
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  change (∑ j : A → a.Mark,
    (((a.unpack A).op j)ᴴ * M * (((a.unpack A).op j)ᴴ)ᴴ) x y) = _
  rw [Finset.sum_eq_single_of_mem (a.tag x) (mem_univ _)]
  · by_cases h : a.tag x = a.tag y <;>
      simp [Matrix.mul_apply, unpack_entry, h, Matrix.conjTranspose_apply]
  intro j _ hj
  simp [Matrix.mul_apply, unpack_entry, hj, Matrix.conjTranspose_apply]

theorem pack_pull (M : Act T A A) (x y : Wire A Q) :
    (a.pack A).adjoint.map M x y = M (a.input x) (a.input y) := by
  change (KrausFamily.single (Matrix.basisInclusion (a.inclusion A))ᴴ).map M x y = _
  rw [KrausFamily.map_single, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_basisInclusion_apply, Matrix.conjTranspose_basisInclusion_mul_apply]
  rfl

theorem pack_unpack_pull (M : Act Q A A) :
    (a.pack A).adjoint.map ((a.unpack A).adjoint.map M) = M := by
  ext x y
  rw [pack_pull, unpack_pull, tag_input, tag_input, ite_eq_left rfl, output_input, output_input]

theorem unpack_expose (i : B → A) (M : Act Q B B) :
    (a.unpack A).adjoint.map (expose i M) = expose i ((a.unpack B).adjoint.map M) := by
  ext x y
  rw [unpack_pull, expose_apply, expose_apply, unpack_pull]
  by_cases ht : a.tag x = a.tag y
  · have ht' : a.tag (x ∘ i) = a.tag (y ∘ i) := congrArg (fun t => t ∘ i) ht
    have he : HiddenEq i (a.output x) (a.output y) ↔ HiddenEq i x y :=
      ⟨fun h b g => a.unique (congrFun ht b) (h b g),
        fun h b g => congrArg a.report (h b g)⟩
    rw [ite_eq_left ht, ite_eq_left ht', he]
    rfl
  rw [ite_eq_right ht]
  split
  · rename_i h
    have h' : HiddenEq (Q := Ports.of a.Mark) i (a.tag x) (a.tag y) :=
      fun b g => congrArg a.mark (h b g)
    exact (ite_eq_right (fun e => ht (h'.eq e))).symm
  rfl

end Adapter

end

end FTQCLean.AharonovBenOr.LevelReduction
