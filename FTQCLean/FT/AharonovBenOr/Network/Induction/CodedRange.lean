/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Gram
import FTQCLean.FT.AharonovBenOr.Network.Induction.Recovery

/-!
# Clean coded range and restoration as density-matrix checks

A single maximally mixed input tests whether all outputs lie in
the code. Agreement with the encoder channel on each correctable
isometry supplies the separate logical restoration condition.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

open scoped ComplexOrder

def stackedAdjoint (K : KrausFamily X Y) : Matrix (K.Index × X) Y ℂ :=
  fun i y => (K.op i.1)ᴴ i.2 y

theorem stackedAdjoint_gram (K : KrausFamily X Y) :
    (stackedAdjoint K)ᴴ * stackedAdjoint K = K.map 1 := by
  ext x y
  rw [Matrix.mul_apply, KrausFamily.map_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_one, Matrix.mul_apply]
  simp only [stackedAdjoint, Matrix.conjTranspose_apply, star_star]

theorem codedRange_of_mixed {K : KrausFamily X X} {E : Mat X Q} {ρ : Mat Q Q}
    (he : K.map 1 = E * ρ * Eᴴ) (i : K.Index) : CodedRange E (K.op i) := by
  have hk : LinearMap.ker Eᴴ.mulVecLin ≤ LinearMap.ker (stackedAdjoint K).mulVecLin := by
    rw [← Matrix.ker_mulVecLin_conjTranspose_mul_self (stackedAdjoint K),
      stackedAdjoint_gram, he,
      Matrix.mulVecLin_mul]
    exact LinearMap.ker_le_ker_comp _ _
  obtain ⟨L, hL⟩ := through_kernel _ _ hk
  have hrow : (K.op i)ᴴ = L.submatrix (fun x => (i, x)) id * Eᴴ := by
    ext x y
    exact congrFun (congrFun hL (i, x)) y
  refine ⟨(L.submatrix (fun x => (i, x)) id)ᴴ, ?_⟩
  simpa only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul] using
    congrArg Matrix.conjTranspose hrow

theorem restores_one {K : KrausFamily X X} {E R : Mat X Q}
    (he : (K.comp (KrausFamily.single R)).map = (KrausFamily.single E).map) (i : K.Index) :
    ∃ a : ℂ, K.op i * R = a • E := by
  have ht : K.op i * R ∈ Submodule.span ℂ ({E} : Set (Mat X Q)) :=
    channel_span he (fun _ => Submodule.subset_span (Set.mem_singleton E)) (i, ())
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ht
  exact ⟨a, ha.symm⟩

end

end FTQCLean.AharonovBenOr.LevelReduction
