/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Products

/-!
# Independent actions at preparation and release
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

variable [Fintype D] (e : A ≃ Unit ⊕ D) {Z : Type}

theorem left_join (K : A → Mat X Y) (L : Matrix Y Z ℂ) (R : D → Y → ℂ) :
    bank K * join e L R = join e (K (e.symm (.inl ())) * L)
      (fun j => (K (e.symm (.inr j))).mulVec (R j)) := by
  ext x y
  let v := bundle e (fun t => L t y) R
  let f := fun (i : A) (t : Y) => K i (x i) t * v i t
  have hh : (bank K * join e L R) x y = ∏ i, ∑ t : Y, f i t := by
    rw [Matrix.mul_apply, Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold f v
    rw [prod_mul_distrib, prod_join e]
    rfl
  rw [hh, split_product e]
  simp only [f, v, bundle_data, bundle_other, join, Matrix.of_apply,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem right_join (K : A → Mat Y X) (L : Matrix Y Z ℂ) (R : D → Y → ℂ) :
    (join e L R)ᵀ * bank K = (join e ((K (e.symm (.inl ())))ᵀ * L)
      (fun j => ((K (e.symm (.inr j)))ᵀ).mulVec (R j)))ᵀ := by
  have h : bank K = (bank fun i => (K i)ᵀ)ᵀ := by
    ext x y
    rfl
  rw [h, ← Matrix.transpose_mul, left_join]

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
