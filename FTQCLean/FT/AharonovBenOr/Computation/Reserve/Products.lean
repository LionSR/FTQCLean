/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Locations

/-!
# Factoring matrix entries on the distinguished wire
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

variable (e : A ≃ Unit ⊕ D)

def bundle {Z : Type} (x : Z) (y : D → Z) : A → Z :=
  Sum.elim (fun _ => x) y ∘ e

@[simp] theorem bundle_data {Z : Type} (x : Z) (y : D → Z) :
    bundle e x y (e.symm (.inl ())) = x := by simp [bundle]

@[simp] theorem bundle_other {Z : Type} (x : Z) (y : D → Z) (j : D) :
    bundle e x y (e.symm (.inr j)) = y j := by simp [bundle]

theorem bundle_all {Z : Type} (x : Z) (y : D → Z) (P : Z → Prop)
    (hx : P x) (hy : ∀ j, P (y j)) : ∀ i, P (bundle e x y i) := by
  intro i
  obtain ⟨u | j, rfl⟩ := e.symm.surjective i
  · cases u
    simpa only [bundle_data] using hx
  simpa only [bundle_other] using hy j

variable [Fintype D]

theorem split_product (f : A → ℂ) :
    (∏ i, f i) = f (e.symm (.inl ())) * ∏ j, f (e.symm (.inr j)) := by
  rw [← Equiv.prod_comp e.symm f, Fintype.prod_sum_type]
  rw [Fintype.prod_unique]

variable {Z : Type}

def join (L : Matrix X Z ℂ) (R : D → X → ℂ) : Matrix (Wire A X) Z ℂ :=
  Matrix.of fun x y => L (x (e.symm (.inl ()))) y * ∏ j, R j (x (e.symm (.inr j)))

theorem prod_join (L : Matrix X Z ℂ) (R : D → X → ℂ) (x : Wire A X) (y : Z) :
    (∏ i, bundle e (fun t => L t y) R i (x i)) = join e L R x y := by
  rw [split_product e]
  simp only [bundle_data, bundle_other, join, Matrix.of_apply]

theorem join_mul [Fintype Z] (L : Matrix X Z ℂ) (R : D → X → ℂ) (N : Matrix Z J ℂ) :
    join e L R * N = join e (L * N) R := by
  ext x y
  rw [Matrix.mul_apply, join, join, Matrix.of_apply, Matrix.mul_apply, sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
