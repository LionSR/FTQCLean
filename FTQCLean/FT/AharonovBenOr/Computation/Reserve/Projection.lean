/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Initial
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Anchors

/-!
# Eliminating the work columns after a clean leading recovery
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

variable [Fintype D] (e : A ≃ Unit ⊕ D)

theorem prepend (o : Q) (M : Act Q one S) :
    insertWord e o * M =
      join e (inputBlock M) (fun _ x => if x = o then 1 else 0) := by
  have he : inputBlock (1 : Act Q one one) *
      (show Mat (words one Q) (words S Q) from M) = inputBlock M := by
    have hh := Matrix.submatrix_mul_equiv (1 : Act Q one one) M (oneBasis Q).symm
      (Equiv.refl _) (Equiv.refl _)
    rw [Matrix.one_mul] at hh
    exact hh
  erw [insertWord, Matrix.mul_assoc, he, entry, join_mul, Matrix.one_mul]

theorem sealed (L : A → Act Q one S) (hl : ∀ i, Reads c q (L i))
    (W : Act Q S S) (R : D → Act Q S one) (hr : ∀ j, R j ∈ sector c q) (o : Q) :
    ∃ z : ℂ, bank (fun i => inputBlock (L i)) *
      join (X := words S Q) e W (fun j t => outputBlock (R j) t o) =
      z • (insertWord e o * (L (e.symm (.inl ())) * W)) := by
  have he (j : D) : Scalar (inputBlock (L (e.symm (.inr j))) * outputBlock (R j)) :=
    (cut c q).pair ⟨_, hl _, rfl⟩ ⟨_, hr _, rfl⟩
  choose z hz using he
  refine ⟨∏ j, z j, ?_⟩
  have hW : inputBlock (L (e.symm (.inl ()))) *
      (show Mat (words S Q) (words S Q) from W) =
        inputBlock (L (e.symm (.inl ())) * W) :=
    Matrix.submatrix_mul_equiv _ _ (oneBasis Q).symm (Equiv.refl _) (Equiv.refl _)
  have heq (j : D) (x : Q) :
      (inputBlock (L (e.symm (.inr j)))).mulVec (fun y => outputBlock (R j) y o) x =
      z j * (if x = o then 1 else 0) := by
    have hv := congrArg (fun M : Mat Q Q => M x o) (hz j)
    exact hv
  erw [left_join, hW, prepend]
  ext x y
  erw [Matrix.smul_apply, smul_eq_mul]
  simp only [join, Matrix.of_apply, heq, prod_mul_distrib]
  exact mul_left_comm _ _ _

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
