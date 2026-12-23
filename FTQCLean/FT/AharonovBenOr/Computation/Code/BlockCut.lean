/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.ParallelRuns
import FTQCLean.FT.AharonovBenOr.Computation.Code.TensorSpan

/-!
# The common block boundary and the actual logical encoding
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def outputBlock (T : Act Q S one) : Mat (words S Q) Q :=
  T.submatrix (Equiv.refl _) (oneBasis Q).symm

def inputBlock (L : Act Q one S) : Mat Q (words S Q) :=
  L.submatrix (oneBasis Q).symm (Equiv.refl _)

theorem block_pair (L : Act Q one S) (T : Act Q S one) :
    inputBlock L * outputBlock T =
    (L * T).submatrix (oneBasis Q).symm (oneBasis Q).symm :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

theorem block_product (T : Act Q S one) (L : Act Q one S) :
    outputBlock T * inputBlock L = T * L :=
  Matrix.submatrix_mul_equiv _ _ _ _ _

def cut (c : Code Q S) (k : ℕ) : Boundary Q (words S Q) where
  read L := ∃ R, Reads c k R ∧ L = inputBlock R
  write T := ∃ H, H ∈ sector c k ∧ T = outputBlock H
  pair := by
    rintro _ _ ⟨L, hl, rfl⟩ ⟨T, ht, rfl⟩
    obtain ⟨a, ha⟩ := hl T ht
    refine ⟨a, ?_⟩
    rw [block_pair, ha]
    ext i j
    simp [Matrix.one_apply]

variable (c : Code Q S)

theorem Code.block_gram : (outputBlock c.embed)ᴴ * outputBlock c.embed = 1 := by
  change inputBlock c.embedᴴ * outputBlock c.embed = _
  rw [block_pair, c.gram, Matrix.submatrix_one_equiv]

theorem Code.columns_gram (A : Ports) : (c.columns A)ᴴ * c.columns A = 1 := by
  let T := outputBlock c.embed
  let E := bank (fun _ : A => T)
  have h : Eᴴ * E = 1 := by
    unfold E T bank
    rw [Matrix.piKron_conjTranspose, Matrix.piKron_mul, c.block_gram, Matrix.piKron_one]
  change (E.submatrix (collect A S Q) id)ᴴ * E.submatrix (collect A S Q) id = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h, Matrix.submatrix_id_id]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
