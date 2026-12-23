/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.CompareBank

/-!
# The comparison leaves every hidden wire unobserved
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {v : Script H S S}

theorem RecoveryRange.product_link [Nonempty Q] (hr : RecoveryRange c v)
    {i : A → B} (hi : Function.Injective i) (M : A → Mat Q Q) :
    (compareBlocks c v B).adjoint.map (expose i (bank M)) =
      expose (gridLift S i) ((compareBlocks c v A).adjoint.map (bank M)) := by
  classical
  let N : B → Mat Q Q := fun b => if h : ∃ a, i a = b then M h.choose else 1
  have h (a : A) : N (i a) = M a := by
    unfold N
    split
    · next h => exact congrArg M (hi h.choose_spec)
    next hn => exact False.elim (hn ⟨a, rfl⟩)
  have h₀ (b : B) (hn : ∀ a, i a ≠ b) : N b = 1 := dite_eq_right (not_exists.mpr hn)
  apply blocks_injective
  rw [expose_bank hi h h₀, compare_bank, blocks_expose, compare_bank]
  symm
  apply expose_bank hi
  · intro a
    rw [h]
  intro b hb
  rw [h₀ _ hb, hr.use_one]

theorem RecoveryRange.compare_link [Nonempty Q] (hr : RecoveryRange c v)
    {i : A → B} (hi : Function.Injective i) :
    Link (gridLift S i) i (compareBlocks c v A) (compareBlocks c v B) := by
  intro M
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  have hs : Matrix.single x y (M x y) = M x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, ← bank_single, map_smul, map_smul, map_smul, map_smul, hr.product_link hi]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
