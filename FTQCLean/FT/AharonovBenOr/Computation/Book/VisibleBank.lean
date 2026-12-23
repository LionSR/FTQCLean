/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.OutputInjection
import FTQCLean.FT.AharonovBenOr.Network.Read.Support

/-!
# Padding a product observable by identities on hidden blocks
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem expose_bank {i : A → B} (hi : Function.Injective i)
    {M : A → Mat Q Q} {N : B → Mat Q Q} (h : ∀ a, N (i a) = M a)
    (h₀ : ∀ b, (∀ a, i a ≠ b) → N b = 1) :
    expose i (bank M) = bank N := by
  ext x y
  rw [expose_apply]
  by_cases he : HiddenEq i x y
  · rw [ite_eq_left he]
    have ht := Finset.prod_subset (f := fun b => N b (x b) (y b))
      (subset_univ (univ.image i)) (by
        intro b _ hb
        have hn : ∀ a, i a ≠ b := fun a e => hb (mem_image.mpr ⟨a, mem_univ _, e⟩)
        rw [h₀ _ hn, he _ hn, Matrix.one_apply_eq])
    rw [bank, bank, Matrix.piKron_apply, Matrix.piKron_apply, ← ht,
      Finset.prod_image hi.injOn]
    simp only [h, Function.comp_apply]
  rw [ite_eq_right he]
  symm
  by_contra hz
  apply he
  intro b hb
  have hy := bank_nonzero hz b
  rw [h₀ _ hb, Matrix.one_apply] at hy
  exact of_not_not fun hn => hy (ite_eq_right hn)

theorem blocks_expose (i : A → B) (M : Act Q (grid A S) (grid A S)) :
    blocks (expose (gridLift S i) M) = expose i (blocks M) := by
  ext x y
  have he : HiddenEq (gridLift S i) ((collect B S Q).symm x) ((collect B S Q).symm y) ↔
      HiddenEq i x y := by
    constructor
    · exact fun a b hb => funext fun j =>
        a (b, j) (fun ⟨i', _⟩ h => hb i' (Prod.mk.inj h).1)
    rintro a ⟨b, j⟩ hb
    exact congrFun (a b (fun i' hi => hb (i', j) (Prod.ext hi rfl))) j
  simp only [blocks, Matrix.submatrix_apply, expose_apply]
  by_cases h : HiddenEq i x y
  · rw [ite_eq_left h, ite_eq_left (he.mpr h)]
    rfl
  rw [ite_eq_right h, ite_eq_right (mt he.mp h)]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
