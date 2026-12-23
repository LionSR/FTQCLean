/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Slot

/-!
# Handling the work states as actual columns of the code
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

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]

theorem opening (h : Definition20 G W S q ℓ) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire A (words S Q)) (Wire S Q) ℂ} (hm : (allocate h e).act n M)
    (hq : n * ℓ ≤ q) :
    ∃ (L : Act Q S S) (R : D → Act Q S one),
      LimitedSites L n ∧ (∀ j, R j ∈ sector h.code (n * ℓ)) ∧
        M = join (X := words S Q) e L (fun j t => outputBlock (R j) t W.blank) := by
  obtain ⟨a, b, L, R, rfl, hl, hr, he⟩ := allocate_act h hm
  obtain ⟨s, hs, hL⟩ := hl
  have hb (j : D) : b j ≤ a + ∑ i, b i :=
    (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (Nat.le_add_left _ _)
  choose T ht heq using fun j =>
    blank_column (h.prepare_branch (Nat.mul_le_mul_right ℓ (hb j)) hq (hr j))
  refine ⟨L, T, ⟨s, hs.trans (Nat.le_add_right _ _), hL⟩, ht, ?_⟩
  ext x y
  erw [he, join, Matrix.of_apply]
  refine congrArg (_ * ·) (prod_congr rfl fun j _ => ?_)
  rw [heq]
  exact Entrance.mul_word (T j) _ _ _

theorem closing (W : SetUp Q) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire S Q) (Wire A (words S Q)) ℂ} (hm : (release W S e).act n M)
    (K : A → Mat (words S Q) Q) :
    ∃ (L : Act Q S S) (v : D → Q → ℂ), LimitedSites L n ∧
      M * bank K = (show Mat (words S Q) (words S Q) from L) *
        K (e.symm (.inl ())) * exit e v := by
  obtain ⟨a, L, R, ha, ⟨s, hs, hL⟩, he⟩ := release_act W hm
  have hv : M = (join (X := words S Q) e Lᵀ R)ᵀ := Matrix.ext he
  obtain ⟨v, h⟩ := exit_mul e K Lᵀ R
  exact ⟨L, v, ⟨s, hs.trans ha, hL⟩, by erw [hv, h, Matrix.transpose_transpose]; rfl⟩

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
