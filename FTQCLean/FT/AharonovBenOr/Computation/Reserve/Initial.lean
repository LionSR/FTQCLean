/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Interface

/-!
# Exact support charges at the input of the first corrected gate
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

variable [Fintype D]

def insertWord (e : A ≃ Unit ⊕ D) (o : Q) : Matrix (Wire A Q) (Wire one Q) ℂ :=
  entry e o * inputBlock (1 : Act Q one one)

theorem joined_bank (e : A ≃ Unit ⊕ D) (o : Q) (L : Act Q S one) (R : D → Act Q S one) :
    join (X := words S Q) e L (fun j t => outputBlock (R j) t o) =
      bank (fun i => outputBlock (bundle e L R i)) * insertWord e o := by
  have he : outputBlock L * inputBlock (1 : Act Q one one) =
      (show Matrix (words S Q) (Wire one Q) ℂ from L) :=
    (Matrix.submatrix_mul_equiv L (1 : Act Q one one) (Equiv.refl _)
      (oneBasis Q).symm (Equiv.refl _)).trans (Matrix.mul_one L)
  erw [insertWord, ← Matrix.mul_assoc, entry_mul, bundle_data, he]
  simp only [bundle_other]
  rfl

variable [DecidableEq D] [Nonempty D] [Nonempty S]

theorem entering (h : Definition20 G W S q ℓ) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire A (words S Q)) (Wire S Q) ℂ} (hm : (allocate h e).act n M)
    (hq : n * ℓ ≤ q) {T : Act Q S one} (ht : T ∈ sector h.code k) :
    ∃ (Y : A → Act Q S one) (w : A → ℕ),
      (∀ i, Y i ∈ sector h.code (w i)) ∧
      (∀ i, w i ≤ max (n + k) (n * ℓ)) ∧
      (n = 0 → ∑ i, w i = k) ∧
      M * T = bank (fun i => outputBlock (Y i)) * insertWord e W.blank := by
  obtain ⟨L, R, hl, hr, rfl⟩ := opening h hm hq
  refine ⟨bundle e (L * T) R, bundle e (n + k) (fun _ => n * ℓ), ?_,
    bundle_all e _ _ (fun n => n ≤ _) (le_max_left _ _) (fun _ => le_max_right _ _), ?_, ?_⟩
  · intro i
    obtain ⟨a | j, rfl⟩ := e.symm.surjective i
    · cases a
      rw [bundle_data, bundle_data]
      exact hl.act ht le_rfl
    rw [bundle_other, bundle_other]
    exact hr j
  · intro he
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique]
    simp [he, bundle]
  erw [join_mul, joined_bank]
  rfl

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
