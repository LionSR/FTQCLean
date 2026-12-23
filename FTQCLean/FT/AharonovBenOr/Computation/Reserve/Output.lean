/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Forward

/-!
# Removing all work blocks and charging the final data wait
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

theorem output_product (T : Act Q S one) :
    outputBlock T * inputBlock (1 : Act Q one one) =
      (show Matrix (words S Q) (Wire one Q) ℂ from T) :=
  (Matrix.submatrix_mul_equiv T (1 : Act Q one one) (Equiv.refl _)
    (oneBasis Q).symm (Equiv.refl _)).trans (Matrix.mul_one T)

theorem through_slot [Fintype D] (e : A ≃ Unit ⊕ D) (v : D → Q → ℂ) (o : Q)
    (T : Act Q S one) :
    outputBlock T * exit e v * insertWord e o =
      (∏ j, v j o) • (show Matrix (words S Q) (Wire one Q) ℂ from T) := by
  have hh : outputBlock T * exit e v * (entry e o * inputBlock (1 : Act Q one one)) =
      (∏ j, v j o) • (outputBlock T * inputBlock (1 : Act Q one one)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (exit e v), exit_entry, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  exact hh.trans (congrArg (fun M => (∏ j, v j o) • M) (output_product T))

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]

theorem eject (W : SetUp Q) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire S Q) (Wire A (words S Q)) ℂ} (hm : (release W S e).act n M)
    {Y : A → Act Q S one} (hy : ∀ i, Y i ∈ sector c k) (hb : n + k ≤ b) :
    M * bank (fun i => outputBlock (Y i)) * insertWord e W.blank ∈ sector c b := by
  obtain ⟨L, v, hl, he⟩ := closing W hm (fun i => outputBlock (Y i))
  have hh : M * bank (fun i => outputBlock (Y i)) * insertWord e W.blank =
      (∏ j, v j W.blank) • (L * Y (e.symm (.inl ()))) := by
    erw [he, block_apply, through_slot]
    rfl
  rw [hh]
  exact Submodule.smul_mem _ _ (hl.act (hy _) hb)

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
