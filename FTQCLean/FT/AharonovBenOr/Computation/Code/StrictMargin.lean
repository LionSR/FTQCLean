/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.SyndromeGram

/-!
# Strict readout margin follows from quantum correction

If two correctable sets partitioned the block, every physical matrix
unit would have zero matrix element between different encoded letters.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

theorem Corrects.split_off (hc : Corrects c q u) {s : Finset S}
    (hs : s.card ≤ q) (ht : sᶜ.card ≤ q) {i j : Wire one Q} (hij : i ≠ j)
    (M : Act Q S S) : (c.embedᴴ * M * c.embed) i j = 0 := by
  rw [Matrix.matrix_eq_sum_single M, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine sum_eq_zero fun x _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine sum_eq_zero fun y _ => ?_
  have he := hc.cross (portion_mem c hs y x) (portion_mem c ht x y) hij
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc c.embedᴴ,
    split_single] at he
  have hx : Matrix.single x y (M x y) = M x y • Matrix.single x y (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hx, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, he, smul_zero]

theorem Corrects.strict_margin [Nontrivial Q] (hc : Corrects c q u) :
    2 * q < Fintype.card S := by
  by_contra! he
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset S))
    (n := min q (Fintype.card S)) (by rw [card_univ]; omega)
  have ht : sᶜ.card ≤ q := by rw [card_compl]; omega
  obtain ⟨x, y, h⟩ := exists_pair_ne Q
  let i := (oneBasis Q).symm x
  let j := (oneBasis Q).symm y
  have hij : i ≠ j := (oneBasis Q).symm.injective.ne h
  have hz := hc.split_off (by omega : s.card ≤ q) ht hij
    (c.embed * Matrix.single i j (1 : ℂ) * c.embedᴴ)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, c.gram, Matrix.one_mul,
    Matrix.mul_assoc, c.gram, Matrix.mul_one] at hz
  simp at hz

variable {W : Target.SetUp Q}

theorem Definition20.margin (h : Definition20 G W S q ℓ) : 2 * q < Fintype.card S := by
  let _ := h.universal.alphabet_size
  exact h.corrects.strict_margin

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
