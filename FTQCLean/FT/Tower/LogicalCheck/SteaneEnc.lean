/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.LogicalCheck.Frame
import FTQCLean.FT.Tower.Concrete.Steane

/-!
# The encoder of the Steane code

The encoding isometry of the Steane code sends `|w⟩` to the uniform superposition of the words of
the coset `C₃ + w·1111111` of the even subcode `C₃` of the Hamming code (Gottesman, Section 5.1:
`|0̄⟩` is the uniform superposition of the even Hamming words, `|1̄⟩ = X̄ |0̄⟩` with
`X̄ = X^{⊗7}`). In terms of the class of a word (syndrome in the low three bits, parity in the
fourth), the words of `C₃` have class `0` and those of `C₃ + 1111111` class `8`.

The encoder of a block with Pauli frame `f` is `P_f V` (`LogicalCheck.steaneEnc`).

## Main definitions

* `FTQCLean.Tower.LogicalCheck.steaneV`: the encoding isometry.
* `FTQCLean.Tower.LogicalCheck.steaneEnc`: the encoder with a Pauli frame.

## Main statements

* `FTQCLean.Tower.LogicalCheck.steaneEnc_isometry`: the encoders are isometries.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower.LogicalCheck

open Concrete Noiseless

/-- The normalization `1 / √8`. -/
noncomputable def c8 : ℂ := ((Real.sqrt 8 : ℝ) : ℂ)⁻¹

theorem c8_mul_c8 : star c8 * c8 = 1 / 8 := by
  have h : (0 : ℝ) ≤ 8 := by norm_num
  have hs : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt h
  simp only [c8, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← Complex.ofReal_mul, hs]
  norm_num

/-- **The encoding isometry of the Steane code**: `|w⟩ ↦ 8^{-1/2} ∑_{c ∈ C₃} |c + w·1111111⟩`. -/
noncomputable def steaneV : Matrix (Fin 7 → F2) F2 ℂ :=
  fun y w => if cls y = 8 * w.val then c8 else 0

/-- **The encoder of a block with a Pauli frame**: `P_f V`. -/
noncomputable def steaneEnc (f : Symp (Fin 7) F2) : Matrix (Fin 7 → F2) F2 ℂ :=
  Pauli.toMatrix (GenPauli.ofSymp f) * steaneV

theorem card_cls_eq (w : F2) : (univ.filter fun y : Fin 7 → F2 => cls y = 8 * w.val).card = 8 := by
  revert w
  decide

theorem val_inj_eight {w w' : F2} (h : 8 * w.val = 8 * w'.val) : w = w' := by
  revert w w'
  decide

theorem steaneV_isometry : steaneVᴴ * steaneV = 1 := by
  ext w w'
  have key : ∀ y, star (steaneV y w) * steaneV y w' =
      if cls y = 8 * w.val ∧ w = w' then star c8 * c8 else 0 := by
    intro y
    unfold steaneV
    by_cases h1 : cls y = 8 * w.val <;> by_cases h2 : cls y = 8 * w'.val
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, val_inj_eight (h1.symm.trans h2)⟩]
    all_goals
      split_ifs with h <;> first
        | (obtain ⟨ha, rfl⟩ := h; simp_all)
        | simp
  simp only [mul_apply, conjTranspose_apply, key]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, c8_mul_c8]
  by_cases hw : w = w'
  · subst hw
    simp only [and_true, card_cls_eq, one_apply_eq]
    norm_num
  · simp [hw, one_apply_ne hw]

theorem steaneEnc_isometry (f : Symp (Fin 7) F2) : (steaneEnc f)ᴴ * steaneEnc f = 1 := by
  have hu := Pauli.toMatrix_mem_unitaryGroup (GenPauli.ofSymp f : Pauli (Fin 7))
  rw [Matrix.mem_unitaryGroup_iff'] at hu
  rw [steaneEnc, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ steaneV,
    show (Pauli.toMatrix (GenPauli.ofSymp f))ᴴ = star (Pauli.toMatrix (GenPauli.ofSymp f)) from rfl,
    hu, Matrix.one_mul, steaneV_isometry]

end FTQCLean.Tower.LogicalCheck
