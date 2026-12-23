/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Syndrome.TotalSyndromeReset

/-! Finite regressions for the total syndrome retraction. -/

open FTQCLean.AharonovBenOr.TotalSyndromeReset
open scoped ComplexOrder

private abbrev E := Equiv.refl (Fin 2 × Fin 2)

private noncomputable def sample : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => if i = (0, 0) ∧ j = (1, 0) then 2 else
    if i = (0, 1) ∧ j = (1, 1) then 3 else
      if i = (0, 0) ∧ j = (1, 1) then 100 else 0

-- Both same-syndrome coherences survive. The cross-syndrome 100 contributes nothing.
example : reset E 0 sample (0, 0) (1, 0) = 5 := by
  change reset E 0 sample (E (0, 0)) (E (1, 0)) = _
  rw [reset, encode_apply]
  simp only [and_self, ite_true]
  rw [decode_apply, Fin.sum_univ_two]
  norm_num [sample]

-- Not even the off-diagonal neutral/charged block survives.
example : reset E 0 sample (0, 0) (1, 1) = 0 := by
  apply reset_supported
  exact Or.inr (by decide)

-- A nonzero syndrome is not silently rejected, and logical coherence is preserved.
example (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    reset E 0 (encode E 1 ρ) (0, 0) (1, 0) = ρ 0 1 := by
  change reset E 0 (encode E 1 ρ) (E (0, 0)) (E (1, 0)) = _
  rw [reset_encode]
  exact (encode_apply E (0 : Fin 2) 0 0 ρ 0 1).trans (by simp)

private abbrev ER := withReference (R := Fin 2) E

-- This is an off-diagonal entry between distinct reference labels as well as data labels.
example (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    reset ER 0 (encode ER 1 ρ) (((0, 0), 0)) (((1, 0), 1)) = ρ (0, 0) (1, 1) := by
  change reset ER 0 (encode ER 1 ρ) (ER ((0, 0), 0)) (ER ((1, 1), 0)) = _
  simp [reset_encode, encode_apply]

example (ρ : Matrix ((Fin 2 × Fin 2) × Fin 2) ((Fin 2 × Fin 2) × Fin 2) ℂ)
    (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∃ τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      τ.PosSemidef ∧ τ.trace = 1 ∧ reset ER 0 ρ = encode ER 0 τ :=
  joint_codedRange E 0 ρ hp ht

private def second : ℤ × ℤ →+ ℤ where
  toFun := Prod.snd
  map_zero' := rfl
  map_add' _ _ := rfl

private def sectionOfSecond (s : ℤ) : ℤ × ℤ := (0, s)

-- Choosing a leader for all syndromes does not make all shifts correctable.
example :
    (residual second sectionOfSecond (fun _ => rfl) (2, 5)).val = (2, 0) := by
  decide

example :
    residual second sectionOfSecond (fun _ => rfl) (2, 5) ≠ 0 := by
  decide
