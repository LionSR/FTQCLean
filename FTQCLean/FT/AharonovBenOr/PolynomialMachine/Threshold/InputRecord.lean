/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Script.Loader

/-!
# What is discarded by the clean input interface

Every clean branch reads one fixed value of the raw word. The
label is still present in this register after transversal SUM.
This gives a check on the classical nature of the input theorem.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I]

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)

variable [Nonempty I]

theorem clean_erase {B : Matrix Wd (I → κ × κ) ℂ}
    (h : (eraseRight C₁ C₁ I).act 0 B) :
    ∃ v : Wd, ∀ T : Matrix (I → κ × κ) J ℂ, B * T = rows T v := by
  obtain ⟨D, hd, rfl⟩ := (eraseBank C₁ C₁ I).quiet h
  choose v hv using fun i => release_matrix C₁ C₁ (hd i)
  refine ⟨v, ?_⟩
  intro T
  ext x j
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun i => (x i, v i))]
  · rw [Matrix.piKron_apply, Finset.prod_eq_one, one_mul]
    · rfl
    intro i _
    rw [hv i]
    simp [selectRow]
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [Matrix.piKron_apply, Finset.prod_eq_zero (mem_univ i), zero_mul]
    rw [hv i]
    exact ite_eq_right fun he => hi (Prod.ext he.1.symm he.2.symm)
  simp

omit [Nonempty I] [Fact p.Prime] [DecidableEq I] in
theorem erased_word (v : Wd) {a : κ} (hv : v ≠ fun _ => a) (U : Matrix Wd Unit ℂ) :
    rows (besideFresh U (freshState (fun _ : I => a))) v = 0 := by
  ext x j
  change U x j * freshState (fun _ : I => a) v () = 0
  simp [freshState, hv]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
