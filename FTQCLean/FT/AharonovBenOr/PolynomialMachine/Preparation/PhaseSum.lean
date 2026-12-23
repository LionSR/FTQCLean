/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Checks

/-!
# Retaining every Fourier record of the five-word check

The final coordinate transforms contract to a single sum over the
control word. All four other words stay explicit.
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

local notation "Pairs" => (I → κ × κ)
local notation "Records" => (I → TripleField p)
local notation "Words" => (I → FiveField p)
local notation "χ" => QuditPauli.phaseChar p

def staged (x v : Pairs) (b : Wd) : Words := fun i => (x i, v i, b i)

def stageOrder : (Pairs × Pairs × Wd) ≃ Words :=
  ⟨fun z => staged z.1 z.2.1 z.2.2, fun t =>
    (fun i => (t i).1, fun i => (t i).2.1, fun i => (t i).2.2),
    fun _ => rfl, fun _ => rfl⟩

def phase (z b : Wd) : ℂ := χ (b ⬝ᵥ z)

def phaseKernel (z b : Wd) : ℂ :=
  ((Real.sqrt p : ℝ) : ℂ)⁻¹ ^ Fintype.card I * phase z b

omit [DecidableEq I] in
theorem phase_kernel (z b : Wd) :
    (∏ i, weightedFourier p 1 (z i) (b i)) = phaseKernel z b := by
  simp only [weightedFourier_apply, Units.val_one, one_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← AddChar.map_sum_eq_prod, phaseKernel, phase]
  rw [show (∑ i, z i * b i) = b ⬝ᵥ z from dotProduct_comm _ _]

omit [DecidableEq I] in
theorem fifth_entry (x v x' v' : Pairs) (z b : Wd) :
    (Matrix.piKron fun _ : I => checkTurn p) (staged x v z) (staged x' v' b) =
      (if x = x' then (1 : ℂ) else 0) *
        ((if v = v' then (1 : ℂ) else 0) * phaseKernel z b) := by
  simp only [Matrix.piKron_apply, checkTurn, staged, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Finset.prod_mul_distrib, delta_product, phase_kernel]

theorem fifth_sum (U : Matrix Words J ℂ) (x v : Pairs) (z : Wd) (j : J) :
    (Matrix.piKron (fun _ : I => checkTurn p) * U) (staged x v z) j =
      ∑ b, phaseKernel z b * U (staged x v b) j := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp stageOrder, Fintype.sum_prod_type]
  refine (Finset.sum_eq_single x ?_ (by simp)).trans ?_
  · intro x' _ hx
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro v' _
    apply Finset.sum_eq_zero
    intro b _
    change Matrix.piKron _ _ (staged x' v' b) * _ = _
    rw [fifth_entry, ite_eq_right (Ne.symm hx), zero_mul, zero_mul]
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single v ?_ (by simp)).trans ?_
  · intro v' _ hv
    apply Finset.sum_eq_zero
    intro b _
    change Matrix.piKron _ _ (staged x v' b) * _ = _
    rw [fifth_entry, ite_eq_right (Ne.symm hv), zero_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  change Matrix.piKron _ _ (staged x v b) * U (staged x v b) j = _
  rw [fifth_entry, ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
