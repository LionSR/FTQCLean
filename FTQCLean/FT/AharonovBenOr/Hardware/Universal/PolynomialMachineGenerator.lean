/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Diagonal
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Generators

/-!
# Native realization of the universal generators

The two directions of every generator have concrete programs,
including all waits, scratch allocation and final discards.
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

open PolynomialDensity

variable {L : Layout (fieldPorts p) X} [Occupied L] [DecidableEq X]

def axisProgram (L : Layout Σp X) [Occupied L] (i : X) (b : κ) : Program G₁ L L :=
  selectPhase L (Equiv.swap (i, 0) (i, 1)) b

theorem axis_line (i : X) (b : κ) :
    (axisProgram L i b).Line (diagonal (mark i (QuditPauli.phaseChar p b))) := by
  unfold axisProgram
  convert select_phase_line L (Equiv.swap (i, 0) (i, 1)) b using 2
  funext x
  by_cases h : x = i
  · simp [digitPhase, mark, h]
  rw [Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp [h])]
  simp [digitPhase, mark, h, AddChar.map_zero_eq_one]

theorem phase_star (i : X) (b : κ) :
    (diagonal (mark i (QuditPauli.phaseChar p b)))ᴴ =
      diagonal (mark i (QuditPauli.phaseChar p (-b))) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  by_cases hx : x = i <;> simp [mark, hx, GenPauli.star_addChar]

theorem forward_star (e : Equiv.Perm X) : (forwardMatrix e)ᴴ = forwardMatrix e.symm := by
  ext x y
  rw [Matrix.conjTranspose_apply, fwd, fwd]
  simp [Equiv.eq_symm_apply, eq_comm]

theorem field_fourier_time (a : κˣ) : (fourier a).time = 1 := rfl

theorem weighted_star (a : κˣ) : (weightedFourier p a)ᴴ = weightedFourier p (-a) := by
  ext x y
  rw [weightedFourier_adjoint_apply, weightedFourier_apply, Units.val_neg, neg_mul, mul_neg]

local instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
local notation "Q₁" => ZMod 17
local notation "G₁₇" => polynomialAlphabet 17
local notation "XQ" => X × ZMod 17
local notation "UQ" => Matrix.unitaryGroup (X × ZMod 17) ℂ
local notation "MQ" => Matrix (X × ZMod 17) (X × ZMod 17) ℂ

variable [Fintype X] (L : Layout (fieldPorts 17) X) [Occupied L]
local notation "Wide" => L.pair (cell 17)

theorem generator_line (v : UQ) (hv : v ∈ gates X) :
    ∃ P : Program G₁₇ Wide Wide, P.Line (v : MQ) := by
  rcases hv with (⟨e | i | t, rfl⟩ | ⟨e | i | t, rfl⟩)
  · exact ⟨_, reversible_line Wide e⟩
  · exact ⟨_, axis_line i (1 : Q₁)⟩
  · exact ⟨_, ((hold_exact L).par (fourier_matrix (p := 17) 1) (hold_time L)).line⟩
  · change ∃ P : Program G₁₇ Wide Wide, P.Line (forwardMatrix e)ᴴ
    rw [forward_star]
    exact ⟨_, reversible_line Wide e.symm⟩
  · change ∃ P : Program G₁₇ Wide Wide,
      P.Line (diagonal (mark i (QuditPauli.phaseChar 17 1)))ᴴ
    rw [phase_star]
    exact ⟨_, axis_line i (-1 : Q₁)⟩
  change ∃ P : Program G₁₇ Wide Wide,
    P.Line ((1 : Matrix X X ℂ) ⊗ₖ weightedFourier 17 1)ᴴ
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, weighted_star]
  have ht := (hold_time L).trans (field_fourier_time (p := 17) (-1)).symm
  exact ⟨_, ((hold_exact L).par (fourier_matrix (p := 17) (-1)) ht).line⟩

end

end FTQCLean.AharonovBenOr.PolynomialMachine
