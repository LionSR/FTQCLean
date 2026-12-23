/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Focus

/-!
# Matrix algebra of reversible tables

An arbitrary basis map has one unit entry in each column.
When it is a permutation it implements the forward reversible operator.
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

def columnsOf [DecidableEq Y] (f : X → Y) : Matrix Y X ℂ :=
  Matrix.of fun y x => if y = f x then 1 else 0

theorem post_map [Fintype Y] [DecidableEq Y] (T : Matrix Z Y ℂ) (f : X → Y) (z : Z) (x : X) :
    (T * columnsOf f) z x = T z (f x) := by
  simp [Matrix.mul_apply, columnsOf]

theorem pre_map [Fintype X] [DecidableEq X] (f : Equiv.Perm X) (T : Matrix X Y ℂ)
    (x : X) (y : Y) :
    (forwardMatrix f * T) x y = T (f.symm x) y := by
  simp [Matrix.mul_apply, forward_entry]

theorem forward_columns [DecidableEq X] (f : Equiv.Perm X) :
    forwardMatrix f = columnsOf f := by
  ext x y
  exact fwd f x y

theorem post_perm [Fintype Y] [DecidableEq Y] (T : Matrix Z Y ℂ) (f : Equiv.Perm Y)
    (z : Z) (x : Y) : (T * forwardMatrix f) z x = T z (f x) := by
  rw [forward_columns, post_map]

theorem perm_seq [Fintype X] [DecidableEq X] (f g : Equiv.Perm X) :
    forwardMatrix g * forwardMatrix f = forwardMatrix (f.trans g) := by
  ext x y
  rw [post_perm, fwd, fwd]
  rfl

theorem perm_id [DecidableEq X] : forwardMatrix (Equiv.refl X) = 1 := by
  ext x y
  rw [fwd, Matrix.one_apply]
  rfl

theorem perm_view [DecidableEq X] [DecidableEq Y] (w : X ≃ Y)
    (a : Equiv.Perm X) (b : Equiv.Perm Y) (h : ∀ x, b (w x) = w (a x)) :
    (forwardMatrix b).submatrix w w = forwardMatrix a := by
  ext x y
  rw [Matrix.submatrix_apply, fwd, fwd, h]
  simp only [w.injective.eq_iff]

theorem routed_perm {L : Layout Σp X} {M : Layout Σp Y} [DecidableEq X] [DecidableEq Y]
    (w : Wiring L M) {u : Program G₁ M M} (a : Equiv.Perm X) {b : Equiv.Perm Y}
    (hu : u.Line (forwardMatrix b)) (h : ∀ x, b (w.basis x) = w.basis (a x)) :
    (u.route w w).Line (forwardMatrix a) := by
  have hp := hu.route w w
  rwa [perm_view w.basis a b h] at hp

end

end FTQCLean.AharonovBenOr.PolynomialMachine
