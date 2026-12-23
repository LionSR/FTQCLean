/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Fork

/-!
# Physical transpose between columns and decoders

The data and original raw symbols stay on their own sites. Each copy
travels from its own column to a separate private decoder.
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

def exchange (t : I → Bundle I Y) : I → Bundle I Y :=
  fun i => ((t i).1, fun j => (t j).2 i)

def handed (u : I → X × Bundle I Y) : I → X × Bundle I Y :=
  fun i => ((u i).1, (u i).2.1, fun j => (u j).2.2 i)

def crossPorts : (X ⊕ Y ⊕ Y × I) × I → (X ⊕ Y ⊕ Y × I) × I
  | (.inl x, i) => (.inl x, i)
  | (.inr (.inl y), i) => (.inr (.inl y), i)
  | (.inr (.inr (y, j)), i) => (.inr (.inr (y, i)), j)

theorem cross_involutive : Function.Involutive (crossPorts (X := X) (Y := Y) (I := I)) := by
  rintro ⟨(_ | _ | _), _⟩ <;> rfl

def crossWires (L : Layout Σp X) (M : Layout Σp Y) (I : Type) [Fintype I] [DecidableEq I] :
    Wiring ((privateLayout L M I).many I) ((privateLayout L M I).many I) where
  ports := ⟨crossPorts, crossPorts, cross_involutive, cross_involutive⟩
  basis := ⟨handed, handed, fun _ => rfl, fun _ => rfl⟩
  law x := by rintro ⟨(_ | _ | _), _⟩ <;> rfl

def atCopy (A : Matrix (X × Bundle I Y) (X × Y) ℂ) (t : Bundle I Y) (v : Y) :
    Matrix X X ℂ := A.submatrix (fun x => (x, t)) (fun x => (x, v))

def atLane (B : Matrix X (X × Bundle I Y) ℂ) (t : Bundle I Y) :
    Matrix X X ℂ := B.submatrix id fun x => (x, t)

theorem crossed [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
    (A : I → Matrix (X × Bundle I Y) (X × Y) ℂ)
    (B : I → Matrix X (X × Bundle I Y) ℂ) (v : I → Y) :
    cols ((Matrix.piKron B).submatrix id handed * Matrix.piKron A) v =
      ∑ t : I → Bundle I Y, Matrix.piKron fun i =>
        atLane (B i) (exchange t i) * atCopy (A i) (t i) (v i) := by
  rw [resolve]
  ext x y
  simp only [cols, Matrix.submatrix_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro t _
  rw [Matrix.mul_apply, Matrix.piKron_apply]
  simp only [Matrix.mul_apply, rows, Matrix.submatrix_apply, Matrix.piKron_apply,
    ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  rfl

end

end FTQCLean.AharonovBenOr.PolynomialMachine
