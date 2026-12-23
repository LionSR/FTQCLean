/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Program.Transport

/-!
# Resolving actual and ideal raw words

Two independent summation indices are needed even on a single fault
path. A marked column may change the value of a syndrome coherently.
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

def combine (v : I → Y) (u : I → X) : I → X × Y := fun i => (u i, v i)

def combineEquiv (I X Y : Type) : ((I → Y) × (I → X)) ≃ (I → X × Y) :=
  ⟨fun z => combine z.1 z.2, fun z => (fun i => (z i).2, fun i => (z i).1),
    fun _ => rfl, fun _ => rfl⟩

def rows (U : Matrix (I → X × Y) J ℂ) (v : I → Y) : Matrix (I → X) J ℂ :=
  U.submatrix (combine v) id

def cols (V : Matrix Z (I → X × Y) ℂ) (v : I → Y) : Matrix Z (I → X) ℂ :=
  V.submatrix id (combine v)

def Agrees (s : Finset I) (v w : I → Y) : Prop := ∀ i ∉ s, v i = w i

variable [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]

theorem resolve (V : Matrix Z (I → X × Y) ℂ) (U : Matrix (I → X × Y) J ℂ) :
    V * U = ∑ v, cols V v * rows U v := by
  ext z j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (combineEquiv I X Y), Fintype.sum_prod_type,
    Matrix.sum_apply]
  rfl

theorem resolve_left (D : I → Matrix (X × Y) (X × Y) ℂ)
    (U : Matrix (I → X × Y) J ℂ) (v : I → Y) :
    rows (Matrix.piKron D * U) v =
      ∑ w, Matrix.piKron (fun i =>
        (D i).submatrix (fun x => (x, v i)) (fun y => (y, w i))) * rows U w := by
  ext u j
  rw [rows, Matrix.submatrix_apply, Matrix.mul_apply, ← Equiv.sum_comp (combineEquiv I X Y),
    Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

omit [DecidableEq I] [Fintype X] [Fintype Y] in
theorem piKron_dead {F : I → Matrix X Y ℂ} {i : I} (h : F i = 0) :
    Matrix.piKron F = 0 := by
  ext x y
  exact prod_eq_zero (mem_univ i) (by rw [h]; rfl)

omit [DecidableEq I] [Fintype X] [Fintype Y] in
theorem restrict_record [DecidableEq X] [DecidableEq Y] {s : Finset I}
    {D : I → Matrix (X × Y) (X × Y) ℂ} (h : ∀ i ∉ s, D i = 1) (v w : I → Y) :
    let E := fun i => (D i).submatrix (fun x => (x, v i)) (fun y => (y, w i))
    Matrix.piKron E = 0 ∨ (Agrees s v w ∧ ∀ i ∉ s, E i = 1) := by
  intro E
  by_cases he : Agrees s v w
  · refine Or.inr ⟨he, ?_⟩
    intro i hi
    ext a b
    simp [E, h i hi, Matrix.one_apply, he i hi]
  left
  unfold Agrees at he
  push Not at he
  obtain ⟨i, hi, hne⟩ := he
  refine piKron_dead (i := i) ?_
  ext a b
  simp [E, h i hi, hne]

end

end FTQCLean.AharonovBenOr.PolynomialMachine
